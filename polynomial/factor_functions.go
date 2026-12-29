package polynomial

import (
	"fmt"
	"maps"
	"math"
	"math/big"
	"slices"

	"ferratica/ast"
)

// Factorization for the command factor: polynomials, and quotients of them, in symbols, functions and roots of numbers.
//
// A FUNCTION is a symbol of its own: sin(x)^2 - cos(x)^2 is a polynomial in sin(x) and cos(x). No identity between functions is
// used, so the factors are irreducible as polynomials in these functions, and sin(x)^2 + cos(x)^2 - 1 is one of them. Only
// exponentials are related first, because their products are exponentials again: exp(2*x) is exp(x)^2, and
// so for a^(2*x) and a^x. b^(k*u) = (b^u)^k holds for every integer k on the principal branch, being exp(k*u*log(b)).
//
// A ROOT OF A NUMBER is written by primes (number_roots.go). When all roots cancel, the polynomial is factored over Q. Otherwise K is the
// field of the roots that are left in the coefficients of numerator and denominator, and a polynomial in one symbol is
// factored over K (FactorOverNumberFieldCertified). A polynomial without roots is not: t^2 - 2 stays as it is.

// FactorWithFunctionsString is FactorExprString for an expression that may hold functions and roots of numbers.
func FactorWithFunctionsString(expr string) (*FactorResult, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, err
	}
	g := newSpGens()
	r := &factorReader{g: g, roots: newPrimeRoots(g), exponentials: map[string][]*factorExponential{}}
	if err := r.note(parsed); err != nil {
		return nil, err
	}
	if err := r.relateExponentials(); err != nil {
		return nil, err
	}
	inSymbols, err := r.rewrite(parsed)
	if err != nil {
		return nil, err
	}
	frac, err := spFractionFromAST(inSymbols, spPolynomialLeaf(g))
	if err != nil {
		return nil, err
	}
	frac.num, frac.den = r.roots.reduce(frac.num), r.roots.reduce(frac.den)
	if frac.den.isZero() {
		return nil, fmt.Errorf("division by zero")
	}
	if r.roots.unit >= 0 && (spHasGenerator(frac.num, r.roots.unit) || spHasGenerator(frac.den, r.roots.unit)) {
		return nil, fmt.Errorf("%w: the coefficients are not real, and factor takes real roots of numbers only", ErrFactorDeclined)
	}
	if !frac.num.isZero() && (r.roots.occurIn(frac.num) || r.roots.occurIn(frac.den)) {
		return factorOverRoots(frac, r.roots)
	}
	return factorFraction(frac, g)
}

func spHasGenerator(p *spPoly, gi int) bool {
	_, degree := spCoefficientsIn(p, gi)
	return degree > 0
}

// factorExponential is base^argument for one argument, written as a product of powers of symbols.
type factorExponential struct {
	text     string // the argument
	argument *spPoly
	powers   []factorPower
}

type factorPower struct {
	symbol string
	n      int64
}

// factorReader replaces functions and roots of numbers by symbols. The name of a symbol is the text of what it stands for.
type factorReader struct {
	g            *spGens
	roots        *primeRoots
	exponentials map[string][]*factorExponential // by the text of the base, "" for exp
	arguments    *spGens                         // the generators of the arguments
}

// exponentialParts reads exp(u) and b^u with u not a rational number.
func exponentialParts(e ast.Expr) (base string, argument ast.Expr, ok bool) {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee.Name == "exp" && len(n.Args) == 1 {
			return "", n.Args[0], true
		}
	case *ast.BinaryExpr:
		if n.Op != ast.BinaryPow {
			break
		}
		if _, rational := rationalConstantOf(n.Right); rational {
			break
		}
		if s, isSymbol := n.Left.(*ast.Symbol); isSymbol && s.Name == "e" {
			return "", n.Right, true
		}
		text, err := spExpandedTextIn(n.Left, true)
		return text, n.Right, err == nil
	}
	return "", nil, false
}

// note collects the roots of numbers and the exponentials of e, outside the arguments of functions.
func (r *factorReader) note(e ast.Expr) error {
	if radicand, exponent, ok := numberRootOf(e); ok {
		return r.roots.note(radicand, exponent)
	}
	if base, argument, ok := exponentialParts(e); ok {
		if r.arguments == nil {
			r.arguments = newSpGens()
			r.arguments.reduceRoots = true
		}
		p, err := spFromAST(argument, r.arguments, true)
		if err != nil {
			return err
		}
		p = reduceNumberRoots(p, r.arguments)
		p.normalize()
		text, _ := p.format(r.arguments)
		if r.exponential(base, text) == nil {
			r.exponentials[base] = append(r.exponentials[base], &factorExponential{text: text, argument: p})
		}
		return nil
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return r.note(n.Expr)
	case *ast.BinaryExpr:
		if err := r.note(n.Left); err != nil || n.Op == ast.BinaryPow {
			return err
		}
		return r.note(n.Right)
	}
	return nil
}

func (r *factorReader) exponential(base, text string) *factorExponential {
	for _, x := range r.exponentials[base] {
		if x.text == text {
			return x
		}
	}
	return nil
}

// relateExponentials writes the exponentials of each base in as few symbols as their arguments need. Arguments that are rational
// multiples of each other share one symbol. When the arguments of these symbols are still related, as x, y and x+y are, each argument
// is taken apart into its terms instead.
func (r *factorReader) relateExponentials() error {
	for _, base := range slices.Sorted(maps.Keys(r.exponentials)) {
		list := r.exponentials[base]
		type family struct {
			of      *spPoly
			members []*factorExponential
			ratios  []*big.Rat
		}
		var families []*family
		for _, x := range list {
			if x.argument.isZero() {
				continue // the power 0 of nothing: 1
			}
			placed := false
			for _, f := range families {
				if q, ok := spRationalRatio(x.argument, f.of); ok {
					f.members, f.ratios = append(f.members, x), append(f.ratios, q)
					placed = true
					break
				}
			}
			if !placed {
				families = append(families, &family{of: x.argument, members: []*factorExponential{x}, ratios: []*big.Rat{big.NewRat(1, 1)}})
			}
		}
		arguments := make([]*spPoly, len(families))
		for i, f := range families {
			arguments[i] = f.of
		}
		if !spIndependent(arguments) {
			byTerm := map[string]*family{}
			for _, x := range list {
				for _, k := range slices.Sorted(maps.Keys(x.argument.terms)) {
					if byTerm[k] == nil {
						byTerm[k] = &family{of: &spPoly{terms: map[string]*big.Int{k: big.NewInt(1)}, den: big.NewInt(1)}}
					}
					byTerm[k].members = append(byTerm[k].members, x)
					byTerm[k].ratios = append(byTerm[k].ratios, new(big.Rat).SetFrac(x.argument.terms[k], x.argument.den))
				}
			}
			families = families[:0]
			for _, k := range slices.Sorted(maps.Keys(byTerm)) {
				families = append(families, byTerm[k])
			}
		}
		for _, f := range families {
			// The argument of the symbol is primitive, x + 2*y and not 2*x + 4*y, over the least number that makes every
			// exponential a whole power. Its sign is that of some exponential.
			scale := spPrimitiveScale(f.of, r.arguments)
			positive, denominator := false, big.NewInt(1)
			for _, q := range f.ratios {
				n := new(big.Rat).Mul(q, scale)
				positive = positive || n.Sign() > 0
				denominator = new(big.Int).Mul(denominator, new(big.Int).Quo(n.Denom(), new(big.Int).GCD(nil, nil, denominator, n.Denom())))
			}
			step := new(big.Rat).Inv(new(big.Rat).Mul(scale, new(big.Rat).SetInt(denominator)))
			if !positive {
				step.Neg(step)
			}
			unit := f.of.clone()
			unit.scaleBy(step)
			text, _ := unit.format(r.arguments)
			symbol := "exp(" + text + ")"
			if base != "" {
				symbol = "(" + spParen(base) + "^" + spParen(text) + ")"
			}
			for i, x := range f.members {
				n := new(big.Rat).Quo(f.ratios[i], step).Num()
				if !n.IsInt64() || n.Int64() > math.MaxUint16 || n.Int64() < -math.MaxUint16 {
					return fmt.Errorf("%w: a power of %s is too high", ErrFactorDeclined, symbol)
				}
				x.powers = append(x.powers, factorPower{symbol, n.Int64()})
			}
		}
	}
	return nil
}

// spIndependent reports that no linear combination of the polynomials with rational coefficients, not all 0, is 0.
func spIndependent(ps []*spPoly) bool {
	var rows []map[string]*big.Rat
	var pivots []string
	for _, p := range ps {
		row := map[string]*big.Rat{}
		for k, c := range p.terms {
			row[k] = new(big.Rat).SetFrac(c, p.den)
		}
		for i, pivot := range pivots {
			c := row[pivot]
			if c == nil || c.Sign() == 0 {
				continue
			}
			factor := new(big.Rat).Quo(c, rows[i][pivot])
			for k, v := range rows[i] {
				addRatTerm(row, k, new(big.Rat).Neg(new(big.Rat).Mul(factor, v)))
			}
		}
		found := false
		for _, k := range slices.Sorted(maps.Keys(row)) {
			if row[k].Sign() != 0 {
				rows, pivots, found = append(rows, row), append(pivots, k), true
				break
			}
		}
		if !found {
			return false
		}
	}
	return true
}

// rewrite replaces the functions and the roots of numbers.
func (r *factorReader) rewrite(e ast.Expr) (ast.Expr, error) {
	if radicand, exponent, ok := numberRootOf(e); ok {
		return r.roots.write(radicand, exponent)
	}
	if base, argument, ok := exponentialParts(e); ok {
		p, err := spFromAST(argument, r.arguments, true)
		if err != nil {
			return nil, err
		}
		text, _ := reduceNumberRoots(p, r.arguments).format(r.arguments)
		out := ast.Expr(ast.NewNumberLiteral(big.NewRat(1, 1)))
		x := r.exponential(base, text)
		if x == nil {
			return nil, fmt.Errorf("%s is not a polynomial", ast.Format(e))
		}
		for _, power := range x.powers {
			out = ast.NewMul(out, ast.NewPower(ast.NewVariable(power.symbol), ast.NewNumberLiteral(big.NewRat(power.n, 1))))
		}
		return out, nil
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		inner, err := r.rewrite(n.Expr)
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, err
	case *ast.BinaryExpr:
		left, err := r.rewrite(n.Left)
		if err != nil {
			return nil, err
		}
		right := n.Right
		if n.Op != ast.BinaryPow {
			if right, err = r.rewrite(n.Right); err != nil {
				return nil, err
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, nil
	case *ast.CallExpr:
		if ast.IsListCall(n) {
			return e, nil // not a polynomial, and the reader says so
		}
		if len(n.Args) == 1 && (n.Callee.Name == "sqrt" || n.Callee.Name == "cbrt") {
			if value, rational := rationalConstantOf(n.Args[0]); rational && value.Sign() == 0 {
				return ast.NewNumberLiteral(value), nil
			}
		}
		name, err := spExpandedTextIn(e, true)
		if err != nil {
			return nil, err
		}
		return ast.NewVariable(name), nil
	}
	return e, nil
}
