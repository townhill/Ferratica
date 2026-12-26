package polynomial

import (
	"fmt"
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
)

// Equations that are linear in several logarithms, a_1*log(u_1) + ... + a_k*log(u_k) = b.
//
// With a_i = a_1*n_i/D for integers n_i, the exponential of D/a_1 times the equation is
// u_1^n_1 * ... * u_k^n_k = exp(D*b/a_1), which holds at every solution; logarithms of constants join the
// product. Its candidates are checked on the equation as given, on the principal branch.
//
// With symbols in the equation the check is a proof for real symbols. Every u_i is then real at a candidate,
// and log(u) = log(abs(u)) + i*pi for u < 0. The real parts agree, since the absolute values of the two sides
// of the product do, so a candidate is a solution exactly when the n_i with u_i < 0 add up to 0. The signs
// are those of the irreducible factors of the u_i (solveSigns).

const maxLogPower = 12 // the largest n_i

// solveLogSum solves the numerator num when it is linear in its kernels ks, all logarithms.
func (s *eqSolver) solveLogSum(num *spPoly, g *spGens, ks []int, kernels map[int]ast.Expr, x string, depth int) ([]string, bool, error) {
	if s.symbolic && depth > 0 {
		return nil, false, nil
	}
	args := map[int]ast.Expr{}
	for _, gi := range ks {
		call, ok := kernels[gi].(*ast.CallExpr)
		if !ok || call.Callee.Name != "log" || len(call.Args) != 1 {
			return nil, false, nil
		}
		args[gi] = call.Args[0]
	}
	all := slices.Clone(ks)
	for gi, name := range g.names { // the logarithms of constants
		if e, err := parseStandaloneExpr(name); err == nil && !g.inverse[gi] && args[gi] == nil {
			if call, ok := e.(*ast.CallExpr); ok && call.Callee.Name == "log" && len(call.Args) == 1 {
				args[gi], all = call.Args[0], append(all, gi)
			}
		}
	}
	rest := num
	var lead *spPoly
	type term struct {
		arg   ast.Expr
		ratio *big.Rat
	}
	var terms []term
	scale := big.NewInt(1)
	for _, gi := range all {
		coefficients, degree := spCoefficientsIn(rest, gi)
		unknown := slices.Contains(ks, gi)
		if degree == 0 {
			continue
		}
		c := coefficients[1]
		usable := degree == 1 && !slices.ContainsFunc(all, func(k int) bool { _, d := spCoefficientsIn(c, k); return d > 0 })
		if usable && lead == nil {
			lead = c
		}
		var ratio *big.Rat
		if usable {
			ratio, usable = spRationalRatio(c, lead)
		}
		if !usable {
			if unknown {
				return nil, false, nil
			}
			continue // it stays in the exponent
		}
		terms = append(terms, term{args[gi], ratio})
		scale = lcmBig(scale, ratio.Denom())
		if rest = coefficients[0]; rest == nil {
			rest = spZero()
		}
	}
	// D*b/a_1
	numerator := rest.neg()
	numerator.scaleBy(new(big.Rat).SetInt(scale))
	top, bottom := spCancelCommonFactor(numerator, lead, g)
	topText, _ := top.format(g)
	bottomText, _ := bottom.format(g)
	exponentText := topText
	if bottomText != "1" {
		exponentText = "(" + topText + ")/(" + bottomText + ")"
	}
	exponent, err := parseStandaloneExpr(exponentText)
	if err != nil {
		return nil, false, nil
	}
	one := ast.Expr(ast.NewNumberLiteral(big.NewRat(1, 1)))
	left, right := one, one
	times := func(to ast.Expr, f ast.Expr) ast.Expr {
		if to == one {
			return f
		}
		return ast.NewMul(to, f)
	}
	exponential := one
	if !top.isZero() {
		exponential = ast.NewCall("exp", exponent)
		right = exponential
	}
	powers := make([]int64, len(terms))
	for i, t := range terms {
		n := new(big.Rat).Mul(t.ratio, new(big.Rat).SetInt(scale))
		if !n.IsInt() || !n.Num().IsInt64() || new(big.Int).Abs(n.Num()).Cmp(big.NewInt(maxLogPower)) > 0 {
			return nil, true, fmt.Errorf("%w: the coefficients of the logarithms have the ratio %s", ErrSolveDeclined, n.RatString())
		}
		powers[i] = n.Num().Int64()
		f := t.arg
		if k := new(big.Rat).Abs(n); powers[i] != 1 && powers[i] != -1 {
			f = ast.NewPower(f, ast.NewNumberLiteral(k))
		}
		if powers[i] > 0 {
			left = times(left, f)
		} else {
			right = times(right, f)
		}
	}
	candidates, err := s.solve(ast.NewSub(left, right), x, depth+1)
	if err != nil {
		return nil, true, err
	}
	if !s.symbolic {
		s.needsVerify = true
		return candidates, true, nil
	}
	leadText, _ := lead.format(g)
	leadExpr, err := parseStandaloneExpr(leadText)
	if err != nil {
		return nil, true, err
	}
	var symbols []string
	for _, name := range s.symbols {
		symbols = append(symbols, name+" real")
	}
	signs := newSolveSigns()
	if !signs.real(exponent) || !signs.real(leadExpr) {
		return nil, true, fmt.Errorf("%w: the candidates cannot be checked with free symbols in the equation: whether %s is real is not decided", ErrSolveDeclined, exponentText)
	}
	var out []string
	for _, c := range candidates {
		at, err := parseStandaloneExpr(c)
		if err != nil {
			return nil, true, err
		}
		us := make([]ast.Expr, len(terms))
		for i, t := range terms {
			us[i] = substituteSymbolAST(t.arg, x, at)
		}
		always, never, err := signs.sumVanishes(us, powers)
		if err != nil {
			return nil, true, fmt.Errorf("%w: whether the logarithms have their principal values at %s is not decided (%v)", ErrSolveDeclined, c, err)
		}
		if never {
			continue
		}
		if !always {
			return nil, true, fmt.Errorf("%w: %s solves the equation for some values of its symbols only", ErrSolveDeclined, c)
		}
		s.known[c] = symbols
		out = append(out, c)
	}
	s.also, s.realSymbols = append(s.also, leadExpr), true
	return out, true, nil
}

// solveSigns decides signs of expressions in real symbols.
type solveSigns struct{ g *spGens }

func newSolveSigns() *solveSigns { return &solveSigns{newSpGens()} }

// real reports that e is real for real symbols, where it is defined: arithmetic, exp, and square roots of
// positive expressions.
func (s *solveSigns) real(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return true
	case *ast.Symbol:
		return n.Name != "i"
	case *ast.UnaryExpr:
		return s.real(n.Expr)
	case *ast.BinaryExpr:
		if n.Op != ast.BinaryPow {
			return s.real(n.Left) && s.real(n.Right)
		}
		if _, integer := spSmallInteger(n.Right); integer {
			return s.real(n.Left)
		}
		q, ok := rationalConstant(n.Right)
		return ok && q.Cmp(big.NewRat(1, 2)) == 0 && s.nonnegative(n.Left)
	case *ast.CallExpr:
		if len(n.Args) != 1 {
			return false
		}
		switch n.Callee.Name {
		case "exp", "sin", "cos":
			return s.real(n.Args[0])
		case "sqrt", "log":
			return s.nonnegative(n.Args[0])
		}
	}
	return false
}

func (s *solveSigns) nonnegative(e ast.Expr) bool {
	if !s.real(e) {
		return false
	}
	frac, err := spFractionFromAST(e, solveSymbolLeaf(s.g))
	return err == nil && s.sign(frac.num, 0) == 1 && s.sign(frac.den, 0) == 1
}

// positiveGenerator reports that a generator is positive wherever it is defined.
func (s *solveSigns) positiveGenerator(gi int) bool {
	name := s.g.names[gi]
	return name == "pi" || name == "e" || strings.HasPrefix(name, "exp(") || strings.HasPrefix(name, "sqrt(") && s.positiveRoot(name)
}

// positiveRoot reports that the radicand of name = sqrt(r) is positive.
func (s *solveSigns) positiveRoot(name string) bool {
	e, err := parseStandaloneExpr(name)
	if err != nil {
		return false
	}
	frac, err := spFractionFromAST(e.(*ast.CallExpr).Args[0], solveSymbolLeaf(s.g))
	if err != nil {
		return false
	}
	num, strictNum := s.strictSign(frac.num, 3)
	den, strictDen := s.strictSign(frac.den, 3)
	return num*den == 1 && strictNum && strictDen
}

// sign is 1 or -1 when p has that sign for all real symbols at which it is not 0, and 0 when that is not decided. A polynomial
// p + q*sqrt(r) whose parts have opposite signs has the sign of p*(p^2 - q^2*r).
func (s *solveSigns) sign(p *spPoly, depth int) int {
	sign, _ := s.strictSign(p, depth)
	return sign
}

// never reports that e is not 0 for any real values of its symbols.
func (s *solveSigns) never(e ast.Expr) bool {
	if !s.real(e) {
		return false
	}
	frac, err := spFractionFromAST(e, solveSymbolLeaf(s.g))
	if err != nil {
		return false
	}
	sign, strict := s.strictSign(frac.num, 0)
	return sign != 0 && strict
}

// strictSign is sign, and strict reports that p is not 0 either.
func (s *solveSigns) strictSign(p *spPoly, depth int) (sign int, strict bool) {
	common, open, strict := 0, false, false
	for k, c := range p.terms {
		idx, exp := spKeyPairs(k)
		for j, gi := range idx {
			open = open || exp[j]%2 != 0 && !s.positiveGenerator(gi)
		}
		open = open || common != 0 && common != c.Sign()
		common = c.Sign()
		strict = strict || !slices.ContainsFunc(idx, func(gi int) bool { return !s.positiveGenerator(gi) })
	}
	if !open {
		return common, strict
	}
	if depth > 2 {
		return 0, false
	}
	for gi := range s.g.names {
		r, ok := squareRootGenerator(s.g, gi)
		if !ok || s.sign(r.den, depth+1) != 1 {
			continue
		}
		parts, degree := spCoefficientsIn(p, gi)
		if degree != 1 || parts[0] == nil {
			continue
		}
		a, strictA := s.strictSign(parts[0], depth+1)
		b, strictB := s.strictSign(parts[1], depth+1)
		if a == 0 || b == 0 {
			continue
		}
		if a == b {
			return a, strictA || strictB
		}
		// (a - b*sqrt(r))*r.den has the sign of a times that of (a^2 - b^2*r)*r.den
		a2, err1 := spMultiplied(parts[0], parts[0], r.den)
		b2, err2 := spMultiplied(parts[1], parts[1], r.num)
		if err1 != nil || err2 != nil {
			continue
		}
		sign, strict := s.strictSign(a2.add(b2, -1), depth+1)
		return a * sign, strict
	}
	return 0, false
}

func spMultiplied(factors ...*spPoly) (*spPoly, error) {
	out := factors[0]
	for _, f := range factors[1:] {
		var err error
		if out, err = out.mul(f); err != nil {
			return nil, err
		}
	}
	return out, nil
}

// sumVanishes says whether the powers n_i of the negative u_i add up to 0 for all signs that the factors
// of the u_i can have (always), or for none (never).
func (s *solveSigns) sumVanishes(us []ast.Expr, powers []int64) (always, never bool, err error) {
	const maxFactors = 8
	index := map[string]int{} // the factors of undecided sign
	type product struct {
		negative bool
		open     []int
	}
	products := make([]product, len(us))
	for i, u := range us {
		if !s.real(u) {
			return false, false, fmt.Errorf("whether %s is real is not decided", ast.Format(u))
		}
		frac, err := spFractionFromAST(u, solveSymbolLeaf(s.g))
		if err != nil {
			return false, false, err
		}
		num, den := spCancelCommonFactor(frac.num, frac.den, s.g)
		for _, p := range []*spPoly{num, den} {
			if p.isZero() {
				return false, true, nil
			}
			unit, factors, err := spFactorize(p, s.g)
			if err != nil {
				return false, false, err
			}
			products[i].negative = products[i].negative != (unit.Sign() < 0)
			for _, f := range factors {
				if f.mult%2 == 0 {
					continue
				}
				switch s.sign(f.poly, 0) {
				case 1:
				case -1:
					products[i].negative = !products[i].negative
				default:
					text, _ := f.poly.format(s.g)
					if _, ok := index[text]; !ok {
						index[text] = len(index)
					}
					products[i].open = append(products[i].open, index[text])
				}
			}
		}
	}
	if len(index) > maxFactors {
		return false, false, fmt.Errorf("the signs of %d factors are open", len(index))
	}
	always, never = true, true
	for signs := range 1 << len(index) {
		sum := int64(0)
		for i, p := range products {
			negative := p.negative
			for _, k := range p.open {
				negative = negative != (signs>>k&1 == 1)
			}
			if negative {
				sum += powers[i]
			}
		}
		always, never = always && sum == 0, never && sum != 0
	}
	return always, never, nil
}

func spIsLogarithm(e ast.Expr) bool {
	call, ok := e.(*ast.CallExpr)
	return ok && call.Callee.Name == "log"
}
