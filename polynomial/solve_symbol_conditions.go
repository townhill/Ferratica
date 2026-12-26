package polynomial

import (
	"fmt"
	"math/big"
	"math/cmplx"
	"slices"
	"strings"

	"ferratica/ast"
)

// What a solution needs of the symbols of the equation.
//
// The equation f = 0 is solved by clearing the denominators of f. That step is an equivalence where no
// divisor of f vanishes, so with symbols in the equation the check of a candidate is exact: each divisor
// is written at the candidate, as a quotient of polynomials in the symbols. A numerator that is 0
// identically drops the candidate (x = a for (x^2-a^2)/(x-a) = 0), and the factors of any other are
// conditions, "a != 0". The divisors of the candidate itself give conditions the same way: b/a solves
// a*x = b for a != 0.

//
// Where the unknown is only in one function, as in 1/sin(x) = a, the divisors are written at the value 1/a
// of that function, not at the solution arcsin(1/a) + 2*n*pi (eqSolver.kernelConditions).

// solveSymbolLeaf admits symbols, and functions and powers without a rational value as generators.
func solveSymbolLeaf(g *spGens) spLeaf {
	return func(e ast.Expr) (*spPoly, bool, error) {
		kernel := false
		switch n := e.(type) {
		case *ast.CallExpr:
			kernel = true
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow {
				_, small := spSmallInteger(n.Right)
				kernel = !small
			}
		case *ast.UnaryExpr:
		default:
			p, err := spFromAST(e, g, false)
			return p, true, err
		}
		if !kernel {
			return nil, false, nil
		}
		gi, err := g.intern(ast.Format(e), false, exAtomic(ast.Format(e)))
		if err != nil {
			return nil, true, err
		}
		return spGen(gi), true, nil
	}
}

// solveDivisors lists what f divides by, and what else must not vanish for f to have a value: the guards
// that the unknown is in, without those settled already, and the divisors in the symbols alone.
func solveDivisors(f ast.Expr, guards, settled []string, x string) ([]ast.Expr, error) {
	var out []ast.Expr
	for _, d := range systemDivisors(f) {
		if !containsVariable(d, x) {
			out = append(out, d)
		}
	}
	for _, text := range guards {
		if slices.Contains(settled, text) {
			continue
		}
		d, err := parseStandaloneExpr(text)
		if err != nil {
			return nil, err
		}
		out = append(out, d)
	}
	return out, nil
}

// kernelConditions writes the guards of the equation with the functions of the unknown x replaced by their
// values: replace gives the value of a function, or its argument unchanged. settled are the guards that
// this decides.
func (s *eqSolver) kernelConditions(replace func(ast.Expr) ast.Expr, x string) (conditions, settled []string, keep bool, err error) {
	for _, text := range s.guards {
		d, err := parseStandaloneExpr(text)
		if err != nil {
			return nil, nil, false, err
		}
		d = mapExprAST(normalizeForSolve(d, x), replace)
		if containsVariable(d, x) {
			continue
		}
		own, zero, err := nonzeroConditions(d, nil)
		if err != nil || zero {
			return nil, nil, false, err
		}
		conditions, settled = append(conditions, own...), append(settled, text)
	}
	return conditions, settled, true, nil
}

// symbolConditions gives the conditions under which candidate solves the equation whose divisors are
// given. keep is false when a divisor is 0 there for all values of the symbols. The arguments of the
// logarithms in the candidate are not 0 either. signs is nil when the symbols need not be real.
func symbolConditions(divisors []ast.Expr, x, candidate string, signs *solveSigns) (conditions []string, keep bool, err error) {
	at, err := parseStandaloneExpr(candidate)
	if err != nil {
		return nil, false, err
	}
	add := func(e ast.Expr) (bool, error) {
		own, zero, err := nonzeroConditions(e, signs)
		if err != nil || zero {
			return false, err
		}
		for _, c := range own {
			if !slices.Contains(conditions, c) {
				conditions = append(conditions, c)
			}
		}
		return true, nil
	}
	needed := systemDivisors(at)
	mapExprAST(at, func(n ast.Expr) ast.Expr {
		if spIsLogarithm(n) {
			needed = append(needed, n.(*ast.CallExpr).Args[0])
		}
		return n
	})
	for _, d := range append(needed, divisors...) {
		if containsVariable(d, x) {
			d = substituteSymbolAST(d, x, at)
		}
		if ok, err := add(d); err != nil || !ok {
			return nil, false, err
		}
	}
	return conditions, true, nil
}

// nonzeroConditions says when e is not 0: always (no condition), never (zero), or where every factor of its
// numerator is not 0. With signs the symbols are real: a factor that is positive then needs no condition,
// and exp(u) != 1 is u != 0.
func nonzeroConditions(e ast.Expr, signs *solveSigns) (conditions []string, zero bool, err error) {
	g := newSpGens()
	frac, err := spFractionFromAST(e, solveSymbolLeaf(g))
	if err != nil {
		if strings.Contains(err.Error(), "division by zero") {
			return nil, true, nil
		}
		return nil, false, fmt.Errorf("%w: whether %s is 0 is not decided (%v)", ErrSolveDeclined, ast.Format(e), err)
	}
	num, _ := spCancelCommonFactor(reduceSquareRoots(frac.num, g), frac.den, g)
	if num.isZero() {
		return nil, true, nil
	}
	if text, _ := num.format(g); !nonzeroSomewhere(text) {
		return nil, false, fmt.Errorf("%w: whether %s is 0 is not decided", ErrSolveDeclined, text)
	}
	factors, err := exFactorize(num, g, exConditionFactorBudget)
	if err != nil {
		factors = []spPolyFactor{{poly: num, mult: 1}}
	}
	for _, f := range factors {
		text, _ := f.poly.format(g)
		if symbols, _, err := ExprSymbolsString(text); err == nil && len(symbols) == 0 {
			continue // a number, and it is not 0, since the product is not
		}
		if name, ok := strings.CutPrefix(text, "exp("); ok && matchingEnd(name) == len(name)-1 {
			continue
		}
		if gi, ok := spSingleGenerator(f.poly); ok { // sqrt(r) is 0 where r is
			if r, ok := squareRootGenerator(g, gi); ok {
				radicand, _ := r.num.format(g)
				if e, err := parseStandaloneExpr(radicand); err == nil {
					if own, zero, err := nonzeroConditions(e, signs); err == nil && !zero {
						conditions = append(conditions, own...)
						continue
					}
				}
			}
		}
		if signs != nil {
			if e, err := parseStandaloneExpr(text); err == nil {
				if u, ok := exponentialMinusOne(f.poly, g); ok {
					own, _, err := nonzeroConditions(u, signs)
					if err == nil {
						conditions = append(conditions, own...)
						continue
					}
				}
				if signs.never(e) {
					continue
				}
			}
		}
		conditions = append(conditions, notZeroText(f.poly, g))
	}
	return conditions, false, nil
}

// spSingleGenerator reads p as one generator.
func spSingleGenerator(p *spPoly) (int, bool) {
	for k := range p.terms {
		if idx, exp := spKeyPairs(k); len(p.terms) == 1 && len(idx) == 1 && exp[0] == 1 {
			return idx[0], true
		}
	}
	return 0, false
}

// exponentialMinusOne reads p = exp(u) - 1.
func exponentialMinusOne(p *spPoly, g *spGens) (ast.Expr, bool) {
	number := p.terms[""]
	if len(p.terms) != 2 || number == nil {
		return nil, false
	}
	for k, c := range p.terms {
		idx, exp := spKeyPairs(k)
		if k == "" {
			continue
		}
		if len(idx) != 1 || exp[0] != 1 || new(big.Int).Add(c, number).Sign() != 0 {
			return nil, false
		}
		if e, err := parseStandaloneExpr(g.names[idx[0]]); err == nil {
			if call, ok := e.(*ast.CallExpr); ok && call.Callee.Name == "exp" && len(call.Args) == 1 {
				return call.Args[0], true
			}
		}
	}
	return nil, false
}

// reduceSquareRoots replaces sqrt(r)^2 by r in the numerator p of a fraction, times a power of the
// denominator of r, which is not 0 where the root has a value.
func reduceSquareRoots(p *spPoly, g *spGens) *spPoly {
	for gi := range g.names {
		r, ok := squareRootGenerator(g, gi)
		if !ok {
			continue
		}
		parts, degree := spCoefficientsIn(p, gi)
		if degree < 2 {
			continue
		}
		out := spZero()
		for d, c := range parts {
			for _, factor := range []struct {
				of *spPoly
				n  int
			}{{r.num, d / 2}, {r.den, degree/2 - d/2}, {spGen(gi), d % 2}} {
				power, err := factor.of.pow(factor.n)
				if err != nil {
					return p
				}
				if c, err = c.mul(power); err != nil {
					return p
				}
			}
			out = out.add(c, 1)
		}
		p = out
	}
	return p
}

// squareRootGenerator reads the generator gi as sqrt(r).
func squareRootGenerator(g *spGens, gi int) (*spFraction, bool) {
	inner, ok := strings.CutPrefix(g.names[gi], "sqrt(")
	if !ok || matchingEnd(inner) != len(inner)-1 {
		return nil, false
	}
	radicand, err := parseStandaloneExpr(inner[:len(inner)-1])
	if err != nil {
		return nil, false
	}
	r, err := spFractionFromAST(radicand, solveSymbolLeaf(g))
	return r, err == nil
}

// flipNegativeQuotient writes -a/(b - c) as a/(c - b).
func flipNegativeQuotient(text string) string {
	e, err := parseStandaloneExpr(text)
	if err != nil || !strings.HasPrefix(text, "-") {
		return text
	}
	quotient, ok := e.(*ast.BinaryExpr)
	if minus, negated := e.(*ast.UnaryExpr); negated && minus.Op == ast.UnaryMinus {
		quotient, ok = minus.Expr.(*ast.BinaryExpr)
	}
	if !ok || quotient.Op != ast.BinaryDiv {
		return text
	}
	difference, ok := quotient.Right.(*ast.BinaryExpr)
	if !ok || difference.Op != ast.BinarySub {
		return text
	}
	if _, single := difference.Left.(*ast.BinaryExpr); single && difference.Left.(*ast.BinaryExpr).Op != ast.BinaryMul && difference.Left.(*ast.BinaryExpr).Op != ast.BinaryPow {
		return text
	}
	divisor := "/(" + ast.Format(difference) + ")"
	at := strings.LastIndex(text, "/(")
	if at < 0 || strings.ReplaceAll(text[at:], " ", "") != strings.ReplaceAll(divisor, " ", "") {
		return text
	}
	numerator := text[1:at]
	if e, err := parseStandaloneExpr(text[:at]); err != nil || !negatedProduct(e) {
		return text
	}
	return numerator + "/(" + ast.Format(difference.Right) + " - " + ast.Format(difference.Left) + ")"
}

func negatedProduct(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		b, ok := n.Expr.(*ast.BinaryExpr)
		return !ok || b.Op == ast.BinaryMul || b.Op == ast.BinaryPow
	case *ast.BinaryExpr:
		return n.Op == ast.BinaryMul && negatedProduct(n.Left)
	}
	return false
}

// matchingEnd is the index of the parenthesis that closes one opened before text, or -1.
func matchingEnd(text string) int {
	depth := 1
	for i, r := range text {
		switch r {
		case '(':
			depth++
		case ')':
			if depth--; depth == 0 {
				return i
			}
		}
	}
	return -1
}

// nonzeroSomewhere reports that text is clearly different from 0 at one of a few real points.
func nonzeroSomewhere(text string) bool {
	symbols, _, err := ExprSymbolsString(text)
	if err != nil {
		return false
	}
	for _, sign := range []complex128{1, -1} {
		at := dsolveGenericBindings("", text)
		for _, s := range symbols {
			at[s] *= sign
		}
		if v, ok := systemValue(text, at); ok && !cmplx.IsNaN(v) && cmplx.Abs(v) > 1e-10 {
			return true
		}
	}
	return false
}

// notZeroText writes p != 0: "c != 1" for a difference of two terms, else "a + b + c != 0".
func notZeroText(p *spPoly, g *spGens) string {
	text, terms := p.format(g)
	if terms != 2 {
		return text + " != 0"
	}
	one := big.NewInt(1)
	var sides [2]string // the positive term, the negative one
	for k, c := range p.terms {
		term := &spPoly{terms: map[string]*big.Int{k: new(big.Int).Abs(c)}, den: one}
		side := 0
		if c.Sign() < 0 {
			side = 1
		}
		if sides[side] != "" { // a sum: only the number changes sides, unless the rest is a square
			number, ok := p.terms[""]
			if !ok || spEvenPowers(p) {
				return text + " != 0"
			}
			rest := p.clone()
			delete(rest.terms, "")
			if number.Sign() < 0 {
				rest = rest.neg()
			}
			left, _ := rest.format(g)
			return left + " != -" + new(big.Int).Abs(number).String()
		}
		sides[side], _ = term.format(g)
	}
	if number, ok := p.terms[""]; ok && number.Sign() > 0 || !ok && sides[0] > sides[1] {
		sides[0], sides[1] = sides[1], sides[0]
	}
	return sides[0] + " != " + sides[1]
}

func spEvenPowers(p *spPoly) bool {
	for k := range p.terms {
		_, exp := spKeyPairs(k)
		for _, e := range exp {
			if e%2 != 0 {
				return false
			}
		}
	}
	return true
}
