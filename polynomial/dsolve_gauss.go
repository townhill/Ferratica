package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// Two independent solutions of the hypergeometric equation
//
//	x*(1-x)*w'' + (c-(a+b+1)*x)*w' - a*b*w = 0
//
// when c is an integer. For other c, F(a,b;c;x) and x^(1-c)*F(a-c+1,b-c+1;2-c;x) are independent (DLMF 15.10.2,
// 15.10.3). At c = 1 the two are equal, and at another integer one of them may not exist (DLMF 15.2.1), so other pairs
// are tried, in this order:
//
//   - an elementary solution and the one that reduction of order gives from it (gaussElementarySolution);
//   - F(a,b;c;x) and F(a,b;a+b+1-c;1-x) (DLMF 15.10.11, 15.10.13). Their Wronskian is a multiple of
//     Gamma(c)*Gamma(a+b+1-c)/(Gamma(a)*Gamma(b)) (15.10.17 with 15.10.21), so they are independent unless a or b is
//     0 or a negative integer, which is a case with an elementary solution;
//   - for c = 0, -1, ..., x^(1-c)*F(a-c+1,b-c+1;2-c;x) and F(a,b;a+b+1-c;1-x).
//
// Each pair is put into the equation and its Wronskian is tested before it is used.

// gaussTwo is Hypergeometric2F1(a,b,c,z) as text.
func gaussTwo(a, b, c, z string) string {
	return "Hypergeometric2F1(" + a + "," + b + "," + c + "," + z + ")"
}

// gaussElementaryForm is x^Alpha*(1-x)^Beta*P(x).
type gaussElementaryForm struct {
	Alpha, Beta *big.Rat
	P           string // a polynomial in x or in 1-x
}

// nonPositiveInteger reads -r for an integer r <= 0.
func nonPositiveInteger(r *big.Rat) (int, bool) {
	if !r.IsInt() || r.Sign() > 0 || !r.Num().IsInt64() || r.Num().Int64() < -200 {
		return 0, false
	}
	return int(-r.Num().Int64()), true
}

// gaussPolynomialText is F(a,b;c;z) when its series ends before c+k = 0 does.
func gaussPolynomialText(a, b, c *big.Rat, z string) (string, bool) {
	n, ok := nonPositiveInteger(a)
	if m, other := nonPositiveInteger(b); other && (!ok || m < n) {
		n, ok = m, true
	}
	if !ok {
		return "", false
	}
	if m, bad := nonPositiveInteger(c); bad && m < n {
		return "", false
	}
	var terms []string
	coefficient := big.NewRat(1, 1)
	for k := 0; k <= n; k++ {
		switch text := "(" + formatRat(coefficient) + ")"; k {
		case 0:
			terms = append(terms, text)
		default:
			terms = append(terms, text+"*("+z+")^"+big.NewInt(int64(k)).String())
		}
		at := func(p *big.Rat) *big.Rat { return new(big.Rat).Add(p, big.NewRat(int64(k), 1)) }
		if k < n {
			coefficient.Mul(coefficient, new(big.Rat).Mul(at(a), at(b)))
			coefficient.Quo(coefficient, new(big.Rat).Mul(at(c), big.NewRat(int64(k+1), 1)))
		}
	}
	return strings.Join(terms, " + "), true
}

// gaussElementarySolution is a solution x^alpha*(1-x)^beta*(polynomial), which exists when one of a, b, c-a and c-b is an
// integer. The candidates are the solutions of Kummer at 0 and at 1 (DLMF 15.10.11-15.10.14) whose series ends.
func gaussElementarySolution(a, b, c *big.Rat, variable string) (*gaussElementaryForm, bool) {
	sum := func(rs ...*big.Rat) *big.Rat {
		out := new(big.Rat)
		for _, r := range rs {
			out.Add(out, r)
		}
		return out
	}
	neg := func(r *big.Rat) *big.Rat { return new(big.Rat).Neg(r) }
	one, two := big.NewRat(1, 1), big.NewRat(2, 1)
	// The four solutions at the point z = 0 of the equation with lower parameter d, times powers of z and 1-z.
	at := func(d *big.Rat, z string) (p, q *big.Rat, poly string, ok bool) {
		e := sum(d, neg(a), neg(b)) // the exponent of 1-z
		for _, k := range []struct{ p, q, a, b, d *big.Rat }{
			{new(big.Rat), new(big.Rat), a, b, d},
			{new(big.Rat), e, sum(d, neg(a)), sum(d, neg(b)), d},
			{sum(one, neg(d)), new(big.Rat), sum(a, one, neg(d)), sum(b, one, neg(d)), sum(two, neg(d))},
			{sum(one, neg(d)), e, sum(one, neg(a)), sum(one, neg(b)), sum(two, neg(d))},
		} {
			if text, found := gaussPolynomialText(k.a, k.b, k.d, z); found {
				return k.p, k.q, text, true
			}
		}
		return nil, nil, "", false
	}
	if p, q, poly, ok := at(c, variable); ok {
		return &gaussElementaryForm{Alpha: p, Beta: q, P: poly}, true
	}
	if q, p, poly, ok := at(sum(a, b, one, neg(c)), "1-"+variable); ok {
		return &gaussElementaryForm{Alpha: p, Beta: q, P: poly}, true
	}
	return nil, false
}

// gaussElementaryPair is the elementary solution y1 with y2 = y1*int(W/y1^2), W = x^(-c)*(1-x)^(c-a-b-1).
func gaussElementaryPair(a, b, c *big.Rat, variable string) ([]string, bool) {
	form, ok := gaussElementarySolution(a, b, c, variable)
	if !ok {
		return nil, false
	}
	power := func(base string, e *big.Rat) string {
		if e.Sign() == 0 {
			return "1"
		}
		return base + "^(" + formatRat(e) + ")"
	}
	product := func(factors ...string) string {
		var kept []string
		for _, f := range factors {
			if f != "1" {
				kept = append(kept, f)
			}
		}
		if len(kept) == 0 {
			return "1"
		}
		return strings.Join(kept, "*")
	}
	p := dsolveClean(form.P, variable)
	if p != "1" {
		p = "(" + p + ")"
	}
	first := product(power(variable, form.Alpha), power("(1-"+variable+")", form.Beta), p)
	twice := func(r *big.Rat) *big.Rat { return new(big.Rat).Add(r, r) }
	ex := new(big.Rat).Neg(new(big.Rat).Add(c, twice(form.Alpha)))
	e1 := new(big.Rat).Sub(c, new(big.Rat).Add(a, b))
	e1.Sub(e1, big.NewRat(1, 1)).Sub(e1, twice(form.Beta))
	integrand := product(power(variable, ex), power("(1-"+variable+")", e1))
	if p != "1" {
		integrand += "/" + p + "^2"
	}
	integral, ok := dsolveAntiderivative(integrand, variable)
	if !ok {
		return nil, false
	}
	integral = logOfReversedFactor(integral, variable)
	second := product(first, "("+integral+")")
	if simple, err := SimplifyAutoString(second); err == nil && len(simple) < len(second) {
		second = simple
	}
	return []string{first, dsolveWrapSumOnly(second)}, true
}

// logOfReversedFactor writes log(x-1) as log(1-x), which differs by a constant and is real on (0, 1), between the
// singular points of the equation. log(x/(x-1)) is written with log(x) and log(1-x) for the same reason.
func logOfReversedFactor(text, variable string) string {
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return text
	}
	reversed := func(e ast.Expr) bool { return dsolveExprIsZero("("+ast.Format(e)+")-("+variable+"-1)", variable) }
	flipped := func() ast.Expr {
		return ast.NewCall("log", ast.NewSub(ast.NewNumberLiteral(big.NewRat(1, 1)), &ast.Symbol{Name: variable}))
	}
	var walk func(e ast.Expr) ast.Expr
	walk = func(e ast.Expr) ast.Expr {
		switch n := e.(type) {
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: walk(n.Expr)}
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: n.Op, Left: walk(n.Left), Right: walk(n.Right)}
		case *ast.CallExpr:
			if n.Callee == nil || n.Callee.Name != "log" || len(n.Args) != 1 {
				return e
			}
			if reversed(n.Args[0]) {
				return flipped()
			}
			if q, ok := n.Args[0].(*ast.BinaryExpr); ok && q.Op == ast.BinaryDiv {
				up, down := ast.Expr(ast.NewCall("log", q.Left)), ast.Expr(ast.NewCall("log", q.Right))
				if reversed(q.Left) {
					up = flipped()
				}
				if reversed(q.Right) {
					down = flipped()
				}
				return ast.NewSub(up, down)
			}
		}
		return e
	}
	return ast.Format(walk(parsed))
}

// gaussSolutionBasis is a pair of independent solutions for an integer c, with what it needs of the symbols in a and b.
// verified puts a pair into the equation and tests its Wronskian.
func gaussSolutionBasis(al specialODEAlg, a, b string, c *big.Rat, variable string, verified func([]string) bool) (basis, conditions []string, ok bool) {
	cText := formatRat(c)
	shift := func(r string) string { return al.S("(" + r + ")-(" + cText + ")+1") }
	exponent := new(big.Rat).Sub(big.NewRat(1, 1), c)
	atOneLower := al.S("(" + a + ")+(" + b + ")+(" + formatRat(exponent) + ")")
	first := gaussTwo(a, b, cText, variable)
	atOne := gaussTwo(a, b, atOneLower, "1-"+variable)
	second := gaussTwo(shift(a), shift(b), formatRat(new(big.Rat).Add(exponent, big.NewRat(1, 1))), variable)
	if exponent.Sign() != 0 {
		second = variable + "^(" + formatRat(exponent) + ")*" + second
	}
	ra, okA := specialODERat(a)
	rb, okB := specialODERat(b)
	if !okA || !okB {
		for _, p := range []string{a, b, atOneLower} {
			if parsed, err := parseStandaloneExpr(p); err == nil && standaloneExprHasFreeSymbols(parsed) {
				conditions = append(conditions, p+" is not 0, -1, -2, ...")
			}
		}
	}
	pairs := []func() ([]string, bool){
		func() ([]string, bool) { return []string{first, second}, true },
		func() ([]string, bool) {
			if !okA || !okB {
				return nil, false
			}
			return gaussElementaryPair(ra, rb, c, variable)
		},
		func() ([]string, bool) { return []string{first, atOne}, true },
		func() ([]string, bool) { return []string{second, atOne}, true },
	}
	for _, pair := range pairs {
		if basis, ok := pair(); ok && verified(basis) {
			return basis, conditions, true
		}
	}
	return nil, nil, false
}

// dsolveVerifiedBasis reports that the functions of basis are independent solutions of the equation of ctx.
func dsolveVerifiedBasis(ctx dsolveContext, basis []string) bool {
	general := dsolveCCLinearCombination(basis)
	return dsolveCheckSolution(ctx.Residual, ctx.DepName, ctx.Variable, general, nil) == nil &&
		dsolveCheckIndependent(general, ctx.Variable, len(basis)) == nil
}

// specialODEHasSymbols reports that the text has a symbol without a value.
func specialODEHasSymbols(text string) bool {
	parsed, err := parseStandaloneExpr(text)
	return err == nil && standaloneExprHasFreeSymbols(parsed)
}

// dsolveSolveGaussAtLowC solves the hypergeometric equation for c = 0, -1, ... and rational a and b, where Hypergeometric2F1(a,b,c,x)
// does not exist.
func dsolveSolveGaussAtLowC(ctx dsolveContext, part dsolveLinearComponent, classifyOnly bool) (string, bool) {
	if !symbolicIsZero(dsolveFreeText(part, ctx.Variable)) {
		return "", false
	}
	al := specialODEAlg{variable: ctx.Variable}
	m, ok := specialODEReadGauss(al, odeExprOrZero(part.coeffs[2]), odeExprOrZero(part.coeffs[1]), odeExprOrZero(part.coeffs[0]), ctx.Variable)
	if !ok {
		return "", false
	}
	c, okC := specialODERat(m.C)
	_, okA := specialODERat(m.A)
	_, okB := specialODERat(m.B)
	if !okA || !okB || !okC || !c.IsInt() || c.Sign() > 0 {
		return "", false
	}
	fields := []string{"type = gauss_hypergeometric", "order = 2", "linear = true", "parameters = a = " + m.A + ", b = " + m.B + ", c = " + m.C}
	if classifyOnly {
		return formatBlumFields(append(fields, "solution = not_requested")...), true
	}
	basis, _, ok := gaussSolutionBasis(al, m.A, m.B, c, ctx.Variable, func(pair []string) bool { return dsolveVerifiedBasis(ctx, pair) })
	if !ok {
		return "", false
	}
	return formatBlumFields(append(fields, "general_solution = "+ctx.DepName+" = "+dsolveConst+"*"+basis[0]+" + "+dsolveConstTwo+"*"+basis[1])...), true
}
