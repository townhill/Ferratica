package polynomial

// Rational functions with the pole pair u = +-i times a radical of a parametric quadratic (RUBI 4.3.4 /
// 4.4.9, batch 13).
//
// The tangent chart maps tan(theta)^m / (a + b*tan(theta) + c*tan(theta)^2)^(k/2) to
//
//	h(u) = u^m / (beta * (1+u^2) * (a + b*u + c*u^2)^(k/2)),
//
// a rational function of u and sqrt(Q), Q = a + b*u + c*u^2 with symbolic coefficients. Its residues at
// the poles u = +-i involve sqrt(Q(+-i)) = sqrt(a - c +- i*b), so the exact core needs a quartic constant
// field over Q(a, b, c), and the symbolic Euler fallback ran for minutes. The pole pair is free of the
// parameters, so it is split off exactly instead.
//
// THEOREM. Write h = A(u)/sqrt(Q(u)) with A rational, and A = A0 + (gamma*u + delta)/(u^2+1) where the
// denominator of A0 is coprime to u^2+1 (partial fractions over Q(params); gamma*i + delta = num(i)/S(i) for
// A = num/((u^2+1) S), computed by reducing num and S modulo u^2+1). For a root r of u^2+1 with Q(r) != 0
// and any fixed s with s^2 = Q(r),
//
//	d/du [ -(1/s) * log( (2 Q(r) + Q'(r) (u-r) + 2 s sqrt(Q(u))) / (u - r) ) ] = 1 / ((u - r) sqrt(Q(u)))
//
// (the substitution v = 1/(u - r); the identity is algebraic in s and sqrt(Q(u)), so it holds for the
// principal sqrt(Q(u)) of the integrand and any branch of s, and the logarithm's branch does not affect the
// derivative). With (gamma*u + delta)/(u^2+1) = c_i/(u - i) + c_{-i}/(u + i), c_r = (gamma*r + delta)/(2r),
//
//	int h du = int A0/sqrt(Q) du + c_i F(i) + c_{-i} F(-i).
//
// int A0/sqrt(Q) has only the real poles of A0 and is integrated by the pipeline.
//
// HYPOTHESES AND WHERE CHECKED. The integrand is a product of integer powers of polynomials in u (with
// parameter coefficients) and exactly one half-integer power of a polynomial Q of degree 2 in u; the
// denominator of A contains u^2+1 exactly once (a factor c*(1+u^2)) and S(i) != 0 (s0^2 + s1^2 is a nonzero
// polynomial); all arithmetic is exact over Q[params] (oddParityPoly; u^2+1 is monic, so the division is
// exact). A decline is "not handled".
//
// ACCEPTANCE. The assembled answer is returned only when the branch-aware complex-AD certificate certifies it
// against the integrand (verifyHypergeometricAnswerByComplexAD, parameters bound to several values).

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// tryIntegrateQuadraticRadicalImaginaryPoles integrates A(u)/sqrt(Q(u)) with a simple pole pair u = +-i in A
// by the partial-fraction split of the file comment. (_, false) means "not handled".
func tryIntegrateQuadraticRadicalImaginaryPoles(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" || containsTrigCall(expr) || astMentionsImaginaryUnit(expr) {
		return "", false
	}
	nums, dens, sign := collectMulFactors(cloneExprAST(expr))
	type pf struct {
		p    oddParityPoly
		mult int
	}
	var numF, denF []pf
	var radical oddParityPoly
	var radicalAST ast.Expr
	radicalExp := (*big.Rat)(nil)
	addFactor := func(f ast.Expr, inDen bool) bool {
		base, exp := f, big.NewRat(1, 1)
		switch n := f.(type) {
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow {
				r, ok := extractSimpleRationalLiteral(n.Right)
				if !ok {
					return false
				}
				base, exp = n.Left, r
			}
		case *ast.CallExpr:
			if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 {
				base, exp = n.Args[0], big.NewRat(1, 2)
			} else {
				return false
			}
		}
		if inDen {
			exp = new(big.Rat).Neg(exp)
		}
		if !oddParityIsPolynomialTree(base) {
			return false
		}
		p, ok := oddParityToPoly(base)
		if !ok {
			return false
		}
		if !exp.IsInt() {
			if !new(big.Rat).Mul(exp, big.NewRat(2, 1)).IsInt() || radical != nil {
				return false
			}
			if oddParityMaxDegree(p, variable) != 2 {
				return false
			}
			radical, radicalAST, radicalExp = p, base, exp
			return true
		}
		k := exp.Num().Int64()
		if !exp.Num().IsInt64() || k > 12 || k < -12 {
			return false
		}
		switch {
		case k > 0:
			numF = append(numF, pf{p, int(k)})
		case k < 0:
			denF = append(denF, pf{p, int(-k)})
		}
		return true
	}
	for _, f := range nums {
		if !addFactor(f, false) {
			return "", false
		}
	}
	for _, f := range dens {
		if !addFactor(f, true) {
			return "", false
		}
	}
	if radical == nil {
		return "", false
	}
	// An even quadratic a + c*u^2 is the even-quadratic routes' family (R(u^2) descent, the u^2 pullback of an
	// odd integrand), which give real-form answers; this route is for the general a + b*u + c*u^2.
	if len(oddParityCoefficient(radical, variable, 1)) == 0 {
		return "", false
	}
	// A numeric quadratic keeps the established routes, whose conjugate-pair log parts are folded into real
	// arctan/log forms (tryFormatBiquadraticResidueRealForm, TestBiquadraticCubicArgRealForm:
	// sqrt(2+2*t+t^2)/(1+t^2)); the complex-log closed form is for the parametric quadratics, where the exact
	// core needs a quartic constant field.
	if !oddParityPolyHasSymbol(radical, variable) {
		return "", false
	}
	// A = R * Q^(p + 1/2): the integer power m of Q joins the numerator or the denominator.
	m := new(big.Rat).Add(radicalExp, big.NewRat(1, 2))
	if !m.IsInt() {
		return "", false
	}
	if mi := m.Num().Int64(); mi > 0 {
		numF = append(numF, pf{radical, int(mi)})
	} else if mi < 0 {
		denF = append(denF, pf{radical, int(-mi)})
	}
	// Exactly one denominator factor proportional to 1 + u^2.
	onePlusU2 := oddParityPoly{}
	onePlusU2.addTerm("", big.NewRat(1, 1))
	onePlusU2.addTerm(variable+"^2", big.NewRat(1, 1))
	pairIdx := -1
	var pairScale *big.Rat
	for i, f := range denF {
		if c, ok := oddParityProportional(f.p, onePlusU2); ok {
			if pairIdx >= 0 || f.mult != 1 {
				return "", false
			}
			pairIdx, pairScale = i, c
		}
	}
	if pairIdx < 0 {
		return "", false
	}
	one := oddParityPoly{"": big.NewRat(1, 1)}
	pow := func(p oddParityPoly, k int) oddParityPoly {
		out := one
		for i := 0; i < k; i++ {
			out = oddParityPolyMul(out, p)
		}
		return out
	}
	num := one
	for _, f := range numF {
		num = oddParityPolyMul(num, pow(f.p, f.mult))
	}
	// S = (the other denominator factors) * pairScale, so that den = (1+u^2) * S.
	S := oddParityPoly{"": new(big.Rat).Set(pairScale)}
	for i, f := range denF {
		if i == pairIdx {
			continue
		}
		S = oddParityPolyMul(S, pow(f.p, f.mult))
	}
	n0, n1 := oddParityReduceModUSquaredPlusOne(num, variable)
	s0, s1 := oddParityReduceModUSquaredPlusOne(S, variable)
	norm := oddParityPolyAdd(oddParityPolyMul(s0, s0), oddParityPolyMul(s1, s1), false)
	if len(norm) == 0 {
		return "", false // S vanishes at +-i
	}
	// gamma' = n1 s0 - n0 s1, delta' = n0 s0 + n1 s1 (gamma = gamma'/norm, delta = delta'/norm).
	gammaP := oddParityPolyAdd(oddParityPolyMul(n1, s0), oddParityPolyMul(n0, s1), true)
	deltaP := oddParityPolyAdd(oddParityPolyMul(n0, s0), oddParityPolyMul(n1, s1), false)
	// A0 = (num*norm - (gamma' u + delta') S) / ((1+u^2) * norm * S); the numerator is divisible by 1+u^2.
	uPoly := oddParityPoly{variable + "^1": big.NewRat(1, 1)}
	lin := oddParityPolyAdd(oddParityPolyMul(gammaP, uPoly), deltaP, false)
	n0Full := oddParityPolyAdd(oddParityPolyMul(num, norm), oddParityPolyMul(lin, S), true)
	quot, ok := oddParityDivideByUSquaredPlusOne(n0Full, variable)
	if !ok {
		return "", false
	}
	toAST := func(p oddParityPoly) ast.Expr { return oddParityPolyToAST(p, variable) }
	sqrtQ := ast.NewCall("sqrt", cloneExprAST(radicalAST))
	signed := func(e ast.Expr) ast.Expr {
		if sign < 0 {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: e}
		}
		return e
	}

	// int A0/sqrt(Q) du by the pipeline (skipped when A0 = 0).
	var inner ast.Expr
	params := collectFreeParams(expr, variable)
	if len(quot) > 0 {
		// S written as its factors (pairScale times the other denominator factors), so that the remainder
		// reaches the Ostrogradsky route (integrate_sqrt_quadratic_ostrogradsky.go) as N/(u^k Q^m sqrt(Q)).
		sFactors := []ast.Expr{toAST(norm), ast.NewNumberLiteral(new(big.Rat).Set(pairScale))}
		for i, f := range denF {
			if i == pairIdx {
				continue
			}
			sFactors = append(sFactors, crsrIntPower(toAST(f.p), int64(f.mult)))
		}
		a0 := ast.NewDiv(toAST(quot), ast.NewMul(multiplyExprs(sFactors), sqrtQ))
		text := strings.TrimSpace(formatExpr(signed(a0)))
		outcome, err := integrateInnerOutcome(text, variable, params)
		// A core sqrt/log answer reports Status unsupported (its string verification is skipped) while
		// carrying the formula; the assembled answer is certified below either way.
		if err != nil || outcome == nil ||
			(outcome.Status != IntegrationStatusSuccess && outcome.Status != IntegrationStatusUnsupported) {
			return "", false
		}
		formatted := strings.TrimSpace(outcome.Formatted)
		if formatted == "" || isNonElementaryOutputString(formatted) || containsNonParserDisplayNotation(formatted) {
			return "", false
		}
		parsed, perr := parseStandaloneExpr(formatted)
		if perr != nil || parsed == nil {
			return "", false
		}
		inner = parsed
	}

	// c_r F(r) for r = +-i, with Q = q0 + q1 u + q2 u^2.
	q0, q1, q2 := oddParityCoefficient(radical, variable, 0), oddParityCoefficient(radical, variable, 1), oddParityCoefficient(radical, variable, 2)
	iu := trigEulerImaginaryUnit
	u := func() ast.Expr { return &ast.Symbol{Name: variable} }
	gammaA := ast.NewDiv(toAST(gammaP), toAST(norm))
	deltaA := ast.NewDiv(toAST(deltaP), toAST(norm))
	total := inner
	for _, sigma := range []int64{1, -1} {
		r := ast.Expr(ast.NewMul(ast.NewNumberLiteral(big.NewRat(sigma, 1)), iu()))
		// Q(r) = (q0 - q2) + sigma*q1*i, Q'(r) = q1 + 2*sigma*q2*i
		qr := ast.NewAdd(toAST(oddParityPolyAdd(q0, q2, true)), ast.NewMul(cloneExprAST(r), toAST(q1)))
		qpr := ast.NewAdd(toAST(q1), ast.NewMul(ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), cloneExprAST(r)), toAST(q2)))
		s := ast.NewCall("sqrt", cloneExprAST(qr))
		uMinusR := ast.NewSub(u(), cloneExprAST(r))
		arg := ast.NewDiv(
			ast.NewAdd(ast.NewAdd(ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), cloneExprAST(qr)),
				ast.NewMul(cloneExprAST(qpr), cloneExprAST(uMinusR))),
				ast.NewMul(ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), cloneExprAST(s)), cloneExprAST(sqrtQ))),
			cloneExprAST(uMinusR))
		F := ast.NewDiv(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewCall("log", arg)}, cloneExprAST(s))
		// c_r = (gamma*r + delta)/(2r)
		cr := ast.NewDiv(ast.NewAdd(ast.NewMul(cloneExprAST(gammaA), cloneExprAST(r)), cloneExprAST(deltaA)),
			ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), cloneExprAST(r)))
		term := signed(ast.NewMul(cr, F))
		if total == nil {
			total = term
		} else {
			total = ast.NewAdd(total, term)
		}
	}
	answer := strings.TrimSpace(formatExpr(total))
	if answer == "" {
		return "", false
	}
	integrand := strings.TrimSpace(formatExpr(expr))
	if !verifyHypergeometricAnswerByComplexAD(integrand, answer, variable).Certifies() {
		reportInnerEvidenceDecline("quadratic-radical-imaginary-poles", "complex-AD verification of the final answer did not certify", answer)
		return "", false
	}
	return answer, true
}

// oddParityMaxDegree is the largest exponent of v over the monomials of p.
func oddParityMaxDegree(p oddParityPoly, v string) int {
	d := 0
	for key := range p {
		if e := oddParityMonoFromKey(key)[v]; e > d {
			d = e
		}
	}
	return d
}

// oddParityCoefficient is the coefficient of v^k in p (a polynomial in the other symbols).
func oddParityCoefficient(p oddParityPoly, v string, k int) oddParityPoly {
	out := oddParityPoly{}
	for key, c := range p {
		m := oddParityMonoFromKey(key)
		if m[v] != k {
			continue
		}
		delete(m, v)
		out.addTerm(oddParityMonoKey(m), c)
	}
	return out
}

// oddParityProportional reports whether p = c*q for a nonzero rational number c.
func oddParityProportional(p, q oddParityPoly) (*big.Rat, bool) {
	if len(p) != len(q) || len(q) == 0 {
		return nil, false
	}
	var c *big.Rat
	for key, qc := range q {
		pc, ok := p[key]
		if !ok || qc.Sign() == 0 {
			return nil, false
		}
		r := new(big.Rat).Quo(pc, qc)
		if c == nil {
			c = r
		} else if c.Cmp(r) != 0 {
			return nil, false
		}
	}
	return c, c != nil && c.Sign() != 0
}

// oddParityReduceModUSquaredPlusOne reduces p modulo v^2 + 1: v^(2j) -> (-1)^j, v^(2j+1) -> (-1)^j v, and
// returns the coefficients (p0, p1) of the remainder p0 + p1*v.
func oddParityReduceModUSquaredPlusOne(p oddParityPoly, v string) (oddParityPoly, oddParityPoly) {
	p0, p1 := oddParityPoly{}, oddParityPoly{}
	for key, c := range p {
		m := oddParityMonoFromKey(key)
		d := m[v]
		delete(m, v)
		cc := new(big.Rat).Set(c)
		if (d/2)%2 != 0 {
			cc.Neg(cc)
		}
		if d%2 == 0 {
			p0.addTerm(oddParityMonoKey(m), cc)
		} else {
			p1.addTerm(oddParityMonoKey(m), cc)
		}
	}
	return p0, p1
}

// oddParityDivideByUSquaredPlusOne divides p by the monic v^2 + 1 exactly over Q[other symbols]; ok=false
// when the remainder is not zero.
func oddParityDivideByUSquaredPlusOne(p oddParityPoly, v string) (oddParityPoly, bool) {
	rem := oddParityPolyAdd(oddParityPoly{}, p, false)
	quot := oddParityPoly{}
	for guard := 0; guard < 400; guard++ {
		d := oddParityMaxDegree(rem, v)
		if len(rem) == 0 {
			return quot, true
		}
		if d < 2 {
			return nil, false
		}
		// the coefficient of v^d, moved down by v^(d-2)(v^2+1)
		lead := oddParityCoefficient(rem, v, d)
		shift := oddParityPoly{}
		if d-2 > 0 {
			shift.addTerm(v+"^"+itoaSmall(d-2), big.NewRat(1, 1))
		} else {
			shift.addTerm("", big.NewRat(1, 1))
		}
		t := oddParityPolyMul(lead, shift)
		quot = oddParityPolyAdd(quot, t, false)
		vsq := oddParityPoly{"": big.NewRat(1, 1)}
		vsq.addTerm(v+"^2", big.NewRat(1, 1))
		rem = oddParityPolyAdd(rem, oddParityPolyMul(t, vsq), true)
	}
	return nil, false
}

func itoaSmall(n int) string {
	return big.NewInt(int64(n)).String()
}

// oddParityPolyHasSymbol reports whether p mentions a symbol other than v.
func oddParityPolyHasSymbol(p oddParityPoly, v string) bool {
	for key := range p {
		for name := range oddParityMonoFromKey(key) {
			if name != v {
				return true
			}
		}
	}
	return false
}
