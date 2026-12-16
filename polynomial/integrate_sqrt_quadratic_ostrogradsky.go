package polynomial

// Ostrogradsky reduction for N(u) / (u^k * Q(u)^m * sqrt(Q(u))) with Q a parametric quadratic
// (Ferratica-d7e8o, RUBI batch 13).
//
// The real-pole remainders of the tangent-chart images of tan^m/(a+b*tan+c*tan^2)^(3/2) (the part
// int A0/sqrt(Q) of integrate_quadratic_radical_imaginary_poles.go) are N(u)/(u^k Q^m sqrt(Q)) with
// Q = q0 + q1*u + q2*u^2 symbolic. The exact core reaches them through a compositum and the symbolic Euler
// fallback, which took 28 s on (x^3+a*x+b)/(a+b*x+c*x^2)^(3/2) and minutes on the full remainders.
//
// THEOREM (Ostrogradsky's method for integrals of R(u) times a square root of a quadratic; Hermite
// reduction in the algebraic function field K(u, y), y^2 = Q, Bronstein Symbolic Integration I, section
// 2.2 for the rational case, Trager Ch. 4 for the algebraic one). Let Q be squarefree of degree 2, let
// r_1..r_s be rational poles with Q(r_i) != 0, T = prod (u - r_i)^(k_i), P = prod (u - r_i)^(k_i - 1),
// R = prod (u - r_i) and R_i = R/(u - r_i). The differential N/(T Q^m y) du has higher-order poles only over
// the r_i and over the ramified places (the roots of Q), and residues only over the r_i and infinity, so
//
//	int N/(T Q^m y) du = V(u) y / (P Q^m) + sum_i lambda_i int du/((u - r_i) y) + mu int du/y
//
// for a polynomial V and constants lambda_i, mu. Differentiating (y' = Q'/(2y)) and multiplying by T Q^m y
// gives the polynomial identity
//
//	N = V' Q R + (1/2 - m) V Q' R - V Q sum_i (k_i - 1) R_i + sum_i lambda_i Q^m P R_i + mu T Q^m,
//
// a linear system over Q(params) in the coefficients of V, the lambda_i and mu (no root of Q is ever
// needed). Its solution is unique: the V part vanishing means D(V y/(P Q^m)) = 0, impossible for V != 0
// since y is not rational. The transcendental pieces are closed forms for any branch of the constant roots
// (s_i^2 = Q(r_i), s2^2 = q2):
//
//	int du/((u - r) y) = -(1/s) log((2 Q(r) + Q'(r) (u - r) + 2 s y)/(u - r)),   int du/y = (1/s2) log(2 s2 y + 2 q2 u + q1).
//
// SCOPE. Q has symbolic coefficients and nonzero q0, q1, q2 (even and numeric quadratics keep the routes
// that already give their real-form answers); besides Q the denominator holds only linear factors with
// NUMERIC coefficients (rational poles, u^k among them), every other factor is free of u.
// ACCEPTANCE. The assembled answer must be certified by verifyHypergeometricAnswerByComplexAD against the
// integrand; a decline is "not handled".

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// tryIntegrateSqrtQuadraticOstrogradsky integrates N(u)/(u^k Q^m sqrt(Q)) by the reduction of the file
// comment. (_, false) means "not handled".
func tryIntegrateSqrtQuadraticOstrogradsky(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" || containsTrigCall(expr) || astMentionsImaginaryUnit(expr) {
		return "", false
	}
	nums, dens, sign := collectMulFactors(cloneExprAST(expr))
	var radical oddParityPoly
	var radicalAST ast.Expr
	var radicalExp *big.Rat
	num := oddParityPoly{"": big.NewRat(1, 1)}
	constNum, constDen := oddParityPoly{"": big.NewRat(1, 1)}, oddParityPoly{"": big.NewRat(1, 1)}
	type pole struct {
		r *big.Rat
		k int
	}
	var poles []*pole
	addPole := func(r *big.Rat, k int) {
		for _, p := range poles {
			if p.r.Cmp(r) == 0 {
				p.k += k
				return
			}
		}
		poles = append(poles, &pole{r: new(big.Rat).Set(r), k: k})
	}
	add := func(f ast.Expr, inDen bool) bool {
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
			if !new(big.Rat).Mul(exp, big.NewRat(2, 1)).IsInt() || radical != nil || oddParityMaxDegree(p, variable) != 2 {
				return false
			}
			radical, radicalAST, radicalExp = p, base, exp
			return true
		}
		if !exp.Num().IsInt64() {
			return false
		}
		e := int(exp.Num().Int64())
		if e > 16 || e < -16 {
			return false
		}
		if oddParityMaxDegree(p, variable) == 0 {
			// a factor free of u
			for i := 0; i < absInt(e); i++ {
				if e > 0 {
					constNum = oddParityPolyMul(constNum, p)
				} else {
					constDen = oddParityPolyMul(constDen, p)
				}
			}
			return true
		}
		if e < 0 {
			// besides Q only linear factors l1*u + l0 with NUMERIC coefficients may sit in the denominator:
			// (l1 u + l0)^(-e) = l1^(-e) (u - r)^(-e), r = -l0/l1 a rational pole
			if oddParityMaxDegree(p, variable) != 1 || oddParityPolyHasSymbol(p, variable) {
				return false
			}
			l1 := p[variable+"^1"]
			l0 := p[""]
			if l1 == nil || l1.Sign() == 0 {
				return false
			}
			r := new(big.Rat)
			if l0 != nil {
				r.Quo(l0, l1)
				r.Neg(r)
			}
			addPole(r, -e)
			for i := 0; i < -e; i++ {
				constDen = oddParityPolyMul(constDen, oddParityPoly{"": new(big.Rat).Set(l1)})
			}
			return true
		}
		for i := 0; i < e; i++ {
			num = oddParityPolyMul(num, p)
		}
		return true
	}
	// First pass: find the radical, so that integer powers of Q in the second pass join its exponent
	// (N/(Q^2 sqrt(Q)) arrives as separate factors Q^2 and sqrt(Q)).
	for _, list := range []struct {
		fs    []ast.Expr
		inDen bool
	}{{nums, false}, {dens, true}} {
		for _, f := range list.fs {
			if b, isPow := f.(*ast.BinaryExpr); isPow && b.Op == ast.BinaryPow {
				if r, ok := extractSimpleRationalLiteral(b.Right); ok && !r.IsInt() {
					if !add(f, list.inDen) {
						return "", false
					}
				}
			} else if c, isCall := f.(*ast.CallExpr); isCall && c.Callee != nil && strings.EqualFold(c.Callee.Name, "sqrt") {
				if !add(f, list.inDen) {
					return "", false
				}
			}
		}
	}
	if radical == nil {
		return "", false
	}
	for _, list := range []struct {
		fs    []ast.Expr
		inDen bool
	}{{nums, false}, {dens, true}} {
		for _, f := range list.fs {
			if b, isPow := f.(*ast.BinaryExpr); isPow && b.Op == ast.BinaryPow {
				if r, ok := extractSimpleRationalLiteral(b.Right); ok && !r.IsInt() {
					continue
				}
			} else if c, isCall := f.(*ast.CallExpr); isCall && c.Callee != nil && strings.EqualFold(c.Callee.Name, "sqrt") {
				continue
			}
			// an integer power of a polynomial proportional to Q joins the radical's exponent
			base, e := f, int64(1)
			if b, isPow := f.(*ast.BinaryExpr); isPow && b.Op == ast.BinaryPow {
				if kk, isInt := oddParityIntLiteral(b.Right); isInt {
					base, e = b.Left, int64(kk)
				}
			}
			if oddParityIsPolynomialTree(base) {
				if p, ok := oddParityToPoly(base); ok {
					if c, prop := oddParityProportional(p, radical); prop {
						if list.inDen {
							e = -e
						}
						radicalExp = new(big.Rat).Add(radicalExp, big.NewRat(e, 1))
						cr := oddParityPoly{"": new(big.Rat).Set(c)}
						for i := int64(0); i < e; i++ {
							constNum = oddParityPolyMul(constNum, cr)
						}
						for i := int64(0); i < -e; i++ {
							constDen = oddParityPolyMul(constDen, cr)
						}
						continue
					}
				}
			}
			if !add(f, list.inDen) {
				return "", false
			}
		}
	}
	totalPoleOrder := 0
	for _, pl := range poles {
		totalPoleOrder += pl.k
	}
	if len(poles) > 4 || totalPoleOrder > 10 || radicalExp.IsInt() {
		return "", false
	}
	// Without a pole the route needs a power of Q beyond the square root (radicalExp <= -3/2). A polynomial
	// times sqrt(Q)^(odd >= -1) is the established routes' family: they answer it in milliseconds and in real
	// form (arctan for a negative leading coefficient, sqrt(c)*log(...)), which the gulq3 / euler-log tests pin;
	// the linear system here grows with the polynomial's degree (45 s on (a+b*x+c*x^2)^(3/2)*(d+e*x+f*x^2)^2).
	if len(poles) == 0 && radicalExp.Cmp(big.NewRat(-3, 2)) > 0 {
		return "", false
	}
	q0, q1, q2 := oddParityCoefficient(radical, variable, 0), oddParityCoefficient(radical, variable, 1), oddParityCoefficient(radical, variable, 2)
	if len(q1) == 0 || len(q0) == 0 || len(q2) == 0 || !oddParityPolyHasSymbol(radical, variable) {
		return "", false
	}
	// N/(u^k Q^m y): Q^p = Q^(j+1)/y for p = j + 1/2 >= 1/2, and 1/(Q^j y) for p = -(j + 1/2).
	m := 0
	if radicalExp.Sign() > 0 {
		j := new(big.Rat).Sub(radicalExp, big.NewRat(1, 2))
		for i := int64(0); i <= j.Num().Int64(); i++ {
			num = oddParityPolyMul(num, radical)
		}
	} else {
		j := new(big.Rat).Sub(new(big.Rat).Neg(radicalExp), big.NewRat(1, 2))
		m = int(j.Num().Int64())
	}
	if m > 6 || oddParityMaxDegree(num, variable) > 16 {
		return "", false
	}
	uPow := func(e int) oddParityPoly {
		if e == 0 {
			return oddParityPoly{"": big.NewRat(1, 1)}
		}
		return oddParityPoly{variable + "^" + itoaSmall(e): big.NewRat(1, 1)}
	}
	qPow := func(e int) oddParityPoly {
		out := oddParityPoly{"": big.NewRat(1, 1)}
		for i := 0; i < e; i++ {
			out = oddParityPolyMul(out, radical)
		}
		return out
	}
	lin := func(r *big.Rat) oddParityPoly { // u - r
		out := oddParityPoly{variable + "^1": big.NewRat(1, 1)}
		if r.Sign() != 0 {
			out.addTerm("", new(big.Rat).Neg(r))
		}
		return out
	}
	one := oddParityPoly{"": big.NewRat(1, 1)}
	// T = prod (u - r_i)^k_i, P = prod (u - r_i)^(k_i - 1), R = prod (u - r_i), R_i = R/(u - r_i)
	T, P, R := one, one, one
	for _, pl := range poles {
		for i := 0; i < pl.k; i++ {
			T = oddParityPolyMul(T, lin(pl.r))
			if i > 0 {
				P = oddParityPolyMul(P, lin(pl.r))
			}
		}
		R = oddParityPolyMul(R, lin(pl.r))
	}
	Ri := make([]oddParityPoly, len(poles))
	for i := range poles {
		Ri[i] = one
		for j, pl := range poles {
			if j != i {
				Ri[i] = oddParityPolyMul(Ri[i], lin(pl.r))
			}
		}
	}
	dQ := oddParityPolyAdd(q1, oddParityPolyMul(oddParityPolyMul(q2, oddParityPoly{"": big.NewRat(2, 1)}), uPow(1)), false)
	lhs := num
	degR := oddParityMaxDegree(R, variable)
	degV := oddParityMaxDegree(lhs, variable)
	if d := 2*m + oddParityMaxDegree(T, variable); d > degV {
		degV = d
	}
	degV -= degR + 1
	if degV < 0 {
		degV = 0
	}
	// Columns: V coefficients, then lambda_i per pole, then mu. For V = u^j:
	// V' Q R + (1/2 - m) V Q' R - V Q sum_i (k_i - 1) R_i.
	var columns []oddParityPoly
	halfMinusM := new(big.Rat).Sub(big.NewRat(1, 2), big.NewRat(int64(m), 1))
	sumAR := oddParityPoly{}
	for i, pl := range poles {
		if pl.k > 1 {
			sumAR = oddParityPolyAdd(sumAR, oddParityPolyMul(oddParityPoly{"": big.NewRat(int64(pl.k-1), 1)}, Ri[i]), false)
		}
	}
	for j := 0; j <= degV; j++ {
		col := oddParityPoly{}
		if j > 0 {
			col = oddParityPolyAdd(col, oddParityPolyMul(oddParityPoly{"": big.NewRat(int64(j), 1)}, oddParityPolyMul(uPow(j-1), oddParityPolyMul(radical, R))), false)
		}
		col = oddParityPolyAdd(col, oddParityPolyMul(oddParityPoly{"": halfMinusM}, oddParityPolyMul(uPow(j), oddParityPolyMul(dQ, R))), false)
		if len(sumAR) > 0 {
			col = oddParityPolyAdd(col, oddParityPolyMul(uPow(j), oddParityPolyMul(radical, sumAR)), true)
		}
		columns = append(columns, col)
	}
	for i := range poles {
		columns = append(columns, oddParityPolyMul(qPow(m), oddParityPolyMul(P, Ri[i])))
	}
	columns = append(columns, oddParityPolyMul(T, qPow(m)))
	rows := oddParityMaxDegree(lhs, variable)
	for _, c := range columns {
		if d := oddParityMaxDegree(c, variable); d > rows {
			rows = d
		}
	}
	rows++
	M := NewRFMatrix(rows, len(columns))
	rhs := make([]*RationalFunc, rows)
	for i := 0; i < rows; i++ {
		for j, c := range columns {
			M.Set(i, j, NewRationalFunc(oddParityPolyToPolyMV(oddParityCoefficient(c, variable, i)), NewPolyConst(big.NewRat(1, 1))))
		}
		rhs[i] = NewRationalFunc(oddParityPolyToPolyMV(oddParityCoefficient(lhs, variable, i)), NewPolyConst(big.NewRat(1, 1)))
	}
	sol, err := SolveLinearSystem(M, rhs)
	if err != nil || len(sol) != len(columns) {
		return "", false
	}
	rfAST := func(r *RationalFunc) (ast.Expr, bool) {
		if r == nil {
			return ast.NewNumberLiteral(big.NewRat(0, 1)), true
		}
		e, perr := parseStandaloneExpr(strings.TrimSpace(r.String()))
		return e, perr == nil && e != nil
	}
	u := func() ast.Expr { return &ast.Symbol{Name: variable} }
	toAST := func(p oddParityPoly) ast.Expr { return oddParityPolyToAST(p, variable) }
	y := ast.NewCall("sqrt", cloneExprAST(radicalAST))
	var vTerms []ast.Expr
	for j := 0; j <= degV; j++ {
		if sol[j] == nil || sol[j].IsZero() {
			continue
		}
		c, ok := rfAST(sol[j])
		if !ok {
			return "", false
		}
		// c, c*u, c*u^j: never u^0 or u^1, which printed as x^0*sqrt(...) (Ferratica-urqrw).
		switch j {
		case 0:
			vTerms = append(vTerms, c)
		case 1:
			vTerms = append(vTerms, ast.NewMul(c, u()))
		default:
			vTerms = append(vTerms, ast.NewMul(c, ast.NewPower(u(), ast.NewNumberLiteral(big.NewRat(int64(j), 1)))))
		}
	}
	var total ast.Expr
	addTerm := func(t ast.Expr) {
		if total == nil {
			total = t
		} else {
			total = ast.NewAdd(total, t)
		}
	}
	if len(vTerms) > 0 {
		v := vTerms[0]
		for _, t := range vTerms[1:] {
			v = ast.NewAdd(v, t)
		}
		var den []ast.Expr
		if oddParityMaxDegree(P, variable) > 0 {
			den = append(den, toAST(P))
		}
		if m > 0 {
			den = append(den, ast.NewPower(cloneExprAST(radicalAST), ast.NewNumberLiteral(big.NewRat(int64(m), 1))))
		}
		addTerm(crsrAssembleQuotient([]ast.Expr{v, cloneExprAST(y)}, den))
	}
	idx := degV + 1
	two := func() ast.Expr { return ast.NewNumberLiteral(big.NewRat(2, 1)) }
	for _, pl := range poles {
		lam := sol[idx]
		idx++
		if lam == nil || lam.IsZero() {
			continue
		}
		c, ok := rfAST(lam)
		if !ok {
			return "", false
		}
		// Q(r) = q0 + q1 r + q2 r^2, Q'(r) = q1 + 2 q2 r (polynomials in the parameters)
		rP := oddParityPoly{"": new(big.Rat).Set(pl.r)}
		qr := oddParityPolyAdd(oddParityPolyAdd(q0, oddParityPolyMul(q1, rP), false), oddParityPolyMul(q2, oddParityPolyMul(rP, rP)), false)
		qpr := oddParityPolyAdd(q1, oddParityPolyMul(oddParityPoly{"": big.NewRat(2, 1)}, oddParityPolyMul(q2, rP)), false)
		if len(qr) == 0 {
			return "", false // Q vanishes at the pole
		}
		s0 := ast.NewCall("sqrt", toAST(qr))
		uMinusR := toAST(lin(pl.r))
		arg := ast.NewDiv(ast.NewAdd(ast.NewAdd(ast.NewMul(two(), toAST(qr)), ast.NewMul(toAST(qpr), cloneExprAST(uMinusR))),
			ast.NewMul(ast.NewMul(two(), cloneExprAST(s0)), cloneExprAST(y))), uMinusR)
		addTerm(ast.NewMul(c, ast.NewDiv(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewCall("log", arg)}, s0)))
	}
	if mu := sol[idx]; mu != nil && !mu.IsZero() {
		c, ok := rfAST(mu)
		if !ok {
			return "", false
		}
		s2 := ast.NewCall("sqrt", toAST(q2))
		arg := ast.NewAdd(ast.NewAdd(ast.NewMul(ast.NewMul(two(), cloneExprAST(s2)), cloneExprAST(y)),
			ast.NewMul(ast.NewMul(two(), toAST(q2)), u())), toAST(q1))
		addTerm(ast.NewMul(c, ast.NewDiv(ast.NewCall("log", arg), s2)))
	}
	if total == nil {
		return "", false
	}
	total = crsrAssembleQuotient([]ast.Expr{toAST(constNum), total}, []ast.Expr{toAST(constDen)})
	if sign < 0 {
		total = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: total}
	}
	answer := strings.TrimSpace(formatExpr(total))
	integrand := strings.TrimSpace(formatExpr(expr))
	if answer == "" || !verifyHypergeometricAnswerByComplexAD(integrand, answer, variable).Certifies() {
		return "", false
	}
	return answer, true
}

// oddParityPolyToPolyMV converts a polynomial in the parameters to a PolyMV.
func oddParityPolyToPolyMV(p oddParityPoly) *PolyMV {
	out := NewPolyConst(big.NewRat(0, 1))
	for key, c := range p {
		term := NewPolyConst(new(big.Rat).Set(c))
		for name, e := range oddParityMonoFromKey(key) {
			term = term.Mul(NewPolyMVTerm(name, e))
		}
		out = out.Add(term)
	}
	return out
}
