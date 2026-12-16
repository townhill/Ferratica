package polynomial

// Closed reductions for what by parts leaves over one square root (RUBI 7.4-7.6, batch 18). The remainder of
// acoth(c*x)/(d+e*x^2)^(9/2) or (a+b*asech(c*x))/(d+e*x)^3 is R(t)*sqrt(Q)^m with Q = A+B*t^2, and through the
// pipeline those run for minutes under a parametric coefficient field.
//
// ODD COFACTOR. If G(t) = t*h(t^2), then with v = sqrt(Q), t^2 = (v^2-A)/B and t*dt = v*dv/B,
//
//	int G(t)*v^m dt = int h((v^2-A)/B)*v^(m+1)/B dv,
//
// a rational function of v for an odd m (the chain rule; v^2 = Q holds on every branch).
//
// POLES. For R = sqrt(1-t^2), P = t-r and I_j = int dt/(P^j*R), differentiating R/P^(j-1) and using
// R^2 = (1-r^2) - 2*r*P - P^2 gives
//
//	(j-1)*(1-r^2)*I_j = (j-2)*I_(j-2) + (2*j-3)*r*I_(j-1) - R/P^(j-1),
//
// and for R = sqrt(1+t^2), R^2 = (1+r^2) + 2*r*P + P^2 gives
//
//	(j-1)*(1+r^2)*I_j = (2-j)*I_(j-2) + (3-2*j)*r*I_(j-1) - R/P^(j-1).
//
// The base cases follow by differentiating the right side: with S = sqrt(r^2-1), I_1 = arctan((1-r*t)/(S*R))/S
// over sqrt(1-t^2), and with S = sqrt(1+r^2), I_1 = -atanh((1+r*t)/(S*R))/S over sqrt(1+t^2); at r = 0,
// I_1 = -atanh(R) in both; I_0 = arcsin(t) and asinh(t).

import (
	"math/big"
	"regexp"
	"strconv"

	"ferratica/ast"
)

// sfbpRadicalFactor reads f as sqrt(Q)^power (power odd in the half-integer sense of Q^(power/2)).
func sfbpRadicalFactor(f ast.Expr) (ast.Expr, int64, bool) {
	switch n := f.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 && n.Callee.Name == "sqrt" {
			return n.Args[0], 1, true
		}
	case *ast.BinaryExpr:
		if n.Op != ast.BinaryPow {
			return nil, 0, false
		}
		if c, isCall := n.Left.(*ast.CallExpr); isCall && c.Callee != nil && c.Callee.Name == "sqrt" && len(c.Args) == 1 {
			if k, ok := sfbpSmallInteger(n.Right); ok {
				return c.Args[0], k, true
			}
			return nil, 0, false
		}
		if r, ok := evalNumericRationalConstant(n.Right); ok && r.Denom().Cmp(big.NewInt(2)) == 0 && r.Num().IsInt64() {
			return n.Left, r.Num().Int64(), true
		}
	}
	return nil, 0, false
}

// sfbpQuadraticRadicand reads Q = A + B*t^2.
func (s *sfbpEngine) sfbpQuadraticRadicand(q ast.Expr) (ast.Expr, ast.Expr, bool) {
	tidied := s.tidy(q)
	d1, ok := sfbpParse(computeDerivative(tidied, s.variable))
	if !ok {
		return nil, nil, false
	}
	d2, ok := sfbpParse(computeDerivative(d1, s.variable))
	if !ok {
		return nil, nil, false
	}
	b := s.tidy(ast.NewDiv(d2, ast.NewNumberLiteral(big.NewRat(2, 1))))
	if containsVariable(b, s.variable) || sfbpIsZero(b) {
		return nil, nil, false
	}
	a := s.tidy(substituteSymbolAST(cloneExprAST(tidied), s.variable, sfbpZero()))
	residue := s.tidy(ast.NewSub(tidied, ast.NewAdd(cloneExprAST(a), ast.NewMul(cloneExprAST(b), ast.NewPower(ast.NewVar(s.variable), ast.NewInteger(big.NewInt(2)))))))
	if !sfbpIsZero(residue) {
		return nil, nil, false
	}
	return a, b, true
}

// sfbpSqrtCarrier reads a carrier that is sqrt(Q)^m, m odd, with Q = A + B*t^2: it returns A, B, m and Q.
func (s *sfbpEngine) sfbpSqrtCarrier(carrier ast.Expr) (ast.Expr, ast.Expr, int64, ast.Expr, bool) {
	nums, dens, _ := collectMulFactors(carrier)
	var q ast.Expr
	m := int64(0)
	read := func(f ast.Expr, scale int64) bool {
		if !containsVariable(f, s.variable) {
			return true
		}
		radicand, power, ok := sfbpRadicalFactor(f)
		if !ok || (q != nil && sfbpKey(q) != sfbpKey(radicand)) {
			return false
		}
		q = radicand
		m += scale * power
		return true
	}
	for _, f := range nums {
		if !read(f, 1) {
			return nil, nil, 0, nil, false
		}
	}
	for _, f := range dens {
		if !read(f, -1) {
			return nil, nil, 0, nil, false
		}
	}
	if q == nil || m%2 == 0 {
		return nil, nil, 0, nil, false
	}
	a, b, ok := s.sfbpQuadraticRadicand(q)
	if !ok {
		return nil, nil, 0, nil, false
	}
	return a, b, m, q, true
}

// sfbpPowersOfRootDeep is afPowersOfRoot that also goes through radicals: their radicands in t^2 become
// radicands in s.
func sfbpPowersOfRootDeep(e ast.Expr, r, sym string) (ast.Expr, bool) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		inner, ok := sfbpPowersOfRootDeep(n.Expr, r, sym)
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, ok
	case *ast.CallExpr:
		if !containsVariable(n, r) {
			return e, true
		}
		if n.Callee == nil || n.Callee.Name != "sqrt" || len(n.Args) != 1 {
			return nil, false
		}
		arg, ok := sfbpPowersOfRootDeep(n.Args[0], r, sym)
		return &ast.CallExpr{Callee: n.Callee, Args: []ast.Expr{arg}}, ok
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if base, isSym := n.Left.(*ast.Symbol); isSym && base.Name == r {
				k, isInt := sfbpSmallInteger(n.Right)
				if !isInt || k%2 != 0 {
					return nil, false
				}
				return ast.NewPower(ast.NewVar(sym), ast.NewInteger(big.NewInt(k/2))), true
			}
		}
		left, ok1 := sfbpPowersOfRootDeep(n.Left, r, sym)
		right, ok2 := sfbpPowersOfRootDeep(n.Right, r, sym)
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, ok1 && ok2
	case *ast.Symbol:
		return n, n.Name != r
	}
	return e, true
}

// oddCofactorPiece applies the first reduction of the file comment to coef*carrier: v is the radical
// of a carrier factor, preferring 1 +- t^2, and a second radical in t^2 goes along as a radical in v, which
// the pipeline integrates with coefficients renamed.
func (s *sfbpEngine) oddCofactorPiece(coef, carrier ast.Expr) (ast.Expr, bool) {
	if !sfbpIsRationalIn(coef, s.variable) {
		return nil, false
	}
	nums, dens, _ := collectMulFactors(carrier)
	var chosen ast.Expr
	var a, b ast.Expr
	consider := func(f ast.Expr) {
		q, _, ok := sfbpRadicalFactor(f)
		if !ok {
			return
		}
		qa, qb, okQ := s.sfbpQuadraticRadicand(q)
		if !okQ {
			return
		}
		unit := false
		if r, isConst := evalNumericRationalConstant(qa); isConst && r.Cmp(big.NewRat(1, 1)) == 0 {
			if r2, isConst2 := evalNumericRationalConstant(qb); isConst2 && (r2.Cmp(big.NewRat(1, 1)) == 0 || r2.Cmp(big.NewRat(-1, 1)) == 0) {
				unit = true
			}
		}
		if chosen == nil || unit {
			chosen, a, b = q, qa, qb
		}
	}
	for _, f := range nums {
		consider(f)
	}
	for _, f := range dens {
		consider(f)
	}
	if chosen == nil {
		return nil, false
	}
	// G = coef*carrier = t*h(t^2)*v^m with m the power of v.
	key := sfbpKey(chosen)
	m := int64(0)
	var others []ast.Expr
	var otherDens []ast.Expr
	for _, f := range nums {
		if q, power, ok := sfbpRadicalFactor(f); ok && sfbpKey(q) == key {
			m += power
			continue
		}
		others = append(others, f)
	}
	for _, f := range dens {
		if q, power, ok := sfbpRadicalFactor(f); ok && sfbpKey(q) == key {
			m -= power
			continue
		}
		otherDens = append(otherDens, f)
	}
	if m%2 == 0 {
		return nil, false
	}
	rest := ast.Expr(cloneExprAST(coef))
	if len(others) > 0 {
		rest = ast.NewMul(rest, multiplyExprs(others))
	}
	if len(otherDens) > 0 {
		rest = ast.NewDiv(rest, multiplyExprs(otherDens))
	}
	t := ast.NewVar(s.variable)
	over := s.tidy(ast.NewDiv(rest, t))
	sVar := freshVariableName("Zvs", over)
	h, okH := sfbpPowersOfRootDeep(over, s.variable, sVar)
	if !okH {
		return nil, false
	}
	v := freshVariableName("Zvv", over)
	inV := &sfbpEngine{variable: v, params: s.params, inner: s.inner, memo: map[string]ast.Expr{}}
	sOfV := ast.NewDiv(ast.NewSub(ast.NewPower(ast.NewVar(v), ast.NewInteger(big.NewInt(2))), cloneExprAST(a)), cloneExprAST(b))
	body := inV.sfbpTidyArguments(substituteSymbolAST(cloneExprAST(h), sVar, sOfV))
	image := ast.NewDiv(ast.NewMul(body, ast.NewPower(ast.NewVar(v), ast.NewInteger(big.NewInt(m+1)))), cloneExprAST(b))
	inV.rootSumForbidden = s.rootSumForbidden
	tidiedImage := inV.tidy(image)
	answer, okA := inV.elementary(tidiedImage)
	if !okA {
		return nil, false
	}
	return s.adoptImage(inV, answer, ast.NewCall("sqrt", cloneExprAST(chosen))), true
}

// adoptImage writes an answer in the variable of inner back in this engine's: back is that variable's value.
// Root sums of the image move here, under this engine's symbols, with the same substitution in their text.
func (s *sfbpEngine) adoptImage(inner *sfbpEngine, answer, back ast.Expr) ast.Expr {
	for symbol, sum := range inner.rootSums {
		if s.rootSums == nil {
			s.rootSums = map[string]string{}
		}
		fresh := "Zrs" + strconv.Itoa(len(s.rootSums)+1)
		s.rootSums[fresh] = regexp.MustCompile(`\b`+inner.variable+`\b`).ReplaceAllString(sum, "("+sfbpKey(back)+")")
		s.params = append(append([]string(nil), s.params...), fresh)
		answer = substituteSymbolAST(answer, symbol, ast.NewVar(fresh))
	}
	return substituteSymbolAST(answer, inner.variable, back)
}

// evenCofactorPiece integrates G(t^2)*sqrt(Q)^m, m odd, Q = A + B*t^2, for a G with poles. With w = t/sqrt(Q),
// 1 - B*w^2 = A/Q and dw/dt = A/sqrt(Q)^3, so t^2 = A*w^2/(1-B*w^2) and
//
//	int G(t^2)*sqrt(Q)^m dt = int G(A*w^2/(1-B*w^2))*(A/(1-B*w^2))^((m+3)/2)/A dw,
//
// a rational function of w. These identities hold on every branch: they use sqrt(Q) only through its square
// and the one definition of w. A polynomial G is left to the pipeline, which finds arcsin and the like.
func (s *sfbpEngine) evenCofactorPiece(coef, carrier ast.Expr) (ast.Expr, bool) {
	a, b, m, q, ok := s.sfbpSqrtCarrier(carrier)
	if !ok || !sfbpIsRationalIn(coef, s.variable) || sfbpIsPolynomial(coef, s.variable) {
		return nil, false
	}
	sVar := freshVariableName("Zes", coef)
	h, okH := afPowersOfRoot(s.tidy(coef), s.variable, sVar, 2)
	if !okH {
		return nil, false
	}
	w := freshVariableName("Zew", coef)
	inW := &sfbpEngine{variable: w, params: s.params, inner: s.inner, memo: map[string]ast.Expr{}}
	wSym := ast.NewVar(w)
	two := ast.NewInteger(big.NewInt(2))
	denom := ast.NewSub(sfbpOne(), ast.NewMul(cloneExprAST(b), ast.NewPower(wSym, two)))
	sOfW := ast.NewDiv(ast.NewMul(cloneExprAST(a), ast.NewPower(wSym, two)), cloneExprAST(denom))
	qOfW := ast.NewDiv(cloneExprAST(a), cloneExprAST(denom))
	image := ast.NewDiv(ast.NewMul(substituteSymbolAST(cloneExprAST(h), sVar, sOfW),
		ast.NewPower(qOfW, ast.NewInteger(big.NewInt((m+3)/2)))), cloneExprAST(a))
	inW.rootSumForbidden = s.rootSumForbidden
	answer, okA := inW.innerIntegral(inW.tidy(image))
	if !okA {
		return nil, false
	}
	return s.adoptImage(inW, answer, ast.NewDiv(ast.NewVar(s.variable), ast.NewCall("sqrt", cloneExprAST(q)))), true
}

// sqrtPoleIntegral is I_j of the file comment over sqrt(1+sign*t^2), sign = -1 or +1, and r possibly 0.
func (s *sfbpEngine) sqrtPoleIntegral(j int64, r ast.Expr, sign int64) ast.Expr {
	t := ast.NewVar(s.variable)
	num := func(n int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(n, 1)) }
	radicand := ast.NewAdd(num(1), ast.NewMul(num(sign), ast.NewPower(t, num(2))))
	root := ast.NewCall("sqrt", radicand)
	switch {
	case j == 0:
		if sign < 0 {
			return ast.NewCall("arcsin", t)
		}
		return ast.NewCall("asinh", t)
	case j == 1 && sfbpIsZero(r):
		return sfbpNegate(ast.NewCall("atanh", cloneExprAST(root)))
	case j == 1 && sign < 0:
		rootR := ast.NewCall("sqrt", ast.NewSub(ast.NewPower(cloneExprAST(r), num(2)), num(1)))
		inner := ast.NewDiv(ast.NewSub(num(1), ast.NewMul(cloneExprAST(r), t)), ast.NewMul(cloneExprAST(rootR), cloneExprAST(root)))
		return ast.NewDiv(ast.NewCall("arctan", inner), cloneExprAST(rootR))
	case j == 1:
		rootR := ast.NewCall("sqrt", ast.NewAdd(num(1), ast.NewPower(cloneExprAST(r), num(2))))
		inner := ast.NewDiv(ast.NewAdd(num(1), ast.NewMul(cloneExprAST(r), t)), ast.NewMul(cloneExprAST(rootR), cloneExprAST(root)))
		return sfbpNegate(ast.NewDiv(ast.NewCall("atanh", inner), cloneExprAST(rootR)))
	}
	p := ast.NewSub(t, cloneExprAST(r))
	head := ast.NewDiv(cloneExprAST(root), ast.NewPower(p, num(j-1)))
	den := ast.NewMul(num(j-1), ast.NewAdd(num(1), ast.NewMul(num(sign), ast.NewPower(cloneExprAST(r), num(2)))))
	lower := ast.Expr(ast.NewMul(ast.NewMul(num(2*j-3), cloneExprAST(r)), s.sqrtPoleIntegral(j-1, r, sign)))
	lowest := ast.Expr(ast.NewMul(num(j-2), s.sqrtPoleIntegral(j-2, r, sign)))
	if sign > 0 {
		lower = sfbpNegate(lower)
		lowest = sfbpNegate(lowest)
	}
	return ast.NewDiv(ast.NewSub(ast.NewAdd(lowest, lower), head), den)
}

// sqrtPolePiece applies the second reduction to coef/sqrt(1 +- t^2), by partial fractions of coef over
// K(t). A denominator with a factor of degree 2 or more over K is left to the pipeline.
func (s *sfbpEngine) sqrtPolePiece(coef, carrier ast.Expr) (ast.Expr, bool) {
	a, b, m, _, ok := s.sfbpSqrtCarrier(carrier)
	if !ok || m != -1 || !sfbpIsRationalIn(coef, s.variable) {
		return nil, false
	}
	if r, isConst := evalNumericRationalConstant(a); !isConst || r.Cmp(big.NewRat(1, 1)) != 0 {
		return nil, false
	}
	beta, isConst := evalNumericRationalConstant(b)
	if !isConst || (beta.Cmp(big.NewRat(1, 1)) != 0 && beta.Cmp(big.NewRat(-1, 1)) != 0) {
		return nil, false
	}
	sign := int64(beta.Sign())
	builder := NewFieldBuilderWithParams(s.variable, s.params)
	rf, err := builder.BuildNormalized(cloneExprAST(coef))
	if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) > 0 {
		return nil, false
	}
	pf, err := FullPartialFraction(rf.Simplify(), s.variable)
	if err != nil || pf == nil {
		return nil, false
	}
	x := ast.NewVar(s.variable)
	rfAST := func(c *RationalFunc) (ast.Expr, bool) {
		parsed, perr := parseStandaloneExpr(c.Simplify().String())
		if perr != nil || parsed == nil {
			return nil, false
		}
		return parsed, true
	}
	var answer ast.Expr
	for _, term := range pf.Terms {
		if term.Denominator == nil || term.Denominator.Degree() != 1 {
			return nil, false
		}
		c0, ok0 := rfAST(polyOverFieldCoeffRF(term.Denominator, 0))
		c1, ok1 := rfAST(polyOverFieldCoeffRF(term.Denominator, 1))
		if !ok0 || !ok1 {
			return nil, false
		}
		root := s.tidy(sfbpNegate(ast.NewDiv(c0, cloneExprAST(c1))))
		for j, numerator := range term.Numerators {
			if numerator == nil || numerator.IsZero() {
				continue
			}
			if numerator.Degree() > 0 {
				return nil, false
			}
			value, okV := rfAST(polyOverFieldCoeffRF(numerator, 0))
			if !okV {
				return nil, false
			}
			order := int64(j + 1)
			scale := ast.NewDiv(value, ast.NewPower(cloneExprAST(c1), ast.NewInteger(big.NewInt(order))))
			answer = sfbpAdd(answer, ast.NewMul(scale, s.sqrtPoleIntegral(order, root, sign)))
		}
	}
	if answer == nil {
		return nil, false
	}
	if pf.PolynomialPart != nil && !pf.PolynomialPart.IsZero() {
		text := pf.PolynomialPart.String()
		polynomial, okP := sfbpParse(text)
		if !okP {
			return nil, false
		}
		rest, okR := s.innerIntegral(ast.NewDiv(polynomial, ast.NewCall("sqrt", ast.NewAdd(sfbpOne(), ast.NewMul(ast.NewNumberLiteral(big.NewRat(sign, 1)), ast.NewPower(x, ast.NewInteger(big.NewInt(2))))))))
		if !okR {
			return nil, false
		}
		answer = ast.NewAdd(answer, rest)
	}
	return answer, true
}

// evenRationalPiece integrates a rational function of t^2 by partial fractions in s = t^2. The tidy form
// expands the denominator (1-t^2)*(A+B*t^2)^2 of an odd-cofactor image, and over Q(params) the pipeline
// answers the expanded quartic with a root sum no check can read; in s its factors are linear, and each
// 1/(alpha+beta*t^2)^j is one closed form, with alpha and beta renamed.
func (s *sfbpEngine) evenRationalPiece(e ast.Expr) (ast.Expr, bool) {
	if !sfbpIsRationalIn(e, s.variable) || sfbpIsPolynomial(e, s.variable) {
		return nil, false
	}
	sVar := freshVariableName("Zps", e)
	h, ok := afPowersOfRoot(s.tidy(e), s.variable, sVar, 2)
	if !ok {
		return nil, false
	}
	builder := NewFieldBuilderWithParams(sVar, s.params)
	rf, err := builder.BuildNormalized(h)
	if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) > 0 {
		return nil, false
	}
	pf, err := FullPartialFraction(rf.Simplify(), sVar)
	if err != nil || pf == nil || len(pf.Terms) < 2 {
		return nil, false
	}
	rfAST := func(c *RationalFunc) (ast.Expr, bool) {
		parsed, perr := parseStandaloneExpr(c.Simplify().String())
		if perr != nil || parsed == nil {
			return nil, false
		}
		return parsed, true
	}
	t := ast.NewVar(s.variable)
	var answer ast.Expr
	for _, term := range pf.Terms {
		if term.Denominator == nil || term.Denominator.Degree() != 1 {
			return nil, false
		}
		c0, ok0 := rfAST(polyOverFieldCoeffRF(term.Denominator, 0))
		c1, ok1 := rfAST(polyOverFieldCoeffRF(term.Denominator, 1))
		if !ok0 || !ok1 {
			return nil, false
		}
		za, zb := freshVariableName("Zpa", e), freshVariableName("Zpb", e)
		for j, numerator := range term.Numerators {
			if numerator == nil || numerator.IsZero() {
				continue
			}
			if numerator.Degree() > 0 {
				return nil, false
			}
			value, okV := rfAST(polyOverFieldCoeffRF(numerator, 0))
			if !okV {
				return nil, false
			}
			if sfbpIsZero(s.tidy(cloneExprAST(c0))) {
				// The pole of s at 0: int (c1*t^2)^(-k) dt = -t^(1-2*k)/((2*k-1)*c1^k).
				k := int64(j + 1)
				power := ast.NewDiv(ast.NewPower(t, ast.NewInteger(big.NewInt(1-2*k))),
					ast.NewMul(ast.NewInteger(big.NewInt(1-2*k)), ast.NewPower(cloneExprAST(c1), ast.NewInteger(big.NewInt(k)))))
				answer = sfbpAdd(answer, ast.NewMul(value, power))
				continue
			}
			piece := ast.NewPower(ast.NewAdd(ast.NewVar(za), ast.NewMul(ast.NewVar(zb), ast.NewPower(t, ast.NewInteger(big.NewInt(2))))), ast.NewInteger(big.NewInt(int64(-(j + 1)))))
			inner, okI := postFailureFormula(integrateInnerOutcome(sfbpKey(piece), s.variable, append(append([]string(nil), s.params...), za, zb)))
			if !okI || answerHasRootSum(inner) {
				return nil, false
			}
			parsed, okP := sfbpParse(inner)
			if !okP {
				return nil, false
			}
			parsed = substituteSymbolAST(substituteSymbolAST(parsed, za, c0), zb, c1)
			answer = sfbpAdd(answer, ast.NewMul(value, parsed))
		}
	}
	if answer == nil {
		return nil, false
	}
	if pf.PolynomialPart != nil && !pf.PolynomialPart.IsZero() {
		polynomial, okP := sfbpParse(pf.PolynomialPart.String())
		if !okP {
			return nil, false
		}
		rest, okR := s.innerIntegral(substituteSymbolAST(polynomial, sVar, ast.NewPower(t, ast.NewInteger(big.NewInt(2)))))
		if !okR {
			return nil, false
		}
		answer = ast.NewAdd(answer, rest)
	}
	return answer, true
}

// derivativeDividesChange returns e/D(u) with u replaced by t, when the variable is gone from it: the
// chain rule for x^3*asech(a+b*x^4) with t = a+b*x^4.
func (s *sfbpEngine) derivativeDividesChange(e ast.Expr, a sfbpAtom) (ast.Expr, string, bool) {
	du, ok := sfbpParse(computeDerivative(a.arg, s.variable))
	if !ok {
		return nil, "", false
	}
	t := freshVariableName("t", e)
	image := sfbpReplaceSubexpr(e, a.key, sfbpReplaceAtomArgument(a, ast.NewVar(t)))
	image = s.tidy(ast.NewDiv(image, du))
	if containsVariable(image, s.variable) {
		return nil, "", false
	}
	return image, t, true
}
