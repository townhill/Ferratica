package polynomial

// x^M times one special function F of an affine function of log(c*x^n), by the logarithmic chart and
// integration by parts (RUBI 8.2-8.6, batch 18: x^2*FresnelS(d*(a+b*log(c*x^n))), (e*x)^m*Si(...),
// Chi(...)/x^3, x*GAMMA(p, d*(a+b*log(c*x^n))), ...; Ferratica-at9jm.1). F is one of Ei, Si, Ci,
// Shi, Chi, the upper incomplete gamma function Gamma(p, .) and the Fresnel integrals S and C.
//
// It generalizes the error-function chart (integrate_error_function_log_power_chart.go) to these functions,
// on the same two pieces: the chart of hyperbolicLogPowerImage and the by-parts engine of
// integrate_special_function_by_parts.go.
//
// CHART. With g = C*x^k (C, k free of x), w = log g and lam = (M+1)/k,
//
//	int x^M*F(A + B*w) dx = R * int exp(lam*w)*F(A + B*w)/k dw,   R = x^(M+1)/exp(lam*log g) = x^(M+1)/g^lam,
//
// because dw = (k/x) dx, and exp(lam*log g) is the principal power g^lam (NIST 4.2.26). R is locally
// constant in x (D log R = (M+1)/x - lam*k/x = 0), and its value depends on the branch of log g, so it is
// kept as that explicit ratio and never cancelled (Corless-Jeffrey 1996, eq. 5 and Theorems 1-5,
// pp.30-31). A factor (e*x)^m counts m towards M and stays in R as written.
//
// BY PARTS in w, for lam != 0, with u = A + B*w and beta = lam/B:
//
//	int exp(lam*w)*F(u) dw = exp(lam*w)*F(u)/lam - (B/lam) int exp(lam*w)*F'(u) dw,
//
// with the defining derivatives F' = exp(u)/u (Ei, NIST 6.2.5), sin(u)/u (Si, 6.2.9), cos(u)/u (Ci, 6.2.11),
// sinh(u)/u (Shi, 6.2.15), cosh(u)/u (Chi, 6.2.16), -u^(p-1)*exp(-u) (Gamma(p, u), 8.8.13) and
// sin(pi*u^2/2), cos(pi*u^2/2) (S, C, DLMF 7.2.7-7.2.8). The engine does the step; the remainders are
// exponentials of u times these, and expTrigMonomialPiece below writes sin and cos by Euler's formula (NIST
// 4.14.1-4.14.2), which leaves
//
//	int exp(delta*u)/u du = Ei(delta*u)                                   (NIST 6.2.5, chain rule)
//	int exp(p*u^2 + q*u + r) du = exp(r - q^2/(4p))*sqrt(pi)/(2s)*erf(s*(u + q/(2p))),  s^2 = -p,
//
// the second by DLMF 7.2.1 (D erf(z) = (2/sqrt(pi))*exp(-z^2)) after completing the square. erf is odd (DLMF
// 7.4.1), so erf(s*z)/s is even in s and either square root of -p gives the same function, provided the
// one written is used in both places.
//
// lam = 0 (F(A + B*log(c*x^n))/x) is declined: its image F(u)/(k*B) is derivative divides, whose route
// answers these rows (integrate_derivative_divides.go).
//
// PLACEMENT. The route runs before the exact core: the core grinds for more than ten minutes on
// (e*x)^m*Si(d*(a+b*log(c*x^n))) and its Ci, S and C siblings, and declines every other row of this shape.
// The integrand carries F itself, so no answer can be free of special functions, and no route answered a
// row of this shape with lam != 0 before (batch-18 screen, Ferratica-at9jm.1). It runs after the
// pre-core by-parts route, which keeps the rows it answers (x*GAMMA(p, a+b*log(x))). erf, erfc and erfi
// stay with the error-function chart, which answers them.
//
// ACCEPTANCE. Only the check of the assembled answer against the ORIGINAL integrand decides
// (inverseTrigSubstitutionCheck: branch-aware complex AD); a decline is "not handled", never a verdict.

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// logArgumentSpecialKinds are the atom kinds (sfbpAtomOf) this chart takes: those whose remainder after one
// step by parts is an exponential of u times an elementary function of u that Ei or erf integrates.
var logArgumentSpecialKinds = map[string]bool{
	"ei": true, "si": true, "ci": true, "shi": true, "chi": true, "gammaupper": true, "fresnels": true, "fresnelc": true,
}

// logArgumentSpecialShape is the integrand read through the chart.
type logArgumentSpecialShape struct {
	image   ast.Expr // exp(lam*w)*F(A + B*w) times constants, over k
	ratio   ast.Expr // R, locally constant in x
	w       string
	logCall ast.Expr // log g
	lamZero bool
}

// readLogArgumentSpecial reads parsed as R(x)*K*F(A + B*log g) with R a product of powers of x and of
// (e*x), K free of x and F one atom of logArgumentSpecialKinds; ok=false for anything else.
func readLogArgumentSpecial(parsed ast.Expr, variable string) (logArgumentSpecialShape, bool) {
	atoms := sfbpAtomsOf(parsed, variable)
	if len(atoms) != 1 || !logArgumentSpecialKinds[atoms[0].kind] || !sfbpHasLogOfVariable(atoms[0].arg, variable) {
		return logArgumentSpecialShape{}, false
	}
	image, _, w, logCall, ok := hyperbolicLogPowerImage(parsed, variable)
	if !ok {
		return logArgumentSpecialShape{}, false
	}
	call, isCall := logCall.(*ast.CallExpr)
	if !isCall || len(call.Args) != 1 {
		return logArgumentSpecialShape{}, false
	}
	k, okK := logArgumentExponent(call.Args[0], variable)
	if !okK {
		return logArgumentSpecialShape{}, false
	}
	engine := &sfbpEngine{variable: w, memo: map[string]ast.Expr{}}
	// The image must be exp(lam*w) times constants times the atom, the atom's argument affine in w.
	imageAtoms := sfbpAtomsOf(image, w)
	if len(imageAtoms) != 1 {
		return logArgumentSpecialShape{}, false
	}
	atom := imageAtoms[0]
	slope, okS := sfbpParse(computeDerivative(atom.arg, w))
	if !okS {
		return logArgumentSpecialShape{}, false
	}
	if slope = engine.tidy(slope); containsVariable(slope, w) || sfbpIsZero(slope) {
		return logArgumentSpecialShape{}, false
	}
	coeffs, okC := sfbpCollect(image, atom.key)
	if !okC || len(coeffs) != 1 || coeffs[1] == nil {
		return logArgumentSpecialShape{}, false
	}
	// The cofactor of the atom is a constant times exponentials of affine functions of w (the carrier).
	nums, dens, _ := collectMulFactors(coeffs[1])
	for _, f := range append(append([]ast.Expr(nil), nums...), dens...) {
		if !containsVariable(f, w) {
			continue
		}
		c, isExp := f.(*ast.CallExpr)
		if !isExp || c.Callee == nil || !strings.EqualFold(c.Callee.Name, "exp") || len(c.Args) != 1 {
			return logArgumentSpecialShape{}, false
		}
		d, okD := sfbpParse(computeDerivative(c.Args[0], w))
		if !okD || containsVariable(engine.tidy(d), w) {
			return logArgumentSpecialShape{}, false
		}
	}
	var exps, consts, rest, restDen, xNum, xDen []ast.Expr
	logPowerFactors(parsed, variable, false, &exps, &consts, &rest, &restDen, &xNum, &xDen)
	var total ast.Expr = sfbpOne()
	for _, e := range exps {
		total = ast.NewAdd(total, e)
	}
	lam := engine.tidy(ast.NewDiv(total, cloneExprAST(k)))
	// R written as (x-power factors as written)*x/g^lam: exp(lam*log g) is the principal power g^lam by
	// definition (NIST 4.2.26), the spelling of RUBI's x^3/(c*x^n)^(3/n).
	outer := &sfbpEngine{variable: variable, memo: map[string]ast.Expr{}}
	xp := ast.Expr(ast.NewVar(variable))
	for _, f := range xNum {
		xp = ast.NewMul(xp, cloneExprAST(f))
	}
	for _, f := range xDen {
		xp = ast.NewDiv(xp, cloneExprAST(f))
	}
	xp = outer.tidy(xp)
	ratio := xp
	if !sfbpIsZero(lam) {
		ratio = ast.NewDiv(xp, ast.NewPower(cloneExprAST(call.Args[0]), lam))
	}
	return logArgumentSpecialShape{image: image, ratio: ratio, w: w, logCall: logCall, lamZero: sfbpIsZero(lam)}, true
}

// logArgumentSpecialPretest is a text test that every integrand of the route passes: a logarithm and the
// name of one of the functions, in any case (sfbpAtomOf reads the names case-insensitively).
func logArgumentSpecialPretest(expr string) bool {
	lower := strings.ToLower(expr)
	if !strings.Contains(lower, "log(") {
		return false
	}
	for _, name := range []string{"ei(", "si(", "ci(", "shi(", "chi(", "gamma(", "fresnel"} {
		if strings.Contains(lower, name) {
			return true
		}
	}
	return false
}

// logArgumentSpecialPreCoreOutcome is the route, before the exact core. See the file comment.
func logArgumentSpecialPreCoreOutcome(expr, variable string, opts *IntegrateOptions, user Tracer) (result *IntegrationOutcome, ok bool) {
	if opts == nil || !opts.AllowHeuristics || opts.nestedWork || !logArgumentSpecialPretest(expr) {
		return nil, false
	}
	defer func() {
		if r := recover(); r != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "log-argument-special panic on %q: %v\n", expr, r)
			}
			result, ok = nil, false
		}
	}()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	shape, okS := readLogArgumentSpecial(parsed, variable)
	if !okS || shape.lamZero {
		return nil, false
	}
	var params []string
	if len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	text, okR := sfbpRun(shape.image, shape.w, params)
	if !okR || answerHasRootSum(text) {
		return nil, false
	}
	ans := mustParseOrNil(text)
	if ans == nil {
		return nil, false
	}
	outer := &sfbpEngine{variable: variable, params: params, memo: map[string]ast.Expr{}}
	answer := strings.TrimSpace(outer.display(ast.NewMul(shape.ratio, substituteSymbolAST(ans, shape.w, shape.logCall))))
	ver, accepted := inverseTrigSubstitutionCheck(expr, answer, variable)
	if !accepted {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			details := ""
			if ver != nil {
				details = ver.Details
			}
			fmt.Fprintf(os.Stderr, "log-argument-special not certified on %q: %s (%s)\n", expr, answer, details)
		}
		return nil, false
	}
	if ver == nil || !ver.Certifies() {
		ver = newVerified("both-sign complex numeric Match against the original integrand (verifyRenderedAnswerNumeric)")
	}
	reason := "w = log(c*x^n), x^(M+1) = exp(lam*w) up to the locally constant factor R = x^(M+1)/exp(lam*log(c*x^n)) " +
		"with lam = (M+1)/n: the integrand becomes exp(lam*w) times Ei, Si, Ci, Shi, Chi, Gamma(p, .), S or C of an affine " +
		"function of w, integrated by parts into Ei, Gamma or erf (NIST 6.2.5-6.2.16, 8.8.13, 4.14.1-4.14.2; DLMF " +
		"7.2.1, 7.2.7-7.2.8); the answer was checked against the original integrand."
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "log-argument-special-by-parts",
		"Special Function of a Logarithm by Parts", reason), true
}

// expTermPiece reads a term that sfbpReadMonomial could not read because a factor is a polynomial c*x^j
// written expanded (tidy prints t*(m+1) as t*m + t). Each such factor is rewritten as c*x^j, with
// j = x*D(f)/f and c = f/x^j both free of x, which is the same value. Only C*x^k*exp(E) with k <= -1
// (expPowerPrimitive) and an exp times a sin, cos, sinh or cosh (expTrigMonomialPiece) are taken; every
// other term declines as before.
func (s *sfbpEngine) expTermPiece(term ast.Expr) (ast.Expr, bool) {
	nums, dens, sign := collectMulFactors(term)
	x := ast.NewVar(s.variable)
	split := func(f ast.Expr) (ast.Expr, bool) {
		if !containsVariable(f, s.variable) || !sfbpIsPolynomial(f, s.variable) {
			return f, true
		}
		if sym, isSym := f.(*ast.Symbol); isSym && sym.Name == s.variable {
			return f, true
		}
		df, ok := sfbpParse(computeDerivative(f, s.variable))
		if !ok {
			return nil, false
		}
		j, isInt := sfbpSmallInteger(s.tidy(ast.NewDiv(ast.NewMul(cloneExprAST(x), df), cloneExprAST(f))))
		if !isInt || j < 1 {
			return nil, false
		}
		power := ast.NewPower(cloneExprAST(x), ast.NewInteger(big.NewInt(j)))
		c := s.tidy(ast.NewDiv(cloneExprAST(f), power))
		if containsVariable(c, s.variable) {
			return nil, false
		}
		return ast.NewMul(c, cloneExprAST(power)), true
	}
	var top, bottom []ast.Expr
	for _, f := range nums {
		g, ok := split(f)
		if !ok {
			return nil, false
		}
		top = append(top, g)
	}
	for _, f := range dens {
		g, ok := split(f)
		if !ok {
			return nil, false
		}
		bottom = append(bottom, g)
	}
	var rebuilt ast.Expr = sfbpOne()
	if len(top) > 0 {
		rebuilt = multiplyExprs(top)
	}
	if len(bottom) > 0 {
		rebuilt = ast.NewDiv(rebuilt, multiplyExprs(bottom))
	}
	if sign < 0 {
		rebuilt = sfbpNegate(rebuilt)
	}
	m, ok := sfbpReadMonomial(rebuilt, s.variable)
	if !ok || m.expArg == nil {
		return nil, false
	}
	total := ast.Expr(m.power)
	if m.gamma != nil {
		total = ast.NewAdd(total, m.q)
	}
	total = sfbpCanonicalOrder(total)
	if m.trigArg != nil {
		return s.expTrigMonomialPiece(m, total)
	}
	k, isInt := sfbpSmallInteger(total)
	if m.gamma != nil || m.logDen != nil || !isInt || k > -1 || k < -sfbpLargeExpPower {
		return nil, false
	}
	prim, okP := s.expPowerPrimitive(k, m.expArg)
	if !okP {
		return nil, false
	}
	return ast.NewMul(cloneExprAST(m.constant), prim), true
}

// expTrigMonomialPiece integrates C*x^k*exp(E)*F(theta) for F in sin, cos, sinh, cosh and an integer k,
// a monomial the by-parts remainders of Si, Ci, S and C leave next to exp(beta*u). F is written by Euler's
// formula (NIST 4.14.1-4.14.2, 4.28.1-4.28.2) as c1*exp(eps*theta) + c2*exp(-eps*theta), eps = i or 1, and
// each exp(E +- eps*theta) is integrated by expPowerPrimitive. ok=false leaves the monomial as before: to the
// pipeline, which answers the elementary cases (k >= 0, affine exponents) in real form.
func (s *sfbpEngine) expTrigMonomialPiece(m sfbpMonomial, total ast.Expr) (ast.Expr, bool) {
	if m.gamma != nil || m.logDen != nil {
		return nil, false
	}
	k, isInt := sfbpSmallInteger(total)
	if !isInt || k > sfbpLargeExpPower || k < -sfbpLargeExpPower {
		return nil, false
	}
	imaginary, okI := sfbpParse("i")
	if !okI {
		return nil, false
	}
	half := func(num int64) ast.Expr { return sfbpRat(big.NewRat(num, 2)) }
	var eps, cPlus, cMinus ast.Expr
	switch m.trigName {
	case "sin": // sin t = (e^(it) - e^(-it))/(2i) = (-i/2) e^(it) + (i/2) e^(-it)
		eps = imaginary
		cPlus = ast.NewMul(half(-1), cloneExprAST(imaginary))
		cMinus = ast.NewMul(half(1), cloneExprAST(imaginary))
	case "cos": // cos t = (e^(it) + e^(-it))/2
		eps, cPlus, cMinus = imaginary, half(1), half(1)
	case "sinh": // sinh t = (e^t - e^(-t))/2
		eps, cPlus, cMinus = sfbpOne(), half(1), half(-1)
	case "cosh": // cosh t = (e^t + e^(-t))/2
		eps, cPlus, cMinus = sfbpOne(), half(1), half(1)
	default:
		return nil, false
	}
	var answer ast.Expr
	for _, part := range []struct {
		sign  int64
		coeff ast.Expr
	}{{1, cPlus}, {-1, cMinus}} {
		shift := ast.NewMul(ast.NewMul(ast.NewInteger(big.NewInt(part.sign)), cloneExprAST(eps)), cloneExprAST(m.trigArg))
		exponent := s.tidy(ast.NewAdd(cloneExprAST(m.expArg), shift))
		prim, ok := s.expPowerPrimitive(k, exponent)
		if !ok {
			return nil, false
		}
		answer = sfbpAdd(answer, ast.NewMul(part.coeff, prim))
	}
	return ast.NewMul(cloneExprAST(m.constant), answer), true
}

// expPowerPrimitive is int x^k*exp(E) dx for E affine in x and k <= -1, or E quadratic in x and k = 0:
//
//	k = -1:  exp(gamma)*Ei(delta*x),  E = gamma + delta*x                       (NIST 6.2.5)
//	k < -1:  x^(k+1)*exp(E)/(k+1) - delta/(k+1) * int x^(k+1)*exp(E) dx        (by parts)
//	k = 0, E = p*x^2 + q*x + r:  exp(r - q^2/(4p))*sqrt(pi)/(2s)*erf(s*(x + q/(2p))),  s = sqrt(-p)
//
// the last by DLMF 7.2.1 and 7.4.1 (see the file comment). ok=false for every other monomial.
func (s *sfbpEngine) expPowerPrimitive(k int64, exponent ast.Expr) (ast.Expr, bool) {
	x := ast.NewVar(s.variable)
	d1, ok := sfbpParse(computeDerivative(exponent, s.variable))
	if !ok {
		return nil, false
	}
	d1 = s.tidy(d1)
	if sfbpIsZero(d1) {
		return nil, false
	}
	at0 := func(e ast.Expr) ast.Expr { return s.tidy(substituteSymbolAST(cloneExprAST(e), s.variable, sfbpZero())) }
	if !containsVariable(d1, s.variable) {
		if k > -1 {
			return nil, false
		}
		gamma := at0(exponent)
		var prim ast.Expr = sfbpWithExp(sfbpOne(), gamma)
		prim = ast.NewMul(prim, ast.NewCall("Ei", s.tidy(ast.NewMul(cloneExprAST(d1), x))))
		for j := int64(-1); j > k; j-- {
			// int x^(j-1)*exp(E) = x^j*exp(E)/j - (delta/j)*int x^j*exp(E), read upwards from j = -1.
			jr := ast.NewInteger(big.NewInt(j))
			head := ast.NewDiv(ast.NewMul(ast.NewPower(cloneExprAST(x), cloneExprAST(jr)), ast.NewCall("exp", cloneExprAST(exponent))), cloneExprAST(jr))
			prim = ast.NewSub(head, ast.NewMul(ast.NewDiv(cloneExprAST(d1), cloneExprAST(jr)), prim))
		}
		return prim, true
	}
	d2, ok := sfbpParse(computeDerivative(d1, s.variable))
	if !ok || k != 0 {
		return nil, false
	}
	d2 = s.tidy(d2)
	if containsVariable(d2, s.variable) || sfbpIsZero(d2) {
		return nil, false
	}
	p := s.tidy(ast.NewMul(sfbpRat(big.NewRat(1, 2)), d2))
	q := at0(d1)
	r := at0(exponent)
	root := ast.NewCall("sqrt", s.tidy(sfbpNegate(cloneExprAST(p))))
	shift := s.tidy(ast.NewDiv(cloneExprAST(q), ast.NewMul(ast.NewInteger(big.NewInt(2)), cloneExprAST(p))))
	constant := s.tidy(ast.NewSub(cloneExprAST(r), ast.NewDiv(ast.NewMul(cloneExprAST(q), cloneExprAST(q)), ast.NewMul(ast.NewInteger(big.NewInt(4)), cloneExprAST(p)))))
	erf := ast.NewCall("erf", ast.NewMul(cloneExprAST(root), ast.NewAdd(cloneExprAST(x), shift)))
	scale := ast.NewDiv(ast.NewCall("sqrt", ast.NewVar("pi")), ast.NewMul(ast.NewInteger(big.NewInt(2)), root))
	return ast.NewMul(sfbpWithExp(scale, constant), erf), true
}
