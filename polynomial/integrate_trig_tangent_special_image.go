package polynomial

// Tangent-chart images integrated in special functions (RUBI batch 23, Ferratica-r5iaw).
//
// RUBI 4.3 has ~110 rows such as
//
//	(e*sec(c+d*x))^m*(a+i*a*tan(c+d*x))^n,   sec(c+d*x)*(a+i*a*tan(c+d*x))^n,
//	cos(c+d*x)^2*(a+b*tan(c+d*x))^n,   tan(c+d*x)^m*(A+B*tan(c+d*x))/(a+b*tan(c+d*x)),
//
// whose answers are Gauss 2F1 / Appell F1 functions of tan. The tangent chart of the odd-parity route
// (integrate_trig_tangent_chart.go) has the right coordinate, u = tan(theta), but (1) it declines a
// symbolic power of an odd power of cos ((e*sec)^m, (e*cos)^m, sin^m) and an integrand of odd total
// parity (sec*(a+i*a*tan)^n), and (2) the images it does build are integrated as nested requests, where the
// special-function routes never run (they are outermost-only on purpose: last-resort-routes rule). Those
// routes answer the images when the images are given to them directly. This post-failure route builds
// the image itself and hands it to their candidate builders, then checks the assembled answer against the
// ORIGINAL integrand.
//
// MATHEMATICS. theta = alpha + beta*x, kept = tan (cot chart: cot), w = cos (cot chart: sin),
// D(kept(theta)) = +-beta*(1+kept^2). Notation of integrate_trig_tangent_chart.go: a subexpression has
// the form (R, k), its value being R(u)*w^k with u = kept(theta), and w^2 = 1/(1+u^2) as values.
//
//  1. Symbolic powers. A top-level factor F = B^p, p free of x and not a numeric literal, B of form (R, k):
//
//     F = kappa * R(u)^p * (1+u^2)^(-k*p/2),   kappa = B^p / (R(kept)^p * (1+kept^2)^(-k*p/2)).
//
//     kappa has zero logarithmic derivative: D log B = D log R + k*D log w, and
//     D log w = -tan*beta (tan chart) or cot*beta (cot chart), while (k/2)*D log(1+kept^2) = k*tan*beta
//     (tan chart) or -k*cot*beta (cot chart); the two cancel. For principal powers this is the unwinding
//     number identity (z1*z2)^w = z1^w*z2^w*exp(2*pi*i*w*K(ln z1 + ln z2)) and (z^v)^w = z^(vw)*exp(2*pi*i*w*K(v*ln z))
//     (Corless-Jeffrey, The Unwinding Number, SIGSAM Bulletin 30(2), 1996, Theorem 5(b),(c), p.31): kappa is
//     exp(2*pi*i*(integer-valued K)*...), piecewise constant, hence locally constant. The literal rational
//     exponents keep their existing rules (normalizeTopLevelMonomialRadicals, kappa^q = 1, Lemma 3.3.2).
//
//  2. Odd total parity. When the whole integrand has form (R, k) with k odd,
//
//     R*w^k = kappa_w * R*(1+u^2)^(-k/2),   kappa_w = w^k * (1+kept^2)^(k/2),
//
//     and kappa_w^2 = w^(2k)*(1+kept^2)^k = 1 as values, so kappa_w is algebraic over the constants, hence
//     constant on each interval of continuity (Bronstein, Symbolic Integration I, Lemma 3.3.2, the rule
//     oddParityKappaRewrite already uses).
//
//  3. The image h(u) = +-G(u)/(beta*(1+u^2)) (tangent chart theorem, integrate_trig_tangent_chart.go). Over
//     Q(i), when h has a linear base L = alpha*(1 + s*i*u), s = +-1, every power of a base q*(1+u^2) is split as
//
//     (q*(1+u^2))^E = rho * q^E * (1+i*u)^E * (1-i*u)^E,   L^E = rho' * alpha^E * (1+s*i*u)^E,
//
//     rho, rho' locally constant by the same Theorem 5(b) (exactly 1 for an integer E), and the powers of
//     (1+i*u) and of (1-i*u) are merged, z^A*z^B = z^(A+B) holding exactly for principal powers (one
//     logarithm). This is RUBI's sec^2 = (1+i*tan)*(1-i*tan) reduction; it leaves at most two non-integer
//     linear bases, a binomial product.
//
//  4. The image (and its split form) goes to the candidate builders of the special-function routes
//     (sfbpSymbolicBinomialSpecial, appellF1FallbackOutcome, sharedFactorRun, quadraticPowerRun,
//     quadraticTermwiseRun, sympowBinomialRun: NIST Handbook 15.5.1, 16.13.1 termwise). A candidate H must
//     certify against its own image; then kappa * rho(kept) * H(kept(theta)) has derivative F because the
//     factors are locally constant and D(H(kept)) = H'(kept)*D(kept) (chain rule). The assembled answer
//     ships only on the branch-aware complex-AD certificate against the ORIGINAL integrand.
//
// The route answers in special functions and is NEVER a non-elementarity verdict; a decline is "not
// handled". It runs after every older route, for the outermost request only.

import (
	"fmt"
	"math/big"
	"os"
	"strconv"
	"strings"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

// trigTangentSpecialImageReason is the certificate reason of the route.
const trigTangentSpecialImageReason = "Special-function antiderivative (NOT a proof that no elementary antiderivative exists) through the tangent chart " +
	"u = tan(theta) (or cot(theta)): D(u) = +-beta*(1+u^2) and the integrand rewritten as a function of u (Bronstein, Symbolic Integration I, " +
	"chain rule). A symbolic power B^p of a factor of form R*cos^k is written kappa*R^p*(1+u^2)^(-k*p/2) and an odd total power of cos as " +
	"kappa_w*(1+u^2)^(-k/2); kappa (zero logarithmic derivative, Corless-Jeffrey, The Unwinding Number, Thm 5(b),(c) p.31) and " +
	"kappa_w (kappa_w^2 = 1, Lemma 3.3.2) are locally constant and kept as written. Over Q(i), 1+u^2 = (1+i*u)*(1-i*u) is merged with a linear " +
	"base proportional to 1+-i*u, the ratio again locally constant. The image is integrated by the Gauss 2F1 / Appell F1 builders " +
	"(NIST Handbook 15.5.1, 16.13.1) and certified against itself; the assembled answer was checked against the original integrand by " +
	"branch-aware complex-AD differentiation."

// ttsiMaxCandidates bounds the image candidates tested per image form. It is a cost guard, not mathematics
// (CLAUDE.md §7): every candidate is certified, and the first that certifies is the answer; above the bound
// the route declines ("not handled").
const ttsiMaxCandidates = 12

// trigTangentSpecialImageFallbackOutcome is the post-failure route; see the file comment.
func trigTangentSpecialImageFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !containsTrigCall(parsed) || !oddParityHasRadicalOrSymbolicPower(parsed, variable) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	alias := ""
	if opts != nil {
		alias = opts.eulerAlias
	}
	debug := os.Getenv("BL_PREEXACT_DECISIONS") != ""
	start := time.Now()
	if debug {
		fmt.Fprintf(os.Stderr, "trig-tangent-special-image: reached for %q\n", expr)
	}
	answer, ver, ok := ttsiRun(parsed, expr, variable, params, alias)
	if debug {
		fmt.Fprintf(os.Stderr, "trig-tangent-special-image: answered=%v in %.2fs for %q\n", ok, time.Since(start).Seconds(), expr)
	}
	if !ok {
		return nil, false
	}
	reason := trigTangentSpecialImageReason
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "trig-tangent-special-image", "Tangent chart image in special functions", reason), true
}

// ttsiRun tries the tan and cot charts (the one with the simpler radicands first) and returns the first
// assembled answer that passes every check against the original integrand.
func ttsiRun(parsed ast.Expr, expr, variable string, params []string, alias string) (answer string, ver *VerificationResult, ok bool) {
	return ttsiRunWith(parsed, expr, variable, params, alias, ttsiCandidates)
}

// ttsiRunWith is ttsiRun with the candidate list of each image form given by candidates (the gated pre-core run of
// integrate_trig_tangent_two_powers_precore.go passes the partial-fraction builder alone).
func ttsiRunWith(parsed ast.Expr, expr, variable string, params []string, alias string,
	candidates func(ast.Expr, string, []string) []string) (answer string, ver *VerificationResult, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "trig-tangent-special-image panic on %q: %v\n", expr, r)
			}
			answer, ver, ok = "", nil, false
		}
	}()
	working, theta, thetaStr, beta, okP := oddParityPrepare(parsed, variable)
	if !okP || theta == nil {
		return "", nil, false
	}
	uVar := freshVariableName("u", parsed)
	order := []bool{false, true}
	if oddParityPrefersCot(parsed, variable) {
		order = []bool{true, false}
	}
	for _, cot := range order {
		b := &tangentChartBuilder{thetaStr: thetaStr, variable: variable, uVar: uVar, cot: cot, rationalRadicands: true}
		image, extras, okI := b.ttsiImage(working, theta, beta)
		if !okI || image == nil || containsVariable(image, variable) {
			continue
		}
		for _, form := range ttsiImageForms(image, uVar, params) {
			formText := sfbpKey(form.image)
			for _, cand := range candidates(form.image, uVar, params) {
				if !verifyHypergeometricAnswerByComplexAD(formText, cand, uVar).Certifies() {
					continue
				}
				H, okH := sfbpParse(cand)
				if !okH || containsVariable(H, variable) {
					continue
				}
				if text, v, okA := ttsiAssembleAndCertify(b, theta, extras, form.rho, H, expr, variable, params, alias); okA {
					return text, v, true
				}
			}
		}
	}
	return "", nil, false
}

// ttsiAssembleAndCertify maps an antiderivative H(u) of the image back to the variable, u = kept(theta), multiplies
// in the locally constant factors (extras, and rho at u = kept(theta)), and returns the answer only when it passes
// every check against the ORIGINAL integrand: branch-aware complex AD, the radical-relation and real-axis
// refuters, and the Euler-alias restoration.
func ttsiAssembleAndCertify(b *tangentChartBuilder, theta ast.Expr, extras []ast.Expr, rho, H ast.Expr, expr, variable string, params []string, alias string) (string, *VerificationResult, bool) {
	uVar := b.uVar
	keptCall := func() ast.Expr { return ast.NewCall(b.keptName(), cloneExprAST(theta)) }
	// The locally constant factors (kappa, kappa_w, rho at u = kept(theta)) are multiplied into one
	// factor whose identically spelled numerator and denominator factors cancel (tcCombineExtras).
	constants := append([]ast.Expr(nil), extras...)
	if rho != nil {
		constants = append(constants, substituteSymbolAST(cloneExprAST(rho), uVar, keptCall()))
	}
	back := substituteSymbolAST(cloneExprAST(H), uVar, keptCall())
	for _, factor := range tcCombineExtras(constants, nil) {
		back = ast.NewMul(factor, back)
	}
	text := strings.TrimSpace(formatExpr(back))
	if text == "" {
		return "", nil, false
	}
	v := verifyHypergeometricAnswerByComplexAD(expr, text, variable)
	if !v.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "trig-tangent-special-image not certified on %q: %s (%s)\n", expr, text, v.Details)
		}
		return "", nil, false
	}
	if _, bad := radicalRelationDefect(text, variable, params); bad {
		return "", nil, false
	}
	if b21RealAxisRefutes("trig-tangent-special-image", expr, text, variable, params) {
		return "", nil, false
	}
	if alias != "" && !certifiesWithEulerRestored(expr, text, variable, alias) {
		return "", nil, false
	}
	return text, v, true
}

// ttsiImage builds the image h(u) of the whole integrand in this builder's chart, with the symbolic powers
// normalized (ttsiNormalizeSymbolicPowers) and an odd total power of w written through kappa_w. extras are
// the locally constant factors (functions of theta) that multiply the antiderivative of h.
func (b *tangentChartBuilder) ttsiImage(working, theta, beta ast.Expr) (image ast.Expr, extras []ast.Expr, ok bool) {
	extras = append(extras, b.normalizeTopLevelMonomialRadicals(working, theta)...)
	extras = append(extras, b.ttsiNormalizeSymbolicPowers(working, theta)...)
	f, ok := b.form(working)
	if !ok {
		return nil, nil, false
	}
	var g ast.Expr
	if f.k%2 == 0 {
		g = b.scaleByWPower(f.r, f.k/2)
	} else {
		// R*w^k = kappa_w * R*(1+u^2)^(-k/2), kappa_w = w^k*(1+kept^2)^(k/2), kappa_w^2 = 1 (file comment, 2).
		g = tcMul(f.r, ast.NewPower(b.wSquareInverse(), ast.NewNumberLiteral(big.NewRat(int64(-f.k), 2))))
		w := ast.NewCall(b.wName(), cloneExprAST(theta))
		keptSq := substituteSymbolAST(b.wSquareInverse(), b.uVar, ast.NewCall(b.keptName(), cloneExprAST(theta)))
		kappaW := tcMul(ast.NewPower(w, ast.NewNumberLiteral(big.NewRat(int64(f.k), 1))),
			ast.NewPower(keptSq, ast.NewNumberLiteral(big.NewRat(int64(f.k), 2))))
		extras = append(extras, kappaW)
	}
	den := b.jacobianFactor()
	if c, isConst := extractNumericConstant(beta); isConst {
		den = tcMul(ast.NewNumberLiteral(c), den)
	} else {
		den = ast.NewMul(cloneExprAST(beta), den)
	}
	if b.cot {
		g = tcNeg(g)
	}
	return tcDiv(g, den), extras, true
}

// ttsiNormalizeSymbolicPowers overrides every top-level factor F = B^p with p free of the variable and not a
// numeric literal, and B of form (R, k) with k != 0, by R^p*(1+u^2)^(-k*p/2), and returns the locally
// constant factors kappa (file comment, 1). A factor in a denominator contributes 1/kappa. k = 0 needs no
// kappa: B has the value R(u) and powerForm keeps the power of that value.
func (b *tangentChartBuilder) ttsiNormalizeSymbolicPowers(working, theta ast.Expr) []ast.Expr {
	if theta == nil {
		return nil
	}
	keptCall := func() ast.Expr { return ast.NewCall(b.keptName(), cloneExprAST(theta)) }
	var extras []ast.Expr
	var walk func(e ast.Expr, inDen bool)
	walk = func(e ast.Expr, inDen bool) {
		if u, isUnary := e.(*ast.UnaryExpr); isUnary {
			walk(u.Expr, inDen)
			return
		}
		n, isBin := e.(*ast.BinaryExpr)
		if !isBin {
			return
		}
		switch n.Op {
		case ast.BinaryMul:
			walk(n.Left, inDen)
			walk(n.Right, inDen)
			return
		case ast.BinaryDiv:
			walk(n.Left, inDen)
			walk(n.Right, !inDen)
			return
		case ast.BinaryPow:
		default:
			return
		}
		if containsVariable(n.Right, b.variable) || !containsVariable(n.Left, b.variable) {
			return
		}
		if _, isLit := extractSimpleRationalLiteral(n.Right); isLit {
			return // numeric exponents keep the chart's own rules
		}
		if _, done := b.override[e]; done {
			return
		}
		f, ok := b.form(n.Left)
		if !ok || f.k == 0 {
			return
		}
		p := func() ast.Expr { return cloneExprAST(n.Right) }
		sExp := func() ast.Expr {
			return ast.NewMul(ast.NewNumberLiteral(big.NewRat(int64(-f.k), 2)), p())
		}
		r := cloneExprAST(f.r)
		if tcPolynomialInU(r, b.uVar) {
			r = tcExpandedRadicand(r, b.uVar)
		}
		var image, rTheta ast.Expr
		if !isOneLiteral(r) {
			image = ast.NewPower(cloneExprAST(r), p())
			rTheta = ast.NewPower(substituteSymbolAST(cloneExprAST(r), b.uVar, keptCall()), p())
		}
		image = tcMul(image, ast.NewPower(b.wSquareInverse(), sExp()))
		keptSq := substituteSymbolAST(b.wSquareInverse(), b.uVar, keptCall())
		rTheta = tcMul(rTheta, ast.NewPower(keptSq, sExp()))
		kappa := tcDiv(cloneExprAST(e), rTheta)
		if inDen {
			kappa = tcDiv(tcOne(), kappa)
		}
		if b.override == nil {
			b.override = map[ast.Expr]tangentChartForm{}
		}
		b.override[e] = tangentChartForm{image, 0}
		extras = append(extras, kappa)
	}
	walk(working, false)
	return extras
}

// ttsiForm is one form of the image: the image itself, or its Q(i) split with the locally constant ratio rho
// (a function of the chart variable) that multiplies the split form's antiderivative.
type ttsiForm struct {
	image ast.Expr
	rho   ast.Expr
}

// ttsiImageForms returns the image and, when it applies, its Q(i) split (file comment, 3), split first.
func ttsiImageForms(image ast.Expr, uVar string, params []string) []ttsiForm {
	forms := []ttsiForm{{image: image}}
	if split, rho, ok := ttsiConjugateSplit(image, uVar, params); ok {
		forms = append([]ttsiForm{{image: split, rho: rho}}, forms...)
	}
	return forms
}

// ttsiConjugateSplit writes the powers of the bases q*(1+u^2) and alpha*(1+-i*u) of the image as powers of
// (1+i*u) and (1-i*u) and merges them (file comment, 3). ok=false when the image has no linear base
// proportional to 1+-i*u or no base proportional to 1+u^2.
func ttsiConjugateSplit(image ast.Expr, uVar string, params []string) (ast.Expr, ast.Expr, bool) {
	if !astMentionsImaginaryUnit(image) {
		return nil, nil, false
	}
	eng := &sfbpEngine{variable: uVar, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	factors := spFlatten(sfbpNormalForm(cloneExprAST(image), uVar), false, nil)
	one := func() ast.Expr { return ast.NewNumberLiteral(big.NewRat(1, 1)) }
	iu := func(s int64) ast.Expr {
		if s < 0 {
			return ast.NewSub(one(), ast.NewMul(trigEulerImaginaryUnit(), ast.NewVar(uVar)))
		}
		return ast.NewAdd(one(), ast.NewMul(trigEulerImaginaryUnit(), ast.NewVar(uVar)))
	}
	var plusExp, minusExp ast.Expr
	addExp := func(acc *ast.Expr, e ast.Expr) {
		if *acc == nil {
			*acc = e
		} else {
			*acc = ast.NewAdd(*acc, e)
		}
	}
	var rest []spFactor
	var rhoNum, rhoDen []ast.Expr
	linear, quadratic := 0, 0
	for _, f := range factors {
		if !containsVariable(f.base, uVar) {
			rest = append(rest, f)
			continue
		}
		E := f.exponent()
		if alpha, beta, okL := spLinearParts(f.base, uVar, eng); okL {
			if s, okS := ttsiImaginaryRatio(alpha, beta, uVar); okS {
				linear++
				if !ttsiIsOne(alpha) {
					rest = append(rest, spFactor{base: alpha, exp: cloneExprAST(E)})
				}
				if s > 0 {
					addExp(&plusExp, cloneExprAST(E))
				} else {
					addExp(&minusExp, cloneExprAST(E))
				}
				if !spIsIntegerExponent(E) {
					rhoNum = append(rhoNum, ast.NewPower(cloneExprAST(f.base), cloneExprAST(E)))
					if !ttsiIsOne(alpha) {
						rhoDen = append(rhoDen, ast.NewPower(cloneExprAST(alpha), cloneExprAST(E)))
					}
					rhoDen = append(rhoDen, ast.NewPower(iu(s), cloneExprAST(E)))
				}
				continue
			}
		}
		if q, okQ := ttsiConjugateQuadratic(f.base, uVar); okQ {
			quadratic++
			if !ttsiIsOne(q) {
				rest = append(rest, spFactor{base: q, exp: cloneExprAST(E)})
			}
			addExp(&plusExp, cloneExprAST(E))
			addExp(&minusExp, cloneExprAST(E))
			if !spIsIntegerExponent(E) {
				rhoNum = append(rhoNum, ast.NewPower(cloneExprAST(f.base), cloneExprAST(E)))
				if !ttsiIsOne(q) {
					rhoDen = append(rhoDen, ast.NewPower(cloneExprAST(q), cloneExprAST(E)))
				}
				rhoDen = append(rhoDen, ast.NewPower(iu(1), cloneExprAST(E)), ast.NewPower(iu(-1), cloneExprAST(E)))
			}
			continue
		}
		rest = append(rest, f)
	}
	if linear == 0 || quadratic == 0 {
		return nil, nil, false
	}
	for _, side := range []struct {
		s   int64
		exp ast.Expr
	}{{1, plusExp}, {-1, minusExp}} {
		if side.exp == nil {
			continue
		}
		ex := eng.tidy(side.exp)
		if sfbpIsZero(ex) {
			continue
		}
		rest = append(rest, spFactor{base: iu(side.s), exp: ex})
	}
	split := spProduct(rest)
	var rho ast.Expr
	if len(rhoNum) > 0 {
		num, den := rhoNum[0], rhoDen[0]
		for _, t := range rhoNum[1:] {
			num = ast.NewMul(num, t)
		}
		for _, t := range rhoDen[1:] {
			den = ast.NewMul(den, t)
		}
		rho = ast.NewDiv(num, den)
	}
	return split, rho, true
}

// ttsiIsOne reports whether e is the rational constant 1 in any spelling (1, 1+0^2, 2/2).
func ttsiIsOne(e ast.Expr) bool {
	r, ok := evalNumericRationalConstant(e)
	return ok && r.Cmp(big.NewRat(1, 1)) == 0
}

// ttsiExactZero reports whether d is identically zero as a rational function of uVar over
// Q(parameters), or over Q(i)(parameters) with i^2 = -1 when d mentions i: d is built by the field builder
// and canonicalized modulo the constant field's relations (CanonicalizeRationalFuncInConstantField), so the
// test is a literal zero test, never a numeric tolerance (Codex review of PR #378: a probe tolerance accepted
// 1+u^2+u^4/10^12 as 1+u^2). An expression the builder cannot read, or one that needs an extension of
// Q(params)(u), is "not zero": the caller then declines the grouping, which is safe.
func ttsiExactZero(d ast.Expr, uVar string) (zero bool) {
	defer func() {
		if recover() != nil {
			zero = false
		}
	}()
	if d == nil {
		return false
	}
	work := cloneExprAST(d)
	// The builder reads the symbol e as Euler's number: rename a parameter e for the polynomial work.
	if trigEulerMentionsEuler(work) {
		used := map[string]bool{}
		collectFreeSymbols(work, used)
		name := "ezq"
		for k := 1; used[name]; k++ {
			name = "ezq" + strconv.Itoa(k)
		}
		work = substituteSymbolAST(work, "e", &ast.Symbol{Name: name})
	}
	builder := NewFieldBuilderWithParams(uVar, collectFreeParams(work, uVar))
	rf, err := builder.Build(work)
	if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) > 0 {
		return false
	}
	rf = rf.Simplify()
	if rf.IsZero() {
		return true
	}
	if builder.imagVar != "i" || !constantFieldContainsImaginaryUnit(builder.Field) {
		return false
	}
	canonical, err := CanonicalizeRationalFuncInConstantField(rf, builder.Field)
	return err == nil && canonical != nil && canonical.Simplify().IsZero()
}

// ttsiImaginaryRatio reports s = +-1 when beta = s*i*alpha exactly (ttsiExactZero) and alpha is not zero.
func ttsiImaginaryRatio(alpha, beta ast.Expr, uVar string) (int64, bool) {
	if alpha == nil || beta == nil || ttsiExactZero(alpha, uVar) {
		return 0, false
	}
	for _, s := range []int64{1, -1} {
		sI := ast.NewMul(ast.NewNumberLiteral(big.NewRat(s, 1)), trigEulerImaginaryUnit())
		if ttsiExactZero(ast.NewSub(cloneExprAST(beta), ast.NewMul(sI, cloneExprAST(alpha))), uVar) {
			return s, true
		}
	}
	return 0, false
}

// ttsiConjugateQuadratic reports q when base = q*(1+u^2) identically, q free of u and not zero: q = base(0)
// and base - q*(1+u^2) is exactly zero (ttsiExactZero).
func ttsiConjugateQuadratic(base ast.Expr, uVar string) (ast.Expr, bool) {
	if !containsVariable(base, uVar) {
		return nil, false
	}
	q := substituteSymbolAST(cloneExprAST(base), uVar, ast.NewNumberLiteral(big.NewRat(0, 1)))
	if lit, isLit := evalNumericRationalConstant(q); isLit && lit != nil {
		if lit.Sign() == 0 {
			return nil, false
		}
		q = ast.NewNumberLiteral(lit)
	} else if ttsiExactZero(q, uVar) {
		return nil, false
	}
	onePlusUSq := ast.NewAdd(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewPower(ast.NewVar(uVar), ast.NewNumberLiteral(big.NewRat(2, 1))))
	if !ttsiExactZero(ast.NewSub(cloneExprAST(base), ast.NewMul(cloneExprAST(q), onePlusUSq)), uVar) {
		return nil, false
	}
	return q, true
}

// ttsiCandidates returns the candidate antiderivatives of the image from the special-function builders, in
// order, without duplicates, at most ttsiMaxCandidates. They are NOT certified here.
func ttsiCandidates(image ast.Expr, uVar string, params []string) []string {
	out := ttsiOlderCandidates(image, uVar, params)
	// Last: one or two powers of linear forms times a rational function of u, by partial fractions over Q(i) into
	// 2F1 / Appell F1 terms (integrate_trig_tangent_two_powers.go, Ferratica-at9jm.5). After the older
	// builders, so every image they answer keeps its answer.
	if len(out) < ttsiMaxCandidates {
		if text, ok := ttpImageAntiderivativeText(cloneExprAST(image), uVar, params); ok {
			dup := isNonElementaryOutputString(text)
			for _, prev := range out {
				dup = dup || prev == text
			}
			if !dup {
				out = append(out, text)
			}
		}
	}
	return out
}

// ttsiOlderCandidates is the candidate list of the batch-23 builders (binomial special, Appell F1 fallback,
// shared-factor, quadratic-power, quadratic-termwise, sympow), in that order.
func ttsiOlderCandidates(image ast.Expr, uVar string, params []string) []string {
	var out []string
	seen := map[string]bool{}
	add := func(text string) {
		text = strings.TrimSpace(text)
		if text != "" && !seen[text] && len(out) < ttsiMaxCandidates && !isNonElementaryOutputString(text) {
			seen[text] = true
			out = append(out, text)
		}
	}
	if ans, ok := sfbpSymbolicBinomialSpecial(cloneExprAST(image), uVar); ok {
		add(ans)
	}
	if outcome, ok := appellF1FallbackOutcome(sfbpKey(image), uVar, nil, nil, nil); ok && outcome != nil &&
		outcome.Status == IntegrationStatusSuccess {
		add(outcome.Formatted)
	}
	for _, run := range []func(ast.Expr, string, []string) []string{sharedFactorRun, quadraticPowerRun, quadraticTermwiseRun, sympowBinomialRun} {
		for _, text := range run(cloneExprAST(image), uVar, params) {
			add(text)
		}
	}
	return out
}
