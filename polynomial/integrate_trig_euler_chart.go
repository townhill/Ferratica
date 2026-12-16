package polynomial

// Euler chart w = exp(i*theta) for imaginary-unit trig/radical integrands (Ferratica-klwpd).
//
// The RUBI families 4.3.1.2 / 4.3.2.1 / 4.3.3
//
//	sec(c+d*x)^m * (a + i*a*tan(c+d*x))^(n/2),   cos(c+d*x)^m / sqrt(a + i*a*tan(c+d*x)),   ...
//
// carry the imaginary unit i and a radical of a trig function of ONE argument theta = c+d*x. Over a
// constant field that contains i, 1 + tan^2 = (1 + i tan)(1 - i tan) splits, so the field builder's
// tower for such an integrand is a compositum of radicals (or an elliptic-looking curve), and the exact
// core's algebraic Hermite step declines it. The u = tan(theta) chart of integrate_trig_tangent_chart.go
// needs EVEN parity and its images (1/(sqrt(a+i*a*u)*(1+u^2)^2)) fail in the core over Q(i) as well.
// With w = e^(i*theta) the same integrands become radicals of RATIONAL functions of w, which the
// pipeline integrates directly.
//
// THEOREM (Euler's formulas and the chain rule). Let theta have slope beta = dtheta/dx, a nonzero
// expression free of x, let i = sqrt(-1) be in the constant field, and put w = e^(i*theta). As
// identities of VALUES (w is never zero),
//
//	sin theta = (w - w^(-1))/(2i) = -i (w^2 - 1)/(2w),      cos theta = (w^2 + 1)/(2w),
//
// so tan, cot, sec and csc are rational in w with coefficients in Q(i). Every radicand of the
// integrand keeps its VALUE when it is rewritten this way, hence its PRINCIPAL radical is unchanged: no
// branch is chosen and no radical is split, merged or extracted. The integrand is therefore exactly
// F = G(w) (as a function of x, with w = e^(i*theta(x))). Since D(w) = i*beta*w, the chain rule
// (Bronstein, Symbolic Integration I, section 3.2, Lemma 3.2.2: D(H(w)) = H'(w) * D(w)) gives
//
//	int F dx = H(e^(i*theta))   for any antiderivative H of   h(w) = G(w) / (i * beta * w).
//
// This is the chart form of the change of monomial Bronstein states for a hypertangent over a field
// containing sqrt(-1) (Symbolic Integration I, section 5.10, printed p.166: k(t) = k(theta') with
// theta' = (sqrt(-1) - t)/(sqrt(-1) + t) hyperexponential; for t = tan(theta) that theta' is
// e^(2 i theta)). Here it is applied to the integrand's own sin/cos form, so it needs no parity and no
// tangent-only hypothesis.
//
// HYPOTHESES AND WHERE CHECKED.
//   - The integrand itself mentions i (astMentionsImaginaryUnit). A real integrand never gets a
//     complex-exponential answer: that is why the field builder's Euler mode is disabled
//     (shouldUseComplexExpTrig in builder.go), and this route keeps the same discipline.
//   - It has a radical or a fractional / symbolic power of an x-dependent base
//     (oddParityHasRadicalOrSymbolicPower). Pure rational trig integrands are the Risch machinery's job.
//   - ONE trig argument theta that depends on x, with an x-free nonzero slope (oddParityPrepare), and
//     every x-dependence of the integrand is through sin(theta) / cos(theta) of that argument (after
//     tan/cot/sec/csc are rewritten): a bare x, another function of x or another trig argument declines
//     (trigEulerImage). Only sqrt and cbrt calls, powers, sums, products and quotients carry the
//     substitution; any other call with an x-dependent argument declines.
//
// BRANCH-SENSITIVE STEPS. None. Only value identities are used (the Euler formulas, w != 0); the
// back-substitution w -> exp(i*theta) puts the same value back. The answer is H evaluated at that value,
// with whatever branches the INNER integration chose for H, which the final check below examines.
//
// MERGED RADICALS (integrate_trig_euler_chart_merge.go). A product of SEVERAL radicals of different
// rational functions of w (RUBI 4.3.1.2 / 4.3.2.1: sqrt(e cos)*sqrt(a + i a tan), (d sec)^(2/3)*(a + i a
// tan)^(5/3), sqrt(a + i a tan)/sqrt(tan)), or one radical whose radicand hides a perfect power (cot*sqrt(a
// + i a tan): 2 a w^2/(w^2+1)), is a radical compositum for the inner pipeline although the PRODUCT of the
// radicands collapses (e cos * (a + i a tan) = e a w). For top-level radical factors R_j = B_j^(p_j) with
// common denominator q of the exponents, M = prod B_j(w)^(q p_j) is a rational function of w with
// (prod R_j)^q = M, so kappa1 = prod R_j / M^(1/q) satisfies kappa1^q = 1; writing M = c P^q T (c free of
// w, P rational, T a polynomial radicand with no q-th power left) gives
//
//	F = kappa * rest(w) * P(w) * T(w)^(1/q),   kappa = prod R_j / (P(w) T(w)^(1/q)) at w = exp(i*theta),
//
// where kappa^q = c is x-free: kappa is algebraic over the constants, hence a constant of the derivation
// (Bronstein, Symbolic Integration I, section 3.3, Lemma 3.3.2) and locally constant on the domain
// (Corless-Jeffrey fix which branch a radical denotes and never alter the algebra). So int F dx =
// kappa * H(exp(i*theta)) for H an antiderivative of rest(w) P(w) T(w)^(1/q) / (i beta w); kappa is written
// with the integrand's OWN radicals and multiplies the back-substituted answer (oddParityPart.extra). The
// merged image is tried first and the plain image follows if it yields nothing.
//
// ACCEPTANCE. The image is integrated by integrateInnerOutcome, exactly as the odd-parity chart does
// (oddParityIntegratePart). When innerOutcomeEvidenceFor certifies the inner answer, the route returns
// exactProof = true unless an independent check of the FINAL answer against the original integrand
// REFUTES it (a rendered Mismatch, or a Refuted branch-aware complex-AD record). Otherwise the inner
// formula is a candidate that ships only on a CONFIRMING final check: verifyRenderedAnswerNumeric ==
// renderedMatch (complex samples with every parameter bound at BOTH signs, i evaluated as the imaginary
// unit; the same verifier RubiResultEquivalent applies to trig/radical rows) or, for an AppellF1 /
// Hypergeometric2F1 answer the rendered verifier cannot evaluate, verifyHypergeometricAnswerByComplexAD.
// A decline is "not handled", never a verdict about the integral.

import (
	"math/big"
	"strconv"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// trigEulerImaginaryUnit is the imaginary unit as the parser reads the identifier i (a complex literal,
// not a symbol), so that every evaluator treats an AST built here like the user's own.
func trigEulerImaginaryUnit() ast.Expr {
	return ast.NewComplex(nil, big.NewFloat(1))
}

// trigEulerFreshVar is a chart-variable name that equals no symbol of the integrand even up to case (the
// inner pipeline tells RUBI's A and a apart only through oddParityCaseRenames, which never renames
// against the chart variable).
func trigEulerFreshVar(expr ast.Expr) string {
	used := map[string]bool{}
	collectFreeSymbols(expr, used)
	lower := map[string]bool{}
	for name := range used {
		lower[strings.ToLower(name)] = true
	}
	name := "w"
	for k := 1; lower[name]; k++ {
		name = "w" + strconv.Itoa(k)
	}
	return name
}

// tryIntegrateTrigEulerChart integrates F(sin theta, cos theta) with radicals and the imaginary unit by
// the Euler chart w = exp(i*theta). See the file comment. (_, false) means "not handled".
//
// Two images are tried. The MERGED image (integrate_trig_euler_chart_merge.go) collapses the top-level
// radical factors into one radical of a polynomial in w with its perfect powers extracted, at the price of
// a locally constant factor kappa; it applies only when it changes something (two or more radicals, or a
// perfect power to extract from one). The PLAIN image of the file comment substitutes the integrand as it
// stands. The merged image goes first: with two or more radicals the plain image is a radical compositum
// the inner pipeline declines, and with one radical whose radicand hides a perfect power it can take
// minutes (cot(x)*sqrt(1+i*tan(x)): about 9.5 minutes through the plain image, half a second merged). The
// plain image follows when the merged one is not applicable or yields no accepted answer, so no integrand
// the route answered before is lost.
func tryIntegrateTrigEulerChart(expr ast.Expr, variable string, exactProof *bool, parent *IntegrateOptions) (string, bool) {
	if exactProof != nil {
		*exactProof = false
	}
	if expr == nil || variable == "" ||
		!astMentionsImaginaryUnit(expr) ||
		!containsTrigCall(expr) ||
		!oddParityHasRadicalOrSymbolicPower(expr, variable) {
		return "", false
	}
	// No elementary antiderivative exists (tangent-chart certificate): the nested request cannot find one
	// (integrate_trig_chart_nonelementary_skip.go, Ferratica-mjw0q).
	if trigChartsSkipProvedNonElementary(expr, variable, parent) {
		return "", false
	}
	working, theta, thetaStr, beta, ok := oddParityPrepareWith(expr, variable, false)
	if !ok {
		return "", false
	}
	wVar := trigEulerFreshVar(expr)

	attemptMerged := func(plan *trigEulerMergePlan) (string, bool) {
		return trigEulerAcceptImage(expr, theta, plan.image, plan.extras, wVar, variable, exactProof, parent)
	}
	attemptPlain := func() (string, bool) {
		image, ok := trigEulerImage(working, thetaStr, wVar, variable, beta)
		if !ok {
			return "", false
		}
		return trigEulerAcceptImage(expr, theta, image, nil, wVar, variable, exactProof, parent)
	}

	if plan, merged := trigEulerMergedImage(working, theta, thetaStr, wVar, variable, beta); merged {
		if answer, accepted := attemptMerged(plan); accepted {
			return answer, true
		}
		if exactProof != nil {
			*exactProof = false
		}
	}
	return attemptPlain()
}

// trigEulerAcceptImage integrates one image h(w), maps the antiderivative back by w -> exp(i*theta),
// multiplies it by the locally constant factors `extras` (the kappa of a merged image; none for the plain
// image) and applies the acceptance rule of the file comment to the finished answer.
func trigEulerAcceptImage(expr, theta, image ast.Expr, extras []ast.Expr, wVar, variable string, exactProof *bool, parent *IntegrateOptions) (string, bool) {
	return trigChartAcceptImage(expr, theta, image, extras, wVar, variable, exactProof, oddParityChartEuler, "trig-euler-chart", parent)
}

// trigChartAcceptImage is trigEulerAcceptImage for any chart whose back-substitution oddParityIntegratePart
// knows (the Euler chart, the half-angle chart of integrate_trig_half_angle_chart.go); route names the
// route in the decline reports; parent is the request the chart is a stage of (nil for none).
func trigChartAcceptImage(expr, theta, image ast.Expr, extras []ast.Expr, wVar, variable string, exactProof *bool,
	chart oddParityChart, route string, parent *IntegrateOptions) (string, bool) {
	return trigChartAcceptImages(expr, theta, []ast.Expr{image}, extras, wVar, variable, exactProof, chart, route, parent)
}

// trigChartAcceptImages is trigChartAcceptImage for an image written as a sum of images, each integrated
// separately (oddParityIntegratePart sums the inner answers).
func trigChartAcceptImages(expr, theta ast.Expr, images, extras []ast.Expr, wVar, variable string, exactProof *bool,
	chart oddParityChart, route string, parent *IntegrateOptions) (string, bool) {
	part := oddParityPart{chart: chart, images: images, extra: extras}
	back, certified, imageTexts, ok := oddParityIntegratePart(expr, theta, part, wVar, variable, parent)
	if !ok || back == nil {
		return "", false
	}
	if len(extras) > 0 {
		back = trigEulerCancelCommonFactors(back)
	}
	answer := strings.TrimSpace(formatExpr(back))
	if answer == "" {
		return "", false
	}
	imageText := strings.Join(imageTexts, " + ")
	integrand := strings.TrimSpace(formatExpr(expr))
	special := oddParityHasSpecialFunction(answer)

	if certified {
		// The inner answer is certified; the independent final check can only veto.
		if trigEulerFinalAnswerRefuted(integrand, answer, variable, special) {
			reportInnerEvidenceDecline(route, "final answer refuted", imageText)
			return "", false
		}
		if exactProof != nil {
			*exactProof = true
		}
		return answer, true
	}
	// No inner certificate: the formula is only a candidate, accepted on a confirming final check.
	if special {
		if !verifyHypergeometricAnswerByComplexAD(integrand, answer, variable).Certifies() {
			reportInnerEvidenceDecline(route, "complex-AD verification of the final answer did not certify", imageText)
			return "", false
		}
		return answer, true
	}
	if verifyRenderedAnswerNumeric(integrand, answer, variable) != renderedMatch {
		reportInnerEvidenceDecline(route, "numeric verification of the final answer did not match", imageText)
		return "", false
	}
	return answer, true
}

// trigEulerFinalAnswerRefuted is the veto-only check of a finished answer: a decisive refutation
// (rendered Mismatch, or a Refuted complex-AD record), never mere inconclusiveness.
func trigEulerFinalAnswerRefuted(integrand, answer, variable string, special bool) bool {
	if special {
		return verifyHypergeometricAnswerByComplexAD(integrand, answer, variable).Refuted()
	}
	return verifyRenderedAnswerNumeric(integrand, answer, variable) == renderedMismatch
}

// trigEulerImage builds h(w) = G(w) / (i*beta*w) from the sin/cos-normalized integrand `working`:
// sin(theta) -> -i*(w^2-1)/(2*w) and cos(theta) -> (w^2+1)/(2*w), nothing else changed. ok=false when
// the integration variable occurs outside a sin/cos of theta, when another trig call survives, or when a
// call other than sqrt/cbrt has an x-dependent argument.
func trigEulerImage(working ast.Expr, thetaStr, wVar, variable string, beta ast.Expr) (ast.Expr, bool) {
	g, ok := trigEulerSubstitute(working, thetaStr, wVar, variable)
	if !ok {
		return nil, false
	}
	return trigEulerFinishImage(trigEulerNormalizeRadicands(g, wVar), wVar, variable, beta)
}

// trigEulerSubstitute replaces sin(theta) by -i*(w^2-1)/(2*w) and cos(theta) by (w^2+1)/(2*w) in the
// sin/cos-normalized expression e (identities of values), changing nothing else. ok=false when the
// integration variable occurs outside a sin/cos of theta, when another trig call survives, or when a call
// other than sqrt/cbrt has an x-dependent argument.
func trigEulerSubstitute(e ast.Expr, thetaStr, wVar, variable string) (ast.Expr, bool) {
	return trigChartSubstitute(e, thetaStr, wVar, variable,
		"(-i*("+wVar+"^2-1)/(2*"+wVar+"))", "(("+wVar+"^2+1)/(2*"+wVar+"))")
}

// trigChartSubstitute replaces sin(theta) and cos(theta) by the given images (texts in the chart variable)
// in the sin/cos-normalized expression e, with the decline rules of trigEulerSubstitute.
func trigChartSubstitute(e ast.Expr, thetaStr, wVar, variable, sinText, cosText string) (ast.Expr, bool) {
	sinImage, err := parseStandaloneExpr(sinText)
	if err != nil || sinImage == nil {
		return nil, false
	}
	cosImage, err := parseStandaloneExpr(cosText)
	if err != nil || cosImage == nil {
		return nil, false
	}
	var subst func(e ast.Expr) (ast.Expr, bool)
	subst = func(e ast.Expr) (ast.Expr, bool) {
		switch n := e.(type) {
		case nil:
			return nil, false
		case *ast.NumberLiteral, *ast.ComplexLiteral:
			return e, true
		case *ast.Symbol:
			if n.Name == variable {
				return nil, false
			}
			return n, true
		case *ast.UnaryExpr:
			inner, ok := subst(n.Expr)
			if !ok {
				return nil, false
			}
			return &ast.UnaryExpr{Op: n.Op, Expr: inner}, true
		case *ast.BinaryExpr:
			l, okL := subst(n.Left)
			if !okL {
				return nil, false
			}
			r, okR := subst(n.Right)
			if !okR {
				return nil, false
			}
			return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}, true
		case *ast.CallExpr:
			if name, arg, isTrig := oddParityTrigCall(n); isTrig {
				if arg != thetaStr || (name != "sin" && name != "cos") {
					return nil, false // another argument, or a trig function the rewrite should have removed
				}
				if name == "sin" {
					return cloneExprAST(sinImage), true
				}
				return cloneExprAST(cosImage), true
			}
			if n.Callee == nil {
				return nil, false
			}
			if !containsVariable(n, variable) {
				return cloneExprAST(n), true
			}
			switch strings.ToLower(n.Callee.Name) {
			case "sqrt", "cbrt":
			default:
				return nil, false
			}
			args := make([]ast.Expr, len(n.Args))
			for i, a := range n.Args {
				img, ok := subst(a)
				if !ok {
					return nil, false
				}
				args[i] = img
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}, true
		}
		return nil, false
	}
	return subst(e)
}

// trigEulerFinishImageNoJacobian divides G(w) by w only: the constant 1/(i*beta) is left to the caller (the
// merged image multiplies it into the answer). It checks that the result is a function of w alone.
func trigEulerFinishImageNoJacobian(g ast.Expr, wVar, variable string) (ast.Expr, bool) {
	image := ast.Expr(ast.NewDiv(g, &ast.Symbol{Name: wVar}))
	if text := strings.TrimSpace(formatExpr(image)); text == "" {
		return nil, false
	} else if parsed, perrs := parser.Parse(text); len(perrs) > 0 || parsed == nil || containsVariable(parsed, variable) {
		return nil, false
	}
	return image, true
}

// trigEulerFinishImage divides G(w) by i*beta*w (the factor beta is dropped when it is the number 1) and
// checks that the result is a function of w alone, parameters aside.
func trigEulerFinishImage(g ast.Expr, wVar, variable string, beta ast.Expr) (ast.Expr, bool) {
	den := ast.Expr(ast.NewMul(trigEulerImaginaryUnit(), &ast.Symbol{Name: wVar}))
	if c, isConst := extractNumericConstant(beta); !isConst || c.Cmp(big.NewRat(1, 1)) != 0 {
		den = ast.NewMul(trigEulerImaginaryUnit(), ast.NewMul(cloneExprAST(beta), &ast.Symbol{Name: wVar}))
	}
	image := ast.Expr(ast.NewDiv(g, den))
	if text := strings.TrimSpace(formatExpr(image)); text == "" {
		return nil, false
	} else if parsed, perrs := parser.Parse(text); len(perrs) > 0 || parsed == nil || containsVariable(parsed, variable) {
		return nil, false
	}
	return image, true
}

// trigEulerRadicandMaxNodes bounds the size of a radicand put into canonical form (a performance
// guard only: a radicand that is left alone keeps its value, so nothing about correctness depends on it).
const trigEulerRadicandMaxNodes = 600

// trigEulerNormalizeRadicands puts every radicand of the image (the argument of a sqrt/cbrt, the base of
// a non-integer power) that is a rational function of w over Q(i)(params) into its canonical form
// num/den, with i^2 = -1 reduced and the denominator free of i (trigEulerCanonicalRational).
//
// WHY. Substituting the Euler formulas leaves products such as i*a*(-i)*(w^2-1) whose reduction
// i*(-i) = 1 the rationalization and Hermite machinery of the inner pipeline does not apply over Q(i)
// (astMentionsImaginaryUnit, integrate_symbolic_radical_rationalization.go: the exact core reduces
// modulo i^2+1, the routes in front of it do not). On sec(theta)*sqrt(a + i*a*tan(theta)) the raw
// radicand a + i*a*(-i)(w^2-1)/(2w) / ((w^2+1)/(2w)) makes the inner integration decline, while the same
// radicand written 2*a*w^2/(w^2+1) is integrated in about 0.1 s.
//
// The replacement is a rewrite to an expression with the SAME VALUE (guarded by oddParitySameValues at
// complex points), so the principal radical of every radicand is unchanged and no branch is chosen. Only
// radicands are rewritten; every other factor of the image keeps its (factored) shape.
func trigEulerNormalizeRadicands(e ast.Expr, wVar string) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: trigEulerNormalizeRadicands(n.Expr, wVar)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = trigEulerNormalizeRadicands(a, wVar)
		}
		if n.Callee != nil && len(args) == 1 {
			switch strings.ToLower(n.Callee.Name) {
			case "sqrt", "cbrt":
				args[0] = trigEulerCanonicalRational(args[0], wVar)
			}
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.BinaryExpr:
		l := trigEulerNormalizeRadicands(n.Left, wVar)
		r := trigEulerNormalizeRadicands(n.Right, wVar)
		if n.Op == ast.BinaryPow {
			if _, isInt := oddParityIntLiteral(r); !isInt {
				l = trigEulerCanonicalRational(l, wVar)
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}
	}
	return e
}

// trigEulerCanonicalRational returns the canonical form of a rational function of w over Q(i)(params):
// the quotient of two polynomials with the algebraic constant i reduced modulo i^2+1, the denominator
// rationalized (CanonicalizeRationalFuncInConstantField) and the common factors in w and the parameters
// cancelled. A base that is not a rational tree in numbers, symbols, i and integer powers, that does not
// involve w, that mentions e or pi (which the builder renames), that is too large, or whose canonical form
// does not reproduce the same values, is returned unchanged.
func trigEulerCanonicalRational(base ast.Expr, wVar string) (result ast.Expr) {
	// The normalization is an optimization of the image, never a requirement: a panic anywhere in the
	// rational-function machinery leaves the radicand as it was.
	defer func() {
		if recover() != nil {
			result = base
		}
	}()
	if base == nil || !trigEulerIsRationalTree(base) || !exprMentionsSymbol(base, wVar) ||
		trigEulerMentionsEulerOrPi(base) || trigEulerNodeCount(base) > trigEulerRadicandMaxNodes {
		return base
	}
	builder := NewFieldBuilderWithParams(wVar, collectFreeParams(base, wVar))
	rf, err := builder.Build(base)
	if err != nil || rf == nil || rf.IsZero() {
		return base
	}
	canonical, err := CanonicalizeRationalFuncInConstantField(rf.Simplify(), builder.Field)
	if err != nil || canonical == nil || canonical.IsZero() {
		return base
	}
	text := strings.TrimSpace(canonical.Simplify().String())
	if text == "" {
		return base
	}
	parsed, err := parseStandaloneExpr(text)
	if err != nil || parsed == nil || !oddParitySameValues(base, parsed, wVar) {
		return base
	}
	return parsed
}

// trigEulerIsRationalTree: numbers, symbols, the imaginary unit, unary +/-, + - * / and integer powers.
func trigEulerIsRationalTree(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.NumberLiteral, *ast.Symbol, *ast.ComplexLiteral:
		return true
	case *ast.UnaryExpr:
		return trigEulerIsRationalTree(n.Expr)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul, ast.BinaryDiv:
			return trigEulerIsRationalTree(n.Left) && trigEulerIsRationalTree(n.Right)
		case ast.BinaryPow:
			k, ok := oddParityIntLiteral(n.Right)
			return ok && k >= -64 && k <= 64 && trigEulerIsRationalTree(n.Left)
		}
	}
	return false
}

func trigEulerMentionsEulerOrPi(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.Symbol:
		switch strings.ToLower(n.Name) {
		case "e", "pi", "\u03c0":
			return true
		}
	case *ast.UnaryExpr:
		return trigEulerMentionsEulerOrPi(n.Expr)
	case *ast.BinaryExpr:
		return trigEulerMentionsEulerOrPi(n.Left) || trigEulerMentionsEulerOrPi(n.Right)
	}
	return false
}

func trigEulerNodeCount(e ast.Expr) int {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return 1 + trigEulerNodeCount(n.Expr)
	case *ast.BinaryExpr:
		return 1 + trigEulerNodeCount(n.Left) + trigEulerNodeCount(n.Right)
	case *ast.CallExpr:
		c := 1
		for _, a := range n.Args {
			c += trigEulerNodeCount(a)
		}
		return c
	}
	return 1
}
