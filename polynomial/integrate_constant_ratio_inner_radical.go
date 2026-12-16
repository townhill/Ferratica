package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// Last-resort substitution of inner radicals whose radicand is a constant times a perfect power
// (Ferratica-kgz98).
//
// RUBI 1.1.3.2 rows such as sqrt(a+b*sqrt(c*x^2))/x^2, sqrt(a+b*(c*x^2)^(3/2))/x^4 and
// 1/(1+(x^3)^(2/3)) carry a radical R^(p/q) with R = c*Q^q, c free of x, sitting INSIDE another
// expression. The constant-ratio square-radicand route (integrate_constant_ratio_square_radicand.go,
// Ferratica-mdz9k) takes such radicals only as multiplicative factors with q = 2.
//
// THEOREM. Let R = c*Q^q with D(c) = 0 and Q != 0, and lambda = R^(1/q)/Q (principal root). Then
// lambda^q = R/Q^q = c, so lambda is algebraic over the constants and therefore a constant (Bronstein,
// Symbolic Integration I, Lemma 3.3.2); its principal value is locally constant and may jump where R
// crosses the branch cut, which changes the constant and not the derivative (Corless-Jeffrey, The
// Unwinding Number, pp.28-31). For an integer p, R^(p/q) = (R^(1/q))^p exactly for principal powers
// (Thm 5(c) p.31), so R^(p/q) = (lambda*Q)^p. Writing f(x, R^(p/q)) = f(x, (lambda*Q)^p) with lambda a
// FREE parameter, an antiderivative G(x, lambda) with dG/dx = f(x, (lambda*Q)^p) for every lambda gives
// d/dx G(x, lambda(x)) = f wherever lambda(x) = R^(1/q)/Q is analytic, because lambda'(x) = 0 there
// (chain rule). The image is simpler: sqrt(a+b*lambda*x)/x^2 (a linear radical) and
// 1/(1+(lambda*x)^2) (a rational function) for the rows above, and 1/(1+(x^3)^(2/3)) comes back as
// x*arctan((x^3)^(1/3))/(x^3)^(1/3).
//
// The hook runs only in the OUTERMOST request after every other route and the radical pullbacks
// declined, so it changes no answer they give, and it accepts the image answer like the radical
// pullbacks (acceptAlgebraicImage: evidence for the image answer, no refutation against the original
// integrand, no numeric mismatch of a rendered root sum). Declining is never a verdict.

// innerConstantRatio is one radicand R = c*Q^q replaced by the parameter name: R^(1/q) = name*Q.
type innerConstantRatio struct {
	name   string   // the fresh parameter lambda
	q      int64    // the root index
	factor ast.Expr // Q
	lambda ast.Expr // R^(1/q)/Q in the input's own spelling
}

func integrateConstantRatioInnerRadicalsAfterCoreDecline(expr, variable string, opts *IntegrateOptions, tracers []Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || strings.TrimSpace(expr) == "" || opts.integrationDeadlineExpired() {
		return nil, false
	}
	if opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
		return nil, false // only the outermost request: see mobiusOutermostRequestOnly
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || integrandHasTranscendentalPart(parsed, variable) {
		return nil, false
	}
	image, ratios, ok := substituteInnerConstantRatios(parsed, variable, opts.Params)
	if !ok {
		// A pair sqrt(A)*sqrt(B) of nested radicals whose product A*B has no radical
		// (Ferratica-vt04y).
		image, ratios, ok = substituteMergedRadicalPairs(parsed, variable, opts.Params)
	}
	if !ok {
		return nil, false
	}
	imageText := strings.TrimSpace(formatExpr(image))
	if imageText == "" {
		return nil, false
	}
	imageOpts := *opts
	imageOpts.Params = append([]string(nil), opts.Params...)
	for _, r := range ratios {
		imageOpts.Params = append(imageOpts.Params, r.name)
	}
	sub, ok := integrateRadicalImage(imageText, variable, &imageOpts, tracers)
	if !ok {
		return nil, false
	}
	if why := constantRatioAnswerUndefined(imageText, sub.Formatted, variable, opts.Params, ratios); why != "" {
		lpbpDebugf("inner-constant-ratio: the answer of %q is undefined where it is used: %s", imageText, why)
		return nil, false
	}
	push := func(answer ast.Expr) ast.Expr {
		for _, r := range ratios {
			answer = substituteSymbolAST(answer, r.name, cloneExprAST(r.lambda))
		}
		return answer
	}
	lexical := func(got string) string {
		for _, r := range ratios {
			got = replaceFreshStandaloneIdentifier(got, r.name, "("+formatExpr(r.lambda)+")")
		}
		return got
	}
	formatted, evidence, pending, _, ok := acceptAlgebraicImage(expr, variable, imageText, variable, sub, opts, push, lexical)
	if !ok || crsrTextHasSpecialFunction(formatted) {
		return nil, false // the outcome is labelled elementary: a special-function image answer is not shipped
	}
	// Generic in lambda is not enough: where a degree drops at a value of lambda, the answer may divide by no zero constant and
	// still be wrong. 1/(x^2+2-lambda*x^2) at lambda = 1 is an example (Ferratica-g9bqr).
	if why := refutedBetweenRealRoots(formatted, expr, parsed, variable, constantRatioFactors(ratios)); why != "" {
		lpbpDebugf("inner-constant-ratio: the answer of %q is refuted on the real line: %s", imageText, why)
		return nil, false
	}
	return innerConstantRatioOutcome(expr, variable, formatted, imageText, ratios, evidence, pending, sub), true
}

// constantRatioSamplePoints are the real points at which constantRatioAnswerUndefined reads the ratios.
var constantRatioSamplePoints = []*big.Rat{
	big.NewRat(-97, 7), big.NewRat(-17, 5), big.NewRat(-3, 11), big.NewRat(2, 9), big.NewRat(19, 6), big.NewRat(89, 7),
}

// constantRatioAnswerUndefined reports why the image answer G(x, lambda) is undefined at a value that lambda takes on the
// real line, "" if no such value was found. An antiderivative for generic lambda may divide by a constant that vanishes
// exactly there: 1/(x+sqrt((x+s)^2)) has the image 1/(x+lambda*(x+s)), whose antiderivative divides by lambda+1, and
// lambda = -1 for every x < -s, s real. A value at which the integrand is undefined too is no objection.
//
// lambda^q is a constant, so lambda takes finitely many values, on the real line one between two neighbouring real roots of Q.
// They are read off at fixed sample points and between those roots (realLineSamples), with every other symbol bound to a
// rational number, and the zero tests are those of constant_hidden_zero.go. The result makes the route decline.
func constantRatioAnswerUndefined(imageText, answer, variable string, params []string, ratios []*innerConstantRatio) string {
	factors := constantRatioFactors(ratios)
	names := constantRatioFreeSymbols(imageText, answer, variable, params, ratios)
	for _, sign := range []int64{1, -1} {
		bound := map[string]string{}
		binding := map[string]complex128{}
		for i, p := range names {
			value := big.NewRat(sign*int64(7+4*i), int64(3+2*i))
			bound[p] = "(" + value.RatString() + ")"
			approximate, _ := value.Float64()
			binding[p] = complex(approximate, 0)
		}
		points := append([]*big.Rat(nil), constantRatioSamplePoints...)
		for _, interval := range realLineSamples(factors, variable, binding) {
			if x, ok := shortestRationalInside(interval); ok {
				points = append(points, x)
			}
		}
		bind := func(text string, values map[string]string) string {
			for name, value := range values {
				text = replaceFreshStandaloneIdentifier(text, name, value)
			}
			return text
		}
		for _, x := range points {
			at := map[string]string{variable: "(" + x.RatString() + ")"}
			values := map[string]string{}
			for _, r := range ratios {
				values[r.name] = "(" + bind(bind(formatExpr(r.lambda), bound), at) + ")"
			}
			why := textDividesByZeroConstant(bind(bind(answer, bound), values))
			if why != "" && textDividesByZeroConstant(bind(bind(bind(imageText, bound), at), values)) == "" {
				return why
			}
		}
		if len(bound) == 0 {
			break
		}
	}
	return ""
}

// constantRatioFactors lists the Q of the ratios that have one (a merged pair of radicals has none).
func constantRatioFactors(ratios []*innerConstantRatio) []ast.Expr {
	var factors []ast.Expr
	for _, r := range ratios {
		if r.factor != nil {
			factors = append(factors, r.factor)
		}
	}
	return factors
}

// constantRatioFreeSymbols lists the symbols of the image, its answer and the ratios, and the parameters, without the
// variable, the names of the ratios and the symbols that denote numbers.
func constantRatioFreeSymbols(imageText, answer, variable string, params []string, ratios []*innerConstantRatio) []string {
	found := map[string]bool{}
	for _, text := range []string{imageText, answer} {
		if parsed, errs := parser.Parse(text); len(errs) == 0 && parsed != nil {
			collectSymbolNames(parsed, found)
		}
	}
	for _, r := range ratios {
		collectSymbolNames(r.lambda, found)
	}
	for name := range found {
		if readsAsConstant(name) || name == "π" {
			delete(found, name)
		}
	}
	for _, p := range params {
		found[p] = true
	}
	delete(found, variable)
	for _, r := range ratios {
		delete(found, r.name)
	}
	names := make([]string, 0, len(found))
	for name := range found {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}

// textDividesByZeroConstant is answerDividesByHiddenZero or rootSumDividesByHiddenZero, whichever reads the text.
func textDividesByZeroConstant(text string) string {
	parsed, errs := parser.Parse(text)
	if len(errs) > 0 || parsed == nil {
		return rootSumDividesByHiddenZero(text, nil)
	}
	if why := answerDividesByConstantZero(parsed); why != "" {
		return why
	}
	return answerDividesByHiddenZero(parsed, nil)
}

// substituteInnerConstantRatios replaces every innermost radical R^(p/q) of the variable whose
// radicand is c*Q^q by (lambda*Q)^p, one fresh lambda per (R, q). It reports false when there is none.
func substituteInnerConstantRatios(e ast.Expr, variable string, params []string) (ast.Expr, []*innerConstantRatio, bool) {
	taken := map[string]bool{variable: true}
	for _, p := range params {
		taken[p] = true
	}
	collectSymbolNames(e, taken)
	byKey := map[string]*innerConstantRatio{}
	declined := map[string]bool{} // radicands perfectPowerOverNumericConstants has declined
	var ratios []*innerConstantRatio
	var rewrite func(ast.Expr) ast.Expr
	rewrite = func(n ast.Expr) ast.Expr {
		if n == nil {
			return nil
		}
		if rad, p, q, spelling, isRad := radicalOfVariable(n, variable); isRad && !containsRadicalOfVariable(rad, variable) {
			key := fmt.Sprintf("%s|%d", formatExpr(rad), q)
			factor, ok := constantTimesPerfectPower(rad, variable, q)
			if !ok && !declined[key] {
				factor, ok = perfectPowerOverNumericConstants(rad, variable, params, q)
				declined[key] = !ok
			}
			if ok {
				r := byKey[key]
				if r == nil {
					r = &innerConstantRatio{name: freshParameterName(taken), q: q, factor: factor}
					r.lambda = ast.NewDiv(radicandRootDisplay(rad, q, map[string]bool{spelling: true}), cloneExprAST(factor))
					byKey[key] = r
					ratios = append(ratios, r)
				}
				var base ast.Expr = ast.NewMul(ast.NewVariable(r.name), cloneExprAST(factor))
				if p == 1 {
					return base
				}
				return ast.NewPower(base, ast.NewNumberLiteral(big.NewRat(p, 1)))
			}
		}
		switch t := n.(type) {
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: t.Op, Left: rewrite(t.Left), Right: rewrite(t.Right)}
		case *ast.CallExpr:
			args := make([]ast.Expr, len(t.Args))
			for i, a := range t.Args {
				args[i] = rewrite(a)
			}
			return &ast.CallExpr{Callee: t.Callee, Args: args}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: t.Op, Expr: rewrite(t.Expr)}
		}
		return n
	}
	out := rewrite(e)
	if len(ratios) == 0 {
		return nil, nil, false
	}
	return out, ratios, true
}

// constantTimesPerfectPower recognizes R = c*Q^q syntactically (perfectPowerOverNumericConstants is the exact test for a
// polynomial over the numeric radical constants): R is a product or quotient of
// factors, each either free of the variable (into c) or base^e with an integer e divisible by q (into
// Q as base^(e/q)), with at least one factor of the second kind. It declines on anything else.
func constantTimesPerfectPower(r ast.Expr, variable string, q int64) (ast.Expr, bool) {
	if q < 2 {
		return nil, false
	}
	leaves, _ := flattenProductChain(r)
	var factor ast.Expr
	found := false
	for _, leaf := range leaves {
		if !containsVariable(leaf.expr, variable) {
			continue
		}
		base, e := leaf.expr, int64(1)
		if pow, ok := leaf.expr.(*ast.BinaryExpr); ok && pow.Op == ast.BinaryPow {
			k, isRat := evalNumericRationalConstant(pow.Right)
			if !isRat || !k.IsInt() || !k.Num().IsInt64() {
				return nil, false
			}
			base, e = pow.Left, k.Num().Int64()
		}
		if e%q != 0 || containsRadicalOfVariable(base, variable) {
			return nil, false
		}
		if leaf.inverse {
			e = -e
		}
		var term ast.Expr = cloneExprAST(base)
		if k := e / q; k != 1 {
			term = ast.NewPower(term, ast.NewNumberLiteral(big.NewRat(k, 1)))
		}
		if factor == nil {
			factor = term
		} else {
			factor = ast.NewMul(factor, term)
		}
		found = true
	}
	return factor, found
}

// substituteMergedRadicalPairs merges pairs of square-root factors of the integrand
// (Ferratica-vt04y). In the integrand's top-level product, two factors sqrt(A) and sqrt(B) on
// the same side of the fraction bar, each with a radical of the variable in its radicand, whose product
// A*B normalizes to an expression with NO radical of the variable (the conjugates -1-sqrt(x) and
// -1+sqrt(x) give 1-x exactly, since (x^(1/2))^2 = x for the principal root), are replaced by
// lambda*sqrt(A*B) with lambda = sqrt(A)*sqrt(B)/sqrt(A*B) a fresh parameter. lambda^2 = A*B/(A*B) = 1,
// so lambda is algebraic over the constants and locally constant, exactly as for the constant-ratio
// radicals above. It reports false when no pair merges.
func substituteMergedRadicalPairs(e ast.Expr, variable string, params []string) (ast.Expr, []*innerConstantRatio, bool) {
	leaves, negated := flattenProductChain(e)
	nestedSqrt := func(leaf productLeaf) (ast.Expr, bool) {
		rad, p, q, _, isRad := radicalOfVariable(leaf.expr, variable)
		if !isRad || p != 1 || q != 2 || !containsRadicalOfVariable(rad, variable) {
			return nil, false
		}
		return rad, true
	}
	taken := map[string]bool{variable: true}
	for _, p := range params {
		taken[p] = true
	}
	collectSymbolNames(e, taken)
	replace := map[int]ast.Expr{}
	drop := map[int]bool{}
	var ratios []*innerConstantRatio
	for i := range leaves {
		a, ok := nestedSqrt(leaves[i])
		if !ok || drop[i] || replace[i] != nil {
			continue
		}
		for j := i + 1; j < len(leaves); j++ {
			b, ok := nestedSqrt(leaves[j])
			if !ok || drop[j] || replace[j] != nil || leaves[j].inverse != leaves[i].inverse {
				continue
			}
			product, ok := radicalFreeProduct(a, b, variable)
			if !ok {
				continue
			}
			merged := ast.NewCall("sqrt", product)
			r := &innerConstantRatio{name: freshParameterName(taken), q: 2}
			r.lambda = ast.NewDiv(ast.NewMul(cloneExprAST(leaves[i].expr), cloneExprAST(leaves[j].expr)), cloneExprAST(merged))
			ratios = append(ratios, r)
			replace[i] = ast.NewMul(ast.NewVariable(r.name), merged)
			drop[j] = true
			break
		}
	}
	if len(ratios) == 0 {
		return nil, nil, false
	}
	var num, den ast.Expr
	for k, leaf := range leaves {
		if drop[k] {
			continue
		}
		f := leaf.expr
		if r := replace[k]; r != nil {
			f = r
		}
		if leaf.inverse {
			den = mulExpr(den, cloneExprAST(f))
		} else {
			num = mulExpr(num, cloneExprAST(f))
		}
	}
	if num == nil {
		num = ast.NewNumberLiteral(big.NewRat(1, 1))
	}
	out := num
	if den != nil {
		out = ast.NewDiv(num, den)
	}
	if negated {
		out = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: out}
	}
	return out, ratios, true
}

// radicalFreeProduct normalizes a*b in the field tower and returns it as an expression when no
// generator of the tower (a radical of the variable) survives, i.e. a*b lies in K(x).
func radicalFreeProduct(a, b ast.Expr, variable string) (ast.Expr, bool) {
	fb := NewFieldBuilder(variable)
	rf, err := fb.BuildNormalized(ast.NewMul(cloneExprAST(a), cloneExprAST(b)))
	if err != nil || rf == nil || rf.IsZero() {
		return nil, false
	}
	// BuildNormalized keeps powers of a generator above its degree (1 - y1^2 for
	// (-1-sqrt(x))*(-1+sqrt(x))); reduce modulo the tower's minimal polynomials (y1^2 = x).
	if rf, err = ReduceRationalFuncModuloField(rf, fb.Field); err != nil || rf == nil || rf.IsZero() {
		return nil, false
	}
	for _, ext := range fb.Field.Extensions {
		if ext != nil && (polyMVDependsOnVar(rf.Num, ext.Var) || polyMVDependsOnVar(rf.Den, ext.Var)) {
			return nil, false
		}
	}
	parsed, errs := parser.Parse(rf.String())
	if len(errs) > 0 || parsed == nil || !containsVariable(parsed, variable) {
		return nil, false
	}
	return parsed, true
}

// freshParameterName returns kq1, kq2, ... skipping every name already taken, and reserves it.
func freshParameterName(taken map[string]bool) string {
	for i := 1; ; i++ {
		name := fmt.Sprintf("kq%d", i)
		if !taken[name] {
			taken[name] = true
			return name
		}
	}
}

// innerConstantRatioOutcome builds the outcome of an accepted substitution.
func innerConstantRatioOutcome(expr, variable, formatted, imageText string, ratios []*innerConstantRatio, evidence string, pending bool, sub *IntegrationOutcome) *IntegrationOutcome {
	var subs []string
	for _, r := range ratios {
		subs = append(subs, fmt.Sprintf("%s = %s (%s^%d is a constant)", r.name, formatExpr(r.lambda), r.name, r.q))
	}
	sort.Strings(subs)
	substitution := strings.Join(subs, ", ")
	reason := fmt.Sprintf("the radicals of %s were rewritten through parameters lambda that are algebraic over the constants (lambda^q constant): "+
		"an inner radical R^(p/q) with R = c*Q^q is (lambda*Q)^p for lambda = R^(1/q)/Q, and a pair sqrt(A)*sqrt(B) with A*B free of radicals is lambda*sqrt(A*B) "+
		"for lambda = sqrt(A)*sqrt(B)/sqrt(A*B); each lambda is hence locally constant (Bronstein Lemma 3.3.2; Corless-Jeffrey, The Unwinding Number, Thm 5(c) p.31); "+
		"the integrand with lambda a free parameter, %s, was integrated and lambda put back (%s), which is exact wherever lambda is analytic because its derivative is zero. "+
		"Evidence for the image answer: %s. Image certificate: %s. Ferratica-kgz98, Ferratica-vt04y",
		variable, imageText, substitution, evidence, describeImageCertificate(sub))
	verification := newVerified("✓ antiderivative with a locally constant parameter, with evidence (" + evidence + "); " + substitution + "; the answer was not refuted against the original integrand")
	if pending {
		verification = pendingReviewRecord(sanitizePreExactText(
			"antiderivative with a locally constant parameter, pending review (" + evidence + "); " + substitution + "; the answer was not refuted against the original integrand"))
	}
	return &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		Formatted:      formatted,
		UsedHeuristics: sub.UsedHeuristics,
		Assumptions:    sub.Assumptions,
		Certificate: &IntegrationCertificate{
			Engine:       "constant-ratio-radical",
			Method:       "inner-constant-ratio-radical-after-decline",
			Verified:     verification.Certifies(),
			Verification: verification,
			Reason:       reason,
		},
		Status:    IntegrationStatusSuccess,
		Semantics: successSemantics(verification),
	}
}
