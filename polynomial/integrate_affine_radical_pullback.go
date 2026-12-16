package polynomial

import (
	"fmt"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// Last-resort pullback of the radicals of ONE affine radicand in a single-level, purely algebraic
// integrand (Ferratica-ayism).
//
// The linear radical reparametrization (integrate_linear_radical_reparametrization.go) leaves a
// purely algebraic integrand with a single level of radicals to the other routes, so that their forms
// are kept. Two RUBI 1.1.3.2 shapes are then decided by nobody:
//
//   - x^3/(a+b*x^(1/3))^3: the core's candidate is right, but the branch-safe numeric check cannot
//     confirm it in float64 over a degree-3 tower (its terms carry b^-12 and cancel), and the hard
//     decline of Ferratica-0965 vetoes it;
//   - x^(3/2)/sqrt(a+b*x^5): two radicands, x and a+b*x^5, and no route takes the pair.
//
// Let L = alpha*x + beta be the one affine radicand among the radicals and n the lcm of its root
// indices. With y = L^(1/n) principal, x = (y^n - beta)/alpha holds exactly, every L^(k/m) is
// y^(kn/m) exactly (Corless-Jeffrey, The Unwinding Number, Thm 5(c) p.31: integer outer exponent),
// and every OTHER radical R(x)^(p/q) is R(x(y))^(p/q) with the same value, since x(y) = x. So the
// image f(x(y)) dx/dy lies in K(y) with the other radicals only: a rational function of y for
// x^3/(a+b*x^(1/3))^3 (3*y^11/(a+b*y)^3, decided exactly by Bronstein Ch.2) and
// 2*y^4/sqrt(a+b*y^10) for x^(3/2)/sqrt(a+b*x^5). An antiderivative of the image pushed forward by
// y -> L^(1/n) is an antiderivative of the integrand wherever that radical is analytic (chain rule).
//
// The hook runs only in the OUTERMOST request and only after the core, its fallbacks, every
// post-failure route and the Mobius pullback produced no antiderivative, so it never changes an
// answer that any of them gives. It accepts the image answer exactly as the nested pullback does
// (acceptAlgebraicRadicalImage: evidence for the image answer, no refutation against the original
// integrand, no numeric mismatch of a rendered root sum). Declining is never a verdict.
func integrateAffineRadicalPullbackAfterCoreDecline(expr, variable string, opts *IntegrateOptions, tracers []Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || strings.TrimSpace(expr) == "" || opts.integrationDeadlineExpired() {
		return nil, false
	}
	if opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
		return nil, false // only the outermost request: see mobiusOutermostRequestOnly
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	// Mixed towers and nested radicals belong to the pre-core linear and Mobius routes.
	if integrandHasTranscendentalPart(parsed, variable) || radicalNestingDepth(parsed, variable) != 1 {
		return nil, false
	}
	info, ok := collectAffineRadicalsAmongOthers(parsed, variable)
	if !ok {
		return nil, false
	}
	y := variable
	xOfY, dxdy := linearRadicalSubstitution(info, y)
	image := ast.NewMul(pullBackToRadicalVariable(parsed, variable, info, y, xOfY), dxdy)
	imageText := strings.TrimSpace(formatExpr(image))
	if imageText == "" {
		return nil, false
	}
	if _, again := collectAffineRadicalsAmongOthers(image, y); again {
		return nil, false // a radical of an affine radicand survived: no progress
	}
	sub, ok := integrateRadicalImage(imageText, y, opts, tracers)
	if !ok {
		return nil, false
	}
	formatted, evidence, pending, _, ok := acceptAlgebraicRadicalImage(expr, variable, imageText, y, sub, info, opts)
	if !ok || crsrTextHasSpecialFunction(formatted) {
		return nil, false // the outcome is labelled elementary: a special-function image answer is not shipped
	}
	inU := func(e ast.Expr) string { return formatExpr(substituteSymbolAST(e, y, ast.NewVariable("u"))) }
	substitution := fmt.Sprintf("u = %s, %s = %s, d%s = (%s) du", formatExpr(info.display), variable, inU(xOfY), variable, inU(dxdy))
	return affineRadicalPullbackOutcome(expr, variable, formatted, info, substitution, evidence, pending, inU(image), sub), true
}

// collectAffineRadicalsAmongOthers accepts a single-level integrand whose radicals of the variable
// include at least one with an AFFINE radicand (slope not the numeric zero), all such radicals
// sharing ONE radicand L; the other radicals may have any radicand free of radicals. It returns L, its
// root indices' lcm n (bounded by maxLinearRadicalReparametrizationIndex) and the display L^(1/n).
func collectAffineRadicalsAmongOthers(e ast.Expr, variable string) (*linearRadicandRadicals, bool) {
	var affine ast.Expr
	var indices []int64
	spellings := map[string]bool{}
	ok := true
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if n == nil || !ok {
			return
		}
		if rad, _, den, spelling, isRad := radicalOfVariable(n, variable); isRad {
			if containsRadicalOfVariable(rad, variable) {
				ok = false // nested: not this route's shape
				return
			}
			if _, slope, isAffine := affineLinearCoeffs(rad, variable); isAffine && slope != nil {
				if s, isRat := evalNumericRationalConstant(slope); isRat && s.Sign() == 0 {
					return
				}
				if affine != nil && formatExpr(affine) != formatExpr(rad) {
					ok = false // two affine radicands: the Mobius pair route's shape
					return
				}
				affine = rad
				indices = append(indices, den)
				spellings[spelling] = true
			}
			return
		}
		switch t := n.(type) {
		case *ast.CallExpr:
			for _, a := range t.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			walk(t.Left)
			walk(t.Right)
		case *ast.UnaryExpr:
			walk(t.Expr)
		}
	}
	walk(e)
	if !ok || affine == nil {
		return nil, false
	}
	return newLinearRadicandRadicals(affine, variable, indices, spellings)
}

// affineRadicalPullbackOutcome builds the outcome of an accepted post-decline affine pullback.
func affineRadicalPullbackOutcome(expr, variable, formatted string, info *linearRadicandRadicals, substitution, evidence string, pending bool, imageInU string, sub *IntegrationOutcome) *IntegrationOutcome {
	reason := fmt.Sprintf("the radicals of %s with the affine radicand %s all equal %s^(k/%d), so the change of variable %s removes them exactly "+
		"(x is a polynomial in u; Corless-Jeffrey, The Unwinding Number, Thm 5(c) p.31 for the integer outer exponents), and every other radical keeps its "+
		"principal value as a radical of a rational function of u; the image %s du lies in K(u) with only those radicals (Trager's setting, thesis Ch.1 printed p.237), "+
		"an antiderivative of it was found and pushed forward by u = %s, which is exact wherever that radical is analytic (chain rule). "+
		"Evidence for the image answer: %s. Image certificate: %s. Ferratica-ayism",
		variable, formatExpr(info.radicand), formatExpr(info.radicand), info.n, substitution, imageInU, formatExpr(info.display), evidence, describeImageCertificate(sub))
	verification := newVerified("✓ pullback of an image antiderivative with evidence (" + evidence + "); substitution " + substitution + "; the pushed-forward answer was not refuted against the original integrand")
	if pending {
		verification = pendingReviewRecord(sanitizePreExactText(
			"pullback of a pending-review image antiderivative (" + evidence + "); substitution " + substitution + "; the pushed-forward answer was not refuted against the original integrand"))
	}
	return &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		Formatted:      formatted,
		UsedHeuristics: sub.UsedHeuristics,
		Assumptions:    sub.Assumptions,
		Certificate: &IntegrationCertificate{
			Engine:       "linear-radical-reparametrization",
			Method:       "affine-radical-pullback-after-decline",
			Verified:     verification.Certifies(),
			Verification: verification,
			Reason:       reason,
		},
		Status:    IntegrationStatusSuccess,
		Semantics: successSemantics(verification),
	}
}
