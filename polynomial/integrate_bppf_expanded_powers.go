package polynomial

// The second pass of the binomial power product route (integrate_bppf_power_product.go), at the end of the
// post-failure chain (Ferratica-ukqrq, RUBI 1.2.2.3 lines 149-151, 156, 157, 165, 166 and 1.2.2.5):
//
//	(d+e*x^2)^q/sqrt(a+c*x^4), q = 2, 3, 4,   (A+B*x^2)*(d+e*x^2)^q/sqrt(a+c*x^4),
//	(sqrt(a)+x^2*sqrt(c))/sqrt(-a+c*x^4),      (1+x^2*sqrt(c/a))/sqrt(-a+c*x^4).
//
// WHY A SECOND PASS. The route reads an integrand term by term after distributing products over sums
// (sfbpDistribute), and every term must be a monomial times binomials in ONE power t = x^N with at most two zeros.
// (d+e*x^2)/sqrt(a+c*x^4) distributes to two such terms, each a Gauss 2F1. (d+e*x^2)^2/sqrt(a+c*x^4) is ONE term
// with the binomials d+e*x^2 and a+c*x^4, three zeros in t = x^2, and was declined on shape, although it is the sum
// of three terms of the class. Two things are added here, and nothing else:
//
//  1. EXPANSION. In a numerator, S^k with S a sum that contains the variable and k an integer >= 2 is replaced by
//     its multinomial expansion (bppfExpandIntegerPowers). This is an identity of polynomials in the additive parts
//     of S: no radical is merged, split or extracted, so no branch is touched (an integer power is single valued).
//  2. THE PARAMETER-RADICAL IMAGE. A request with radicals of parameter monomials is integrated through its image
//     with the radicals renamed (integrate_parameter_radical_reparam.go), whose outcome the wrapper returns as the
//     final one, whatever it is. That image is the same request in other parameters, and the first pass does not
//     read it (bppfOutermostRequest). Here it is read, as written and then expanded, but ONLY AFTER A PROOF of the
//     core that the image has no elementary antiderivative: the pull-backs that find the elementary members of
//     this class (Chebyshev binomials, affine radicals, constant-ratio inner radicals) run on the outermost
//     request only, so on the image nothing but the proof rules an elementary answer out.
//
// THE MATHEMATICS IS THE FIRST PASS'S. Each term is integrated as there: f*G/G' with G the Euler-type primitive of
// NIST Handbook 16.13.1 (15.2.1 for one binomial), the locally constant ratio kept as written (Corless-Jeffrey,
// The Unwinding Number, Thm 1-5); the terms add up by the linearity of D. The answer is certified against the
// request as given to this pass, unexpanded, by branch-aware complex AD, and then on the real axis. (On the image
// that request is the renamed one; the wrapper writes the answer back through the exact renaming.)
//
// IT DISPLACES NOTHING. The pass runs after every other post-failure route, and only on the requests of
// bppfLastResortRequest: the outermost request proper, with exactly one pipeline frame on the stack, or the
// parameter-radical image after a proof. It never runs on a piece of a decomposition, on the image of a change of
// variables, or below a rotation route (whose image the first pass does count as outermost). So it answers only a
// request that would otherwise leave the pipeline without an antiderivative. On the outermost request it runs only
// when the expansion changed something: the first pass has already read the request as written.
//
// AFTER A PROOF. The rows above are proved non-elementary by the exact core, and this pass follows the proof with
// its 2F1 answer, exactly as the first pass does for the first power. The quartic elliptic, even-quartic and
// quadratic-power routes, which also answer these rows, decline after a proof (user decision 2026-11-25,
// Ferratica-d3ix8) and are left as they are.
//
// TERM CAP (CLAUDE.md section 7 override): a power whose expansion has more than bppfMaxTerms terms is left as
// written, which ends as a decline ("not handled"). The correct version has no cap; the cap is the first pass's
// own bound on the terms of one request, and it depends on the expression alone, not on time.

import (
	"math/big"
	"runtime"

	"ferratica/ast"
	"ferratica/parser"
)

// bppfExpandIntegerPowers returns e with every numerator power S^k expanded, S a sum of at least two additive
// parts that contains the variable and k an integer >= 2, and whether anything changed. Denominators and the
// arguments of calls are left as written: a power there is a binomial of the route's model or not of the class.
// A power whose expansion has more than bppfMaxTerms terms stays as written.
func bppfExpandIntegerPowers(e ast.Expr, variable string) (ast.Expr, bool) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		if n == nil {
			return e, false
		}
		inner, changed := bppfExpandIntegerPowers(n.Expr, variable)
		if !changed {
			return e, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, true
	case *ast.BinaryExpr:
		if n == nil {
			return e, false
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul:
			left, changedLeft := bppfExpandIntegerPowers(n.Left, variable)
			right, changedRight := bppfExpandIntegerPowers(n.Right, variable)
			if !changedLeft && !changedRight {
				return e, false
			}
			return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, true
		case ast.BinaryDiv:
			left, changed := bppfExpandIntegerPowers(n.Left, variable)
			if !changed {
				return e, false
			}
			return &ast.BinaryExpr{Op: n.Op, Left: left, Right: n.Right}, true
		case ast.BinaryPow:
			k, isInt := sfbpSmallInteger(n.Right)
			if !isInt || k < 2 || !containsVariable(n.Left, variable) {
				return e, false
			}
			base, _ := bppfExpandIntegerPowers(n.Left, variable)
			parts := sfbpDistribute(base)
			if len(parts) < 2 {
				return e, false
			}
			sum, ok := bppfMultinomialPower(parts, int(k))
			if !ok {
				return e, false
			}
			return sum, true
		}
	}
	return e, false
}

// bppfMultinomialPower returns (p_1 + ... + p_r)^k as the sum over k_1 + ... + k_r = k of
// k!/(k_1! ... k_r!) * p_1^k_1 ... p_r^k_r; ok=false when that has more than bppfMaxTerms terms.
func bppfMultinomialPower(parts []ast.Expr, k int) (ast.Expr, bool) {
	r := len(parts)
	count := new(big.Int).Binomial(int64(k+r-1), int64(r-1))
	if !count.IsInt64() || count.Int64() > bppfMaxTerms {
		return nil, false
	}
	var sum ast.Expr
	exponents := make([]int, r)
	emit := func(coefficient *big.Int) {
		var term ast.Expr
		if coefficient.Cmp(big.NewInt(1)) != 0 {
			term = ast.NewInteger(new(big.Int).Set(coefficient))
		}
		for i, exponent := range exponents {
			if exponent == 0 {
				continue
			}
			factor := cloneExprAST(parts[i])
			if exponent > 1 {
				factor = ast.NewPower(factor, ast.NewInteger(big.NewInt(int64(exponent))))
			}
			if term == nil {
				term = factor
			} else {
				term = ast.NewMul(term, factor)
			}
		}
		if sum == nil {
			sum = term
		} else {
			sum = ast.NewAdd(sum, term)
		}
	}
	// The multinomial coefficient is the product of C(left_i, k_i), left_i the exponent not yet given out.
	var walk func(i, left int, coefficient *big.Int)
	walk = func(i, left int, coefficient *big.Int) {
		if i == r-1 {
			exponents[i] = left
			emit(coefficient)
			return
		}
		for ki := left; ki >= 0; ki-- {
			exponents[i] = ki
			choose := new(big.Int).Binomial(int64(left), int64(ki))
			walk(i+1, left-ki, choose.Mul(choose, coefficient))
		}
	}
	walk(0, k, big.NewInt(1))
	return sum, true
}

// lastResortRequest classifies the request a route at the very end of the post-failure chain is asked about.
type lastResortRequest int

const (
	// lastResortNone: a piece of a decomposition, an image of a change of variables or of a rotation, or the
	// parameter-radical image without a proof. The last-resort routes decline.
	lastResortNone lastResortRequest = iota
	// lastResortOutermost: the outermost request proper, exactly one pipeline frame on the stack.
	lastResortOutermost
	// lastResortParameterRadicalImage: the image request of integrateByReparametrizingParameterRadicals, whose
	// outcome the wrapper returns as final, after the core proved that it has no elementary antiderivative.
	lastResortParameterRadicalImage
)

// bppfLastResortRequest classifies the current request for the routes at the very end of the post-failure chain
// (this file and integrate_depressed_radicand.go); failed is the outcome the chain has reached.
//
// The frames are counted in ONE walk of the stack and WITHOUT the truncation of routeFramesOnStack, which stops
// counting pipeline frames at a rotation route: under that count the image of a rotation, and a split piece of it
// two frames up, look like the outermost request and like the parameter-radical image. Here a rotation route or
// the linear-radical reparametrization anywhere on the stack is lastResortNone, and so is any request with other
// pipeline frames below it: the route that asked for such a request has other routes after it in the outer chain,
// and an answer given at the end of the inner chain would displace theirs.
func bppfLastResortRequest(failed *IntegrationOutcome) lastResortRequest {
	pcs := make([]uintptr, routeReentryMaxFrames)
	n := runtime.Callers(2, pcs)
	frames := runtime.CallersFrames(pcs[:n])
	pipeline, parameterRadical := 0, 0
	for {
		frame, more := frames.Next()
		switch {
		case frame.Function == integrateExprPipelineFuncName:
			pipeline++
		case frame.Function == ceReparamFuncName:
			parameterRadical++
		case frame.Function == bppfLinearRadicalReparamFuncName || isRotationRouteFrame(frame.Function):
			return lastResortNone
		}
		if !more {
			break
		}
	}
	switch {
	case pipeline <= 1 && parameterRadical == 0:
		return lastResortOutermost
	case pipeline == 2 && parameterRadical == 1 && outcomeProvesNonElementary(failed):
		// The wrapper calls the pipeline directly, so its one frame lies between the two pipeline frames.
		return lastResortParameterRadicalImage
	}
	return lastResortNone
}

// bppfExpandedPowersFallbackOutcome is a last post-failure route of integrateExprPipeline (see the file comment);
// request is bppfLastResortRequest of the pipeline's frame.
func bppfExpandedPowersFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer, request lastResortRequest) (*IntegrationOutcome, bool) {
	if request == lastResortNone || opts != nil && (opts.nestedWork || opts.integrationDeadlineExpired()) {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	if request == lastResortParameterRadicalImage {
		// The first pass did not read the image: as written first.
		if out, ok := bppfOutcomeOf(expr, variable, parsed, false, failed, opts, user); ok {
			return out, true
		}
	}
	// On the outermost request bppfPowerProductFallbackOutcome has read this very request as written.
	return bppfExpandedImageOutcome(expr, variable, failed, opts, user)
}

// bppfExpandedImageOutcome is the binomial power product route on a request with its integer powers expanded,
// without any request guard (the callers apply their own): ok=false when nothing expands.
func bppfExpandedImageOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	work, expanded := bppfExpandIntegerPowers(parsed, variable)
	if !expanded {
		return nil, false
	}
	return bppfOutcomeOf(expr, variable, work, true, failed, opts, user)
}
