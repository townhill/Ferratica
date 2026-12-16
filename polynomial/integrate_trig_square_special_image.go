package polynomial

// Trigonometric squares beside a cofactor in x, answered in Si/Ci or incomplete Gamma functions
// (Ferratica-v0ocm; RUBI 4.1.10 rows 124-126, 260, 261, 266, 267, 286-288).
//
// THE GAP. sqrt(a+a*sin(c+d*x))/x^k and cos(c+d*x)^k/((e+f*x)^j*(a+a*sin(c+d*x))) have no elementary
// antiderivative, so the exact core and the elementary routes decline them. The half-angle square-radicand route
// (integrate_constant_ratio_square_radicand.go) does reduce the radical, but its inner request is a nested one and
// the Si/Ci and incomplete Gamma routes answer only where a special function may be shipped; and no route cancels
// a + a*sin against cos^2.
//
// MATHEMATICS. Two exact reductions, then one inner integration.
//
//  1. Pythagorean quotient. With T in {sin, cos}, C the other one and s = +-1,
//     C(u)^2 = 1 - T(u)^2 = (1 - s*T(u))*(1 + s*T(u)), so for c0 != 0 and integers k >= 2n >= 2
//
//     C(u)^k / (c0 + s*c0*T(u))^n = C(u)^(k-2n) * (1 - s*T(u))^n / c0^n.
//
//     For T = cosh, C = sinh: sinh(u)^2 = cosh(u)^2 - 1 = -(1 - s*cosh(u))*(1 + s*cosh(u)), and the right side gets
//     the factor (-1)^n. These are identities of meromorphic functions (both sides are entire in u after the
//     cancellation), so no branch is involved and an antiderivative of the right side is one of the left side.
//     c0 != 0 and c1 = s*c0 are decided exactly over Q(symbols) (crsrUnitLinearTrig).
//
//  2. Half-angle square radicand. c0*(1 + sin u) = c0*(sin(u/2) + cos(u/2))^2, c0*(1 - sin u), c0*(1 +- cos u) and
//     c0*(1 +- cosh u) likewise (crsrHalfAngleSquare lists them). For P = kappa*Q^2 and odd j the ratio
//     P^(j/2)/Q^j is algebraic over the constants, hence a constant (Bronstein, Symbolic Integration I, Lemma 3.3.2),
//     locally constant for the principal radical (Corless-Jeffrey, The Unwinding Number, SIGSAM Bulletin 30(2) 1996,
//     Theorem 5 p.31). So int P^(j/2)*R dx = (P^(j/2)/Q^j) * int Q^j*R dx: the file comment of
//     integrate_constant_ratio_square_radicand.go has the proof, and crsrReduce is that reduction. The answer keeps
//     the integrand's own radical.
//
// The image is a polynomial in sines and cosines of u (or u/2) times the cofactor in x. It is integrated by the
// pipeline as an inner request, then by the polynomial-exponential route for a symbolic power (e+f*x)^m (both in
// powerUnitImageOutcome), then summand by summand (additiveSplitAnswer).
//
// Reduction 1 is also applied by the symbolic-power route to its factor list (speSplit, tsiCancelFactors), so
// (e+f*x)^m*cos(c+d*x)^k/(a+a*sin(c+d*x)) is answered before the core, like every other (e+f*x)^m times a sum of
// exponentials: the core spent more than 200 s on k = 4 before declining (RUBI 4.1.10 line 286).
//
// IT DISPLACES NOTHING. Last-resort block of integrateExprPipeline, outermost request only, not after a proof of
// the core and not when any route left a formula: an integrand with an elementary antiderivative
// (x^j*sqrt(a+a*cos(x)), (e+f*x)^j*cos(c+d*x)^2/(a+a*sin(c+d*x))) never reaches it. The answer is certified against
// the ORIGINAL integrand by branch-aware complex AD and checked on the real axis. A decline is "not handled", never
// a verdict.

import (
	"fmt"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const trigSquareImageMethod = "trig-square-special-image"

// tsiComplement is C for T: C^2 = +-(1 - T^2).
var tsiComplement = map[string]string{"sin": "cos", "cos": "sin", "cosh": "sinh"}

func tsiTrace(format string, args ...any) {
	if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
		fmt.Fprintf(os.Stderr, trigSquareImageMethod+": "+format+"\n", args...)
	}
}

// tsiIntegerPower reads f as base^n with n a positive integer literal; any other f is f^1.
func tsiIntegerPower(f ast.Expr) (ast.Expr, int64) {
	if pow, ok := f.(*ast.BinaryExpr); ok && pow.Op == ast.BinaryPow {
		if n, isInt := integerLiteralValue(pow.Right); isInt && n >= 1 && n <= crsrMaxHalfIndex {
			return pow.Left, int64(n)
		}
	}
	return f, 1
}

// tsiComplementPower finds the numerator factor C(theta)^k, k >= need, and returns its index and k.
func tsiComplementPower(nums []ast.Expr, complement, thetaKey string, need int64) (int, int64, bool) {
	for j, f := range nums {
		base, k := tsiIntegerPower(f)
		call, ok := base.(*ast.CallExpr)
		if !ok || call.Callee == nil || len(call.Args) != 1 || k < need {
			continue
		}
		if strings.ToLower(call.Callee.Name) == complement && sfbpKey(call.Args[0]) == thetaKey {
			return j, k, true
		}
	}
	return 0, 0, false
}

// tsiCancelOne applies reduction 1 of the file comment to the first denominator factor it fits. It returns new
// factor lists and a description of the step; the inputs are not modified.
func tsiCancelOne(nums, dens []ast.Expr, variable string) ([]ast.Expr, []ast.Expr, string, bool) {
	for i, f := range dens {
		base, n := tsiIntegerPower(f)
		name, theta, k0, plus, ok := crsrUnitLinearTrig(base, variable)
		if !ok {
			continue
		}
		c0, err := parseStandaloneExpr(k0)
		if err != nil || c0 == nil {
			continue
		}
		j, k, found := tsiComplementPower(nums, tsiComplement[name], sfbpKey(theta), 2*n)
		if !found {
			continue
		}
		one, t := egNum(1), ast.NewCall(name, cloneExprAST(theta))
		var conjugate ast.Expr = ast.NewAdd(one, t)
		if plus {
			conjugate = ast.NewSub(one, t)
		}
		complement := ast.NewCall(tsiComplement[name], cloneExprAST(theta))
		reduced := []ast.Expr{crsrIntPower(conjugate, n)}
		if name == "cosh" && n%2 == 1 {
			reduced = append([]ast.Expr{egNum(-1)}, reduced...)
		}
		c0n := []ast.Expr{crsrIntPower(c0, n)}
		step := sfbpKey(crsrIntPower(complement, 2*n)) + "/(" + sfbpKey(f) + ") = " + sfbpKey(crsrAssembleQuotient(reduced, c0n))
		if k > 2*n {
			reduced = append(reduced, crsrIntPower(complement, k-2*n))
		}
		outNum := append(append(append([]ast.Expr(nil), nums[:j]...), reduced...), nums[j+1:]...)
		outDen := append(append(append([]ast.Expr(nil), dens[:i]...), c0n...), dens[i+1:]...)
		return outNum, outDen, step, true
	}
	return nums, dens, "", false
}

// tsiCancelAll applies reduction 1 until no denominator factor fits.
func tsiCancelAll(nums, dens []ast.Expr, variable string) ([]ast.Expr, []ast.Expr, []string) {
	var steps []string
	for range len(dens) {
		outNum, outDen, step, changed := tsiCancelOne(nums, dens, variable)
		if !changed {
			break
		}
		nums, dens, steps = outNum, outDen, append(steps, step)
	}
	return nums, dens, steps
}

// tsiCancelFactors is reduction 1 on the factor list of the symbolic-power route (speSplit); a list it does not
// change is returned as it is.
func tsiCancelFactors(factors []speFactor, variable string) []speFactor {
	var nums, dens []ast.Expr
	for _, f := range factors {
		if f.inverse {
			dens = append(dens, f.e)
		} else {
			nums = append(nums, f.e)
		}
	}
	nums, dens, steps := tsiCancelAll(nums, dens, variable)
	if len(steps) == 0 {
		return factors
	}
	out := make([]speFactor, 0, len(nums)+len(dens))
	for _, e := range nums {
		out = append(out, speFactor{e, false})
	}
	for _, e := range dens {
		out = append(out, speFactor{e, true})
	}
	return out
}

// tsiImage returns the image of the two reductions and the locally constant multiplier of reduction 2 (nil when
// no radical was reduced): the integral of parsed is the multiplier times the integral of the image.
func tsiImage(parsed ast.Expr, variable string) (image, multiplier ast.Expr, steps []string, ok bool) {
	nums, dens, sign := collectMulFactors(cloneExprAST(parsed))
	nums, dens, steps = tsiCancelAll(nums, dens, variable)
	if sign < 0 {
		nums = append([]ast.Expr{egNum(-1)}, nums...)
	}
	image = crsrAssembleQuotient(nums, dens)
	// A pair or reciprocal reduction (st.merged) is left to the routes that own those radicals.
	if st, reduced, _, radical := crsrReduce(image, variable, true, false); radical && !st.merged {
		multiplier = crsrAssembleQuotient(st.ansNum, st.ansDen)
		steps = append(steps, "radical over the root of its radicand: "+sfbpKey(multiplier))
		image = reduced
	}
	return image, multiplier, steps, len(steps) > 0
}

// tsiImageAnswer integrates the image as a stage of the request opts: whole, then summand by summand.
func tsiImageAnswer(image, variable string, params []string, opts *IntegrateOptions) (string, bool) {
	if inner, ok := powerUnitImageOutcome(image, variable, params, opts); ok && strings.TrimSpace(inner.Formatted) != "" {
		return inner.Formatted, true
	}
	if opts.integrationDeadlineExpired() {
		return "", false
	}
	split, ok := postFailureRewriteRun(additiveSplitAnswer, image, variable, params, shareCoreMemoWithinDeadline(opts))
	return split.formula, ok && strings.TrimSpace(split.formula) != ""
}

// trigSquareSpecialImageOutcome is the last-resort route of integrateExprPipeline (see the file comment); request
// is bppfLastResortRequest of the pipeline's frame.
func trigSquareSpecialImageOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer, request lastResortRequest) (*IntegrationOutcome, bool) {
	if request != lastResortOutermost || outcomeProvesNonElementary(failed) || !outcomeHasNoAntiderivative(failed) ||
		opts != nil && (opts.nestedWork || opts.integrationDeadlineExpired()) {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !containsTrigCall(parsed) {
		return nil, false
	}
	imageAST, multiplier, steps, ok := tsiImage(parsed, variable)
	if !ok {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	image := sfbpKey(imageAST)
	tsiTrace("image of %q: %s", expr, image)
	formula, answered := tsiImageAnswer(image, variable, params, opts)
	if !answered {
		tsiTrace("no antiderivative of the image %s", image)
		return nil, false
	}
	imageAnswer, errs := parser.Parse(formula)
	if len(errs) > 0 || imageAnswer == nil {
		tsiTrace("image answer does not parse: %s", formula)
		return nil, false
	}
	if multiplier != nil {
		imageAnswer = ast.NewMul(multiplier, imageAnswer)
	}
	answer := sfbpKey(imageAnswer)
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		tsiTrace("not certified on %q: %s (%s)", expr, answer, ver.Details)
		return nil, false
	}
	if bppfRefutedOnRealAxis(trigSquareImageMethod, expr, answer, variable, opts, parsed) ||
		opts != nil && !certifiesWithEulerRestored(expr, answer, variable, opts.eulerAlias) {
		return nil, false
	}
	reason := "Exact reductions: " + strings.Join(steps, "; ") + ". The Pythagorean cancellation is an identity of meromorphic " +
		"functions; a radical over the square root of its radicand is algebraic over the constants, hence locally constant " +
		"(Bronstein, Symbolic Integration I, Lemma 3.3.2; Corless-Jeffrey, The Unwinding Number, Theorem 5 p.31). The image " +
		image + " was integrated by the pipeline, and the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, trigSquareImageMethod, "Trigonometric Squares Reduced to a Special-Function Image", reason), true
}
