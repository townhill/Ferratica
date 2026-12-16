package polynomial

// An inverse function of an algebraic argument that differs from a simpler function by a constant (RUBI 5.3.5
// numeric line 129, batch 25):
//
//	arctan(sqrt(1+x) - sqrt(x))/x,   arctan(sqrt(1+x) - sqrt(x)) = pi/4 - arctan(sqrt(x))/2.
//
// MATHEMATICS. If D F(u) = D G for an elementary G, then F(u) - G is LOCALLY CONSTANT (Bronstein, Symbolic Integration
// I, Lemma 3.3.2 on each component of the common domain of analyticity). Here D arctan(sqrt(1+x) - sqrt(x)) =
// -1/(4*sqrt(x)*(1+x)) exactly (the factor sqrt(1+x) - sqrt(x) cancels; it never vanishes), whose integral by the
// pipeline is G = -arctan(sqrt(x))/2. So the integrand is (G + C)*R with C the constant, and the integral of THAT is
// the pipeline's.
//
// THE CONSTANT. C = F(u) - G is evaluated at real and complex sample points; all must agree, and C/pi must be a
// rational of small height (the half-angle constants pi/4, pi/2, ...), else the route declines. Nothing here is a
// proof that C is constant on the whole domain: the answer is accepted only by the branch-aware complex-AD
// certificate and the real-axis gate against the ORIGINAL integrand, where a wrong C (or a C that differs between
// components) is a nonzero multiple of D(the cofactor's integral) at the samples. A POST-FAILURE route for
// parameter-free integrands (a numeric C cannot be recognized as a function of parameters); a decline is
// "not handled", never a verdict.

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// icdrSamples are the points at which F(u) - G must take one value: both sides of 1 on the positive axis and
// off it in both half planes.
var icdrSamples = []complex128{0.37, 1.31, 2.93, complex(0.61, 0.23), complex(1.7, -0.41)}

// icdrConstantOverPi recognizes c = (p/q)*pi with q <= 48 and |p| <= 96, ok=false otherwise.
func icdrConstantOverPi(c complex128) (*big.Rat, bool) {
	if math.Abs(imag(c)) > 1e-10*(1+cmplx.Abs(c)) {
		return nil, false
	}
	r := real(c) / math.Pi
	for q := int64(1); q <= 48; q++ {
		p := math.Round(r * float64(q))
		if math.Abs(p) <= 96 && math.Abs(r*float64(q)-p) <= 1e-9*float64(q) {
			return big.NewRat(int64(p), q), true
		}
	}
	return nil, false
}

// inverseCallDerivativeReductionAnswer returns the reduced integrand's answer, or the reason it declines.
func inverseCallDerivativeReductionAnswer(parsed ast.Expr, variable string) (string, string) {
	calls := icpfCalls(parsed, variable)
	if len(calls) != 1 {
		return "", fmt.Sprintf("%d inverse calls", len(calls))
	}
	call := calls[0]
	if !strings.Contains(strings.ToLower(sfbpKey(call.Args[0])), "sqrt") {
		return "", "the argument has no square root"
	}
	derivative := computeDerivative(call, variable)
	g, ok := postFailureFormula(integrateInnerOutcome(derivative, variable, nil))
	if !ok {
		return "", "the derivative was not integrated"
	}
	gAST, ok := sfbpParse(g)
	if !ok || answerHasRootSum(g) {
		return "", "the derivative's integral did not parse"
	}
	if len(icpfCalls(gAST, variable)) > 1 || sfbpKey(gAST) == sfbpKey(call) {
		return "", "the derivative's integral is not simpler"
	}
	var c complex128
	for i, x := range icdrSamples {
		env := map[string]complex128{variable: x}
		fv, errF := cdEval(call, variable, env)
		gv, errG := cdEval(gAST, variable, env)
		if errF != nil || errG != nil {
			return "", "the call or its reduction is undefined at a sample"
		}
		d := fv.v - gv.v
		if i == 0 {
			c = d
			continue
		}
		if cmplx.Abs(d-c) > 1e-10*(1+cmplx.Abs(c)) {
			return "", "the difference is not one constant at the samples"
		}
	}
	q, ok := icdrConstantOverPi(c)
	if !ok {
		return "", fmt.Sprintf("the constant %v is not a small rational multiple of pi", c)
	}
	replacement := ast.NewAdd(ast.NewMul(ast.NewNumberLiteral(q), ast.NewVar("pi")), gAST)
	reduced := sfbpReplaceSubexpr(cloneExprAST(parsed), sfbpKey(call), replacement)
	answer, ok := postFailureFormula(integrateInnerOutcome(strings.TrimSpace(formatExpr(reduced)), variable, nil))
	if !ok {
		return "", "the reduced integrand was not integrated"
	}
	return answer, ""
}

// inverseCallDerivativeReductionFallbackOutcome is the post-failure route of integrateExprPipeline.
func inverseCallDerivativeReductionFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && (opts.nestedWork || len(opts.Params) > 0) {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || len(extractSymbolicParams(parsed, variable)) > 0 {
		return nil, false
	}
	decline := func(why string) (*IntegrationOutcome, bool) {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "inverse-call-derivative-reduction declined on %q: %s\n", expr, why)
		}
		return nil, false
	}
	answer, why := inverseCallDerivativeReductionAnswer(parsed, variable)
	if why != "" {
		return decline(why)
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		return decline("not certified: " + ver.Details)
	}
	if real, why := ihRealAxisAccept(expr, answer, variable, nil); !real {
		return decline("real axis: " + why)
	}
	reason := "The inverse function's derivative integrated to a simpler G, so the call is G plus a locally constant term (Bronstein, Symbolic Integration I, Lemma 3.3.2), read numerically as a rational multiple of pi; the reduced integrand integrated by the pipeline; the answer checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "inverse-call-derivative-reduction", "Inverse Function Reduced by its Derivative", reason), true
}
