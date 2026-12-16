package polynomial

// (A + B*arcsin(u)) and (A + B*arccos(u)) by parts for a cofactor B that is not rational (RUBI batch 24, 5.1.7 /
// 5.2.7 "Special" tables):
//
//	(f*x)^m*(d+e*x^2)^k*(a+b*arcsin(c*x)),  k = 1, 2, 3,  m symbolic.
//
// For f = A + B*theta with A, B free of theta and G an antiderivative of B,
//
//	int f dx = int A dx + theta*G - int G*D(theta) dx,   D arcsin(u) = u'/sqrt(1-u^2),  D arccos(u) = -u'/sqrt(1-u^2)
//
// (NIST Handbook 4.24.6, 4.24.7; the principal branches, for every u). G is a sum of powers (f*x)^(m+j) and G*D(theta)
// a binomial power product x^p*(1-c^2*x^2)^(-1/2), the Gauss 2F1 of integrate_bppf_power_product.go (NIST Handbook
// 15.2.1; int x^p (1-z x^2)^(-1/2) = x^(p+1)/(p+1) 2F1(1/2, (p+1)/2; (p+3)/2; z x^2)). Since theta is transcendental over
// the algebraic functions and G is algebraic, an elementary antiderivative has G as its theta-coefficient, so only the
// remainder decides; this route returns an answer or declines, never a verdict. It is the circular twin of
// bppfThetaByPartsAnswer (asech, acsch), and the answer is accepted only by the complex-AD certificate and the
// real-axis check against the ORIGINAL integrand.

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

func inverseCircularByPartsAnswer(parsed ast.Expr, variable string, params []string, opts *IntegrateOptions) (string, bool) {
	normal := sfbpNormalForm(cloneExprAST(parsed), variable)
	fam, call, ok := invTrigFindCall(normal, variable)
	if !ok || (fam != "arcsin" && fam != "arccos") {
		return "", false
	}
	coefficients, okC := sfbpCollect(normal, sfbpKey(call))
	if !okC || coefficients[1] == nil {
		return "", false
	}
	for degree := range coefficients {
		if degree != 0 && degree != 1 {
			return "", false
		}
	}
	b := coefficients[1]
	if _, _, inner := invTrigFindCall(b, variable); inner {
		return "", false
	}
	s := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	g, okG := s.innerIntegral(b)
	if !okG || sfbpHasAtom(g, variable) {
		return "", false
	}
	if _, _, inner := invTrigFindCall(g, variable); inner {
		return "", false
	}
	var head ast.Expr = ast.NewMul(cloneExprAST(call), cloneExprAST(g))
	if a := coefficients[0]; a != nil && !sfbpIsZero(a) {
		intA, okA := s.innerIntegral(a)
		if !okA {
			return "", false
		}
		head = ast.NewAdd(intA, head)
	}
	u := call.Args[0]
	dU, okD := sfbpParse(computeDerivative(u, variable))
	if !okD {
		return "", false
	}
	root := ast.NewCall("sqrt", ast.NewSub(sfbpOne(), ast.NewPower(cloneExprAST(u), ast.NewInteger(big.NewInt(2)))))
	var dTheta ast.Expr = ast.NewDiv(dU, root)
	if fam == "arccos" {
		dTheta = sfbpNegate(dTheta)
	}
	remainder := ast.NewMul(cloneExprAST(g), dTheta)
	if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
		fmt.Fprintf(os.Stderr, "inverse-circular-by-parts remainder of %q: %s\n", sfbpKey(normal), sfbpKey(remainder))
	}
	symbolic := bppfHasSymbolicPower(remainder, variable)
	if symbolic {
		if text, okR := bppfRun(remainder, variable); okR {
			return fmt.Sprintf("%s-(%s)", sfbpKey(head), text), true
		}
	}
	tail, okT := postFailureFormula(integrateInnerOutcomeWith(sfbpKey(remainder), variable, params, func(inner *IntegrateOptions) {
		if inherit := inheritRequestLimits(opts); inherit != nil {
			inherit(inner)
		}
		inner.nestedWork = true
	}))
	if okT {
		return fmt.Sprintf("%s-(%s)", sfbpKey(head), tail), true
	}
	if symbolic {
		// A symbolic power of an affine function over the radical, which the routes above declined: Appell F1
		// in t = the affine function (integrate_inverse_sine_affine_power_remainder.go). Last, so that a
		// remainder with an older answer (2F1 for x^(m+1)/sqrt(1-a^2*x^2)) keeps it.
		sign := int64(1)
		if fam == "arccos" {
			sign = -1
		}
		if text, okR := inverseSineAffinePowerRemainder(g, u, sign, variable); okR {
			return fmt.Sprintf("%s-(%s)", sfbpKey(head), text), true
		}
	}
	if !symbolic {
		if text, okR := bppfRun(remainder, variable); okR {
			return fmt.Sprintf("%s-(%s)", sfbpKey(head), text), true
		}
	}
	return "", false
}

func inverseCircularByPartsRun(parsed ast.Expr, variable string, params []string, opts *IntegrateOptions) (answer string, ok bool) {
	defer func() {
		if rec := recover(); rec != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "inverse-circular-by-parts panic: %v\n", rec)
			}
			answer, ok = "", false
		}
	}()
	return inverseCircularByPartsAnswer(parsed, variable, params, opts)
}

// inverseCircularByPartsFallbackOutcome is the post-failure route of integrateExprPipeline, for the outermost request.
func inverseCircularByPartsFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork || !bppfOutermostRequest() {
		return nil, false
	}
	lower := strings.ToLower(expr)
	if !strings.Contains(lower, "arcsin") && !strings.Contains(lower, "arccos") && !strings.Contains(lower, "asin") && !strings.Contains(lower, "acos") {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	if _, _, hasCall := invTrigFindCall(parsed, variable); !hasCall {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	answer, ok := inverseCircularByPartsRun(parsed, variable, params, opts)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "inverse-circular-by-parts not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	if bppfRefutedOnRealAxis("inverse-circular-by-parts", expr, answer, variable, opts, parsed) {
		return nil, false
	}
	reason := "By parts over arcsin(u) or arccos(u) against the antiderivative of a non-rational cofactor (NIST Handbook 4.24.6, 4.24.7); " +
		"the algebraic remainder as binomial power products in 2F1 (NIST 15.2.1) or by the pipeline; the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "inverse-circular-by-parts", "By Parts over arcsin(u), arccos(u)", reason), true
}
