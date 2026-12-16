package polynomial

import (
	"testing"

	"ferratica/parser"
)

// Hermite reduction on y^2 = Q as a linear system (Ferratica-pmphr): squared and cubed quadratic
// poles and extra x^-k poles beside a half-integer power of a quadratic. Each answer must pass the
// complex-AD certificate, and an 11/10 copy must not.
func TestSqrtQuadraticHermiteLinearSystemPmphr(t *testing.T) {
	for _, integrand := range []string{
		"sqrt(1+x^2)/(d+x^2)^2",
		"sqrt(a+b*x+c*x^2)/(d+x^2)^2",
		"(a+x^2)^(3/2)/(d-f*x^2)^3",
		"1/(x^2*(d-f*x^2)*sqrt(a+b*x+c*x^2))",
		"1/(x*(a+b*x+c*x^2)^(3/2)*(d-f*x^2))",
		"(2+3*x)/((d+h*x+x^2)^2*sqrt(a+x^2))",
	} {
		parsed, errs := parser.Parse(integrand)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("%s: parse failed: %v", integrand, errs)
		}
		params := extractSymbolicParams(parsed, "x")
		plan, ok := planSqrtQuadraticHermite(parsed, "x", params)
		if !ok {
			t.Fatalf("%s: not planned", integrand)
		}
		answer, ok := plan.solve(params)
		if !ok {
			t.Fatalf("%s: reduction declined", integrand)
		}
		if v := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !v.Certifies() {
			t.Fatalf("%s: answer not certified: %v\n%s", integrand, v.Details, answer)
		}
		if v := verifyHypergeometricAnswerByComplexAD(integrand, "(11/10)*("+answer+")", "x"); v.Certifies() {
			t.Fatalf("%s: an 11/10 copy of the answer was certified", integrand)
		}
	}
}

// Outside the class the planner declines: no quadratic pole, a second radicand, a linear pole other than
// x, a cube root, a symbolic exponent, and a pole equal to the radicand.
func TestSqrtQuadraticHermitePlannerDeclinesPmphr(t *testing.T) {
	for _, integrand := range []string{
		"sqrt(a+x^2)/x^2",
		"sqrt(a+x^2)*sqrt(b+x^2)/(d+x^2)^2",
		"sqrt(a+x^2)/((1+x)*(d+x^2))",
		"(a+x^2)^(1/3)/(d+x^2)^2",
		"(a+x^2)^p/(d+x^2)^2",
		"sqrt(a+x^2)/(a+x^2)^2",
		"sqrt(a+x^3)/(d+x^2)^2",
	} {
		parsed, errs := parser.Parse(integrand)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("%s: parse failed: %v", integrand, errs)
		}
		if _, ok := planSqrtQuadraticHermite(parsed, "x", extractSymbolicParams(parsed, "x")); ok {
			t.Fatalf("%s: the planner should decline", integrand)
		}
	}
}

// The pre-core shape: a parametric quadratic pole with a repeated pole, a pole at 0 or a negative power of
// the radicand. A first-power pole alone, a coaxial product and a numeric pole are not in it.
func TestSqrtQuadraticHermitePreCoreShapePmphr(t *testing.T) {
	for _, tc := range []struct {
		expr string
		want bool
	}{
		{"sqrt(a+b*x+c*x^2)/(d+h*x+f*x^2)^2", true},
		{"(a+b*x+c*x^2)^(3/2)/(x*(d-f*x^2))", true},
		{"1/(x^2*(a+b*x+c*x^2)^(3/2)*(d-f*x^2))", true},
		{"1/((a+b*x+c*x^2)^(3/2)*(d-f*x^2))", true},
		{"1/((d+h*x+f*x^2)*sqrt(a+b*x+c*x^2))", false},
		{"x/((d-f*x^2)*sqrt(a+b*x+c*x^2))", false},
		{"sqrt(a+b*x+c*x^2)/(1+x^2)^2", false},
		{"sqrt(a+x^2)/x^2", false},
	} {
		parsed, errs := parser.Parse(tc.expr)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("%s: parse failed: %v", tc.expr, errs)
		}
		if got := sqrtQuadraticHermitePreCoreShape(parsed, "x", extractSymbolicParams(parsed, "x")); got != tc.want {
			t.Fatalf("%s: pre-core shape = %v, want %v", tc.expr, got, tc.want)
		}
	}
}

// RUBI 1.2.1.6 row 34: a coaxial product times a linear numerator off the axis is split over q' and 1.
func TestCoaxialLinearNumeratorSplitPmphr(t *testing.T) {
	for _, integrand := range []string{
		"(g+h*x)/((a*k+b*k*x+b*f*x^2)^2*sqrt(d+k*x+f*x^2))",
		"(1+x)/((d+b*x+c*x^2)^2*sqrt(a+b*x+c*x^2))",
		"(g+h*x)/((d+b*x+c*x^2)*(a+b*x+c*x^2)^(3/2))",
	} {
		parsed, errs := parser.Parse(integrand)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("%s: parse failed: %v", integrand, errs)
		}
		answer, ok := tryIntegrateCoaxialLinearNumeratorSplit(parsed, "x", &IntegrateOptions{Params: extractSymbolicParams(parsed, "x")})
		if !ok {
			t.Fatalf("%s: split declined", integrand)
		}
		if v := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !v.Certifies() {
			t.Fatalf("%s: answer not certified: %v\n%s", integrand, v.Details, answer)
		}
		if v := verifyHypergeometricAnswerByComplexAD(integrand, "(11/10)*("+answer+")", "x"); v.Certifies() {
			t.Fatalf("%s: an 11/10 copy of the answer was certified", integrand)
		}
	}
	// Declines: a linear factor on the axis (the coaxial descent's own shape), no linear factor, two linear
	// factors, quadratics with different axes, and a squared linear factor.
	for _, integrand := range []string{
		"(b+2*c*x)/((d+b*x+c*x^2)^2*sqrt(a+b*x+c*x^2))",
		"1/((d+b*x+c*x^2)^2*sqrt(a+b*x+c*x^2))",
		"(g+h*x)*(1+x)/((d+b*x+c*x^2)^2*sqrt(a+b*x+c*x^2))",
		"(g+h*x)/((d+k*x+c*x^2)^2*sqrt(a+b*x+c*x^2))",
		"(g+h*x)^2/((d+b*x+c*x^2)^2*sqrt(a+b*x+c*x^2))",
	} {
		parsed, errs := parser.Parse(integrand)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("%s: parse failed: %v", integrand, errs)
		}
		if _, _, ok := coaxialLinearNumeratorSplit(parsed, "x"); ok {
			t.Fatalf("%s: the split should decline", integrand)
		}
	}
}
