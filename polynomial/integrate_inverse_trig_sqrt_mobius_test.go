package polynomial

import "testing"

func TestInverseTrigSqrtMobiusIBPReportedCase(t *testing.T) {
	const integrand = "arccos(sqrt(x/(1+x)))"
	parsed, errs := parseStandaloneExpr(integrand)
	if errs != nil || parsed == nil {
		t.Fatalf("parse %q: %v", integrand, errs)
	}
	got, ok := tryIntegrateInverseTrigTimesRationalIBP(parsed, "x")
	if !ok {
		t.Fatalf("inverse-trig square-root Mobius route declined %q", integrand)
	}
	if !verifyAntiderivativeNumeric(integrand, got, "x", nil) {
		t.Fatalf("%q: result failed numeric derivative check: %s", integrand, got)
	}
}

func TestInverseTrigSqrtMobiusIBPFamily(t *testing.T) {
	for _, integrand := range []string{
		"arccos(sqrt(x/(1+x)))",
		"arcsin(sqrt(x/(1+x)))",
		"x*arccos(sqrt(x/(1+x)))",
		"arccos(sqrt((1+2*x)/(3+2*x)))",
		"arccos(sqrt((1+2*x)/(3+5*x)))",
		"arcsin(((1+2*x)/(3+5*x))^(1/2))",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			assertElementaryNumeric(t, integrand, "x")
		})
	}
}

func TestInverseTrigSqrtMobiusShapeGuard(t *testing.T) {
	for _, expr := range []string{
		"arctan(sqrt(x/(1+x)))",
		"arccos(sqrt(x^2/(1+x)))",
		"arccos(sqrt((1+x)/(2+2*x)))",
		"arcsin(sqrt((a+b*x)/(2*a+2*b*x)))",
	} {
		parsed, errs := parseStandaloneExpr(expr)
		if errs != nil || parsed == nil {
			t.Fatalf("parse %q: %v", expr, errs)
		}
		if isInverseTrigSqrtMobiusCall(parsed, "x") {
			t.Fatalf("shape guard accepted unsupported or constant quotient %q", expr)
		}
	}
}
