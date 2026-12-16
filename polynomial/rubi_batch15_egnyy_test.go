package polynomial

// Regression tests for RUBI batch 15 (Ferratica-egnyy): inverse circular functions (RUBI 5.1-5.6)
// and the hyperbolic sine (6.1). Each row integrates through the string API exactly as the RUBI harness
// does and must be equivalent to RUBI's own answer under RubiResultEquivalent, the harness's oracle:
// the inverse-trig substitution (integrate_inverse_trig_substitution.go, with its kappa units, merged
// radicals, reciprocal and half-angle modes), the by-parts route's linear split and merged genus-0
// sub-integral, the principal arcsec/arccsc radical, hyperbolic calls built from their definitions,
// the Q(i) hyperbolic routes, the inverse-of-trig unit, derivative-divides with a unit and with
// g = c*x^k, the exponential-carrier split. The tamper rows check that the comparator's new last
// resort and the evaluators' new functions reject a wrong answer.

import (
	"os"
	"strings"
	"testing"
)

// rubiBatch15Slow lists rows that take tens of seconds (the by-parts route's sub-integrals); they run
// only with BL_SLOW_TESTS=1.
var rubiBatch15Slow = map[string]bool{
	"x*(a+b*asec(c*x))*sqrt(d+e*x^2)":         true,
	"(a+b*arctan(c*x))/(d+e*x^2)^(3/2)":       true,
	"x^2*(a+b*asec(c*x))":                     true,
	"(a+b*arctan(c*x))/(x^2*(d+e*x^2)^(1/2))": true,
}

func TestRubiBatch15Families(t *testing.T) {
	cases := []struct {
		integrand, expected string
		params              []string
	}{
		{"x^4*arcsin(a*x)^3", "76/1125*(1-a^2*x^2)^(3/2)/a^5-6/625*(1-a^2*x^2)^(5/2)/a^5-16/25*x*arcsin(a*x)/a^4-8/75*x^3*arcsin(a*x)/a^2-6/125*x^5*arcsin(a*x)+1/5*x^5*arcsin(a*x)^3-298/375*sqrt(1-a^2*x^2)/a^5+8/25*arcsin(a*x)^2*sqrt(1-a^2*x^2)/a^5+4/25*x^2*arcsin(a*x)^2*sqrt(1-a^2*x^2)/a^3+3/25*x^4*arcsin(a*x)^2*sqrt(1-a^2*x^2)/a", []string{"a"}},
		{"x^2/arcsin(a*x)", "1/4*Ci(arcsin(a*x))/a^3-1/4*Ci(3*arcsin(a*x))/a^3", []string{"a"}},
		{"x^3*sqrt(arcsin(a*x))", "-1/64*FresnelC(2*sqrt(2/pi)*sqrt(arcsin(a*x)))*sqrt(1/2*pi)/a^4+1/16*FresnelC(2*sqrt(arcsin(a*x))/sqrt(pi))*sqrt(pi)/a^4-3/32*sqrt(arcsin(a*x))/a^4+1/4*x^4*sqrt(arcsin(a*x))", []string{"a"}},
		{"x^2/(a+b*arcsin(c*x))^2", "-1/4*cos(a/b)*Si((a+b*arcsin(c*x))/b)/(b^2*c^3)+3/4*cos(3*a/b)*Si(3*(a+b*arcsin(c*x))/b)/(b^2*c^3)+1/4*Ci((a+b*arcsin(c*x))/b)*sin(a/b)/(b^2*c^3)-3/4*Ci(3*(a+b*arcsin(c*x))/b)*sin(3*a/b)/(b^2*c^3)-x^2*sqrt(1-c^2*x^2)/(b*c*(a+b*arcsin(c*x)))", []string{"a", "b", "c"}},
		{"(d-c^2*d*x^2)^(3/2)*(a+b*arcsin(c*x))/x^2", "-(d-c^2*d*x^2)^(3/2)*(a+b*arcsin(c*x))/x-3/2*c^2*d*x*(a+b*arcsin(c*x))*sqrt(d-c^2*d*x^2)+1/4*b*c^3*d*x^2*sqrt(d-c^2*d*x^2)/sqrt(1-c^2*x^2)-3/4*c*d*(a+b*arcsin(c*x))^2*sqrt(d-c^2*d*x^2)/(b*sqrt(1-c^2*x^2))+b*c*d*log(x)*sqrt(d-c^2*d*x^2)/sqrt(1-c^2*x^2)", []string{"a", "b", "c", "d"}},
		{"(d+c*d*x)^(3/2)*(a+b*arcsin(c*x))*sqrt(f-c*f*x)", "1/2*d*x*(a+b*arcsin(c*x))*sqrt(d+c*d*x)*sqrt(f-c*f*x)-1/3*d*(1-c^2*x^2)*(a+b*arcsin(c*x))*sqrt(d+c*d*x)*sqrt(f-c*f*x)/c+1/3*b*d*x*sqrt(d+c*d*x)*sqrt(f-c*f*x)/sqrt(1-c^2*x^2)-1/4*b*c*d*x^2*sqrt(d+c*d*x)*sqrt(f-c*f*x)/sqrt(1-c^2*x^2)-1/9*b*c^2*d*x^3*sqrt(d+c*d*x)*sqrt(f-c*f*x)/sqrt(1-c^2*x^2)+1/4*d*(a+b*arcsin(c*x))^2*sqrt(d+c*d*x)*sqrt(f-c*f*x)/(b*c*sqrt(1-c^2*x^2))", []string{"a", "b", "c", "d", "f"}},
		{"arcsin(c/(a+b*x))", "(a+b*x)*acsc(a/c+b*x/c)/b+c*atanh(sqrt(1-c^2/(a+b*x)^2))/b", []string{"a", "b", "c"}},
		{"x^2/((c+a^2*c*x^2)^2*arctan(a*x))", "-1/2*Ci(2*arctan(a*x))/(a^3*c^2)+1/2*log(arctan(a*x))/(a^3*c^2)", []string{"a", "c"}},
		{"(c*e+d*e*x)^4/(a+b*arcsin(c+d*x))", "1/8*e^4*Ci((a+b*arcsin(c+d*x))/b)*cos(a/b)/(b*d)-3/16*e^4*Ci(3*(a+b*arcsin(c+d*x))/b)*cos(3*a/b)/(b*d)+1/16*e^4*Ci(5*(a+b*arcsin(c+d*x))/b)*cos(5*a/b)/(b*d)+1/8*e^4*Si((a+b*arcsin(c+d*x))/b)*sin(a/b)/(b*d)-3/16*e^4*Si(3*(a+b*arcsin(c+d*x))/b)*sin(3*a/b)/(b*d)+1/16*e^4*Si(5*(a+b*arcsin(c+d*x))/b)*sin(5*a/b)/(b*d)", []string{"a", "b", "c", "d", "e"}},
		{"(a+b*arcsin(1+d*x^2))^2", "-8*b^2*x+x*(a+b*arcsin(1+d*x^2))^2+4*b*(a+b*arcsin(1+d*x^2))*sqrt(-2*d*x^2-d^2*x^4)/(d*x)", []string{"a", "b", "d"}},
		{"1/(a+b*arccos(-1+d*x^2))", "-x*cos(1/2*a/b)*Si(1/2*(a+b*arccos(-1+d*x^2))/b)/(b*sqrt(2)*sqrt(d*x^2))+x*Ci(1/2*(a+b*arccos(-1+d*x^2))/b)*sin(1/2*a/b)/(b*sqrt(2)*sqrt(d*x^2))", []string{"a", "b", "d"}},
		{"1/((c+a^2*c*x^2)^(3/2)*arctan(a*x)^2)", "(-1)/(a*c*arctan(a*x)*sqrt(c+a^2*c*x^2))-Si(arctan(a*x))*sqrt(1+a^2*x^2)/(a*c*sqrt(c+a^2*c*x^2))", []string{"a", "c"}},
		{"(a+b*arctan(c*x))/(d+e*x^2)^(3/2)", "b*atanh(c*sqrt(d+e*x^2)/sqrt(c^2*d-e))/(d*sqrt(c^2*d-e))+x*(a+b*arctan(c*x))/(d*sqrt(d+e*x^2))", []string{"a", "b", "c", "d", "e"}},
		{"x*(a+b*asec(c*x))*sqrt(d+e*x^2)", "1/3*(d+e*x^2)^(3/2)*(a+b*asec(c*x))/e+1/3*b*c*d^(3/2)*x*arctan(sqrt(d+e*x^2)/(sqrt(d)*sqrt(-1+c^2*x^2)))/(e*sqrt(c^2*x^2))-1/6*b*(3*c^2*d+e)*x*atanh(sqrt(e)*sqrt(-1+c^2*x^2)/(c*sqrt(d+e*x^2)))/(c^2*sqrt(e)*sqrt(c^2*x^2))-1/6*b*x*sqrt(-1+c^2*x^2)*sqrt(d+e*x^2)/(c*sqrt(c^2*x^2))", []string{"a", "b", "c", "d", "e"}},
		{"(a+b*arctan(c*x))/(x^2*(d+e*x^2)^(1/2))", "-b*c*atanh(sqrt(d+e*x^2)/sqrt(d))/sqrt(d)+b*atanh(c*sqrt(d+e*x^2)/sqrt(c^2*d-e))*sqrt(c^2*d-e)/d-(a+b*arctan(c*x))*sqrt(d+e*x^2)/(d*x)", []string{"a", "b", "c", "d", "e"}},
		{"x^2*(a+b*asec(c*x))", "1/3*x^3*(a+b*asec(c*x))-1/6*b*atanh(sqrt(1+(-1)/(c^2*x^2)))/c^3-1/6*b*x^2*sqrt(1+(-1)/(c^2*x^2))/c", []string{"a", "b", "c"}},
		{"x*(a+b*acsc(c*x))", "1/2*x^2*(a+b*acsc(c*x))+1/2*b*x*sqrt(1+(-1)/(c^2*x^2))/c", []string{"a", "b", "c"}},
		{"(c+d*x)^2*sinh(a+b*x)", "2*d^2*cosh(a+b*x)/b^3+(c+d*x)^2*cosh(a+b*x)/b-2*d*(c+d*x)*sinh(a+b*x)/b^2", []string{"a", "b", "c", "d"}},
		{"sinh(a+b*x)/(c+d*x)^2", "b*Chi(b*c/d+b*x)*cosh(a-b*c/d)/d^2+b*Shi(b*c/d+b*x)*sinh(a-b*c/d)/d^2-sinh(a+b*x)/(d*(c+d*x))", []string{"a", "b", "c", "d"}},
		{"csch(c+d*x)/(a+i*a*sinh(c+d*x))", "-atanh(cosh(c+d*x))/(a*d)+cosh(c+d*x)/(d*(a+i*a*sinh(c+d*x)))", []string{"a", "c", "d"}},
		{"x*sqrt(a+i*a*sinh(e+f*x))", "-4*sqrt(a+i*a*sinh(e+f*x))/f^2+2*x*sqrt(a+i*a*sinh(e+f*x))*tanh(1/4*i*pi+1/2*e+1/2*f*x)/f", []string{"a", "e", "f"}},
		{"(c+d*x)/(a+i*a*sinh(e+f*x))", "-2*d*log(cosh(1/4*i*pi+1/2*e+1/2*f*x))/(a*f^2)+(c+d*x)*tanh(1/4*i*pi+1/2*e+1/2*f*x)/(a*f)", []string{"a", "c", "d", "e", "f"}},
		{"sinh(a+b/x)/x", "-cosh(a)*Shi(b/x)-Chi(b/x)*sinh(a)", []string{"a", "b"}},
		{"x*sinh(a+b/x^2)", "-1/2*b*Chi(b/x^2)*cosh(a)-1/2*b*Shi(b/x^2)*sinh(a)+1/2*x^2*sinh(a+b/x^2)", []string{"a", "b"}},
		{"x^2*arctan(tan(a+b*x))", "-1/12*b*x^4+1/3*x^3*arctan(tan(a+b*x))", []string{"a", "b"}},
		{"acot(tan(a+b*x))", "-1/2*acot(tan(a+b*x))^2/b", []string{"a", "b"}},
		{"1/(arcsin(sqrt(1+b*x^2))*sqrt(1+b*x^2))", "log(arcsin(sqrt(1+b*x^2)))*sqrt(-b*x^2)/(b*x)", []string{"b"}},
		{"(a+b*arccos(c*x))/x^2", "(-a-b*arccos(c*x))/x+b*c*atanh(sqrt(1-c^2*x^2))", []string{"a", "b", "c"}},
		{"sinh(x)^2/(i+sinh(x))", "-i*x+cosh(x)+i*cosh(x)/(i+sinh(x))", []string{}},
		{"arcsin(1+x^2)^2", "-8*x+x*arcsin(1+x^2)^2+4*arcsin(1+x^2)*sqrt(-2*x^2-x^4)/x", []string{}},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			if rubiBatch15Slow[tc.integrand] && os.Getenv("BL_SLOW_TESTS") != "1" {
				t.Skip("slow row; set BL_SLOW_TESTS=1")
			}
			var got string
			var err error
			if len(tc.params) == 0 {
				got, err = IntegrateString(tc.integrand, "x")
			} else {
				got, err = IntegrateStringWithParams(tc.integrand, "x", tc.params)
			}
			if err != nil {
				t.Fatalf("integrate %s: %v", tc.integrand, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("integrate %s: %s (RUBI: %s)", tc.integrand, got, tc.expected)
			}
			if !RubiResultEquivalent(tc.integrand, "x", got, tc.expected) {
				t.Fatalf("integrate %s = %s, not equivalent to RUBI's %s", tc.integrand, got, tc.expected)
			}
		})
	}
}

// TestRubiBatch15NoFalseVerdicts pins the two soundness fixes: a hyperbolic call of an argument other
// than k*x is not a constant (the core used to propose x^3*sinh(2+3*x)/3), and an argument outside the
// tangent half-angle scope is a decline, not a proof ((c+d*x)^2*sinh(a+b*x) was proved_non_elementary).
func TestRubiBatch15NoFalseVerdicts(t *testing.T) {
	for _, in := range []string{"(c+d*x)^2*sinh(a+b*x)", "x^2*sinh(2+3*x)", "sinh(a+b*x)/(c+d*x)", "x*cosh(3+x)"} {
		opts := DefaultIntegrateOptions()
		opts.Params = []string{"a", "b", "c", "d"}
		out, err := IntegrateExpr(in, "x", opts)
		if err != nil || out == nil {
			t.Fatalf("%s: %v", in, err)
		}
		if out.Status == IntegrationStatusNonElementary {
			t.Fatalf("%s: reported non-elementary (%s)", in, out.Formatted)
		}
		if out.Status != IntegrationStatusSuccess {
			t.Fatalf("%s: status %s, want an answer", in, out.Status)
		}
	}
}

// TestRubiBatch15TamperControls: the comparator's complex-AD-and-sweep last resort and the root-sum
// sweep with arccos reject a wrong answer.
func TestRubiBatch15TamperControls(t *testing.T) {
	// The half-angle answer a route used to ship before the exact core answered this row itself
	// (Ferratica-ocwh4); pinned so the comparator path for that form stays covered.
	halfAngle := "x/(cos(arcsin(1 + x^2)/2) - sin(arcsin(1 + x^2)/2))*(arcsin(1 + x^2)^2*cos((1/2)*arcsin(1 + x^2)) - 4*arcsin(1 + x^2)*sin((1/2)*arcsin(1 + x^2)) - 8*cos((1/2)*arcsin(1 + x^2)) + (-(arcsin(1 + x^2)^2))*sin((1/2)*arcsin(1 + x^2)) - 4*arcsin(1 + x^2)*cos((1/2)*arcsin(1 + x^2)) + 8*sin((1/2)*arcsin(1 + x^2)))"
	if !rubiVerifiesIfCheap("arcsin(1+x^2)^2", halfAngle, "x") {
		t.Fatalf("correct half-angle answer rejected: %s", halfAngle)
	}
	if bad := strings.Replace(halfAngle, "8*cos", "7*cos", 1); rubiVerifiesIfCheap("arcsin(1+x^2)^2", bad, "x") {
		t.Fatalf("tampered half-angle answer accepted: %s", bad)
	}
	got, err := IntegrateString("arcsin(1+x^2)^2", "x")
	if err != nil {
		t.Fatal(err)
	}
	if !rubiVerifiesIfCheap("arcsin(1+x^2)^2", got, "x") {
		t.Fatalf("shipped answer rejected: %s", got)
	}
	if bad := "(11/10)*(" + got + ")"; rubiVerifiesIfCheap("arcsin(1+x^2)^2", bad, "x") {
		t.Fatalf("tampered answer accepted: %s", bad)
	}
	in := "(a+b*arccos(c*x))/x^2"
	good := "(-b*arccos(x*c) - a)/x + Σ_{z: z^2 - c^2*b^2 = 0} ((1/2)*z)*log(sqrt(1-(x*c)^2) + z / (c*b))"
	bad := "(-b*arccos(x*c) - a)/x + Σ_{z: z^2 - c^2*b^2 = 0} ((1/3)*z)*log(sqrt(1-(x*c)^2) + z / (c*b))"
	if v := verifyRenderedAnswerNumeric(in, good, "x"); v != renderedMatch {
		t.Fatalf("correct arccos root sum: %v, want Match", v)
	}
	if v := verifyRenderedAnswerNumeric(in, bad, "x"); v == renderedMatch {
		t.Fatalf("tampered arccos root sum matched")
	}
}

// TestDerivativeDividesKeepsNonElementaryProofs: once cdEval learned Ei, the derivative-divides
// fallback could certify u = log(x) and u = exp(x) images and replace a non-elementarity PROOF with
// an Ei primitive (log(log(x)), 1/(log(x)+2), exp(exp(x)) pins). A proof stays the outcome; where the
// earlier routes proved nothing, the certified Ei answer ships, and a tampered copy is not certified.
func TestDerivativeDividesKeepsNonElementaryProofs(t *testing.T) {
	for _, expr := range []string{"log(log(x))", "1/(log(x)-5)", "x/(log(x)+1)", "exp(exp(3*x))"} {
		out, err := IntegrateExpr(expr, "x", DefaultIntegrateOptions())
		if err != nil || out == nil {
			t.Fatalf("%s: err=%v", expr, err)
		}
		if out.Status != IntegrationStatusNonElementary || classifyIntegrationOutcomeSemantics(out) != IntegrationSemanticProvedNonElementary ||
			strings.TrimSpace(out.Formatted) != "Non-elementary integral" {
			t.Errorf("%s: status %q formatted %q, want the proved non-elementary verdict", expr, out.Status, out.Formatted)
		}
	}
	for _, expr := range []string{"log(log(x))/x^2", "log(log(log(x)))/x"} {
		out, err := IntegrateExpr(expr, "x", DefaultIntegrateOptions())
		if err != nil || out == nil {
			t.Fatalf("%s: err=%v", expr, err)
		}
		if out.Status != IntegrationStatusSuccess || !strings.Contains(out.Formatted, "Ei(") {
			t.Fatalf("%s: status %q formatted %q, want a certified Ei primitive", expr, out.Status, out.Formatted)
		}
		if !verifyHypergeometricAnswerByComplexAD(expr, out.Formatted, "x").Certifies() {
			t.Errorf("%s: %s is not certified", expr, out.Formatted)
		}
		if verifyHypergeometricAnswerByComplexAD(expr, "("+out.Formatted+")*11/10", "x").Certifies() {
			t.Errorf("%s: a tampered copy is certified", expr)
		}
	}
}
