package polynomial

import "testing"

func TestHyperbolicFractionalOffsetVerification(t *testing.T) {
	for i, ans := range []string{
		"((exp(4*(1/2)*x) + 3)*exp(1/2))/(3*exp((1/2)*x))",
		"((exp(4*(1/2)*x) + 3)*exp(1/3))/(3*exp((1/2)*x))",
		"((exp(4*(1/2)*x) + 2)*exp(1/2))/(3*exp((1/2)*x))",
		"((exp(4*(1/2)*x) + 3)*exp(1/2))/(3*exp((1/2)*x)) + x/10^9",
		"((exp(4*(1/3)*x) + 3)*exp(1/2))/(3*exp((1/2)*x))",
	} {
		r := VerifyByDifferentiation("exp((x+1)/2)*sinh(x)", ans, "x")
		if r.Certifies() != (i == 0) {
			t.Errorf("%s: %s %s", ans, r.Verdict, r.Details)
		}
	}
}

func TestHyperbolicOffsetAnswers(t *testing.T) {
	for _, expr := range []string{
		"exp(x+1)*sinh(x)+1/x",
		"exp(x+a)*sinh(x)+log(x)",
		"cosh(x+1)*cosh(x)*x",
		"x*exp(1-x)*sinh(x)",
		"exp((x+1)/2)*sinh(x)",
		"exp(2*(x+1))*cosh(x)",
		"cosh(2*x+1)*2*(1+tan((exp(2*x+1)-exp(-(2*x+1)))/2)^2)*exp(x/3)+tan(sinh(2*x+1))*(exp(x/3)/3)",
		"-2/sqrt(pi)*exp(-cosh(x/3+1)^2)*(exp(x/3+1)-exp(-(x/3+1)))/6 + cos(2/(exp(x^2/2)+exp(-x^2/2)))*(-sech(x^2/2)*tanh(x^2/2)*x)",
	} {
		t.Run(expr, func(t *testing.T) {
			o := integrateHyperbolicForTest(t, expr)
			if outcomeHasNoAntiderivative(o) || o.Certificate == nil || !o.Certificate.Verified || !o.Certificate.Verification.Certifies() {
				t.Errorf("unverified %s: %s", o.Semantics, o.Formatted)
			}
		})
	}
}

func TestHyperbolicProductDerivative(t *testing.T) {
	for _, tc := range []struct{ f, want string }{
		{"((1-tanh(x^2)^2)*2*x+sinh(x+1))/(1+(tanh(x^2)+cosh(x+1))^2)*sqrt(cosh(x+1)+2)+atan(tanh(x^2)+cosh(x+1))*(sinh(x+1)/(2*sqrt(cosh(x+1)+2)))", "sqrt(cosh(x+1)+2)*atan(tanh(x^2)+cosh(x+1))"},
		{"cosh(x+1)/(1+sinh(x+1)^2)*sinh(3*x)+atan(sinh(x+1))*(3*cosh(3*x))", "atan(sinh(x+1))*sinh(3*x)"},
		{"arctan(sinh(x-2))*cosh(x)+sinh(x)*(cosh(x-2)/(1+sinh(x-2)^2))", "sinh(x)*arctan(sinh(x-2))"},
		{"(1+tan(sinh(x))^2)*cosh(x)*sqrt(x^2+sinh(2*x))+tan(sinh(x))*((2*x+2*cosh(2*x))/(2*sqrt(x^2+sinh(2*x))))", "sqrt(x^2+sinh(2*x))*tan(sinh(x))"},
		{"(1+tan(cosh(x))^2)*sinh(x)*sqrt(1+sech(3*x))+tan(cosh(x))*(-3*sech(3*x)*tanh(3*x)/(2*sqrt(1+sech(3*x))))", "sqrt(1+sech(3*x))*tan(cosh(x))"},
		{"3*sqrt(x)*sinh(x)*sqrt(cosh(x))/2+cosh(x)^(3/2)/(2*sqrt(x))", "sqrt(x)*cosh(x)^(3/2)"},
		{"3*sqrt(x)*sinh(x)*cosh(x)^(1/2)/2+cosh(x)*cosh(x)^(1/2)/(2*sqrt(x))", "sqrt(x)*cosh(x)^(3/2)"},
		{"sinh(x)^(1/3)/(3*x^(2/3))+x^(1/3)*cosh(x)/(3*sinh(x)^(2/3))", "x^(1/3)*sinh(x)^(1/3)"},
	} {
		t.Run(tc.want, func(t *testing.T) {
			o := integrateHyperbolicForTest(t, tc.f)
			if o.Certificate == nil || !o.Certificate.Verified || !RubiResultEquivalent(tc.f, "x", o.Formatted, tc.want) {
				t.Fatalf("%s: %s", o.Semantics, o.Formatted)
			}
		})
	}
	for _, bad := range []string{
		"cosh(x+1)/(1+sinh(x+1)^2)*sinh(3*x)-atan(sinh(x+1))*(3*cosh(3*x))",
		"cosh(x+1)/(1+sinh(x+1)^2)*sinh(3*x)+atan(sinh(x+1))*((3+1/10^12)*cosh(3*x))",
		"(1+tan(sinh(x))^2)*cosh(x)*sqrt(x^2+sinh(2*x))+tan(sinh(x))*((2*x+2*cosh(2*x))/(2*sqrt(x^2-sinh(2*x))))",
		"3*sqrt(x)*sinh(x)*sqrt(cosh(x))/2-cosh(x)^(3/2)/(2*sqrt(x))",
		"3*sqrt(x)*sinh(x)*sqrt(cosh(x))/2+sinh(x)^(3/2)/(2*sqrt(x))",
		"sinh(x)*sqrt(x^2)+cosh(x)",
		"unknown(sinh(x))*cosh(x)+sinh(x)*unknown(sinh(x))",
	} {
		if o, ok := hyperbolicProductDerivativeOutcome(bad, "x", DefaultIntegrateOptions()); ok {
			t.Errorf("accepted %s for %s", o.Formatted, bad)
		}
	}
}

func TestHyperbolicSumsBeforeTowerSearch(t *testing.T) {
	for _, expr := range []string{
		"-sin(tanh(3*x)^2)*(2*tanh(3*x)*sech(3*x)^2*3)-1/x^2",
		"cos(tanh(x))*sech(x)^2+(1+tan(sinh(x))^2)*cosh(x)",
		"cos(coth(x/3))*(-csch(x/3)^2/3)+(1+tan(sinh(x/2)+x)^2)*(cosh(x/2)/2+1)",
	} {
		o := integrateHyperbolicForTest(t, expr)
		if outcomeHasNoAntiderivative(o) || o.Certificate == nil || !o.Certificate.Verified {
			t.Errorf("%s: %s", expr, o.Formatted)
		}
	}
}

func TestHyperbolicTowerSearchDeferral(t *testing.T) {
	for _, tc := range []struct {
		expr        string
		deferSearch bool
	}{
		{"cos(coth(x/3))+tan(sinh(x/2)+x)", true},
		{"sin(tanh(x))*exp(x/2)", true},
		{"tan(sinh(x/2))*exp(x)", true},
		{"tan(sinh(x))*exp(x^2)^2", false},
		{"tan(sinh(x))*exp(x)^2", false},
		{"tan(sinh(x))*exp(x)", false},
	} {
		_, fb := builtNormalizedForHyperbolicTest(t, tc.expr)
		if fb.refinedHyperbolicExponentials != tc.deferSearch {
			t.Errorf("%s: deferred search = %v", tc.expr, fb.refinedHyperbolicExponentials)
		}
	}
}
