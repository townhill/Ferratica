package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"
)

// The derivative of a printed answer decides its certificate (Ferratica-ouwe9, review 5), so the rules may
// not use an identity that holds on part of the plane only.
func TestComplexDerivativeKeepsRootsOfPowers(t *testing.T) {
	points := []complex128{complex(-0.71, 0.33), complex(0.62, 0.41), complex(-0.2, -1.3), complex(0.5, 7)}
	for _, expr := range []string{
		"exp(sqrt(x^2)-x)",
		"exp(sqrt(x^2))",
		"(sqrt(x^2)-x)^3",
		"exp((x^3)^(1/3)-x)",
		"sin((x^3)^(1/3))",
		"exp(sqrt(1-sin(x)^2)-cos(x))",
		"exp(sqrt(exp(x))-exp(x/2))",
		"log(sqrt(x^2)+3)",
		"sqrt(sqrt(x^2)+3)",
		"tanh(sqrt(x^2))",
	} {
		e := mustParseOrNil(expr)
		d, err := complexDerivativeAST(e, "x")
		if err != nil {
			t.Errorf("%s: %v", expr, err)
			continue
		}
		for _, x := range points {
			want, errWant := cdEval(e, "x", map[string]complex128{"x": x})
			got, errGot := cdEval(d, "x", map[string]complex128{"x": x})
			if errWant != nil || errGot != nil {
				t.Errorf("%s at %v: %v, %v", expr, x, errWant, errGot)
				continue
			}
			if cmplx.Abs(got.v-want.d) > 1e-9*(1+cmplx.Abs(want.d)) {
				t.Errorf("D %s at %v = %v, want %v (%s)", expr, x, got.v, want.d, formatExpr(d))
			}
		}
	}
}

// Each rule for a Bessel, Whittaker, Laguerre or confluent function differentiates in the last argument, so it is no
// rule for an order or a parameter that depends on the variable: D BesselJ(x, 3) is not 0.
func TestSpecialFunctionOfAVariableOrderHasNoDerivative(t *testing.T) {
	for _, tc := range []struct{ constantOrder, variableOrder string }{
		{"BesselJ(n, x)", "BesselJ(x, 3)"},
		{"BesselJ(2, x^2)", "BesselJ(x, x)"},
		{"BesselY(n, x)", "BesselY(x, x)"},
		{"BesselI(n, x)", "BesselI(2*x, 1)"},
		{"BesselK(n, x)", "BesselK(x, x)"},
		{"HankelH1(n, x)", "HankelH1(x, 2)"},
		{"HankelH2(n, x)", "HankelH2(x, x)"},
		{"LaguerreL(n, a, x)", "LaguerreL(n, x, 2)"},
		{"LaguerreL(3, 1, x)", "LaguerreL(x, 1, x)"},
		{"Hypergeometric1F1(a, b, x)", "Hypergeometric1F1(x, 2, x)"},
		{"HypergeometricU(a, b, x)", "HypergeometricU(1, x, x)"},
		{"WhittakerM(k, m, x)", "WhittakerM(x, 1, 2)"},
		{"WhittakerW(k, m, x)", "WhittakerW(1, x, x)"},
		{"Hypergeometric2F1(a, b, c, x)", "Hypergeometric2F1(x, 1, 2, 1/3)"},
	} {
		if _, err := complexDerivativeAST(mustParseOrNil(tc.constantOrder), "x"); err != nil {
			t.Errorf("%s: %v", tc.constantOrder, err)
		}
		if d, err := complexDerivativeAST(mustParseOrNil(tc.variableOrder), "x"); err == nil {
			t.Errorf("D %s = %s", tc.variableOrder, formatExpr(d))
		}
		if d, err := DifferentiateFunctionString(tc.variableOrder, "x"); err == nil && !strings.Contains(d, "unsupported") {
			t.Errorf("the public derivative of %s = %s", tc.variableOrder, d)
		}
	}
}

func TestExactCertificateOfThePrintedAnswer(t *testing.T) {
	nested := func(depth int) (integrand, answer string) {
		names := []string{"sin", "cosh", "exp"}
		answer = "x"
		for i := 0; i < depth; i++ {
			answer = names[i%len(names)] + "(" + answer + ")"
		}
		d, err := complexDerivativeAST(mustParseOrNil(answer), "x")
		if err != nil {
			t.Fatal(err)
		}
		return "sinh(x) + " + formatExpr(d), "cosh(x) + " + answer
	}
	deepIntegrand, deepAnswer := nested(12)
	for _, tc := range []struct {
		integrand, answer string
		exact             bool
	}{
		// A root inside a call, a power or a product.
		{"sinh(x)+exp(sqrt(x^2))*x/sqrt(x^2)", "cosh(x)+exp(sqrt(x^2))", true},
		{"sinh(x)+exp(sqrt(x^2))", "cosh(x)+exp(sqrt(x^2))", false},
		{"sinh(x)", "cosh(x)+exp(sqrt(x^2)-x)", false},
		{"sinh(x)", "cosh(x)+(sqrt(x^2)-x)^3", false},
		{"sinh(x)+cos(sqrt(x^2))", "cosh(x)+sin(sqrt(x^2))", false},
		{"sinh(x)", "cosh(x)+exp((x^3)^(1/3)-x)", false},
		{"sinh(x)", "cosh(x)+exp(sqrt(1-sin(x)^2)-cos(x))", false},
		{"sinh(x)", "cosh(x)+exp(sqrt(exp(x))-exp(x/2))", false},
		{"(sinh(x)+cosh(x))*exp(sqrt(x^2))", "cosh(x)*exp(sqrt(x^2))", false},
		{"sinh(x)+1/(sqrt(x^2)+3)", "cosh(x)+log(sqrt(x^2)+3)", false},
		{"sinh(x)+1/(2*sqrt(sqrt(x^2)+3))", "cosh(x)+sqrt(sqrt(x^2)+3)", false},
		{"cosh(sqrt(x^2))", "sinh(sqrt(x^2))", false},
		{"cosh((x^3)^(1/3))", "sinh((x^3)^(1/3))", false},
		{"cosh(sqrt(x^2+2*a*x+a^2))", "sinh(sqrt(x^2+2*a*x+a^2))", false},
		// An order that depends on x.
		{"sinh(x)+(1/2)*(BesselJ(n-1,x)-BesselJ(n+1,x))", "cosh(x)+BesselJ(n,x)", true},
		{"sinh(x)+(1/2)*(BesselJ(x-1,x)-BesselJ(x+1,x))", "cosh(x)+BesselJ(x,x)", false},
		// An answer that is defined nowhere.
		{"sinh(x)", "cosh(x)+1/(x-x)", false},
		{"sinh(x)", "cosh(x)+(x-x)^(-1)", false},
		{"sinh(x)", "cosh(x)+(sqrt(x)^2-x)^(-2)", false},
		{"sinh(x)", "cosh(x)+log(sqrt(x)^2-x)", false},
		{"sinh(x)", "cosh(x)+5/(sin(x)^2+cos(x)^2-1)", false},
		{"sinh(x)", "cosh(x)+log(sin(x)^2+cos(x)^2-1)", false},
		{"sinh(x)", "cosh(x)+log(cosh(x)^2-sinh(x)^2-1)", false},
		{"sinh(x)+a/(a*x+b)", "cosh(x)+log(a*x+b)", true},
		// A power of x, and calls inside calls.
		{"sinh(x)+x^2", "cosh(x)+x^3/3", true},
		{"sinh(x)+x^(3/2)", "cosh(x)+(2/5)*x^(5/2)", true},
		{deepIntegrand, deepAnswer, true},
	} {
		if got := printedAnswerIsExactAntiderivative(tc.integrand, tc.answer, "x"); got != tc.exact {
			t.Errorf("%s <- %s: exact = %v", tc.integrand, tc.answer, got)
		}
	}
}

func TestProductDerivativeKeepsRootsAndOrders(t *testing.T) {
	for _, bad := range []string{
		"LaguerreL(n,a,(x^3)^(1/3))*sinh(x)-LaguerreL(n-1,a+1,(x^3)^(1/3))*cosh(x)",
		"exp(sqrt(exp(x/50))-exp(x/100))*x*2*sinh(x)+exp(sqrt(exp(x/50))-exp(x/100))*x^2*cosh(x)",
		"exp((x^3)^(1/3))*sinh(x)+exp((x^3)^(1/3))*cosh(x)",
		"(1/2)*(BesselJ(x-1,x)-BesselJ(x+1,x))*cosh(x)+BesselJ(x,x)*sinh(x)",
		"(x/2)*Hypergeometric1F1(x+1,2+1,x)*cosh(x)+Hypergeometric1F1(x,2,x)*sinh(x)",
		"BesselK(x,x)*sinh(x)-(1/2)*(BesselK(x-1,x)+BesselK(x+1,x))*cosh(x)",
	} {
		if o, ok := hyperbolicProductDerivativeOutcome(bad, "x", DefaultIntegrateOptions()); ok {
			t.Errorf("accepted %s for %s", o.Formatted, bad)
		}
	}
	for _, tc := range []struct {
		integrand string
		semantics IntegrationSemanticStatus
	}{
		{"x^3*sinh(x)+3*x^2*cosh(x)", IntegrationSemanticProvedElementary},
		{"2/sqrt(pi)*exp(-x^2)*cosh(x)+erf(x)*sinh(x)", IntegrationSemanticCertifiedSpecialFunction},
		{"(1/2)*(BesselJ(n-1,x)-BesselJ(n+1,x))*cosh(x)+BesselJ(n,x)*sinh(x)", IntegrationSemanticCertifiedSpecialFunction},
		{"LaguerreL(n,a,x)*sinh(x)-LaguerreL(n-1,a+1,x)*cosh(x)", IntegrationSemanticCertifiedSpecialFunction},
	} {
		o, ok := hyperbolicProductDerivativeOutcome(tc.integrand, "x", DefaultIntegrateOptions())
		if !ok || o.Semantics != tc.semantics || !o.Certificate.Verified {
			t.Errorf("%s: %+v", tc.integrand, o)
		}
	}
	// The product route once shadowed this answer with a wrong one, which the final check withheld.
	if o := integrateHyperbolicForTest(t, "exp((x^3)^(1/3))*sinh(x)+exp((x^3)^(1/3))*cosh(x)"); outcomeHasNoAntiderivative(o) {
		t.Errorf("no answer: %s", o.Formatted)
	}
}

// By parts writes these in the calls of the integrand, the core over exp(x) in exponentials.
func TestSpecialFunctionOfHyperbolicCallKeepsItsSpelling(t *testing.T) {
	for _, tc := range []struct{ integrand, answer string }{
		{"sinh(x)*erf(cosh(x))", "cosh(x)*erf(cosh(x)) + 1/sqrt(pi)*exp(-(cosh(x)^2))"},
		{"cosh(x)*Ei(sinh(x))", "Ei(sinh(x))*sinh(x) - exp(sinh(x))"},
	} {
		if got, err := IntegrateString(tc.integrand, "x"); err != nil || got != tc.answer {
			t.Errorf("%s: %s, %v", tc.integrand, got, err)
		}
	}
	// erf + erfc = 1: the elementary answer of the core stands.
	for _, integrand := range []string{"(erf(cosh(x))+erfc(cosh(x)))*sinh(x)", "erf(sinh(x))*cosh(x)+erfc(sinh(x))*cosh(x)", "erf(cosh(x))+erfc(cosh(x))"} {
		if o := integrateHyperbolicForTest(t, integrand); outcomeHasNoAntiderivative(o) || containsNamedSpecialFunction(o.Formatted) {
			t.Errorf("%s: %s %s", integrand, o.Semantics, o.Formatted)
		}
	}
}

// A factor that is 0 or 1 as a rational function of the calls and radicals in it is dropped.
func TestComplexDerivativeDropsExactZeroAndOne(t *testing.T) {
	for _, tc := range []struct{ expr, derivative string }{
		{"exp(sin(z)^2+cos(z)^2)", "0"},
		{"exp(2*z/2)", "exp((2*z)/2)"},
		{"exp(z*z/z)", "exp((z*z)/z)"},
		{"exp(sqrt(z)-sqrt(z))", "0"},
		{"z^(1/2)", "1/2*z^(-1/2)"},
	} {
		d, err := complexDerivativeAST(mustParseOrNil(tc.expr), "z")
		if err != nil {
			t.Errorf("%s: %v", tc.expr, err)
			continue
		}
		if got := formatExpr(d); mustParseOrNil(got) == nil || formatExpr(mustParseOrNil(tc.derivative)) != formatExpr(mustParseOrNil(got)) {
			t.Errorf("D %s = %s, want %s", tc.expr, got, tc.derivative)
		}
	}
}

// The outcome that carries the split's answer has the split's verdict, not the one of the attempt it replaces.
func TestSplitBeforeCarrierAnswerHasItsOwnVerdict(t *testing.T) {
	o := integrateHyperbolicForTest(t, "cos(tanh(x))*(1-tanh(x)^2) + cosh(x/2)/2")
	if o.Status != IntegrationStatusSuccess || o.Semantics != IntegrationSemanticProvedElementary || o.Certificate == nil || !o.Certificate.Verified {
		t.Errorf("%s %s: %s", o.Status, o.Semantics, o.Formatted)
	}
}
