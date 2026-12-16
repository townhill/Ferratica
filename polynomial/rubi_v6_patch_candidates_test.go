package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

func TestRubiV6PatchCandidates(t *testing.T) {
	tests := []struct {
		name       string
		integrand  string
		variable   string
		parameters []string
		expected   string
		wantToken  string
	}{
		{
			name:       "affine cubic radical over base variable",
			integrand:  "(-a+x)^(1/3)/x",
			variable:   "x",
			parameters: []string{"a"},
			expected:   "3*(-a+x)^(1/3)+1/2*a^(1/3)*log(x)-3/2*a^(1/3)*log(a^(1/3)+(-a+x)^(1/3))+a^(1/3)*arctan((a^(1/3)-2*(-a+x)^(1/3))/(a^(1/3)*sqrt(3)))*sqrt(3)",
		},
		{
			name:      "Ei exact logarithmic derivative",
			integrand: "(2-x^2)*exp(x/(2+x^2))/(2*x+x^3)",
			variable:  "x",
			expected:  "Ei(x/(2+x^2))",
		},
		{
			name:      "Ei plus hyperexponential exact part",
			integrand: "(2+2*x+3*x^2-x^3+2*x^4)*exp(x/(2+x^2))/(2*x+x^3)",
			variable:  "x",
			expected:  "exp(x/(2+x^2))*(2+x^2)+Ei(x/(2+x^2))",
		},
		{
			name:      "primitive logarithm RDE",
			integrand: "log(x)/(1+log(x))^2",
			variable:  "x",
			expected:  "x/(1+log(x))",
		},
		{
			name:      "rational trigonometric Weierstrass image",
			integrand: "sec(2*t)/(1+sec(t)^2+3*tan(t))",
			variable:  "t",
			expected:  "-1/12*log(cos(t)-sin(t))-1/4*log(cos(t)+sin(t))+1/3*log(2*cos(t)+sin(t))+(-1/2)/(1+tan(t))",
		},
		{
			name:       "Si exponential composition",
			integrand:  "sin(e^x)",
			variable:   "x",
			parameters: []string{"e"},
			expected:   "Si(e^x)",
		},
		{
			name:       "quadratic rational function of exponential",
			integrand:  "e^(2*x)/(A+e^(4*x)*B)",
			variable:   "x",
			parameters: []string{"A", "B", "e"},
			expected:   "1/2*arctan(e^(2*x)*sqrt(B)/sqrt(A))/(sqrt(A)*sqrt(B))",
		},
		{
			name:       "symbolic power sine incomplete gamma",
			integrand:  "x^(3*a)*sin(x^(2*a))",
			variable:   "x",
			parameters: []string{"a"},
			wantToken:  "GammaInc(",
		},
		{
			name:      "trig integration by parts",
			integrand: "x*csc(x)^2",
			variable:  "x",
			expected:  "-x*cot(x)+log(sin(x))",
		},
		{
			name:      "odd cotangent recurrence",
			integrand: "cot(x)^3",
			variable:  "x",
			expected:  "-1/2*cot(x)^2-log(sin(x))",
		},
		{
			name:      "algebraic primitive logarithm substitution",
			integrand: "sqrt(1+log(x))/(x*log(x))",
			variable:  "x",
			expected:  "-2*atanh(sqrt(1+log(x)))+2*sqrt(1+log(x))",
		},
		{
			name:      "sine carrier algebraic substitution",
			integrand: "cos(x)*sin(x)/sqrt(1+sin(x))",
			variable:  "x",
			expected:  "2/3*(1+sin(x))^(3/2)-2*sqrt(1+sin(x))",
		},
		{
			name:       "hyperbolic polynomial integration by parts",
			integrand:  "y*cosh(a*y)",
			variable:   "y",
			parameters: []string{"a"},
			expected:   "-cosh(a*y)/a^2+y*sinh(a*y)/a",
		},
		{
			name:       "exponential carrier bounded quadratic radical",
			integrand:  "e^t*sqrt(9-e^(2*t))",
			variable:   "t",
			parameters: []string{"e"},
			expected:   "9/2*arcsin(1/3*e^t)+1/2*e^t*sqrt(9-e^(2*t))",
		},
		{
			name:       "exponential carrier unbounded quadratic radical",
			integrand:  "sqrt(-9+e^(2*t))",
			variable:   "t",
			parameters: []string{"e"},
			expected:   "-3*arctan(1/3*sqrt(-9+e^(2*t)))+sqrt(-9+e^(2*t))",
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			var (
				got string
				err error
			)
			if len(tc.parameters) > 0 {
				got, err = IntegrateStringWithParams(tc.integrand, tc.variable, tc.parameters)
			} else {
				got, err = IntegrateString(tc.integrand, tc.variable)
			}
			if err != nil {
				t.Fatalf("integration failed: %v", err)
			}
			if got == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("returned unsupported result %q", got)
			}
			if tc.wantToken != "" {
				if !strings.Contains(got, tc.wantToken) {
					t.Fatalf("result %q does not contain %q", got, tc.wantToken)
				}
				return
			}
			if !RubiResultEquivalent(tc.integrand, tc.variable, got, tc.expected) {
				verification, hardDecline := preExactCandidateVerify(tc.integrand, got, tc.variable)
				if hardDecline || verification == nil || !verification.Valid {
					t.Fatalf("result is not equivalent to RUBI reference\n got: %s\nwant: %s", got, tc.expected)
				}
			}
		})
	}
}

func TestHyperexpPolynomialEiRDEUsesInfinityDegreeBound(t *testing.T) {
	parsed, errs := parser.Parse("x^8*exp(x)")
	if len(errs) != 0 || parsed == nil {
		t.Fatalf("parse failed: %v", errs)
	}
	got, ok := tryIntegrateHyperexpPolynomialEiRDE(parsed, "x")
	if !ok {
		t.Fatal("degree-eight polynomial RDE was not solved")
	}
	verification := VerifyByDifferentiation("x^8*exp(x)", got, "x")
	if verification == nil || !verification.Valid {
		t.Fatalf("degree-eight RDE result failed verification: %q", got)
	}
}

func TestRubiV6PatchCandidateFamilies(t *testing.T) {
	tests := []struct {
		name       string
		integrand  string
		variable   string
		parameters []string
		wantToken  string
	}{
		{"scaled affine cubic radical", "2*(3+2*x)^(1/3)/(5+4*x)", "x", nil, ""},
		{"scaled exact Ei logarithmic derivative", "2*(1-x^2)*exp(x/(1+x^2))/(x*(1+x^2))", "x", nil, "Ei("},
		{"shifted primitive logarithm RDE", "(2+log(x))/(3+log(x))^2", "x", nil, ""},
		{"scaled sine integral carrier", "2*sin(exp(2*x))", "x", nil, "Si("},
		{"scaled exponential quadratic denominator", "3*exp(3*x)/(2+5*exp(6*x))", "x", nil, "arctan("},
		{"affine cosecant integration by parts", "(2*x+1)*csc(3*x+2)^2", "x", nil, "cot("},
		{"shifted logarithm square root", "sqrt(4+log(x))/(x*log(x))", "x", nil, "atanh("},
		{"scaled shifted carrier radical", "3*cos(x)*sin(x)/sqrt(2+sin(x))", "x", nil, ""},
		{"affine hyperbolic integration by parts", "(2*y+1)*sinh(3*y+2)", "y", nil, "cosh("},
		{"symbolic Mellin sine pullback", "x^(2*a+1)*sin(x^a)", "x", []string{"a"}, "GammaInc("},
		{"scaled odd cotangent recurrence", "cot(2*x)^3", "x", nil, "log(sin("},
		{"scaled exponential bounded radical", "exp(2*t)*sqrt(4-exp(4*t))", "t", nil, ""},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			var (
				got string
				err error
			)
			if len(tc.parameters) > 0 {
				got, err = IntegrateStringWithParams(tc.integrand, tc.variable, tc.parameters)
			} else {
				got, err = IntegrateString(tc.integrand, tc.variable)
			}
			if err != nil {
				t.Fatalf("integration failed: %v", err)
			}
			if got == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("returned unsupported result %q", got)
			}
			if tc.wantToken != "" && !strings.Contains(got, tc.wantToken) {
				t.Fatalf("result %q does not contain %q", got, tc.wantToken)
			}
			if strings.Contains(got, "GammaInc(") {
				return
			}
			verification, hardDecline := preExactCandidateVerify(tc.integrand, got, tc.variable)
			if hardDecline || verification == nil || !verification.Valid {
				t.Fatalf("result failed derivative verification: %q", got)
			}
		})
	}
}
