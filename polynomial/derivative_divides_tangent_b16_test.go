package polynomial

import (
	"strings"
	"testing"
)

// Trig of a hyperbolic cotangent (RUBI 6.4.2 rows cos(coth(a+b*x))^n, sin(coth(a+b*x))^n, batch 16):
// with u = coth(theta), D(u) = -b*csch(theta)^2 = b*(1-u^2) is a polynomial in u, so f = h(u)*D(u) with
// h(u) = T(u)^n/(b*(1-u^2)) and the derivative-divides substitution applies; the integral of h is a
// Si/Ci partial-fraction sum. Before, the route read D(u) off DifferentiateString as -b*csch(theta)^2,
// a factor that never cancels and still carries x after the substitution.
func TestDerivativeDividesTrigOfCothRubiRowsB16(t *testing.T) {
	rows := []struct {
		integrand, expected string
		params              []string
	}{
		{"cos(coth(a+b*x))", "-1/2*Ci(1-coth(a+b*x))*cos(1)/b+1/2*Ci(1+coth(a+b*x))*cos(1)/b-1/2*Si(1-coth(a+b*x))*sin(1)/b+1/2*Si(1+coth(a+b*x))*sin(1)/b", []string{"a", "b"}},
		{"sin(coth(a+b*x))", "1/2*cos(1)*Si(1-coth(a+b*x))/b+1/2*cos(1)*Si(1+coth(a+b*x))/b-1/2*Ci(1-coth(a+b*x))*sin(1)/b-1/2*Ci(1+coth(a+b*x))*sin(1)/b", []string{"a", "b"}},
		{"sin(coth(a+b*x))^2", "1/4*Ci(2-2*coth(a+b*x))*cos(2)/b-1/4*Ci(2+2*coth(a+b*x))*cos(2)/b-1/4*log(1-coth(a+b*x))/b+1/4*log(1+coth(a+b*x))/b+1/4*Si(2-2*coth(a+b*x))*sin(2)/b-1/4*Si(2+2*coth(a+b*x))*sin(2)/b", []string{"a", "b"}},
		{"cos(coth(a+b*x))^2", "-1/4*Ci(2-2*coth(a+b*x))*cos(2)/b+1/4*Ci(2+2*coth(a+b*x))*cos(2)/b-1/4*log(1-coth(a+b*x))/b+1/4*log(1+coth(a+b*x))/b-1/4*Si(2-2*coth(a+b*x))*sin(2)/b+1/4*Si(2+2*coth(a+b*x))*sin(2)/b", []string{"a", "b"}},
		{"sin(coth(a+b*x))^3", "-1/8*cos(3)*Si(3-3*coth(a+b*x))/b+3/8*cos(1)*Si(1-coth(a+b*x))/b+3/8*cos(1)*Si(1+coth(a+b*x))/b-1/8*cos(3)*Si(3+3*coth(a+b*x))/b-3/8*Ci(1-coth(a+b*x))*sin(1)/b-3/8*Ci(1+coth(a+b*x))*sin(1)/b+1/8*Ci(3-3*coth(a+b*x))*sin(3)/b+1/8*Ci(3+3*coth(a+b*x))*sin(3)/b", []string{"a", "b"}},
		{"cos(coth(a+b*x))^3", "-3/8*Ci(1-coth(a+b*x))*cos(1)/b+3/8*Ci(1+coth(a+b*x))*cos(1)/b-1/8*Ci(3-3*coth(a+b*x))*cos(3)/b+1/8*Ci(3+3*coth(a+b*x))*cos(3)/b-3/8*Si(1-coth(a+b*x))*sin(1)/b+3/8*Si(1+coth(a+b*x))*sin(1)/b-1/8*Si(3-3*coth(a+b*x))*sin(3)/b+1/8*Si(3+3*coth(a+b*x))*sin(3)/b", []string{"a", "b"}},
	}
	for _, row := range rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			result, err := IntegrateStringWithParams(row.integrand, "x", row.params)
			if err != nil {
				t.Fatalf("%q: %v", row.integrand, err)
			}
			if IsNoElementaryAnswerOutput(result) {
				t.Fatalf("%q: no antiderivative: %s", row.integrand, result)
			}
			if !RubiResultEquivalent(row.integrand, "x", result, row.expected) {
				t.Fatalf("%q:\n  got  %s\n  RUBI %s", row.integrand, result, row.expected)
			}
		})
	}
}

// ddTangentDerivative: D(tan) = b*(1+tan^2), D(cot) = -(b*(1+cot^2)) (printed with its own parentheses), D(tanh) = b*(1-tanh^2),
// D(coth) = b*(1-coth^2); nothing for the other functions or for an argument whose derivative
// depends on x.
func TestDerivativeDividesTangentDerivativeForms(t *testing.T) {
	for _, tc := range []struct{ g, want string }{
		{"tan(a+b*x)", "b*(1 + tan(a + b*x)^2)"},
		{"cot(a+b*x)", "-((b*(1 + cot(a + b*x)^2)))"},
		{"tanh(a+b*x)", "b*(1 - tanh(a + b*x)^2)"},
		{"coth(a+b*x)", "b*(1 - coth(a + b*x)^2)"},
		{"tanh(3*x)", "3*(1 - tanh(3*x)^2)"},
	} {
		d, ok := ddTangentDerivative(mustParseExpr(t, tc.g), "x")
		if !ok {
			t.Fatalf("%s: no polynomial derivative", tc.g)
		}
		if got := strings.TrimSpace(formatExpr(d)); got != tc.want {
			t.Fatalf("%s: D = %s, want %s", tc.g, got, tc.want)
		}
	}
	for _, g := range []string{"sinh(a+b*x)", "sech(x)", "tanh(x^2)", "coth(a)", "x"} {
		if _, ok := ddTangentDerivative(mustParseExpr(t, g), "x"); ok {
			t.Fatalf("%s: must not have a polynomial derivative in itself", g)
		}
	}
}
