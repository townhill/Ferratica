package polynomial

import (
	"strings"
	"testing"
)

// RUBI 5.1.2, 5.1.4 and 5.1.5 rows with a symbolic power of a + b*arcsin(u), which were undecided: the
// inverse-trig substitution refused a non-numeric exponent, and no route integrated theta^n*sin(k*theta)
// (integrate_symbolic_power_sinusoid.go). Each answer must be certified against the integrand, and an 11/10
// copy must not be.
func TestRubiB15ArcsinSymbolicPower(t *testing.T) {
	rows := []struct {
		integrand string
		params    []string
		// expected is RUBI's antiderivative, where the row carries one here.
		expected string
	}{
		{"x^3*arcsin(a*x)^n", []string{"a", "n"}, ""},
		{"x^2*arcsin(a*x)^n", []string{"a", "n"}, ""},
		{"x*arcsin(a*x)^n", []string{"a", "n"}, "-2^(-3-n)*arcsin(a*x)^n*GAMMA(1+n,-2*i*arcsin(a*x))/(a^2*(-i*arcsin(a*x))^n)-2^(-3-n)*arcsin(a*x)^n*GAMMA(1+n,2*i*arcsin(a*x))/(a^2*(i*arcsin(a*x))^n)"},
		{"arcsin(a*x)^n", []string{"a", "n"}, "-1/2*i*arcsin(a*x)^n*GAMMA(1+n,-i*arcsin(a*x))/(a*(-i*arcsin(a*x))^n)+1/2*i*arcsin(a*x)^n*GAMMA(1+n,i*arcsin(a*x))/(a*(i*arcsin(a*x))^n)"},
		{"x^2*(d-c^2*d*x^2)^(1/2)*(a+b*arcsin(c*x))^n", []string{"a", "b", "c", "d", "n"}, ""},
		{"x*(d-c^2*d*x^2)^(1/2)*(a+b*arcsin(c*x))^n", []string{"a", "b", "c", "d", "n"}, ""},
		{"(d-c^2*d*x^2)^(1/2)*(a+b*arcsin(c*x))^n", []string{"a", "b", "c", "d", "n"}, ""},
		{"x^2*(d-c^2*d*x^2)^(3/2)*(a+b*arcsin(c*x))^n", []string{"a", "b", "c", "d", "n"}, ""},
		{"x*(d-c^2*d*x^2)^(3/2)*(a+b*arcsin(c*x))^n", []string{"a", "b", "c", "d", "n"}, ""},
		{"(d-c^2*d*x^2)^(3/2)*(a+b*arcsin(c*x))^n", []string{"a", "b", "c", "d", "n"}, ""},
		{"x^2*(d-c^2*d*x^2)^(5/2)*(a+b*arcsin(c*x))^n", []string{"a", "b", "c", "d", "n"}, ""},
		{"x*(d-c^2*d*x^2)^(5/2)*(a+b*arcsin(c*x))^n", []string{"a", "b", "c", "d", "n"}, ""},
		{"(d-c^2*d*x^2)^(5/2)*(a+b*arcsin(c*x))^n", []string{"a", "b", "c", "d", "n"}, ""},
		{"x^3*arcsin(a*x)^n/sqrt(1-a^2*x^2)", []string{"a", "n"}, ""},
		{"x^2*arcsin(a*x)^n/sqrt(1-a^2*x^2)", []string{"a", "n"}, ""},
		{"x*arcsin(a*x)^n/sqrt(1-a^2*x^2)", []string{"a", "n"}, "-1/2*arcsin(a*x)^n*GAMMA(1+n,-i*arcsin(a*x))/(a^2*(-i*arcsin(a*x))^n)-1/2*arcsin(a*x)^n*GAMMA(1+n,i*arcsin(a*x))/(a^2*(i*arcsin(a*x))^n)"},
		{"x^2*(a+b*arcsin(c+d*x))^n", []string{"a", "b", "c", "d", "n"}, ""},
		{"x*(a+b*arcsin(c+d*x))^n", []string{"a", "b", "c", "d", "n"}, ""},
		{"(a+b*arcsin(c+d*x))^n", []string{"a", "b", "c", "d", "n"}, "-1/2*i*(a+b*arcsin(c+d*x))^n*GAMMA(1+n,-i*(a+b*arcsin(c+d*x))/b)/(e^(i*a/b)*d*(-i*(a+b*arcsin(c+d*x))/b)^n)+1/2*i*e^(i*a/b)*(a+b*arcsin(c+d*x))^n*GAMMA(1+n,i*(a+b*arcsin(c+d*x))/b)/(d*(i*(a+b*arcsin(c+d*x))/b)^n)"},
		// Variations of the family, not RUBI rows: arccos, a negative symbolic power, a shifted exponent.
		{"x*arccos(a*x)^n", []string{"a", "n"}, ""},
		{"x/(a+b*arcsin(c*x))^n", []string{"a", "b", "c", "n"}, ""},
		{"arcsin(a*x)^(n+2)", []string{"a", "n"}, ""},
	}
	for _, row := range rows {
		t.Run(row.integrand, func(t *testing.T) {
			answer, err := IntegrateStringWithParams(row.integrand, "x", row.params)
			if err != nil {
				t.Fatal(err)
			}
			if !strings.Contains(answer, "GAMMA(") {
				t.Fatalf("no incomplete gamma function in %q", answer)
			}
			if _, ok := inverseTrigSubstitutionCheck(row.integrand, answer, "x"); !ok {
				t.Errorf("answer is not certified: %s", answer)
			}
			if _, ok := inverseTrigSubstitutionCheck(row.integrand, "(11/10)*("+answer+")", "x"); ok {
				t.Errorf("an 11/10 copy of the answer was certified")
			}
			if row.expected == "" {
				return
			}
			if !RubiResultEquivalent(row.integrand, "x", answer, row.expected) {
				t.Errorf("not equivalent to RUBI's answer: %s", answer)
			}
			if RubiResultEquivalent(row.integrand, "x", "(11/10)*("+answer+")", row.expected) {
				t.Errorf("an 11/10 copy was accepted as equivalent to RUBI's answer")
			}
		})
	}
}

// A numeric power keeps its old route and answer: no incomplete gamma function for a natural exponent.
func TestArcsinNumericPowerKeepsElementaryAnswer(t *testing.T) {
	for _, integrand := range []string{"arcsin(a*x)^2", "x*arcsin(a*x)^3"} {
		answer, err := IntegrateStringWithParams(integrand, "x", []string{"a"})
		if err != nil {
			t.Fatal(err)
		}
		if strings.Contains(answer, "GAMMA(") || strings.HasPrefix(answer, "Undecided") {
			t.Errorf("%s: got %s", integrand, answer)
		}
	}
}
