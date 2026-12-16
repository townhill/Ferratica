package polynomial

import (
	"testing"
	"time"
)

// Regression for Ferratica-cm98: display-form canonicalization and RUBI
// equivalence acceptance of mathematically equal but differently-formatted primitives.

func TestCanonicalizeDisplayForm_PowerArtifacts(t *testing.T) {
	cases := []struct {
		in   string
		want string
	}{
		// f^1 -> f
		{"3*x^1", "3*x"},
		{"(1 + 3*x^1)", "1 + 3*x"},
		// nested radical powers (a^(1/q))^p -> a^(p/q)
		{"((1 + x)^(1/2))^3", "(1 + x)^(3/2)"},
		{"((1 + 3*x^1)^(1/2))^5", "(1 + 3*x)^(5/2)"},
		// sqrt(f)^n -> f^(n/2)
		{"sqrt(1 + x)^3", "(1 + x)^(3/2)"},
		// the full item-A artifact: only the power forms are canonicalized (the
		// surrounding multiplicative structure is left exactly as produced).
		{"2/9*(1/5*((1 + 3*x^1)^(1/2))^5 - 1/3*((1 + 3*x^1)^(1/2))^3)",
			"2/9*(1/5*(1 + 3*x)^(5/2) - 1/3*(1 + 3*x)^(3/2))"},
	}
	for _, tc := range cases {
		got := CanonicalizeDisplayForm(tc.in)
		if got != tc.want {
			t.Errorf("CanonicalizeDisplayForm(%q) = %q, want %q", tc.in, got, tc.want)
		}
	}
}

func TestCanonicalizeDisplayForm_LeavesCleanFormsAndSpecialsUnchanged(t *testing.T) {
	// No power artifacts: must be returned unchanged (no trig/branch rewriting).
	unchanged := []string{
		"arcsin(x)",
		"(1 + 3*x)^(5/2)",
		"acot(e^x) - x + (1/2)*log(1 + e^(2*x))",
		"Non-elementary integral",
		"x",
	}
	for _, s := range unchanged {
		if got := CanonicalizeDisplayForm(s); got != s {
			t.Errorf("CanonicalizeDisplayForm(%q) = %q, want unchanged", s, got)
		}
	}
}

func TestNormalizeKeptPatternResult_EulerPowerInDisplay(t *testing.T) {
	cases := []struct {
		in   string
		want string
	}{
		{"exp(e^x)", "exp(exp(x))"},
		{"exp(e^x + 1)", "exp(exp(x) + 1)"},
		{"e^(e^x)", "exp(exp(x))"},
		{"acot(e^x)", "acot(e^x)"},
	}
	for _, tc := range cases {
		if got := normalizeKeptPatternResult(tc.in); got != tc.want {
			t.Fatalf("normalizeKeptPatternResult(%q) = %q, want %q", tc.in, got, tc.want)
		}
	}
}

func TestRubiResultEquivalent(t *testing.T) {
	cases := []struct {
		name      string
		integrand string
		variable  string
		result    string
		expected  string
		want      bool
	}{
		{"exact", "x", "x", "1/2*x^2", "1/2*x^2", true},
		{"display-artifact", "sqrt(1+x)", "x",
			"((1 + x)^(1/2))^3*2/3", "(2/3)*(1 + x)^(3/2)", true},
		{"differ-by-constant", "x", "x", "(1/2)*x^2 + 5", "(1/2)*x^2", true},
		// Genuinely different form differing by an additive constant (log(3*x)=log(x)+log(3)),
		// confirmed equivalent by differentiation.
		{"equivalent-form", "1/x", "x", "log(x)", "log(3*x)", true},
		{"non-elementary-not-equivalent", "e^(x^2)", "x", "Non-elementary integral", "Ei(x)", false},
		{"genuinely-wrong", "x", "x", "x^2", "(1/2)*x^2", false},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got := RubiResultEquivalent(tc.integrand, tc.variable, tc.result, tc.expected)
			if got != tc.want {
				t.Fatalf("RubiResultEquivalent(%q, result=%q, expected=%q) = %v, want %v",
					tc.integrand, tc.result, tc.expected, got, tc.want)
			}
		})
	}
}

func TestRubiResultEquivalent_CharlwoodPrimitiveDoesNotHang(t *testing.T) {
	integrand := "sin(x)/sqrt(1-sin(x)^6)"
	result, err := IntegrateString(integrand, "x", NoOpTracer{})
	if err != nil {
		t.Fatalf("IntegrateString(%q) error: %v", integrand, err)
	}
	expected := "1/2*atanh(1/2*cos(x)*(1+sin(x)^2)*sqrt(3)/sqrt(1-sin(x)^6))/sqrt(3)"

	done := make(chan bool, 1)
	go func() {
		done <- RubiResultEquivalent(integrand, "x", result, expected)
	}()

	select {
	case <-done:
	case <-time.After(parallelLoadTimeout(2 * time.Second)):
		t.Fatalf("RubiResultEquivalent hung on Charlwood inverse-hyperbolic radical primitive: %s", result)
	}
}

func TestRubiResultEquivalent_ExpPolyTrigSymbolicRateDoesNotHang(t *testing.T) {
	integrand := "d^x*x^3*sin(x)"
	result, err := IntegrateString(integrand, "x", NoOpTracer{})
	if err != nil {
		t.Fatalf("IntegrateString(%q) error: %v", integrand, err)
	}
	expected := "-24*d^x*cos(x)*log(d)/(1+log(d)^2)^4+24*d^x*cos(x)*log(d)^3/(1+log(d)^2)^4+6*d^x*x*cos(x)/(1+log(d)^2)^3-18*d^x*x*cos(x)*log(d)^2/(1+log(d)^2)^3+6*d^x*x^2*cos(x)*log(d)/(1+log(d)^2)^2-d^x*x^3*cos(x)/(1+log(d)^2)-6*d^x*sin(x)/(1+log(d)^2)^4+36*d^x*log(d)^2*sin(x)/(1+log(d)^2)^4-6*d^x*log(d)^4*sin(x)/(1+log(d)^2)^4-18*d^x*x*log(d)*sin(x)/(1+log(d)^2)^3+6*d^x*x*log(d)^3*sin(x)/(1+log(d)^2)^3+3*d^x*x^2*sin(x)/(1+log(d)^2)^2-3*d^x*x^2*log(d)^2*sin(x)/(1+log(d)^2)^2+d^x*x^3*log(d)*sin(x)/(1+log(d)^2)"

	done := make(chan bool, 1)
	go func() {
		done <- RubiResultEquivalent(integrand, "x", result, expected)
	}()

	select {
	case ok := <-done:
		if !ok {
			t.Fatalf("RubiResultEquivalent rejected theorem-backed exp-polynomial-trig primitive: %s", result)
		}
	case <-time.After(parallelLoadTimeout(2 * time.Second)):
		t.Fatalf("RubiResultEquivalent hung on symbolic-rate exp-polynomial-trig primitive: %s", result)
	}
}
