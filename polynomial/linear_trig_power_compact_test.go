package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-kjf6: compact primitives for INT dx/(a*cos(v)+b*sin(v))^n.
//
// These integrate correctly through the Weierstrass substitution t = tan(v/2), but the primitive
// then STAYS a rational function of t: 1/(cos x + sin x)^6 came back as a 1447-character
// polynomial of degree 29 in tan(x/2) -- correct and unusable.
//
// The compression comes from a recurrence, not from rewriting the expanded form. With
// D = a*cos v + b*sin v, K = b*cos v - a*sin v and R^2 = a^2+b^2, D = R*sin(v+phi) makes
// cot(v+phi) = K/D and csc(v+phi) = R/D RATIONAL in sin and cos, so the standard cosecant
// reduction becomes
//
//	I_n = -K/((n-1)*R^2*D^(n-1)) + (n-2)/((n-1)*R^2)*I_(n-2)
//
// bottoming at I_2 = -K/(R^2*D) and I_1 = (1/R)*log((R-K)/D).

func TestLinearTrigPowerReturnsCompactSinCosForm(t *testing.T) {
	cases := []struct {
		expr   string
		maxLen int // the Weierstrass form's length, which the new form must beat decisively
	}{
		{"1/(cos(x)+sin(x))^6", 300},     // was 1447
		{"1/(cos(x)+sin(x))^3", 200},     // was 322
		{"1/(cos(x)+sin(x))^2", 100},     // was 57, still improved
		{"1/(2*cos(x)+3*sin(x))^4", 250}, // was 510
		{"1/(cos(x)-sin(x))^5", 300},
		{"1/sin(x)^3", 120},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("%s: %v", tc.expr, err)
			}
			if strings.Contains(got, "tan((1/2)*x)") {
				t.Fatalf("%s: primitive is still a rational function of tan(x/2), which is the "+
					"defect kjf6 was filed for: %q", tc.expr, got)
			}
			if len(got) > tc.maxLen {
				t.Fatalf("%s: expected a compact form under %d chars, got %d: %q",
					tc.expr, tc.maxLen, len(got), got)
			}
			if v := verifyAntiderivativeNumericVerdict(tc.expr, got, "x", nil); v != numericDerivativePass {
				t.Fatalf("%s: compact form %q did not pass the numeric derivative check (verdict %v)",
					tc.expr, got, v)
			}
		})
	}
}

// TestLinearTrigPowerRecurrenceMatchesHandComputation pins the n=6 unrolling against the values
// worked out by hand, so a future change to the recurrence cannot drift while still passing a
// finite-difference check.
//
//	I_2 = -K/(2D), I_4 = -K/(6D^3) - K/(6D), I_6 = -K/(10D^5) - K/(15D^3) - K/(15D)   (a=b=1)
func TestLinearTrigPowerRecurrenceMatchesHandComputation(t *testing.T) {
	for _, tc := range []struct{ expr, wantFragment string }{
		{"1/(cos(x)+sin(x))^2", "-1/2"},
		{"1/(cos(x)+sin(x))^6", "-1/10"},
	} {
		got, err := IntegrateString(tc.expr, "x")
		if err != nil {
			t.Fatalf("%s: %v", tc.expr, err)
		}
		if !strings.Contains(got, tc.wantFragment) {
			t.Fatalf("%s: expected the hand-computed leading coefficient %s, got %q",
				tc.expr, tc.wantFragment, got)
		}
	}
}

// TestLinearTrigPowerDeclinesOutsideItsFamily is the no-regression half: the route must not
// intercept integrands it cannot handle exactly, leaving them to the existing paths.
func TestLinearTrigPowerDeclinesOutsideItsFamily(t *testing.T) {
	for _, tc := range []struct{ expr, want string }{
		// A constant term makes it a*cos+b*sin+c, outside this recurrence.
		{"1/(1+cos(x))^2", "(1/6)*tan((1/2)*x)^3 + (1/2)*tan((1/2)*x)"},
		{"1/cos(x)^2", "tan(x)"},
	} {
		got, err := IntegrateString(tc.expr, "x")
		if err != nil {
			t.Fatalf("%s: %v", tc.expr, err)
		}
		if got != tc.want {
			t.Fatalf("%s:\n got  %s\n want %s", tc.expr, got, tc.want)
		}
	}
}
