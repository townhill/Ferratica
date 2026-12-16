package polynomial

import (
	"testing"
	"time"
)

// Regression for the RUBI Timofeev parametric hang on ∫cos(1/3*x)^3/sqrt(e^x) dx.
//
// A fractional power of an exponential built an ALGEBRAIC extension layered over the
// exponential generator (y^2 = e^x). Integrands in that tower blow up: the integral hung for
// >10 minutes, while the mathematically identical ∫cos(1/3*x)^3/e^(x/2) dx — the same value,
// only with the exponent folded — integrated in under a second. foldExponentialRationalPowers
// normalizes sqrt(b^u) and (b^u)^(p/q) to b^(u*p/q) at the service entry so both spellings
// take the working route by construction.
func TestFoldExponentialRationalPower(t *testing.T) {
	// Integrands that hung before the fold. Each must now integrate promptly to a numerically
	// verified elementary primitive. cos powers >= 2 are the shapes that hung; power 1 already
	// worked and is kept as a control.
	hung := []string{
		"cos(1/3*x)^3/sqrt(e^x)",
		"cos(1/3*x)^2/sqrt(e^x)",
		"cos(x)^3/sqrt(e^x)",
		"cos(1/2*x)^3/sqrt(e^x)",
		"cos(1/3*x)/sqrt(e^x)",
	}
	for _, integrand := range hung {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			got := integrateWithin(t, integrand, 60*time.Second)
			if isNonElementaryOutputString(got) {
				t.Fatalf("%s: expected an elementary primitive, got %q", integrand, got)
			}
			if !verifyAntiderivativeNumeric(integrand, got, "x", nil) {
				t.Fatalf("%s: primitive failed the numeric derivative check: %.200s", integrand, got)
			}
		})
	}
}

// TestFoldExponentialRationalPower_Scope pins WHICH shapes fold. The fold is only valid for a
// provably positive base, and must never swallow a genuine algebraic extension.
func TestFoldExponentialRationalPower_Scope(t *testing.T) {
	cases := []struct {
		expr       string
		wantFolded bool
		why        string
	}{
		{"sqrt(e^x)", true, "Euler's number is positive"},
		{"(e^x)^(1/3)", true, "positive base, fractional exponent"},
		{"sqrt(exp(2*x))", true, "exp(...) spelling"},
		{"sqrt(2^x)", true, "positive numeric base"},
		{"sqrt(a^x)", false, "symbolic base of unknown sign must not pick a branch"},
		{"sqrt(x)", false, "genuine algebraic extension, base is the variable"},
		{"(1+x^2)^(1/3)", false, "genuine algebraic extension"},
		{"(e^x)^2", false, "integer exponent builds no radical; leave to the power machinery"},
		{"sqrt(e^2)", false, "exponent free of the integration variable"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			got, changed := foldExponentialRationalPowers(tc.expr, "x")
			if changed != tc.wantFolded {
				t.Fatalf("%s: folded=%v want %v (%s); result %q", tc.expr, changed, tc.wantFolded, tc.why, got)
			}
			if !changed && got != tc.expr {
				t.Fatalf("%s: unchanged case must return the input verbatim, got %q", tc.expr, got)
			}
		})
	}
}

// TestFoldExponentialRationalPower_ValuePreserved checks the folded spelling denotes the same
// function as the original at sample points — the identity (b^u)^r = b^(u*r) for b > 0.
func TestFoldExponentialRationalPower_ValuePreserved(t *testing.T) {
	for _, expr := range []string{"sqrt(e^x)", "(e^x)^(1/3)", "sqrt(2^x)", "sqrt(exp(2*x))"} {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			folded, changed := foldExponentialRationalPowers(expr, "x")
			if !changed {
				t.Fatalf("%s: expected a fold", expr)
			}
			orig, errO := parseStandaloneExpr(expr)
			fld, errF := parseStandaloneExpr(folded)
			if errO != nil || errF != nil || orig == nil || fld == nil {
				t.Fatalf("parse: %v / %v", errO, errF)
			}
			for _, x := range []float64{0.3, 1.1, 2.7} {
				b := map[string]float64{"x": x}
				ov, e1 := evalNumericExprFloat64(orig, b)
				fv, e2 := evalNumericExprFloat64(fld, b)
				if e1 != nil || e2 != nil {
					continue
				}
				if diff := ov - fv; diff > 1e-9 || diff < -1e-9 {
					t.Fatalf("%s at x=%v: original %v != folded %v (%s)", expr, x, ov, fv, folded)
				}
			}
		})
	}
}

// TestHyperbolicPolynomialExpFallback pins the exact-core fallback that expands a hyperbolic
// POLYNOMIAL to exponentials. The field-level hyperbolic rewrite declines these two with
// "only supported with no existing extensions" and "mixed arguments in trig functions not
// supported"; both restrictions belong to that rewrite, not to the mathematics.
func TestHyperbolicPolynomialExpFallback(t *testing.T) {
	for _, integrand := range []string{
		"cosh(x)*cosh(2*x)*cosh(3*x)",     // multiple hyperbolic extensions
		"cosh(3/2*x)*sinh(x)*sinh(5/2*x)", // mixed (rational-frequency) arguments
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			got := integrateWithin(t, integrand, 60*time.Second)
			if isNonElementaryOutputString(got) || got == "" {
				t.Fatalf("%s: expected an elementary primitive, got %q", integrand, got)
			}
			if !verifyAntiderivativeNumeric(integrand, got, "x", nil) {
				t.Fatalf("%s: primitive failed the numeric derivative check: %.200s", integrand, got)
			}
		})
	}
}

// TestHyperbolicPolynomialGateScope pins WHICH shapes the fallback accepts. Quotient and
// radical hyperbolic integrands must stay out: expanding them yields exponential rational
// functions whose reduction grinds, and admitting them turned fast, clean core errors into
// hangs (measured on all four below).
func TestHyperbolicPolynomialGateScope(t *testing.T) {
	cases := []struct {
		expr string
		want bool
	}{
		{"cosh(x)*cosh(2*x)*cosh(3*x)", true},
		{"cosh(3/2*x)*sinh(x)*sinh(5/2*x)", true},
		{"sinh(x)^2 - cosh(x)", true},
		{"tanh(x)^5/sech(x)^4", false},
		{"(cosh(x)^3-sinh(x)^3)/(cosh(x)^3+sinh(x)^3)", false},
		{"sinh(x)^2*sinh(2*x)/(1-sinh(x)^2)^(3/2)", false},
		{"cosh(x)/sqrt(cosh(2*x))", false},
		{"sin(x)*cos(x)", false}, // no hyperbolic call at all
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			parsed, err := parseStandaloneExpr(tc.expr)
			if err != nil || parsed == nil {
				t.Fatalf("parse: %v", err)
			}
			if got := isHyperbolicPolynomial(parsed); got != tc.want {
				t.Fatalf("%s: isHyperbolicPolynomial=%v want %v", tc.expr, got, tc.want)
			}
		})
	}
}
