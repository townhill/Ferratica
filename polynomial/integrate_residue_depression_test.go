package polynomial

import (
	"strings"
	"testing"
)

// Regression for the TestSqrtTanPlusTan family root cause: a Rothstein–Trager residue polynomial
// with a nonzero rational root-mean (residues like {1/2 + w_k}) defeated the biquadratic
// conjugate-pair real form, and the formatter expanded the quartic roots by radicals — yielding
// sqrt/cbrt of negative constants (a non-real, numerically unverifiable "primitive").
//
// The general fix is residue-polynomial depression (tryFormatDepressedResidueRealForm):
// Σ_{R(z)=0} z·log S = r·log(Res_z(R,S)) + Σ_{R̃(w)=0} w·log(S(w+r,·)), with the depressed part
// converted by the (self-verifying) biquadratic real-form handler and the assembled result
// re-verified numerically. A soundness gate additionally keeps complex conjugate root pairs in
// exact Σ-notation instead of expanding them into non-real radicals.

func assertRealVerifiedPrimitive(t *testing.T, integrand, variable string) string {
	t.Helper()
	r, err := IntegrateString(integrand, variable, nil)
	if err != nil {
		t.Fatalf("%q: %v", integrand, err)
	}
	if strings.TrimSpace(r) == "" || IsNoElementaryAnswerOutput(r) {
		t.Fatalf("%q: expected an elementary primitive, got %q", integrand, r)
	}
	if strings.Contains(r, "sqrt(-") || strings.Contains(r, "sqrt((-") {
		t.Fatalf("%q: primitive contains sqrt of a negative constant (non-real): %s", integrand, r)
	}
	if !verifyAntiderivativeNumeric(integrand, r, variable, nil) {
		t.Fatalf("%q: result failed numeric derivative check: %s", integrand, r)
	}
	return r
}

// TestResidueDepression_ShiftedQuarticFamily: mixed numerators over 1+t^4 shift every residue by
// a rational mean; each must produce a real, verified closed form (arctan/log with sqrt(2)),
// never complex radicals.
func TestResidueDepression_ShiftedQuarticFamily(t *testing.T) {
	for _, c := range []string{
		"(2*t^2+2*t^3)/(1+t^4)", // the rationalized sqrt(tan)+tan integrand
		"(t^2+t^3)/(1+t^4)",     // same family, different scale
		"(2*x^2+2*x^3)/(1+x^4)", // variable independence (formatter gate was once x-only)
		"(4*t^2+6*t^3)/(1+t^4)", // asymmetric mix
	} {
		c := c
		v := "t"
		if strings.Contains(c, "x^4") {
			v = "x"
		}
		t.Run(c, func(t *testing.T) {
			r := assertRealVerifiedPrimitive(t, c, v)
			if !strings.Contains(r, "sqrt(2)") {
				t.Fatalf("expected a real sqrt(2) closed form, got: %s", r)
			}
		})
	}
}

// TestResidueDepression_SqrtTanPlusTan is the original reported case at the polynomial level:
// the combined integrand must produce the real form with both the tan-part log and the
// sqrt(2)-family terms, and must differentiate back numerically.
func TestResidueDepression_SqrtTanPlusTan(t *testing.T) {
	r := assertRealVerifiedPrimitive(t, "sqrt(tan(x)) + tan(x)", "x")
	normalized := strings.ReplaceAll(r, " ", "")
	if !strings.Contains(normalized, "log(tan(x)^2+1)") &&
		!strings.Contains(normalized, "log(1+tan(x)^2)") &&
		!strings.Contains(normalized, "log(1+sqrt(tan(x))^4)") &&
		!strings.Contains(normalized, "log(sqrt(tan(x))^4+1)") {
		t.Fatalf("missing tan-part log term: %s", r)
	}
	if !strings.Contains(r, "sqrt(2)") {
		t.Fatalf("missing sqrt(2)-family terms: %s", r)
	}
}

// TestResidueDepression_PureBiquadraticUnchanged guards the neighbouring path: residue polynomials
// that are already trace-free (pure even quartics) keep their real closed forms.
func TestResidueDepression_PureBiquadraticUnchanged(t *testing.T) {
	for _, c := range []string{
		"2*t^2/(1+t^4)",
		"1/(x^4-x^2+1)",
	} {
		c := c
		v := "t"
		if strings.Contains(c, "x^4") {
			v = "x"
		}
		t.Run(c, func(t *testing.T) { assertRealVerifiedPrimitive(t, c, v) })
	}
}

// TestResidueDepression_DeclinesNonBiquadraticShift guards the decline path: when the depressed
// residue polynomial is NOT biquadratic (e.g. Φ₁₀-type residues with two conjugate pairs of
// different moduli), the depression handler must decline cleanly and leave the historical
// formatting path untouched — the integration still terminates with a non-empty result.
// (Converting those remaining complex expansions to certified real forms is Phase 7 work; the
// expansion is load-bearing for routes that verify the formatted string, so it is not gated.)
func TestResidueDepression_DeclinesNonBiquadraticShift(t *testing.T) {
	for _, c := range []string{
		"sqrt(x)/(x^5-1)",   // Φ₁₀ residues: rational mean but non-biquadratic after the shift
		"(t^3+2)/(t^4+t+1)", // generic quartic denominator
	} {
		c := c
		v := "t"
		if strings.Contains(c, "sqrt(x)") {
			v = "x"
		}
		t.Run(c, func(t *testing.T) {
			r, err := IntegrateString(c, v, nil)
			if err != nil {
				t.Fatalf("%q: %v", c, err)
			}
			if strings.TrimSpace(r) == "" {
				t.Fatalf("%q: expected a non-empty result", c)
			}
		})
	}
}
