package algebraic_test

// Public acceptance tests for the split-normal-fibre log part (split_fibre_log_part.go,
// Ferratica-qoixu): mixed towers where the algebraic core's base variable is a logarithm
// over a lower field with a non-trivial derivation. Every integrand below is
// (x·D(y²) − 2y²)/(y·(y² − x²)) for some y² = x² + s with s free of y, whose primitive is
// log((y − x)/(y + x)):
//
//	D log((y−x)/(y+x)) = (2x·Dy − 2y)/(y² − x²) = (x·D(y²) − 2y²)/(y·(y² − x²)).
//
// The checks read the PRINTED answer back and differentiate it numerically (a verifier that shares
// no code with the integrator), and require the service to report the answer as verified.

import (
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// splitFibreSamples stay on x > 1, where log(x) > 0 and every radicand below is positive, so the
// principal branches agree with the real primitive.
var splitFibreSamples = []float64{1.3, 1.7, 2.2, 2.9, 3.6, 4.8, 6.1, 7.5}

func TestSplitFibreLogPartPublicAnswers(t *testing.T) {
	cases := []struct {
		name      string
		integrand string
	}{
		{"y^2=x^2+log x", "(1-2*log(x))/(log(x)*sqrt(x^2+log(x)))"},
		{"y^2=x^2+1+log x", "(-1-2*log(x))/((1+log(x))*sqrt(1+x^2+log(x)))"},
		{"y^2=x^2+1+log log x", "((1/log(x))-2-2*log(log(x)))/((1+log(log(x)))*sqrt(1+x^2+log(log(x))))"},
		// Variations: a rational multiple of the same differential, and a shifted radicand.
		{"3/2 times y^2=x^2+log x", "(3-6*log(x))/(2*log(x)*sqrt(x^2+log(x)))"},
		{"y^2=x^2+2+log x", "(-3-2*log(x))/((2+log(x))*sqrt(2+x^2+log(x)))"},
		// The uncombined dlog sum, answered before this route existed; it must keep its answer.
		{"uncombined dlog sum", "((x+1/(2*x))/sqrt(x^2+log(x)) - 1)/(sqrt(x^2+log(x))-x) - ((x+1/(2*x))/sqrt(x^2+log(x)) + 1)/(sqrt(x^2+log(x))+x)"},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			out, err := polynomial.IntegrateExpr(c.integrand, "x", nil)
			if err != nil {
				t.Fatalf("integration failed: %v", err)
			}
			if out == nil {
				t.Fatalf("nil outcome")
			}
			rendered := out.Formatted
			lower := strings.ToLower(rendered)
			if out.Status != polynomial.IntegrationStatusSuccess || strings.Contains(lower, "undecided") ||
				strings.Contains(lower, "non-elementary") || strings.TrimSpace(rendered) == "" {
				t.Fatalf("expected a verified elementary answer: status=%s semantics=%s formatted=%s",
					out.Status, out.Semantics, rendered)
			}
			checkRenderedPrimitive(t, c.integrand, rendered)
			t.Logf("status=%s semantics=%s: %s", out.Status, out.Semantics, rendered)
		})
	}
}

// TestSplitFibreLogPartNegativeControls perturbs the numerator so the residues at t = 0 are still
// constants (±2, ±1) but the old logarithm no longer integrates the remainder. The split-fibre route
// must not answer them with log((y−x)/(y+x)). They are NOT elementary, and the logarithmic mixed case
// (Bronstein 1990, Prop 2.13; mixed_log_part.go) proves it. Each is f = c·D(log W) + c'/y, with
// W = (y−x)/(y+x) and div(W) = p₊ − p₋ (the two places over the residue's θ), so the residue
// divisor is principal and Prop 2.13 leaves (E₃) for c'/y:
//
//	(2−2θ)/(θ·y),          y² = θ + x²:     2·D(log W) + 2/y;
//	(1−3θ)/(θ·y),          y² = θ + x²:     D(log W) − 1/y;
//	(2+θ)/((1+θ)·y),       y² = θ + 1 + x²: D(log W) + 3/y.
//
// (E₃) for c'/y asks D(B·y) = c'/y, i.e. y²·B' + B·(1+2x²)/(2x) = c' with B ∈ k(θ), k = Q(x),
// D(θ) = 1/x. The coefficient (1+2x²)/(2x·y²) has residue 1/2 at y² = 0, so B has no pole there
// (an order-m pole would need −m + 1/2 = 0), nor anywhere else; B = Σ b_i θ^i with b_m ∈ Q, and the
// θ^m coefficient, m ≥ 1, needs b_{m−1}' = −b_m·((2m+1)/(2x) + x), whose integral involves log(x) ∉ k,
// so b_m = 0; m = 0 needs b_0·(1+2x²)/(2x) = c' with b_0 constant. So there is no solution, and the
// mixed case's proof is the expected verdict. An answer, if any route ever finds one, must still
// differentiate back to THIS integrand.
func TestSplitFibreLogPartNegativeControls(t *testing.T) {
	for _, integrand := range []string{
		"(2-2*log(x))/(log(x)*sqrt(x^2+log(x)))",
		"(1-3*log(x))/(log(x)*sqrt(x^2+log(x)))",
		"(2+log(x))/((1+log(x))*sqrt(1+x^2+log(x)))",
	} {
		t.Run(integrand, func(t *testing.T) {
			out, err := polynomial.IntegrateExpr(integrand, "x", nil)
			if err != nil {
				t.Fatalf("integration failed: %v", err)
			}
			if out == nil {
				t.Fatalf("nil outcome")
			}
			if out.Status == polynomial.IntegrationStatusSuccess {
				checkRenderedPrimitive(t, integrand, out.Formatted)
				t.Fatalf("a non-elementary integrand got an answer that differentiates back: %s", out.Formatted)
			}
			if out.Status != polynomial.IntegrationStatusNonElementary ||
				out.Semantics != polynomial.IntegrationSemanticProvedNonElementary {
				t.Fatalf("want the proved verdict, got status=%s semantics=%s %s", out.Status, out.Semantics, out.Formatted)
			}
			reason := ""
			if out.Certificate != nil {
				reason = out.Certificate.Reason
			}
			for _, want := range []string{"logarithmic mixed case", "algebraic part", "has order 1", "(S_log2)"} {
				if !strings.Contains(reason, want) {
					t.Fatalf("the proof is not the mixed case's log part then (E₃): reason %q lacks %q", reason, want)
				}
			}
		})
	}
}

func checkRenderedPrimitive(t *testing.T, integrand, rendered string) {
	t.Helper()
	checkRenderedPrimitiveAt(t, integrand, rendered, splitFibreSamples)
}

// checkRenderedPrimitiveAt is checkRenderedPrimitive at the given real points, for an answer that
// float64 cannot evaluate at the default ones.
func checkRenderedPrimitiveAt(t *testing.T, integrand, rendered string, samples []float64) {
	t.Helper()
	checked := 0
	for _, xv := range samples {
		x := complex(xv, 0)
		got, e1 := derivativeOfRendered(rendered, x)
		if e1 != nil {
			t.Fatalf("differentiating the printed answer at x=%v: %v\nrendered: %s", xv, e1, rendered)
		}
		want, e2 := evalIntegrandComplex(integrand, x)
		if e2 != nil {
			t.Fatalf("evaluating the integrand at x=%v: %v", xv, e2)
		}
		if cmplx.IsNaN(got) || cmplx.IsInf(got) || cmplx.IsNaN(want) || cmplx.IsInf(want) {
			continue
		}
		if d := cmplx.Abs(got - want); d > 1e-7*(1+cmplx.Abs(want)) {
			t.Fatalf("the printed answer does not differentiate to the integrand at x=%v: |d| = %.3e\nrendered: %s",
				xv, d, rendered)
		}
		checked++
	}
	if checked < 6 {
		t.Fatalf("only %d usable samples\nrendered: %s", checked, rendered)
	}
}
