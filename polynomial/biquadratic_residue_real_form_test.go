package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/parser"
)

// biquadFDVerify checks d/dx(answer) ≈ integrand at several real abscissae via a branch-safe
// complex finite difference (principal branch). Returns the worst error and points checked.
func biquadFDVerify(t *testing.T, answer, integrand string) (float64, int) {
	t.Helper()
	fa, e1 := parser.Parse(answer)
	ga, e2 := parser.Parse(integrand)
	if len(e1) > 0 || len(e2) > 0 || fa == nil || ga == nil {
		return 1e9, 0
	}
	const h = 1e-6
	worst, n := 0.0, 0
	for _, xr := range []float64{0.3, 0.8, 1.5, -0.4, 2.1, 0.55, -1.3} {
		x := complex(xr, 0)
		fp, o1 := cevalRadicalSum(fa, x+complex(h, 0))
		fm, o2 := cevalRadicalSum(fa, x-complex(h, 0))
		g, o3 := cevalRadicalSum(ga, x)
		if !o1 || !o2 || !o3 {
			continue
		}
		d := (fp - fm) / complex(2*h, 0)
		if e := cmplx.Abs(d - g); e > worst {
			worst = e
		}
		n++
	}
	return worst, n
}

// TestBiquadraticResidueRealForm pins the Phase-5 biquadratic-residue → real-form conversion
// (Ferratica-p7z4 / uukm Phase 5). Real rational integrands whose Rothstein-Trager residue
// polynomial is an irreducible-over-Q biquadratic z^4 + B z^2 + C (B ≠ 0 included) previously
// returned complex splitting-field logs (sqrt(-1), (-1/2304)^(1/4)); they now return a real
// arctan/log form via conjugate pairing (tryFormatBiquadraticResidueRealForm), derivative-verified.
func TestBiquadraticResidueRealForm(t *testing.T) {
	cases := []string{
		"1/(x^4-x^2+1)", // Φ₁₂ — residue z^4 + (1/12)z^2 + 1/144 (B ≠ 0)
		"1/(x^8-x^4+1)", // Φ₂₄ — residue z^4 + const, arg quadratic in z (the p7z4 target)
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			got, err := IntegrateString(expr, "x", NoOpTracer{})
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", expr, err)
			}
			if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected an elementary real form for %q, got %q", expr, got)
			}
			// Must be a REAL form: no imaginary unit (sqrt of a negative constant) and no
			// fourth-root algebraic constants, and not left in Σ root-sum notation.
			if containsNegativeConstantRadical(got) || strings.Contains(got, "^(1/4)") ||
				strings.Contains(got, "Σ") || strings.Contains(got, "RootSum") {
				t.Fatalf("expected a real arctan/log form for %q, got a complex/root-sum form: %q", expr, got)
			}
			worst, n := biquadFDVerify(t, got, expr)
			if n < 4 || worst > 1e-6 {
				t.Fatalf("real form for %q did not verify (worst %.2e, n=%d): %q", expr, worst, n, got)
			}
		})
	}
}

// TestBiquadraticResidueRealFormPreservesControls pins that the conversion does not disturb the
// rational integrals that already produced good real forms (dedicated handlers / reducible-over-Q
// factorization) or trivial cases.
func TestBiquadraticResidueRealFormPreservesControls(t *testing.T) {
	controls := []string{
		"1/(x^4+1)",
		"1/(x^6+1)",
		"x^2/(x^4+1)",
		"-x^2/(x^4+1)",
		"1/(x^2*(1+x^4))",
		"1/(x^2+1)",
		"1/(x^4+x^2+1)",
		"1/(x^3+1)",
		"x/(x^4+1)",
	}
	for _, expr := range controls {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			got, err := IntegrateString(expr, "x", NoOpTracer{})
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", expr, err)
			}
			if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("control %q regressed to empty/non-elementary: %q", expr, got)
			}
			worst, n := biquadFDVerify(t, got, expr)
			if n < 4 || worst > 1e-6 {
				t.Fatalf("control %q did not verify (worst %.2e, n=%d): %q", expr, worst, n, got)
			}
		})
	}
}
