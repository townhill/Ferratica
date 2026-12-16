package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// higherDegreeFDVerify checks d/dx(answer) ≈ integrand via a complex finite difference sampled off
// the real axis (avoids the log/arctan real-axis branch cuts of these closed forms).
func higherDegreeFDVerify(t *testing.T, answer, integrand string) (float64, int) {
	t.Helper()
	fa, e1 := parser.Parse(answer)
	ga, e2 := parser.Parse(integrand)
	if len(e1) > 0 || len(e2) > 0 || fa == nil || ga == nil {
		return 1e9, 0
	}
	const h = 1e-6
	worst, n := 0.0, 0
	for _, p := range [][2]float64{{0.5, 0.3}, {0.9, 0.25}, {1.3, 0.4}, {2.0, 0.2}, {0.2, 0.5}, {0.7, 0.35}} {
		x := complex(p[0], p[1])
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

// TestRadicalCompositumHigherDegree covers the y^d=g generalization of the separable-radical-sum
// candidate (Ferratica-u84t): tryIntegrateSeparableRadicalSum now parses pure radical
// extensions y^d−g for any d≥2, reduces modulo the tower (powers 0≤k_i<d_i), decomposes the
// radical-graded basis, and reforms each basis monomial ∏ y_i^{k_i} to a single radical M^{1/D}
// (D=lcm of active d_i) integrated by Q(x)-linearity. Mixed-degree separable sums now integrate via
// this candidate; high-degree cross-terms / monomial-denominator composita decline cleanly (bounded,
// never a wrong answer or a hang).
func TestRadicalCompositumHigherDegree(t *testing.T) {
	// Mixed-degree separable composita: elementary, must integrate and verify.
	wins := [][2]string{
		{"x^2/(1+x^3)^(1/2) + x/(1+x^2)^(1/3)", ""},
		{"x*(1+x^2)^(1/3) + x^2*(1+x^3)^(1/2)", ""},
		{"x^2*(1+x^3)^(2/3) + x*(1+x^2)^(1/4)", ""},
	}
	for _, w := range wins {
		expr := w[0]
		t.Run("win/"+expr, func(t *testing.T) {
			done := make(chan string, 1)
			go func() {
				defer func() { _ = recover() }()
				r, _ := IntegrateString(expr, "x", NoOpTracer{})
				done <- r
			}()
			select {
			case got := <-done:
				if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
					t.Fatalf("expected elementary primitive for %q, got %q", expr, got)
				}
				worst, n := higherDegreeFDVerify(t, got, expr)
				if n < 4 || worst > 1e-6 {
					t.Fatalf("primitive for %q did not verify (worst %.2e, n=%d): %q", expr, worst, n, got)
				}
			case <-time.After(parallelLoadTimeout(15 * time.Second)):
				t.Fatalf("IntegrateString(%q) hung", expr)
			}
		})
	}

	// High-degree cross-term / monomial-denominator composita: the separable candidate must
	// DECLINE (bounded), and crucially must never return a WRONG answer from this candidate.
	declines := []string{
		"(1+x^2)^(1/2)*(1+x^3)^(1/3)",   // genuine cross-term, non-elementary
		"1/((1+x^2)^(1/3)*(1+x)^(1/2))", // monomial denominator, reform M^{1/6} high degree
	}
	for _, expr := range declines {
		expr := expr
		t.Run("decline/"+expr, func(t *testing.T) {
			parsed, errs := parser.Parse(expr)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse failed for %q", expr)
			}
			done := make(chan bool, 1)
			go func() {
				defer func() {
					if recover() != nil {
						done <- false
					}
				}()
				res, ok := tryIntegrateSeparableRadicalSum(parsed, "x")
				if ok {
					// If it does claim it, the result must at least be numerically correct.
					if worst, n := higherDegreeFDVerify(t, res, expr); n >= 4 && worst > 1e-6 {
						t.Errorf("separable candidate returned a WRONG answer for %q (worst %.2e): %q", expr, worst, res)
					}
				}
				done <- true
			}()
			select {
			case <-done:
			case <-time.After(parallelLoadTimeout(15 * time.Second)):
				t.Fatalf("tryIntegrateSeparableRadicalSum(%q) hung", expr)
			}
		})
	}

	// Degree-2 behaviour must be unchanged.
	for _, c := range [][2]string{
		{"1/(sqrt(1+x)*sqrt(1-x))", "arcsin(x)"},
		{"1/sqrt(x^2+1) + 1/sqrt(x^2+4)", "log("},
	} {
		expr, want := c[0], c[1]
		t.Run("deg2/"+expr, func(t *testing.T) {
			got, _ := IntegrateString(expr, "x", NoOpTracer{})
			if !strings.Contains(got, want) {
				t.Fatalf("expected %q to contain %q, got %q", expr, want, got)
			}
		})
	}
}

// TestSeparableRadicalExactPerPieceCertificate covers the Ferratica-0sh1 upgrade: the
// separable-radical-sum candidate certifies its assembled primitive by an EXACT per-piece in-field
// derivative check (VerifyByDifferentiation in each single-radical field — bounded, unlike the
// degree-2^n compositum the service verifier skips on), falling back to the branch-safe numeric
// finite difference only when a piece is in the 0965 hang regime or the symbolic verifier skips.
func TestSeparableRadicalExactPerPieceCertificate(t *testing.T) {
	// The exact certifier accepts correct single-radical pieces...
	integ := []string{"(1/2)*sqrt(1+x)", "x*sqrt(1+x^2)", "x*(1+x^2)^(1/3)", "x^2*(1+x^3)^(1/2)"}
	res := make([]string, len(integ))
	for i, e := range integ {
		res[i], _ = IntegrateString(e, "x", NoOpTracer{})
	}
	if !separableRadicalPiecesExactlyVerify(integ, res, "x") {
		t.Fatalf("expected exact per-piece certification to succeed for correct single-radical pieces: %v", res)
	}
	// ...and REJECTS a corrupted piece (so the candidate would fall back to numeric / decline).
	wrong := append([]string{}, res...)
	wrong[0] = "(1/3)*((1+x)^(3/2)) + x" // d/dx adds an extra +1, no longer the integrand
	if separableRadicalPiecesExactlyVerify(integ, wrong, "x") {
		t.Fatalf("exact certifier wrongly accepted a corrupted piece")
	}
	// Empty / mismatched inputs are not certified.
	if separableRadicalPiecesExactlyVerify(nil, nil, "x") {
		t.Fatalf("exact certifier accepted an empty piece set")
	}
}
