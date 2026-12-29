package polynomial

// Regression for Ferratica-nt4u: the numeric verification oracle could not evaluate
// Cl_2, so every Clausen primitive ABSTAINED and fell back to the symbolic verdict. That
// masked a real defect: matchAffineSlope did not treat a DIVISION argument (x/2) as affine,
// so the half-angle cos rewrite (cos(u) -> sin(pi/2-u)) missed its 1/slope Jacobian and
// log(cos(x/2)) shipped a Clausen primitive wrong by a factor of 2 — unverifiable, hence
// unnoticed. With Cl_2 evaluable the oracle refutes it, and with the slope fix the correct
// primitive is produced and verifies.

import (
	"math"
	"strings"
	"testing"
)

func TestClausen2NumericAnchors(t *testing.T) {
	anchors := []struct {
		name      string
		arg, want float64
	}{
		{"Cl_2(pi/2) = Catalan", math.Pi / 2, 0.9159655941772190},
		{"Cl_2(pi/3) = Gieseking (max)", math.Pi / 3, 1.0149416064096536},
		{"Cl_2(2pi/3) = (2/3)Gieseking", 2 * math.Pi / 3, 2.0 / 3.0 * 1.0149416064096536},
		{"Cl_2(pi) = 0", math.Pi, 0},
		{"Cl_2(0) = 0", 0, 0},
		{"odd: Cl_2(-pi/3)", -math.Pi / 3, -1.0149416064096536},
		{"2pi-periodic", 2*math.Pi + math.Pi/3, 1.0149416064096536},
	}
	for _, a := range anchors {
		if got := clausen2(a.arg); math.Abs(got-a.want) > 1e-12 {
			t.Errorf("%s: got %.16f want %.16f", a.name, got, a.want)
		}
	}
	// cross-check against the defining Fourier series Sum sin(n*theta)/n^2
	for _, th := range []float64{0.3, 1.0, 2.0, 2.9, 4.0, 5.5, -1.7} {
		ref := 0.0
		for n := 2000000; n >= 1; n-- {
			ref += math.Sin(float64(n)*th) / float64(n*n)
		}
		if got := clausen2(th); math.Abs(got-ref) > 1e-6 {
			t.Errorf("Fourier mismatch at %.2f: got %.10f series %.10f", th, got, ref)
		}
	}
}

// TestClausenScaledArgumentPrimitivesVerify pins the corrected half-angle scaling: each of
// these must integrate to a primitive that verifies against its ORIGINAL integrand and is right
// on the real line. Since Ferratica-lowhx none of them is a Cl_2 form: the Clausen forms
// of the sign-changing ones are wrong wherever the log's argument is negative, and the
// exponential-polylogarithm route answers all seven, certified.
func TestClausenScaledArgumentPrimitivesVerify(t *testing.T) {
	for _, expr := range []string{
		"log(cos(x/2))", // the factor-2 defect
		"log(sin(x/2))",
		"log(1+cos(x))", // half-angle via 1+cos u = 2cos^2(u/2)
		"log(1-cos(x))", // nt4u's reported case
		"log(cos(x))",   // unscaled baselines must be unchanged
		"log(sin(x))",
		"log(sin(3*x))",
	} {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			got, err := IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("integration error: %v", err)
			}
			if strings.Contains(got, "Cl_2") || !strings.Contains(got, "polylog") {
				t.Fatalf("expected a polylog primitive for %q, got %q", expr, got)
			}
			if bad, _ := lowhxRealLineMismatches(t, expr, got, []float64{-5.5, -2.3, -0.6, 0.4, 1.3, 2.3, 4.7, 6.1}); len(bad) > 0 {
				t.Fatalf("primitive for %q wrong on the real line: %v (result %q)", expr, bad, got)
			}
			if ver := VerifyByDifferentiation(expr, got, "x"); ver == nil || !ver.Valid {
				det := "<nil>"
				if ver != nil {
					det = ver.Details
				}
				t.Fatalf("Clausen primitive for %q failed verification: %s (result %q)", expr, det, got)
			}
		})
	}
}
