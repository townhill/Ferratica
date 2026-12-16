package polynomial

import (
	"crypto/sha256"
	"fmt"
	"os"
	"strings"
	"testing"
	"time"
)

func TestMixedResidueCubicLogarithmicIntegrals(t *testing.T) {
	const integrand = "(1-x^3)^(1/3)/(1-x+x^2)"
	got := integrateOrTimeout(t, integrand, "x", 2*time.Minute)
	if strings.TrimSpace(got) == "" {
		t.Fatal("empty antiderivative")
	}
	if IsNoElementaryAnswerOutput(got) {
		t.Fatalf("elementary mixed-residue integral declined: %s", got)
	}
	sum := fmt.Sprintf("%x", sha256.Sum256([]byte(got)))
	if strings.TrimSpace(os.Getenv("BL_REDUCED_GENERATOR")) == "1" {
		if n := strings.Count(got, "Σ"); n != 4 {
			t.Fatalf("reduced generator emitted %d Sigma terms, want 4", n)
		}
		if strings.Contains(got, "omega") {
			t.Fatalf("reduced generator reintroduced omega notation: %s", got)
		}
		// This pins the actual pre-optimization IntegrateString output at b152ac5. The
		// handover's 2,060-character measurement was not the raw returned string.
		if len(got) != 2027 || sum != "f8757e65481775fd2958438d7b9c7bda848d53d6efc2b03ed7eec0ce9c00ef5e" {
			t.Fatalf("reduced generator output changed: chars=%d sha256=%s", len(got), sum)
		}
		return
	}
	// Updated when the mixed finite/infinity residue split landed (Ferratica-hoqq).
	//
	// This integrand has residues at the finite poles AND at the three places over x = infinity,
	// and it used to be answered by the residue-lattice pipeline, which emitted three degree-6
	// RootSum blocks. Splitting Trager's §5.3 divisors into a finite half and an infinity half --
	// legitimate here because each side's residues sum to zero -- replaces those three blocks with
	// the single block Σ_{z³=1}, and the answer went 20119 -> 15081 characters and ~20s -> ~13s.
	//
	// The new answer is not merely shorter, it is the one that can be CHECKED. Re-parsed and
	// differentiated by the complex-AD harness it agrees with the integrand to ~1e-14 across
	// eight complex sample points, while the previous answer only reached ~1e-6 -- consistent with
	// float64 root-finding on three degree-6 polynomials whose coefficients span nine orders of
	// magnitude (down to 283/918330048), not with a defect in it. That check lives in
	// algebraic/mixed_finite_infinity_residue_regression_test.go, which is where the harness is;
	// the pin here only says the output has not drifted, never that it is right, so the two tests
	// are complementary and neither replaces the other.
	//
	// Updated again by the order-l divisor sum (Ferratica-8nqp): residue divisors with
	// several places, some over nonlinear primes, are now realized at order l over each orbit's
	// own field, and the answer drops from 15081 to 2667 characters. Measured on the new string
	// with the complex-AD harness above: max relative error 5.7e-13 over its seven samples.
	if len(got) != 2667 || sum != "8c51e232e7a17830967aa75ed9c0e49bb3d1e16dc36eed890c0830686771d005" {
		t.Fatalf("default generator output changed: chars=%d sha256=%s", len(got), sum)
	}
}
