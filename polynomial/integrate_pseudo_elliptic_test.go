package polynomial

import (
	"math/big"
	"strings"
	"testing"
	"time"
)

// The mandatory gate runs eight CPU-heavy shards concurrently. Keep a strict
// never-hang bound while allowing the exact Pell/non-torsion decision the same
// CPU budget it receives in an isolated test process.
const pseudoEllipticCaseTimeout = 30 * time.Second

// integrateWithin runs IntegrateString in a goroutine and fails if it does not
// terminate within d (the never-hang assertion).
func integrateWithin(t *testing.T, expr string, d time.Duration) string {
	t.Helper()
	done := make(chan string, 1)
	go func() {
		r, _ := IntegrateString(expr, "x", NoOpTracer{})
		done <- r
	}()
	eff := parallelLoadTimeout(d)
	select {
	case r := <-done:
		return r
	case <-time.After(eff):
		t.Fatalf("%s: did not terminate within %s (hang)", expr, eff)
		return ""
	}
}

// TestPseudoElliptic_QuarticLog is the regression for the reported failure
// ∫ x/√(-71-96x+10x²+x⁴) dx, plus the surrounding family. These are genus-1
// (quartic radical) pseudo-elliptic integrals that are elementary and equal
// κ·log(A + B√g); they are solved via the polynomial Pell / continued-fraction
// method (tryIntegratePseudoEllipticLog). The companion non-torsion case must
// decline cleanly without hanging and without fabricating an unverified log.
func TestPseudoElliptic_QuarticLog(t *testing.T) {
	// Elementary: must return a result that differentiates back to the integrand.
	elementary := []string{
		"x/sqrt(-71-96*x+10*x^2+x^4)", // the reported bug
		"x/sqrt(x^4+3*x^2+1)",         // another genuine genus-1 quartic logarithm
		"x/sqrt(x^4+1)",               // classic pseudo-elliptic
		"x/sqrt(x^4-1)",
		"x/sqrt(x^4+5)",
	}
	for _, expr := range elementary {
		expr := expr
		t.Run("elem/"+expr, func(t *testing.T) {
			res := integrateWithin(t, expr, pseudoEllipticCaseTimeout)
			if res == "" || IsNoElementaryAnswerOutput(res) {
				t.Fatalf("%s: expected elementary closed form, got %q", expr, res)
			}
			if v := VerifyByDifferentiation(expr, res, "x"); v == nil || !v.Valid {
				t.Fatalf("%s -> %q: verification failed: %#v", expr, res, v)
			}
		})
	}

	// The reported integrand must specifically yield the κ·log(A + B·√g) form.
	t.Run("bug/log-structure", func(t *testing.T) {
		res := integrateWithin(t, "x/sqrt(-71-96*x+10*x^2+x^4)", pseudoEllipticCaseTimeout)
		if !strings.Contains(res, "log(") || !strings.Contains(res, "sqrt(") {
			t.Fatalf("expected a log(... + ...*sqrt(...)) form, got %q", res)
		}
	})

	// Non-torsion quartic: the continued fraction is aperiodic, so there is no
	// single-logarithm closed form. The Pell route must decline (it returns
	// "Non-elementary integral"); critically it must terminate quickly and never
	// emit an UNVERIFIED log(...sqrt...) answer.
	t.Run("decline/x/sqrt(x^4+x+1)", func(t *testing.T) {
		res := integrateWithin(t, "x/sqrt(x^4+x+1)", pseudoEllipticCaseTimeout)
		if strings.Contains(res, "log(") && strings.Contains(res, "sqrt(") {
			if v := VerifyByDifferentiation("x/sqrt(x^4+x+1)", res, "x"); v == nil || !v.Valid {
				t.Fatalf("fabricated unverified pseudo-elliptic log: %q", res)
			}
		}
	})
}

// TestPseudoElliptic_PellFundamental pins the core math: the polynomial Pell
// solver must return A, B with A² − g·B² a nonzero constant, and the logarithmic
// numerator N (d log(A+B√g) = N/√g) must be proportional to the integrand
// numerator x for the reported curve.
func TestPseudoElliptic_PellFundamental(t *testing.T) {
	// g = x^4 + 10x^2 - 96x - 71.
	g := uPoly{big.NewRat(-71, 1), big.NewRat(-96, 1), big.NewRat(10, 1), big.NewRat(0, 1), big.NewRat(1, 1)}
	A, B, c, ok := polynomialPellFundamental(g)
	if !ok {
		t.Fatal("Pell solver failed to find the fundamental solution")
	}
	id := uSub(uMul(A, A), uMul(g, uMul(B, B)))
	if uDeg(id) != 0 || uIsZero(id) {
		t.Fatalf("A^2 - g*B^2 is not a nonzero constant: %s", uToString(id, "x"))
	}
	if uAt(id, 0).Cmp(c) != 0 {
		t.Fatalf("returned c=%s disagrees with A^2-gB^2=%s", c.RatString(), uAt(id, 0).RatString())
	}
	N := pellLogNumerator(A, B, g, c)
	// N must be a nonzero constant multiple of x (degree 1, zero constant term).
	if uDeg(N) != 1 || uAt(N, 0).Sign() != 0 {
		t.Fatalf("log numerator N = %s, expected const*x", uToString(N, "x"))
	}

	// A non-torsion curve must have no Pell solution within budget (and terminate).
	gNon := uPoly{big.NewRat(1, 1), big.NewRat(1, 1), big.NewRat(0, 1), big.NewRat(0, 1), big.NewRat(1, 1)} // x^4+x+1
	if _, _, _, ok := polynomialPellFundamental(gNon); ok {
		t.Fatal("x^4+x+1 is non-torsion; Pell solver must not report a solution")
	}
}
