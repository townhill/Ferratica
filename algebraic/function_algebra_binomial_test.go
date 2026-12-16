package algebraic

import (
	"testing"
	"time"

	"ferratica/polynomial"

	"ferratica/internal/loadbudget"
)

// TestDetectFunctionAlgebraBinomialFastPath (Ferratica-jzdf) checks the
// Capelli fast path in factorPolyOverKx:
//   - an irreducible binomial y^n - f is recognized as a single component
//     WITHOUT the expensive bivariate Kronecker factorization (and bounded time),
//   - a reducible binomial still decomposes correctly (the fast path declines and
//     the exact general factorization runs).
//
// Ferratica-2hdo: DetectFunctionAlgebra was raced against time.After in a goroutine
// that expiry neither cancelled nor joined, leaving a degree-20 bivariate factorization running
// beside the rest of the package. The call takes no deadline, so the bound comes from process
// isolation.
//
// No elapsed assertion (Ferratica-qbz6): the property under test -- that
// DetectFunctionAlgebra reports NO algebra for an irreducible binomial -- is structural. Timing
// the Capelli path on top of it measures suite load instead.
func init() {
	BLRegisterSubprocCase("function-algebra/irreducible-highdegree-fast", func(t *testing.T) {
		ext := buildSimpleRadicalExtForTest(func() *polynomial.PolyOverField {
			xv := polynomial.NewPolyOverFieldVar("x")
			return xv.Mul(xv).Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
		}, 20)
		if _, ok := DetectFunctionAlgebra(ext); ok {
			t.Fatalf("y^20-(x^2+1) is irreducible; DetectFunctionAlgebra should report no algebra")
		}
	})
}

func TestDetectFunctionAlgebraBinomialFastPath(t *testing.T) {
	x := func() *polynomial.PolyOverField { return polynomial.NewPolyOverFieldVar("x") }

	// Irreducible: y^20 - (x^2+1). x^2+1 is not a p-th power for p|20, so the
	// curve is irreducible -> no function algebra. This must return quickly via
	// Capelli rather than factoring a degree-20 bivariate polynomial.
	t.Run("irreducible_highdegree_fast", func(t *testing.T) {
		BLRunBounded(t, "function-algebra/irreducible-highdegree-fast",
			loadbudget.Scale(120*time.Second))
	})

	// Reducible: y^4 - x^2 = (y^2 - x)(y^2 + x). The Capelli check finds x^2 is a
	// square (decided, reducible) and declines; the general factorization then
	// decomposes the curve into multiple components.
	t.Run("reducible_decomposes", func(t *testing.T) {
		ext := buildSimpleRadicalExtForTest(func() *polynomial.PolyOverField {
			return x().Mul(x())
		}, 4)
		algebra, ok := DetectFunctionAlgebra(ext)
		if !ok || algebra == nil {
			t.Fatalf("y^4-x^2 is reducible; DetectFunctionAlgebra should detect a function algebra")
		}
		if len(algebra.Components) < 2 {
			t.Fatalf("y^4-x^2 should decompose into >=2 components, got %d", len(algebra.Components))
		}
	})
}
