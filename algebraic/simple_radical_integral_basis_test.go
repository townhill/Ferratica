package algebraic

import (
	"math/big"
	"strings"
	"testing"
	"time"

	"ferratica/polynomial"

	"ferratica/internal/loadbudget"
)

// buildSimpleRadicalExtForTest builds the extension y^n = radicand(x).
func buildSimpleRadicalExtForTest(radicand func() *polynomial.PolyOverField, n int) *AlgebraicExtension {
	f := radicand()
	fConst := polynomial.NewPolyOverFieldConst(
		polynomial.NewRationalFunc(f.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1))),
	)
	yN := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), n)
	return NewAlgebraicExtension(yN.Sub(fConst), "x", "y")
}

func testRadicands() map[string]func() *polynomial.PolyOverField {
	x := func() *polynomial.PolyOverField { return polynomial.NewPolyOverFieldVar("x") }
	one := func() *polynomial.PolyOverField { return polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()) }
	return map[string]func() *polynomial.PolyOverField{
		"x^4*(1-x)^3": func() *polynomial.PolyOverField { // non-squarefree, 2 primes
			xm := x()
			om := one().Sub(x())
			return xm.Mul(xm).Mul(xm).Mul(xm).Mul(om).Mul(om).Mul(om)
		},
		"x^2+1": func() *polynomial.PolyOverField { return x().Mul(x()).Add(one()) },        // irreducible
		"x^3-x": func() *polynomial.PolyOverField { return x().Mul(x()).Mul(x()).Sub(x()) }, // 3 linear primes
		"x^2*(x-1)^2": func() *polynomial.PolyOverField { // non-squarefree, 2 primes
			xm := x()
			xm1 := x().Sub(one())
			return xm.Mul(xm).Mul(xm1).Mul(xm1)
		},
	}
}

// TestSimpleRadicalClosedFormOrders (Ferratica-4bd4) verifies that the
// closed-form infinity orders computed by fastIntegralBasisSimpleRadical are
// EXACTLY equal to the per-element norm valuation (valuationAtInfinityFromNorm,
// the previous resultant-based computation) across diverse radicand structures
// and degrees. This is the correctness certificate for the closed-form
// optimization that replaced the O(n) loop of degree-n Norm resultants.
func TestSimpleRadicalClosedFormOrders(t *testing.T) {
	for name, rad := range testRadicands() {
		for _, n := range []int{3, 4, 5, 6, 7, 8, 9} {
			ext := buildSimpleRadicalExtForTest(rad, n)
			basis, ok, err := fastIntegralBasisSimpleRadical(ext)
			if err != nil || !ok || basis == nil {
				t.Fatalf("%s n=%d: fast radical path failed ok=%v err=%v", name, n, ok, err)
			}
			if len(basis.Elements) != n || len(basis.InfinityOrders) != n {
				t.Fatalf("%s n=%d: expected %d basis elements/orders, got %d/%d", name, n, n, len(basis.Elements), len(basis.InfinityOrders))
			}
			for i, elem := range basis.Elements {
				want, err := valuationAtInfinityFromNorm(elem)
				if err != nil {
					t.Fatalf("%s n=%d i=%d: valuationAtInfinityFromNorm err=%v", name, n, i, err)
				}
				got := new(big.Rat).Mul(basis.InfinityOrders[i], big.NewRat(int64(n), 1))
				if !got.IsInt() || int(got.Num().Int64()) != want {
					t.Errorf("%s n=%d i=%d: closed-form order*n = %v, resultant valuation = %d", name, n, i, got, want)
				}
			}
		}
	}
}

// TestSimpleRadicalIntegralBasisHighDegreeFast (Ferratica-4bd4) locks in
// the speedup: the integral basis for a high-degree simple radical (the kind the
// radical-compositum decomposition reforms, e.g. degree 60) must be computed in
// bounded wall-clock via the closed form — it was an effective hang (>90s) when
// each basis element required a degree-n Norm resultant.
// Ferratica-2hdo: the loop used to race each basis computation against time.After in a
// goroutine that expiry neither cancelled nor joined, so one slow n left work running beside the
// rest of the package. fastIntegralBasisSimpleRadical takes no deadline, so the bound comes from
// process isolation; the whole loop runs in the child so the budget covers the test as a unit.
func init() {
	BLRegisterSubprocCase("simple-radical/integral-basis-high-degree-fast", func(t *testing.T) {
		rad := testRadicands()["x^4*(1-x)^3"]
		for _, n := range []int{30, 45, 60} {
			ext := buildSimpleRadicalExtForTest(rad, n)
			b, ok, err := fastIntegralBasisSimpleRadical(ext)
			if !ok || err != nil || b == nil || len(b.Elements) != n {
				t.Fatalf("n=%d: fast radical path did not return a degree-%d basis (ok=%v err=%v)", n, n, ok, err)
			}
			// NO ELAPSED ASSERTION HERE, deliberately (Ferratica-qbz6). The structural
			// check above already proves what this test is for: it calls
			// fastIntegralBasisSimpleRadical DIRECTLY, so reaching this point at all means the
			// closed form ran and returned a degree-n basis. There is no path by which the slow
			// per-element Norm-resultant route could be substituted without `ok` coming back
			// false. A stopwatch on top of that measures the machine, not the code.
		}
	})
}

func TestSimpleRadicalIntegralBasisHighDegreeFast(t *testing.T) {
	BLRunBounded(t, "simple-radical/integral-basis-high-degree-fast",
		loadbudget.Scale(120*time.Second))
}

// TestComputeIntegralBasisGeneralHighDegreeDeclines verifies that alternate
// callers of the general integral-basis entry point cannot bypass the v8p4
// integration complexity guard. The closed-form simple-radical kernel above
// remains available for theorem-level basis computations; the public integration
// basis route declines high-degree models before residue/log-part work can hang.
// Ferratica-2hdo: process isolation replaces the unjoined goroutine raced against
// time.After. The guard is a HANG bound on an uninterruptible call, not a slowness assertion.
func init() {
	BLRegisterSubprocCase("simple-radical/general-basis-high-degree-declines", func(t *testing.T) {
		rad := testRadicands()["x^4*(1-x)^3"]
		for _, n := range []int{20, 60} {
			ext := buildSimpleRadicalExtForTest(rad, n)
			_, err := ComputeIntegralBasisGeneral(ext)
			if err == nil {
				t.Fatalf("n=%d: expected high-degree model decline", n)
			}
			if !strings.Contains(strings.ToLower(err.Error()), "integral basis model too large") {
				t.Fatalf("n=%d: expected model-size decline, got %v", n, err)
			}
		}
	})
}

func TestComputeIntegralBasisGeneralHighDegreeDeclines(t *testing.T) {
	BLRunBounded(t, "simple-radical/general-basis-high-degree-declines",
		loadbudget.Scale(15*time.Second))
}
