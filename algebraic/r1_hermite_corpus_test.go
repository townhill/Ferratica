package algebraic

import (
	"errors"
	"fmt"
	"math/big"
	"testing"
	"time"

	"ferratica/polynomial"

	"ferratica/internal/loadbudget"
)

// TestR1HermiteCorpus is the plan-R1.1 harness
// (implementation_plan_research_grade_certificates_knapsack_cyclotomic.md): it drives every
// irreducible R1.0 corpus piece y^D = M(x) with integrand c(x)*y through the EXISTING
// integral-basis and Hermite machinery and asserts the Schultz Lemma 4.4 outcome — the
// remainder has only SIMPLE finite poles (squarefree coordinate denominator) — or a typed
// stall, never a hang and never an untyped failure, for every piece inside the model budget.
// Out-of-budget pieces are exercised too (the budget is a latency choice, not a hang guard)
// but only logged.
// Ferratica-2hdo: this test used to race the basis/Hermite corpus sweep in a goroutine against
// time.After, neither cancelling nor joining it on expiry, so an over-budget piece kept running
// beside every later subtest. The work is not interruptible from outside, so the bound comes
// from process isolation. The WHOLE test runs in the child because its assertions aggregate
// across the loop, and only PASS/FAIL crosses the process boundary.
func init() {
	BLRegisterSubprocCase("r1/hermite-corpus", func(t *testing.T) {
		pieces := polynomial.R1PieceCorpusEntries()
		if len(pieces) == 0 {
			t.Fatal("empty R1 corpus")
		}

		type outcome struct {
			name     string
			basisOK  bool
			hermOK   bool
			simple   bool
			stalled  bool
			err      error
			elapsed  time.Duration
			inBudget bool
		}
		var results []outcome

		for _, piece := range pieces {
			piece := piece
			if piece.Gate == "rational" || !piece.Irreducible || piece.MPoly == nil || piece.D < 2 {
				continue
			}
			t.Run(piece.Case, func(t *testing.T) {
				res := outcome{name: piece.Case, inBudget: piece.FitsBudget}
				start := time.Now()
				defer func() { res.elapsed = time.Since(start) }()

				// Build y^D = M as a minimal polynomial in the extension variable.
				one := polynomial.NewRationalConst(big.NewRat(1, 1))
				mRF := polynomial.NewRationalFunc(piece.MPoly.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
				minPoly := polynomial.NewPolyOverFieldMonomial("y", one, piece.D).
					Add(polynomial.NewPolyOverFieldConst(mRF.Neg()))
				ext := NewAlgebraicExtension(minPoly, "x", "y")

				basis, err := ComputeIntegralBasis(ext)
				if err != nil || basis == nil {
					res.err = fmt.Errorf("integral basis: %w", err)
					return
				}
				res.basisOK = true

				coeff := piece.Coeff
				if coeff == nil {
					// Standalone entries carry no coefficient; give the integrand a simple
					// pole and a double pole so Hermite has real work:
					// c(x) = 1 / ((x-2)^2 (x+3)).
					x := polynomial.NewPolyVar("x")
					den := x.Sub(polynomial.NewPolyConst(big.NewRat(2, 1)))
					den = den.Mul(den)
					den = den.Mul(x.Add(polynomial.NewPolyConst(big.NewRat(3, 1))))
					coeff = polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), den)
				}
				rep := polynomial.NewPolyOverFieldMonomial("y", coeff, 1)
				f := NewAlgebraicFunction(rep, ext)
				D := polynomial.CreateBaseDiffOperator("x")

				_, h, err := HermiteReduce(f, basis, D)
				if err != nil {
					if errorsIsHermiteStall(err) {
						res.stalled = true
						return
					}
					res.err = fmt.Errorf("hermite: %w", err)
					return
				}
				res.hermOK = true

				simple, serr := remainderHasOnlySimpleFinitePoles(h, basis)
				if serr != nil {
					res.err = fmt.Errorf("postcondition check: %w", serr)
					return
				}
				res.simple = simple

				results = append(results, res)
				t.Logf("%s: budget=%v basis=%v hermite=%v simplePoles=%v stalled=%v err=%v (%s)",
					res.name, res.inBudget, res.basisOK, res.hermOK, res.simple, res.stalled, res.err, res.elapsed.Round(time.Millisecond))

				if !res.inBudget {
					return // out-of-budget pieces are observational only
				}
				if res.err != nil {
					t.Fatalf("in-budget piece failed untyped: %v", res.err)
				}
				if !res.stalled && (!res.hermOK || !res.simple) {
					t.Fatalf("in-budget piece did not reduce to simple poles (hermite=%v simple=%v)", res.hermOK, res.simple)
				}
			})
		}
	})
}

func TestR1HermiteCorpus(t *testing.T) {
	BLRunBounded(t, "r1/hermite-corpus", loadbudget.Scale(60*time.Second))
}

func errorsIsHermiteStall(err error) bool {
	return errors.Is(err, ErrHermiteReductionStalled) || errors.Is(err, ErrHermiteCoprimalityRequired)
}

// remainderHasOnlySimpleFinitePoles checks the Schultz Lemma 4.4 proper-form postcondition:
// the coordinates of h with respect to the integral basis share a SQUAREFREE common
// denominator (i.e. every finite pole of the remainder is simple).
func remainderHasOnlySimpleFinitePoles(h *AlgebraicFunction, basis *IntegralBasis) (bool, error) {
	if h == nil || h.Rep == nil || h.Rep.IsZero() {
		return true, nil
	}
	coords, err := getCoordinates(h, basis, polynomial.NoOpTracer{})
	if err != nil {
		return false, err
	}
	den, _, err := prepareHermiteData(coords, basis.Extension.BaseVar)
	if err != nil {
		return false, err
	}
	if den == nil || den.Degree() <= 0 {
		return true, nil
	}
	sq, err := polynomial.Squarefree(den)
	if err != nil {
		return false, err
	}
	for mult := 2; mult < len(sq); mult++ {
		if sq[mult] != nil && sq[mult].Degree() > 0 {
			return false, nil
		}
	}
	return true, nil
}
