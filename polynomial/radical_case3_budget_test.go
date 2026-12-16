package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

// Ferratica-98ud: the Case-3 U/V scan cap is a SEARCH BUDGET, not a degree bound.
//
// No bound in deg(f) exists. Degree counting in the Case-3 system cancels the unknown:
// U' = C V forces deg U = deg C + deg V + 1, and substituting into f V' + (f'/2) V = C U gives
// deg f = 2*deg C + 2, with deg V dropping out. What bounds deg V is the order of the divisor
// class in the Jacobian, and Schultz exhibits a deg f = 6 curve needing degree 29, noting higher
// orders are constructible.
//
// The low-degree regime IS bounded, and that is what justifies the floor:
//   deg f <= 2 -> genus 0, every degree-0 divisor is principal (l = 1)
//   deg f 3..4 -> genus 1, Mazur: a rational torsion point has order at most 12

// mazurTorsionBound is the largest order of a rational torsion point on an elliptic curve over Q.
const mazurTorsionBound = 12

func TestCase3BudgetCoversGenusAtMostOne(t *testing.T) {
	// deg f <= 4 is genus <= 1 for y^2 = f, where the requirement is provably at most 12.
	for degF := 0; degF <= 4; degF++ {
		got, err := quadraticCase3MaxQ(degF)
		if err != nil {
			t.Fatalf("degF=%d: %v", degF, err)
		}
		if got < mazurTorsionBound {
			t.Fatalf("degF=%d: budget %d is below the Mazur torsion bound %d, so a genus<=1 case "+
				"could be missed", degF, got, mazurTorsionBound)
		}
		if got != 24 {
			t.Fatalf("degF=%d: budget %d, want the floor 24 (raising it is the expensive change: "+
				"372 of 376 measured fruitless scans are in this regime)", degF, got)
		}
	}
}

// TestCase3BudgetIsGenerousWhereNoBoundExists: for genus >= 2 there is no bound, and the measured
// data has only 4 fruitless scans there, so the budget grows fast. The one case in the corpus that
// exercises the scan is deg f = 6 solving at q = 26 and must retain real headroom.
func TestCase3BudgetIsGenerousWhereNoBoundExists(t *testing.T) {
	const observedRequirement = 26 // measured: deg f = 6, deg C = 2, solves at q = 26

	got, err := quadraticCase3MaxQ(6)
	if err != nil {
		t.Fatalf("%v", err)
	}
	if got <= observedRequirement {
		t.Fatalf("deg f = 6 budget %d does not even reach the measured requirement %d",
			got, observedRequirement)
	}
	if margin := got - observedRequirement; margin < 20 {
		t.Fatalf("deg f = 6 budget %d leaves margin %d over the measured requirement %d; the "+
			"whole point of 98ud was that a margin of 2 was too thin", got, margin, observedRequirement)
	}
	// Strictly increasing past the floor, so higher genus gets more budget rather than less.
	prev, _ := quadraticCase3MaxQ(5)
	for degF := 6; degF <= 12; degF++ {
		cur, err := quadraticCase3MaxQ(degF)
		if err != nil {
			t.Fatalf("degF=%d: %v", degF, err)
		}
		if cur <= prev {
			t.Fatalf("budget must grow with deg f: %d at degF=%d is not above %d", cur, degF, prev)
		}
		prev = cur
	}
}

// TestCase3BudgetDominatesTheMeasuredSlope. The single measured requirement is 26 at deg f = 6,
// a ratio of about 4.3 per unit of deg f. The previous slope of 2 fell below that ratio, so the
// margin shrank as deg f grew. The budget must dominate it at every degree, not just at 6.
func TestCase3BudgetDominatesTheMeasuredSlope(t *testing.T) {
	for degF := 5; degF <= 200; degF++ {
		got, err := quadraticCase3MaxQ(degF)
		if err != nil {
			t.Fatalf("degF=%d: %v", degF, err)
		}
		// 26/6 is the measured ratio; require the budget to stay strictly above it.
		if 6*got <= 26*degF {
			t.Fatalf("degF=%d: budget %d falls to or below the measured slope 26/6 * degF = %.1f; "+
				"the old 2*degF+16 failed exactly this way", degF, got, 26.0*float64(degF)/6.0)
		}
	}
}

// TestCase3ExhaustionIsADeclineNotAnAbsence: running out of budget must be REPORTED, and the
// message must name the budget, so a caller can distinguish "not found within N" from "does not
// exist". Exhaustion is never a proof of absence -- the true requirement is a divisor torsion
// order with no bound in deg(f).
func TestCase3ExhaustionIsADeclineNotAnAbsence(t *testing.T) {
	// y^2 = x^3+1 with C = 1: the Case-3 system has no polynomial solution, so the scan runs to
	// exhaustion. This curve is genus 1, so by Mazur the budget of 24 is provably adequate here
	// and the decline is genuinely conclusive for this input -- unlike genus >= 2, where
	// exhaustion only ever means "not found within the budget".
	ext := &RadicalExtension{
		Var:    "y",
		Degree: 2,
		Radicand: NewRationalFunc(
			NewPolyVar("x").Mul(NewPolyVar("x")).Mul(NewPolyVar("x")).Add(NewPolyConst(ratOneCase3())),
			polyOne),
	}
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": rationalOne,
			"y": NewRationalFuncFromInt(1).Div(
				NewRationalFuncFromInt(2).Mul(NewRationalFunc(NewPolyVar("y"), polyOne)),
			),
		},
	}
	C := NewRationalFunc(NewPolyConst(ratOneCase3()), polyOne)

	_, err := RadicalCase3Reduce(C, ext, D)
	if err == nil {
		t.Fatalf("expected the scan to exhaust and report a decline, got a solution")
	}
	if !strings.Contains(err.Error(), "deg(V)=") {
		t.Fatalf("exhaustion must name the budget it ran out of, got %q", err)
	}
	// The budget in the message must be the one the function would compute, not a constant.
	want, berr := quadraticCase3MaxQ(3)
	if berr != nil {
		t.Fatalf("%v", berr)
	}
	if !strings.Contains(err.Error(), itoaForTest(want)) {
		t.Fatalf("the decline must report the ACTUAL budget %d, got %q", want, err)
	}
}

func ratOneCase3() *big.Rat { return big.NewRat(1, 1) }
