package polynomial

import (
	"math/big"
	"testing"
)

// Tests for the section 7 candidate enumeration.
//
// Source: EXTENSION_OF_LIOUVILLE'S THEOREM/..._Page_18.png and _Page_19.png = journal
// pp. 983-984, with Example 1.2 from _Page_4.png = p. 969.

// sscCandidatesOver enumerates candidates for gamma over the field built from fieldSrc.
func sscCandidatesOver(t *testing.T, fieldSrc, gammaSrc string) (*FieldBuilder, *PurelyExponentialTower, *RationalFunc, *ErfCandidateSet) {
	t.Helper()
	builder, tower := sscFieldAndTower(t, fieldSrc)
	gamma := sscBuildOver(t, builder, gammaSrc)
	set, err := EnumerateErfCandidates(tower, gamma)
	if err != nil {
		t.Fatalf("EnumerateErfCandidates(%q, %q): %v", fieldSrc, gammaSrc, err)
	}
	return builder, tower, gamma, set
}

// sscAssertCandidateIdentities checks the two defining properties of every candidate, which are
// what make it usable in (7.1) at all.
func sscAssertCandidateIdentities(t *testing.T, tower *PurelyExponentialTower, set *ErfCandidateSet) {
	t.Helper()
	D := tower.Field.DerivOp
	for _, c := range set.Candidates {
		uSq := c.U.Mul(c.U).Simplify()
		if !uSq.Sub(c.USquared).Simplify().IsZero() {
			t.Fatalf("candidate %s: USquared = %s but u^2 = %s",
				c.String(), c.USquared.String(), uSq.String())
		}
		lhs := D.DerivRationalFunc(c.V).Simplify()
		rhs := D.DerivRationalFunc(rationalZero.Sub(uSq).Simplify()).Mul(c.V).Simplify()
		if !lhs.Sub(rhs).Simplify().IsZero() {
			t.Fatalf("candidate %s: v' = %s but (-u^2)' v = %s",
				c.String(), lhs.String(), rhs.String())
		}
		want := D.DerivRationalFunc(c.U).Mul(c.V).Simplify()
		if !c.UPrimeV.Sub(want).Simplify().IsZero() {
			t.Fatalf("candidate %s: UPrimeV = %s but u'v = %s",
				c.String(), c.UPrimeV.String(), want.String())
		}
	}
}

// sscFindCandidateWithRatio returns the candidate whose u'v divides gamma into the given
// constant, i.e. gamma = ratio * u' * v.
func sscFindCandidateWithRatio(t *testing.T, tower *PurelyExponentialTower, set *ErfCandidateSet, gamma *RationalFunc, ratio *big.Rat) *ErfCandidate {
	t.Helper()
	want := NewRationalConst(ratio)
	for i := range set.Candidates {
		c := &set.Candidates[i]
		if c.UPrimeV.IsZero() {
			continue
		}
		if gamma.Sub(want.Mul(c.UPrimeV)).Simplify().IsZero() {
			return c
		}
	}
	t.Fatalf("no candidate with gamma = %s * u'v; candidates were %v", ratio.RatString(), set.Candidates)
	return nil
}

// The classic Gaussian. F = C(x, exp(-x^2)) has one level, so the search runs at rank 1 where
// the subfield below is E_{-1} = C, the CONSTANTS, not C(x).
//
// Expect u = x and v = exp(-x^2) with gamma = u'v, i.e. int exp(-x^2) dx = (sqrt(pi)/2) erf(x).
func TestEnumerateErfCandidatesClassicGaussian(t *testing.T) {
	_, tower, gamma, set := sscCandidatesOver(t, "exp(-x^2)", "exp(-x^2)")
	sscAssertCandidateIdentities(t, tower, set)

	c := sscFindCandidateWithRatio(t, tower, set, gamma, big.NewRat(1, 1))
	if c.TopRank != 1 {
		t.Fatalf("candidate rank = %d, want 1", c.TopRank)
	}
	x := NewRationalFunc(NewPolyVar("x"), polyOne).Simplify()
	negX := rationalZero.Sub(x).Simplify()
	if !c.U.Sub(x).Simplify().IsZero() && !c.U.Sub(negX).Simplify().IsZero() {
		t.Fatalf("u = %s, want +/- x", c.U.String())
	}
	// v must be exp(-x^2) itself, which here is gamma.
	if !c.V.Sub(gamma).Simplify().IsZero() {
		t.Fatalf("v = %s, want exp(-x^2)", c.V.String())
	}
}

// The same field with a polynomial factor: the candidate is unchanged, and gamma / u'v = x^2 is
// what the remaining (elementary) part of (7.1) has to absorb.
func TestEnumerateErfCandidatesGaussianWithPolynomialFactor(t *testing.T) {
	_, tower, gamma, set := sscCandidatesOver(t, "exp(-x^2)", "x^2*exp(-x^2)")
	sscAssertCandidateIdentities(t, tower, set)
	if len(set.Candidates) == 0 {
		t.Fatal("expected at least one candidate")
	}
	c := &set.Candidates[0]
	ratio := gamma.Div(c.UPrimeV).Simplify()
	xSq := sscBuildOverField(t, tower, "x^2")
	if !ratio.Sub(xSq).Simplify().IsZero() {
		t.Fatalf("gamma / u'v = %s, want x^2", ratio.String())
	}
}

// Example 7.1, p. 983. E = C(x, exp x, exp(-exp(2x)+x)) of minimal rank, gamma = exp(-exp(2x)+x).
//
// The paper's own answer: v = theta_2 theta_1^{-1} with n_1 = -1 even though o_1(gamma) = 0, and
// u = exp(x). So gamma = u'v exactly, giving int gamma dx = (sqrt(pi)/2) erf(exp(x)).
func TestEnumerateErfCandidatesPaperExample71(t *testing.T) {
	_, tower, gamma, set := sscCandidatesOver(t, "exp(x) + exp(-exp(2*x)+x)", "exp(-exp(2*x)+x)")
	sscAssertCandidateIdentities(t, tower, set)

	c := sscFindCandidateWithRatio(t, tower, set, gamma, big.NewRat(1, 1))
	if c.TopRank != 2 {
		t.Fatalf("candidate rank = %d, want 2", c.TopRank)
	}

	theta1 := tower.Levels[0][0].Var
	theta2 := tower.Levels[1][0].Var

	// u = exp(x) = theta_1.
	expX := NewRationalFunc(NewPolyVar(theta1), polyOne).Simplify()
	negExpX := rationalZero.Sub(expX).Simplify()
	if !c.U.Sub(expX).Simplify().IsZero() && !c.U.Sub(negExpX).Simplify().IsZero() {
		t.Fatalf("u = %s, want +/- %s", c.U.String(), theta1)
	}

	// The exponents are exactly the paper's: n_2 = -1 at the top rank, n_1 = +1 below, and the
	// lower one is NOT bounded by o_1(gamma) = 0.
	if c.Exponents[theta2] != -1 {
		t.Fatalf("n_2 = %d, want -1", c.Exponents[theta2])
	}
	if c.Exponents[theta1] != 1 {
		t.Fatalf("n_1 = %d, want 1", c.Exponents[theta1])
	}
	o1, err := PartialFractionOrder(gamma, theta1)
	if err != nil {
		t.Fatalf("PartialFractionOrder: %v", err)
	}
	if o1 != 0 {
		t.Fatalf("o_1(gamma) = %d, want 0", o1)
	}
	if abs7(c.Exponents[theta1]) <= o1 {
		t.Fatalf("Example 7.1 requires |n_1| = %d > o_1(gamma) = %d; the lower-rank exponent must "+
			"come from Proposition 6.2, not from the partial fraction order",
			abs7(c.Exponents[theta1]), o1)
	}

	// v = theta_2 / theta_1 = exp(-exp(2x)).
	wantV := NewRationalFunc(NewPolyVar(theta2), NewPolyVar(theta1)).Simplify()
	negV := rationalZero.Sub(wantV).Simplify()
	if !c.V.Sub(wantV).Simplify().IsZero() && !c.V.Sub(negV).Simplify().IsZero() {
		t.Fatalf("v = %s, want +/- %s/%s", c.V.String(), theta2, theta1)
	}
}

func abs7(n int) int {
	if n < 0 {
		return -n
	}
	return n
}

// Example 1.2, p. 969, the case Proposition 5.4 exists for.
//
//	int exp(-exp x + x/2) dx = sqrt(pi) * erf(exp(x/2)),  and exp(x/2) is NOT in F.
//
// Over F the enumeration finds nothing, which is correct: the witness is not in the field. Over
// F* it finds u = exp(x/2) with gamma = 2 u' v, and 2 * (sqrt(pi)/2) erf(u) is the paper's
// answer. This test asserts BOTH halves, since the "nothing over F" half is what justifies
// running Proposition 5.4 at all.
func TestEnumerateErfCandidatesPaperExample12NeedsFStar(t *testing.T) {
	builder, tower := sscFieldAndTower(t, "exp(x) + exp(-exp(x)+x/2)")
	gammaF := sscBuildOver(t, builder, "exp(-exp(x)+x/2)")

	overF, err := EnumerateErfCandidates(tower, gammaF)
	if err != nil {
		t.Fatalf("EnumerateErfCandidates over F: %v", err)
	}
	if len(overF.Candidates) != 0 {
		t.Fatalf("over F the enumeration must find nothing (exp(x/2) is not in F), got %v",
			overF.Candidates)
	}

	// Now over F*.
	star, err := AdjoinSquareRootsOfGenerators(builder.Field)
	if err != nil {
		t.Fatalf("AdjoinSquareRootsOfGenerators: %v", err)
	}
	starTower, err := AnalyzePurelyExponentialTower(star.Star)
	if err != nil {
		t.Fatalf("AnalyzePurelyExponentialTower(F*): %v", err)
	}
	gammaStar, err := star.Transport(gammaF)
	if err != nil {
		t.Fatalf("Transport(gamma): %v", err)
	}

	set, err := EnumerateErfCandidates(starTower, gammaStar)
	if err != nil {
		t.Fatalf("EnumerateErfCandidates over F*: %v", err)
	}
	sscAssertCandidateIdentities(t, starTower, set)

	// gamma = 2 u' v.
	c := sscFindCandidateWithRatio(t, starTower, set, gammaStar, big.NewRat(2, 1))

	// u must be exp(x/2), the square root of exp(x) that F* supplies.
	root, ok := star.SquareRootOf(builder.Field.Extensions[0].Var)
	if !ok {
		t.Fatal("F* has no square root of exp(x)")
	}
	negRoot := rationalZero.Sub(root).Simplify()
	if !c.U.Sub(root).Simplify().IsZero() && !c.U.Sub(negRoot).Simplify().IsZero() {
		t.Fatalf("u = %s, want +/- %s (= exp(x/2))", c.U.String(), root.String())
	}

	// u^2 must be exp(x), the image of the original generator.
	img := star.Image[builder.Field.Extensions[0].Var]
	if !c.USquared.Sub(img).Simplify().IsZero() {
		t.Fatalf("u^2 = %s, want %s (= exp(x))", c.USquared.String(), img.String())
	}
}

// The enumeration must refuse a tower that is not of minimal rank: Proposition 6.2's hypothesis
// P not in E_{s-2} is exactly what minimal rank supplies (p. 983).
func TestEnumerateErfCandidatesRequiresMinimalRank(t *testing.T) {
	builder, tower := sscFieldAndTower(t, "exp(x^2) + exp(exp(x^2)) + exp(exp(x^2)+x)")
	minimal, err := tower.IsMinimalRank()
	if err != nil {
		t.Fatalf("IsMinimalRank: %v", err)
	}
	if minimal {
		t.Fatal("this tower is Example 5.1's and must NOT be of minimal rank")
	}
	gamma := sscBuildOver(t, builder, "exp(exp(x^2))")
	if _, err := EnumerateErfCandidates(tower, gamma); err == nil {
		t.Fatal("expected a refusal for a tower that is not of minimal rank")
	}
}

// An exponent vector the search could not decide must be REPORTED, not dropped. Exhaustive()
// must then be false, so that a caller never reads an empty candidate list as a proof that no
// erf-elementary antiderivative exists.
func TestEnumerateErfCandidatesReportsIncompleteness(t *testing.T) {
	_, _, _, set := sscCandidatesOver(t, "exp(-x^2)", "exp(-x^2)")

	// The n = +1 branch needs sqrt(-1): P = u_11 = -x^2 has a negative leading coefficient.
	// Over an algebraically closed C that root exists, so this is a gap, not a negative.
	if len(set.Incomplete) == 0 {
		t.Fatal("expected the sqrt(-1) branch to be reported as incomplete")
	}
	if set.Exhaustive() {
		t.Fatal("Exhaustive() must be false when any exponent vector was left undecided")
	}
	// The candidates that WERE found are still valid.
	if len(set.Candidates) == 0 {
		t.Fatal("expected the n = -1 branch to yield a candidate regardless")
	}
}

func TestEnumerateErfCandidatesArgumentErrors(t *testing.T) {
	_, tower := sscFieldAndTower(t, "exp(-x^2)")
	if _, err := EnumerateErfCandidates(nil, NewRationalOne()); err == nil {
		t.Fatal("expected an error for a nil tower")
	}
	if _, err := EnumerateErfCandidates(tower, nil); err == nil {
		t.Fatal("expected an error for a nil integrand")
	}
}

// sscBuildOverField parses a plain polynomial in the base variable. It is only used for
// comparison values such as x^2, which mention no generator, so a fresh builder suffices.
func sscBuildOverField(t *testing.T, tower *PurelyExponentialTower, src string) *RationalFunc {
	t.Helper()
	return sscBuildOver(t, NewFieldBuilder(tower.BaseVar), src)
}
