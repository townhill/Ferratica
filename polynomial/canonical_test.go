package polynomial

import (
	"math/big"
	"testing"
)

const canonicalVar = "x"

func TestCanonicalRepresentationOrdinaryDerivative(t *testing.T) {
	// D(x) = 1 emulates the usual derivative, so the special part should vanish.
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{canonicalVar: rationalOne}}

	a := mon(canonicalVar, 1, 1, 3).Add(mon(canonicalVar, 2, 1, 1)).Add(constant(1, 1))
	d := mon(canonicalVar, 1, 1, 2)

	aNorm, dNorm, err := makeMonic(a, d)
	if err != nil {
		t.Fatalf("makeMonic failed: %v", err)
	}

	res, err := CanonicalRepresentation(a, d, D)
	if err != nil {
		t.Fatalf("CanonicalRepresentation error: %v", err)
	}

	t.Logf("p=%s, b=%s, ds=%s, c=%s, dn=%s",
		res.PolyPart.String(), res.SpecialNum.String(), res.SpecialDen.String(),
		res.NormalNum.String(), res.NormalDen.String())

	if !res.PolyPart.Sub(mon(canonicalVar, 1, 1, 1)).IsZero() {
		t.Fatalf("unexpected polynomial part: %s", res.PolyPart.String())
	}
	if !res.SpecialDen.IsOne() || !res.SpecialNum.IsZero() {
		t.Fatalf("expected no special part, got %s/%s", res.SpecialNum.String(), res.SpecialDen.String())
	}
	expectedNormalNum := mon(canonicalVar, 2, 1, 1).Add(constant(1, 1))
	if !res.NormalNum.Sub(expectedNormalNum).IsZero() {
		t.Fatalf("unexpected normal numerator: %s", res.NormalNum.String())
	}
	if !res.NormalDen.Sub(dNorm).IsZero() {
		t.Fatalf("unexpected normal denominator: %s", res.NormalDen.String())
	}

	assertCanonicalIdentity(t, res, aNorm, dNorm)
}

func TestCanonicalRepresentationZeroDerivativeSplitsSpecialDenominator(t *testing.T) {
	// D(x) = 0 forces the denominator to be entirely special.
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{canonicalVar: rationalZero}}

	a := mon(canonicalVar, 1, 1, 3).Add(constant(2, 1))
	d := mon(canonicalVar, 1, 1, 2)

	aNorm, dNorm, err := makeMonic(a, d)
	if err != nil {
		t.Fatalf("makeMonic failed: %v", err)
	}

	res, err := CanonicalRepresentation(a, d, D)
	if err != nil {
		t.Fatalf("CanonicalRepresentation error: %v", err)
	}

	if res.SpecialDen.Degree() != dNorm.Degree() {
		t.Fatalf("expected special denominator degree %d, got %d", dNorm.Degree(), res.SpecialDen.Degree())
	}
	if res.NormalDen.Degree() != 0 {
		t.Fatalf("expected normal denominator to be constant, got degree %d", res.NormalDen.Degree())
	}
	if !res.PolyPart.Sub(mon(canonicalVar, 1, 1, 1)).IsZero() {
		t.Fatalf("unexpected polynomial part: %s", res.PolyPart.String())
	}
	if !res.NormalNum.IsZero() {
		t.Fatalf("expected zero normal part, got %s", res.NormalNum.String())
	}

	assertCanonicalIdentity(t, res, aNorm, dNorm)
}

func assertCanonicalIdentity(t *testing.T, res *CanonicalRepresentationResult, aNorm, dNorm *PolyOverField) {
	t.Helper()

	recombinedDen := res.SpecialDen.Mul(res.NormalDen)
	if !recombinedDen.Sub(dNorm).IsZero() {
		t.Fatalf("ds*dn != d: got %s, expected %s", recombinedDen.String(), dNorm.String())
	}

	recombinedNum := res.PolyPart.Mul(recombinedDen).
		Add(res.SpecialNum.Mul(res.NormalDen)).
		Add(res.NormalNum.Mul(res.SpecialDen))
	if !recombinedNum.Sub(aNorm).IsZero() {
		t.Fatalf("failed to reconstruct numerator: got %s, expected %s", recombinedNum.String(), aNorm.String())
	}

	if !res.SpecialNum.IsZero() && res.SpecialNum.Degree() >= res.SpecialDen.Degree() {
		t.Fatalf("deg(b) >= deg(ds): %d vs %d", res.SpecialNum.Degree(), res.SpecialDen.Degree())
	}
	if !res.NormalNum.IsZero() && res.NormalNum.Degree() >= res.NormalDen.Degree() {
		t.Fatalf("deg(c) >= deg(dn): %d vs %d", res.NormalNum.Degree(), res.NormalDen.Degree())
	}
}

func TestSplitSquarefreeFactorWithContent(t *testing.T) {
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{canonicalVar: rationalOne}}

	// P = 2*x^2
	// Squarefree factorization should be: content=2, factors=[1, x] (indices 1, 2)
	// Ns, Ss should reflect this.
	p := mon(canonicalVar, 2, 1, 2)

	Ns, Ss, content, err := SplitSquarefreeFactor(p, D)
	if err != nil {
		t.Fatalf("SplitSquarefreeFactor failed: %v", err)
	}

	expectedContent := constant(2, 1)
	if !content.Sub(expectedContent).IsZero() {
		t.Errorf("expected content %s, got %s", expectedContent, content)
	}

	// We expect x^2 to have multiplicity 2.
	// So len(Ns) should be at least 2.
	if len(Ns) < 2 {
		t.Fatalf("expected at least 2 factor levels, got %d", len(Ns))
	}

	// Index 1 (mult 2): Squarefree factor is x.
	// D(x) = 1. gcd(x, 1) = 1 => S_1 = 1. N_1 = x.
	// Note: slices are 0-indexed, so index 1 corresponds to multiplicity 2.

	// Let's check Ns[1] (mult 2)
	if !Ns[1].LeadingCoeff().IsOne() {
		t.Errorf("expected N factor to be monic, got %s", Ns[1])
	}

	// Check S factor is monic (should be 1)
	if !Ss[1].LeadingCoeff().IsOne() {
		t.Errorf("expected S factor to be monic, got %s", Ss[1])
	}
}

func mon(varName string, num, den int64, exp int) *PolyOverField {
	return NewPolyOverFieldMonomial(varName, NewRationalConst(big.NewRat(num, den)), exp)
}

func constant(num, den int64) *PolyOverField {
	return NewPolyOverFieldConst(NewRationalConst(big.NewRat(num, den)))
}
