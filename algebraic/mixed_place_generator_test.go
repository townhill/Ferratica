package algebraic

// Part 6: a principal divisor whose support contains BOTH finite and infinite places, run
// through the complete direct construction.
//
// On y³ = 1 − x³ take g = y − 1. Its zero set is y = 1, i.e. 1 = 1 − x³, so x = 0 with y = 1.
// Near x = 0, y = (1−x³)^(1/3) = 1 − x³/3 + …, so
//
//	v_{(0,1)}(y − 1) = 3,
//
// and x = 0 is unramified (Y³ = 1 has three distinct roots there: 1, ω, ω²). At infinity
// y ~ −ζx, so y − 1 has a simple pole at every infinite place. Hence
//
//	div(y − 1) = 3·(0,1) − Q_0 − Q_1 − Q_2,
//
// with weighted degree 3·1 − 1·1 − 1·2 = 0. The support mixes one finite place of multiplicity
// 3 (so the jets through order 2 must all be imposed — evaluation alone is not enough) with two
// infinite places of different residue degree.

import (
	"math/big"
	"testing"
	"time"

	"ferratica/polynomial"
)

// algFuncYMinusOne builds y − 1.
func algFuncYMinusOne(ext *AlgebraicExtension) *AlgebraicFunction {
	rep := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), 1).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
	return NewAlgebraicFunction(rep, ext)
}

func TestFiniteBranch_ExactValuationAndMultiplicity(t *testing.T) {
	ext := cubicFermatExt(t)
	brs, ok := computeFiniteBranches(ext, new(big.Rat), 12) // x = 0
	if !ok {
		t.Fatal("computeFiniteBranches at x=0 declined")
	}
	// Y³ = 1 at x = 0: one rational root and one degree-2 factor, Σ f_P = 3.
	total := 0
	for _, b := range brs {
		total += b.ResDeg
	}
	if total != 3 {
		t.Fatalf("Σ f_P = %d, want 3", total)
	}

	g := algFuncYMinusOne(ext)
	var rational *finiteBranch
	for _, b := range brs {
		if b.ResDeg == 1 {
			rational = b
		}
	}
	if rational == nil {
		t.Fatal("no rational place above x = 0")
	}
	v, ok := valuationAtFiniteBranch(g, rational, ext.BaseVar, 12)
	if !ok {
		t.Fatal("valuation failed")
	}
	if v != 3 {
		t.Errorf("v_{(0,1)}(y-1) = %d, want 3", v)
	}
	// The other place has y(0) = ω ≠ 1, so y − 1 is a unit there.
	for _, b := range brs {
		if b.ResDeg == 1 {
			continue
		}
		v, ok := valuationAtFiniteBranch(g, b, ext.BaseVar, 12)
		if !ok {
			t.Fatal("valuation failed at the degree-2 finite place")
		}
		if v != 0 {
			t.Errorf("v(y-1) at the degree-2 place above x=0 = %d, want 0", v)
		}
	}
}

func TestDirectPrincipalGenerator_MixedFiniteAndInfinite(t *testing.T) {
	ext := cubicFermatExt(t)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis: %v", err)
	}
	const terms = 24

	infBrs, ok := computeInfiniteBranches(ext, terms)
	if !ok {
		t.Fatal("computeInfiniteBranches declined")
	}
	finBrs, ok := computeFiniteBranches(ext, new(big.Rat), terms)
	if !ok {
		t.Fatal("computeFiniteBranches declined")
	}

	// D = 3·(0,1) − Q_0 − Q_1 − Q_2, mixing finite and infinite support.
	var D []localDivisorTerm
	for i, b := range finBrs {
		if b.ResDeg == 1 {
			D = append(D, localDivisorTerm{Place: finitePlaceLocal{br: b, idx: i}, Mult: 3})
		}
	}
	for i, b := range infBrs {
		D = append(D, localDivisorTerm{Place: infinitePlaceLocal{br: b, idx: i}, Mult: -1})
	}
	if len(D) != 3 {
		t.Fatalf("divisor has %d places, want 3", len(D))
	}
	// Weighted degree, using residue degrees rather than a plain multiplicity sum.
	if deg := localDivisorDegree(D); deg != 0 {
		t.Fatalf("weighted deg(D) = %d, want 0", deg)
	}

	start := time.Now()
	f, rep, ok := directPrincipalGenerator(ext, basis, D, nil, 3, terms)
	elapsed := time.Since(start)
	if !ok {
		t.Fatalf("mixed direct construction declined: %s", rep)
	}
	t.Logf("report: %s", rep)
	t.Logf("construction time: %s", elapsed)
	t.Logf("f = %s", f.Rep)
	if rep.FinPlaces != 1 || rep.InfPlaces != 2 {
		t.Errorf("place counts: finite=%d infinite=%d, want 1 and 2", rep.FinPlaces, rep.InfPlaces)
	}
	if rep.Nullity != 1 {
		t.Errorf("nullity = %d, want 1 (the generator is unique up to K*)", rep.Nullity)
	}

	// ACCEPTANCE: div(f) = div(y−1), by exact valuation at every place of the support.
	g := algFuncYMinusOne(ext)
	for _, term := range D {
		vf, ok1 := term.Place.valuation(f, ext.BaseVar, terms)
		vg, ok2 := term.Place.valuation(g, ext.BaseVar, terms)
		if !ok1 || !ok2 {
			t.Fatalf("%s: valuation failed", term.Place.describe())
		}
		if vf != vg {
			t.Errorf("%s: v(f) = %d but v(y-1) = %d", term.Place.describe(), vf, vg)
		}
		if vf != term.Mult {
			t.Errorf("%s: v(f) = %d, want D(P) = %d", term.Place.describe(), vf, term.Mult)
		}
	}

	// f/(y−1) ∈ K*, not string equality.
	ratio, ok := constantRatioOfAlgebraicFunctions(f, g, ext)
	if !ok {
		t.Fatalf("f is not a constant multiple of y-1: f = %s", f.Rep)
	}
	t.Logf("f = (%s)*(y-1)", ratio.RatString())
	if ratio.Sign() == 0 {
		t.Fatal("ratio is zero")
	}
}

// TestDirectPrincipalGenerator_MixedRejectsWrongDivisor is the negative control: a divisor that
// is NOT principal must be declined, never satisfied by an uncertified function.
func TestDirectPrincipalGenerator_MixedRejectsWrongDivisor(t *testing.T) {
	ext := cubicFermatExt(t)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis: %v", err)
	}
	const terms = 24
	infBrs, _ := computeInfiniteBranches(ext, terms)
	finBrs, _ := computeFiniteBranches(ext, new(big.Rat), terms)

	// 1·(0,1) − Q_0 has weighted degree 1 − 1 = 0 but is NOT principal: a single point minus a
	// single point on a genus-1 curve is principal only when the points coincide.
	var D []localDivisorTerm
	for i, b := range finBrs {
		if b.ResDeg == 1 {
			D = append(D, localDivisorTerm{Place: finitePlaceLocal{br: b, idx: i}, Mult: 1})
		}
	}
	for i, b := range infBrs {
		if b.ResDeg == 1 {
			D = append(D, localDivisorTerm{Place: infinitePlaceLocal{br: b, idx: i}, Mult: -1})
		}
	}
	if deg := localDivisorDegree(D); deg != 0 {
		t.Fatalf("control divisor degree = %d, want 0", deg)
	}
	if f, rep, ok := directPrincipalGenerator(ext, basis, D, nil, 4, terms); ok {
		t.Fatalf("non-principal divisor accepted: f = %s (%s)", f.Rep, rep)
	}
}
