package polynomial

import (
	"math/big"
	"testing"
)

// Ferratica-atqx: quadratic Hensel lifting must produce exactly the lift the linear
// routine does, only in O(log k) stages instead of O(k).

func henselTestPoly(roots []int64) *PolyInt {
	f := &PolyInt{Coeffs: []*big.Int{big.NewInt(1)}}
	for _, r := range roots {
		f = mulPolyInt(f, &PolyInt{Coeffs: []*big.Int{big.NewInt(-r), big.NewInt(1)}})
	}
	return f
}

// henselTestBigPoly is a product of distinct linear factors with large roots: recombination is
// free (every size-1 subset succeeds at once), so the lift dominates the cost.
func henselTestBigPoly(bits, count int) *PolyInt {
	f := &PolyInt{Coeffs: []*big.Int{big.NewInt(1)}}
	base := new(big.Int).Lsh(big.NewInt(1), uint(bits))
	for i := 1; i <= count; i++ {
		root := new(big.Int).Add(base, big.NewInt(int64(i)))
		f = mulPolyInt(f, &PolyInt{Coeffs: []*big.Int{new(big.Int).Neg(root), big.NewInt(1)}})
	}
	return f
}

// henselTestSetup mirrors the prime/bound choice the factorization entry point makes.
func henselTestSetup(f *PolyInt) (*big.Int, []*PolyModP, int, *big.Int, bool) {
	p, fModP, err := chooseGoodPrime(f)
	if err != nil {
		return nil, nil, 0, nil, false
	}
	factorsModP, err := CantorZassenhaus(fModP, p)
	if err != nil || len(factorsModP) < 2 {
		return nil, nil, 0, nil, false
	}
	target := new(big.Int).Mul(landauBound(f), big.NewInt(2))
	target.Mul(target, new(big.Int).Abs(f.LeadingCoeff()))
	k := 1
	pk := new(big.Int).Set(p)
	for pk.Cmp(target) < 0 {
		pk.Mul(pk, p)
		k++
	}
	return p, factorsModP, k, pk, true
}

func henselFactorsAgreeModPk(t *testing.T, a, b []*PolyInt, pk *big.Int) bool {
	t.Helper()
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		x, y := reduceCentered(a[i], pk), reduceCentered(b[i], pk)
		if x.Degree() != y.Degree() {
			return false
		}
		for j := 0; j <= x.Degree(); j++ {
			p, q := x.Coeffs[j], y.Coeffs[j]
			if p == nil {
				p = new(big.Int)
			}
			if q == nil {
				q = new(big.Int)
			}
			if p.Cmp(q) != 0 {
				return false
			}
		}
	}
	return true
}

// TestHenselQuadraticMatchesLinear is the central check. The Hensel lift is unique modulo pk, so
// the two routines must agree there. They are compared MODULO pk rather than coefficient by
// coefficient because the linear routine accumulates unreduced integers while the quadratic one
// returns centered residues -- congruent, differently written.
func TestHenselQuadraticMatchesLinear(t *testing.T) {
	cases := [][]int64{
		{1, 2, 3},
		{1, -2, 5, 7},
		{11, 13, 17, 19, 23},
		{100, 201, 302, 403},
		{1, 2, 3, 4, 5, 6, 7, 8},
		{-3, -5, 7, 11, -13},
		{1000003, 1000033, 1000037},
	}
	for _, roots := range cases {
		f := henselTestPoly(roots)
		p, factorsModP, k, pk, ok := henselTestSetup(f)
		if !ok {
			continue
		}
		lin, errL := henselLiftMetered(f, factorsModP, p, k, pk, nil)
		if errL != nil {
			t.Fatalf("roots %v: linear lift failed: %v", roots, errL)
		}
		quad, errQ := henselLiftQuadratic(f, factorsModP, p, pk, nil)
		if errQ != nil {
			t.Fatalf("roots %v: quadratic lift failed: %v", roots, errQ)
		}
		if !henselFactorsAgreeModPk(t, lin, quad, pk) {
			t.Fatalf("roots %v: quadratic lift disagrees with the linear lift modulo pk", roots)
		}
	}
}

// TestHenselQuadraticMatchesLinearAtLargeCoefficients covers the regime the change exists for,
// where k is in the hundreds and the linear lift pays for every stage.
func TestHenselQuadraticMatchesLinearAtLargeCoefficients(t *testing.T) {
	for _, bits := range []int{32, 64, 128} {
		f := henselTestBigPoly(bits, 8)
		p, factorsModP, k, pk, ok := henselTestSetup(f)
		if !ok {
			t.Fatalf("bits %d: setup failed", bits)
		}
		if k < 50 {
			t.Fatalf("bits %d: k = %d is too small to exercise the doubling path", bits, k)
		}
		lin, errL := henselLiftMetered(f, factorsModP, p, k, pk, nil)
		if errL != nil {
			t.Fatalf("bits %d: linear lift failed: %v", bits, errL)
		}
		quad, errQ := henselLiftQuadratic(f, factorsModP, p, pk, nil)
		if errQ != nil {
			t.Fatalf("bits %d: quadratic lift failed: %v", bits, errQ)
		}
		if !henselFactorsAgreeModPk(t, lin, quad, pk) {
			t.Fatalf("bits %d (k=%d): quadratic lift disagrees with the linear lift modulo pk",
				bits, k)
		}
	}
}

// TestHenselQuadraticReachesTheTargetModulus: undershooting the target breaks reconstruction, so
// the doubling loop must not stop early. Overshooting is safe and expected.
func TestHenselQuadraticReachesTheTargetModulus(t *testing.T) {
	f := henselTestBigPoly(64, 6)
	p, factorsModP, _, pk, ok := henselTestSetup(f)
	if !ok {
		t.Fatalf("setup failed")
	}
	lifted, err := henselLiftQuadratic(f, factorsModP, p, pk, nil)
	if err != nil {
		t.Fatalf("%v", err)
	}
	// The product of the lifted factors must reproduce f modulo pk.
	prod := &PolyInt{Coeffs: []*big.Int{big.NewInt(1)}}
	for _, g := range lifted {
		prod = mulPolyInt(prod, g)
	}
	// f is monic here, so no leading-coefficient scaling is involved.
	diff := subPolyIntMod(f, prod, pk)
	if diff.Degree() >= 0 {
		t.Fatalf("product of the lifted factors does not reproduce f modulo pk "+
			"(residual degree %d); the lift stopped short of the target", diff.Degree())
	}
}

// TestHenselQuadraticEndToEndFactorization checks the wired-in path: the factorization itself must
// stay correct, which is what the lift ultimately serves.
func TestHenselQuadraticEndToEndFactorization(t *testing.T) {
	cases := [][]int64{
		{2, 3, 5, 7, 11},
		{-1, 4, -9, 16},
		{1000003, 1000033, 1000037, 1000039},
	}
	for _, roots := range cases {
		f := henselTestPoly(roots)
		got, err := FactorUnivariateQ(intPolyToRational(f, "x"))
		if err != nil {
			t.Fatalf("roots %v: %v", roots, err)
		}
		if len(got) != len(roots) {
			t.Fatalf("roots %v: got %d factors, want %d", roots, len(got), len(roots))
		}
		prod := NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1)))
		for _, g := range got {
			prod = prod.Mul(g)
		}
		if !prod.Sub(intPolyToRational(f, "x")).IsZero() {
			t.Fatalf("roots %v: the product of the returned factors is not the input", roots)
		}
	}
}
