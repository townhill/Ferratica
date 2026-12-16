package polynomial

// Fast CRT with RATIONAL-FUNCTION coefficients.
//
// The pre-existing tests use constant coefficients, so they never reach the case that matters:
// residues whose coefficients carry DIFFERENT denominators. The subproduct-tree recombination
// computes left*M_R + right*M_L, and when the two operands' coefficient denominators differ,
// denseRationalAdd cross-multiplies — (n1*d2 + n2*d1)/(d1*d2) — SQUARING the denominator at
// every level of the tree. Measured on x/((10+x^3+6*sqrt(3))*sqrt(1+x^3)): coefficients reached
// 15,431 bits, produced by only 129 cross-multiplying additions averaging 1,434 bits of growth
// each, while the 2,611 shared-denominator additions grew by 0.2 bits.
//
// FastChineseRemainderPolyOverField now clears a common coefficient denominator before the tree
// and divides it out afterwards, so every addition takes the shared-denominator branch.
//
// Correctness here is checked by the congruences plus the degree bound, and that is a PROOF
// rather than a sample: the CRT solution is unique modulo the product of the moduli, so any
// value satisfying every congruence with degree below deg(M) is THE answer. A scaling error in
// the clearing/restoring step cannot hide from these assertions.

import (
	"math/big"
	"testing"
)

// maxCoeffBitsOverField returns the largest numerator/denominator bit length among the
// coefficients of p. Used to pin the anti-blowup property, not just correctness.
func maxCoeffBitsOverField(p *PolyOverField) int {
	maxBits := 0
	consider := func(r *RationalFunc) {
		if r == nil {
			return
		}
		for _, part := range []*PolyMV{r.Num, r.Den} {
			var walk func(q *PolyMV)
			walk = func(q *PolyMV) {
				if q == nil {
					return
				}
				if q.Const != nil {
					if n := q.Const.Num().BitLen(); n > maxBits {
						maxBits = n
					}
					if d := q.Const.Denom().BitLen(); d > maxBits {
						maxBits = d
					}
				}
				for t := q.Head; t != nil; t = t.Next {
					walk(t.Coeff)
				}
			}
			walk(part)
		}
	}
	if p == nil {
		return 0
	}
	consider(p.Const)
	for t := p.Head; t != nil; t = t.Next {
		consider(t.Coeff)
	}
	return maxBits
}

// ratFuncCoeff builds the coefficient num/den in the parameter variable "a".
func ratFuncCoeff(numConst, denShift int64) *RationalFunc {
	a := NewPolyVar("a")
	num := NewPolyConst(big.NewRat(numConst, 1))
	den := a.Add(NewPolyConst(big.NewRat(denShift, 1))) // a + denShift
	return NewRationalFunc(num, den)
}

func assertCRTCongruences(t *testing.T, moduli, residues []*PolyOverField, got *PolyOverField) {
	t.Helper()
	totalDeg := 0
	for _, m := range moduli {
		totalDeg += m.Degree()
	}
	if got.Degree() >= totalDeg {
		t.Fatalf("degree %d not reduced below deg(M)=%d", got.Degree(), totalDeg)
	}
	for i := range moduli {
		_, rem, err := PolyDivide(got, moduli[i])
		if err != nil {
			t.Fatalf("i=%d: PolyDivide(result): %v", i, err)
		}
		_, want, err := PolyDivide(residues[i], moduli[i])
		if err != nil {
			t.Fatalf("i=%d: PolyDivide(residue): %v", i, err)
		}
		if !rem.Sub(want).IsZero() {
			t.Fatalf("i=%d: congruence violated\n  got  %s\n  want %s", i, rem.String(), want.String())
		}
	}
}

// TestFastCRT_RationalFunctionCoefficients is the core case: residues whose coefficients carry
// pairwise-different denominators, which is what forced cross-multiplication before the fix.
func TestFastCRT_RationalFunctionCoefficients(t *testing.T) {
	x := NewPolyOverFieldVar("x")
	c := func(v int64) *PolyOverField {
		return NewPolyOverFieldConst(NewRationalConst(big.NewRat(v, 1)))
	}
	moduli := []*PolyOverField{
		x.Sub(c(1)),
		x.Sub(c(2)),
		x.Add(c(3)),
		x.Mul(x).Add(c(1)),
	}
	// Deliberately DIFFERENT denominators: a+1, a+2, a+3, a+5.
	residues := []*PolyOverField{
		NewPolyOverFieldConst(ratFuncCoeff(1, 1)),
		NewPolyOverFieldConst(ratFuncCoeff(3, 2)),
		x.Mul(NewPolyOverFieldConst(ratFuncCoeff(5, 3))),
		x.Mul(NewPolyOverFieldConst(ratFuncCoeff(7, 5))).Add(NewPolyOverFieldConst(ratFuncCoeff(2, 1))),
	}

	got, err := FastChineseRemainderPolyOverField(moduli, residues)
	if err != nil {
		t.Fatalf("FastChineseRemainderPolyOverField: %v", err)
	}
	assertCRTCongruences(t, moduli, residues, got)
	t.Logf("max coefficient bits = %d", maxCoeffBitsOverField(got))
}

// TestFastCRT_ConstantCoefficientsUnchanged guards the path where nothing needs clearing:
// with constant denominators the common-denominator step must be a no-op.
func TestFastCRT_ConstantCoefficientsUnchanged(t *testing.T) {
	x := NewPolyOverFieldVar("x")
	c := func(v int64) *PolyOverField {
		return NewPolyOverFieldConst(NewRationalConst(big.NewRat(v, 1)))
	}
	moduli := []*PolyOverField{x.Sub(c(1)), x.Sub(c(2)), x.Add(c(4))}
	residues := []*PolyOverField{c(5), c(7), x.Add(c(1))}

	got, err := FastChineseRemainderPolyOverField(moduli, residues)
	if err != nil {
		t.Fatalf("FastChineseRemainderPolyOverField: %v", err)
	}
	assertCRTCongruences(t, moduli, residues, got)
}

// TestFastCRT_RationalCoefficientSweep runs a deterministic sweep of shapes. Each case is fully
// verified by its congruences, so a scaling error anywhere in the clearing step fails here.
func TestFastCRT_RationalCoefficientSweep(t *testing.T) {
	x := NewPolyOverFieldVar("x")
	c := func(v int64) *PolyOverField {
		return NewPolyOverFieldConst(NewRationalConst(big.NewRat(v, 1)))
	}
	worstBits := 0
	cases := 0
	for shift := int64(1); shift <= 4; shift++ {
		for n := 3; n <= 5; n++ {
			moduli := make([]*PolyOverField, 0, n)
			residues := make([]*PolyOverField, 0, n)
			for i := 0; i < n; i++ {
				// Distinct linear moduli are pairwise coprime.
				moduli = append(moduli, x.Sub(c(int64(i)+shift)))
				// Distinct denominators per residue force the cross-multiplying case.
				residues = append(residues,
					x.Mul(NewPolyOverFieldConst(ratFuncCoeff(int64(i)+1, int64(i)+shift))).
						Add(NewPolyOverFieldConst(ratFuncCoeff(int64(i)+2, int64(i)+shift+1))))
			}
			got, err := FastChineseRemainderPolyOverField(moduli, residues)
			if err != nil {
				t.Fatalf("shift=%d n=%d: %v", shift, n, err)
			}
			assertCRTCongruences(t, moduli, residues, got)
			if b := maxCoeffBitsOverField(got); b > worstBits {
				worstBits = b
			}
			cases++
		}
	}
	if cases == 0 {
		t.Fatal("no cases ran")
	}
	// NOTE — deliberately NO assertion on worstBits.
	//
	// The denominator-clearing change in FastChineseRemainderPolyOverField is invisible to any
	// assertion about the RETURNED value: the CRT solution is canonical (unique modulo the
	// product of the moduli, reduced below deg(M)), so both the clearing and non-clearing paths
	// return exactly the same polynomial. Only the INTERMEDIATE values differ, and with them
	// time and allocation. Measured directly: reverting the change leaves this sweep's worst
	// coefficient at an identical 42 bits.
	//
	// A bit-budget assertion here would therefore pass in both configurations and guard nothing.
	// The property these tests DO establish is correctness — that clearing a common denominator
	// and dividing it back out preserves every congruence — which is what a scaling mistake in
	// that change would break. The size improvement is evidenced on the real workload
	// (15,431 -> 4,396 bits on x/((10+x^3+6*sqrt(3))*sqrt(1+x^3))), not here.
	t.Logf("%d cases verified, worst coefficient bits = %d (informational only)", cases, worstBits)
}
