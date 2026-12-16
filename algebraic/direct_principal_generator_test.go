package algebraic

// Stage A: the direct principal-generator constructor must recover a tiny generator in the
// ORIGINAL coordinates, rather than manufacturing a larger one through the Weierstrass model.
//
// The reference case is div(x+y) = 2Q_0 − Q_1 − Q_2 on y³ = 1 − x³, verified independently in
// infinite_branch_test.go. A principal generator is unique only up to K*, so the acceptance
// criterion is div(f) = div(x+y), i.e. f/(x+y) ∈ K* — not syntactic equality with x+y.

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// divisorOfXPlusY builds 2Q_0 − Q_1 − Q_2 in the branch indexing of computeInfiniteBranches:
// +2 at the residue-degree-1 place, −1 at the residue-degree-2 place (which is Q_1 + Q_2 as a
// single place over ℚ).
func divisorOfXPlusY(t *testing.T, brs []*infiniteBranch) infinitePlaceDivisor {
	t.Helper()
	d := infinitePlaceDivisor{Mult: make([]int, len(brs))}
	for i, b := range brs {
		switch b.ResDeg {
		case 1:
			d.Mult[i] = 2
		case 2:
			d.Mult[i] = -1
		default:
			t.Fatalf("unexpected residue degree %d", b.ResDeg)
		}
	}
	return d
}

func TestDirectPrincipalGenerator_XPlusY(t *testing.T) {
	ext := cubicFermatExt(t)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis: %v", err)
	}
	brs, ok := computeInfiniteBranches(ext, 12)
	if !ok {
		t.Fatal("computeInfiniteBranches declined")
	}
	D := divisorOfXPlusY(t, brs)
	if deg := D.degree(brs); deg != 0 {
		t.Fatalf("test divisor has degree %d, want 0", deg)
	}

	f, rep, ok := directPrincipalGeneratorAtInfinity(ext, basis, D, 2)
	if !ok {
		t.Fatalf("direct construction declined: %s", rep)
	}
	t.Logf("report: %s", rep)
	t.Logf("f = %s", f.Rep)

	// ACCEPTANCE: div(f) = div(x+y), proven by exact valuations at every place of the support.
	// certifyDirectGeneratorAtInfinity already required this, so re-derive independently here.
	sum := algFuncXPlusY(ext)
	for i, br := range brs {
		vf, ok1 := valuationAtInfiniteBranch(f, br, ext.BaseVar, 12)
		vs, ok2 := valuationAtInfiniteBranch(sum, br, ext.BaseVar, 12)
		if !ok1 || !ok2 {
			t.Fatalf("P%d: valuation failed", i)
		}
		if vf != vs {
			t.Errorf("P%d: v(f) = %d but v(x+y) = %d", i, vf, vs)
		}
		if vf != D.Mult[i] {
			t.Errorf("P%d: v(f) = %d, want D(P) = %d", i, vf, D.Mult[i])
		}
	}

	// f/(x+y) must be a nonzero constant. Exactly: f = c·(x+y) for some c ∈ ℚ*, so comparing
	// f scaled by the ratio of any matching pair of coefficients must give the zero function.
	ratio, ok := constantRatioOfAlgebraicFunctions(f, sum, ext)
	if !ok {
		t.Fatalf("f is not a constant multiple of x+y: f = %s", f.Rep)
	}
	t.Logf("f = (%s)*(x+y)", ratio.RatString())
	if ratio.Sign() == 0 {
		t.Fatal("ratio is zero")
	}
	// The generator is tiny in the original coordinates: at most 2 terms, x-degree at most 1.
	if got := len(f.Rep.String()); got > 40 {
		t.Errorf("generator is not compact in the original coordinates: %q (%d chars)", f.Rep.String(), got)
	}
}

// constantRatioOfAlgebraicFunctions returns c with a = c·b when such a rational constant exists.
func constantRatioOfAlgebraicFunctions(a, b *AlgebraicFunction, ext *AlgebraicExtension) (*big.Rat, bool) {
	coeffs := func(f *AlgebraicFunction) map[int]*polynomial.RationalFunc {
		out := map[int]*polynomial.RationalFunc{}
		if f.Rep.Const != nil && !f.Rep.Const.IsZero() {
			out[0] = f.Rep.Const
		}
		for t := f.Rep.Head; t != nil; t = t.Next {
			if t.Coeff != nil && !t.Coeff.IsZero() {
				out[t.Exp] = t.Coeff
			}
		}
		return out
	}
	ca, cb := coeffs(a), coeffs(b)
	if len(ca) != len(cb) || len(ca) == 0 {
		return nil, false
	}
	var ratio *big.Rat
	for exp, av := range ca {
		bv, present := cb[exp]
		if !present {
			return nil, false
		}
		q := av.Div(bv).Simplify()
		r, ok := rationalFuncConstant(q)
		if !ok {
			return nil, false
		}
		if ratio == nil {
			ratio = r
		} else if ratio.Cmp(r) != 0 {
			return nil, false
		}
	}
	return ratio, ratio != nil
}

// TestDirectPrincipalGenerator_HigherMultiplicity exercises the constructor at multiplicity 4
// and above: div((x+y)^k) = 2k·Q_0 − k·(Q_1+Q_2).
func TestDirectPrincipalGenerator_HigherMultiplicity(t *testing.T) {
	ext := cubicFermatExt(t)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis: %v", err)
	}
	brs, ok := computeInfiniteBranches(ext, 40)
	if !ok {
		t.Fatal("computeInfiniteBranches declined")
	}
	sum := algFuncXPlusY(ext)
	target := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()), ext)
	for k := 1; k <= 3; k++ {
		target = target.Mul(sum)
		D := infinitePlaceDivisor{Mult: make([]int, len(brs))}
		for i, b := range brs {
			if b.ResDeg == 1 {
				D.Mult[i] = 2 * k
			} else {
				D.Mult[i] = -k
			}
		}
		f, rep, ok := directPrincipalGeneratorAtInfinity(ext, basis, D, 2*k)
		if !ok {
			t.Fatalf("k=%d (zero multiplicity %d): declined: %s", k, 2*k, rep)
		}
		t.Logf("k=%d mult=%d: %s -> %s", k, 2*k, rep, f.Rep)
		for i, br := range brs {
			v, ok := valuationAtInfiniteBranch(f, br, ext.BaseVar, 40)
			if !ok || v != D.Mult[i] {
				t.Errorf("k=%d P%d: v(f) = %d (ok=%v), want %d", k, i, v, ok, D.Mult[i])
			}
		}
	}
}
