package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Regression for the interpolation degree-drop bug in the Trager residue polynomial.
//
// computeResiduePolynomialFromNormInterpolation computes R(z) = Res_x(Norm(A − z·D′), denom) by
// exact interpolation at z = 0..bound. The interpolated object is ONE fixed polynomial in z, so
// when the x-degree of the specialized norm N(x,k) drops below the generic x-degree at a node
// (e.g. z=0 collapsing Norm(A) to a constant), the specialized resultant must be rescaled by
// lc(denom)^(genericDeg − deg N_k); otherwise that node is inconsistently scaled and the
// interpolated R(z) is corrupted.
//
// Fixture: y³ = x²−2, f = (4/3)/(x²−2) — simple poles exactly at the two (totally ramified,
// e=3) places over x=±√2 with residues ±√2, so the true residue polynomial is
// R(z) ∝ (16−72z²)³ (roots ±√2/3 = residue/e, each with branch multiplicity 3). Before the fix
// the k=0 node was 64² instead of lc(denom)³·64² and R(z) came out with spurious odd powers;
// downstream, the classical Rothstein–Trager construction then built a wrong log argument that
// only the caller's derivative gate stopped.

func cubicRamifiedFixture(t *testing.T) (*AlgebraicFunction, *IntegralBasis, *polynomial.DiffOperator) {
	t.Helper()
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	x := polynomial.NewPolyVar("x")
	M := x.Mul(x).Sub(polynomial.NewPolyConst(big.NewRat(2, 1)))
	mRF := polynomial.NewRationalFunc(M, polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 3).
		Add(polynomial.NewPolyOverFieldConst(mRF.Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("basis: %v", err)
	}
	den := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(4, 3)), M)
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(den), ext)
	return f, basis, polynomial.CreateBaseDiffOperator("x")
}

// TestResiduePolynomialDegreeDrop_EvenSymmetry pins the corrected residue polynomial itself:
// R(z) for the fixture must be even in z (residues come in ± pairs), with the squarefree
// factorization containing the orbit factor with roots ±√2/3 (i.e. z² − 2/9 up to constant).
func TestResiduePolynomialDegreeDrop_EvenSymmetry(t *testing.T) {
	f, basis, D := cubicRamifiedFixture(t)

	// Reproduce IntegrateLogPart's inputs: denom = 3x²−6 (f's monic-cleared denominator on the
	// base), A = f·denom = 4/3·3 = 4.
	denom := polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalConst(big.NewRat(3, 1)), 2).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(6, 1))))
	dMV := polyOverFieldToPolyMV(denom)
	A := f.Scale(polynomial.NewRationalFunc(dMV, polynomial.NewPolyConst(big.NewRat(1, 1))))

	_, Rz, err := computeResiduePolynomialFromNormInterpolation(A, denom, basis, D, nil)
	if err != nil {
		t.Fatalf("residue polynomial: %v", err)
	}
	if Rz == nil || Rz.Degree() != 6 {
		t.Fatalf("R(z) degree = %v, want 6 (norm degree 3 × denominator degree 2)", Rz)
	}
	// Even symmetry: every odd-power coefficient must vanish exactly.
	for term := Rz.Head; term != nil; term = term.Next {
		if term.Exp%2 != 0 && term.Coeff != nil && !term.Coeff.IsZero() {
			t.Fatalf("R(z) has a spurious odd-power term z^%d (%s): degree-drop node scaling is broken:\n%s",
				term.Exp, term.Coeff.String(), Rz.String())
		}
	}
	// The squarefree orbit factor must have roots ±√2/3: z² − 2/9 (monic).
	factors, err := factorResiduePolynomial(Rz)
	if err != nil {
		t.Fatalf("factor: %v", err)
	}
	found := false
	for _, fac := range factors {
		if fac.Degree() != 2 {
			continue
		}
		coeffs, deg, ok, _ := monicConstantCoefficientsForTest(fac)
		if !ok || deg != 2 {
			continue
		}
		c0 := coeffs[0]
		if c0 != nil && c0.Cmp(big.NewRat(-2, 9)) == 0 {
			found = true
		}
	}
	if !found {
		t.Fatalf("expected orbit factor z²−2/9 (residues ±√2/3 = ±√2/e, e=3) in %v", factors)
	}
}

// monicConstantCoefficientsForTest normalizes a constant-coefficient PolyOverField to monic
// rational coefficients (test-local mirror of the polynomial-package helper).
func monicConstantCoefficientsForTest(p *polynomial.PolyOverField) (map[int]*big.Rat, int, bool, string) {
	if p == nil || p.IsZero() || p.Degree() < 1 {
		return nil, 0, false, "degenerate"
	}
	lc := p.LeadingCoeff()
	if lc == nil {
		return nil, 0, false, "no lc"
	}
	coeffs := map[int]*big.Rat{}
	get := func(rf *polynomial.RationalFunc) *big.Rat {
		if rf == nil || rf.Num == nil || rf.Num.Const == nil {
			return nil
		}
		if rf.Den != nil && !rf.Den.IsOne() {
			return nil
		}
		return rf.Num.Const
	}
	lcRat := get(lc)
	if lcRat == nil || lcRat.Sign() == 0 {
		return nil, 0, false, "non-constant lc"
	}
	for tm := p.Head; tm != nil; tm = tm.Next {
		c := get(tm.Coeff)
		if c == nil {
			return nil, 0, false, "non-constant coeff"
		}
		coeffs[tm.Exp] = new(big.Rat).Quo(c, lcRat)
	}
	if p.Const != nil && !p.Const.IsZero() {
		c := get(p.Const)
		if c == nil {
			return nil, 0, false, "non-constant const"
		}
		coeffs[0] = new(big.Rat).Quo(c, lcRat)
	}
	return coeffs, p.Degree(), true, ""
}

// TestRamifiedResidueLogPart_EndToEnd drives the full production entry point: the integral of
// f = (4/3)/(x²−2) over y³=x²−2 is elementary with primitive (√2/3)·log((x−√2)/(x+√2)), and
// IntegrateWithField must return exactly one verified RootSum log term (the caller's exact
// derivative gate for degree ≥ 3 towers must accept it).
func TestRamifiedResidueLogPart_EndToEnd(t *testing.T) {
	f, basis, D := cubicRamifiedFixture(t)
	res, err := IntegrateWithField(f, basis, D, nil)
	if err != nil {
		t.Fatalf("IntegrateWithField: %v", err)
	}
	if res == nil || !res.IsElementary {
		t.Fatalf("expected elementary result, got %+v", res)
	}
	if len(res.LogTerms) != 1 {
		t.Fatalf("expected exactly 1 log term, got %d", len(res.LogTerms))
	}
	verified, mismatch, verr := verifyLogPartDerivative(f, res.LogTerms, basis, D)
	if verr != nil || !verified || mismatch {
		t.Fatalf("returned log part failed exact derivative verification: verified=%v mismatch=%v err=%v",
			verified, mismatch, verr)
	}
}

// TestRamifiedResidueLogPart_Family covers scale/constant variations of the same ramified
// family (residues c·√d at the y=0 places of y³=x²−d): each must integrate elementarily with an
// exactly verified log part — no wrong-argument construction, no unsound decline.
func TestRamifiedResidueLogPart_Family(t *testing.T) {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	for _, c := range []struct {
		name string
		d    int64 // radicand shift: y³ = x²−d
		num  *big.Rat
	}{
		{"scaled numerator", 2, big.NewRat(2, 1)},
		{"d=3 curve", 3, big.NewRat(4, 3)},
		{"negative numerator", 2, big.NewRat(-4, 3)},
	} {
		c := c
		t.Run(c.name, func(t *testing.T) {
			x := polynomial.NewPolyVar("x")
			M := x.Mul(x).Sub(polynomial.NewPolyConst(big.NewRat(c.d, 1)))
			mRF := polynomial.NewRationalFunc(M, polynomial.NewPolyConst(big.NewRat(1, 1)))
			minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 3).
				Add(polynomial.NewPolyOverFieldConst(mRF.Neg()))
			ext := NewAlgebraicExtension(minPoly, "x", "y")
			basis, err := ComputeIntegralBasis(ext)
			if err != nil {
				t.Fatalf("basis: %v", err)
			}
			D := polynomial.CreateBaseDiffOperator("x")
			f := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(
				polynomial.NewRationalFunc(polynomial.NewPolyConst(c.num), M)), ext)

			res, err := IntegrateWithField(f, basis, D, nil)
			if err != nil {
				t.Fatalf("IntegrateWithField: %v", err)
			}
			if res == nil || !res.IsElementary || len(res.LogTerms) == 0 {
				t.Fatalf("expected elementary log part, got %+v", res)
			}
			verified, mismatch, verr := verifyLogPartDerivative(f, res.LogTerms, basis, D)
			if verr != nil || !verified || mismatch {
				t.Fatalf("log part failed exact verification: verified=%v mismatch=%v err=%v", verified, mismatch, verr)
			}
		})
	}
}
