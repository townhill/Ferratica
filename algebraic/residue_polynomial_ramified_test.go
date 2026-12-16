package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Phase 4F regressions: the finite residue-polynomial certificate at RAMIFIED support.
//
// Scaling law (validated against the production Trager pipeline): at a place with ramification
// index e, formula (7) sees the e coincident y-branches once each, so R(Z) carries the root
// (A/D')(place) = (true residue)/e with multiplicity e. The rational-support path cross-checks
// this against the INDEPENDENT Puiseux residue; the nonlinear-support path reconstructs
// Norm(Z − A/D')^e from the certified branch factorization.

// ramifiedCertFixture builds y³ = x² + b·x (b ≠ 0: rational-support form, both roots of M give
// totally ramified places with RATIONAL branch coefficients when ±b are cubes) or, for b = −d
// negative "shift form", y³ = x² − d (irrational support x=±√d for non-square d: the
// nonlinear-prime branch path). A/denom has simple poles exactly at the places over M's roots.
func ramifiedCertFixture(t *testing.T, quadCoeff1 int64, constCoeff int64, num *big.Rat) (*AlgebraicFunction, *polynomial.PolyOverField, *IntegralBasis, *polynomial.DiffOperator) {
	t.Helper()
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	x := polynomial.NewPolyVar("x")
	M := x.Mul(x).Add(polynomial.NewPolyConst(big.NewRat(quadCoeff1, 1)).Mul(x)).
		Add(polynomial.NewPolyConst(big.NewRat(constCoeff, 1)))
	mRF := polynomial.NewRationalFunc(M, polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 3).
		Add(polynomial.NewPolyOverFieldConst(mRF.Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("basis: %v", err)
	}
	// A = numerator constant; denom = M (monic squarefree). The differential A/denom dx has
	// simple poles exactly at the totally ramified (e=3) places over the roots of M.
	A := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(num)), ext)
	denom := polynomial.NewPolyOverFieldMonomial("x", one, 2).
		Add(polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalConst(big.NewRat(quadCoeff1, 1)), 1)).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(constCoeff, 1))))
	return A, denom, basis, polynomial.CreateBaseDiffOperator("x")
}

// TestCertifyFiniteResiduePolynomial_RamifiedRationalSupport: y³=x²+8x, A/denom = (8/3)/(x²+8x).
// Places (x=0, y=0) and (x=−8, y=0) are totally ramified (e=3) with rational branch
// coefficients (c³=8 ⇒ c=2 and c³=−8 ⇒ c=−2); Puiseux residues are ±1 while formula (7)
// carries roots ±1/3 = residue/e, each with multiplicity 3. The certificate must accept and
// record the TRUE residues with their ramification indices.
func TestCertifyFiniteResiduePolynomial_RamifiedRationalSupport(t *testing.T) {
	A, denom, basis, D := ramifiedCertFixture(t, 8, 0, big.NewRat(8, 3))
	cert, err := CertifyFiniteResiduePolynomial(A, denom, basis, D, nil)
	if err != nil {
		t.Fatalf("certificate: %v", err)
	}
	if len(cert.Residues) != 2 || len(cert.RationalRamifications) != 2 {
		t.Fatalf("residues=%v rams=%v, want 2 ramified rational places", cert.Residues, cert.RationalRamifications)
	}
	want := map[string]bool{"1": false, "-1": false}
	for i, r := range cert.Residues {
		if _, ok := want[r.RatString()]; !ok {
			t.Fatalf("unexpected local residue %s (want ±1 = e·(A/D') with e=3)", r.RatString())
		}
		want[r.RatString()] = true
		if cert.RationalRamifications[i] != 3 {
			t.Fatalf("ramification[%d]=%d, want 3", i, cert.RationalRamifications[i])
		}
	}
	for k, seen := range want {
		if !seen {
			t.Fatalf("missing local residue %s", k)
		}
	}
	if cert.ResiduePolynomial == nil || cert.ResiduePolynomial.Degree() != 6 {
		t.Fatalf("R(z) degree=%v, want 6 ((z−1/3)³(z+1/3)³)", cert.ResiduePolynomial)
	}
}

// TestCertifyFiniteResiduePolynomial_RamifiedNonlinearSupport: y³=x²−2, A/denom = (4/3)/(x²−2).
// The support prime x²−2 is irreducible over Q and its single y-branch (y ≡ 0) is totally
// ramified (e=3): the branch contribution is Norm(Z−A/D')³ = (Z²−2/9)³. Previously this case was
// a typed decline ("requires Puiseux local-uniformizer scaling").
func TestCertifyFiniteResiduePolynomial_RamifiedNonlinearSupport(t *testing.T) {
	A, denom, basis, D := ramifiedCertFixture(t, 0, -2, big.NewRat(4, 3))
	cert, err := CertifyFiniteResiduePolynomial(A, denom, basis, D, nil)
	if err != nil {
		t.Fatalf("certificate: %v", err)
	}
	if len(cert.Branches) != 1 {
		t.Fatalf("branch certs=%d, want 1 (single totally ramified branch above x²−2)", len(cert.Branches))
	}
	br := cert.Branches[0]
	if br.Ramification != 3 {
		t.Fatalf("branch ramification=%d, want 3", br.Ramification)
	}
	if br.BranchPolynomial == nil || br.BranchPolynomial.Degree() != 2 {
		t.Fatalf("branch norm polynomial=%v, want degree 2 (Z²−2/9)", br.BranchPolynomial)
	}
	if cert.ResiduePolynomial == nil || cert.ResiduePolynomial.Degree() != 6 {
		t.Fatalf("R(z) degree=%v, want 6 ((Z²−2/9)³)", cert.ResiduePolynomial)
	}
	// Even symmetry of R(z): residues come in ± pairs.
	for term := cert.ResiduePolynomial.Head; term != nil; term = term.Next {
		if term.Exp%2 != 0 && term.Coeff != nil && !term.Coeff.IsZero() {
			t.Fatalf("R(z) has odd-power term z^%d: %s", term.Exp, cert.ResiduePolynomial.String())
		}
	}
}

// TestCertifyFiniteResiduePolynomial_MixedRamifiedFamily: scale/curve variations, plus the
// unramified regression guard (y²=x²+2 over the quadratic model keeps its original behavior via
// the existing Formula7 tests; here we vary the cubic ramified family).
func TestCertifyFiniteResiduePolynomial_MixedRamifiedFamily(t *testing.T) {
	for _, c := range []struct {
		name       string
		quadCoeff1 int64
		constCoeff int64
		num        *big.Rat
	}{
		{"b=27 rational support scaled", 27, 0, big.NewRat(2, 1)},
		{"b=-8 rational support", -8, 0, big.NewRat(1, 3)},
		{"d=3 nonlinear support", 0, -3, big.NewRat(1, 1)},
	} {
		c := c
		t.Run(c.name, func(t *testing.T) {
			A, denom, basis, D := ramifiedCertFixture(t, c.quadCoeff1, c.constCoeff, c.num)
			cert, err := CertifyFiniteResiduePolynomial(A, denom, basis, D, nil)
			if err != nil {
				t.Fatalf("certificate: %v", err)
			}
			if cert.ResiduePolynomial == nil || cert.ResiduePolynomial.Degree() != 6 {
				t.Fatalf("R(z) degree=%v, want 6", cert.ResiduePolynomial)
			}
		})
	}
}
