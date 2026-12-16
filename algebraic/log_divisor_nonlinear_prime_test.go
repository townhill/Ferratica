package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"strings"
	"testing"
)

func buildY2MinusX2Plus2Extension(t *testing.T) (*AlgebraicExtension, *IntegralBasis, *polynomial.PolyOverField) {
	t.Helper()

	x := polynomial.NewPolyOverFieldVar("x")
	x2Plus2 := x.Mul(x).Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(2, 1))))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(x2Plus2.ToPolyMV().Neg(), polynomial.NewPolyConst(big.NewRat(1, 1)))))

	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}

	prime := x.Mul(x).Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
	return ext, basis, prime
}

func branchIndexForPrime(div *Divisor, prime *polynomial.PolyOverField) (int, int) {
	if div == nil || prime == nil {
		return -1, 0
	}
	idx := -1
	count := 0
	for pl := range div.Coeffs {
		if !pl.IsFinite() || pl.Prime == nil {
			continue
		}
		if pl.Prime.String() != prime.String() {
			continue
		}
		count++
		if idx < 0 {
			idx = pl.BranchIdx
		}
	}
	return idx, count
}

func TestResidueDivisorWithPuiseux_NonlinearPrimeDistinguishesBranches(t *testing.T) {
	ext, basis, prime := buildY2MinusX2Plus2Extension(t)

	DPrime := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	D := polynomial.CreateBaseDiffOperator(ext.BaseVar)
	c := polynomial.NewRationalZero()

	one := polynomial.NewRationalOne()
	minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))

	Aminus := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial(ext.ExtVar, one, 1).Add(polynomial.NewPolyOverFieldConst(minusOne)),
		ext,
	)
	Aplus := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial(ext.ExtVar, one, 1).Add(polynomial.NewPolyOverFieldConst(one)),
		ext,
	)

	divMinus, err := residueDivisorWithPuiseux(Aminus, DPrime, prime, basis, c, D)
	if err != nil {
		t.Fatalf("residueDivisorWithPuiseux(y-1) failed: %v", err)
	}
	divPlus, err := residueDivisorWithPuiseux(Aplus, DPrime, prime, basis, c, D)
	if err != nil {
		t.Fatalf("residueDivisorWithPuiseux(y+1) failed: %v", err)
	}

	idxMinus, countMinus := branchIndexForPrime(divMinus, prime)
	idxPlus, countPlus := branchIndexForPrime(divPlus, prime)
	if countMinus != 1 || countPlus != 1 {
		t.Fatalf("expected one branch place each above %s, got counts minus=%d plus=%d", prime, countMinus, countPlus)
	}
	if idxMinus == idxPlus {
		t.Fatalf("expected different branch indices for y-1 vs y+1 above nonlinear prime; both were %d", idxMinus)
	}
}

func TestValuationAtPlaceWithPuiseux_NonlinearPrimeUsesBranchIndex(t *testing.T) {
	ext, basis, prime := buildY2MinusX2Plus2Extension(t)

	one := polynomial.NewRationalOne()
	minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
	f := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial(ext.ExtVar, one, 1).Add(polynomial.NewPolyOverFieldConst(minusOne)),
		ext,
	)

	val0, err := valuationAtPlaceWithPuiseux(f, Place{Kind: PlaceFinite, Prime: prime, BranchIdx: 0}, basis)
	if err != nil {
		t.Fatalf("valuationAtPlaceWithPuiseux(branch0) failed: %v", err)
	}
	val1, err := valuationAtPlaceWithPuiseux(f, Place{Kind: PlaceFinite, Prime: prime, BranchIdx: 1}, basis)
	if err != nil {
		t.Fatalf("valuationAtPlaceWithPuiseux(branch1) failed: %v", err)
	}

	// Branches above x^2+1 correspond to y=1 and y=-1 in the residue field.
	// For f=y-1, one branch has valuation 1 and the other 0.
	if !((val0 == 1 && val1 == 0) || (val0 == 0 && val1 == 1)) {
		t.Fatalf("expected branch valuations {1,0} for y-1 above %s; got val0=%d val1=%d", prime, val0, val1)
	}
}

func TestFinitePrimeBranchesCarryResidueFieldCertificates(t *testing.T) {
	ext, _, prime := buildY2MinusX2Plus2Extension(t)

	branches, err := finitePrimeBranchesFromResidueField(ext, prime)
	if err != nil {
		t.Fatalf("finitePrimeBranchesFromResidueField failed: %v", err)
	}
	if len(branches) != 2 {
		t.Fatalf("expected two residue-field branches above %s, got %d", prime, len(branches))
	}

	for i, branch := range branches {
		if branch.Certificate == nil {
			t.Fatalf("branch %d has no residue-field certificate", i)
		}
		cert := branch.Certificate
		if cert.Prime == nil || cert.Factor == nil {
			t.Fatalf("branch %d certificate missing prime/factor: %+v", i, cert)
		}
		if cert.Ramification != branch.Ramification || cert.Ramification != 1 {
			t.Fatalf("branch %d ramification certificate mismatch: cert=%d branch=%d", i, cert.Ramification, branch.Ramification)
		}
		if !cert.CheckedDivisibility || !cert.DividesReducedMinimalPolynomial {
			t.Fatalf("branch %d certificate did not record exact divisibility: %+v", i, cert)
		}
		if len(cert.SourceCitations) == 0 || !strings.Contains(cert.SourceCitations[0], "Trager/images/Chapter 5/page_274.png") {
			t.Fatalf("branch %d certificate missing Trager finite-place citation: %+v", i, cert.SourceCitations)
		}

		minPolyMod, err := reducePolyOverFieldCoeffModPrime(ext.MinimalPoly, prime)
		if err != nil {
			t.Fatalf("reduce minpoly mod prime failed: %v", err)
		}
		_, rem, err := polynomial.PolyDivideInKFull(minPolyMod, cert.Factor, cert.Prime, cert.Prime.Var, ext.ExtVar)
		if err != nil {
			t.Fatalf("branch %d certified factor division errored: %v", i, err)
		}
		if rem == nil || !rem.IsZero() {
			t.Fatalf("branch %d certified factor does not divide reduced minimal polynomial; remainder=%v", i, rem)
		}
	}
}

func TestValuationAtCertifiedResidueFieldBranchRejectsUncertifiedFactor(t *testing.T) {
	ext, _, prime := buildY2MinusX2Plus2Extension(t)

	branches, err := finitePrimeBranchesFromResidueField(ext, prime)
	if err != nil || len(branches) == 0 {
		t.Fatalf("finitePrimeBranchesFromResidueField failed: branches=%d err=%v", len(branches), err)
	}

	f := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), 1)
	_, err = valuationAtCertifiedResidueFieldBranch(ext, f, &ResidueFieldBranchCertificate{
		Prime:        prime,
		Factor:       branches[0].Factor,
		Ramification: branches[0].Ramification,
	})
	if err == nil {
		t.Fatalf("expected uncertified residue-field branch to be rejected")
	}
}
