package algebraic

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

func certSqrtExtension(radicand *polynomial.PolyMV) *AlgebraicExtension {
	y2 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	rat := polynomial.NewRationalFunc(radicand, polynomial.NewPolyConst(big.NewRat(1, 1)))
	return NewAlgebraicExtension(y2.Sub(polynomial.NewPolyOverFieldConst(rat)), "x", "y")
}

func certCubicExtension(radicand *polynomial.PolyMV) *AlgebraicExtension {
	y3 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 3)
	rat := polynomial.NewRationalFunc(radicand, polynomial.NewPolyConst(big.NewRat(1, 1)))
	return NewAlgebraicExtension(y3.Sub(polynomial.NewPolyOverFieldConst(rat)), "x", "y")
}

func TestCertifyPuiseuxPlace_RamifiedFiniteBranch(t *testing.T) {
	// y^2=x at x=0 has local parameter x=t^2 and y=±t. Trager's branch
	// index r is therefore 2, matching the certificate's ramification.
	ext := certSqrtExtension(polynomial.NewPolyVar("x"))
	places, err := ComputePuiseuxPlacesAbove(ext, polynomial.NewRationalZero())
	if err != nil {
		t.Fatalf("ComputePuiseuxPlacesAbove failed: %v", err)
	}
	if places == nil || len(places.Places) == 0 {
		t.Fatal("expected places above x=0")
	}
	for i, pl := range places.Places {
		cert, err := CertifyPuiseuxPlace(pl, 4)
		if err != nil {
			t.Fatalf("CertifyPuiseuxPlace branch %d failed: %v", i, err)
		}
		if cert.Ramification != 2 {
			t.Fatalf("branch %d ramification = %d, want 2", i, cert.Ramification)
		}
		if cert.CheckedVanishingOrder < 4 || cert.VanishingOrderLowerBound < 4 {
			t.Fatalf("branch %d certificate order too low: %+v", i, cert)
		}
		if !strings.Contains(cert.LocalParameter, "t^2") {
			t.Fatalf("branch %d local parameter missing t^2 convention: %q", i, cert.LocalParameter)
		}
	}
}

func TestCertifyPuiseuxPlace_UnramifiedConstantBranch(t *testing.T) {
	// y^2=x+1 has two unramified branches y=±1 at x=0. Extending and
	// certifying the branch prevents downstream code from treating branch
	// indices as heuristic array positions.
	ext := certSqrtExtension(polynomial.NewPolyVar("x").Add(polynomial.NewPolyConst(big.NewRat(1, 1))))
	places, err := ComputePuiseuxPlacesAbove(ext, polynomial.NewRationalZero())
	if err != nil {
		t.Fatalf("ComputePuiseuxPlacesAbove failed: %v", err)
	}
	if places == nil || len(places.Places) != 2 {
		t.Fatalf("expected two unramified branches, got %d", len(places.Places))
	}
	for i, pl := range places.Places {
		cert, err := CertifyPuiseuxPlace(pl, 3)
		if err != nil {
			t.Fatalf("CertifyPuiseuxPlace branch %d failed: %v", i, err)
		}
		if cert.Ramification != 1 {
			t.Fatalf("branch %d ramification = %d, want 1", i, cert.Ramification)
		}
	}
}

func TestCertifyPuiseuxPlace_InfinityBranchUsesReciprocalModel(t *testing.T) {
	ext := certSqrtExtension(polynomial.NewPolyVar("x"))
	places, err := ComputePuiseuxPlaceAtInfinity(ext)
	if err != nil {
		t.Fatalf("ComputePuiseuxPlaceAtInfinity failed: %v", err)
	}
	if places == nil || len(places.Places) == 0 {
		t.Fatal("expected infinity places")
	}
	for i, pl := range places.Places {
		cert, err := CertifyPuiseuxPlace(pl, 2)
		if err != nil {
			t.Fatalf("CertifyPuiseuxPlace infinity branch %d failed: %v", i, err)
		}
		if !cert.IsInfinity {
			t.Fatalf("branch %d certificate should be infinity: %+v", i, cert)
		}
		if !strings.Contains(cert.LocalParameter, "=1/t") {
			t.Fatalf("branch %d should record reciprocal infinity parameter, got %q", i, cert.LocalParameter)
		}
	}
}

func TestCertifyPuiseuxPlaceRejectsInvalidBranch(t *testing.T) {
	ext := certSqrtExtension(polynomial.NewPolyVar("x"))
	bad := &PuiseuxPlace{
		BasePoint: polynomial.NewRationalZero(),
		PuiseuxBranch: &PuiseuxSeries{
			Ramification: 1,
			InitialExp:   big.NewRat(0, 1),
			Coefficients: []*big.Rat{big.NewRat(1, 1)},
			NumTerms:     1,
		},
		Ramification: 1,
		Extension:    ext,
	}
	if _, err := CertifyPuiseuxPlace(bad, 2); err == nil {
		t.Fatal("expected invalid branch to fail certification")
	}
}

func TestPuiseuxConsumersRequireCertifiedBranch(t *testing.T) {
	ext := certSqrtExtension(polynomial.NewPolyVar("x"))
	bad := &PuiseuxPlace{
		BasePoint: polynomial.NewRationalZero(),
		PuiseuxBranch: &PuiseuxSeries{
			Ramification: 1,
			InitialExp:   big.NewRat(0, 1),
			Coefficients: []*big.Rat{big.NewRat(1, 1)},
			NumTerms:     1,
		},
		Ramification: 1,
		Extension:    ext,
	}

	y := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1), ext)
	if _, err := bad.PuiseuxValuation(y); err == nil {
		t.Fatal("expected PuiseuxValuation to reject an uncertifiable branch")
	}

	oneOverX := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), polynomial.NewPolyVar("x"))
	pole := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(oneOverX), ext)
	if _, err := bad.PuiseuxResidue(pole, polynomial.CreateBaseDiffOperator("x")); err == nil {
		t.Fatal("expected PuiseuxResidue to reject an uncertifiable branch")
	}
}

func TestPuiseuxValuationCertifiesToConstantBranchProbeDepth(t *testing.T) {
	// On y^3=1+x^2, the branch y=1 at x=0 has y-1 = (1/3)x^2+...
	// The exact constant-branch order code probes beyond the leading term, so
	// the branch certificate must be refreshed to that same depth before use.
	x := polynomial.NewPolyVar("x")
	radicand := x.Mul(x).Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
	ext := certCubicExtension(radicand)
	places, err := ComputePuiseuxPlacesAbove(ext, polynomial.NewRationalZero())
	if err != nil {
		t.Fatalf("ComputePuiseuxPlacesAbove failed: %v", err)
	}
	if places == nil || len(places.Places) == 0 {
		t.Fatal("expected at least one branch above x=0")
	}

	var branch *PuiseuxPlace
	for _, pl := range places.Places {
		if pl != nil && pl.PuiseuxBranch != nil && len(pl.PuiseuxBranch.Coefficients) > 0 &&
			pl.PuiseuxBranch.Coefficients[0] != nil && pl.PuiseuxBranch.Coefficients[0].Cmp(big.NewRat(1, 1)) == 0 {
			branch = pl
			break
		}
	}
	if branch == nil {
		t.Fatal("expected rational branch y=1 above x=0")
	}

	yMinusOne := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 1).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
	f := NewAlgebraicFunction(yMinusOne, ext)
	val, err := branch.PuiseuxValuation(f)
	if err != nil {
		t.Fatalf("PuiseuxValuation failed: %v", err)
	}
	if val != 2 {
		t.Fatalf("ord(y-1) at y=1 branch = %d, want 2", val)
	}
	if branch.Certificate == nil || branch.Certificate.CheckedVanishingOrder < 8 {
		t.Fatalf("valuation did not refresh certificate to probe depth: %+v", branch.Certificate)
	}
	if branch.PuiseuxBranch == nil || branch.PuiseuxBranch.NumTerms < 8 {
		t.Fatalf("valuation did not retain the certified extended branch: %+v", branch.PuiseuxBranch)
	}
}

func TestPuiseuxResidueCertifiesToSimplePoleDepth(t *testing.T) {
	// For y^2=x at x=0, x=t^2 and (1/x)dx has residue 2. Computing
	// that coefficient requires the ramified simple-pole local convention,
	// so the certificate should be refreshed beyond the leading-order gate.
	ext := certSqrtExtension(polynomial.NewPolyVar("x"))
	places, err := ComputePuiseuxPlacesAbove(ext, polynomial.NewRationalZero())
	if err != nil {
		t.Fatalf("ComputePuiseuxPlacesAbove failed: %v", err)
	}
	if places == nil || len(places.Places) == 0 {
		t.Fatal("expected places above x=0")
	}

	oneOverX := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), polynomial.NewPolyVar("x"))
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(oneOverX), ext)
	res, err := places.Places[0].PuiseuxResidue(f, polynomial.CreateBaseDiffOperator("x"))
	if err != nil {
		t.Fatalf("PuiseuxResidue failed: %v", err)
	}
	want := polynomial.NewRationalConst(big.NewRat(2, 1))
	if res == nil || !res.Sub(want).Simplify().IsZero() {
		t.Fatalf("residue of dx/x on ramified branch = %v, want %v", res, want)
	}
	if places.Places[0].Certificate == nil || places.Places[0].Certificate.CheckedVanishingOrder < 3 {
		t.Fatalf("residue did not refresh certificate to simple-pole depth: %+v", places.Places[0].Certificate)
	}
}
