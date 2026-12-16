package algebraic

import (
	"errors"
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// review 2026-10-29: on y^4 = x^2(x+1) the place over x = 0 is a branch place where A has a
// genuine pole (a_2 = 1/x). Trager Ch.5 §5.3 (printed p.277) builds the local block by a gcd that
// is only defined where A is regular, so a pole there is a DECLINE of that construction. It used
// to escape as a raw "substitution resulted in zero denominator" error that aborted the whole
// integration, bypassing the rescue chain of integrateLogPartCore.

// branchPlacePoleFixture builds y^4 = x^3 + x^2, A = y^2/x (pole at x = 0, and y^2 survives the
// §5.4 zero-residue test because 4 | 2·1 fails only for the y^1 and y^3 summands), D = x,
// D' = 1 and P(z) = z^2 - 1/4.
func branchPlacePoleFixture(t *testing.T) (*AlgebraicExtension, *IntegralBasis, *AlgebraicFunction, *polynomial.PolyOverField, *polynomial.PolyOverField, *polynomial.PolyOverField) {
	t.Helper()
	x := polynomial.NewPolyOverFieldVar("x")
	radicand := x.Mul(x).Mul(x).Add(x.Mul(x))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 4).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(radicand.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasisGeneral(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasisGeneral: %v", err)
	}
	invX := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), polynomial.NewPolyVar("x"))
	A := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", invX, 2), ext)
	D := polynomial.NewPolyOverFieldVar("x")
	DPrime := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	P := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-1, 4))))
	return ext, basis, A, D, DPrime, P
}

func TestLinearSupportLocalBlock_PoleAtBranchPlaceIsTypedDecline(t *testing.T) {
	ext, _, A, D, DPrime, P := branchPlacePoleFixture(t)
	zRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("z"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	_, ok, err := linearSupportLocalBlock(D, P, A, DPrime, ext, zRF, nil)
	if ok {
		t.Fatalf("expected no block at a place where A has a pole")
	}
	if !errors.Is(err, errLinearBlockPoleAtBranchPlace) {
		t.Fatalf("expected errLinearBlockPoleAtBranchPlace, got %v", err)
	}
	if !errors.Is(err, errSubstitutionZeroDenominator) {
		t.Fatalf("expected the substitution cause to stay in the chain, got %v", err)
	}
}

func TestConstructAlgArgumentFromLinearDenominator_PoleAtBranchPlaceDeclinesWithoutProof(t *testing.T) {
	_, basis, A, D, DPrime, P := branchPlacePoleFixture(t)
	_, ok, err := constructAlgArgumentFromLinearDenominator(P, A, DPrime, D, basis)
	if ok {
		t.Fatalf("expected no argument")
	}
	var ne *NonElementaryLogPartError
	if !errors.As(err, &ne) {
		t.Fatalf("expected *NonElementaryLogPartError, got %T: %v", err, err)
	}
	if ne.MixedResidueCertificate != nil || ne.NonTorsionCertificate != nil {
		t.Fatalf("a decline must carry no certificate: %+v", ne)
	}
	if ne.carriesProof() || !isUnprovedNonElementaryVerdict(err) {
		t.Fatalf("a decline must not be classified as a proof")
	}
}

func TestBranchPlacePoleDecline_EndToEndNeverErrorsOrPrintsNonElementary(t *testing.T) {
	for _, expr := range []string{
		"((x^2*(x+1))^(1/4))^2/(x^2*(x-2))",
		"((x^2*(x+1))^(1/4))^2/(x^2*(x-sqrt(3)))",
	} {
		out, err := polynomial.IntegrateExpr(expr, "x", polynomial.DefaultIntegrateOptions())
		if err != nil {
			t.Fatalf("%s: integration aborted with a hard error: %v", expr, err)
		}
		if out == nil {
			t.Fatalf("%s: nil outcome", expr)
		}
		if strings.Contains(out.Formatted, "Error") {
			t.Fatalf("%s: unexpected output %q", expr, out.Formatted)
		}
		if out.Status == polynomial.IntegrationStatusNonElementary ||
			out.Semantics == polynomial.IntegrationSemanticProvedNonElementary {
			t.Fatalf("%s: a declined construction was reported as proved non-elementary (status %s, semantics %s)",
				expr, out.Status, out.Semantics)
		}
		// The internal sentinel "Non-elementary integral" means "no elementary answer here"; the
		// PUBLIC text must be the Undecided text unless an answer was found.
		public, perr := polynomial.IntegrateString(expr, "x")
		if perr != nil {
			t.Fatalf("%s: IntegrateString: %v", expr, perr)
		}
		if strings.Contains(public, "Non-elementary") || strings.Contains(public, "Error") {
			t.Fatalf("%s: public output %q claims a verdict", expr, public)
		}
		t.Logf("%s -> status=%s semantics=%s public=%.120s", expr, out.Status, out.Semantics, public)
		switch out.Status {
		case polynomial.IntegrationStatusSuccess:
			if ver := polynomial.VerifyByDifferentiation(expr, out.Formatted, "x"); ver == nil || !ver.AcceptsUnskipped() {
				t.Fatalf("%s: answer %q not certified by differentiation: %+v", expr, out.Formatted, ver)
			}
		case polynomial.IntegrationStatusUnsupported:
			// honest Undecided decline
		default:
			t.Fatalf("%s: unexpected status %s (%q)", expr, out.Status, out.Formatted)
		}
	}
}
