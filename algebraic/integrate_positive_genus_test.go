package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"strings"
	"testing"
)

// Regression for Ferratica-v5a:
// A genus-1 curve can still have elementary antiderivatives (e.g. logarithmic derivatives).
// The integrator must attempt residue/log reduction instead of hard-stopping on genus>=1.
func TestIntegrate_GenusOneLogDerivativeIsElementary(t *testing.T) {
	basis, D := ellipticBasisY2EqX3PlusX(t)
	if Genus(basis) != 1 {
		t.Skipf("expected genus-1 fixture, got genus %d", Genus(basis))
	}

	// u = x + y: y is the polynomial variable and x lives in the coefficient field Q(x). Adding
	// the polynomials "x" and "y" mixed two variables and was read as 2*x, so this test used to
	// integrate D(2x)/(2x) = 1/x instead of a logarithmic derivative on the curve
	// (Ferratica-suq03).
	xCoeff := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	y := polynomial.NewPolyOverFieldVar("y")
	u := NewAlgebraicFunction(y.Add(polynomial.NewPolyOverFieldConst(xCoeff)), basis.Extension)

	du, err := u.Deriv(D)
	if err != nil {
		t.Fatalf("u' failed: %v", err)
	}
	invU, err := u.Inv()
	if err != nil {
		t.Fatalf("u^-1 failed: %v", err)
	}

	// f = D(u)/u, so an elementary antiderivative is log(u).
	f := du.Mul(invU)
	res, err := Integrate(f, basis, D)
	if err != nil {
		t.Fatalf("Integrate failed: %v", err)
	}
	if res == nil {
		t.Fatalf("expected non-nil result")
	}
	if !res.IsElementary {
		t.Fatalf("expected elementary result for logarithmic derivative on genus-1 curve; got non-elementary: %+v", res.Certificate)
	}
	if len(res.LogTerms) == 0 {
		t.Fatalf("expected at least one log term for D(u)/u")
	}
}

// Non-elementary genus-1 regression with explicit reason in the certificate.
func TestIntegrate_GenusOneNonElementaryCarriesReason(t *testing.T) {
	basis, D := ellipticBasisY2EqX3PlusX(t)
	if Genus(basis) != 1 {
		t.Skipf("expected genus-1 fixture, got genus %d", Genus(basis))
	}

	x := polynomial.NewPolyOverFieldVar("x")
	x3PlusX := x.Mul(x).Mul(x).Add(x)
	coeff := polynomial.NewRationalFunc(
		x3PlusX.ToPolyMV(),
		polynomial.NewPolyConst(big.NewRat(1, 1)),
	).Inv()

	// 1/y = y/(x^3+x) in y^2=x^3+x.
	f := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial("y", coeff, 1),
		basis.Extension,
	)

	res, err := Integrate(f, basis, D)
	if err != nil {
		t.Fatalf("Integrate failed: %v", err)
	}
	if res == nil {
		t.Fatalf("expected non-nil result")
	}
	if res.IsElementary {
		t.Fatalf("expected non-elementary result for elliptic integral")
	}
	if res.Certificate == nil || strings.TrimSpace(res.Certificate.Reason) == "" {
		t.Fatalf("expected non-empty non-elementary reason")
	}
	// Phase 6D upgraded this classic elliptic first-kind integral from a descriptive
	// "logarithmic reduction" decline to a PROVED first/second-kind obstruction verdict.
	reason := strings.ToLower(res.Certificate.Reason)
	if strings.Contains(reason, "first/second-kind obstruction") {
		obs := res.Certificate.FirstSecondKindObstruction
		if obs == nil || !obs.IdentityVerified || !obs.IndependenceVerified {
			t.Fatalf("certified reason without a verified obstruction certificate: %q", res.Certificate.Reason)
		}
	} else if !strings.Contains(reason, "log") {
		t.Fatalf("expected a certified obstruction or a logarithmic-reduction reason, got: %q", res.Certificate.Reason)
	}
}
