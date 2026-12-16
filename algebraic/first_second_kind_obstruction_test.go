package algebraic

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Phase 6A regressions: the constructive first/second-kind obstruction certificate.
//
// Fixture (from the Phase 5J/5K family): on y³ = x²+2, f = (y²+2y+4)/(x²−6) has certified log
// part (√6/3)·log(g) over K=Q(√6) (3-torsion Miller generator), and its residue-free remainder
// is ω = 1/y + (2/3)/y² — in Weierstrass coordinates (3X+2)/(2Y)·dX, i.e. dX/Y + (3/2)·X·dX/Y:
// a nonzero first-kind + second-kind class. The integral is therefore PROVABLY non-elementary
// (elliptic), and the pipeline must now say so with the certificate rather than declining.

// TestFirstSecondKindObstruction_EndToEnd: IntegrateWithField returns a certified non-elementary
// result (never an error, never an unverified primitive) for the elliptic variant.
func TestFirstSecondKindObstruction_EndToEnd(t *testing.T) {
	ext, basis, D := dim2TorsionExtension(t)
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	x := polynomial.NewPolyVar("x")
	denRF := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)),
		x.Mul(x).Sub(polynomial.NewPolyConst(big.NewRat(6, 1))))
	rep := polynomial.NewPolyOverFieldMonomial("y", one, 2).
		Add(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalConst(big.NewRat(2, 1)), 1)).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(4, 1)))).
		Mul(polynomial.NewPolyOverFieldConst(denRF))
	f := NewAlgebraicFunction(rep, ext)

	res, err := IntegrateWithField(f, basis, D, nil)
	if err != nil {
		t.Fatalf("IntegrateWithField should return a certified non-elementary result, got error: %v", err)
	}
	if res == nil || res.IsElementary {
		t.Fatalf("expected non-elementary verdict, got %+v", res)
	}
	if res.Certificate == nil || res.Certificate.FirstSecondKindObstruction == nil {
		t.Fatalf("expected a first/second-kind obstruction certificate, got %+v", res.Certificate)
	}
	obs := res.Certificate.FirstSecondKindObstruction
	if !obs.IdentityVerified || !obs.IndependenceVerified {
		t.Fatalf("obstruction certificate not fully verified: %+v", obs)
	}
	if obs.Genus != 1 {
		t.Fatalf("genus = %d, want 1", obs.Genus)
	}
	nonzero := obs.FirstKindCoefficient != nil && obs.FirstKindCoefficient.Sign() != 0
	for _, b := range obs.SecondKindCoefficients {
		if b != nil && b.Sign() != 0 {
			nonzero = true
		}
	}
	if !nonzero {
		t.Fatalf("obstruction class is zero — no proof: %+v", obs)
	}
	if !strings.Contains(res.Certificate.Reason, "first/second-kind obstruction") {
		t.Fatalf("reason should cite the obstruction, got %q", res.Certificate.Reason)
	}
	if len(res.LogTerms) == 0 {
		t.Fatalf("the certified log part should be preserved on the non-elementary result")
	}
}

// TestFirstSecondKindObstruction_CertifiesDirectRemainder pins the certificate layer on the
// exact remainder ω = 1/y + (2/3)/y², where the decomposition is known in closed form:
// ω = dX/Y + (3/2)X·dX/Y in Weierstrass coordinates, so the first-kind coefficient (against
// ω₁ = dx/y², whose Weierstrass form is (3/2)dX/Y) is 2/3 and the second-kind class is nonzero.
func TestFirstSecondKindObstruction_CertifiesDirectRemainder(t *testing.T) {
	ext, basis, D := dim2TorsionExtension(t)
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	yF := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", one, 1), ext)
	yInv, err := yF.Inv()
	if err != nil {
		t.Fatalf("1/y: %v", err)
	}
	ySqInv, err := yF.Mul(yF).Inv()
	if err != nil {
		t.Fatalf("1/y²: %v", err)
	}
	omega := yInv.Add(ySqInv.Scale(polynomial.NewRationalConst(big.NewRat(2, 3))))

	cert, ok, err := CertifyFirstSecondKindObstruction(omega, basis, D)
	if err != nil || !ok || cert == nil {
		t.Fatalf("obstruction: ok=%v err=%v", ok, err)
	}
	nonzero := cert.FirstKindCoefficient != nil && cert.FirstKindCoefficient.Sign() != 0
	for _, b := range cert.SecondKindCoefficients {
		if b != nil && b.Sign() != 0 {
			nonzero = true
		}
	}
	if !nonzero {
		t.Fatalf("expected a nonzero obstruction class for the elliptic remainder: %+v", cert)
	}
}

// TestFirstSecondKindObstruction_DeclinesExact: an exact differential (D of an algebraic
// function) must NOT produce an obstruction — the span solve finds it inside the exact
// generators with zero first/second-kind class.
func TestFirstSecondKindObstruction_DeclinesExact(t *testing.T) {
	ext, basis, D := dim2TorsionExtension(t)
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	yF := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", one, 1), ext)
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	xF := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(xRF), ext)
	// G = x·y (integral: within the exact span x^l·η_i), ω = D(G).
	G := xF.Mul(yF)
	omega, err := G.Deriv(D)
	if err != nil {
		t.Fatalf("D(xy): %v", err)
	}
	cert, ok, oerr := CertifyFirstSecondKindObstruction(omega, basis, D)
	if oerr != nil {
		t.Fatalf("unexpected error: %v", oerr)
	}
	if ok || cert != nil {
		t.Fatalf("an exact differential must not be certified as an obstruction: %+v", cert)
	}
}

// TestFirstSecondKindObstruction_HolomorphicWitness: the pure first-kind differential
// ω₁ = 1/y² itself must certify with first-kind coefficient exactly 1 and zero second-kind
// class (a nonzero holomorphic differential is never exact on a genus-1 curve).
func TestFirstSecondKindObstruction_HolomorphicWitness(t *testing.T) {
	ext, basis, D := dim2TorsionExtension(t)
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	yF := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", one, 1), ext)
	ySqInv, err := yF.Mul(yF).Inv()
	if err != nil {
		t.Fatalf("1/y²: %v", err)
	}
	cert, ok, oerr := CertifyFirstSecondKindObstruction(ySqInv, basis, D)
	if oerr != nil || !ok || cert == nil {
		t.Fatalf("holomorphic witness: ok=%v err=%v", ok, oerr)
	}
	if cert.FirstKindCoefficient == nil || cert.FirstKindCoefficient.Cmp(big.NewRat(1, 1)) != 0 {
		t.Fatalf("first-kind coefficient = %v, want exactly 1 for ω₁ itself", cert.FirstKindCoefficient)
	}
	for i, b := range cert.SecondKindCoefficients {
		if b != nil && b.Sign() != 0 {
			t.Fatalf("second-kind coefficient %d = %v, want 0 for the pure holomorphic differential", i, b)
		}
	}
}

// TestFirstSecondKindObstruction_DeclinesOutsideDdx pins the derivation guard (Ferratica-pasar):
// the certificate is a statement about ω·dx under D = d/dx. The same ω that it certifies under d/dx
// must be declined when D(x) ≠ 1 (the integrand's differential is then ω·dx/D(x)) or when D makes a
// symbol of ω or the curve non-constant.
func TestFirstSecondKindObstruction_DeclinesOutsideDdx(t *testing.T) {
	ext, basis, D := dim2TorsionExtension(t)
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	yF := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", one, 1), ext)
	yInv, err := yF.Inv()
	if err != nil {
		t.Fatalf("1/y: %v", err)
	}
	ySqInv, err := yF.Mul(yF).Inv()
	if err != nil {
		t.Fatalf("1/y²: %v", err)
	}
	omega := yInv.Add(ySqInv.Scale(polynomial.NewRationalConst(big.NewRat(2, 3))))
	if _, ok, err := CertifyFirstSecondKindObstruction(omega, basis, D); err != nil || !ok {
		t.Fatalf("control under d/dx: ok=%v err=%v, want the certificate", ok, err)
	}
	x := ext.BaseVar
	xp2 := polynomial.NewPolyVar(x).Add(polynomial.NewPolyConst(big.NewRat(2, 1)))
	for name, dx := range map[string]*polynomial.RationalFunc{
		"D(x) = 1/(x+2)": polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), xp2),
		"D(x) = 2":       polynomial.NewRationalConst(big.NewRat(2, 1)),
		"D(x) = x":       polynomial.NewRationalFunc(polynomial.NewPolyVar(x), polynomial.NewPolyConst(big.NewRat(1, 1))),
	} {
		t.Run(name, func(t *testing.T) {
			Dalt := polynomial.CreateBaseDiffOperator(x)
			Dalt.VarDeriv[x] = dx
			if cert, ok, err := CertifyFirstSecondKindObstruction(omega, basis, Dalt); ok || cert != nil {
				t.Fatalf("%s: certified (err %v), want a decline", name, err)
			}
		})
	}
}
