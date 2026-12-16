package algebraic

// Residue polynomial at the places over x = ∞.
//
// The sampler evaluates Schultz Eq. (4.11) at z = k and reads a coefficient of the resulting
// norm at t = 1/x = 0. It used to strip each sample's OWN t-order, which silently destroyed any
// sample where R_∞(k) legitimately vanishes: the norm then carries one extra power of t, and
// dividing that away reports the next Laurent coefficient instead of the zero.
//
// R_∞ is only determined up to a nonzero constant (the shared clearing factor contributes
// λ(0)^n), so every assertion below compares monic normalizations — the roots are the residues
// and they are what the log part consumes.

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// monicString renders p scaled to monic, for comparison up to a constant factor.
func monicString(t *testing.T, p *polynomial.PolyOverField) string {
	t.Helper()
	monic, _, err := polynomial.PolyMonic(p)
	if err != nil || monic == nil {
		t.Fatalf("PolyMonic(%v): %v", p, err)
	}
	return monic.String()
}

// TestResiduePolynomialAtInfinity_CubicSplit is the regression.
//
// For ∫(1-x³)^(1/3)/(1-x+x²)dx on y³ = 1-x³ the three places over x=∞ carry residues 1, ω, ω²:
// with t = 1/x the differential is ζ·(1-t³)^(1/3)/(t(1-t+t²))dt, whose residue at t=0 is ζ for
// each cube root of unity ζ. So R_∞(z) = z³ - 1.
//
// The old sampler returned -2z³+15z²-18z-1. Its k=0, k=2 and k=3 samples were correct; only
// k=1 — where R_∞(1) = 0 — was wrong, reported as -6.
func TestResiduePolynomialAtInfinity_CubicSplit(t *testing.T) {
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	ext := radicalExtension(t, 3,
		polynomial.NewPolyConst(big.NewRat(1, 1)).Add(xPow(big.NewRat(-1, 1), 3)))
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis: %v", err)
	}

	x := polynomial.NewPolyVar("x")
	den := x.Mul(x).Sub(x).Add(one) // x^2 - x + 1
	f := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalFunc(one, den), 1), ext)

	RzInf, err := computeResiduePolynomialAtInfinity(f, basis, nil, nil)
	if err != nil {
		t.Fatalf("computeResiduePolynomialAtInfinity: %v", err)
	}
	if RzInf == nil {
		t.Fatal("got no residue polynomial at infinity; the integrand has residues 1, ω, ω² there")
	}
	if got, want := monicString(t, RzInf), "z^3 - 1"; got != want {
		t.Errorf("R_inf = %s, want %s (residues 1, omega, omega^2)", got, want)
	}
}

// TestResiduePolynomialAtInfinity_SqrtQuadratic pins a second, independently hand-checkable
// shape. On y² = x²+1 with f = 1/y the differential dx/y has residues ∓1 at the two places over
// x=∞ (t=1/x gives ∓dt/(t·sqrt(1+t²))), so R_∞(z) = z² - 1.
func TestResiduePolynomialAtInfinity_SqrtQuadratic(t *testing.T) {
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	x := polynomial.NewPolyVar("x")
	radicand := x.Mul(x).Add(one) // x^2 + 1
	ext := radicalExtension(t, 2, radicand)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis: %v", err)
	}

	// 1/y = y/(x^2+1) in the power basis.
	f := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalFunc(one, radicand), 1), ext)

	RzInf, err := computeResiduePolynomialAtInfinity(f, basis, nil, nil)
	if err != nil {
		t.Fatalf("computeResiduePolynomialAtInfinity: %v", err)
	}
	if RzInf == nil {
		t.Fatal("got no residue polynomial at infinity; dx/sqrt(x^2+1) has residues -1 and +1 there")
	}
	if got, want := monicString(t, RzInf), "z^2 - 1"; got != want {
		t.Errorf("R_inf = %s, want %s (residues -1, +1)", got, want)
	}
}

// TestResiduePolynomialAtInfinity_SamplesAreUniformlyScaled guards the invariant the bug broke:
// every z = k sample must be read off the SAME structural power of t. If it holds, the sampled
// values reproduce R_∞ exactly, so evaluating the returned polynomial at each sample point must
// agree with a direct evaluation — in particular R_∞ must vanish at its own roots rather than
// reporting a stray Laurent coefficient there.
func TestResiduePolynomialAtInfinity_VanishesAtItsOwnRoot(t *testing.T) {
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	ext := radicalExtension(t, 3,
		polynomial.NewPolyConst(big.NewRat(1, 1)).Add(xPow(big.NewRat(-1, 1), 3)))
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis: %v", err)
	}
	x := polynomial.NewPolyVar("x")
	den := x.Mul(x).Sub(x).Add(one)
	f := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalFunc(one, den), 1), ext)

	RzInf, err := computeResiduePolynomialAtInfinity(f, basis, nil, nil)
	if err != nil || RzInf == nil {
		t.Fatalf("computeResiduePolynomialAtInfinity: %v (poly=%v)", err, RzInf)
	}
	// z = 1 is the rational residue at the ℚ-rational place over infinity.
	val, err := evalPolyOverFieldAtRat(RzInf, "z", big.NewRat(1, 1))
	if err != nil {
		t.Fatalf("evalPolyOverFieldAtRat: %v", err)
	}
	if val == nil || !val.IsZero() {
		t.Errorf("R_inf(1) = %v, want 0: residue 1 occurs at the rational place over x=infinity", val)
	}
}
