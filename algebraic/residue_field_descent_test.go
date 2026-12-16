package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// TestDescendResidueFieldToQ pins the single-generator presentation of a residue field whose
// orbit lives over K = Q(sqrt(3)).
//
// The k-ladder reduces only modulo the orbit polynomial and treats any other variable as a
// transcendental parameter, so an orbit over K never gets the constant's own relation applied
// (and kResidueLogTermForFactor rejects it outright). Descending to Q[z]/(Norm(P)) presents the
// same field with ONE generator, because rho generates the orbit's residue field over K and
// therefore Q(rho) contains K.
//
// For the hand-verified Welz orbit z^2 + (7/162)*c1 - 2/27 the descent is
// z^4 - (4/27)z^2 - 1/8748, inside which sqrt(3) = +-((162/7)z^2 - 12/7). That matches the
// hand computation sqrt(3) = (2/27 - rho^2)*(162/7) = 12/7 - (162/7)*rho^2.
func TestDescendResidueFieldToQ(t *testing.T) {
	orbit, minPoly, constVar := welzOrbitAndMinPoly()

	d, ok, err := DescendResidueFieldToQ(orbit, minPoly, constVar, 0)
	if err != nil {
		t.Fatalf("descent failed: %v", err)
	}
	if !ok || d == nil {
		t.Fatal("expected the descent to succeed for an orbit over Q(sqrt(3))")
	}
	if got := d.Descended.Degree(); got != 4 {
		t.Fatalf("expected the degree-4 norm, got %d: %v", got, d.Descended)
	}
	if d.Branches != 2 {
		t.Fatalf("K = Q(sqrt(3)) must have exactly 2 embeddings in the residue field, got %d", d.Branches)
	}

	// SOUNDNESS: the recorded image must satisfy c^2 - 3 modulo the descended orbit.
	if !d.VerifyConstImage(minPoly) {
		t.Fatalf("recorded image of %s does not satisfy its minimal polynomial: %v", constVar, d.ConstImage)
	}

	// The conjugate branch must be a DIFFERENT image — otherwise the embedding choice would be
	// vacuous and a mismatched substitution could not be detected.
	other, ok2, err2 := DescendResidueFieldToQ(orbit, minPoly, constVar, 1)
	if err2 != nil || !ok2 {
		t.Fatalf("conjugate branch unavailable: ok=%v err=%v", ok2, err2)
	}
	if !other.VerifyConstImage(minPoly) {
		t.Fatalf("conjugate image does not satisfy its minimal polynomial: %v", other.ConstImage)
	}
	if d.ConstImage.String() == other.ConstImage.String() {
		t.Fatal("the two branches must give distinct images of the constant")
	}
	// They are negatives of each other for a quadratic constant.
	sum := d.ConstImage.Add(other.ConstImage)
	if _, rem, derr := polynomial.PolyDivide(sum, d.Descended); derr != nil || rem == nil || !rem.IsZero() {
		t.Fatalf("the two images of sqrt(3) must sum to zero mod the descent, got %v", sum)
	}
}

// TestDescendResidueFieldDeclinesRationalOrbit: an orbit already over Q has nothing to descend,
// and must be reported as such rather than squared into a spurious norm.
func TestDescendResidueFieldDeclinesRationalOrbit(t *testing.T) {
	_, minPoly, constVar := welzOrbitAndMinPoly()
	z := polynomial.NewPolyOverFieldVar("z")
	rational := z.Mul(z).Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-2, 1))))
	if _, ok, err := DescendResidueFieldToQ(rational, minPoly, constVar, 0); ok || err != nil {
		t.Fatalf("expected a clean decline for a rational orbit, got ok=%v err=%v", ok, err)
	}
}
