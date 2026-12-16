package algebraic

import (
	"math/big"
	"math/rand"
	"testing"
)

var r31Moduli = []int{3, 4, 6, 8, 12}

func randCycElement(f *CyclotomicField, rng *rand.Rand) *CyclotomicElement {
	e := f.Zero()
	for i := 0; i < f.Degree(); i++ {
		e.coeffs[i] = big.NewRat(int64(rng.Intn(21)-10), int64(rng.Intn(4)+1))
	}
	return e
}

// TestCyclotomicFieldConstruction pins the degrees phi(m) and the defining relation
// Phi_m(zeta_m) = 0 (equivalently zeta^m = 1 with no smaller cyclotomic collapse).
func TestCyclotomicFieldConstruction(t *testing.T) {
	wantDeg := map[int]int{3: 2, 4: 2, 6: 2, 8: 4, 12: 4}
	for _, m := range r31Moduli {
		f, err := NewCyclotomicField(m)
		if err != nil {
			t.Fatalf("m=%d: %v", m, err)
		}
		if f.Degree() != wantDeg[m] {
			t.Fatalf("m=%d: degree=%d want %d", m, f.Degree(), wantDeg[m])
		}
		// zeta^m = 1.
		if !f.ZetaPow(m).Equal(f.One()) {
			t.Fatalf("m=%d: zeta^m != 1", m)
		}
		// zeta^j != 1 for 0 < j < m.
		for j := 1; j < m; j++ {
			if f.ZetaPow(j).Equal(f.One()) {
				t.Fatalf("m=%d: zeta^%d == 1 (order too small)", m, j)
			}
		}
	}
	// m=3 classic: 1 + zeta + zeta^2 = 0.
	f3, _ := NewCyclotomicField(3)
	sum := f3.One().Add(f3.Zeta()).Add(f3.ZetaPow(2))
	if !sum.IsZero() {
		t.Fatalf("1 + zeta_3 + zeta_3^2 = %s, want 0", sum)
	}
}

// TestCyclotomicRingAxioms exercises commutativity, associativity, distributivity, and
// exact inversion on seeded random elements — entirely in exact rational arithmetic.
func TestCyclotomicRingAxioms(t *testing.T) {
	rng := rand.New(rand.NewSource(20260611))
	for _, m := range r31Moduli {
		f, err := NewCyclotomicField(m)
		if err != nil {
			t.Fatalf("m=%d: %v", m, err)
		}
		for trial := 0; trial < 25; trial++ {
			a := randCycElement(f, rng)
			b := randCycElement(f, rng)
			c := randCycElement(f, rng)
			if !a.Mul(b).Equal(b.Mul(a)) {
				t.Fatalf("m=%d: commutativity failed", m)
			}
			if !a.Mul(b.Mul(c)).Equal(a.Mul(b).Mul(c)) {
				t.Fatalf("m=%d: associativity failed", m)
			}
			if !a.Mul(b.Add(c)).Equal(a.Mul(b).Add(a.Mul(c))) {
				t.Fatalf("m=%d: distributivity failed", m)
			}
			if !a.IsZero() {
				inv, err := a.Inv()
				if err != nil {
					t.Fatalf("m=%d: Inv failed: %v", m, err)
				}
				if !a.Mul(inv).Equal(f.One()) {
					t.Fatalf("m=%d: a * a^-1 != 1 (a=%s)", m, a)
				}
			}
		}
	}
}

// TestCyclotomicConjugationAutomorphisms pins sigma_a as field automorphisms with the group
// law sigma_a . sigma_b = sigma_{ab mod m} and sigma_1 = id.
func TestCyclotomicConjugationAutomorphisms(t *testing.T) {
	rng := rand.New(rand.NewSource(20260612))
	for _, m := range r31Moduli {
		f, _ := NewCyclotomicField(m)
		group := f.GaloisGroup()
		if len(group) != f.Degree() {
			t.Fatalf("m=%d: |Gal| = %d want %d", m, len(group), f.Degree())
		}
		a := randCycElement(f, rng)
		b := randCycElement(f, rng)
		for _, s := range group {
			sa, _ := a.Conj(s)
			sb, _ := b.Conj(s)
			sab, _ := a.Add(b).Conj(s)
			if !sab.Equal(sa.Add(sb)) {
				t.Fatalf("m=%d sigma_%d: additivity failed", m, s)
			}
			smul, _ := a.Mul(b).Conj(s)
			if !smul.Equal(sa.Mul(sb)) {
				t.Fatalf("m=%d sigma_%d: multiplicativity failed", m, s)
			}
			for _, sPrime := range group {
				viaBoth, _ := sa.Conj(sPrime)
				direct, _ := a.Conj((s * sPrime) % m)
				if !viaBoth.Equal(direct) {
					t.Fatalf("m=%d: sigma_%d . sigma_%d != sigma_%d", m, sPrime, s, (s*sPrime)%m)
				}
			}
		}
		id, _ := a.Conj(1)
		if !id.Equal(a) {
			t.Fatalf("m=%d: sigma_1 != id", m)
		}
	}
}

// TestCyclotomicNormIdentity pins N(a - zeta_m) = Phi_m(a) for rational a — the classical
// identity that anchors the norm implementation to the defining polynomial — plus the
// classic values N(1 - zeta_3) = 3 and N(1 + zeta_4) = 2, and Trace(zeta_3) = -1.
func TestCyclotomicNormIdentity(t *testing.T) {
	for _, m := range r31Moduli {
		f, _ := NewCyclotomicField(m)
		for _, aInt := range []int64{0, 1, 2, -1, 5} {
			a := big.NewRat(aInt, 1)
			elem := f.FromRat(a).Sub(f.Zeta())
			norm, err := elem.Norm()
			if err != nil {
				t.Fatalf("m=%d a=%d: %v", m, aInt, err)
			}
			// Phi_m(a) by Horner on the field's own coefficients.
			phiAtA := new(big.Rat)
			for i := f.Degree(); i >= 0; i-- {
				phiAtA.Mul(phiAtA, a)
				phiAtA.Add(phiAtA, f.phi[i])
			}
			if norm.Cmp(phiAtA) != 0 {
				t.Fatalf("m=%d: N(%d - zeta) = %s, want Phi_m(%d) = %s", m, aInt, norm.RatString(), aInt, phiAtA.RatString())
			}
		}
	}
	f3, _ := NewCyclotomicField(3)
	n3, _ := f3.One().Sub(f3.Zeta()).Norm()
	if n3.Cmp(big.NewRat(3, 1)) != 0 {
		t.Fatalf("N(1 - zeta_3) = %s, want 3", n3.RatString())
	}
	tr3, _ := f3.Zeta().Trace()
	if tr3.Cmp(big.NewRat(-1, 1)) != 0 {
		t.Fatalf("Tr(zeta_3) = %s, want -1", tr3.RatString())
	}
	f4, _ := NewCyclotomicField(4)
	n4, _ := f4.One().Add(f4.Zeta()).Norm()
	if n4.Cmp(big.NewRat(2, 1)) != 0 {
		t.Fatalf("N(1 + zeta_4) = %s, want 2", n4.RatString())
	}
}
