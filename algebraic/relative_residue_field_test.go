package algebraic

import (
	"math/big"
	"testing"
	"time"

	"ferratica/polynomial"
)

// relativeFieldRoundTrip asserts that K-coordinates reconstruct the original element exactly.
// This is the certificate that the accepted K-basis is genuine: a spurious "basis" would fail to
// represent some element of L.
func relativeFieldRoundTrip(t *testing.T, r *RelativeResidueField, u []*big.Rat, label string) {
	t.Helper()
	coords, ok := r.KCoordinates(u)
	if !ok {
		t.Fatalf("%s: KCoordinates failed", label)
	}
	back, ok := r.FromKCoordinates(coords)
	if !ok {
		t.Fatalf("%s: FromKCoordinates failed", label)
	}
	for i := range back {
		want := new(big.Rat)
		if i < len(u) && u[i] != nil {
			want.Set(u[i])
		}
		if back[i].Cmp(want) != 0 {
			t.Fatalf("%s: round trip differs at coordinate %d: got %v want %v", label, i, back[i], want)
		}
	}
}

// TestRelativeResidueFieldOnQSqrt2Sqrt3 is the independent control for the relative-field
// machinery: K = Q(sqrt2) inside L = Q(sqrt2, sqrt3), where [K:Q]=2, [L:Q]=4 and [L:K]=2 are all
// known by hand. It also pins the property that motivates the whole relative representation --
// sqrt2 lies in the base field while sqrt3 does not.
func TestRelativeResidueFieldOnQSqrt2Sqrt3(t *testing.T) {
	sf, z2m2 := splitFieldQSqrt2Sqrt3(t)

	embs, ok, err := ConstEmbeddings(sf, z2m2, "c1")
	if err != nil || !ok || len(embs) == 0 {
		t.Fatalf("ConstEmbeddings for sqrt2: ok=%v err=%v n=%d", ok, err, len(embs))
	}

	rf, err := BuildRelativeResidueField(sf, embs[0])
	if err != nil {
		t.Fatalf("BuildRelativeResidueField: %v", err)
	}
	if rf.BaseDegree != 2 || rf.AbsoluteDegree != 4 || rf.RelativeDegree != 2 {
		t.Fatalf("[K:Q]=%d [L:Q]=%d [L:K]=%d, want 2, 4, 2",
			rf.BaseDegree, rf.AbsoluteDegree, rf.RelativeDegree)
	}
	if rf.BaseDegree*rf.RelativeDegree != rf.AbsoluteDegree {
		t.Fatalf("degree identity violated")
	}

	// Round-trip the field identity, the base generator, and every relative basis element.
	relativeFieldRoundTrip(t, rf, sf.One(), "1")
	relativeFieldRoundTrip(t, rf, embs[0].Image, "sqrt2")
	for j, w := range rf.RelativeBasis {
		relativeFieldRoundTrip(t, rf, w, "w"+string(rune('0'+j)))
	}

	// sqrt2 IS in the base field; sqrt3 is NOT. This is the distinction the absolute
	// representation cannot make, and the reason Tr_{L/Q} and Tr_{L/K} differ here.
	if !rf.IsInBaseField(embs[0].Image) {
		t.Fatalf("sqrt2 (the generator of K) reported outside the base field")
	}
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	z2m3 := polynomial.NewPolyOverFieldMonomial("z", one, 2).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-3, 1))))
	roots3, ok3, err3 := sf.RootsOfPolynomialInField(z2m3, "z")
	if err3 != nil || !ok3 || len(roots3) == 0 {
		t.Fatalf("roots of z^2-3 in L: ok=%v err=%v", ok3, err3)
	}
	if rf.IsInBaseField(roots3[0]) {
		t.Fatalf("sqrt3 reported inside K = Q(sqrt2); the base-field test is not discriminating")
	}

	// Products of relative basis elements must reduce exactly over K.
	for i, wi := range rf.RelativeBasis {
		for j, wj := range rf.RelativeBasis {
			prod, okMul := sf.Mul(wi, wj)
			if !okMul {
				t.Fatalf("w%d*w%d: multiplication failed", i, j)
			}
			if _, okC := rf.KCoordinates(prod); !okC {
				t.Fatalf("w%d*w%d does not reduce over K", i, j)
			}
		}
	}
}

// TestRelativeResidueFieldOnWelzTarget is the Phase 2 acceptance criterion from
// implementation_plan_relative_residue_field_emission_and_verification.md: for the 0e20 target,
// report [K:Q]=2, [L:Q]=8 and [L:K]=4, with every relative basis product reducing exactly over K.
//
// The absolute dimension 8 is independently corroborated by the expected RUBI answer, which lives
// in Q(3^(1/4), sqrt2) -- degree 8 over Q and containing sqrt3 = (3^(1/4))^2, hence [L:K] = 4.
func TestRelativeResidueFieldOnWelzTarget(t *testing.T) {
	Rz, _, field := welzResiduePolynomial(t)

	bundle, status, ok, err, overKField := certifyResidueLatticeForField(Rz, field, 60*time.Second)
	if err != nil {
		t.Fatalf("certifyResidueLatticeForField: %v", err)
	}
	if !ok || bundle == nil || overKField == nil {
		t.Fatalf("residue lattice not certified over K: status=%q", status)
	}
	crf := bundle.Field
	if crf == nil || crf.SF == nil {
		t.Fatal("certified bundle carries no splitting field")
	}
	if crf.Emb == nil {
		t.Fatal("certified common residue field carries no constant embedding; the relative " +
			"presentation cannot be built without a fixed phi: K -> L")
	}

	rf, err := BuildRelativeResidueField(crf.SF, crf.Emb)
	if err != nil {
		t.Fatalf("BuildRelativeResidueField: %v", err)
	}
	if rf.BaseDegree != 2 {
		t.Fatalf("[K:Q] = %d, want 2 (K = Q(sqrt3))", rf.BaseDegree)
	}
	if rf.AbsoluteDegree != 8 {
		t.Fatalf("[L:Q] = %d, want 8", rf.AbsoluteDegree)
	}
	if rf.RelativeDegree != 4 {
		t.Fatalf("[L:K] = %d, want 4", rf.RelativeDegree)
	}

	relativeFieldRoundTrip(t, rf, crf.SF.One(), "1")
	relativeFieldRoundTrip(t, rf, crf.Emb.Image, "sqrt3")
	for j, w := range rf.RelativeBasis {
		relativeFieldRoundTrip(t, rf, w, "w"+string(rune('0'+j)))
	}

	// Every residue must be expressible over K -- that is what makes the relative trace defined.
	for i, root := range crf.Roots {
		if _, okC := rf.KCoordinates(root.Coords); !okC {
			t.Fatalf("residue %d does not reduce over K", i)
		}
	}

	// Relative basis products reduce exactly over K (Phase 2 acceptance).
	for i, wi := range rf.RelativeBasis {
		for j, wj := range rf.RelativeBasis {
			prod, okMul := crf.SF.Mul(wi, wj)
			if !okMul {
				t.Fatalf("w%d*w%d: multiplication failed", i, j)
			}
			if _, okC := rf.KCoordinates(prod); !okC {
				t.Fatalf("w%d*w%d does not reduce over K", i, j)
			}
		}
	}

	// The generator of K is in the base field; a residue generating a larger field is not.
	if !rf.IsInBaseField(crf.Emb.Image) {
		t.Fatalf("the embedded constant sqrt3 reported outside K")
	}
}
