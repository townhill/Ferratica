package algebraic

import (
	"math/big"
	"testing"
	"time"

	"ferratica/polynomial"
)

// reconstructOverTheta rebuilds sum_i c_i * theta^i in L, where the c_i are K-elements carried as
// L-vectors. This is the independent certificate that a relative power basis is genuine: a
// spurious basis would fail to reproduce the element it claims to represent.
func reconstructOverTheta(t *testing.T, r *RelativeResidueField, c [][]*big.Rat, powers [][]*big.Rat) []*big.Rat {
	t.Helper()
	out := make([]*big.Rat, r.AbsoluteDegree)
	for i := range out {
		out[i] = new(big.Rat)
	}
	for i, ci := range c {
		if ci == nil || r.SF.IsZeroVec(ci) || i >= len(powers) {
			continue
		}
		prod, ok := r.SF.Mul(ci, powers[i])
		if !ok {
			t.Fatalf("reconstruct: multiplication failed at power %d", i)
		}
		for k := range out {
			if k < len(prod) && prod[k] != nil {
				out[k].Add(out[k], prod[k])
			}
		}
	}
	return out
}

func assertVecEqual(t *testing.T, got, want []*big.Rat, label string) {
	t.Helper()
	for i := range got {
		w := new(big.Rat)
		if i < len(want) && want[i] != nil {
			w.Set(want[i])
		}
		if got[i].Cmp(w) != 0 {
			t.Fatalf("%s: coordinate %d is %v, want %v", label, i, got[i], w)
		}
	}
}

// exerciseRelativePrimitive runs the shared certificate for a relative field: find theta, check
// its minimal polynomial over K has degree exactly [L:K], and verify that every probe element is
// reconstructed exactly from its K-coordinates in the theta power basis.
func exerciseRelativePrimitive(t *testing.T, r *RelativeResidueField, probes [][]*big.Rat, wantDeg int) *polynomial.PolyOverField {
	t.Helper()
	theta, powers, express, ok := r.RelativePrimitiveElement()
	if !ok {
		t.Fatalf("no primitive element found for L/K ([L:K]=%d)", r.RelativeDegree)
	}
	if r.SF.IsZeroVec(theta) {
		t.Fatal("primitive element is zero")
	}

	P, err := r.RelativeMinimalPolynomial(powers, express, "z")
	if err != nil {
		t.Fatalf("RelativeMinimalPolynomial: %v", err)
	}
	if P.Degree() != wantDeg {
		t.Fatalf("deg(minpoly of theta over K) = %d, want [L:K] = %d", P.Degree(), wantDeg)
	}

	// theta itself, the identity, the base generator, and the caller's probes must all be
	// expressible over K in the theta power basis, and reconstruct exactly.
	all := append([][]*big.Rat{r.SF.One(), theta, r.Emb.Image}, probes...)
	for i, u := range all {
		c, okE := express(u)
		if !okE {
			t.Fatalf("probe %d is not expressible over K in the theta power basis", i)
		}
		if len(c) != r.RelativeDegree {
			t.Fatalf("probe %d: got %d K-coordinates, want %d", i, len(c), r.RelativeDegree)
		}
		got := reconstructOverTheta(t, r, c, powers)
		assertVecEqual(t, got, u, "probe reconstruction")
	}
	return P
}

// TestRelativePrimitiveElementOnQSqrt2Sqrt3 is the small independent control: inside
// L = Q(sqrt2, sqrt3) with K = Q(sqrt2), [L:K] = 2, so the minimal polynomial of a relative
// primitive element has degree 2 -- NOT the degree 4 an absolute search would produce.
func TestRelativePrimitiveElementOnQSqrt2Sqrt3(t *testing.T) {
	sf, z2m2 := splitFieldQSqrt2Sqrt3(t)
	embs, ok, err := ConstEmbeddings(sf, z2m2, "c1")
	if err != nil || !ok || len(embs) == 0 {
		t.Fatalf("ConstEmbeddings: ok=%v err=%v", ok, err)
	}
	r, err := BuildRelativeResidueField(sf, embs[0])
	if err != nil {
		t.Fatalf("BuildRelativeResidueField: %v", err)
	}

	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	z2m3 := polynomial.NewPolyOverFieldMonomial("z", one, 2).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-3, 1))))
	roots3, ok3, err3 := sf.RootsOfPolynomialInField(z2m3, "z")
	if err3 != nil || !ok3 || len(roots3) == 0 {
		t.Fatalf("roots of z^2-3: ok=%v err=%v", ok3, err3)
	}

	P := exerciseRelativePrimitive(t, r, [][]*big.Rat{roots3[0]}, 2)

	// The RELATIVE degree is the point: an absolute primitive element of this field has degree 4.
	if P.Degree() != 2 {
		t.Fatalf("relative minimal polynomial has degree %d; an absolute search would give 4", P.Degree())
	}
}

// TestRelativePrimitiveElementOnWelzTarget is the Phase 3/4 prerequisite for the 0e20 target:
// a primitive element for L/K of relative degree 4, not the absolute degree 8.
//
// Emitting with a degree-8 minimal polynomial is exactly what makes the RootSum run over all
// eight embeddings of L/Q -- half of which move sqrt3 -- and collapses the answer into Q(x,y).
// A degree-4 relative minimal polynomial makes the sum run over the four embeddings fixing K.
func TestRelativePrimitiveElementOnWelzTarget(t *testing.T) {
	Rz, _, field := welzResiduePolynomial(t)
	bundle, status, ok, err, overK := certifyResidueLatticeForField(Rz, field, 60*time.Second)
	if err != nil || !ok || bundle == nil || overK == nil {
		t.Fatalf("residue lattice not certified over K: status=%q err=%v", status, err)
	}
	crf := bundle.Field
	r, err := BuildRelativeResidueField(crf.SF, crf.Emb)
	if err != nil {
		t.Fatalf("BuildRelativeResidueField: %v", err)
	}
	if r.RelativeDegree != 4 || r.AbsoluteDegree != 8 {
		t.Fatalf("[L:K]=%d [L:Q]=%d, want 4 and 8", r.RelativeDegree, r.AbsoluteDegree)
	}

	// Probe with the actual residues: they are what emission must express over K.
	probes := make([][]*big.Rat, 0, len(crf.Roots))
	for _, root := range crf.Roots {
		probes = append(probes, root.Coords)
	}

	P := exerciseRelativePrimitive(t, r, probes, 4)

	// The relative minimal polynomial must be degree 4, half the absolute dimension. If it ever
	// comes back degree 8 the emitter would again sum over embeddings that move the constant.
	if P.Degree() != r.RelativeDegree {
		t.Fatalf("relative minimal polynomial degree %d != [L:K] = %d", P.Degree(), r.RelativeDegree)
	}
	t.Logf("relative minimal polynomial over K: %v", P)
}
