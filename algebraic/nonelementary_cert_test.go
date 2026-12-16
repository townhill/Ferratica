package algebraic

import (
	"errors"
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// TestNonTorsionCertificateMixedDeg3 is the FIRST sound non-torsion certificate on the
// corpus: the deg-3 residue factor of the mixed piece y^3 = x^2+1 has a non-torsion divisor
// class, certified by two conjugate reductions of differing order at a split good prime.
// (This certifies the CLASS non-torsion — the full non-elementary verdict additionally needs
// the residue-lattice check; see the file header.)
func TestNonTorsionCertificateMixedDeg3(t *testing.T) {
	basis, _, A, DPrime, den, Rz, _ := mixedPieceSetup(t, "independent mixed 2x3 sum [0 1]")
	M := xSquaredPlusOne()
	factors, _ := factorResiduePolynomial(Rz)
	var P *polynomial.PolyOverField
	for _, f := range factors {
		if f.Degree() == 3 {
			P = f
		}
	}
	if P == nil {
		t.Fatalf("no deg-3 factor")
	}
	k := &kArith{P: P, zVar: "z"}
	places, ok := kResiduePlaces(P, A, DPrime, den, basis, k)
	if !ok || len(places) != 1 {
		t.Fatalf("deg-3 places ok=%v count=%d", ok, len(places))
	}
	cert, ok := certifyResidueClassNonTorsionDeg2(P, cubeRootModel(t, M), places[0].rho, places[0].r)
	if !ok || cert == nil {
		t.Fatalf("expected a non-torsion certificate for the deg-3 residue factor")
	}
	if cert.OrderA == cert.OrderB {
		t.Fatalf("certificate orders must differ, got %d == %d", cert.OrderA, cert.OrderB)
	}
	// Both orders must divide #E(F_p) (sanity), and p must be good (>=5).
	if cert.Prime < 5 || cert.GroupOrder%cert.OrderA != 0 || cert.GroupOrder%cert.OrderB != 0 {
		t.Fatalf("incoherent certificate: p=%d #E=%d ordA=%d ordB=%d", cert.Prime, cert.GroupOrder, cert.OrderA, cert.OrderB)
	}
	t.Logf("CERTIFICATE: %s", cert.Description)
}

// TestNonTorsionCertificateDoesNotFireOnTorsion is the soundness guard: a TORSION class must
// NOT be certified non-torsion. Construct a degree-2 factor whose residues reduce to a fixed
// torsion behavior. We use the algebraic 2-torsion: the place (x=0, y=1) on y^3=x^2+1 maps to
// the 2-torsion (1,0) of Y^2=X^3-1 (order 2 at every good prime). A genuinely torsion class
// has EQUAL conjugate-reduction orders at every prime, so no certificate may be emitted.
//
// We exercise the guard directly on the conjugate-order comparison: build a degree-2 factor
// (z^2 - 1) whose two "residues" both map to the SAME 2-torsion place, so every prime gives
// equal orders and the certifier must return false.
func TestNonTorsionCertificateDoesNotFireOnTorsion(t *testing.T) {
	// P = z^2 - 1 (roots ±1); rho = 0, r = 1 (constant in z): both conjugates map to the
	// place (x=0,y=1) -> EC point (X,Y)=(y,x)=(1,0), the order-2 point, at every prime.
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	P := polynomial.NewPolyOverFieldMonomial("z", one, 2).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	M := xSquaredPlusOne()
	rho := polynomial.NewRationalZero()
	r := polynomial.NewRationalConst(big.NewRat(1, 1))
	if cert, ok := certifyResidueClassNonTorsionDeg2(P, cubeRootModel(t, M), rho, r); ok {
		t.Fatalf("FALSE CERTIFICATE: torsion class (constant 2-torsion place) was certified non-torsion: %s", cert.Description)
	}
}

// TestWeierstrassDeg2Model pins the model extraction.
func TestWeierstrassDeg2Model(t *testing.T) {
	// y^3 = x^2 + 1 -> k=1, shift=0.
	k, shift, ok := weierstrassDeg2Model(xSquaredPlusOne(), "x")
	if !ok || k.Cmp(big.NewRat(1, 1)) != 0 || shift.Sign() != 0 {
		t.Fatalf("x^2+1: k=%v shift=%v ok=%v, want k=1 shift=0", k, shift, ok)
	}
	// y^3 = x^2 + 2x + 5 -> shift=1, k = 5 - 1 = 4.
	x := polynomial.NewPolyVar("x")
	M := x.Mul(x).Add(x.Mul(polynomial.NewPolyConst(big.NewRat(2, 1)))).Add(polynomial.NewPolyConst(big.NewRat(5, 1)))
	k, shift, ok = weierstrassDeg2Model(M, "x")
	if !ok || k.Cmp(big.NewRat(4, 1)) != 0 || shift.Cmp(big.NewRat(1, 1)) != 0 {
		t.Fatalf("x^2+2x+5: k=%v shift=%v ok=%v, want k=4 shift=1", k, shift, ok)
	}
	// Non-monic / wrong degree -> decline.
	if _, _, ok := weierstrassDeg2Model(x.Mul(x).Mul(x), "x"); ok {
		t.Fatalf("x^3 should be out of scope for the deg-2 model")
	}
}

// y3x2p1Curve builds the genus-1 extension y^3 = x^2 + 1 (the Mordell curve model).
func y3x2p1Curve(t *testing.T) (*AlgebraicExtension, *IntegralBasis) {
	t.Helper()
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	x := polynomial.NewPolyVar("x")
	M := x.Mul(x).Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
	mRF := polynomial.NewRationalFunc(M, polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 3).
		Add(polynomial.NewPolyOverFieldConst(mRF.Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("basis: %v", err)
	}
	return ext, basis
}

// TestCertifiedNonElementaryVerdict is the FIRST end-to-end certified non-elementary verdict:
// ∫ y/(x^2+x+2) dx on y^3 = x^2+1 has a single irreducible degree-6 residue factor whose
// class is non-torsion (conjugate reductions of differing order). The single orbit is
// vacuously Q-linearly isolated (no other residues), so the orbit's log term must exist on
// its own — it does not, hence the integral is non-elementary, with a certificate.
//
// The exact residue lattice runs first and proves it: the splitting field of
// R = 343z^6 + 49z^3 + 4 (dimension 36) builds since the binomial split. With the lattice declined,
// as it was before, the cyclic-automorphism argument proves it.
func TestCertifiedNonElementaryVerdict(t *testing.T) {
	ext, basis := y3x2p1Curve(t)
	D := polynomial.CreateBaseDiffOperator("x")
	field := polynomial.NewDifferentialField("x")
	x := polynomial.NewPolyVar("x")
	denMV := x.Mul(x).Add(x).Add(polynomial.NewPolyConst(big.NewRat(2, 1)))
	coeff := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), denMV)
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", coeff, 1), ext)
	_, err := IntegrateLogPart(f, basis, D, field, polynomial.NoOpTracer{})
	assertSinglePlaceLatticeProof(t, err)

	withResidueLatticeDeclined(t)
	_, err = IntegrateLogPart(f, basis, D, field, polynomial.NoOpTracer{})
	if err == nil {
		t.Fatalf("expected a certified non-elementary error, got nil (elementary?)")
	}
	var nonElem *NonElementaryLogPartError
	if !errors.As(err, &nonElem) {
		t.Fatalf("expected NonElementaryLogPartError, got %T: %v", err, err)
	}
	if !strings.Contains(nonElem.Reason, "certified non-elementary") || !strings.Contains(nonElem.Reason, "non-torsion") {
		t.Fatalf("verdict reason not a non-torsion certificate: %q", nonElem.Reason)
	}
	// The class certificate is a fact; the cyclic automorphism y ↦ ωy is what makes it a proof here
	// (residue_orbit_relation_module.go): two fibres over the conjugate poles, Kummer-independent.
	assertRelationProof(t, err, 2, false, 1)
}

// TestVerdictNotEmittedWhenNotLatticeIsolated is the soundness guard at the integrator level:
// the mixed 2x3 [0 1] piece has a non-torsion deg-3 factor BUT also deg-2/deg-6 factors, so
// the conservative lattice-isolation check fails and NO certified non-elementary verdict may
// be emitted (it would be unsound without the residue-lattice/compositum analysis). The piece
// must still decline (undecided), never claim certified non-elementary.
func TestVerdictNotEmittedWhenNotLatticeIsolated(t *testing.T) {
	basis, _, A, DPrime, den, Rz, D := mixedPieceSetup(t, "independent mixed 2x3 sum [0 1]")
	field := polynomial.NewDifferentialField("x")
	_ = field
	// Drive the same path: build f back is awkward; instead assert the gate directly — the
	// deg-3 factor is non-torsion-certifiable yet NOT lattice-isolated, so the wiring must
	// not fire.
	factors, _ := factorResiduePolynomial(Rz)
	var P3 *polynomial.PolyOverField
	for _, fa := range factors {
		if fa.Degree() == 3 {
			P3 = fa
		}
	}
	if P3 == nil {
		t.Fatalf("no deg-3 factor")
	}
	if residueOrbitLatticeIsolated(P3, factors) {
		t.Fatalf("deg-3 factor must NOT be lattice-isolated (deg-2/deg-6 factors present) — guard against a false verdict")
	}
	// And the non-torsion fact IS available (so only the isolation guard prevents the verdict).
	M := xSquaredPlusOne()
	k := &kArith{P: P3, zVar: "z"}
	places, _ := kResiduePlaces(P3, A, DPrime, den, basis, k)
	if len(places) == 1 {
		if _, ok := certifyResidueClassNonTorsionDeg2(P3, cubeRootModel(t, M), places[0].rho, places[0].r); !ok {
			t.Fatalf("deg-3 factor should still be certifiable non-torsion")
		}
	}
	_ = D
}

// TestLatticeIsolationCriterion pins the SOUND (rank-independent) criterion: a deg>=2 orbit
// is "isolated" iff it is the only source of nonzero residues. A nonzero rational residue is
// NOT allowed (it couples via the trace and could rescue elementarity on a positive-rank
// curve); a zero-residue factor (z) is allowed (contributes no log term).
func TestLatticeIsolationCriterion(t *testing.T) {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	mk := func(deg int) *polynomial.PolyOverField {
		return polynomial.NewPolyOverFieldMonomial("z", one, deg).
			Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(1, 1))))
	}
	zFactor := polynomial.NewPolyOverFieldMonomial("z", one, 1) // "z": root 0, zero residue
	d2, d3, d1 := mk(2), mk(3), mk(1)
	// single factor: isolated (vacuous — no other residues).
	if !residueOrbitLatticeIsolated(d3, []*polynomial.PolyOverField{d3}) {
		t.Fatalf("a single non-rational factor should be lattice-isolated")
	}
	// {deg2, z}: isolated — the only OTHER factor has zero residue (no coupling divisor).
	if !residueOrbitLatticeIsolated(d2, []*polynomial.PolyOverField{d2, zFactor}) {
		t.Fatalf("deg-2 with only a zero-residue (z) other should be lattice-isolated")
	}
	// {deg2, deg1=z+1}: NOT isolated — a NONZERO rational residue couples via the trace and
	// could rescue elementarity on a positive-rank curve (the old, unsound "all others deg 1"
	// criterion wrongly accepted this).
	if residueOrbitLatticeIsolated(d2, []*polynomial.PolyOverField{d2, d1}) {
		t.Fatalf("deg-2 with a NONZERO rational residue must NOT be claimed isolated (rank-dependence)")
	}
	// {deg2, deg3}: NOT isolated (another non-rational orbit).
	if residueOrbitLatticeIsolated(d2, []*polynomial.PolyOverField{d2, d3}) {
		t.Fatalf("deg-2 with a deg-3 other must NOT be claimed isolated")
	}
	// degree 1: never the subject of this claim.
	if residueOrbitLatticeIsolated(d1, []*polynomial.PolyOverField{d1, d2}) {
		t.Fatalf("a degree-1 factor is not in scope for this isolation claim")
	}
}

// TestMonicQuadraticSqrt pins the deg-4 perfect-square detection used by the squared
// Weierstrass model.
func TestMonicQuadraticSqrt(t *testing.T) {
	x := polynomial.NewPolyVar("x")
	// (x^2+1)^2 = x^4+2x^2+1 -> b=0, c=1.
	M1 := x.Mul(x).Mul(x).Mul(x).Add(x.Mul(x).Mul(polynomial.NewPolyConst(big.NewRat(2, 1)))).
		Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
	b, c, ok := monicQuadraticSqrt(M1, "x")
	if !ok || b.Sign() != 0 || c.Cmp(big.NewRat(1, 1)) != 0 {
		t.Fatalf("(x^2+1)^2: b=%v c=%v ok=%v, want b=0 c=1", b, c, ok)
	}
	// (x^2+2x+5)^2 = x^4+4x^3+14x^2+20x+25 -> b=2, c=5.
	mk := func(coeffs map[int]int64) *polynomial.PolyMV {
		out := polynomial.NewPolyConst(big.NewRat(0, 1))
		for e, v := range coeffs {
			term := polynomial.NewPolyConst(big.NewRat(v, 1))
			for i := 0; i < e; i++ {
				term = term.Mul(x)
			}
			out = out.Add(term)
		}
		return out
	}
	M2 := mk(map[int]int64{4: 1, 3: 4, 2: 14, 1: 20, 0: 25})
	b, c, ok = monicQuadraticSqrt(M2, "x")
	if !ok || b.Cmp(big.NewRat(2, 1)) != 0 || c.Cmp(big.NewRat(5, 1)) != 0 {
		t.Fatalf("(x^2+2x+5)^2: b=%v c=%v ok=%v, want b=2 c=5", b, c, ok)
	}
	// Not a perfect square: x^4+2x^2+2.
	M3 := mk(map[int]int64{4: 1, 2: 2, 0: 2})
	if _, _, ok := monicQuadraticSqrt(M3, "x"); ok {
		t.Fatalf("x^4+2x^2+2 is not a perfect square; must decline")
	}
}

// TestMonicQuadraticSqrt_RejectsEveryHigherDegree: a perfect square in degrees 0..4 plus ANY term of
// degree > 4 is not (x^2+bx+c)^2. The check used to look only at degrees 5..8, so x^9 + (x^2+1)^2
// was modeled as y^3 = (x^2+1)^2: a genus-1 model (g1ModelSquared) for the genus-7 curve
// y^3 = x^9+x^4+2x^2+1, which placeReductionModelAvailable then accepted.
func TestMonicQuadraticSqrt_RejectsEveryHigherDegree(t *testing.T) {
	x := polynomial.NewPolyVar("x")
	pow := func(k int) *polynomial.PolyMV {
		out := polynomial.NewPolyConst(big.NewRat(1, 1))
		for i := 0; i < k; i++ {
			out = out.Mul(x)
		}
		return out
	}
	q := pow(2).Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
	q2 := pow(2).Add(x.Mul(polynomial.NewPolyConst(big.NewRat(2, 1)))).Add(polynomial.NewPolyConst(big.NewRat(5, 1)))
	for _, sq := range []*polynomial.PolyMV{q.Mul(q), q2.Mul(q2)} {
		if _, _, ok := monicQuadraticSqrt(sq, "x"); !ok {
			t.Fatalf("%v: the perfect square itself must still be detected", sq)
		}
		for k := 5; k <= 16; k++ {
			for _, coef := range []int64{1, -3} {
				M := sq.Add(pow(k).Mul(polynomial.NewPolyConst(big.NewRat(coef, 1))))
				if b, c, ok := monicQuadraticSqrt(M, "x"); ok {
					t.Fatalf("%v: degree %d, accepted as a square with b=%v c=%v", M, k, b, c)
				}
				if model, ok := buildGenus1WeierstrassModelForDegree(M, "x", 3); ok && model.kind == g1ModelSquared {
					t.Fatalf("y^3 = %v: given a squared genus-1 model", M)
				}
				if placeReductionModelAvailable(lbk5Extension(M, 3)) {
					t.Fatalf("y^3 = %v (degree %d): a place-reduction model was found", M, k)
				}
			}
		}
	}
}

// corpusPieceLogPartErr builds the named corpus piece's integrand on y^D = M and runs
// IntegrateLogPart, returning the error (the verdict/decline).
func corpusPieceLogPartErr(t *testing.T, caseName string) error {
	t.Helper()
	for _, piece := range polynomial.R1PieceCorpusEntries() {
		if piece.Case != caseName {
			continue
		}
		one := polynomial.NewRationalConst(big.NewRat(1, 1))
		mRF := polynomial.NewRationalFunc(piece.MPoly.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
		minPoly := polynomial.NewPolyOverFieldMonomial("y", one, piece.D).
			Add(polynomial.NewPolyOverFieldConst(mRF.Neg()))
		ext := NewAlgebraicExtension(minPoly, "x", "y")
		basis, err := ComputeIntegralBasis(ext)
		if err != nil {
			t.Fatalf("basis: %v", err)
		}
		rep := polynomial.NewPolyOverFieldMonomial("y", piece.Coeff, 1)
		f := NewAlgebraicFunction(rep, ext)
		_, err = IntegrateLogPart(f, basis, polynomial.CreateBaseDiffOperator("x"),
			polynomial.NewDifferentialField("x"), polynomial.NoOpTracer{})
		return err
	}
	t.Fatalf("corpus case %q not found", caseName)
	return nil
}

// TestThreeByThreeSquaredCertifiedNonElementary pins the FIRST corpus piece certified
// non-elementary via the general (squared-quadratic) Weierstrass map: the 3x3 [0 2] piece on
// y^3 = (x^2+1)^2 has a single irreducible degree-6 residue factor (vacuously lattice-isolated)
// whose class is non-torsion, mapped to Y^2 = X^3 - 1 via (X,Y) = ((x^2+1)/y, x). The exact
// residue lattice proves it on the dimension-36 splitting field; with the lattice declined, the
// cyclic-automorphism argument does.
func TestThreeByThreeSquaredCertifiedNonElementary(t *testing.T) {
	assertSinglePlaceLatticeProof(t, corpusPieceLogPartErr(t, "independent 3x3 cube-root sum [0 2]"))

	withResidueLatticeDeclined(t)
	err := corpusPieceLogPartErr(t, "independent 3x3 cube-root sum [0 2]")
	if err == nil {
		t.Fatalf("expected certified non-elementary, got nil")
	}
	var nonElem *NonElementaryLogPartError
	if !errors.As(err, &nonElem) {
		t.Fatalf("expected NonElementaryLogPartError, got %T: %v", err, err)
	}
	if !strings.Contains(nonElem.Reason, "certified non-elementary") || !strings.Contains(nonElem.Reason, "non-torsion") {
		t.Fatalf("not a certified non-torsion verdict: %q", nonElem.Reason)
	}
	// Proved by the cyclic automorphism: two fibres, the place at infinity fixed by y ↦ ωy.
	assertRelationProof(t, err, 2, false, 1)
}

// TestThreeByThreeCubicCertifiedNonElementary pins the Case-B plane-cubic model: the 3x3 [1 1]
// piece on y^3 = x^3+x^2+x+1 (a degree-3 cubic radicand with rational root r = -1) is certified
// non-elementary. Single irreducible degree-6 residue factor (vacuously lattice-isolated),
// mapped via x' = x+1, (X,Y) = (4C y/x', 4C(2C+B x')/x') onto Y^2 = X^3 - 256 (B=-2, C=2);
// the class is non-torsion (conjugate reductions of differing order). Unlike the direct and squared
// pieces, the exact lattice still declines here even though the splitting field now builds: the
// places over x = ∞ carry residues, which the single-place proof excludes, and the cubic infinity
// completion needs a primitive residue basis that a degree-6 residue cannot give in a degree-36
// field. So the cyclic-automorphism argument decides it on the default path.
func TestThreeByThreeCubicCertifiedNonElementary(t *testing.T) {
	err := corpusPieceLogPartErr(t, "independent 3x3 cube-root sum [1 1]")
	if err == nil {
		t.Fatalf("expected certified non-elementary, got nil")
	}
	var nonElem *NonElementaryLogPartError
	if !errors.As(err, &nonElem) {
		t.Fatalf("expected NonElementaryLogPartError, got %T: %v", err, err)
	}
	if !strings.Contains(nonElem.Reason, "certified non-elementary") || !strings.Contains(nonElem.Reason, "non-torsion") {
		t.Fatalf("not a certified non-torsion verdict: %q", nonElem.Reason)
	}
	// Proved by the cyclic automorphism with THREE fibres: the two finite ones and the three places
	// over x = ∞ (deg M = 3), which y ↦ ωy permutes. The base point (r, 0) = (−1, 0) is fixed.
	assertRelationProof(t, err, 3, true, 1)
}

// TestMonicCubicRationalRoot pins the cubic-model coefficient extraction and the
// degree-rejection guard that previously mis-modeled a cubic as a quadratic.
func TestMonicCubicRationalRoot(t *testing.T) {
	x := polynomial.NewPolyVar("x")
	// x^3+x^2+x+1, root r=-1 -> B = 3(-1)+1 = -2, C = 3 - 2 + 1 = 2.
	g := x.Mul(x).Mul(x).Add(x.Mul(x)).Add(x).Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
	r, B, C, ok := monicCubicRationalRoot(g, "x")
	if !ok || r.Cmp(big.NewRat(-1, 1)) != 0 || B.Cmp(big.NewRat(-2, 1)) != 0 || C.Cmp(big.NewRat(2, 1)) != 0 {
		t.Fatalf("x^3+x^2+x+1: r=%v B=%v C=%v ok=%v, want r=-1 B=-2 C=2", r, B, C, ok)
	}
	// REGRESSION: a cubic with x^2-coeff 1 must NOT be accepted as a monic-degree-2 model
	// (the bug: weierstrassDeg2Model ignored the x^3 term).
	if _, _, ok := weierstrassDeg2Model(g, "x"); ok {
		t.Fatalf("x^3+x^2+x+1 must NOT match the monic-degree-2 model")
	}
	// And the unified builder must pick the cubic model.
	model, okm := buildGenus1WeierstrassModel(g, "x")
	if !okm || model.kind != g1ModelCubic {
		t.Fatalf("builder picked kind=%d (want cubic=%d) ok=%v", func() int {
			if model != nil {
				return model.kind
			}
			return -1
		}(), g1ModelCubic, okm)
	}
	// Irreducible cubic (no rational root) -> declined.
	irr := x.Mul(x).Mul(x).Sub(x).Sub(polynomial.NewPolyConst(big.NewRat(1, 1))) // x^3-x-1, irreducible/Q
	if _, _, _, ok := monicCubicRationalRoot(irr, "x"); ok {
		t.Fatalf("x^3-x-1 has no rational root; must decline")
	}
}

// TestTwoPrimeNonTorsionPrimitive pins Schultz's two-prime non-torsion test
// (IntegrationOnCurves.md worked examples).
func TestTwoPrimeNonTorsionPrimitive(t *testing.T) {
	// Order 24 mod 11, order 39 mod 13 -> non-torsion (the source's example).
	if !twoPrimeOrdersForceNonTorsion(24, 11, 39, 13) {
		t.Fatalf("24 mod 11 vs 39 mod 13 must be certified non-torsion (Schultz example)")
	}
	// Order 29 mod 3 and mod 5 -> compatible (common N = 29), NOT certified (the intro example).
	if twoPrimeOrdersForceNonTorsion(29, 3, 29, 5) {
		t.Fatalf("29 mod 3 and 29 mod 5 are compatible (N=29); must NOT be certified non-torsion")
	}
	// Compatible via a p-power drop: N = 12 = 3·2^2 = 12·5^0.
	if twoPrimeOrdersForceNonTorsion(3, 2, 12, 5) {
		t.Fatalf("3 mod 2 and 12 mod 5 are compatible (N=12); must NOT be certified non-torsion")
	}
	// Incompatible: 5·7^a = 7·11^b has no solution (5 never divides the RHS).
	if !twoPrimeOrdersForceNonTorsion(5, 7, 7, 11) {
		t.Fatalf("5 mod 7 vs 7 mod 11 must be certified non-torsion (5 ∤ RHS)")
	}
}

// TestMixedTracelessNonTorsion pins the rank-independent witness for the multi-orbit mixed
// pieces: the deg-3 residue orbit of mixed [0 1] (y^3 = x^2+1) has a NON-TORSION traceless
// part, certified by the subgroup-difference two-prime test (|H_p| at two totally-split good
// primes incompatible with any common finite order). This is the key fact for the
// (field-disjointness-gated) non-elementary verdict; here it is exercised directly.
func TestMixedTracelessNonTorsion(t *testing.T) {
	basis, _, A, DPrime, den, Rz, _ := mixedPieceSetup(t, "independent mixed 2x3 sum [0 1]")
	M := xSquaredPlusOne()
	factors, _ := factorResiduePolynomial(Rz)
	var P *polynomial.PolyOverField
	for _, f := range factors {
		if f.Degree() == 3 {
			P = f
		}
	}
	if P == nil {
		t.Fatalf("no deg-3 factor")
	}
	k := &kArith{P: P, zVar: "z"}
	places, ok := kResiduePlaces(P, A, DPrime, den, basis, k)
	if !ok || len(places) != 1 {
		t.Fatalf("deg-3 places ok=%v count=%d", ok, len(places))
	}
	cert, ok := certifyResidueOrbitTracelessNonTorsion(P, cubeRootModel(t, M), places[0].rho, places[0].r)
	if !ok || cert == nil {
		t.Fatalf("expected a traceless non-torsion certificate for the deg-3 orbit")
	}
	if cert.OrderA == cert.OrderB {
		t.Fatalf("the two |H_p| values must differ for a witness, got %d == %d", cert.OrderA, cert.OrderB)
	}
	// Sanity: the witness primes are good (>=5) and the |H| values are positive subgroup sizes.
	if cert.OrderA <= 1 || cert.OrderB <= 1 {
		t.Fatalf("subgroup sizes must exceed 1: %d, %d", cert.OrderA, cert.OrderB)
	}
	t.Logf("TRACELESS CERT: %s", cert.Description)
}

func TestNonElementaryErrorPreservesNonTorsionCertificate(t *testing.T) {
	cert := &NonTorsionCertificate{
		Prime:       157,
		RootA:       2,
		RootB:       3,
		OrderA:      5,
		OrderB:      7,
		GroupOrder:  42,
		FactorDeg:   3,
		CurveK:      big.NewRat(-1, 1),
		Description: "direct good-reduction non-torsion witness",
	}
	err := error(&NonElementaryLogPartError{
		Reason:                "certified non-elementary: direct good-reduction non-torsion witness",
		Status:                "certified_non_elementary_residue_orbit_non_torsion",
		NonTorsionCertificate: cert,
	})
	if !errors.Is(err, ErrNonElementaryLogPart) {
		t.Fatal("direct non-torsion error must match ErrNonElementaryLogPart")
	}
	if errors.Is(err, ErrElementaryGeneratorUnsupported) {
		t.Fatal("direct non-torsion error must not match elementary-unsupported")
	}
	var nonElem *NonElementaryLogPartError
	if !errors.As(err, &nonElem) {
		t.Fatal("direct non-torsion error should preserve the structured error type")
	}
	if nonElem.NonTorsionCertificate != cert {
		t.Fatal("direct non-torsion error dropped the proof certificate")
	}
	if nonElem.Status != "certified_non_elementary_residue_orbit_non_torsion" {
		t.Fatalf("status = %q, want certified_non_elementary_residue_orbit_non_torsion", nonElem.Status)
	}
}

// TestSubgroupSizeFromDifferences pins the labeling-invariant subgroup-size helper on a
// hand-checkable case: on Y^2 = X^3 - 1 over F_7 (#E = 12), three points whose pairwise
// differences generate a known subgroup.
func TestSubgroupSizeFromDifferences(t *testing.T) {
	p, a, b := int64(7), int64(0), modFp(-1, int64(7))
	// Enumerate a few points and check |H| divides #E and the closure is consistent.
	var pts []ecPointFp
	for x := int64(0); x < p; x++ {
		rhs := modFp(modFp(modFp(x*x, p)*x, p)+b, p)
		for y := int64(0); y < p; y++ {
			if modFp(y*y, p) == rhs {
				pts = append(pts, ecPointFp{x: x, y: y})
				break
			}
		}
	}
	if len(pts) < 2 {
		t.Skip("not enough points")
	}
	h := ecSubgroupSizeFromDifferences(pts, a, b, p)
	N := weierstrassOrderModP(a, b, p)
	if h < 1 || N%h != 0 {
		t.Fatalf("|H|=%d must divide #E=%d", h, N)
	}
	// Identical points -> only the identity -> |H| = 1.
	if ecSubgroupSizeFromDifferences([]ecPointFp{pts[0], pts[0]}, a, b, p) != 1 {
		t.Fatalf("differences of identical points must give the trivial subgroup")
	}
}

// cubeRootModel is the curve's own model for y^3 = M(x), built with the extension degree as the
// log part builds it (placeReductionModel).
func cubeRootModel(t *testing.T, M *polynomial.PolyMV) *genus1WeierstrassModel {
	t.Helper()
	model, ok := buildGenus1WeierstrassModelForDegree(M, "x", 3)
	if !ok {
		t.Fatalf("no Weierstrass model for y^3 = %s", M)
	}
	return model
}
