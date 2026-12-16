package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// welzOrbitAndMinPoly returns the hand-verified degree-2 residue orbit of
// int(x/((10+x^3+6*sqrt(3))*sqrt(1+x^3))) over K = Q(sqrt(3)), namely
// z^2 + (7/162)*c1 - 2/27, together with c1^2 - 3.
func welzOrbitAndMinPoly() (orbit, minPoly *polynomial.PolyOverField, constVar string) {
	constVar = "c1"
	z := polynomial.NewPolyOverFieldVar("z")
	c := polynomial.NewRationalFunc(polynomial.NewPolyVar(constVar), polynomial.NewPolyConst(big.NewRat(1, 1)))
	orbit = z.Mul(z).Add(polynomial.NewPolyOverFieldConst(
		c.Mul(polynomial.NewRationalConst(big.NewRat(7, 162))).
			Add(polynomial.NewRationalConst(big.NewRat(-2, 27)))))
	cv := polynomial.NewPolyOverFieldVar(constVar)
	minPoly = cv.Mul(cv).Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-3, 1))))
	return orbit, minPoly, constVar
}

// buildWelzSplitField performs plan stages 1-2: descend the orbit to Q, adjoin the constant,
// build the splitting field L, and enumerate the embeddings of K into L.
func buildWelzSplitField(t *testing.T) (*polynomial.SplitField, []*ConstEmbedding, *polynomial.PolyOverField) {
	t.Helper()
	orbit, minPoly, constVar := welzOrbitAndMinPoly()
	star, err := polynomial.SplittingInputWithConstant(orbit, minPoly, constVar)
	if err != nil {
		t.Fatalf("SplittingInputWithConstant: %v", err)
	}
	sf, ok, err := polynomial.BuildSplitField(star, star.Var, 256)
	if err != nil {
		t.Fatalf("BuildSplitField: %v", err)
	}
	if !ok || sf == nil {
		t.Skip("splitting field exceeded the dimension budget on this platform")
	}
	embs, ok, err := ConstEmbeddings(sf, minPoly, constVar)
	if err != nil {
		t.Fatalf("ConstEmbeddings: %v", err)
	}
	if !ok || len(embs) == 0 {
		t.Fatal("L must contain K: the minimal polynomial is a factor of the splitting input")
	}
	return sf, embs, orbit
}

// TestConstEmbeddingContainsK is plan stage 2: L contains K, and each embedding sends the
// generator to a genuine square root of 3.
func TestConstEmbeddingContainsK(t *testing.T) {
	sf, embs, _ := buildWelzSplitField(t)
	if len(embs) != 2 {
		t.Fatalf("K = Q(sqrt(3)) has exactly 2 embeddings, got %d", len(embs))
	}
	three := sf.Scalar(big.NewRat(3, 1))
	for _, e := range embs {
		sq, ok := sf.Mul(e.Image, e.Image)
		if !ok {
			t.Fatalf("branch %d: squaring the image failed", e.Branch)
		}
		diff := make([]*big.Rat, sf.Dim)
		for i := range diff {
			diff[i] = new(big.Rat).Sub(sq[i], three[i])
		}
		if !sf.IsZeroVec(diff) {
			t.Fatalf("branch %d: phi(c1)^2 != 3 in L", e.Branch)
		}
	}
	// The two embeddings must be genuinely distinct (phi_s vs phi_{-s}).
	same := true
	for i := range embs[0].Image {
		if embs[0].Image[i].Cmp(embs[1].Image[i]) != 0 {
			same = false
			break
		}
	}
	if same {
		t.Fatal("the two embeddings must be distinct conjugates")
	}
}

// TestEmbedRationalFuncRoundTrip: embedding an element of K and reducing it back must be the
// identity on rationals, and must respect the defining relation c1^2 = 3.
func TestEmbedRationalFuncRoundTrip(t *testing.T) {
	sf, embs, _ := buildWelzSplitField(t)
	e := embs[0]

	// A rational embeds to the scalar.
	q := polynomial.NewRationalConst(big.NewRat(-5, 7))
	got, ok := e.EmbedRationalFunc(q)
	if !ok {
		t.Fatal("embedding a rational failed")
	}
	want := sf.Scalar(big.NewRat(-5, 7))
	for i := range want {
		if got[i].Cmp(want[i]) != 0 {
			t.Fatalf("rational embedding mismatch at coord %d", i)
		}
	}

	// c1 * c1 must embed to 3.
	cRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("c1"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	cImg, ok := e.EmbedRationalFunc(cRF.Mul(cRF))
	if !ok {
		t.Fatal("embedding c1*c1 failed")
	}
	three := sf.Scalar(big.NewRat(3, 1))
	for i := range three {
		if cImg[i].Cmp(three[i]) != 0 {
			t.Fatalf("c1^2 must embed to 3, mismatch at coord %d", i)
		}
	}

	// A quotient: 1/(2+c1) = 2-c1 over 1, since (2+c1)(2-c1) = 4-3 = 1.
	denom := polynomial.NewPolyConst(big.NewRat(2, 1)).Add(polynomial.NewPolyVar("c1"))
	inv, ok := e.EmbedRationalFunc(polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), denom))
	if !ok {
		t.Fatal("embedding 1/(2+c1) failed")
	}
	twoMinus, ok := e.EmbedRationalFunc(polynomial.NewRationalFunc(
		polynomial.NewPolyConst(big.NewRat(2, 1)).Sub(polynomial.NewPolyVar("c1")),
		polynomial.NewPolyConst(big.NewRat(1, 1))))
	if !ok {
		t.Fatal("embedding 2-c1 failed")
	}
	for i := range inv {
		if inv[i].Cmp(twoMinus[i]) != 0 {
			t.Fatalf("1/(2+c1) must equal 2-c1 in K, mismatch at coord %d", i)
		}
	}
}

// TestEvalEmbeddedMatchesRationalOnRationalInput: the embedded-coefficient evaluator must agree
// with the existing rational evaluator wherever both apply.
func TestEvalEmbeddedMatchesRationalOnRationalInput(t *testing.T) {
	sf, embs, _ := buildWelzSplitField(t)
	e := embs[0]
	z := polynomial.NewPolyOverFieldVar("z")
	p := z.Mul(z).Add(polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalConst(big.NewRat(3, 1)), 1)).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-7, 2))))

	root := e.Image // any field element will do
	wantVal, ok := sf.EvalRationalPolyAtRoot(p, root)
	if !ok {
		t.Fatal("EvalRationalPolyAtRoot failed")
	}
	coeffs, ok := e.EmbedPoly(p)
	if !ok {
		t.Fatal("EmbedPoly failed")
	}
	gotVal, ok := sf.EvalEmbeddedPolyAtRoot(coeffs, root)
	if !ok {
		t.Fatal("EvalEmbeddedPolyAtRoot failed")
	}
	for i := range wantVal {
		if gotVal[i].Cmp(wantVal[i]) != 0 {
			t.Fatalf("evaluators disagree at coord %d: %v vs %v", i, gotVal[i], wantVal[i])
		}
	}
}

// TestResidueFilterSeparatesConjugates is plan stage 3, and the adversarial test of §10.
//
// N* = Norm(R)*minPoly has roots of R, of R^sigma, and of minPoly. Under a FIXED embedding
// exactly deg(R) = 2 of them satisfy R. The conjugate embedding selects the OTHER two — that is
// the silent-corruption mode this test exists to make visible. The two selections must be
// disjoint, since R and R^sigma share no root here.
func TestResidueFilterSeparatesConjugates(t *testing.T) {
	sf, embs, orbit := buildWelzSplitField(t)
	_, minPoly, constVar := welzOrbitAndMinPoly()
	norm, err := polynomial.NormToQ(orbit, minPoly, constVar)
	if err != nil {
		t.Fatalf("NormToQ: %v", err)
	}
	roots, ok, err := sf.RootsOfPolynomialInField(norm, norm.Var)
	if err != nil || !ok {
		t.Fatalf("locating the norm's roots in L: ok=%v err=%v", ok, err)
	}
	if len(roots) != 4 {
		t.Fatalf("expected the degree-4 norm to split completely in L, got %d roots", len(roots))
	}

	selected := make([][]int, len(embs))
	for bi, e := range embs {
		for ri, r := range roots {
			isRoot, rerr := e.IsRootOfEmbedded(orbit, r)
			if rerr != nil {
				t.Fatalf("branch %d root %d: %v", bi, ri, rerr)
			}
			if isRoot {
				selected[bi] = append(selected[bi], ri)
			}
		}
	}
	for bi := range embs {
		if len(selected[bi]) != orbit.Degree() {
			t.Fatalf("branch %d selected %d roots, want deg(R) = %d — the embedding or filter is wrong",
				bi, len(selected[bi]), orbit.Degree())
		}
	}
	// Disjoint: the conjugate embedding must pick the conjugate residues, not ours.
	for _, a := range selected[0] {
		for _, b := range selected[1] {
			if a == b {
				t.Fatalf("the two embeddings selected a shared root %d; conjugate separation failed", a)
			}
		}
	}
}
