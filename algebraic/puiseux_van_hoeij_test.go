package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// vhRat embeds a plain integer as a ratField element ([]*big.Rat of length 1).
func vhRat(n int64) []*big.Rat { return ratField{}.FromRat(big.NewRat(n, 1)) }

// vhRatCoeffs builds a coeffsF-style entry (a_j(x)'s coefficients, low to high) from plain ints
// over K = Q.
func vhRatCoeffs(vals ...int64) [][]*big.Rat {
	out := make([][]*big.Rat, len(vals))
	for i, v := range vals {
		out[i] = vhRat(v)
	}
	return out
}

// ---------------------------------------------------------------------------------------------
// (a) Newton polygon over an arbitrary exactField, tested directly.
// ---------------------------------------------------------------------------------------------

func TestVHNewtonPolygonEdges_Cusp(t *testing.T) {
	// y^2 - x^3: coeffs[0] = -x^3 (Z^0 term), coeffs[2] = 1 (Z^2 term).
	K := ratField{}
	coeffs := []fSeries{
		{vhRat(0), vhRat(0), vhRat(0), vhRat(-1)}, // Z^0: -x^3
		nil,                                       // Z^1: 0
		{vhRat(1)},                                // Z^2: 1
	}
	edges, ok := VHNewtonPolygonEdges(K, coeffs, 2)
	if !ok {
		t.Fatal("VHNewtonPolygonEdges declined on y^2-x^3")
	}
	if len(edges) != 1 {
		t.Fatalf("got %d edges, want 1", len(edges))
	}
	e := edges[0]
	if e.I0 != 0 || e.J0 != 2 || e.I1 != 3 || e.J1 != 0 {
		t.Fatalf("edge = %+v, want (0,2)-(3,0)", e)
	}
	if e.ExpNum != 3 || e.ExpDen != 2 {
		t.Fatalf("edge exponent = %d/%d, want 3/2", e.ExpNum, e.ExpDen)
	}
}

func TestVHNewtonPolygonEdges_Node(t *testing.T) {
	// y^2 - x^2(x+1) = y^2 - x^2 - x^3: unramified node, exponent should reduce to 1/1.
	K := ratField{}
	coeffs := []fSeries{
		{vhRat(0), vhRat(0), vhRat(-1), vhRat(-1)},
		nil,
		{vhRat(1)},
	}
	edges, ok := VHNewtonPolygonEdges(K, coeffs, 2)
	if !ok {
		t.Fatal("VHNewtonPolygonEdges declined on the node")
	}
	if len(edges) != 1 {
		t.Fatalf("got %d edges, want 1", len(edges))
	}
	if edges[0].ExpNum != 1 || edges[0].ExpDen != 1 {
		t.Fatalf("edge exponent = %d/%d, want 1/1 (unramified)", edges[0].ExpNum, edges[0].ExpDen)
	}
}

// ---------------------------------------------------------------------------------------------
// Cross-check against the existing, unramified-only computeFiniteBranches.
// ---------------------------------------------------------------------------------------------

func TestVHPuiseux_UnramifiedCrossCheck(t *testing.T) {
	K := ratField{}
	// f = y^2 - (x+1): a_0(x) = -(x+1), a_1 = 0, a_2 = 1.
	coeffsF := [][][]*big.Rat{
		vhRatCoeffs(-1, -1),
		vhRatCoeffs(0),
		vhRatCoeffs(1),
	}
	centreMinPoly := vhRatCoeffs(0, 1) // k(x) = x, alpha = 0
	const terms = 6
	branches, ok := VHPuiseuxExpansionsAtAlgebraicCentre(K, coeffsF, centreMinPoly, terms)
	if !ok {
		t.Fatal("VHPuiseuxExpansionsAtAlgebraicCentre declined on y^2-(x+1)")
	}
	if len(branches) != 2 {
		t.Fatalf("got %d branches, want 2", len(branches))
	}
	for _, b := range branches {
		if b.Ram != 1 {
			t.Errorf("branch ram = %d, want 1 (unramified)", b.Ram)
		}
		if b.Field.Dim() != 1 {
			t.Errorf("branch field dim = %d, want 1 (no extension needed)", b.Field.Dim())
		}
	}

	// Build the same curve for computeFiniteBranches: F(x,Y) = Y^2 - (x+1).
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	xPlus1 := polynomial.NewPolyVar("x").Add(one)
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(xPlus1, one)))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	finBrs, ok := computeFiniteBranches(ext, big.NewRat(0, 1), terms+1)
	if !ok {
		t.Fatal("computeFiniteBranches declined on y^2-(x+1)")
	}
	if len(finBrs) != 2 {
		t.Fatalf("computeFiniteBranches: got %d branches, want 2", len(finBrs))
	}

	for _, fb := range finBrs {
		if fb.ResDeg != 1 {
			t.Fatalf("computeFiniteBranches branch has ResDeg %d, want 1", fb.ResDeg)
		}
		lead := fb.Y[0][0]
		var match *VHPuiseuxBranch
		for _, b := range branches {
			if b.Coeffs[0][0].Cmp(lead) == 0 {
				match = b
			}
		}
		if match == nil {
			t.Fatalf("no VH branch with leading coefficient %v", lead)
		}
		for k := 0; k < terms && k < len(fb.Y) && k < len(match.Coeffs); k++ {
			if match.SExp[k] != k {
				t.Fatalf("VH branch exponent[%d] = %d, want %d (unramified)", k, match.SExp[k], k)
			}
			got := match.Coeffs[k][0]
			want := fb.Y[k][0]
			if got.Cmp(want) != 0 {
				t.Errorf("term %d: VH = %v, computeFiniteBranches = %v", k, got, want)
			}
		}
	}
}

// ---------------------------------------------------------------------------------------------
// Ramified centres.
// ---------------------------------------------------------------------------------------------

func TestVHPuiseux_Cusp_ExactTermination(t *testing.T) {
	// y^2 = x^3: y = x^{3/2} solves the equation EXACTLY, so both branches (c = +-1) must
	// terminate after their leading term (TerminationValuation reports "exact": nil after
	// enough terms). Ramification must be exactly 2 (sharp, per Theorem 5.1's use of e).
	K := ratField{}
	coeffsF := [][][]*big.Rat{
		vhRatCoeffs(0, 0, 0, -1), // -x^3
		vhRatCoeffs(0),
		vhRatCoeffs(1),
	}
	centreMinPoly := vhRatCoeffs(0, 1)
	branches, ok := VHPuiseuxExpansionsAtAlgebraicCentre(K, coeffsF, centreMinPoly, 10)
	if !ok {
		t.Fatal("declined on y^2=x^3")
	}
	if len(branches) != 2 {
		t.Fatalf("got %d branches, want 2", len(branches))
	}
	seenPlus, seenMinus := false, false
	for _, b := range branches {
		if b.Ram != 2 {
			t.Errorf("ram = %d, want 2", b.Ram)
		}
		if len(b.SExp) != 2 || b.SExp[0] != 0 || b.SExp[1] != 3 {
			t.Fatalf("SExp = %v, want [0 3] (exponents 0, 3/2)", b.SExp)
		}
		c := b.Coeffs[1][0]
		switch c.Cmp(big.NewRat(1, 1)) == 0 {
		case true:
			seenPlus = true
		}
		if c.Cmp(big.NewRat(-1, 1)) == 0 {
			seenMinus = true
		}
		// identity (e): the branch must report EXACT termination (nil), since it never
		// needed to look beyond its leading term -- this is read off the maintained
		// reduced polynomial, never by resubstituting into f.
		if v := b.TerminationValuation(); v != nil {
			t.Errorf("TerminationValuation = %v, want nil (exact)", v)
		}
	}
	if !seenPlus || !seenMinus {
		t.Fatalf("expected leading coefficients +1 and -1, got branches %+v", branches)
	}
}

func TestVHPuiseux_Cusp_MultiTerm(t *testing.T) {
	// y^2 = x^3 + x^4 = x^3(1+x): y = +-x^{3/2}(1 + x/2 - x^2/8 + ...), a genuinely infinite
	// series at half-integer exponents 3/2, 5/2, 7/2, ... -- section 6.3's term-at-a-time
	// recurrence exercised for real, not just the degenerate exact case above.
	K := ratField{}
	coeffsF := [][][]*big.Rat{
		vhRatCoeffs(0, 0, 0, -1, -1), // -x^3-x^4
		vhRatCoeffs(0),
		vhRatCoeffs(1),
	}
	centreMinPoly := vhRatCoeffs(0, 1)
	branches, ok := VHPuiseuxExpansionsAtAlgebraicCentre(K, coeffsF, centreMinPoly, 10)
	if !ok {
		t.Fatal("declined on y^2=x^3+x^4")
	}
	if len(branches) != 2 {
		t.Fatalf("got %d branches, want 2", len(branches))
	}
	var plus *VHPuiseuxBranch
	for _, b := range branches {
		if b.Ram != 2 {
			t.Errorf("ram = %d, want 2", b.Ram)
		}
		if b.Coeffs[1][0].Sign() > 0 {
			plus = b
		}
	}
	if plus == nil {
		t.Fatal("no branch with positive leading coefficient")
	}
	// Hand check: y = x^{3/2}*sqrt(1+x) = x^{3/2}(1 + x/2 - x^2/8 + x^3/16 - ...), so the
	// nonzero terms sit at exponents 3/2, 5/2, 7/2, 9/2 (SExp 3,5,7,9 at Ram=2) with
	// coefficients 1, 1/2, -1/8, 1/16; the algorithm reports EVERY s-exponent in between too
	// (e.g. SExp=4, i.e. x^2), each correctly carrying coefficient 0 (sqrt(1+x)'s expansion has
	// no even powers of x beyond the constant term).
	coeffAtSExp := func(e int) (*big.Rat, bool) {
		for i, se := range plus.SExp {
			if se == e {
				return plus.Coeffs[i][0], true
			}
		}
		return nil, false
	}
	if plus.SExp[len(plus.SExp)-1] < 9 {
		t.Fatalf("only reached SExp=%d, want at least 9", plus.SExp[len(plus.SExp)-1])
	}
	want := map[int]*big.Rat{3: big.NewRat(1, 1), 4: big.NewRat(0, 1), 5: big.NewRat(1, 2),
		6: big.NewRat(0, 1), 7: big.NewRat(-1, 8), 8: big.NewRat(0, 1), 9: big.NewRat(1, 16)}
	for e := 3; e <= 9; e++ {
		got, ok := coeffAtSExp(e)
		if !ok {
			t.Errorf("no term at SExp=%d", e)
			continue
		}
		if got.Cmp(want[e]) != 0 {
			t.Errorf("SExp=%d: coeff = %v, want %v", e, got, want[e])
		}
	}
}

func TestVHPuiseux_HigherRamification3(t *testing.T) {
	// y^3 = x^2: ramification 3. y = x^{2/3} exactly solves it (c=1, rational), and the other
	// two monodromy conjugates y = omega*x^{2/3}, omega^2*x^{2/3} (omega a primitive cube root
	// of unity) form ONE Galois orbit of degree 2 over Q, adjoined here as a fresh resExtField
	// extension of ratField -- this is the field-extension machinery of vhAbsoluteFactor
	// exercised for real, not just the "algebraic centre" case.
	K := ratField{}
	coeffsF := [][][]*big.Rat{
		vhRatCoeffs(0, 0, -1), // -x^2
		vhRatCoeffs(0),
		vhRatCoeffs(0),
		vhRatCoeffs(1), // y^3
	}
	centreMinPoly := vhRatCoeffs(0, 1)
	branches, ok := VHPuiseuxExpansionsAtAlgebraicCentre(K, coeffsF, centreMinPoly, 6)
	if !ok {
		t.Fatal("declined on y^3=x^2")
	}
	if len(branches) != 2 {
		t.Fatalf("got %d branches, want 2 (one rational, one degree-2 orbit)", len(branches))
	}
	var rat, orbit *VHPuiseuxBranch
	for _, b := range branches {
		if b.Ram != 3 {
			t.Errorf("ram = %d, want 3", b.Ram)
		}
		if len(b.SExp) != 2 || b.SExp[0] != 0 || b.SExp[1] != 2 {
			t.Fatalf("SExp = %v, want [0 2] (exponents 0, 2/3)", b.SExp)
		}
		if b.Field.Dim() == 1 {
			rat = b
		} else {
			orbit = b
		}
	}
	if rat == nil || orbit == nil {
		t.Fatalf("expected one degree-1 and one degree-2 branch, got dims %d and %d", branches[0].Field.Dim(), branches[1].Field.Dim())
	}
	if rat.Coeffs[1][0].Cmp(big.NewRat(1, 1)) != 0 {
		t.Errorf("rational branch leading coeff = %v, want 1", rat.Coeffs[1][0])
	}
	if orbit.Field.Dim() != 2 {
		t.Errorf("orbit field dim = %d, want 2 (Q(omega))", orbit.Field.Dim())
	}
	// omega satisfies omega^2+omega+1=0: check the adjoined generator's minimal polynomial via
	// the field arithmetic itself (exact, no floating point): omega*omega + omega + 1 == 0.
	ext, ok := orbit.Field.(*resExtField)
	if !ok {
		t.Fatal("orbit field is not a resExtField extension")
	}
	w := orbit.Coeffs[1] // the leading coefficient IS the adjoined generator, by construction
	w2, mOk := ext.Mul(w, w)
	if !mOk {
		t.Fatal("field multiplication failed")
	}
	sum := ext.Add(ext.Add(w2, w), ext.One())
	if !ext.IsZero(sum) {
		t.Errorf("omega^2+omega+1 != 0: got %v", sum)
	}
	// Both branches must report exact termination (y=c*x^{2/3} solves y^3=x^2 exactly for any
	// cube root of unity c).
	if v := rat.TerminationValuation(); v != nil {
		t.Errorf("rational branch TerminationValuation = %v, want nil", v)
	}
	if v := orbit.TerminationValuation(); v != nil {
		t.Errorf("orbit branch TerminationValuation = %v, want nil", v)
	}
}

// ---------------------------------------------------------------------------------------------
// Algebraic (non-rational) centre.
// ---------------------------------------------------------------------------------------------

func TestVHPuiseux_AlgebraicCentre(t *testing.T) {
	// f = y^2 - x^2, centre alpha = sqrt(2) (k = x^2-2, deg(k) = 2 over K = Q). The two
	// branches are y = x = alpha+t and y = -x = -alpha-t, i.e. leading coefficients +-alpha
	// (genuinely algebraic, not rational) and ramification 1 (unramified there, since alpha is
	// a SIMPLE, nonzero root of F(alpha,Y) = Y^2-alpha^2).
	K := ratField{}
	coeffsF := [][][]*big.Rat{
		vhRatCoeffs(0, 0, -1), // -x^2
		vhRatCoeffs(0),
		vhRatCoeffs(1),
	}
	centreMinPoly := vhRatCoeffs(-2, 0, 1) // k(x) = x^2-2
	branches, ok := VHPuiseuxExpansionsAtAlgebraicCentre(K, coeffsF, centreMinPoly, 3)
	if !ok {
		t.Fatal("declined on y^2-x^2 at alpha=sqrt(2)")
	}
	if len(branches) != 2 {
		t.Fatalf("got %d branches, want 2", len(branches))
	}
	for _, b := range branches {
		if b.Ram != 1 {
			t.Errorf("ram = %d, want 1 (unramified at a nonzero, simple root)", b.Ram)
		}
		if b.Field.Dim() != 2 {
			t.Errorf("field dim = %d, want 2 (Q(alpha), alpha=sqrt2)", b.Field.Dim())
		}
		// leading coefficient (SExp=0) must be +-alpha: as a Q(alpha)-element that's the
		// generator (block [0,1]) or its negation.
		lead := b.Coeffs[0]
		fld := b.Field.(*resExtField)
		gen := fld.gen()
		negGen := fld.Sub(fld.Zero(), gen)
		if !(vecEqual(lead, gen) || vecEqual(lead, negGen)) {
			t.Errorf("leading coeff = %v, want +-alpha (alpha=%v)", lead, gen)
		}
		// The exact identity: y=x, i.e. r_1 (coefficient of t^1) must be exactly +1 (matching
		// the sign of the leading term) and the branch must terminate exactly thereafter.
		want := big.NewRat(1, 1)
		if vecEqual(lead, negGen) {
			want = big.NewRat(-1, 1)
		}
		r1 := b.Coeffs[1]
		if fld.block(r1, 0)[0].Cmp(want) != 0 || !fld.base.IsZero(fld.block(r1, 1)) {
			t.Errorf("r1 = %v, want the rational constant %v", r1, want)
		}
		if v := b.TerminationValuation(); v != nil {
			t.Errorf("TerminationValuation = %v, want nil (y=+-x is exact)", v)
		}
	}
}

func vecEqual(a, b []*big.Rat) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i].Cmp(b[i]) != 0 {
			return false
		}
	}
	return true
}

// ---------------------------------------------------------------------------------------------
// Int_i and N_i (journal p.358-359 section 3), hand-verified.
// ---------------------------------------------------------------------------------------------

func TestVHPuiseux_IntAndN_HandVerified(t *testing.T) {
	// f = y^2 - x^2(x+1) = y^2 - x^2 - x^3, an ordinary NODE at x=0 (unramified, two distinct
	// branches p1 = x*sqrt(1+x) = x + x^2/2 - x^3/8 + ..., p2 = -p1.
	//
	// Hand computation (journal p.359's definitions):
	//   v(p1-p2) = v(2x + x^3/4 + ...) = 1   (the leading term of p1-p2 is 2x)
	//   n = 2, so Int_1 = v(p1-p2) = 1, Int_2 = v(p2-p1) = 1.
	//   max_k(Int_k) = 1.
	//   N_1 must satisfy N_1 > max_{k!=1} v(p1-pk) + max_k(Int_k) - Int_1 = 1 + 1 - 1 = 1.
	//   By symmetry N_2 has the same bound, 1.
	K := ratField{}
	coeffsF := [][][]*big.Rat{
		vhRatCoeffs(0, 0, -1, -1),
		vhRatCoeffs(0),
		vhRatCoeffs(1),
	}
	centreMinPoly := vhRatCoeffs(0, 1)
	branches, ok := VHPuiseuxExpansionsAtAlgebraicCentre(K, coeffsF, centreMinPoly, 4)
	if !ok {
		t.Fatal("declined on the node")
	}
	if len(branches) != 2 {
		t.Fatalf("got %d branches, want 2", len(branches))
	}

	Int, N, ok := VHIntAndN(branches)
	if !ok {
		t.Fatal("VHIntAndN declined")
	}
	one := big.NewRat(1, 1)
	for i := range Int {
		if Int[i].Cmp(one) != 0 {
			t.Errorf("Int[%d] = %v, want 1", i, Int[i])
		}
		if N[i].Cmp(one) != 0 {
			t.Errorf("N[%d] bound = %v, want 1 (N_i must be chosen > this)", i, N[i])
		}
	}

	// Cross-check VHPairwiseValuation directly against the hand computation.
	v, ok := VHPairwiseValuation(branches[0], branches[1])
	if !ok {
		t.Fatal("VHPairwiseValuation declined")
	}
	if v.Cmp(one) != 0 {
		t.Errorf("v(p1-p2) = %v, want 1", v)
	}
}

// ---------------------------------------------------------------------------------------------
// Structural check: the recurrence never substitutes the whole accumulated series into f.
// ---------------------------------------------------------------------------------------------

func TestVHPuiseux_NoFullSubstitution_Structural(t *testing.T) {
	// On the node y^2=x^2(x+1), extend to few vs. many terms and measure the DEGREE (in the
	// local parameter) of the maintained reduced polynomial h -- not the numeric result. A
	// term-at-a-time recurrence that only ever touches the current, small h grows this degree
	// LINEARLY in the number of terms; substituting the whole accumulated partial sum into the
	// original f at every step would instead need to rebuild an object from the ORIGINAL
	// coefficients each time. vhShiftByLeadingTerm's signature already proves this structurally
	// (it takes a vhState, never the original coeffsF) -- this test additionally checks the
	// observable consequence at the data level.
	K := ratField{}
	coeffsF := [][][]*big.Rat{
		vhRatCoeffs(0, 0, -1, -1),
		vhRatCoeffs(0),
		vhRatCoeffs(1),
	}
	centreMinPoly := vhRatCoeffs(0, 1)

	degreeAt := func(extraTerms int) int {
		branches, ok := VHPuiseuxExpansionsAtAlgebraicCentre(K, coeffsF, centreMinPoly, extraTerms)
		if !ok {
			t.Fatalf("declined at extraTerms=%d", extraTerms)
		}
		max := 0
		for _, b := range branches {
			for _, cj := range b.h {
				if d := len(cj) - 1; d > max {
					max = d
				}
			}
		}
		return max
	}

	d5 := degreeAt(5)
	d10 := degreeAt(10)
	d40 := degreeAt(40)

	if d10 <= d5 {
		t.Fatalf("degree did not grow with more terms: d5=%d d10=%d", d5, d10)
	}
	// Linear growth means d40 should be close to 4*d10 (allowing generous slack); a
	// combinatorial/exponential blow-up from full resubstitution would blow far past this.
	if d40 > 8*d10+20 {
		t.Errorf("h's degree grew super-linearly: d10=%d d40=%d (want <= %d)", d10, d40, 8*d10+20)
	}
	t.Logf("structural degree growth: d5=%d d10=%d d40=%d", d5, d10, d40)
}
