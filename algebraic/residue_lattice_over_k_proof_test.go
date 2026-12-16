package algebraic

import (
	"math/big"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
	"ferratica/polynomial"
)

// Tests for the single-place residue-lattice proof over a coefficient field K = Q(alpha)
// (follow-up 3 of docs/reviews/2026-10-19-log-part-certificate-audit.md). Over Q the proof
// ResidueDivisorProofSinglePlaceLattice needed only the multiplicities FactorUnivariateQ records.
// Over K it needs three things the rational path did not provide:
//   - the multiplicity of every residue in R, now counted in the common field L under the fixed
//     embedding (residueMultiplicitiesUnderEmbedding), because factorResiduePolynomial lists the
//     DISTINCT factors over K and its square-free step treats alpha as a symbol;
//   - each residue place as a point over L, verified exactly at every residue (verifyResiduePlacesInL),
//     because the place functions over K were found with alpha carried as a symbol or in a descended
//     presentation;
//   - a reduction mod p of THOSE points through the same compatible prime as the residues.
//
// The rows live on y^3 = x^2+1 (direct model) and y^3 = (x^2+1)^2 (squared model) with one pole at
// a K-rational point x0. The residues are G(x0)·y0·w^j (y0^3 = M(x0), w^3 = 1), so R is the single
// orbit z^3 - G(x0)^3·M(x0) over K, and the three places (x0, y0·w^j) map to [w^j]P on the
// Weierstrass curve for P = (y0, x0) in the direct model. Every C_j is [1 - w^i]P up to sign, and
// 1 - w^i is an isogeny, so C_j is torsion exactly when P is. Independently of this code (plain
// affine arithmetic over F_p): for x0 = sqrt(2), P = (3^(1/3), sqrt(2)) on Y^2 = X^3 - 1 has order
// 42 mod 73 and 62 mod 103 under every choice of the roots; for x0 = 2*sqrt(3),
// P = (13^(1/3), 2*sqrt(3)) has order 24 mod 193 and 42 mod 229. No finite order has those
// prime-to-p parts (Trager Ch.6 Cor 6.5, printed p.283), so both are non-elementary. For x0 = sqrt(3),
// P = (4^(1/3), sqrt(3)) has order 3 mod 109 and 157: the divisors are torsion, the pipeline
// constructs the elementary generator instead, and no certificate may be issued (the control).

// tragerDataOverK rebuilds the Trager inputs of a Phase D run over a coefficient field K, as the
// lattice pipeline sees them: the numerator A, D', the pole denominator, the residue polynomial R
// and its nonzero orbits over K.
func tragerDataOverK(t *testing.T, expr string) (A *AlgebraicFunction, DPrime, poleDenom *polynomial.PolyOverField,
	basis *IntegralBasis, orbits []*polynomial.PolyOverField, field *polynomial.DifferentialField, Rz *polynomial.PolyOverField) {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("%s: parse: %v", expr, errs[0])
	}
	builder := polynomial.NewFieldBuilder("x")
	builder.SetPromoteNumericRadicalsToConstantField(true)
	num, den0, err := builder.BuildFraction(parsed)
	if err != nil {
		t.Fatalf("%s: build: %v", expr, err)
	}
	field = builder.Field
	top := field.GetTopExtension()
	ext := NewAlgebraicExtension(top.MinimalPoly, "x", top.Var)
	if basis, err = ComputeIntegralBasis(ext); err != nil {
		t.Fatalf("%s: integral basis: %v", expr, err)
	}
	f, err := rationalToAlgebraicFunction(num, den0, ext)
	if err != nil {
		t.Fatalf("%s: convert: %v", expr, err)
	}
	coords, err := getCoordinates(f, basis, nil)
	if err != nil {
		t.Fatalf("%s: coords: %v", expr, err)
	}
	if coords, err = normalizeCoordinatesOverField(coords, "x", field); err != nil {
		t.Fatalf("%s: normalize: %v", expr, err)
	}
	var denoms []*polynomial.PolyOverField
	for _, c := range coords {
		if c == nil || c.IsZero() {
			continue
		}
		if d, ok, e := polynomial.CancelledDenominatorModuloField(c, "x", field); ok && e == nil {
			denoms = append(denoms, d)
		}
	}
	if poleDenom, err = polynomial.PolyLCMList(denoms); err != nil {
		t.Fatalf("%s: pole denominator: %v", expr, err)
	}
	if A, err = scaledIntegralBasisNumerator(coords, basis, poleDenom, field); err != nil {
		t.Fatalf("%s: Trager numerator: %v", expr, err)
	}
	if DPrime, Rz, err = computeResiduePolynomialFromNormInterpolation(A, poleDenom, basis, field.DerivOp, field); err != nil {
		t.Fatalf("%s: residue polynomial: %v", expr, err)
	}
	if orbits, err = nonzeroResidueOrbitsOverK(Rz, field); err != nil || len(orbits) == 0 {
		t.Fatalf("%s: orbits over K: %v (%d)", expr, err, len(orbits))
	}
	return A, DPrime, poleDenom, basis, orbits, field, Rz
}

// phaseDSystemOverK runs Phases B-D over K for expr exactly as TryMixedResidueLatticeCertificateOutcome
// does (branch 0 of the embedding, the production dimension budget).
func phaseDSystemOverK(t *testing.T, expr string) (*CommonResidueField, *ResidueLattice, *CombinationDivisorSystem, *IntegralBasis) {
	t.Helper()
	A, DPrime, den, basis, orbits, field, Rz := tragerDataOverK(t, expr)
	if !residuePolynomialNeedsCoefficientField(Rz, field) {
		t.Fatalf("%s: R = %v does not need the coefficient field; the row no longer tests K", expr, Rz)
	}
	bundle, status, ok, err := CertifyCommonResidueLatticeOverK(Rz, field, orbits, 0, residueOverKDimBudget)
	if err != nil || !ok || bundle == nil {
		t.Fatalf("%s: lattice over K: ok=%v status=%q err=%v", expr, ok, status, err)
	}
	if bundle.Field.Emb == nil {
		t.Fatalf("%s: the common field carries no embedding", expr)
	}
	sys, ok, err := BuildCombinationDivisorsOverK(bundle.Field, bundle.Lattice, A, DPrime, den, nil, basis, field.DerivOp, field)
	if err != nil || !ok || sys == nil {
		t.Fatalf("%s: combination divisors over K: ok=%v err=%v", expr, ok, err)
	}
	return bundle.Field, bundle.Lattice, sys, basis
}

// TestResidueMultiplicityOverK_CountedInCommonField: the multiplicities are recorded over K, they
// count a factor repeated only modulo alpha's minimal polynomial, and an incomplete residue list
// records nothing.
func TestResidueMultiplicityOverK_CountedInCommonField(t *testing.T) {
	Rz, orbits, field := welzResiduePolynomial(t)
	crf, _, ok, err := BuildCommonResidueFieldOverK(Rz, field, orbits, 0, 4096)
	if err != nil || !ok || crf == nil {
		t.Fatalf("Welz common field: ok=%v err=%v", ok, err)
	}
	if len(crf.OrbitMultiplicity) != len(orbits) {
		t.Fatalf("multiplicities not recorded over K: %v", crf.OrbitMultiplicity)
	}
	for i, m := range crf.OrbitMultiplicity {
		if m != 1 {
			t.Fatalf("Welz orbit %d: multiplicity %d, want 1 (six simple residues)", i, m)
		}
	}
	// A residue list that misses one residue does not account for every nonzero root of R.
	if _, okShort := residueMultiplicitiesUnderEmbedding(crf.SF, crf.Emb, Rz, crf.Roots[1:], len(orbits)); okShort {
		t.Fatalf("an incomplete residue list was given multiplicities")
	}

	// R·orbit0: the first orbit's residues become double roots, the second's stay simple.
	R2 := Rz.Mul(orbits[0])
	crf2, _, ok2, err2 := BuildCommonResidueFieldOverK(R2, field, orbits, 0, 4096)
	if err2 != nil || !ok2 || crf2 == nil {
		t.Fatalf("R·orbit0: ok=%v err=%v", ok2, err2)
	}
	if got := crf2.OrbitMultiplicity; len(got) != 2 || got[0] != 2 || got[1] != 1 {
		t.Fatalf("R·orbit0 multiplicities %v, want [2 1]", got)
	}

	// (z - c)^2 with c^2 = 3, written reduced as z^2 - 2c·z + 3. polynomial.Squarefree works in Q(c)[z]
	// with c a symbol, where this polynomial is squarefree; in L its root c is double.
	ac := field.ConstField.AlgebraicConstants[0]
	c := polynomial.NewRationalFunc(polynomial.NewPolyVar(ac.MinimalPoly.Var), polynomial.NewPolyConst(big.NewRat(1, 1)))
	lin := polynomial.NewPolyOverFieldVar("z").Sub(polynomial.NewPolyOverFieldConst(c))
	sq, err := polynomial.CanonicalizePolyOverFieldInConstantField(lin.Mul(lin), field)
	if err != nil || sq == nil {
		t.Fatalf("canonical (z-c)^2: %v", err)
	}
	if layers, lerr := polynomial.Squarefree(sq); lerr != nil || len(layers) < 2 || layers[1].Degree() != 2 {
		t.Fatalf("precondition: Squarefree(%v) = %v (err %v); the fixture no longer shows the symbolic-constant gap", sq, layers, lerr)
	}
	// Count it at the root c itself, inside the Welz field (which contains c under its embedding).
	root := CommonResidueRoot{OrbitIndex: 0, OrbitFactor: lin, Coords: crf.Emb.Image}
	got, okSq := residueMultiplicitiesUnderEmbedding(crf.SF, crf.Emb, sq, []CommonResidueRoot{root}, 1)
	if !okSq || len(got) != 1 || got[0] != 2 {
		t.Fatalf("(z-c)^2 multiplicity %v (ok=%v), want [2]", got, okSq)
	}
}

// TestResiduePlacesInL_VerifiesDescendedPlaces: the Welz system (descended places over K = Q(sqrt 3),
// y^2 = x^3+1) has every residue place verified over L, and a place carrying the wrong branch or the
// wrong x-coordinate is rejected.
func TestResiduePlacesInL_VerifiesDescendedPlaces(t *testing.T) {
	A, DPrime, den, basis, orbits, field, Rz := welzTragerData(t)
	bundle, _, ok, err := CertifyCommonResidueLatticeOverK(Rz, field, orbits, 0, 4096)
	if err != nil || !ok || bundle == nil {
		t.Fatalf("lattice over K: ok=%v err=%v", ok, err)
	}
	crf := bundle.Field
	sys, ok, err := BuildCombinationDivisorsOverK(crf, bundle.Lattice, A, DPrime, den, nil, basis, field.DerivOp, field)
	if err != nil || !ok || sys == nil {
		t.Fatalf("combination divisors: ok=%v err=%v", ok, err)
	}
	if len(sys.ResiduePlacesInL) != len(crf.Roots) {
		t.Fatalf("verified %d of %d residue places", len(sys.ResiduePlacesInL), len(crf.Roots))
	}
	for _, pd := range sys.Places {
		if pd.Descent == nil {
			t.Fatalf("fixture: expected descended places")
		}
	}
	tamper := func(edit func(*OrbitPlaceData)) []OrbitPlaceData {
		places := append([]OrbitPlaceData(nil), sys.Places...)
		edit(&places[0])
		return places
	}
	// The other branch y -> -y is on the curve over the same x, but the residue there is -z.
	negR := tamper(func(pd *OrbitPlaceData) { pd.R = pd.R.Neg() })
	if _, okT := verifyResiduePlacesInL(crf, negR, A, DPrime, den, basis); okT {
		t.Fatalf("the conjugate branch was accepted as the residue place")
	}
	// x shifted by 1 is not a root of the pole denominator.
	shifted := tamper(func(pd *OrbitPlaceData) { pd.Rho = pd.Rho.Add(polynomial.NewRationalConst(big.NewRat(1, 1))) })
	if _, okT := verifyResiduePlacesInL(crf, shifted, A, DPrime, den, basis); okT {
		t.Fatalf("a place off the pole denominator was accepted")
	}
}

// TestResidueDivisorProof_OverKSinglePlace: the K rows are proofs, and the torsion control is no
// certificate at all.
func TestResidueDivisorProof_OverKSinglePlace(t *testing.T) {
	for _, expr := range []string{
		"x*(x^2+1)^(1/3)/(x-sqrt(2))",
		"x*(x^2+1)^(1/3)/(x-2*sqrt(3))",
		"x*(x^4+2*x^2+1)^(1/3)/(x-2*sqrt(3))",
	} {
		t.Run(expr, func(t *testing.T) {
			crf, lat, sys, basis := phaseDSystemOverK(t, expr)
			if got := crf.OrbitMultiplicity; len(got) != 1 || got[0] != 1 {
				t.Fatalf("multiplicities %v, want [1]", got)
			}
			if len(sys.ResiduePlacesInL) != len(crf.Roots) {
				t.Fatalf("verified %d of %d residue places", len(sys.ResiduePlacesInL), len(crf.Roots))
			}
			cert, ok := CertifyMixedResidueLatticeNonTorsion(crf, lat, sys, basis)
			if !ok || cert == nil {
				t.Fatalf("no non-torsion certificate")
			}
			if cert.Proof != ResidueDivisorProofSinglePlaceLattice || !cert.provesNonElementary() {
				t.Fatalf("Proof = %q, want %q", cert.Proof, ResidueDivisorProofSinglePlaceLattice)
			}
		})
	}
	t.Run("torsion control x*(x^2+1)^(1/3)/(x-sqrt(3))", func(t *testing.T) {
		crf, lat, sys, basis := phaseDSystemOverK(t, "x*(x^2+1)^(1/3)/(x-sqrt(3))")
		if len(sys.ResiduePlacesInL) != len(crf.Roots) {
			t.Fatalf("verified %d of %d residue places", len(sys.ResiduePlacesInL), len(crf.Roots))
		}
		if cert, ok := CertifyMixedResidueLatticeNonTorsion(crf, lat, sys, basis); ok || cert != nil {
			t.Fatalf("a torsion divisor (P of order 3) was certified non-torsion: %+v", cert)
		}
	})
}

// TestResidueDivisorProof_OverKPreconditions breaks each K-specific hypothesis on the sqrt(2) system:
// without recorded multiplicities, with a residue carried by two places, or without the verified
// points, the place Phase D reduced need not be the residue divisor, so the certificate is not a proof.
func TestResidueDivisorProof_OverKPreconditions(t *testing.T) {
	crf, lat, sys, basis := phaseDSystemOverK(t, "x*(x^2+1)^(1/3)/(x-sqrt(2))")
	M, okM := extensionRadicand(basis.Extension)
	model, okMod := buildGenus1WeierstrassModel(M, basis.Extension.BaseVar)
	if !okM || !okMod {
		t.Fatalf("no model for the fixture curve")
	}
	if !singlePlaceLatticeIsResidueDivisorSystem(crf, sys, basis, model) {
		t.Fatalf("baseline: the sqrt(2) system should qualify")
	}
	withMult := func(m []int) *CommonResidueField {
		c := *crf
		c.OrbitMultiplicity = m
		return &c
	}
	withPoints := func(pts []ResiduePlaceInL) *CombinationDivisorSystem {
		s := *sys
		s.ResiduePlacesInL = pts
		return &s
	}
	cases := []struct {
		name string
		crf  *CommonResidueField
		sys  *CombinationDivisorSystem
	}{
		{"multiplicity not recorded", withMult(nil), sys},
		{"a residue carried by two places", withMult([]int{2}), sys},
		{"places not verified over L", crf, withPoints(nil)},
		{"a residue whose place was not verified", crf, withPoints(sys.ResiduePlacesInL[1:])},
	}
	for _, tc := range cases {
		if singlePlaceLatticeIsResidueDivisorSystem(tc.crf, tc.sys, basis, model) {
			t.Errorf("%s: accepted as Trager's residue divisor system", tc.name)
		}
		if cert, ok := CertifyMixedResidueLatticeNonTorsion(tc.crf, lat, tc.sys, basis); ok && cert != nil && cert.provesNonElementary() {
			t.Errorf("%s: the certificate was marked %q", tc.name, cert.Proof)
		}
	}
}

// TestResidueDivisorProof_OverKVerdictCrossesIntegrateExpr is the end-to-end row: an integrand over
// K = Q(sqrt 2) and one over K = Q(sqrt 3) are published proved_non_elementary with the lattice
// reason, and the trace's witness names the single-place lattice proof. Before the multiplicities
// were recorded over K both were status=unsupported ("Undecided").
func TestResidueDivisorProof_OverKVerdictCrossesIntegrateExpr(t *testing.T) {
	for _, expr := range []string{
		"x*(x^2+1)^(1/3)/(x-sqrt(2))",
		"x*(x^2+1)^(1/3)/(x-2*sqrt(3))",
	} {
		t.Run(expr, func(t *testing.T) {
			tr := &holoTraceCollector{}
			out := integrateExprCoreBounded(t, expr, 120*time.Second, tr)
			if out.Status != polynomial.IntegrationStatusNonElementary ||
				out.Semantics != polynomial.IntegrationSemanticProvedNonElementary {
				t.Fatalf("status=%q semantics=%q, want %q/%q", out.Status, out.Semantics,
					polynomial.IntegrationStatusNonElementary, polynomial.IntegrationSemanticProvedNonElementary)
			}
			if out.ExactResult == nil || !strings.Contains(out.ExactResult.NonElementaryReason, "residue-lattice combination divisor") {
				t.Fatalf("the lattice certificate's reason did not reach the outcome: %+v", out.ExactResult)
			}
			if w := tr.find("Good-reduction witness|residue-lattice"); !strings.Contains(w, string(ResidueDivisorProofSinglePlaceLattice)) {
				t.Fatalf("witness %q does not name the single-place lattice proof", w)
			}
			assertPublicVerdictOrSpecial(t, expr, 120*time.Second)
		})
	}
}

// TestReduceTowerCompatibleModP_LeadingCoefficientSurvives: a level whose leading coefficient vanishes
// mod p reduces to a lower-degree polynomial whose roots are not reductions of the generator, so the
// prime gives no compatible degree-1 reduction. Without the check, 5a^2 + a - 1 at p = 5 would read
// as a - 1 and hand back ā = 1.
func TestReduceTowerCompatibleModP_LeadingCoefficientSurvives(t *testing.T) {
	five := polynomial.NewRationalConst(big.NewRat(5, 1))
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	f := polynomial.NewPolyOverFieldMonomial("z", five, 2).
		Add(polynomial.NewPolyOverFieldMonomial("z", one, 1)).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	sf, ok, err := polynomial.BuildSplitFieldComplete(f, "z", 16)
	if err != nil || !ok || sf == nil {
		t.Fatalf("splitting field of %v: ok=%v err=%v", f, ok, err)
	}
	levels := sf.Extension().Levels
	if len(levels) != 1 {
		t.Fatalf("fixture: %d levels", len(levels))
	}
	coeffs, okC := reduceLevelMinPolyModP(levels[0].MinPoly, levels[0].Var, map[string]int64{}, 5)
	if !okC || modFp(coeffs[len(coeffs)-1], 5) != 0 {
		t.Skipf("fixture: level %v does not lose its leading coefficient mod 5 (coeffs %v, ok=%v)", levels[0].MinPoly, coeffs, okC)
	}
	if _, okT := firstUnivariateRootModP(coeffs, 5); !okT {
		t.Fatalf("fixture: the degree-dropped reduction %v has no root mod 5, so it pins nothing", coeffs)
	}
	if abar, okT := reduceTowerCompatibleModP(sf, 5); okT {
		t.Fatalf("p = 5 divides the leading coefficient of %v, yet it was reduced to %v", levels[0].MinPoly, abar)
	}
	// A prime where the leading coefficient survives and the level splits still reduces.
	found := false
	for p := int64(7); p < 200 && !found; p = nextPrimeInt64(p + 1) {
		if _, okT := reduceTowerCompatibleModP(sf, p); okT {
			found = true
		}
	}
	if !found {
		t.Fatalf("no prime below 200 reduces the tower of %v", levels[0].MinPoly)
	}
}
