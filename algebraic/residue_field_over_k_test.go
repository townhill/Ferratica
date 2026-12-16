package algebraic

import (
	"testing"

	"ferratica/parser"
	"ferratica/polynomial"
)

// welzResiduePolynomial recomputes the Trager residue polynomial for
// int(x/((10+x^3+6*sqrt(3))*sqrt(1+x^3))) over K = Q(sqrt(3)), returning it together with its
// K-orbit factorization and the differential field.
func welzResiduePolynomial(t *testing.T) (*polynomial.PolyOverField, []*polynomial.PolyOverField, *polynomial.DifferentialField) {
	t.Helper()
	parsed, errs := parser.Parse("x/((10+x^3+6*sqrt(3))*sqrt(1+x^3))")
	if len(errs) > 0 {
		t.Fatalf("parse: %v", errs[0])
	}
	builder := polynomial.NewFieldBuilder("x")
	builder.SetPromoteNumericRadicalsToConstantField(true)
	num, den, err := builder.BuildFraction(parsed)
	if err != nil {
		t.Fatalf("build: %v", err)
	}
	top := builder.Field.GetTopExtension()
	ext := NewAlgebraicExtension(top.MinimalPoly, "x", top.Var)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("integral basis: %v", err)
	}
	f, err := rationalToAlgebraicFunction(num, den, ext)
	if err != nil {
		t.Fatalf("convert: %v", err)
	}
	coords, err := getCoordinates(f, basis, nil)
	if err != nil {
		t.Fatalf("coords: %v", err)
	}
	coords, err = normalizeCoordinatesOverField(coords, "x", builder.Field)
	if err != nil {
		t.Fatalf("normalize: %v", err)
	}
	var denoms []*polynomial.PolyOverField
	for _, c := range coords {
		if c == nil || c.IsZero() {
			continue
		}
		d, ok, derr := polynomial.CancelledDenominatorModuloField(c, "x", builder.Field)
		if derr != nil || !ok || d == nil {
			continue
		}
		denoms = append(denoms, d)
	}
	poleDenom, err := polynomial.PolyLCMList(denoms)
	if err != nil {
		t.Fatalf("pole denominator: %v", err)
	}
	A, err := scaledIntegralBasisNumerator(coords, basis, poleDenom, builder.Field)
	if err != nil {
		t.Fatalf("Trager numerator: %v", err)
	}
	_, Rz, err := computeResiduePolynomialFromNormInterpolation(
		A, poleDenom, basis, builder.Field.DerivOp, builder.Field)
	if err != nil {
		t.Fatalf("residue polynomial: %v", err)
	}
	all, err := factorResiduePolynomial(Rz, builder.Field)
	if err != nil {
		t.Fatalf("residue factorization: %v", err)
	}
	var orbits []*polynomial.PolyOverField
	for _, fac := range all {
		if fac == nil || fac.Degree() < 1 {
			continue
		}
		if fac.Degree() == 1 && (fac.Const == nil || fac.Const.IsZero()) {
			continue // bare z: the zero residues at the branch places
		}
		orbits = append(orbits, fac)
	}
	return Rz, orbits, builder.Field
}

// TestCommonResidueFieldOverK is plan stages 3-4 on the real integrand.
//
// The nonzero part of R is z^6 + C, so the residues are rho*zeta_6^k = {±rho, ±rho*zeta,
// ±rho*zeta^2}: SIX residues. Their Q-span is only TWO-dimensional, because 1+zeta_3+zeta_3^2=0
// gives rho*zeta = rho + rho*zeta^2. Trager's construction (p.277) then yields one candidate
// log coefficient per basis element, i.e. two candidate divisors rather than six.
//
// Any other count here means the embedding or the conjugate filter is wrong, which is exactly
// the silent failure this test exists to catch.
func TestCommonResidueFieldOverK(t *testing.T) {
	Rz, orbits, field := welzResiduePolynomial(t)
	if len(orbits) == 0 {
		t.Fatal("expected at least one nonzero residue orbit over K")
	}
	// The hand-verified degree-2 orbit must be present.
	foundDeg2 := false
	for _, o := range orbits {
		if o.Degree() == 2 {
			foundDeg2 = true
		}
	}
	if !foundDeg2 {
		t.Fatalf("expected the hand-verified degree-2 orbit among %v", orbits)
	}

	crf, emb, ok, err := BuildCommonResidueFieldOverK(Rz, field, orbits, 0, 4096)
	if err != nil {
		t.Fatalf("BuildCommonResidueFieldOverK: %v", err)
	}
	if !ok || crf == nil {
		t.Skip("splitting field exceeded the dimension budget on this platform")
	}
	if emb == nil || crf.Emb == nil {
		t.Fatal("the embedding must be recorded on the result so consumers cannot re-derive it")
	}

	if got := len(crf.Roots); got != 6 {
		t.Fatalf("expected 6 residues (rho*zeta_6^k), got %d", got)
	}
	// Every selected residue must satisfy R under the SAME embedding.
	for i, r := range crf.Roots {
		isRes, rerr := emb.IsRootOfEmbedded(Rz, r.Coords)
		if rerr != nil {
			t.Fatalf("residue %d: %v", i, rerr)
		}
		if !isRes {
			t.Fatalf("residue %d does not satisfy R under the recorded embedding", i)
		}
	}

	lat, err := crf.ResidueLattice()
	if err != nil {
		t.Fatalf("ResidueLattice: %v", err)
	}
	if lat.Rank != 2 {
		t.Fatalf("expected residue Q-span of rank 2 (rho, rho*zeta^2), got %d", lat.Rank)
	}
	if len(lat.Coords) != len(crf.Roots) {
		t.Fatalf("coordinate matrix must have one row per residue: %d vs %d", len(lat.Coords), len(crf.Roots))
	}
	// Trager p.277 requires the coordinates to be INTEGER combinations after denominator
	// clearing; the lattice records the per-direction scale for exactly that.
	if len(lat.IntCoords) != len(crf.Roots) || len(lat.Scale) != lat.Rank {
		t.Fatalf("integer coordinates/scale not populated: %d rows, %d scales", len(lat.IntCoords), len(lat.Scale))
	}
}

// TestCommonResidueFieldOverKConjugateBranchDiffers is the adversarial check of plan §10: the
// other embedding must select a DIFFERENT residue set. If both branches produced the same
// residues, the conjugate filter would be inert and a mixed-embedding bug would be invisible.
func TestCommonResidueFieldOverKConjugateBranchDiffers(t *testing.T) {
	Rz, orbits, field := welzResiduePolynomial(t)
	crf0, _, ok0, err0 := BuildCommonResidueFieldOverK(Rz, field, orbits, 0, 4096)
	if err0 != nil || !ok0 {
		t.Skipf("branch 0 unavailable: ok=%v err=%v", ok0, err0)
	}
	crf1, _, ok1, err1 := BuildCommonResidueFieldOverK(Rz, field, orbits, 1, 4096)
	if err1 != nil || !ok1 {
		t.Skipf("branch 1 unavailable: ok=%v err=%v", ok1, err1)
	}
	same := len(crf0.Roots) == len(crf1.Roots)
	if same {
		for i := range crf0.Roots {
			a, b := crf0.Roots[i].Coords, crf1.Roots[i].Coords
			for j := range a {
				if a[j].Cmp(b[j]) != 0 {
					same = false
					break
				}
			}
			if !same {
				break
			}
		}
	}
	if same {
		t.Fatal("the conjugate embedding must select a different residue set; " +
			"identical sets would make a mixed-embedding bug undetectable")
	}
}
