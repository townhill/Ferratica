package algebraic

import (
	"math/big"
	"testing"

	"ferratica/parser"
	"ferratica/polynomial"
)

// welzTragerData rebuilds the Trager inputs for
// int(x/((10+x^3+6*sqrt(3))*sqrt(1+x^3))) over K = Q(sqrt(3)).
func welzTragerData(t *testing.T) (
	A *AlgebraicFunction,
	DPrime, poleDenom *polynomial.PolyOverField,
	basis *IntegralBasis,
	orbits []*polynomial.PolyOverField,
	field *polynomial.DifferentialField,
	Rz *polynomial.PolyOverField,
) {
	t.Helper()
	parsed, errs := parser.Parse("x/((10+x^3+6*sqrt(3))*sqrt(1+x^3))")
	if len(errs) > 0 {
		t.Fatalf("parse: %v", errs[0])
	}
	builder := polynomial.NewFieldBuilder("x")
	builder.SetPromoteNumericRadicalsToConstantField(true)
	num, den0, err := builder.BuildFraction(parsed)
	if err != nil {
		t.Fatalf("build: %v", err)
	}
	field = builder.Field
	top := field.GetTopExtension()
	ext := NewAlgebraicExtension(top.MinimalPoly, "x", top.Var)
	basis, err = ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("integral basis: %v", err)
	}
	f, err := rationalToAlgebraicFunction(num, den0, ext)
	if err != nil {
		t.Fatalf("convert: %v", err)
	}
	coords, err := getCoordinates(f, basis, nil)
	if err != nil {
		t.Fatalf("coords: %v", err)
	}
	coords, err = normalizeCoordinatesOverField(coords, "x", field)
	if err != nil {
		t.Fatalf("normalize: %v", err)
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
	poleDenom, err = polynomial.PolyLCMList(denoms)
	if err != nil {
		t.Fatalf("pole denominator: %v", err)
	}
	A, err = scaledIntegralBasisNumerator(coords, basis, poleDenom, field)
	if err != nil {
		t.Fatalf("Trager numerator: %v", err)
	}
	DPrime, Rz, err = computeResiduePolynomialFromNormInterpolation(A, poleDenom, basis, field.DerivOp, field)
	if err != nil {
		t.Fatalf("residue polynomial: %v", err)
	}
	all, err := factorResiduePolynomial(Rz, field)
	if err != nil {
		t.Fatalf("residue factorization: %v", err)
	}
	for _, fac := range all {
		if fac == nil || fac.Degree() < 1 {
			continue
		}
		if fac.Degree() == 1 && (fac.Const == nil || fac.Const.IsZero()) {
			continue
		}
		orbits = append(orbits, fac)
	}
	return A, DPrime, poleDenom, basis, orbits, field, Rz
}

// TestResiduePlacesOverKViaDescent is plan stage 5b: with the residue field presented by a
// single generator, the Q-only k-ladder locates the residue places of an orbit that lives over
// K = Q(sqrt(3)).
//
// The verification target is exact and independent of the code. The degree-2 orbit's residue
// sits at the place over x = -(1+sqrt(3)), because 10+6*sqrt(3) = (1+sqrt(3))^3 makes
// x^3+10+6*sqrt(3) factor as (x+c)(x^2-cx+c^2) with c = 1+sqrt(3). Under the descent the
// constant is sqrt(3) = 12/7 - (162/7)z^2, so that place must come back as
//
//	rho = -(1+sqrt(3)) = -1 - 12/7 + (162/7)z^2 = (162/7)z^2 - 19/7
//
// Anything else means the substitution or the embedding is wrong.
func TestResiduePlacesOverKViaDescent(t *testing.T) {
	A, DPrime, poleDenom, basis, orbits, field, _ := welzTragerData(t)
	if len(orbits) == 0 {
		t.Fatal("expected nonzero residue orbits over K")
	}
	ac := field.ConstField.AlgebraicConstants[0]
	constVar := ac.MinimalPoly.Var
	minPoly, err := polynomial.PolyMVToPolyOverFieldByVar(ac.MinimalPoly, constVar)
	if err != nil {
		t.Fatalf("minimal polynomial: %v", err)
	}

	// The expected rho for the degree-2 orbit, as derived above.
	z := polynomial.NewPolyOverFieldVar("z")
	wantRho := z.Mul(z).Mul(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(162, 7)))).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-19, 7))))

	foundDeg2 := false
	for _, orb := range orbits {
		places, _, ok := residuePlacesViaDescent(orb, minPoly, constVar, A, DPrime, poleDenom, basis, nil)
		if !ok {
			t.Fatalf("no branch produced residue places for orbit %v", orb)
		}
		if len(places) != 1 {
			t.Fatalf("expected exactly one residue place per orbit, got %d for %v", len(places), orb)
		}
		if orb.Degree() != 2 {
			continue
		}
		foundDeg2 = true
		got := polynomial.RationalFuncToPolyOverField(places[0].rho, "z")
		if got == nil {
			t.Fatalf("degree-2 orbit place rho is not a polynomial in z: %v", places[0].rho)
		}
		if got.String() != wantRho.String() {
			t.Fatalf("expected the place over x = -(1+sqrt(3)), i.e. rho = %v, got %v", wantRho, got)
		}
	}
	if !foundDeg2 {
		t.Fatal("the hand-verified degree-2 orbit was not present")
	}
}

// TestCombinationDivisorsOverKHavePlaces is plan stage 5c: the Trager p.277 divisor system
// D_i = prod P_j^{c_ij} must be built with its PLACES for an integrand over K, not merely with
// the right integer coefficients.
//
// Before the descent was routed in, this system came back structurally correct — rank 2, degree
// zero, integer coefficients, conjugate counts matching — but with Built=false for every orbit,
// because the k-ladder cannot see an orbit whose coefficients lie in K. A divisor system with no
// places cannot be tested for principality, so stage 6 had nothing to work on.
func TestCombinationDivisorsOverKHavePlaces(t *testing.T) {
	A, DPrime, poleDenom, basis, orbits, field, Rz := welzTragerData(t)

	crf, _, ok, err := BuildCommonResidueFieldOverK(Rz, field, orbits, 0, 4096)
	if err != nil || !ok || crf == nil {
		t.Fatalf("common residue field over K: ok=%v err=%v", ok, err)
	}
	lat, err := crf.ResidueLattice()
	if err != nil {
		t.Fatalf("residue lattice: %v", err)
	}
	if lat.Rank != 2 {
		t.Fatalf("expected residue rank 2, got %d", lat.Rank)
	}

	sys, ok, err := BuildCombinationDivisorsOverK(
		crf, lat, A, DPrime, poleDenom, nil, basis, field.DerivOp, field)
	if err != nil {
		t.Fatalf("BuildCombinationDivisorsOverK: %v", err)
	}
	if !ok || sys == nil {
		t.Fatal("expected the combination divisor system to build")
	}
	if !sys.DegreeZero {
		t.Fatal("every combination divisor must have degree zero")
	}
	if !sys.ConjugateCountsOK {
		t.Fatal("residue count per orbit must equal the orbit degree")
	}
	if len(sys.Combinations) != lat.Rank {
		t.Fatalf("expected one combination per basis direction (%d), got %d", lat.Rank, len(sys.Combinations))
	}
	for _, pd := range sys.Places {
		if pd.Factor == nil || pd.Factor.Degree() < 1 {
			continue
		}
		if !pd.Built {
			t.Fatalf("orbit of degree %d has no residue place; the descent did not fire", pd.Factor.Degree())
		}
		if pd.Descent == nil {
			t.Fatalf("orbit of degree %d was built without recording its descent, so consumers "+
				"cannot know which modulus or which embedding of the constant applies", pd.Factor.Degree())
		}
		if !pd.OnCurve {
			t.Fatalf("residue place for the degree-%d orbit does not satisfy r^2 = M(rho) on the curve",
				pd.Factor.Degree())
		}
	}
}
