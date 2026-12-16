package algebraic

import (
	"errors"
	"fmt"
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Tests for the full-residue-divisor reduction (Ferratica-lbk5).
//
// All fixtures are integrands  c(x)·y / (1 + k·x³)²  on the Fermat cubic y³ = 1 + x³. After
// Hermite reduction the pole denominator is (1 + k·x³)(1 + x³): the first factor has nine
// unramified places (three per root, three roots), the second lies over the branch points of
// M = 1 + x³ and carries only zero residues. R(z) = z⁹·(z³ − c)³, so each nonzero residue sits at
// THREE places while the K-rational place search finds at most one of them.

type lbk5Fixture struct {
	f, h, A        *AlgebraicFunction
	basis          *IntegralBasis
	DPrime, den    *polynomial.PolyOverField
	Rz             *polynomial.PolyOverField
	D              *polynomial.DiffOperator
	field          *polynomial.DifferentialField
	infinityIsZero bool
}

// lbk5Curve builds  numer(x)·y^yPow / denSq(x)  on y^d = M(x) and runs it through Hermite
// reduction and the residue polynomial exactly as IntegrateWithField does.
func lbk5Curve(t *testing.T, M *polynomial.PolyMV, d int, numer *polynomial.PolyMV, yPow int, denSq *polynomial.PolyMV) *lbk5Fixture {
	t.Helper()
	ext := lbk5Extension(M, d)
	coef := polynomial.NewRationalFunc(numer, denSq)
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", coef, yPow), ext)
	return lbk5FromIntegrand(t, f, ext)
}

// lbk5Extension is the curve y^d = M(x).
func lbk5Extension(M *polynomial.PolyMV, d int) *AlgebraicExtension {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	mRF := polynomial.NewRationalFunc(M, polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, d).Add(polynomial.NewPolyOverFieldConst(mRF.Neg()))
	return NewAlgebraicExtension(minPoly, "x", "y")
}

// lbk5Cubic builds  numer(x)·y / (1 + k·x³)²  on y³ = 1 + x³. numer4 selects the numerator (1+x³)
// instead of 1, i.e. the integrand (1+x³)^(4/3)/(1+k·x³)².
func lbk5Cubic(t *testing.T, k int64, numer4 bool) *lbk5Fixture {
	t.Helper()
	x := polynomial.NewPolyVar("x")
	M := x.Mul(x).Mul(x).Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
	kx3 := x.Mul(x).Mul(x).Mul(polynomial.NewPolyConst(big.NewRat(k, 1))).Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
	numer := polynomial.NewPolyConst(big.NewRat(1, 1))
	if numer4 {
		numer = M
	}
	return lbk5Curve(t, M, 3, numer, 1, kx3.Mul(kx3))
}

func (fx *lbk5Fixture) lattice(t *testing.T) *CommonResidueLatticeCertification {
	t.Helper()
	bundle, status, ok, err := CertifyCommonResidueLattice(fx.Rz, 100000, 0)
	if err != nil || !ok || bundle == nil {
		t.Fatalf("residue lattice: ok=%v status=%q err=%v", ok, status, err)
	}
	return bundle
}

func (fx *lbk5Fixture) scan(t *testing.T) *placeReductionScan {
	t.Helper()
	bundle := fx.lattice(t)
	return scanResidueDivisorReduction(bundle.Field, bundle.Lattice, fx.A, fx.DPrime, fx.den, fx.basis, fx.Rz, fx.infinityIsZero)
}

// lbk5Orders renders the observed (prime:direction=order) triples for the test log.
func lbk5Orders(orders []PlaceReductionOrder) string {
	var b strings.Builder
	for _, o := range orders {
		fmt.Fprintf(&b, " %d:%d=%d", o.Prime, o.Direction, o.Order)
	}
	return b.String()
}

// TestMixedResidueFullDivisorReduction_CertifiesMultiPlaceOrbit is the reproducer: the residue of
// (1+x³)^(1/3)/(1+3x³)² sits at three places, Phase D declines (it finds no K-rational place at
// all), and the CORE verdict — IntegrateLogPart's typed error, before any special-function
// replacement — must be the certified non-elementary mixed residue-lattice error produced by the
// new path.
func TestMixedResidueFullDivisorReduction_CertifiesMultiPlaceOrbit(t *testing.T) {
	cases := []struct {
		name   string
		k      int64
		numer4 bool
	}{
		{"k=3", 3, false},
		{"k=4", 4, false},
		{"k=5", 5, false},
		{"k=7", 7, false},
		{"4/3 power, k=3", 3, true},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			fx := lbk5Cubic(t, tc.k, tc.numer4)
			if !fx.infinityIsZero {
				t.Fatalf("fixture must have provably zero residues at infinity")
			}
			scan := fx.scan(t)
			t.Logf("%s per-prime orders:%s", tc.name, lbk5Orders(scan.Orders))

			// The core verdict through the public log-part entry.
			_, err := IntegrateLogPart(fx.h, fx.basis, fx.D, nil, nil)
			var nonElem *NonElementaryLogPartError
			if !errors.As(err, &nonElem) {
				t.Fatalf("IntegrateLogPart: want a certified non-elementary error, got %v", err)
			}
			if nonElem.Status != "certified_non_elementary_mixed_residue_lattice" {
				t.Fatalf("status = %q, want certified_non_elementary_mixed_residue_lattice", nonElem.Status)
			}
			cert := nonElem.MixedResidueCertificate
			if cert == nil {
				t.Fatalf("certificate missing from the error")
			}
			if len(cert.PrimeOrders) == 0 || !strings.Contains(cert.Description, "Prop 5.3") ||
				!strings.Contains(cert.Description, "FULL residue divisors") {
				t.Fatalf("certificate did not come from the full-residue-divisor reduction: %q", cert.Description)
			}
			if !twoPrimeOrdersForceNonTorsion(cert.OrderP, cert.PrimeP, cert.OrderQ, cert.PrimeQ) {
				t.Errorf("certificate orders %d@%d, %d@%d are not actually incompatible",
					cert.OrderP, cert.PrimeP, cert.OrderQ, cert.PrimeQ)
			}
			// The published end-to-end verdict must agree: the integral is not elementary.
			res, err := IntegrateWithField(fx.f, fx.basis, fx.D, nil)
			if err != nil {
				t.Fatalf("IntegrateWithField: %v", err)
			}
			if res == nil || res.IsElementary {
				t.Fatalf("IntegrateWithField reported an elementary result: %+v", res)
			}
			// Every hypothesis of the residue criterion is checked by the reduction itself, so the
			// verdict is a proof and crosses the polynomial boundary as one.
			if cert.Proof != ResidueDivisorProofFullDivisor {
				t.Fatalf("certificate Proof = %q, want %q", cert.Proof, ResidueDivisorProofFullDivisor)
			}
			if res.Certificate == nil || res.Certificate.ResidueLatticeNonTorsion == nil ||
				res.Certificate.ResidueLatticeNonTorsion.Proof != ResidueDivisorProofFullDivisor {
				t.Fatalf("the full-residue-divisor proof was not attached to the result: %+v", res.Certificate)
			}
			if got := certifiedNonElementarySemantics(res); got != polynomial.IntegrationSemanticProvedNonElementary {
				t.Fatalf("bridge semantics %q, want %q", got, polynomial.IntegrationSemanticProvedNonElementary)
			}
		})
	}
}

// TestMixedResidueFullDivisorReduction_TorsionControlIsNotCertified is the soundness control. For
// (1+x³)^(1/3)/(1+2x³)² the residue divisor is 2-TORSION (a = b = c = 1, d = 2, ad = 2bc), so the
// integral is elementary in the divisor sense: the reduction must not certify, and at every
// usable prime each combination divisor must reduce to a point of order exactly 2 — the prime-to-p
// part of a torsion order is preserved, and 2 is prime to every good prime here.
func TestMixedResidueFullDivisorReduction_TorsionControlIsNotCertified(t *testing.T) {
	fx := lbk5Cubic(t, 2, false)
	if !fx.infinityIsZero {
		t.Fatalf("fixture must have provably zero residues at infinity")
	}
	scan := fx.scan(t)
	t.Logf("control per-prime orders:%s", lbk5Orders(scan.Orders))
	if scan.Certificate != nil {
		t.Fatalf("a 2-torsion residue divisor was certified NON-torsion: %s", scan.Certificate.Description)
	}
	bundle := fx.lattice(t)
	if want := 4 * bundle.Lattice.Rank; len(scan.Orders) < want {
		t.Fatalf("only %d orders recorded, want at least %d (two primes x every direction) for the control to mean anything",
			len(scan.Orders), want)
	}
	for _, o := range scan.Orders {
		if o.Order != 2 {
			t.Errorf("prime %d direction %d: order %d, want exactly 2", o.Prime, o.Direction, o.Order)
		}
	}
	// The public entry point must agree with the scan.
	if cert, ok := CertifyResidueLatticeNonTorsionByPlaceReduction(
		bundle.Field, bundle.Lattice, fx.A, fx.DPrime, fx.den, fx.basis, fx.Rz, fx.infinityIsZero); ok || cert != nil {
		t.Fatalf("control certified through the public entry point: %+v", cert)
	}
	// And so must the core verdict: IntegrateLogPart keeps its typed decline (an uncertified
	// NonElementaryLogPartError, as before), and no mixed residue-lattice certificate is attached.
	_, err := IntegrateLogPart(fx.h, fx.basis, fx.D, nil, nil)
	var nonElem *NonElementaryLogPartError
	if errors.As(err, &nonElem) &&
		(nonElem.MixedResidueCertificate != nil || strings.HasPrefix(nonElem.Status, "certified_non_elementary")) {
		t.Fatalf("IntegrateLogPart certified the 2-torsion control non-elementary: status %q: %v", nonElem.Status, err)
	}
}

// TestMixedResidueFullDivisorReduction_RefusesWithoutInfinityProof: the degree-zero argument needs the
// residues at infinity to be zero, so the entry point must decline whenever the caller cannot
// vouch for that, even on an input it would otherwise certify.
func TestMixedResidueFullDivisorReduction_RefusesWithoutInfinityProof(t *testing.T) {
	fx := lbk5Cubic(t, 3, false)
	bundle := fx.lattice(t)
	if cert, ok := CertifyResidueLatticeNonTorsionByPlaceReduction(
		bundle.Field, bundle.Lattice, fx.A, fx.DPrime, fx.den, fx.basis, fx.Rz, false); ok || cert != nil {
		t.Fatalf("certified without an infinity-residue proof: %+v", cert)
	}
	if cert, ok := CertifyResidueLatticeNonTorsionByPlaceReduction(
		bundle.Field, bundle.Lattice, fx.A, fx.DPrime, fx.den, fx.basis, fx.Rz, true); !ok || cert == nil {
		t.Fatalf("expected a certificate once the infinity residues are vouched for")
	}
}

// TestMixedResidueSinglePlaceGuard_OrbitWithSeveralPlaces pins the soundness guard on the single-place paths.
// For (1+x³)^(1/3)/(1+2x³)² every residue is carried by three places (multiplicity 3 in R(z)), yet
// kResiduePlaces finds exactly ONE K-rational place. A divisor built from it is a different class,
// so Phase D must not mark the orbit Built and the isolated-orbit certificate must not consume it.
func TestMixedResidueSinglePlaceGuard_OrbitWithSeveralPlaces(t *testing.T) {
	fx := lbk5Cubic(t, 2, false)
	bundle := fx.lattice(t)
	crf := bundle.Field
	if len(crf.Factors) != 1 || len(crf.OrbitMultiplicity) != 1 || crf.OrbitMultiplicity[0] != 3 {
		t.Fatalf("orbit structure: %d factors, multiplicities %v; want one orbit of multiplicity 3",
			len(crf.Factors), crf.OrbitMultiplicity)
	}
	factor := crf.Factors[0]
	kc := &kArith{P: factor, zVar: factor.Var}
	places, ok := kResiduePlaces(factor, fx.A, fx.DPrime, fx.den, fx.basis, kc)
	if !ok || len(places) != 1 {
		t.Fatalf("kResiduePlaces: ok=%v places=%d; this test needs the one-place case", ok, len(places))
	}
	if singleResiduePlaceCoversOrbit(places, fx.Rz, factor, kc) {
		t.Fatalf("single-place certificate guard accepted a multiplicity-3 orbit with one place")
	}
	if residuePlacesMatchMultiplicity(places, 3, kc) {
		t.Fatalf("multiplicity guard accepted one place for multiplicity 3")
	}
	sys, ok, err := BuildCombinationDivisorsOverK(crf, bundle.Lattice, fx.A, fx.DPrime, fx.den, nil, fx.basis, fx.D, nil)
	if err != nil || !ok || sys == nil {
		t.Fatalf("BuildCombinationDivisors: ok=%v err=%v", ok, err)
	}
	if sys.Places[0].Built {
		t.Fatalf("Phase D built a single place for an orbit whose residue sits at three places")
	}
	// The guard is not a blanket refusal: a matching count, an unknown multiplicity and a ramified
	// (y = 0) place all pass through.
	if !residuePlacesMatchMultiplicity(places, 1, kc) {
		t.Errorf("one place for multiplicity 1 must be accepted")
	}
	if !residuePlacesMatchMultiplicity(places, 0, kc) {
		t.Errorf("an unknown multiplicity must make no claim")
	}
	branch := []kResiduePlace{{rho: places[0].rho, r: polynomial.NewRationalZero()}}
	if !residuePlacesMatchMultiplicity(branch, 3, kc) {
		t.Errorf("a ramified place (y = 0) carries e copies of one root and must make no claim")
	}
}

// TestMixedResidueSinglePlaceGuard_ReproducerHasNoKRationalPlace records what Phase D sees for
// (1+x³)^(1/3)/(1+3x³)²: the roots of 1+3x³ are not in K = Q[z]/(z³ − c), so kResiduePlaces finds
// NO place (not one), and Phase D declines with Built = false for the orbit.
func TestMixedResidueSinglePlaceGuard_ReproducerHasNoKRationalPlace(t *testing.T) {
	fx := lbk5Cubic(t, 3, false)
	bundle := fx.lattice(t)
	factor := bundle.Field.Factors[0]
	kc := &kArith{P: factor, zVar: factor.Var}
	places, ok := kResiduePlaces(factor, fx.A, fx.DPrime, fx.den, fx.basis, kc)
	if !ok || len(places) != 0 {
		t.Fatalf("kResiduePlaces: ok=%v places=%d, want ok with no K-rational place", ok, len(places))
	}
	sys, ok, err := BuildCombinationDivisorsOverK(bundle.Field, bundle.Lattice, fx.A, fx.DPrime, fx.den, nil, fx.basis, fx.D, nil)
	if err != nil || !ok || sys == nil {
		t.Fatalf("BuildCombinationDivisors: ok=%v err=%v", ok, err)
	}
	if sys.Places[0].Built {
		t.Fatalf("Phase D built a place where none exists over K")
	}
}

// TestMixedResidueSinglePlaceGuard_KeepsGenuineSinglePlaceOrbit: the guard must not disturb the corpus case in
// which an orbit really has one place per root (multiplicity 1).
func TestMixedResidueSinglePlaceGuard_KeepsGenuineSinglePlaceOrbit(t *testing.T) {
	basis, _, A, DPrime, den, Rz, D := mixedPieceSetup(t, "independent mixed 2x3 sum [0 1]")
	crf, ok, err := BuildCommonResidueField(Rz, 100000, 0)
	if !ok || err != nil {
		t.Fatalf("common field: ok=%v err=%v", ok, err)
	}
	lat, err := crf.ResidueLattice()
	if err != nil {
		t.Fatalf("lattice: %v", err)
	}
	if len(crf.OrbitMultiplicity) != len(crf.Factors) {
		t.Fatalf("multiplicities %v not recorded for %d orbits", crf.OrbitMultiplicity, len(crf.Factors))
	}
	sys, ok, err := BuildCombinationDivisors(crf, lat, A, DPrime, den, nil, basis, D)
	if !ok || err != nil {
		t.Fatalf("combination divisors: ok=%v err=%v", ok, err)
	}
	for i, pd := range sys.Places {
		if !pd.Built {
			t.Errorf("orbit %d (multiplicity %d): place no longer built", i, crf.OrbitMultiplicity[i])
		}
	}
}

// TestMixedResidueFullDivisorReduction_PrincipalDivisorReducesToIdentity is an ELEMENTARY control with
// residues at several places. u = (y-1)/x on y³ = 1+x³ has div(u) = 2(0,1) - (0,w) - (0,w²), all
// finite, so ∫ du/u = log u is elementary and f = (y+y²)/(x(1+x³)) has residues 2 at (0,1) and -1
// at each of the two other places over x = 0: the residue -1 sits at TWO places, and the residue
// divisor 2(0,1) - (0,w) - (0,w²) is principal. Every combination divisor must reduce to the
// identity at every prime and nothing may be certified.
func TestMixedResidueFullDivisorReduction_PrincipalDivisorReducesToIdentity(t *testing.T) {
	x := polynomial.NewPolyVar("x")
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	M := x.Mul(x).Mul(x).Add(one)
	// f = (y + y^2) / (x (1+x^3)): build y/(..) + y^2/(..) as one polynomial in y.
	coef := polynomial.NewRationalFunc(one, x.Mul(M))
	ext := lbk5Extension(M, 3)
	rep := polynomial.NewPolyOverFieldMonomial("y", coef, 1).Add(polynomial.NewPolyOverFieldMonomial("y", coef, 2))
	fx := lbk5FromIntegrand(t, NewAlgebraicFunction(rep, ext), ext)
	if !fx.infinityIsZero {
		t.Fatalf("fixture must have provably zero residues at infinity")
	}
	bundle := fx.lattice(t)
	if got := bundle.Field.OrbitMultiplicity; len(got) != 2 ||
		!((got[0] == 1 && got[1] == 2) || (got[0] == 2 && got[1] == 1)) {
		t.Fatalf("orbit multiplicities %v, want {1, 2} (residue 2 at one place, residue -1 at two)", got)
	}
	scan := fx.scan(t)
	t.Logf("principal control per-prime orders:%s", lbk5Orders(scan.Orders))
	if scan.Certificate != nil {
		t.Fatalf("a principal divisor was certified non-torsion: %s", scan.Certificate.Description)
	}
	if len(scan.Orders) < 4 {
		t.Fatalf("only %d orders recorded: the control did not reach two usable primes", len(scan.Orders))
	}
	for _, o := range scan.Orders {
		if o.Order != 1 {
			t.Errorf("prime %d direction %d: order %d, want 1 (a principal divisor is the identity)", o.Prime, o.Direction, o.Order)
		}
	}
}

// lbk5FromIntegrand runs an already built integrand through Hermite reduction and the residue
// polynomial, for fixtures that are not of the shape numer·y^n/denSq.
func lbk5FromIntegrand(t *testing.T, f *AlgebraicFunction, ext *AlgebraicExtension) *lbk5Fixture {
	t.Helper()
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("basis: %v", err)
	}
	D := polynomial.CreateBaseDiffOperator("x")
	field := polynomial.NewDifferentialField("x")
	_, h, err := HermiteReduce(f, basis, D)
	if err != nil {
		t.Fatalf("hermite: %v", err)
	}
	coords, _ := getCoordinates(h, basis, polynomial.NoOpTracer{})
	den, _, err := prepareHermiteData(coords, "x")
	if err != nil {
		t.Fatalf("den: %v", err)
	}
	dRat := polynomial.NewRationalFunc(polyOverFieldToPolyMV(den), polynomial.NewPolyConst(big.NewRat(1, 1)))
	A := h.Scale(dRat)
	DPrime, Rz, err := computeResiduePolynomialFromNormInterpolation(A, den, basis, D, field)
	if err != nil {
		t.Fatalf("residue polynomial: %v", err)
	}
	probe := newInfinityResidueProbe(h, basis, D, field)
	return &lbk5Fixture{
		f: f, h: h, A: A, basis: basis, DPrime: DPrime, den: den, Rz: Rz, D: D, field: field,
		infinityIsZero: probe.provedNoNonzeroResidues(),
	}
}

// TestMixedResidueFullDivisorReduction_SqrtCubicTorsionControl exercises the y² = cubic model. On
// y² = x³ + 1 the points (2, ±3) are torsion (the curve's torsion group is Z/6 with (2,3) of order
// 6), so the residue divisor (2,3) - (2,-3) = 2·(2,3) of  y/(x-2)²  has order exactly 3: every
// usable prime must give order 3 and nothing may be certified.
func TestMixedResidueFullDivisorReduction_SqrtCubicTorsionControl(t *testing.T) {
	x := polynomial.NewPolyVar("x")
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	M := x.Mul(x).Mul(x).Add(one)
	xm2 := x.Sub(polynomial.NewPolyConst(big.NewRat(2, 1)))
	fx := lbk5Curve(t, M, 2, one, 1, xm2.Mul(xm2))
	if !fx.infinityIsZero {
		t.Fatalf("fixture must have provably zero residues at infinity")
	}
	scan := fx.scan(t)
	t.Logf("sqrt-cubic control per-prime orders:%s", lbk5Orders(scan.Orders))
	if scan.Certificate != nil {
		t.Fatalf("a 3-torsion divisor was certified non-torsion: %s", scan.Certificate.Description)
	}
	if len(scan.Orders) < 4 {
		t.Fatalf("only %d orders recorded: the control did not reach two usable primes", len(scan.Orders))
	}
	for _, o := range scan.Orders {
		if o.Order != 3 {
			t.Errorf("prime %d direction %d: order %d, want exactly 3", o.Prime, o.Direction, o.Order)
		}
	}
}

// Tests for the per-prime cubic Weierstrass model (Ferratica-37zj).
//
// For y^3 = M(x) with deg M = 3 the Q-model needs a rational root of M and a rational-cube leading
// coefficient, so (2+x^3)^(1/3)/(1+3x^3)^2 was never certified. The reduction uses the model only
// modulo p, and the order of a degree-0 divisor class is intrinsic to the reduced curve, so
// perPrimeCubicModel builds the model separately at each prime.

// lbk5Poly builds  coeffs[0] + coeffs[1] x + ...  (index = exponent).
func lbk5Poly(coeffs ...*big.Rat) *polynomial.PolyMV {
	x := polynomial.NewPolyVar("x")
	out := polynomial.NewPolyConst(big.NewRat(0, 1))
	xPow := polynomial.NewPolyConst(big.NewRat(1, 1))
	for _, c := range coeffs {
		out = out.Add(polynomial.NewPolyConst(c).Mul(xPow))
		xPow = xPow.Mul(x)
	}
	return out
}

// lbk5Sq builds  y / den(x)^2  on y^3 = M(x).
func lbk5Sq(t *testing.T, M, den *polynomial.PolyMV) *lbk5Fixture {
	t.Helper()
	return lbk5Curve(t, M, 3, polynomial.NewPolyConst(big.NewRat(1, 1)), 1, den.Mul(den))
}

// lbk5OrdersAt returns the set of distinct orders recorded at prime p.
func lbk5OrdersAt(orders []PlaceReductionOrder, p int64) map[int64]bool {
	out := map[int64]bool{}
	for _, o := range orders {
		if o.Prime == p {
			out[o.Order] = true
		}
	}
	return out
}

// TestPerPrimeCubicModel_MapsFpPointsOntoWeierstrassCurve is the hand verification of the model. At
// every prime where it is built, every F_p-point (x, y) of y^3 = M(x) with x != rb must map onto
// E_p: Y^2 = X^3 + curveB; the map must be injective there; and the point count must agree,
// #E_p(F_p) = #{(x, y): y^3 = M(x)} + #{s: s^3 = a_3}. The second term counts the points at
// infinity (v^3 = a_3 in the chart x = 1/u, y = v/u, smooth because 3 v^2 != 0), so the
// count identity checks curveB independently of the map.
func TestPerPrimeCubicModel_MapsFpPointsOntoWeierstrassCurve(t *testing.T) {
	r := func(n int64) *big.Rat { return big.NewRat(n, 1) }
	cases := []struct {
		name string
		M    []*big.Rat
	}{
		{"x^3+2", []*big.Rat{r(2), r(0), r(0), r(1)}},
		{"2x^3+1", []*big.Rat{r(1), r(0), r(0), r(2)}},
		{"x^3-x+1 (general cubic, a1 != 0)", []*big.Rat{r(1), r(-1), r(0), r(1)}},
		{"3x^3+x^2+5", []*big.Rat{r(5), r(0), r(1), r(3)}},
		{"x^3+1/7 (rational coefficient)", []*big.Rat{big.NewRat(1, 7), r(0), r(0), r(1)}},
	}
	primes := []int64{5, 7, 11, 13, 17, 19, 31, 37, 43, 61, 67, 73, 79, 103, 109, 127, 157, 223, 229, 277, 307, 439, 643, 997}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			ext := lbk5Extension(lbk5Poly(tc.M...), 3)
			a, ok := placeReductionCubicRadicand(ext)
			if !ok {
				t.Fatalf("placeReductionCubicRadicand declined a monic-binomial cubic radicand of degree 3")
			}
			if _, qOK := placeReductionModel(ext); qOK {
				t.Fatalf("this case must have no Q-model, or it does not exercise the per-prime model")
			}
			built, checked := 0, 0
			for _, p := range primes {
				model, ok := perPrimeCubicModel(a, p)
				if !ok {
					continue
				}
				built++
				bMod, okb := ratModP(model.curveB, p)
				if !okb || bMod == 0 {
					t.Fatalf("p=%d: curveB = %v is not a nonzero residue", p, model.curveB)
				}
				rb, _ := ratModP(model.cr, p)
				var c [4]int64
				for i := range c {
					c[i], _ = ratModP(a[i], p)
				}
				// M(x) mod p by Horner's rule, from the reduced coefficients c[i] of a_i.
				mVal := func(x int64) int64 {
					acc := int64(0)
					for i := 3; i >= 0; i-- {
						acc = modFp(acc*x+c[i], p)
					}
					return acc
				}
				if mVal(rb) != 0 {
					t.Fatalf("p=%d: rb=%d is not a root of M mod p", p, rb)
				}
				affine := int64(0)
				image := map[[2]int64]bool{}
				for x := int64(0); x < p; x++ {
					for y := int64(0); y < p; y++ {
						if modFp(y*y%p*y, p) != mVal(x) {
							continue
						}
						affine++
						pt, okPt := model.pointModP(x, y, p)
						if x == rb {
							if okPt {
								t.Errorf("p=%d: the map is undefined at x = rb but returned a point", p)
							}
							continue
						}
						if !okPt {
							t.Fatalf("p=%d: the map is undefined at (%d, %d)", p, x, y)
						}
						if !ecIsOnCurveFp(pt, 0, bMod, p) {
							t.Fatalf("p=%d: (%d, %d) on y^3 = M mapped to (%d, %d), which is NOT on Y^2 = X^3 + %d",
								p, x, y, pt.x, pt.y, bMod)
						}
						key := [2]int64{pt.x, pt.y}
						if image[key] {
							t.Fatalf("p=%d: two points of y^3 = M map to (%d, %d): the map is not injective", p, pt.x, pt.y)
						}
						image[key] = true
						checked++
					}
				}
				infinity := int64(0)
				for s := int64(1); s < p; s++ {
					if modFp(s*s%p*s, p) == c[3] {
						infinity++
					}
				}
				if want, got := affine+infinity, weierstrassOrderModP(0, bMod, p); want != got {
					t.Errorf("p=%d: #C(F_p) = %d affine + %d at infinity = %d, but #E_p(F_p) = %d", p, affine, infinity, want, got)
				}
			}
			if built < 4 || checked < 20 {
				t.Fatalf("model built at only %d of %d primes, %d points checked: the test does not mean anything", built, len(primes), checked)
			}
			t.Logf("%s: model built at %d of %d primes, %d affine points mapped onto E_p", tc.name, built, len(primes), checked)
		})
	}
}

// TestPerPrimeCubicModel_DeclinesWhenNotApplicable: every skip condition declines (never errs, never
// yields a model) and the structural precondition rejects other shapes.
func TestPerPrimeCubicModel_DeclinesWhenNotApplicable(t *testing.T) {
	r := func(n int64) *big.Rat { return big.NewRat(n, 1) }
	radicand := func(coeffs ...*big.Rat) [4]*big.Rat {
		ext := lbk5Extension(lbk5Poly(coeffs...), 3)
		a, ok := placeReductionCubicRadicand(ext)
		if !ok {
			t.Fatalf("radicand extraction declined")
		}
		return a
	}
	declines := []struct {
		name string
		a    [4]*big.Rat
		p    int64
	}{
		{"leading coefficient 2 is not a cube mod 7", radicand(r(1), r(0), r(0), r(2)), 7},
		{"x^3-x+1 is singular mod 23 (discriminant -23)", radicand(r(1), r(-1), r(0), r(1)), 23},
		{"x^3-x+1 has no root mod 13", radicand(r(1), r(-1), r(0), r(1)), 13},
		{"a coefficient denominator divisible by p", radicand(big.NewRat(1, 7), r(0), r(0), r(1)), 7},
		{"leading coefficient divisible by p", radicand(r(1), r(0), r(0), r(13)), 13},
		{"p < 5", radicand(r(2), r(0), r(0), r(1)), 3},
	}
	for _, tc := range declines {
		if m, ok := perPrimeCubicModel(tc.a, tc.p); ok || m != nil {
			t.Errorf("%s: want a decline, got a model %+v", tc.name, m)
		}
	}
	// Structural precondition: only a monic binomial y^3 - M(x) with deg M exactly 3.
	for name, ext := range map[string]*AlgebraicExtension{
		"deg M = 4": lbk5Extension(lbk5Poly(r(1), r(0), r(0), r(0), r(1)), 3),
		"deg M = 2": lbk5Extension(lbk5Poly(r(1), r(0), r(1)), 3),
		"y^2 = M":   lbk5Extension(lbk5Poly(r(1), r(0), r(0), r(1)), 2),
	} {
		if _, ok := placeReductionCubicRadicand(ext); ok {
			t.Errorf("%s: the per-prime cubic model must not apply", name)
		}
	}
	// A degree-2 radicand keeps its Q-model, so the per-prime model is not consulted for it.
	deg2 := lbk5Extension(lbk5Poly(r(1), r(0), r(1)), 3)
	if _, ok := placeReductionModel(deg2); !ok {
		t.Errorf("a degree-2 radicand lost its Q-model")
	}
}

// lbk5CertifiedCase runs one integrand y/den^2 through the scan and the core verdict, and checks the
// orders at the two primes the main session's independent Python oracle (per-prime model, separate
// code) reports.
func lbk5CertifiedCase(t *testing.T, fx *lbk5Fixture, orderP int64, p int64, orderQ int64, q int64) {
	t.Helper()
	if !fx.infinityIsZero {
		t.Fatalf("fixture must have provably zero residues at infinity")
	}
	if _, ok := placeReductionModel(fx.basis.Extension); ok {
		t.Fatalf("this fixture must have no Q-model, or it does not exercise the per-prime model")
	}
	if !placeReductionModelAvailable(fx.basis.Extension) {
		t.Fatalf("the per-prime model must make the reduction available")
	}
	scan := fx.scan(t)
	t.Logf("per-prime orders:%s", lbk5Orders(scan.Orders))
	if got := lbk5OrdersAt(scan.Orders, p); len(got) != 1 || !got[orderP] {
		t.Errorf("orders at p=%d: %v, oracle says exactly {%d}", p, got, orderP)
	}
	if got := lbk5OrdersAt(scan.Orders, q); len(got) != 1 || !got[orderQ] {
		t.Errorf("orders at p=%d: %v, oracle says exactly {%d}", q, got, orderQ)
	}
	if scan.Certificate == nil {
		t.Fatalf("no certificate from the scan")
	}
	// The core verdict through the public log-part entry.
	_, err := IntegrateLogPart(fx.h, fx.basis, fx.D, nil, nil)
	var nonElem *NonElementaryLogPartError
	if !errors.As(err, &nonElem) {
		t.Fatalf("IntegrateLogPart: want a certified non-elementary error, got %v", err)
	}
	if nonElem.Status != "certified_non_elementary_mixed_residue_lattice" {
		t.Fatalf("status = %q, want certified_non_elementary_mixed_residue_lattice", nonElem.Status)
	}
	cert := nonElem.MixedResidueCertificate
	if cert == nil || !strings.Contains(cert.Description, "FULL residue divisors") {
		t.Fatalf("certificate did not come from the full-residue-divisor reduction: %+v", cert)
	}
	if cert.PrimeP != p || cert.OrderP != orderP || cert.PrimeQ != q || cert.OrderQ != orderQ {
		t.Errorf("certificate %d@%d, %d@%d, want %d@%d, %d@%d",
			cert.OrderP, cert.PrimeP, cert.OrderQ, cert.PrimeQ, orderP, p, orderQ, q)
	}
	if !twoPrimeOrdersForceNonTorsion(cert.OrderP, cert.PrimeP, cert.OrderQ, cert.PrimeQ) {
		t.Errorf("certificate orders are not actually incompatible")
	}
	res, err := IntegrateWithField(fx.f, fx.basis, fx.D, nil)
	if err != nil {
		t.Fatalf("IntegrateWithField: %v", err)
	}
	if res == nil || res.IsElementary {
		t.Fatalf("IntegrateWithField reported an elementary result: %+v", res)
	}
}

// TestMixedResidueFullDivisorReduction_PerPrimeModel_TwoPlusXCubed: (2+x^3)^(1/3)/(1+3x^3)^2. M = 2+x^3
// has no rational root, so only the per-prime model applies. Oracle: order 19 at p=643, 28 at p=997.
func TestMixedResidueFullDivisorReduction_PerPrimeModel_TwoPlusXCubed(t *testing.T) {
	x := polynomial.NewPolyVar("x")
	c := func(n int64) *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(n, 1)) }
	x3 := x.Mul(x).Mul(x)
	lbk5CertifiedCase(t, lbk5Sq(t, x3.Add(c(2)), x3.Mul(c(3)).Add(c(1))), 19, 643, 28, 997)
}

// TestMixedResidueFullDivisorReduction_PerPrimeModel_OnePlusTwoXCubed: (1+2x^3)^(1/3)/(3+x^3)^2. Its
// leading coefficient 2 is not a rational cube, and it is birational to the previous case via
// x -> 1/x, so the oracle orders are the same: 19 at p=643, 28 at p=997.
func TestMixedResidueFullDivisorReduction_PerPrimeModel_OnePlusTwoXCubed(t *testing.T) {
	x := polynomial.NewPolyVar("x")
	c := func(n int64) *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(n, 1)) }
	x3 := x.Mul(x).Mul(x)
	lbk5CertifiedCase(t, lbk5Sq(t, x3.Mul(c(2)).Add(c(1)), x3.Add(c(3))), 19, 643, 28, 997)
}

// TestMixedResidueFullDivisorReduction_PerPrimeModel_TorsionControl: (2+x^3)^(1/3)/(1+x^3)^2 has
// a = 2, b = 1, c = 1, d = 1, so ad = 2bc and the residue divisor is 2-TORSION. The reduction must
// not certify, and at every usable prime the order is exactly 2. The oracle's usable primes below
// 300 are 31, 43, 109, 127, 157, 223, 229, 277; the scan admits the same set (it also reaches 283,
// 307, 397, 433 before its budget of 12 usable primes).
func TestMixedResidueFullDivisorReduction_PerPrimeModel_TorsionControl(t *testing.T) {
	x := polynomial.NewPolyVar("x")
	c := func(n int64) *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(n, 1)) }
	x3 := x.Mul(x).Mul(x)
	fx := lbk5Sq(t, x3.Add(c(2)), x3.Add(c(1)))
	if !fx.infinityIsZero {
		t.Fatalf("fixture must have provably zero residues at infinity")
	}
	if _, ok := placeReductionModel(fx.basis.Extension); ok {
		t.Fatalf("this fixture must have no Q-model, or it does not exercise the per-prime model")
	}
	scan := fx.scan(t)
	t.Logf("control per-prime orders:%s", lbk5Orders(scan.Orders))
	if scan.Certificate != nil {
		t.Fatalf("a 2-torsion residue divisor was certified NON-torsion: %s", scan.Certificate.Description)
	}
	for _, p := range []int64{31, 43, 109, 127, 157, 223, 229, 277} {
		if got := lbk5OrdersAt(scan.Orders, p); len(got) != 1 || !got[2] {
			t.Errorf("orders at oracle prime p=%d: %v, want exactly {2}", p, got)
		}
	}
	for _, o := range scan.Orders {
		if o.Order != 2 {
			t.Errorf("prime %d direction %d: order %d, want exactly 2", o.Prime, o.Direction, o.Order)
		}
	}
	// The core verdict keeps its uncertified decline.
	_, err := IntegrateLogPart(fx.h, fx.basis, fx.D, nil, nil)
	var nonElem *NonElementaryLogPartError
	if errors.As(err, &nonElem) &&
		(nonElem.MixedResidueCertificate != nil || strings.HasPrefix(nonElem.Status, "certified_non_elementary")) {
		t.Fatalf("IntegrateLogPart certified the 2-torsion control non-elementary: status %q: %v", nonElem.Status, err)
	}
}

// TestMixedResidueFullDivisorReduction_QModelPathUnchanged: (1+x^3)^(1/3)/(1+3x^3)^2 has a rational
// root (-1) and leading coefficient 1, so the Q-model is used exactly as before the per-prime model
// existed, and the orders are unchanged: 6 at p=307, 13 at p=439.
func TestMixedResidueFullDivisorReduction_QModelPathUnchanged(t *testing.T) {
	fx := lbk5Cubic(t, 3, false)
	if _, ok := placeReductionModel(fx.basis.Extension); !ok {
		t.Fatalf("this fixture must keep its Q-model")
	}
	scan := fx.scan(t)
	t.Logf("Q-model per-prime orders:%s", lbk5Orders(scan.Orders))
	if got := lbk5OrdersAt(scan.Orders, 307); len(got) != 1 || !got[6] {
		t.Errorf("orders at p=307: %v, want exactly {6}", got)
	}
	if got := lbk5OrdersAt(scan.Orders, 439); len(got) != 1 || !got[13] {
		t.Errorf("orders at p=439: %v, want exactly {13}", got)
	}
	if scan.Certificate == nil {
		t.Fatalf("the Q-model reproducer no longer certifies")
	}
}
