package algebraic

import (
	"errors"
	"math/big"
	"os"
	"strings"
	"testing"
	"time"

	"ferratica/polynomial"
)

// Tests for residue_orbit_relation_module.go: when a fired isolated-orbit NonTorsionCertificate is a
// proof. Decision: docs/reviews/2026-10-19-isolated-orbit-relation-module.md.

// relationLogPartData is the log-part input IntegrateLogPart builds from f: the Hermite remainder h,
// A = h·den, D' and the finite residue polynomial R(z).
type relationLogPartData struct {
	h, A        *AlgebraicFunction
	DPrime, den *polynomial.PolyOverField
	Rz          *polynomial.PolyOverField
	factors     []*polynomial.PolyOverField
}

func relationLogPartSetup(t *testing.T, f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator) relationLogPartData {
	t.Helper()
	_, h, err := HermiteReduce(f, basis, D)
	if err != nil {
		t.Fatalf("hermite: %v", err)
	}
	coords, err := getCoordinates(h, basis, polynomial.NoOpTracer{})
	if err != nil {
		t.Fatalf("coordinates: %v", err)
	}
	den, _, err := prepareHermiteData(coords, basis.Extension.BaseVar)
	if err != nil {
		t.Fatalf("den: %v", err)
	}
	dRat := polynomial.NewRationalFunc(polyOverFieldToPolyMV(den), polynomial.NewPolyConst(big.NewRat(1, 1)))
	A := h.Scale(dRat)
	DPrime, Rz, err := computeResiduePolynomialFromNormInterpolation(A, den, basis, D, polynomial.NewDifferentialField("x"))
	if err != nil {
		t.Fatalf("residue polynomial: %v", err)
	}
	factors, err := factorResiduePolynomial(Rz)
	if err != nil {
		t.Fatalf("factor R: %v", err)
	}
	return relationLogPartData{h: h, A: A, DPrime: DPrime, den: den, Rz: Rz, factors: factors}
}

// binomialCurve builds y^n = M(x) with M given by its rational coefficients (index = degree).
func binomialCurve(t *testing.T, n int, coeffs ...int64) (*AlgebraicExtension, *IntegralBasis) {
	t.Helper()
	M := polynomial.NewPolyConst(big.NewRat(0, 1))
	xPow := polynomial.NewPolyConst(big.NewRat(1, 1))
	x := polynomial.NewPolyVar("x")
	for _, c := range coeffs {
		if c != 0 {
			M = M.Add(polynomial.NewPolyConst(big.NewRat(c, 1)).Mul(xPow))
		}
		xPow = xPow.Mul(x)
	}
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	mRF := polynomial.NewRationalFunc(M, polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, n).Add(polynomial.NewPolyOverFieldConst(mRF.Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("basis: %v", err)
	}
	return ext, basis
}

func ratElem(ext *AlgebraicExtension, num, den *polynomial.PolyMV) *AlgebraicFunction {
	return NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(num, den)), ext)
}

func constElem(ext *AlgebraicExtension, v int64) *AlgebraicFunction {
	return ratElem(ext, polynomial.NewPolyConst(big.NewRat(v, 1)), polynomial.NewPolyConst(big.NewRat(1, 1)))
}

// translatedTorsionControl builds the audit's counterexample on E: y² = x³ − 2 exactly. The
// differential k·dx/(x·y), k = −2, has residues ±√k at the 3-torsion points T = (0, √k) and
// −T = σT, and is elementary: it is (√k/3)·dlog((y − √k)/(y + √k)). Its pullback by the
// translation τ(Q) = Q − R, R = (3, 5) ∈ E(Q) of infinite order, is h dx = k·dx'/(x'·y') with
// (x', y') = Q − R. h has residues √k at P = R + T and −√k at σP = R − T: a trace-zero quadratic
// orbit whose place class [P − O] = R + T is NON-torsion while its divisor P − σP ~ 2T is torsion,
// so h dx is elementary, (√k/3)·dlog of the pulled-back function.
func translatedTorsionControl(t *testing.T) (*AlgebraicFunction, *IntegralBasis) {
	t.Helper()
	ext, basis := binomialCurve(t, 2, -2, 0, 0, 1) // y² = x³ − 2
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
	xE := ratElem(ext, polynomial.NewPolyVar("x"), one)
	yE := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalConst(big.NewRat(1, 1)), 1), ext)
	// Q + (−R), −R = (3, −5): λ = (y + 5)/(x − 3), x' = λ² − x − 3, y' = λ·(x − x') − y.
	lam := yE.Add(constElem(ext, 5)).Mul(mustInv(t, xE.Add(constElem(ext, -3))))
	xp := lam.Mul(lam).Add(xE.Scale(minusOne)).Add(constElem(ext, -3))
	yp := lam.Mul(xE.Add(xp.Scale(minusOne))).Add(yE.Scale(minusOne))
	dxp, err := xp.Deriv(polynomial.CreateBaseDiffOperator("x"))
	if err != nil {
		t.Fatalf("derivative: %v", err)
	}
	h := dxp.Mul(mustInv(t, xp.Mul(yp))).Scale(polynomial.NewRationalConst(big.NewRat(-2, 1)))
	return h, basis
}

// TestResidueOrbitRelation_TorsionDifferenceControl is the soundness control the audit asked for:
// the trace-zero quadratic orbit ±√−2 at P, σP with P − σP torsion. The class certificate DOES fire
// on it ([P − O] = R + T is non-torsion), and no relation-module argument may turn that into a proof:
// the integrand is not pure, and the orbit's residues have trace zero. The integral itself must never
// be reported non-elementary.
func TestResidueOrbitRelation_TorsionDifferenceControl(t *testing.T) {
	h, basis := translatedTorsionControl(t)
	ext := basis.Extension
	D := polynomial.CreateBaseDiffOperator("x")
	if _, pure := pureRadicalExponent(h, ext); pure {
		t.Fatalf("the control integrand is pure; it was meant to carry both a Q(x) part and a y part: %s", h.Rep)
	}
	data := relationLogPartSetup(t, h, basis, D)
	t.Logf("R(z) = %s", data.Rz)
	var orbit *polynomial.PolyOverField
	for _, g := range data.factors {
		if g != nil && g.Degree() == 2 {
			orbit = g
		}
	}
	if orbit == nil {
		t.Fatalf("no quadratic residue orbit in R(z) = %s", data.Rz)
	}
	if tr, ok := orbitTraceNumerator(orbit); !ok || tr.Sign() != 0 {
		t.Fatalf("orbit %s is meant to have trace zero", orbit)
	}
	if !residueOrbitLatticeIsolated(orbit, data.factors) {
		t.Fatalf("the quadratic orbit should be the only nonzero residue orbit of R(z) = %s", data.Rz)
	}
	model, okM := placeReductionModel(ext)
	if !okM || model.kind != g1ModelSqrtCubic {
		t.Fatalf("expected the sqrt-cubic model for y² = x³ − 2")
	}
	kc := &kArith{P: orbit, zVar: orbit.Var}
	places, okP := kResiduePlaces(orbit, data.A, data.DPrime, data.den, basis, kc)
	if !okP || len(places) != 1 {
		t.Fatalf("places ok=%v count=%d, want the single place P over K = Q(√−2)", okP, len(places))
	}
	cert, fired := certifyResidueClassNonTorsionDeg2(orbit, model, places[0].rho, places[0].r)
	if !fired {
		t.Fatalf("the class certificate was expected to fire: [P − O] = R + T is non-torsion")
	}
	t.Logf("fired: %s", cert.Description)
	for _, kind := range []isolatedOrbitCertificateKind{isolatedOrbitClassCertificate, isolatedOrbitTracelessCertificate} {
		if w, ok := isolatedOrbitRelationWitness(kind, data.h, data.Rz, orbit, data.factors, places[0], kc, basis, D); ok {
			t.Fatalf("kind %d: a relation-module proof accepted the torsion-difference orbit (%s): %s",
				kind, w.Proof, w.Description)
		}
	}
	res, err := IntegrateWithField(h, basis, D, polynomial.NewDifferentialField("x"))
	if err != nil {
		var ne *NonElementaryLogPartError
		if errors.As(err, &ne) && ne.carriesProof() {
			t.Fatalf("the elementary control was proved non-elementary: %v", err)
		}
		t.Logf("control declined with an error: %v", err)
		return
	}
	if res == nil {
		t.Fatalf("no result")
	}
	if !res.IsElementary && res.Certificate.provesNonElementary() {
		t.Fatalf("the elementary control was PROVED non-elementary: %s", res.Certificate.Reason)
	}
	t.Logf("control outcome: elementary=%v", res.IsElementary)
}

// zPoly builds a polynomial in z with rational coefficients (index = degree).
func zPoly(coeffs ...int64) *polynomial.PolyOverField {
	out := polynomial.NewPolyOverFieldZero()
	for e, c := range coeffs {
		if c == 0 {
			continue
		}
		rc := polynomial.NewRationalConst(big.NewRat(c, 1))
		if e == 0 {
			out = out.Add(polynomial.NewPolyOverFieldConst(rc))
			continue
		}
		out = out.Add(polynomial.NewPolyOverFieldMonomial("z", rc, e))
	}
	out.Var = "z"
	return out
}

func bigInts(vs ...int64) []*big.Int {
	out := make([]*big.Int, len(vs))
	for i, v := range vs {
		out[i] = big.NewInt(v)
	}
	return out
}

func sameInts(a []*big.Int, b ...int64) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i].Cmp(big.NewInt(b[i])) != 0 {
			return false
		}
	}
	return true
}

// TestResidueOrbitRelation_FibrePowerPolynomial pins the fibre extraction: the nonzero part of R must
// be squarefree (one place per residue) and a polynomial in z^n, and S(w) is read off it.
func TestResidueOrbitRelation_FibrePowerPolynomial(t *testing.T) {
	// z²·(343z⁶ − 49z³ + 2): the reference row's R, with two zero residues.
	R := zPoly(2, 0, 0, -49, 0, 0, 343).Mul(zPoly(0, 0, 1))
	if S, ok := fibrePowerPolynomial(R, 3); !ok || !sameInts(S, 2, -49, 343) {
		t.Fatalf("S = %v ok=%v, want [2 -49 343]", S, ok)
	}
	// z³ − 1 = (z − 1)(z² + z + 1): a rational fibre splits over Q, the product is still in z³.
	if S, ok := fibrePowerPolynomial(zPoly(-1, 0, 0, 1), 3); !ok || !sameInts(S, -1, 1) {
		t.Fatalf("z^3-1: S = %v ok=%v, want [-1 1]", S, ok)
	}
	// A repeated nonzero factor means several places per residue: no claim.
	if _, ok := fibrePowerPolynomial(zPoly(-2, 0, 0, 1).Mul(zPoly(-2, 0, 0, 1)), 3); ok {
		t.Fatalf("(z^3-2)^2 has two places per residue and must decline")
	}
	// Residues not closed under multiplication by ω: not a pure integrand's residue set.
	if _, ok := fibrePowerPolynomial(zPoly(-2, 0, 1), 3); ok {
		t.Fatalf("z^2-2 is not a polynomial in z^3 and must decline")
	}
	// No nonzero residue at all: S = 1.
	if S, ok := fibrePowerPolynomial(zPoly(0, 0, 1), 3); !ok || !sameInts(S, 1) {
		t.Fatalf("z^2: S = %v ok=%v, want [1]", S, ok)
	}
}

// TestResidueOrbitRelation_PlaneCubicInfinityFibrePower pins the exact residues at the three places
// over x = ∞ of y³ = a₃x³ + …: −λ·s^e at the branch y/x → s when deg G = −(e+1), zero below, and a
// decline for a higher-order pole.
func TestResidueOrbitRelation_PlaneCubicInfinityFibrePower(t *testing.T) {
	x := polynomial.NewPolyVar("x")
	c := func(v int64) *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(v, 1)) }
	pure := func(ext *AlgebraicExtension, num, den *polynomial.PolyMV, e int) *AlgebraicFunction {
		return NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalFunc(num, den), e), ext)
	}
	ext, _ := binomialCurve(t, 3, 1, 1, 1, 1) // y³ = x³+x²+x+1, s = 1
	q := x.Mul(x).Add(x).Add(c(2))
	// −y/(x²+x+2): λ = −1, e = 1, deg G = −2 = −(e+1): c = 1, a = 1. (The 3x3 [1 1] corpus row.)
	if a, ok := planeCubicInfinityFibrePower(pure(ext, c(-1), q, 1), ext, 1); !ok || a == nil || a.Cmp(big.NewRat(1, 1)) != 0 {
		t.Fatalf("-y/(x^2+x+2): a = %v ok=%v, want 1", a, ok)
	}
	// y/(x³+2): deg G = −3 < −2, so f dx is holomorphic at infinity.
	if a, ok := planeCubicInfinityFibrePower(pure(ext, c(1), x.Mul(x).Mul(x).Add(c(2)), 1), ext, 1); !ok || a != nil {
		t.Fatalf("y/(x^3+2): a = %v ok=%v, want nil, true", a, ok)
	}
	// y/(x−2): deg G = −1 > −2, a double pole at infinity: decline.
	if _, ok := planeCubicInfinityFibrePower(pure(ext, c(1), x.Add(c(-2)), 1), ext, 1); ok {
		t.Fatalf("y/(x-2) has a higher-order pole at infinity and must decline")
	}
	// y³ = 8x³ + 1 (s = 2), y²/(3x³ + 5): λ = 1/3, e = 2, deg G = −3: c = −(1/3)·4, a = −64/27.
	ext8, _ := binomialCurve(t, 3, 1, 0, 0, 8)
	if a, ok := planeCubicInfinityFibrePower(pure(ext8, c(1), c(3).Mul(x).Mul(x).Mul(x).Add(c(5)), 2), ext8, 2); !ok || a == nil || a.Cmp(big.NewRat(-64, 27)) != 0 {
		t.Fatalf("y^2/(3x^3+5) on y^3 = 8x^3+1: a = %v ok=%v, want -64/27", a, ok)
	}
}

// TestResidueOrbitRelation_KummerSeparatingPrime pins the independence witness, including the
// dependent control: cube roots of 1 and 8 differ by the rational factor 2, so β₂ = 2β₁ and no prime
// may separate them.
func TestResidueOrbitRelation_KummerSeparatingPrime(t *testing.T) {
	// (w − 2)(w − 3): 2/3 is not a cube, so some split prime separates them.
	if p, ok := kummerSeparatingPrime(bigInts(6, -5, 1), 3); !ok || p%3 != 1 {
		t.Fatalf("(w-2)(w-3): p=%d ok=%v, want a prime ≡ 1 mod 3", p, ok)
	}
	// The reference row's S = 343w² − 49w + 2.
	if _, ok := kummerSeparatingPrime(bigInts(2, -49, 343), 3); !ok {
		t.Fatalf("343w^2-49w+2: no separating prime")
	}
	// DEPENDENT: (w − 1)(w − 8) = w² − 9w + 8. Both roots are cubes at every prime.
	if p, ok := kummerSeparatingPrime(bigInts(8, -9, 1), 3); ok {
		t.Fatalf("(w-1)(w-8) has β₂ = 2β₁ (Q-dependent) but p=%d separated them", p)
	}
	// DEPENDENT for n = 2: (w − 2)(w − 8), √8 = 2√2.
	if p, ok := kummerSeparatingPrime(bigInts(16, -10, 1), 2); ok {
		t.Fatalf("(w-2)(w-8) has √8 = 2√2 but p=%d separated them", p)
	}
	// One fibre needs no prime.
	if p, ok := kummerSeparatingPrime(bigInts(-5, 1), 3); !ok || p != 0 {
		t.Fatalf("one fibre: p=%d ok=%v, want 0, true", p, ok)
	}
	// More fibres than classes can never be separated: immediate decline.
	if _, ok := kummerSeparatingPrime(bigInts(24, -50, 35, -10, 1), 3); ok {
		t.Fatalf("four fibres cannot be separated into three cube classes")
	}
}

// TestResidueOrbitRelation_PrimeDegreeArguments pins arguments (2) and (3) on exact synthetic data
// (no corpus row reaches them today: pure integrands are covered by the automorphism, and on
// y³ = M every orbit's field ramifies at 3, so the disjointness gate never opens there).
func TestResidueOrbitRelation_PrimeDegreeArguments(t *testing.T) {
	_, basis := binomialCurve(t, 3, 1, 0, 1) // y³ = x² + 1: direct model, one place at infinity
	D := polynomial.CreateBaseDiffOperator("x")
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	place := kResiduePlace{rho: polynomial.NewRationalConst(big.NewRat(2, 1)), r: one}
	z := zPoly(0, 1)
	witness := func(proof ResidueOrbitRelationProof, P, Rz *polynomial.PolyOverField, factors []*polynomial.PolyOverField, pl kResiduePlace, b *IntegralBasis) bool {
		_, ok := primeDegreeRelationWitness(proof, P, Rz, factors, pl, &kArith{P: P, zVar: "z"}, b, D)
		return ok
	}

	// (2) (z − 1)³ − 5: prime degree 3, trace 3, the residues 1 + ω^j·5^(1/3) of (1 + y)/(x − 2).
	P := zPoly(-6, 3, -3, 1)
	if !witness(ResidueOrbitProofPrimeDegreeTrace, P, P.Mul(z), []*polynomial.PolyOverField{P, z}, place, basis) {
		t.Fatalf("prime degree, nonzero trace, isolated, simple: argument (2) should apply")
	}
	// Trace zero: the relation Σ c_i = 0 is possible, so (2) must decline.
	P0 := zPoly(-5, 0, 0, 1)
	if witness(ResidueOrbitProofPrimeDegreeTrace, P0, P0, []*polynomial.PolyOverField{P0}, place, basis) {
		t.Fatalf("trace-zero orbit accepted by argument (2)")
	}
	// Composite degree: the relation module is not confined to {0, Q·1}.
	P4 := zPoly(-6, 0, 0, 0, 1)
	if witness(ResidueOrbitProofPrimeDegreeTrace, P4, P4, []*polynomial.PolyOverField{P4}, place, basis) {
		t.Fatalf("degree-4 orbit accepted by argument (2)")
	}
	// A repeated factor: several places per residue.
	if witness(ResidueOrbitProofPrimeDegreeTrace, P, P.Mul(P), []*polynomial.PolyOverField{P}, place, basis) {
		t.Fatalf("multiplicity-2 orbit accepted by argument (2)")
	}
	// A ramified place (y = 0).
	ramified := kResiduePlace{rho: place.rho, r: polynomial.NewRationalZero()}
	if witness(ResidueOrbitProofPrimeDegreeTrace, P, P.Mul(z), []*polynomial.PolyOverField{P, z}, ramified, basis) {
		t.Fatalf("ramified place accepted by argument (2)")
	}
	// Another nonzero residue orbit: (2) is the isolated-orbit argument only.
	Q := zPoly(1, 1, 1)
	if witness(ResidueOrbitProofPrimeDegreeTrace, P, P.Mul(Q), []*polynomial.PolyOverField{P, Q}, place, basis) {
		t.Fatalf("argument (2) accepted an orbit that is not isolated")
	}
	// The plane-cubic model has three places at infinity: neither (2) nor (3) covers it.
	_, cubic := binomialCurve(t, 3, 1, 1, 1, 1)
	if witness(ResidueOrbitProofPrimeDegreeTrace, P, P.Mul(z), []*polynomial.PolyOverField{P, z}, place, cubic) {
		t.Fatalf("argument (2) accepted a curve with three places at infinity")
	}

	// (3) z² + z − 1 (disc 5) next to z² + z + 1 (disc −3): disjoint ramification, prime degree 2.
	P2 := zPoly(-1, 1, 1)
	if !witness(ResidueOrbitProofPrimeDegreeDisjoint, P2, P2.Mul(Q), []*polynomial.PolyOverField{P2, Q}, place, basis) {
		t.Fatalf("prime degree, field-disjoint, simple: argument (3) should apply")
	}
	// z² − 5 shares the ramified prime 5 with z² + z − 1: not provably disjoint.
	Q5 := zPoly(-5, 0, 1)
	if witness(ResidueOrbitProofPrimeDegreeDisjoint, P2, P2.Mul(Q5), []*polynomial.PolyOverField{P2, Q5}, place, basis) {
		t.Fatalf("argument (3) accepted orbits that share a ramified prime")
	}
}

// pureOverQuadraticPole is G(x)·y^e with G = 1/(x² + x + 2) on y^n = M.
func pureOverQuadraticPole(t *testing.T, n, e int, M ...int64) (*AlgebraicFunction, *IntegralBasis) {
	t.Helper()
	ext, basis := binomialCurve(t, n, M...)
	x := polynomial.NewPolyVar("x")
	den := x.Mul(x).Add(x).Add(polynomial.NewPolyConst(big.NewRat(2, 1)))
	coeff := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), den)
	return NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", coeff, e), ext), basis
}

// withResidueLatticeDeclined makes the exact residue lattice decline the way it did while the
// splitting field of R(z) = 343z^6 ± 49z^3 + c could not be built (unsupported_common_residue_field),
// so the relation-module arguments that run after it stay tested on the rows the lattice now decides.
func withResidueLatticeDeclined(t *testing.T) {
	t.Helper()
	saved := mixedResidueLatticeOutcome
	mixedResidueLatticeOutcome = func(*polynomial.PolyOverField, *AlgebraicFunction, *polynomial.PolyOverField,
		*polynomial.PolyOverField, *AlgebraicFunction, *IntegralBasis, *polynomial.DiffOperator,
		*polynomial.DifferentialField, time.Duration) MixedResidueLatticeOutcome {
		return MixedResidueLatticeOutcome{Status: CommonResidueLatticeStatusUnsupportedCommonField}
	}
	t.Cleanup(func() { mixedResidueLatticeOutcome = saved })
}

// assertSinglePlaceLatticeProof checks that a log-part error is the exact residue lattice's proved
// verdict: a non-torsion combination divisor with the single_place_residue_lattice proof.
func assertSinglePlaceLatticeProof(t *testing.T, err error) {
	t.Helper()
	var ne *NonElementaryLogPartError
	if !errors.As(err, &ne) {
		t.Fatalf("expected a NonElementaryLogPartError, got %T: %v", err, err)
	}
	mc := ne.MixedResidueCertificate
	if mc == nil || mc.Proof != ResidueDivisorProofSinglePlaceLattice || !mc.provesNonElementary() || !ne.carriesProof() {
		t.Fatalf("not the single-place lattice proof: status=%q reason=%q", ne.Status, ne.Reason)
	}
	if !twoPrimeOrdersForceNonTorsion(mc.OrderP, mc.PrimeP, mc.OrderQ, mc.PrimeQ) {
		t.Fatalf("orders %d@%d and %d@%d do not force non-torsion", mc.OrderP, mc.PrimeP, mc.OrderQ, mc.PrimeQ)
	}
	if !strings.Contains(ne.Reason, "certified_non_elementary_mixed_residue_lattice") {
		t.Fatalf("reason lost the lattice certificate: %q", ne.Reason)
	}
}

// assertRelationProof checks that a log-part error is the proved isolated-orbit verdict.
func assertRelationProof(t *testing.T, err error, fibres int, infinityFibre bool, exponent int) {
	t.Helper()
	var ne *NonElementaryLogPartError
	if !errors.As(err, &ne) {
		t.Fatalf("expected a NonElementaryLogPartError, got %T: %v", err, err)
	}
	nc := ne.NonTorsionCertificate
	if nc == nil || nc.Proof != ResidueOrbitProofCyclicAutomorphism || !ne.carriesProof() {
		t.Fatalf("not proved by the cyclic automorphism: status=%q reason=%q", ne.Status, ne.Reason)
	}
	w := nc.Relation
	if w.Fibers != fibres || w.InfinityFiber != infinityFibre || w.Exponent != exponent {
		t.Fatalf("witness fibres=%d infinity=%v exponent=%d, want %d/%v/%d (%s)",
			w.Fibers, w.InfinityFiber, w.Exponent, fibres, infinityFibre, exponent, w.Description)
	}
	if fibres > 1 && w.KummerPrime%int64(w.RadicalDegree) != 1 {
		t.Fatalf("Kummer witness prime %d is not ≡ 1 mod %d", w.KummerPrime, w.RadicalDegree)
	}
	if !strings.Contains(ne.Reason, "certified non-elementary") || !strings.Contains(ne.Reason, "non-torsion") {
		t.Fatalf("reason lost the certificate: %q", ne.Reason)
	}
}

// TestResidueOrbitRelation_CyclicAutomorphismSquareExponent: y²/(x²+x+2) on y³ = x²+1, the e = 2
// member of the family the class certificate used to leave undecided. ρ*(y² dx) = ω²·y² dx, so the
// residues over each pole are β, ω²β, ωβ: the same fibres with ε = ω². The exact lattice runs first
// and now proves it (single_place_residue_lattice) on the splitting field of degree 36, which builds
// since the binomial split (polynomial/split_field_kummer.go). With the lattice declined, as it did
// before, argument (1) proves it.
//
// The e = 1 rows are asserted where they already run: y/(x²+x+2) on y³ = x²+1 (direct model) in
// TestCertifiedNonElementaryVerdict, the 3x3 [0 2] piece (squared model) in
// TestThreeByThreeSquaredCertifiedNonElementary, and the 3x3 [1 1] piece (plane cubic, three fibres
// with the places over x = ∞ as the third) in TestThreeByThreeCubicCertifiedNonElementary.
func TestResidueOrbitRelation_CyclicAutomorphismSquareExponent(t *testing.T) {
	f, basis := pureOverQuadraticPole(t, 3, 2, 1, 0, 1)
	_, err := IntegrateLogPart(f, basis, polynomial.CreateBaseDiffOperator("x"), polynomial.NewDifferentialField("x"), polynomial.NoOpTracer{})
	assertSinglePlaceLatticeProof(t, err)

	withResidueLatticeDeclined(t)
	_, err = IntegrateLogPart(f, basis, polynomial.CreateBaseDiffOperator("x"), polynomial.NewDifferentialField("x"), polynomial.NoOpTracer{})
	assertRelationProof(t, err, 2, false, 2)
}

// TestResidueOrbitRelation_NonPureIsolatedOrbitStaysUndecided: (1 + y)/(x² + x + 2) on y³ = x² + 1.
// The class certificate fires on the same place class as y/(x²+x+2), the lattice declines, and no
// relation argument applies: the integrand is not pure, the orbit has degree 6 and trace zero. The
// error stays the unproved one, so the bridge reports undecided.
func TestResidueOrbitRelation_NonPureIsolatedOrbitStaysUndecided(t *testing.T) {
	if os.Getenv("BL_SLOW_TESTS") == "" {
		t.Skip("set BL_SLOW_TESTS=1: about 40 s of log-part rescues before the certificate fires; TestResidueOrbitRelation_TorsionDifferenceControl covers the gate in the regular suite")
	}
	f, basis := pureOverQuadraticPole(t, 3, 1, 1, 0, 1)
	f = f.Add(NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(f.Rep.Head.Coeff), f.Extension))
	if _, pure := pureRadicalExponent(f, basis.Extension); pure {
		t.Fatalf("(1 + y)/(x²+x+2) must not count as pure")
	}
	_, err := IntegrateLogPart(f, basis, polynomial.CreateBaseDiffOperator("x"), polynomial.NewDifferentialField("x"), polynomial.NoOpTracer{})
	if err == nil {
		t.Fatalf("expected a decline, got a log part")
	}
	var ne *NonElementaryLogPartError
	if errors.As(err, &ne) && ne.carriesProof() {
		t.Fatalf("a non-pure trace-zero orbit was proved: %s", ne.Reason)
	}
	t.Logf("undecided: %v", err)
}
