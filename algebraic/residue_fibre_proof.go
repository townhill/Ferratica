package algebraic

import (
	"fmt"
	"math/big"
	"sync"

	"ferratica/polynomial"
)

// Argument (1) of residue_orbit_relation_module.go — the cyclic automorphism of a PURE integrand
// G(x)·y^e on y^n = M — at every would-be decline, not only behind the isolated-orbit gates.
//
// WHY THE GATES ARE NOT NEEDED. Argument (1) reduces [Δ] = [Σ_P P ⊗ res_P(f dx)] to the fibre
// classes Q_k = [π_k − O]: with the fibre residues β_k independent over Q(ε) (the Kummer witness),
// the k-th component of [Δ] is n·Φ(Q_k ⊗ β_k), nonzero exactly when Q_k is non-torsion. Nothing in
// that reduction asks the residues to form one orbit, or the orbits to have disjoint fields: it
// runs over every fibre of every orbit of R(z). So ONE certified non-torsion fibre class, from any
// orbit, proves [Δ] ≠ 0, and Trager's criterion (Ch.5 printed pp.273-274, p.278: an elementary
// integral makes [Δ] = 0) proves the integral non-elementary. A certified place class over the
// orbit factor P is a fibre class up to T^j: the place with residue z (a root of P) is ρ^j π_k for
// some k, j, and [ρ^j π_k − O] = T^j Q_k with T an automorphism of the Jacobian.
//
// WHERE IT RUNS. pureFibreRelationProof is called where the log part would otherwise give up:
//
//   - the typed-decline branch of integrateLogPartCore, after the residue lattice (this is where a
//     multi-orbit R(z) lands, since neither isolated-orbit gate opens on it);
//   - the spanning-orbit verified-mismatch decline in the same function;
//   - mixedOrbitLatticeRescue, when an assembled multi-orbit candidate is a verified mismatch and the
//     lattice does not decide it;
//   - IntegrateWithField, when the assembled log part fails exact verification and no completion
//     reproduces the remainder (pureFibreProofForRemainder recomputes the residue data there).
//
// It never runs before a construction has failed, so it never competes with an elementary answer.
//
// THE NON-TORSION FIBRE CLASS. certifyResidueClassNonTorsionDeg2 compares the reductions of one
// place class at the conjugate roots of P over ONE prime. On an orbit that is a single fibre
// (P = z^n − a), those conjugates are T^j Q: T is an automorphism of E fixing O, so every conjugate
// reduction has the same order and that certificate can never fire. certifyFibreClassNonTorsionAcrossPrimes
// compares reductions over DIFFERENT rational primes instead.

// certifyFibreClassNonTorsionAcrossPrimes certifies the place class [π − O], π = (rho(z), r(z)) over
// K = Q[z]/(P), non-torsion by comparing the orders of its reductions at degree-1 primes of K over
// two different rational primes p and q.
//
// Soundness. Let 𝔓 | p be a degree-1 prime of K (a simple root z̄ of P mod p, P with p-integral
// coefficients and its degree kept, so p ∤ disc(P) and 𝔓 is unramified) at which E has good
// reduction (p ≥ 5, p ∤ b). Reduction is injective on the points of E(K) of order prime to p
// (Silverman, AEC, Prop VII.3.1(b), printed p.192), so a point Q of finite order N reduces to a point
// of order N/p^a for some a ≥ 0. Two such orders ord_p, ord_q over different primes therefore come
// from one N only if ord_p·p^a = ord_q·q^b has a solution, which twoPrimeOrdersForceNonTorsion rules
// out exactly (Schultz's two-prime test; Silverman Example VII.3.3.2 is the same argument for
// E(Q)). Any degree of P is allowed, including 1, and one root per prime suffices.
//
// Returns (cert, true) on success, (nil, false) when no incompatible pair was found within budget —
// never a wrong certificate.
func certifyFibreClassNonTorsionAcrossPrimes(
	P *polynomial.PolyOverField,
	model *genus1WeierstrassModel,
	rho, r *polynomial.RationalFunc,
) (*NonTorsionCertificate, bool) {
	if P == nil || P.Degree() < 1 || P.Var == "" || rho == nil || r == nil || !orbitCertificateModel(model) {
		return nil, false
	}
	zVar := P.Var
	Pmv := P.ToPolyMV()
	type primeOrder struct {
		p, z, ord int64
	}
	var seen []primeOrder
	const primeBudget = 60
	tried := 0
	for p := int64(5); tried < primeBudget && p < 100000; p = nextPrimeInt64(p + 1) {
		bMod, okb := ratModP(model.curveB, p)
		if !okb || !ecGoodReductionMordellK(bMod, p) {
			continue
		}
		roots, squarefree, okr := distinctRootsModP(Pmv, zVar, p)
		if !okr || !squarefree || len(roots) == 0 {
			continue // need a degree-1 unramified prime of K over p
		}
		ord, oko := residuePlaceOrderModP(model, rho, r, zVar, roots[0], bMod, p)
		if !oko {
			continue
		}
		tried++
		for _, s := range seen {
			if twoPrimeOrdersForceNonTorsion(s.ord, s.p, ord, p) {
				return &NonTorsionCertificate{
					Prime:      s.p,
					RootA:      s.z,
					OrderA:     s.ord,
					PrimeB:     p,
					RootB:      roots[0],
					OrderB:     ord,
					GroupOrder: weierstrassOrderModP(0, bMod, p),
					FactorDeg:  P.Degree(),
					CurveK:     new(big.Rat).Set(model.curveB),
					Description: fmt.Sprintf(
						"place class is non-torsion over the degree-%d residue field: its reductions at a degree-1 prime over p=%d and one over q=%d have orders %d and %d, and no N satisfies N = %d·%d^a = %d·%d^b (reduction is injective on prime-to-p torsion at good primes, Silverman VII.3.1), so the class cannot be torsion",
						P.Degree(), s.p, p, s.ord, ord, s.ord, s.p, ord, p),
				}, true
			}
		}
		seen = append(seen, primeOrder{p: p, z: roots[0], ord: ord})
	}
	return nil, false
}

// pureFibreLogPartData is the log-part state pureFibreRelationProof reads: the integrand f (the
// Hermite remainder), A = f·den, D', the pole denominator, R(z) with its factors and ramification
// classes, and the curve and derivation.
type pureFibreLogPartData struct {
	f                 *AlgebraicFunction
	A                 *AlgebraicFunction
	Rz                *polynomial.PolyOverField
	factors           []*polynomial.PolyOverField
	ramParts          *residueRamificationParts
	DPrime, denomPoly *polynomial.PolyOverField
	basis             *IntegralBasis
	D                 *polynomial.DiffOperator
	field             *polynomial.DifferentialField
}

// pureFibreProofCache memoizes pureFibreRelationProof per (presentation signature, integrand). The
// log part is re-entered many times on the same remainder, and every would-be decline would
// otherwise rebuild the Kummer witness and rescan the certificates. The value is extension-free (a
// certificate of integers and strings), so a hit on another same-model extension object is safe; a
// nil value records a decline.
var pureFibreProofCache = struct {
	mu sync.Mutex
	m  map[string]*NonElementaryLogPartError
}{m: map[string]*NonElementaryLogPartError{}}

func pureFibreProofKey(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField) string {
	return rescuePresentationSignature(basis.Extension, D, field) + "|" + f.Rep.String()
}

func pureFibreProofLookup(key string) (*NonElementaryLogPartError, bool) {
	pureFibreProofCache.mu.Lock()
	defer pureFibreProofCache.mu.Unlock()
	e, ok := pureFibreProofCache.m[key]
	return e, ok
}

func pureFibreProofStore(key string, e *NonElementaryLogPartError) {
	pureFibreProofCache.mu.Lock()
	defer pureFibreProofCache.mu.Unlock()
	if len(pureFibreProofCache.m) >= soleOrbitRescueCacheCap {
		pureFibreProofCache.m = map[string]*NonElementaryLogPartError{}
	}
	pureFibreProofCache.m[key] = e
}

// copyProvedFibreError returns a copy the caller may hand on without sharing the memo's value.
func copyProvedFibreError(e *NonElementaryLogPartError) *NonElementaryLogPartError {
	out := *e
	if e.NonTorsionCertificate != nil {
		c := *e.NonTorsionCertificate
		if c.Relation != nil {
			w := *c.Relation
			w.KummerPrimes = append([]int64(nil), c.Relation.KummerPrimes...)
			c.Relation = &w
		}
		if c.CurveK != nil {
			c.CurveK = new(big.Rat).Set(c.CurveK)
		}
		out.NonTorsionCertificate = &c
	}
	return &out
}

// pureFibreStructuralGate is the cheap part of argument (1)'s hypotheses: D(x) = 1, a curve model
// the certificates reduce, no algebraic constants in the coefficient field, and f = G(x)·y^e.
func pureFibreStructuralGate(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField) bool {
	if f == nil || f.Rep == nil || basis == nil || basis.Extension == nil {
		return false
	}
	if field != nil && field.HasAlgebraicConstants() {
		return false
	}
	if !derivationIsUnitInBaseVar(D, basis.Extension.BaseVar) {
		return false
	}
	if model, ok := placeReductionModel(basis.Extension); !ok || !orbitCertificateModel(model) {
		return false
	}
	_, pure := pureRadicalExponent(f, basis.Extension)
	return pure
}

// pureFibreRelationProof proves the log-part integrand non-elementary by argument (1) when it is a
// pure G(x)·y^e on a supported model, its fibre residues pass the Kummer witness, and some nonzero
// residue orbit of R(z) has a certified non-torsion place class. ok=false is a decline: the caller
// keeps its own outcome.
func pureFibreRelationProof(in pureFibreLogPartData) (*NonElementaryLogPartError, bool) {
	if in.Rz == nil || !pureFibreStructuralGate(in.f, in.basis, in.D, in.field) {
		return nil, false
	}
	key := pureFibreProofKey(in.f, in.basis, in.D, in.field)
	if cached, hit := pureFibreProofLookup(key); hit {
		if cached == nil {
			return nil, false
		}
		return copyProvedFibreError(cached), true
	}
	proved := pureFibreRelationProofUncached(in)
	pureFibreProofStore(key, proved)
	if proved == nil {
		return nil, false
	}
	return copyProvedFibreError(proved), true
}

func pureFibreRelationProofUncached(in pureFibreLogPartData) *NonElementaryLogPartError {
	w, ok := cyclicAutomorphismRelationWitness(in.f, in.Rz, in.basis, in.D)
	if !ok {
		mrlDebugf("pure-fibre proof: the cyclic-automorphism witness declined (Kummer or structure)")
		return nil
	}
	model, okM := placeReductionModel(in.basis.Extension)
	if !okM {
		return nil
	}
	for _, factor := range in.factors {
		if factor == nil || factor.Degree() < 2 || factor.Var == "" {
			continue
		}
		// The nonzero residues of a pure integrand sit at unramified places (a ramified place is
		// fixed by ρ and has residue 0), so their orbit's class is r = 1.
		if in.ramParts.forFactor(factor) != 1 {
			continue
		}
		orbitA := eq410Numerator(in.A, 1)
		kc := &kArith{P: factor, zVar: factor.Var, constField: in.field}
		// One place per root (Trager p.278: the factor's multiplicity in R is its place count), and the
		// place is not a branch place (y ≠ 0 there).
		places, okP := kResiduePlaces(factor, orbitA, in.DPrime, in.denomPoly, in.basis, kc)
		if !okP || len(places) != 1 || !singleResiduePlaceCoversOrbit(places, in.Rz, factor, kc) {
			continue
		}
		if ry := kc.red(places[0].r); ry == nil || ry.IsZero() {
			continue
		}
		cert, okC := certifyResidueClassNonTorsionDeg2(factor, model, places[0].rho, places[0].r)
		if !okC {
			cert, okC = certifyFibreClassNonTorsionAcrossPrimes(factor, model, places[0].rho, places[0].r)
		}
		if !okC || cert == nil {
			continue
		}
		cert.Proof = w.Proof
		cert.Relation = w
		mrlDebugf("pure-fibre proof: degree-%d orbit %s certified non-torsion; %s", factor.Degree(), factor, w.Description)
		return &NonElementaryLogPartError{
			Reason: fmt.Sprintf("certified non-elementary (%s): %s. A fibre place class is certified non-torsion on the degree-%d residue orbit %s: %s",
				w.Proof, w.Description, factor.Degree(), factor, cert.Description),
			Status:                "certified_non_elementary_residue_orbit_relation_module",
			NonTorsionCertificate: cert,
		}
	}
	mrlDebugf("pure-fibre proof: the Kummer witness holds but no residue orbit has a certified non-torsion place class")
	return nil
}

// pureFibreProofForRemainder is pureFibreRelationProof for a caller that holds only the Hermite
// remainder h (IntegrateWithField, after the assembled log part failed exact verification). It
// recomputes the residue data exactly as integrateLogPartCore does for an integrand over Q(x), and
// only after the cheap structural gate has passed.
func pureFibreProofForRemainder(h *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (*NonElementaryLogPartError, bool) {
	if !pureFibreStructuralGate(h, basis, D, field) {
		return nil, false
	}
	key := pureFibreProofKey(h, basis, D, field)
	if cached, hit := pureFibreProofLookup(key); hit {
		if cached == nil {
			return nil, false
		}
		return copyProvedFibreError(cached), true
	}
	in, ok := pureFibreResidueData(h, basis, D, field)
	if !ok {
		return nil, false
	}
	return pureFibreRelationProof(in)
}

// pureFibreResidueData rebuilds the log-part inputs for h: the pole denominator (the lcm of the
// integral-basis coordinate denominators), A = h·den, D', R(z) with its ramification classes, and
// R's factors. It covers the integrand pureFibreStructuralGate admits (coefficients in Q(x), no
// algebraic constants), for which integrateLogPartCore computes the same objects.
func pureFibreResidueData(h *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (pureFibreLogPartData, bool) {
	xVar := basis.Extension.BaseVar
	coords, err := getCoordinates(h, basis, polynomial.NoOpTracer{})
	if err != nil {
		return pureFibreLogPartData{}, false
	}
	coords, err = normalizeCoordinatesOverField(coords, xVar, field)
	if err != nil {
		return pureFibreLogPartData{}, false
	}
	var denoms []*polynomial.PolyOverField
	for _, c := range coords {
		if c == nil || c.Den == nil || c.Den.IsOne() {
			continue
		}
		d, derr := polyMVToPolyOverField(c.Den, xVar)
		if derr != nil {
			return pureFibreLogPartData{}, false
		}
		denoms = append(denoms, d)
	}
	denomPoly, _ := polynomial.PolyLCMList(denoms)
	if denomPoly == nil || denomPoly.Degree() < 1 {
		return pureFibreLogPartData{}, false // no finite pole: no finite fibre class to certify
	}
	dMV, okD := denomPoly.ToPolyMVOK()
	if !okD {
		return pureFibreLogPartData{}, false
	}
	A := h.Scale(polynomial.NewRationalFunc(dMV, polynomial.NewPolyConst(big.NewRat(1, 1))))
	DPrime, Rz, ramParts, err := computeResiduePolynomialWithRamification(A, denomPoly, basis, D, field)
	if err != nil || Rz == nil || Rz.IsZero() {
		return pureFibreLogPartData{}, false
	}
	factors, err := factorResiduePolynomial(Rz, field)
	if err != nil {
		return pureFibreLogPartData{}, false
	}
	return pureFibreLogPartData{
		f: h, A: A, Rz: Rz, factors: factors, ramParts: ramParts,
		DPrime: DPrime, denomPoly: denomPoly, basis: basis, D: D, field: field,
	}, true
}
