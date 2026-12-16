package algebraic

import (
	"fmt"
	"math/big"
	"os"
	"time"

	"ferratica/polynomial"
)

// Phase E of implementation_plan_mixed_piece_residue_lattice_certificate.md: torsion / non-torsion
// certification of the combination divisors C_j (Phase D). Each C_j is reduced through a COMPATIBLE
// prime ideal of the common residue field — a prime p that splits completely in K, so every residue
// z_k reduces to z̄_k ∈ F_p through ONE embedding of the whole tower (the same ā_i for every
// residue). This is what makes the cross-orbit coordinates m_kj apply consistently mod p (soundness
// rule §2: modular labels are not canonical unless the reduction is through a compatible ideal).
//
// At each good prime p the divisor C_j reduces to the elliptic-curve point Q_j = Σ_k m_kj·P_k in
// E(F_p), where P_k is the residue place of z_k. Its order is computed exactly. Two primes whose
// orders of the SAME C_j are incompatible with any common finite order certify C_j NON-TORSION
// (twoPrimeOrdersForceNonTorsion) ⇒ the integral is non-elementary. Compatible orders alone NEVER
// report elementary — the routine declines (soundness rule §5).

// MixedResidueCertificate is the Phase E verdict for the residue-lattice certificate.
type MixedResidueCertificate struct {
	Status                        string // "non_elementary" (a C_j is certified non-torsion) — never "elementary"
	Direction                     int    // the basis direction j whose C_j is non-torsion
	CrossOrbit                    bool   // whether that C_j coupled residues from more than one orbit
	PrimeP                        int64
	PrimeQ                        int64
	OrderP                        int64
	OrderQ                        int64
	ResidueLatticeCertificate     *CommonResidueLatticeCertificate
	CombinationDivisorCertificate *CombinationDivisorCertificate
	Description                   string

	// PrimeOrders lists every (prime, direction, order) the full-residue-divisor reduction
	// computed on the way to the certificate (Ferratica-lbk5). Empty for certificates from
	// the single-place path above, which records only the two deciding orders.
	PrimeOrders []PlaceReductionOrder

	// FinitePlaceOrbit is set only by the finite-place shortcut of
	// TryMixedResidueLatticeCertificateOutcome and carries its full proof (isolation witness and
	// every measured order). IntegrateWithField attaches it to the result's NonElementaryCertificate,
	// which is what lets the verdict cross the polynomial boundary as proved.
	FinitePlaceOrbit *FinitePlaceOrbitCertificate

	// Proof names the argument under which the non-torsion C_j PROVES the integral non-elementary,
	// and is empty when the route could not establish that the divisors it reduced are Trager's
	// residue divisors (see ResidueDivisorProof). Only a certificate with a Proof is attached to
	// NonElementaryCertificate.ResidueLatticeNonTorsion; one without it reports undecided.
	Proof ResidueDivisorProof
}

// ResidueDivisorProof names the argument that makes a residue-lattice non-torsion certificate a
// proof of non-elementarity (follow-up to Ferratica-5qyf).
//
// Trager's residue criterion (Ch.5, printed pp.273-274): if f dx is elementary it can be written
// with log coefficients forming a Q-basis b_j of the residues, so with r_k = Σ_j m_kj·b_j each
// combination divisor C_j = Σ_k m_kj·D_k is torsion, D_k being the sum of ALL the places where the
// integrand has residue r_k (printed p.278). A non-torsion C_j therefore proves non-elementarity
// only when (1) the b_j are a Q-basis of EVERY residue, (2) each D_k is the full divisor of r_k
// including any places at infinity, and (3) non-torsion is witnessed by two good reductions of the
// SAME divisor class (Ch.6 Thm 6.4 / Cor 6.5, printed p.283). Each constant below records which
// route established all three.
type ResidueDivisorProof string

const (
	// ResidueDivisorProofSinglePlaceLattice is Phase D's divisor system over a rational residue
	// field on y^3 = M(x) (CertifyMixedResidueLatticeNonTorsion), when every residue has exactly one
	// place and that place is unramified (multiplicity 1 in R, p.278), so the place built for each
	// orbit IS D_k, and the places over x = ∞ are either the single base point O of the model or
	// carry the zero residue (the completed infinity support is empty).
	ResidueDivisorProofSinglePlaceLattice ResidueDivisorProof = "single_place_residue_lattice"
	// ResidueDivisorProofFullDivisor is the full-residue-divisor place reduction (Ferratica-
	// lbk5, scanResidueDivisorReduction): every place carrying a nonzero residue is enumerated mod p
	// and counted against its multiplicity, with the residues at infinity proved zero.
	ResidueDivisorProofFullDivisor ResidueDivisorProof = "full_residue_divisor_place_reduction"
	// ResidueDivisorProofParametricSpecialization is the full-residue-divisor reduction of a good
	// integer specialization of the parameters (Ferratica-i53a, Trager Ch.6 §6.3, printed
	// pp.283-285): the specialization is a homomorphism of divisor classes onto the specialized
	// residue span, so a non-torsion combination at one good point refutes the generic torsion.
	ResidueDivisorProofParametricSpecialization ResidueDivisorProof = "parametric_specialization_place_reduction"
)

// provesNonElementary reports whether the certificate is a proof: a non-torsion verdict produced
// under one of the named arguments of ResidueDivisorProof.
func (c *MixedResidueCertificate) provesNonElementary() bool {
	if c == nil || c.Status != "non_elementary" {
		return false
	}
	switch c.Proof {
	case ResidueDivisorProofSinglePlaceLattice, ResidueDivisorProofFullDivisor,
		ResidueDivisorProofParametricSpecialization:
		return true
	}
	return false
}

// singlePlaceLatticeIsResidueDivisorSystem reports whether Phase D's system is Trager's residue
// divisor system, the precondition of ResidueDivisorProofSinglePlaceLattice. Every condition is
// exact, and failing one leaves the certificate a decline (it is still returned, unmarked):
//   - y^3 = M(x), monic binomial. buildGenus1WeierstrassModel builds the cubic-radical models whatever
//     the extension degree, so for any other curve the points it reduces are not the curve's.
//   - Recorded orbit multiplicities: counted with FactorUnivariateQ over Q, and in the common field
//     under the fixed embedding over a coefficient field K (residueMultiplicitiesUnderEmbedding).
//   - Multiplicity 1 for every orbit and an unramified place (r ≢ 0). By p.278 the multiplicity of a
//     residue in R(Z) is the number of places carrying it, a ramified place counting e times, so this
//     is exactly "the one place Phase D built is D_k". residuePlacesMatchMultiplicity makes no claim
//     for an unknown multiplicity or a ramified place, so those must be excluded here.
//   - Over K (crf.Emb != nil): every residue's place verified exactly in the common field
//     (sys.ResiduePlacesInL). The place functions over K were found with the constant carried as a
//     symbol, or in a descended presentation, so the identities above are re-proved at each residue
//     z_k under the embedding: a simple root of D, a point of the curve that is not a branch point
//     (this replaces the r ≢ 0 test, which over K is made modulo the orbit alone), and
//     A/D' = z_k there (Trager Thm 5.2, printed p.275). Phase E then reduces those very points
//     through the compatible prime of the common field, the same reduction the residue coordinates
//     go through, so the residues, the constant and the places all reduce under ONE embedding.
//   - No completed infinity places, and for the plane-cubic model (three places at infinity, base
//     point the finite branch place) a completion that actually ran. The direct and squared models
//     have ONE place at infinity, which is their base point O, so D_k = P_k − O carries the infinity
//     coefficient of C_j exactly (it is −Σ_k m_kj by the residue theorem). For the plane-cubic model
//     an empty completed support means every residue at infinity is exactly zero
//     (completeCubicInfinitySupport), so deg C_j = 0 and the class does not depend on O.
func singlePlaceLatticeIsResidueDivisorSystem(crf *CommonResidueField, sys *CombinationDivisorSystem,
	basis *IntegralBasis, model *genus1WeierstrassModel) bool {
	if crf == nil || sys == nil || basis == nil || basis.Extension == nil || model == nil {
		return false
	}
	mp := basis.Extension.MinimalPoly
	if mp == nil || mp.Degree() != 3 || mp.Head == nil || mp.Head.Exp != 3 || mp.Head.Next != nil ||
		mp.Head.Coeff == nil || !mp.Head.Coeff.IsOne() {
		return false
	}
	if len(crf.OrbitMultiplicity) != len(crf.Factors) || len(sys.Places) != len(crf.Factors) {
		return false
	}
	overK := crf.Emb != nil
	if overK && len(sys.ResiduePlacesInL) != len(crf.Roots) {
		return false
	}
	for _, m := range crf.OrbitMultiplicity {
		if m != 1 {
			return false
		}
	}
	for _, pd := range sys.Places {
		if !pd.Built || !pd.OnCurve || pd.Factor == nil || pd.R == nil {
			return false
		}
		if overK {
			continue // unramified and on the curve at every residue: verifyResiduePlacesInL
		}
		if pd.Descent != nil {
			return false // a descended place is built only over K
		}
		kc := &kArith{P: pd.Factor, zVar: pd.Factor.Var}
		if r := kc.red(pd.R); r == nil || r.IsZero() {
			return false
		}
	}
	if len(sys.InfinityPlaces) != 0 {
		return false
	}
	if model.kind == g1ModelCubic && !sys.InfinitySupportCompleted {
		return false
	}
	return true
}

// CertifyMixedResidueLatticeNonTorsion attempts to certify that some combination divisor C_j is
// non-torsion (⇒ non-elementary) via compatible finite-field reduction at totally-split good primes
// and the two-prime order-incompatibility test. Returns ok=false (a decline, NOT "elementary") when
// no certificate is found within the prime budget.
func CertifyMixedResidueLatticeNonTorsion(
	crf *CommonResidueField,
	lat *ResidueLattice,
	sys *CombinationDivisorSystem,
	basis *IntegralBasis,
) (*MixedResidueCertificate, bool) {
	if crf == nil || lat == nil || sys == nil || basis == nil {
		return nil, false
	}
	M, okM := extensionRadicand(basis.Extension)
	if !okM {
		return nil, false
	}
	model, okMod := buildGenus1WeierstrassModel(M, basis.Extension.BaseVar)
	if !okMod {
		return nil, false
	}
	// Every orbit's residue place must be built (and on-curve) for the reduction to be meaningful.
	for _, pd := range sys.Places {
		if !pd.Built || !pd.OnCurve {
			return nil, false
		}
	}
	// Whether a non-torsion C_j found below is a PROOF: decided once, from the exact structure of
	// the system, before any prime is tried. A certificate found without it is still returned, as
	// the typed decline it always was.
	var proof ResidueDivisorProof
	if singlePlaceLatticeIsResidueDivisorSystem(crf, sys, basis, model) {
		proof = ResidueDivisorProofSinglePlaceLattice
	}
	sf := crf.SF
	n := len(crf.Roots)
	rank := lat.Rank
	// Over a coefficient field K the places are reduced from their verified points over the common
	// field (verifyResiduePlacesInL), through the SAME compatible prime as the residues: the image of
	// x_k = num/den is num̄/dēn, which is the reduction of x_k whenever dēn ≠ 0, and the constant
	// reduces with them because it is an element of the common field (crf.Emb). Reducing pd.Rho and
	// pd.R instead would need their coefficients in Q and their variable to be the residue itself,
	// neither of which holds over K (a symbolic constant, or a descended presentation).
	useL := crf.Emb != nil && len(sys.ResiduePlacesInL) == n

	type primeOrder struct{ p, ord int64 }
	collected := make([][]primeOrder, rank)

	const primeBudget = 12     // distinct totally-split good primes to use
	const primeScanCap = 60000 // upper bound on primes scanned
	usable := 0
	for p := int64(5); usable < primeBudget && p < primeScanCap; p = nextPrimeInt64(p + 1) {
		bMod, okb := ratModP(model.curveB, p)
		if !okb || !ecGoodReductionMordellK(bMod, p) {
			continue
		}
		abar, okT := reduceTowerCompatibleModP(sf, p)
		if !okT {
			continue // p does not split completely in K: no compatible degree-1 reduction
		}
		a, bEc := int64(0), bMod
		groupN := weierstrassOrderModP(a, bEc, p)

		pts := make([]ecPointFp, n)
		bad := false
		for k := 0; k < n; k++ {
			if useL {
				xMod, okx := reduceLFracModP(sys.ResiduePlacesInL[k].X, sf, abar, p)
				yMod, oky := reduceLFracModP(sys.ResiduePlacesInL[k].Y, sf, abar, p)
				if !okx || !oky {
					bad = true
					break
				}
				pt, okPt := model.pointModP(xMod, yMod, p)
				if !okPt || !ecIsOnCurveFp(pt, a, bEc, p) {
					bad = true
					break
				}
				pts[k] = pt
				continue
			}
			zbar, okz := reduceResidueCoordModP(crf.Roots[k].Coords, sf, abar, p)
			if !okz {
				bad = true
				break
			}
			pd := sys.Places[crf.Roots[k].OrbitIndex]
			// Soundness: the reduced residue must be a root of its orbit factor mod p.
			if !polyOverFieldRationalRootModP(pd.Factor, zbar, p) {
				bad = true
				break
			}
			rhoMod, ok1 := evalKElemAtRootModP(pd.Rho, pd.Factor.Var, zbar, p)
			ryMod, ok2 := evalKElemAtRootModP(pd.R, pd.Factor.Var, zbar, p)
			if !ok1 || !ok2 {
				bad = true
				break
			}
			pt, okPt := model.pointModP(rhoMod, ryMod, p)
			if !okPt || !ecIsOnCurveFp(pt, a, bEc, p) {
				bad = true
				break
			}
			pts[k] = pt
		}
		if bad {
			continue
		}
		usable++

		for j := 0; j < rank; j++ {
			Q := ecInfinityFp()
			for k := 0; k < n; k++ {
				c := lat.IntCoords[k][j]
				if c.Sign() == 0 {
					continue
				}
				cRed := new(big.Int).Mod(c, big.NewInt(groupN)).Int64()
				if cRed == 0 {
					continue
				}
				Q = ecAddFp(Q, ecScalarMulFp(cRed, pts[k], a, p), a, p)
			}
			ord, okO := ecPointOrderFp(Q, a, bEc, p)
			if !okO || ord <= 1 {
				continue // identity or undefined at this prime: no order information
			}
			for _, prev := range collected[j] {
				if twoPrimeOrdersForceNonTorsion(prev.ord, prev.p, ord, p) {
					return &MixedResidueCertificate{
						Status:     "non_elementary",
						Direction:  j,
						CrossOrbit: sys.Combinations[j].CrossOrbit,
						PrimeP:     prev.p,
						PrimeQ:     p,
						OrderP:     prev.ord,
						OrderQ:     ord,
						Description: fmt.Sprintf(
							"the residue-lattice combination divisor C_%d (a Q-linear combination of residue place divisors, cross-orbit=%v) reduces to a finite-field point of order %d at the totally-split good prime %d and order %d at %d; these orders are incompatible with any common finite torsion order (a torsion order's prime-to-p part is preserved under good reduction), so C_%d is NON-TORSION. By Schultz's residue-lattice criterion the algebraic logarithmic part cannot be elementary.",
							j, sys.Combinations[j].CrossOrbit, prev.ord, prev.p, ord, p, j),
						Proof: proof,
					}, true
				}
			}
			collected[j] = append(collected[j], primeOrder{p: p, ord: ord})
		}
	}
	return nil, false // no non-torsion certificate within budget — decline, never "elementary"
}

// MixedResidueLatticeOutcome is the auditable result of the Schultz residue-lattice pipeline.
// At most one of NonElementaryCertificate, EmittedTerms, or ElementaryCertificate is meaningful.
// An ElementaryCertificate with OK=false means every combination divisor C_j was constructively
// certified torsion, but the current native result representation could not safely emit the
// corresponding log arguments.
type MixedResidueLatticeOutcome struct {
	NonElementaryCertificate *MixedResidueCertificate
	EmittedTerms             []LogTerm
	ElementaryCertificate    *ElementaryGeneratorCertificate
	Status                   string
	OK                       bool
}

// mrlDebugf emits pipeline-stage diagnostics when BL_DEBUG_MRL is set. Temporary investigation
// aid for Ferratica-0e20; carries no behavior.
func mrlDebugf(format string, args ...interface{}) {
	if os.Getenv("BL_DEBUG_MRL") == "" {
		return
	}
	fmt.Fprintf(os.Stderr, "[MRL] "+format+"\n", args...)
}

// certifyResidueLatticeForField chooses the residue-lattice entry point by where R's coefficients
// live. The rational entry point opens with FactorUnivariateQ, which fails outright ("constant
// term must be constant") on a residue polynomial over a nontrivial coefficient field K, so an
// integrand carrying an algebraic constant could never reach the divisor/generator stages through
// it. Trager builds K from the INTEGRAND's coefficients (p.275), so R over K is the normal case
// for such integrands, not an exotic one.
//
// The K path is attempted only when the rational path cannot apply; on any decline we fall back to
// it, so behavior for rational R is unchanged.
// The returned coefficient field is non-nil ONLY when the lattice was certified through the K
// path; downstream stages must use it verbatim, so that a rational certification keeps the
// historic Q-only behaviour even when the integrand happens to carry an algebraic constant.
func certifyResidueLatticeForField(
	Rz *polynomial.PolyOverField,
	field *polynomial.DifferentialField,
	timeBudget time.Duration,
) (*CommonResidueLatticeCertification, string, bool, error, *polynomial.DifferentialField) {
	if residuePolynomialNeedsCoefficientField(Rz, field) {
		orbits, err := nonzeroResidueOrbitsOverK(Rz, field)
		mrlDebugf("nonzeroResidueOrbitsOverK n=%d err=%v", len(orbits), err)
		if err == nil && len(orbits) > 0 {
			// branch 0 fixes ONE embedding of the algebraic constant. A wrong branch describes the
			// conjugate integrand and is caught downstream by the exact derivative gate, never
			// silently accepted.
			bundle, status, ok, err := CertifyCommonResidueLatticeOverK(Rz, field, orbits, 0, residueOverKDimBudget)
			mrlDebugf("CertifyCommonResidueLatticeOverK ok=%v status=%q err=%v", ok, status, err)
			if err == nil && ok && bundle != nil {
				return bundle, status, ok, nil, field
			}
		}
	}
	bundle, status, ok, err := CertifyCommonResidueLattice(Rz, 100000, timeBudget)
	return bundle, status, ok, err, nil
}

// residueOverKDimBudget bounds [L:Q] for the single-generator descent. 4096 is the value the
// stage-5 construction was validated against.
const residueOverKDimBudget = 4096

// residuePolynomialNeedsCoefficientField reports whether R has coefficients outside Q while the
// differential field carries exactly the one algebraic constant BuildCommonResidueFieldOverK needs.
func residuePolynomialNeedsCoefficientField(Rz *polynomial.PolyOverField, field *polynomial.DifferentialField) bool {
	if Rz == nil || Rz.Degree() < 1 || field == nil {
		return false
	}
	if !field.HasAlgebraicConstants() || field.ConstField == nil ||
		len(field.ConstField.AlgebraicConstants) != 1 {
		return false
	}
	return !polynomial.PolyOverFieldHasRationalCoeffs(Rz)
}

// nonzeroResidueOrbitsOverK factors R over K and drops the bare z factor, whose roots are the
// ZERO residues at the branch places and carry no logarithm.
func nonzeroResidueOrbitsOverK(
	Rz *polynomial.PolyOverField,
	field *polynomial.DifferentialField,
) ([]*polynomial.PolyOverField, error) {
	all, err := factorResiduePolynomial(Rz, field)
	if err != nil {
		return nil, err
	}
	return nonzeroResidueOrbits(all), nil
}

// nonzeroResidueOrbits drops the bare z factor from an already computed factorization of R.
func nonzeroResidueOrbits(factors []*polynomial.PolyOverField) []*polynomial.PolyOverField {
	var orbits []*polynomial.PolyOverField
	for _, fac := range factors {
		if fac == nil || fac.Degree() < 1 {
			continue
		}
		if fac.Degree() == 1 && (fac.Const == nil || fac.Const.IsZero()) {
			continue
		}
		orbits = append(orbits, fac)
	}
	return orbits
}

// finitePlaceOrbitStatus is the status of a finite-place orbit proof, on the residue-lattice
// outcome and on the log-part error alike.
const finitePlaceOrbitStatus = "certified_non_elementary_finite_place_nontorsion"

// finitePlaceOrbitMixedCertificate wraps a finite-place orbit proof in the MixedResidueCertificate
// that carries it to the integrator, where attachTypedLogPartProof moves it onto the result. Both
// callers, the residue-lattice shortcut below and the single-orbit log part
// (finitePlaceOrbitLogPartProof), build it here so the two report the same evidence.
func finitePlaceOrbitMixedCertificate(fc *FinitePlaceOrbitCertificate) *MixedResidueCertificate {
	return &MixedResidueCertificate{
		Status:           "non_elementary",
		PrimeP:           fc.PrimeP,
		PrimeQ:           fc.PrimeQ,
		OrderP:           fc.OrdersP[0],
		OrderQ:           fc.OrdersQ[0],
		Description:      fc.Description,
		FinitePlaceOrbit: fc,
	}
}

// TryMixedResidueLatticeCertificateOutcome runs the full Schultz residue-lattice pipeline for the
// genus-1 case — exact common residue field (B/B′) → residue ℚ-lattice (C) → combination divisors
// (D) → non-torsion certification (E) → elementary-generator construction (Phase 5). It preserves
// the constructive elementary certificate even when native primitive emission is unsupported, so
// callers can report a typed elementary decline with audit evidence instead of a generic fallback.
func TryMixedResidueLatticeCertificateOutcome(
	Rz *polynomial.PolyOverField,
	A *AlgebraicFunction,
	DPrime, den *polynomial.PolyOverField,
	f *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
	timeBudget time.Duration,
) MixedResidueLatticeOutcome {
	// PROVED non-elementary shortcut, taken BEFORE the splitting field. certifyResidueLatticeForField
	// funnels into BuildCommonResidueFieldOverK → BuildSplitFieldComplete, which on
	// x/((10+x³+6√3)·√(1+x⁴)) runs an unbounded SubresultantPRS and does not finish in 60 minutes
	// (Ferratica-5qyf). The elementarity question there is a torsion question, and mod-p
	// order incompatibility settles it in milliseconds. It only ever returns a verdict when the
	// orbit structure makes that verdict sound — see finite_place_orbit_certificate.go — and any
	// decline falls through to the existing path unchanged.
	if basis != nil && basis.Extension != nil && field != nil {
		if orbits, oerr := nonzeroResidueOrbitsOverK(Rz, field); oerr == nil && len(orbits) > 0 {
			pole := reducedResidueEliminationTarget(A, den, DPrime, basis.Extension, field)
			if fc, okF := certifyFinitePlaceOrbitNonElementary(Rz, orbits, A, pole, den, basis.Extension, field); okF && fc != nil {
				mrlDebugf("finite-place orbit non-torsion certificate: %s", fc.Description)
				return MixedResidueLatticeOutcome{
					NonElementaryCertificate: finitePlaceOrbitMixedCertificate(fc),
					Status:                   finitePlaceOrbitStatus,
					OK:                       true,
				}
			}
		}
	}

	latticeBundle, status, ok, err, divisorField := certifyResidueLatticeForField(Rz, field, timeBudget)
	mrlDebugf("CertifyCommonResidueLattice ok=%v status=%q err=%v", ok, status, err)
	if err != nil || !ok || latticeBundle == nil {
		if status == "" {
			status = CommonResidueLatticeStatusUnsupportedCommonField
		}
		// R with symbolic-parameter coefficients cannot be factored over Q, so no lattice exists.
		// Trager Ch.6 §6.3 (printed pp.283-284) reduces such a constant field by replacing the
		// parameters with integers first: certify the FULL residue divisors of the specialized
		// problem at a good integer point (Ferratica-i53a). Rational R never reaches here.
		if residuePolynomialHasParameterCoefficients(Rz, field) {
			if cert, okP := parametricPlaceReductionFallback(A, DPrime, den, f, basis, D, field, Rz); okP && cert != nil {
				mrlDebugf("parametric full-residue-divisor place reduction: %s", cert.Description)
				return MixedResidueLatticeOutcome{
					NonElementaryCertificate: cert,
					Status:                   "certified_non_elementary_mixed_residue_lattice",
					OK:                       true,
				}
			}
		}
		return MixedResidueLatticeOutcome{Status: status}
	}
	// CertifyCombinationDivisors is the field-less wrapper, i.e. the Q-only place finder. When the
	// lattice was certified over K the residue places live over K too, so the descent needs the
	// field threaded through or it cannot find them.
	divisorBundle, status, ok, err := CertifyCombinationDivisorsOverK(latticeBundle, A, DPrime, den, f, basis, D, divisorField)
	mrlDebugf("CertifyCombinationDivisors ok=%v status=%q err=%v dim=%d", ok, status, err, latticeBundle.Field.SF.Dim)
	if err != nil || !ok || divisorBundle == nil {
		if status == "" {
			status = CombinationDivisorStatusUnsupported
		}
		// Phase D builds ONE place per orbit, over a K-linear factor of the pole denominator, so it
		// cannot represent a residue that sits at several places (Trager Ch.5, printed p.278: a
		// root of R has as many places as its multiplicity). Reduce the FULL residue divisors
		// place by place instead (Ferratica-lbk5). Q only: a certificate over a nontrivial
		// coefficient field K keeps its typed decline.
		if divisorField == nil {
			attempt := placeReductionAttemptFor(latticeBundle, A, DPrime, den, f, basis, D, field, Rz)
			if attempt != nil && attempt.Scan != nil && attempt.Scan.Certificate != nil {
				cert := attempt.Scan.Certificate
				mrlDebugf("full-residue-divisor place reduction: %s", cert.Description)
				cert.ResidueLatticeCertificate = latticeBundle.Certificate
				return MixedResidueLatticeOutcome{
					NonElementaryCertificate: cert,
					Status:                   "certified_non_elementary_mixed_residue_lattice",
					OK:                       true,
				}
			}
			// No non-torsion certificate. When the scan's orders are compatible with one torsion
			// order, the residue divisors may be TORSION, i.e. the integral elementary in the divisor
			// sense: construct the generators over ALL the places (Ferratica-c557, stage
			// c557a). The emitted terms go through the exact derivative gate unchanged.
			if out, okM := tryMultiPlaceElementaryOutcome(latticeBundle, attempt, A, DPrime, den, basis, Rz); okM {
				return out
			}
		}
		return MixedResidueLatticeOutcome{Status: status}
	}
	crf := latticeBundle.Field
	lat := latticeBundle.Lattice
	sys := divisorBundle.System
	var cert *MixedResidueCertificate
	if len(sys.InfinityPlaces) == 0 {
		cert, ok = CertifyMixedResidueLatticeNonTorsion(crf, lat, sys, basis)
		proof := ResidueDivisorProof("")
		if cert != nil {
			proof = cert.Proof
		}
		mrlDebugf("CertifyMixedResidueLatticeNonTorsion ok=%v overK=%v placesInL=%d proof=%q",
			ok, crf.Emb != nil, len(sys.ResiduePlacesInL), proof)
	}
	if ok && cert != nil {
		cert.ResidueLatticeCertificate = latticeBundle.Certificate
		cert.CombinationDivisorCertificate = divisorBundle.Certificate
		return MixedResidueLatticeOutcome{
			NonElementaryCertificate: cert,
			Status:                   "certified_non_elementary_mixed_residue_lattice",
			OK:                       true,
		}
	}
	// No C_j was certified non-torsion. The integral may be ELEMENTARY: CONSTRUCT the generator
	// g_j with div(g_j) = n_j·C_j for every C_j (Miller over K, divisor self-verified). Success is
	// a constructive proof of elementarity with primitive Σ_j (b_j/(n_j·scale_j))·log(g_j). The
	// native antiderivative emission is currently wired only when the common residue field is Q and
	// the direct Weierstrass model turns Miller factors into ordinary algebraic LogTerms. General
	// cross-orbit K-valued log arguments still decline with typed elementary status.
	elementaryBundle, elemStatus, elemOK, elemErr := CertifyElementaryGenerators(latticeBundle, divisorBundle, basis)
	mrlDebugf("CertifyElementaryGenerators ok=%v status=%q err=%v", elemOK, elemStatus, elemErr)
	if elementaryBundle, status, ok, err := elementaryBundle, elemStatus, elemOK, elemErr; err == nil && ok && elementaryBundle != nil {
		terms, emittedStatus, emitted, emitErr := EmitElementaryGeneratorLogTerms(latticeBundle, elementaryBundle, basis, divisorBundle, den)
		mrlDebugf("EmitElementaryGeneratorLogTerms emitted=%v status=%q err=%v n=%d", emitted, emittedStatus, emitErr, len(terms))
		if emitErr != nil {
			return MixedResidueLatticeOutcome{}
		} else if emitted {
			return MixedResidueLatticeOutcome{
				EmittedTerms:          terms,
				ElementaryCertificate: elementaryBundle.Certificate,
				Status:                emittedStatus,
				OK:                    true,
			}
		}
		return MixedResidueLatticeOutcome{
			ElementaryCertificate: elementaryBundle.Certificate,
			Status:                status,
		}
	}
	return MixedResidueLatticeOutcome{Status: "unsupported_torsion_verification_budget"}
}

// TryMixedResidueLatticeCertificate preserves the historical tuple API for existing callers.
func TryMixedResidueLatticeCertificate(
	Rz *polynomial.PolyOverField,
	A *AlgebraicFunction,
	DPrime, den *polynomial.PolyOverField,
	f *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	timeBudget time.Duration,
) (*MixedResidueCertificate, []LogTerm, string, bool) {
	out := TryMixedResidueLatticeCertificateOutcome(Rz, A, DPrime, den, f, basis, D, nil, timeBudget)
	return out.NonElementaryCertificate, out.EmittedTerms, out.Status, out.OK
}

// reduceTowerCompatibleModP picks a compatible embedding of the tower K into F_p by choosing, level
// by level, a root ā_i ∈ F_p of each level's minimal polynomial reduced at the lower roots. It
// succeeds only when p splits completely in K (every level has an F_p root over the chosen branch),
// giving a degree-1 prime ideal through which every residue reduces consistently.
//
// The leading coefficient of each level must survive the reduction. Then, inductively, R_i =
// R_{i-1}[a_i]/(m_i) with m_i's leading coefficient a unit is free on 1, a_i, …, a_i^(d-1) over the
// local ring R_{i-1}, and a_i ↦ ā_i (a root of m̄_i) extends the map on R_{i-1} to a ring
// homomorphism R_i → F_p. An element of K with p-integral coordinates in the monomial basis lies
// in R_n, so reduceResidueCoordModP is that homomorphism, and identities among such elements
// (residues, the constant's image, place coordinates) survive it. When the leading coefficient
// vanishes mod p, m̄_i has lower degree and its roots need not be reductions of a_i at all (the
// mixed-corpus levels lead with 3249 = 3²·19² and 57), so the prime is skipped.
func reduceTowerCompatibleModP(sf *polynomial.SplitField, p int64) (map[string]int64, bool) {
	ext := sf.Extension()
	abar := make(map[string]int64, len(ext.Levels))
	for _, lv := range ext.Levels {
		coeffs, ok := reduceLevelMinPolyModP(lv.MinPoly, lv.Var, abar, p)
		if !ok || len(coeffs) < 2 || modFp(coeffs[len(coeffs)-1], p) == 0 {
			return nil, false
		}
		root, ok := firstUnivariateRootModP(coeffs, p)
		if !ok {
			return nil, false
		}
		abar[lv.Var] = root
	}
	return abar, true
}

// reduceLevelMinPolyModP reduces a tower level's minimal polynomial (a PolyOverField in lvVar whose
// coefficients are RationalFuncs in the lower variables) to a univariate polynomial over F_p, by
// evaluating each coefficient at the already-chosen lower roots.
func reduceLevelMinPolyModP(mp *polynomial.PolyOverField, lvVar string, abar map[string]int64, p int64) ([]int64, bool) {
	deg := mp.Degree()
	coeffs := make([]int64, deg+1)
	if mp.Const != nil {
		c, ok := evalRationalFuncAtIntsModP(mp.Const, abar, p)
		if !ok {
			return nil, false
		}
		coeffs[0] = c
	}
	for t := mp.Head; t != nil; t = t.Next {
		if t.Exp < 0 || t.Exp > deg {
			return nil, false
		}
		c, ok := evalRationalFuncAtIntsModP(t.Coeff, abar, p)
		if !ok {
			return nil, false
		}
		coeffs[t.Exp] = c
	}
	return coeffs, true
}

// reduceResidueCoordModP reduces a residue (a coordinate vector in the tower monomial basis) to its
// value in F_p under the compatible embedding ā.
func reduceResidueCoordModP(coords []*big.Rat, sf *polynomial.SplitField, abar map[string]int64, p int64) (int64, bool) {
	var acc int64
	for m, c := range coords {
		if c == nil || c.Sign() == 0 {
			continue
		}
		cMod, ok := ratModP(c, p)
		if !ok {
			return 0, false
		}
		term := cMod
		for i, e := range sf.Monos[m] {
			if e == 0 {
				continue
			}
			av, ok := abar[sf.Vars[i]]
			if !ok {
				return 0, false
			}
			term = modFp(term*powModInt(av, int64(e), p), p)
		}
		acc = modFp(acc+term, p)
	}
	return acc, true
}

// evalRationalFuncAtIntsModP evaluates a RationalFunc at integer values (mod p) for its variables.
func evalRationalFuncAtIntsModP(rf *polynomial.RationalFunc, assign map[string]int64, p int64) (int64, bool) {
	if rf == nil {
		return 0, true
	}
	num, ok := evalPolyMVAtIntsModP(rf.Num, assign, p)
	if !ok {
		return 0, false
	}
	den, ok := evalPolyMVAtIntsModP(rf.Den, assign, p)
	if !ok {
		return 0, false
	}
	if modFp(den, p) == 0 {
		return 0, false
	}
	dInv, ok := modInverseFp(den, p)
	if !ok {
		return 0, false
	}
	return modFp(num*dInv, p), true
}

// evalPolyMVAtIntsModP evaluates a PolyMV at integer values (mod p) for its variables.
func evalPolyMVAtIntsModP(mv *polynomial.PolyMV, assign map[string]int64, p int64) (int64, bool) {
	if mv == nil {
		return 0, true
	}
	if mv.Var == "" {
		if mv.Const == nil {
			return 0, true
		}
		return ratModP(new(big.Rat).Set(mv.Const), p)
	}
	val, ok := assign[mv.Var]
	if !ok {
		return 0, false
	}
	var acc int64
	for t := mv.Head; t != nil; t = t.Next {
		c, ok := evalPolyMVAtIntsModP(t.Coeff, assign, p)
		if !ok {
			return 0, false
		}
		acc = modFp(acc+modFp(c*powModInt(val, int64(t.Exp), p), p), p)
	}
	return acc, true
}

// firstUnivariateRootModP returns the smallest root in F_p of the polynomial given by coeffs
// (indexed by degree), or ok=false if it has none.
//
// It is the smallest root, so the answer is a function of (coeffs, p) alone and does not depend
// on how the roots are found. For a prime p of at least rootSearchMinPrime the roots are found by
// Cantor-Zassenhaus (smallestRootModPCantorZassenhaus), O(deg^2 log p) per prime instead of the
// O(deg p) scan of every residue: CertifyMixedResidueLatticeNonTorsion tries every prime up to
// 60000 on a torsion integrand, where no certificate ever ends the search early, and on
// x/((10+x^3+6*sqrt(3))*sqrt(1+x^3)) that scan was 2.5 s of an 18 s run. The scan itself remains
// the answer for a small p, for a modulus that is not an odd prime and whenever the fast path
// cannot finish, so a decline of the fast path never changes the result.
func firstUnivariateRootModP(coeffs []int64, p int64) (int64, bool) {
	if p >= rootSearchMinPrime && p < rootSearchMaxPrime && p%2 == 1 {
		if root, ok, done := smallestRootModPCantorZassenhaus(coeffs, p); done {
			return root, ok
		}
	}
	return firstUnivariateRootModPScan(coeffs, p)
}

// rootSearchMinPrime and rootSearchMaxPrime bound the primes the Cantor-Zassenhaus path answers.
// Below the lower bound the scan is as cheap; the upper bound keeps every product below 2^63 in
// the int64 arithmetic of the mod-p toolkit (p^2 < 2^62 for p < 2^31).
const (
	rootSearchMinPrime = 64
	rootSearchMaxPrime = int64(1) << 31
)

// firstUnivariateRootModPScan is the definition of firstUnivariateRootModP: the first x in
// [0, p) with f(x) = 0, by evaluating at every residue.
func firstUnivariateRootModPScan(coeffs []int64, p int64) (int64, bool) {
	for x := int64(0); x < p; x++ {
		var acc int64
		pow := int64(1)
		for _, c := range coeffs {
			acc = modFp(acc+modFp(modFp(c, p)*pow, p), p)
			pow = modFp(pow*x, p)
		}
		if acc == 0 {
			return x, true
		}
	}
	return 0, false
}

// polyOverFieldRationalRootModP reports whether zbar is a root mod p of a PolyOverField with
// rational coefficients (an orbit factor over Q).
func polyOverFieldRationalRootModP(f *polynomial.PolyOverField, zbar, p int64) bool {
	if f == nil {
		return false
	}
	deg := f.Degree()
	coeffs := make([]int64, deg+1)
	if f.Const != nil {
		c, ok := evalRationalFuncAtIntsModP(f.Const, nil, p)
		if !ok {
			return false
		}
		coeffs[0] = c
	}
	for t := f.Head; t != nil; t = t.Next {
		if t.Exp < 0 || t.Exp > deg {
			return false
		}
		c, ok := evalRationalFuncAtIntsModP(t.Coeff, nil, p)
		if !ok {
			return false
		}
		coeffs[t.Exp] = c
	}
	var acc, pow int64 = 0, 1
	for _, c := range coeffs {
		acc = modFp(acc+modFp(c*pow, p), p)
		pow = modFp(pow*zbar, p)
	}
	return acc == 0
}
