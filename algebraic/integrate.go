package algebraic

import (
	"ferratica/polynomial"
	"errors"
	"fmt"
	"math/big"
	"sort"
	"strings"
	"sync/atomic"
)

// IntegrationResult holds the result of the integration:
// Integral(f) = RationalPart + Sum(c_i * log(v_i)) + Sum(c_i * arctan(v_i))
type IntegrationResult struct {
	RationalPart *AlgebraicFunction
	LogTerms     []LogTerm
	ArctanTerms  []*polynomial.RealLogTerm // Arctan terms from parameterization
	IsElementary bool
	// For non-elementary cases, keep the unreduced remainder and a canonical set
	// of second-kind differential representatives w_i such that the unresolved
	// part is interpreted against {w_i dx}.
	NonElementaryRemainder  *AlgebraicFunction
	FirstKindRemainder      *AlgebraicFunction
	SecondKindDifferentials []*AlgebraicFunction
	SecondKindCoefficients  []*big.Rat
	Certificate             *NonElementaryCertificate

	// genusZeroPrior is the outcome the generic pipeline produced before the genus-0
	// completion replaced it (Ferratica-34ns/0p7r); see restoreGenusZeroPriorForBridge.
	genusZeroPrior *genusZeroPriorOutcome

	// VerifiedExactly records that THIS result (rational part and log terms as they stand) was
	// accepted by verifyIntegrationResultExactly against the integrand it answers: exact
	// differentiation in the function field. Set by the parametric genus-0 completion
	// (Ferratica-xxwqk) and by the y-degree split's assembled sum
	// (yDegreeComponentSum, Ferratica-hdq3o), and passed to the polynomial layer as
	// polynomial.IntegrationResult.CertifiedInFunctionField.
	VerifiedExactly bool

	// verifiedInCore records that THIS elementary result was checked by exact differentiation
	// against the integrand it answers, inside the core: the step that built it verified its part
	// against the remainder h and f = D(g) + h was then checked exactly
	// (recordVerifiedOverRemainder), or a route verified the whole result against f. It decides
	// the trace label (traceAlgebraicOutcome, Ferratica-ua9ub) and spares
	// certifyParametricConicResult, on the conics in its scope, a second check against f
	// (Ferratica-g9bqr). Elsewhere it is deliberately not passed on as
	// CertifiedInFunctionField: certifyParametricConicResult records the outcomes that changed when
	// the service trusted every exactly verified core result. Wrappers that rebuild a result drop it.
	verifiedInCore bool

	// completedAtInfinity records that the quadratic gate completed the log part with the conic
	// infinity block (completeQuadraticLogPartAtInfinity, Ferratica-oc2bi); it scopes
	// certifyParametricConicResult. Wrappers that rebuild a result drop it.
	completedAtInfinity bool

	// completedByPellBlock records that the quadratic gate completed the log part with the Pell
	// block of a curve of genus >= 1 (completeHyperellipticLogPartAtInfinity,
	// Ferratica-umy91); it scopes certifyHyperellipticPellResult. Wrappers that rebuild a
	// result drop it.
	completedByPellBlock bool
}

// NonElementaryCertificate summarizes the residual decomposition when the
// integral is proven non-elementary.
type NonElementaryCertificate struct {
	AlgebraicPart           *AlgebraicFunction
	LogPart                 []LogTerm
	Remainder               *AlgebraicFunction
	FirstKindRemainder      *AlgebraicFunction
	SecondKindDifferentials []*AlgebraicFunction
	SecondKindCoefficients  []*big.Rat
	Decomposition           *DifferentialDecomposition
	Reason                  string
	// FirstSecondKindObstruction, when set, upgrades this result from a descriptive decline to
	// a PROVED non-elementary verdict (Phase 6A): the residue-free remainder after a certified
	// log part decomposes with a nonzero first/second-kind class, verified exactly.
	FirstSecondKindObstruction *FirstSecondKindObstructionCertificate
	// AbelianClassification, when set, identifies WHAT the non-elementary integral is (Phase
	// 6C): an elementary part plus an exact constant combination of the curve's first- and
	// second-kind Abelian (elliptic) integrals — the plan's certified_abelian_integral outcome.
	AbelianClassification *AbelianIntegralClassification
	// InfinityNonTorsion, when set, PROVES non-elementarity from the infinity divisor (Phase
	// 6G): nonzero exact infinity residues force every log argument's divisor onto
	// [∞₊−∞₋], whose non-torsion is certified by incompatible good-reduction orders.
	InfinityNonTorsion *InfinityDivisorNonTorsionCertificate
	// HyperellipticInfinityDivisor, when set, PROVES non-elementarity of a differential on
	// y^2 = q(x) over Q(params) from the polynomial package's complete decision of its
	// anti-invariant part (Ferratica-qjoq): exactness of a zero-residue differential, or
	// non-torsion / torsion-remainder of [∞₊−∞₋] over K.
	HyperellipticInfinityDivisor *HyperellipticInfinityDivisorCertificate
	// HolomorphicRemainder, when set, PROVES non-elementarity (Ferratica-c557b): the
	// candidate log terms leave a nonzero remainder whose differential is holomorphic at every
	// place, finite and infinite. Liouville plus Trager Lemma 4.4 then rule out an elementary
	// integral, whatever the candidate terms were (see HolomorphicRemainderCertificate).
	HolomorphicRemainder *HolomorphicRemainderCertificate
	// FirstKindRadical, when set, PROVES non-elementarity (Ferratica-orelk): on a pure
	// radical curve y^n = c*f^k, f in Q[x] squarefree, gcd(n, k) = 1, the reduced remainder (or,
	// where the integral-basis guard refuses the model, the integrand) is a nonzero differential
	// holomorphic at every place, checked term by term from the exact place data of Stichtenoth
	// Prop 3.7.3 (first_kind_radical_certificate.go).
	FirstKindRadical *FirstKindRadicalCertificate
	// FinitePlaceOrbitNonTorsion, when set, PROVES non-elementarity from a finite pole place on
	// y^2 = M(x), M in Q[x] squarefree of degree >= 3 (Ferratica-5qyf/89ww; x^4 + A first,
	// any such M since the 89ww follow-up): a Hensel witness isolates a residue orbit ±r
	// sitting at exactly one place pair P±, so Trager's residue criterion (printed pp.273-274)
	// forces [P₊−P₋] to be torsion if the integral is elementary, and incompatible orders at two
	// good primes (Ch.6 Thm 6.4 / Cor 6.5, printed p.283) show it is not. See
	// finite_place_orbit_certificate.go for the full argument.
	FinitePlaceOrbitNonTorsion *FinitePlaceOrbitCertificate
	// ResidueLatticeNonTorsion, when set, PROVES non-elementarity by Trager's residue criterion
	// (printed pp.273-274, divisors D_k of p.278): a combination divisor C_j of a Q-basis of ALL
	// the residues, built from the FULL residue divisors, reduces to incompatible orders at two
	// good primes (Ch.6 Thm 6.4 / Cor 6.5, printed p.283). Its Proof field names the route that
	// established those hypotheses (ResidueDivisorProof); attachTypedLogPartProof sets this field
	// only for a certificate that has one.
	ResidueLatticeNonTorsion *MixedResidueCertificate
	// ResidueOrbitNonTorsion, when set, PROVES non-elementarity from an isolated-orbit
	// NonTorsionCertificate whose Proof names a relation-module argument
	// (residue_orbit_relation_module.go): a pure integrand's cyclic automorphism with Kummer-
	// independent fibre residues, or a prime-degree orbit. The argument shows the class of the
	// residue divisor Σ_P P ⊗ res_P is nonzero in J ⊗ V once the certified place class is
	// non-torsion, which is Trager's criterion (printed pp.273-274, p.278).
	ResidueOrbitNonTorsion *NonTorsionCertificate
	// QuadraticTorsionLogPart, when set, PROVES non-elementarity on y^2 = M(x) when every residue
	// divisor D_z − ι(D_z) is torsion: the exact remainder after the log part built from their
	// generators is holomorphic and nonzero, or a nonzero first/second-kind class, and no
	// logarithmic part can cancel it (Trager printed p.273, Lemma 4.4 p.269; Schultz §5). See
	// quadratic_torsion_log_part.go.
	QuadraticTorsionLogPart *QuadraticTorsionLogPartCertificate
	// YDegreeComponent, when it carries a typed proof, PROVES non-elementarity of the whole
	// integrand from a proof about its y¹ component on y² = F(x): σ: y ↦ −y commutes with D, so
	// an elementary integrand would have an elementary y¹ component (Trager App. A.1, printed
	// pp.289-290; y_degree_component_split.go). The component's certificate describes the
	// component, not this integrand.
	YDegreeComponent *YDegreeComponentCertificate
	// MixedLogCase, when set, PROVES non-elementarity by the logarithmic mixed case of Bronstein
	// 1990 (θ = log η below a radical y): an infinite-place residue proved undefined (Def 2.10 /
	// Prop 2.11), a nonzero residue sum (Prop 2.12), or, with every residue zero, (E₃) proved
	// unsolvable (Props 2.13 and 2.15). See mixed_log_case.go.
	MixedLogCase *MixedLogCaseCertificate
	// MixedResultantCriterion, when set, PROVES non-elementarity by Bronstein 1990 Prop 2.9
	// (p.138) in the mixed case: over k(θ, y) with θ a monomial over k, the
	// residue polynomial R(z) of Prop 2.6 (p.136), recomputed exactly, has R/lc(R) with a
	// coefficient whose derivative is nonzero, so some residue τ_p is not a constant and Liouville's
	// form has no solution (mixed_resultant_criterion.go). Attached only when f = D(g) + h is
	// re-checked exactly.
	MixedResultantCriterion *MixedResultantCriterionCertificate
	// MixedExponentialCase, when set, PROVES non-elementarity by the exponential mixed case of
	// Bronstein 1990 (θ = exp η below a radical y): a pole at a special place that no algebraic part
	// removes (Prop 2.18), a residue at a normal place outside the constants (Props 2.6 and 2.9), a
	// special-place residue proved undefined (Def 2.21 / Prop 2.22), a residue divisor of infinite
	// order, or a remainder outside k (Prop 2.24). Attached only when f = D(g) + h is re-checked exactly. See
	// mixed_exponential_case.go.
	MixedExponentialCase *MixedExponentialCaseCertificate
}

// provesNonElementary reports whether the certificate carries a PROOF of non-elementarity: one of
// the typed certificates, each of which is checked exactly by the route that attached it. Reason
// alone is never a proof: buildNonElementaryResultWithReason also records descriptive declines
// with a reason (for instance a remainder that the exactness search could not close), and
// declining is not a proof. This is the single evidence rule shared by the polynomial bridge
// (certifiedNonElementaryReason / certifiedNonElementarySemantics) and the trace label
// (traceAlgebraicOutcome), so the trace never says "Certified verdict" for an outcome the public
// boundary reports as undecided.
func (c *NonElementaryCertificate) provesNonElementary() bool {
	return c != nil && (c.FirstSecondKindObstruction != nil || c.InfinityNonTorsion != nil ||
		c.HyperellipticInfinityDivisor != nil || c.HolomorphicRemainder != nil ||
		c.FirstKindRadical != nil ||
		c.FinitePlaceOrbitNonTorsion != nil || c.ResidueLatticeNonTorsion != nil ||
		c.ResidueOrbitNonTorsion != nil ||
		c.QuadraticTorsionLogPart != nil ||
		c.MixedResultantCriterion != nil || c.MixedExponentialCase != nil ||
		c.YDegreeComponent.proves() || c.MixedLogCase != nil)
}

// attachTypedLogPartProof moves the typed proof of a non-elementary log-part error onto the result
// built from it. NonElementaryLogPartError also carries declines (e.g. "residue polynomial has
// parameter-dependent coefficients ... not supported"), so the error class alone proves nothing.
// Only a typed proof travels, and each route was audited against Trager (Ch.5 pp.273-274 and
// p.278, Ch.6 pp.282-285):
//
//   - the finite-place orbit certificate (Ferratica-5qyf), MixedResidueCertificate.FinitePlaceOrbit;
//   - a residue-lattice MixedResidueCertificate whose Proof names its argument
//     (ResidueDivisorProof): Phase D's single-place lattice when every residue has one unramified
//     place, the full-residue-divisor place reduction (lbk5), and its parametric specialization
//     (i53a);
//   - an isolated-orbit NonTorsionCertificate whose Proof names a relation-module argument
//     (residue_orbit_relation_module.go). The certificate proves a true non-torsion fact about ONE
//     place class [P − O] (or the subgroup its conjugate differences generate); the argument is
//     what relates that class to Trager's divisors, which are built from the Q-linear relations
//     among ALL the residues (p.278). For y/(x²+x+2) on y³ = x²+1 it is the cyclic automorphism
//     y ↦ ωy: the residues over each pole are β, ωβ, ω²β with β + ωβ + ω²β = 0, and the complex
//     multiplication π₁+π₂+π₃ ~ 3O makes the residue divisor's class a nonzero multiple of the
//     certified one once the fibre residues are independent over Q(ω).
//   - the mixed resultant criterion (Bronstein 1990 Prop 2.9, mixed_resultant_criterion.go): over
//     k(θ, y) with θ a monomial over k, the exactly recomputed R(z) of Prop 2.6 has R/lc(R) with
//     a coefficient whose derivative is nonzero. The caller re-checks f = D(g) + h before keeping it.
//
// NOT attached, so reported undecided:
//   - a MixedResidueCertificate without a Proof: Phase D over a coefficient field K (orbit
//     multiplicities unrecorded), a multi-place or ramified residue, a curve other than y^3 = M,
//     completed infinity places, or a numerator scaled for a ramified class.
//   - a NonTorsionCertificate without a Proof. With residues ±√2 at P, σP the only divisor is
//     P − σP, and [P − O] = R + T (R ∈ E(Q) of infinite order, T torsion) is non-torsion while
//     P − σP = T − σT is torsion: the integral is elementary and the certificate still fires. No
//     relation-module argument applies there (the integrand is not pure and the orbit's residues
//     have trace zero), so it stays a decline.
func attachTypedLogPartProof(res *IntegrationResult, logErr *NonElementaryLogPartError) {
	if res == nil || res.Certificate == nil || logErr == nil {
		return
	}
	if mc := logErr.MixedResidueCertificate; mc != nil {
		if fc := mc.FinitePlaceOrbit; fc != nil {
			res.Certificate.FinitePlaceOrbitNonTorsion = fc
			return
		}
		if mc.provesNonElementary() {
			res.Certificate.ResidueLatticeNonTorsion = mc
			return
		}
	}
	if nc := logErr.NonTorsionCertificate; nc.provesNonElementary() {
		res.Certificate.ResidueOrbitNonTorsion = nc
		return
	}
	if rc := logErr.MixedResultantCertificate; rc != nil {
		res.Certificate.MixedResultantCriterion = rc
	}
}

// carriesProof reports whether attachTypedLogPartProof would carry this error's typed evidence
// onto the result as a proof. It is the same rule, read before a result exists.
func (e *NonElementaryLogPartError) carriesProof() bool {
	if e == nil {
		return false
	}
	if mc := e.MixedResidueCertificate; mc != nil && (mc.FinitePlaceOrbit != nil || mc.provesNonElementary()) {
		return true
	}
	return e.NonTorsionCertificate.provesNonElementary() || e.MixedResultantCertificate != nil
}

// Guards model-change recursion: IntegrateWithField may re-enter itself after
// applying X = x - m*y. Keep this one-level to avoid cycling between models.
var branchSafeModelShiftDepth int64

// Integrate computes the integral of an algebraic function f.
// It uses Hermite Reduction to separate the rational part from the logarithmic part,
// and then uses the Rothstein-Trager algorithm to integrate the logarithmic part.
// The DiffOperator D is used for proper derivation in mixed field towers.
func Integrate(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator) (*IntegrationResult, error) {
	return IntegrateWithField(f, basis, D, nil)
}

func buildNonElementaryResultWithReason(
	rationalPart *AlgebraicFunction,
	reducedRemainder *AlgebraicFunction,
	logTerms []LogTerm,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	reason string,
) *IntegrationResult {
	if reason == "" {
		reason = "non-elementary remainder after algebraic/log reduction"
	}
	decomp, decErr := decomposeDifferentialFromReducedParts(rationalPart, reducedRemainder, logTerms, D)
	certRemainder := reducedRemainder
	if decErr == nil && decomp != nil && decomp.SecondKindPart != nil {
		certRemainder = decomp.SecondKindPart
	}
	firstKindRemainder := certRemainder
	var secondKindCoeffs []*big.Rat
	var secondKind []*AlgebraicFunction

	out := &IntegrationResult{
		RationalPart:           rationalPart,
		LogTerms:               logTerms,
		IsElementary:           false,
		NonElementaryRemainder: certRemainder,
		FirstKindRemainder:     firstKindRemainder,
		Certificate: &NonElementaryCertificate{
			AlgebraicPart:      rationalPart,
			LogPart:            logTerms,
			Remainder:          certRemainder,
			FirstKindRemainder: firstKindRemainder,
			Decomposition:      decomp,
			Reason:             reason,
		},
	}
	if basis == nil || D == nil {
		return out
	}
	var err error
	secondKind, err = ComputeSecondKindDifferentials(basis, D)
	if err == nil && len(secondKind) > 0 {
		firstKindRemainder, secondKindCoeffs, _ = compensateSecondKindPart(certRemainder, secondKind, basis)
		out.SecondKindDifferentials = secondKind
		out.SecondKindCoefficients = secondKindCoeffs
		if firstKindRemainder != nil {
			out.FirstKindRemainder = firstKindRemainder
		}
		if out.Certificate != nil {
			out.Certificate.SecondKindDifferentials = secondKind
			out.Certificate.SecondKindCoefficients = secondKindCoeffs
			if firstKindRemainder != nil {
				out.Certificate.FirstKindRemainder = firstKindRemainder
			}
		}
	}
	return out
}

// compensateSecondKindPart subtracts a constant linear combination of second-kind
// representatives from the remainder. The resulting term is intended to be the
// first-kind contribution in Schultz §5 decomposition.
func compensateSecondKindPart(
	remainder *AlgebraicFunction,
	secondKind []*AlgebraicFunction,
	basis *IntegralBasis,
) (*AlgebraicFunction, []*big.Rat, bool) {
	if remainder == nil || remainder.Rep == nil || remainder.Rep.IsZero() {
		return remainder, nil, false
	}
	if len(secondKind) == 0 || basis == nil {
		return remainder, nil, false
	}

	coeffs, ok, err := constantSpanCoefficientsModuloBasis(remainder, secondKind, basis)
	if err != nil || !ok || len(coeffs) != len(secondKind) {
		return remainder, nil, false
	}

	comb := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), remainder.Extension)
	for i, c := range coeffs {
		if c == nil || c.Sign() == 0 {
			continue
		}
		if i >= len(secondKind) || secondKind[i] == nil {
			continue
		}
		comb = comb.Add(secondKind[i].Scale(polynomial.NewRationalConst(c)))
	}
	minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
	firstKind := remainder.Add(comb.Scale(minusOne))
	return firstKind, coeffs, true
}

// IntegrateWithField computes the integral of an algebraic function using a full
// mixed-tower field when available.
func IntegrateWithField(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (*IntegrationResult, error) {
	return IntegrateWithFieldTraced(f, basis, D, field, nil)
}

// IntegrateWithFieldTraced is the trace-aware variant used by the polynomial
// bridge. It does not change the mathematics; it only emits Trager pipeline
// evidence already computed by Hermite reduction and residue reduction.
// IntegrateWithFieldTraced runs the pipeline, and when the pole router diverted a remainder away
// from the polynomial/RDE route it RETRIES with that diversion suppressed rather than returning a
// non-elementary verdict.
//
// WHY (condition 3 of the gpe6 re-land). Diverting is destructive on its own: the polynomial
// branch already falls through to the logarithmic path when it fails, so attempting it first only
// ever costs time -- but SKIPPING it forfeits every integrand the RDE route solves and Trager's
// log reduction declines. Charlwood x*log(x+sqrt(1-x^2))/sqrt(1-x^2) and log(1+x*sqrt(1+x^2)) are
// exactly that: their pole classification is CORRECT, yet the log machinery declines them, and
// they silently became "Non-elementary integral" in d5dcb4338.
// (Since Ferratica-kdpkl the log part answers those two, whose residues form one orbit;
// a sum of two such terms, with two orbits, still needs the retry:
// TestPoleDiversionRetryAnswersFromTheRecordedRemainder.)
//
// Ordering the two attempts the other way round is what the target needs: for
// x/((10+x^3+6*sqrt(3))*sqrt(1+x^3)) the polynomial RDE does not terminate at all, so it must not
// run first. Log-route-FIRST WITH FALLBACK satisfies both, and costs a second pass only on
// integrands that would otherwise have been declined outright.
//
// When the whole integrand ends neither elementary nor proved, the y-degree split of Trager
// App. A.1 decides its y¹ component on y² = F(x) alone: a PROOF about that component is a proof
// about the integrand, and an elementary component plus the rational integral of the y⁰ part,
// verified exactly against the integrand, is its integral (y_degree_component_split.go).
func IntegrateWithFieldTraced(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField, tracer polynomial.Tracer) (*IntegrationResult, error) {
	res, err := integrateWithFieldTracedWhole(f, basis, D, field, tracer)
	if out, ok := yDegreeComponentSplit(f, basis, D, field, tracer, res, err); ok {
		return out, nil
	}
	// Canonicalizing a coefficient over K can replace one linear pole
	// x−α by its entire conjugate orbit. Keep the original presentation
	// for the finite-place and component certificates first. A change of
	// basis for the infinity solve is useful only if those were inconclusive.
	//
	// The retry differs from the first pass only at the infinite-place reduction gate
	// (reduceOverConstants). When that reduction cannot run on this curve and derivation, the
	// retry repeats the first pass step for step: on RUBI 5.3.2's
	// 1/(x^4*(c+a^2*c*x^2)^(5/2)*arctan(a*x)^(5/2)) over arctan(a*x) all three retries declined
	// there ("the base derivation is not d/dx") and took 22 of 60 s (Ferratica-imitx).
	if field != nil && field.HasAlgebraicConstants() && !errors.Is(err, polynomial.ErrCoefficientWorkBudget) &&
		(res == nil || (!res.IsElementary && !res.Certificate.provesNonElementary())) && hasConstantFieldDenominator(f, field) &&
		infinitePlaceReductionCouldRun(f, basis, D) {
		retry, retryErr := integrateWithInfinityModel(f, basis, D, field, tracer, nil, true)
		if retryErr == nil && retry != nil {
			if !retry.IsElementary && retry.Certificate.provesNonElementary() {
				return retry, nil
			}
			if retry.IsElementary && (retry.verifiedInCore || verifyIntegrationResultExactly(f, retry, basis, D, field)) {
				retry.VerifiedExactly = true
				return retry, nil
			}
		}
	}
	return res, err
}

// integrateWithFieldTracedWhole is IntegrateWithFieldTraced without the y-degree split: the
// pipeline on the integrand as given, its pole-diversion retry and the genus-0 completion. The
// model changes inside the pipeline (squarefree radicand, radical exponent) call it directly: they
// integrate the same integrand on another model, and the split already runs once at the top.
func integrateWithFieldTracedWhole(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField, tracer polynomial.Tracer) (*IntegrationResult, error) {
	var seed poleRetrySeed
	res, err := integrateWithFieldTracedRouted(f, basis, D, field, tracer, &seed)
	if err == nil && res != nil && res.IsElementary {
		certifyParametricConicResult(f, basis, D, field, res)
		certifyHyperellipticPellResult(f, basis, D, field, res)
		certifySplitFibreResult(f, basis, D, field, res)
		certifyMixedRadicalResult(f, basis, D, field, res)
		return res, nil
	}
	// The diversion only fires when the router found genuine unramified finite-pole support; if it
	// never fired, the retry would repeat identical work, so gate it on that having been possible.
	// The retry is the polynomial route on the remainder the first pass diverted, started from the
	// state the first pass recorded there (retryDivertedRemainder, Ferratica-l50rt).
	if poleDiversionCouldApply(f, basis, field) {
		if retry, rerr := retryDivertedRemainder(&seed, tracer); rerr == nil &&
			retry != nil && retry.IsElementary {
			certifyParametricConicResult(f, basis, D, field, retry)
			certifyHyperellipticPellResult(f, basis, D, field, retry)
			certifySplitFibreResult(f, basis, D, field, retry)
			certifyMixedRadicalResult(f, basis, D, field, retry)
			return retry, nil
		}
	}
	// Genus 0 (Ferratica-34ns/0p7r): on a rational conic every integral is elementary, so
	// a failed outcome is completed through the rational pullback (verified exactly), or withdrawn
	// in favour of a typed decline -- never returned as a non-elementary verdict. This runs only
	// where the pipeline above already failed, so every integrand it integrates is unchanged.
	if out, gerr, handled := genusZeroConicOutcome(f, basis, D, field, res, err); handled {
		if gerr == nil && out != nil && tracer != nil {
			tracer.AddStep("Genus-0 completion",
				"The curve is a conic with a rational point, so K(x,y) = K(t); the integrand was pulled back to a rational function of t, integrated completely, mapped back and verified exactly.",
				"")
		}
		return out, gerr
	}
	// Logarithmic mixed case (Bronstein 1990, Ferratica-pasar): θ = log(η) below a radical y.
	// It runs only where the pipeline above neither integrated f nor proved it non-elementary, and
	// it returns only a result verified exactly against f or a typed proof (mixed_log_case.go).
	if res == nil || res.Certificate == nil || !res.Certificate.provesNonElementary() {
		if out, ok := mixedLogCaseOutcome(f, basis, D, field); ok {
			if tracer != nil {
				tracer.AddStep("Logarithmic mixed case",
					"Bronstein 1990: Hermite reduction on k(θ, y), the residues τ_p at the finite and infinite places, and the algebraic part (E₃) by the global approach (Prop 2.15).",
					"")
			}
			return out, nil
		}
		if out, ok := mixedExponentialCaseOutcome(f, basis, D, field, tracer); ok {
			return out, nil
		}
	}
	return res, err
}

// poleDiversionCouldApply reports whether the pole router could have diverted this integrand, so
// the fallback pass is attempted only where it can differ from the first.
func poleDiversionCouldApply(f *AlgebraicFunction, basis *IntegralBasis, field *polynomial.DifferentialField) bool {
	if f == nil || basis == nil || basis.Extension == nil {
		return false
	}
	return hasFiniteUnramifiedBaseCoefficientPoles(f, field)
}

// algebraicConstantsOnlyField is K(baseVar) with the derivation D and the algebraic constants of field, without its
// algebraic extensions; nil when field has no algebraic constants. A caller that changes the generator of the curve cannot
// pass field itself, whose top relation names the old generator, but without the constants every zero and constant test of
// the new model reads c with c^2 = 2 as a transcendental element (Ferratica-g9bqr).
func algebraicConstantsOnlyField(baseVar string, D *polynomial.DiffOperator, field *polynomial.DifferentialField) *polynomial.DifferentialField {
	if field == nil || D == nil || !field.HasAlgebraicConstants() {
		return nil
	}
	constants := polynomial.NewDifferentialField(baseVar)
	constants.DerivOp = D
	constants.ConstField = field.ConstField
	constants.CanonicalConstantArithmetic = field.CanonicalConstantArithmetic
	constants.FreeParameters = field.FreeParameters
	return constants
}

// integrateWithFieldTracedRouted runs the router once. When the router diverts the Hermite
// remainder from the polynomial route, it records that state in seed (nil: do not record) for the
// pole-diversion retry of integrateWithFieldTracedWhole.
func integrateWithFieldTracedRouted(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField, tracer polynomial.Tracer, seed *poleRetrySeed) (*IntegrationResult, error) {
	return integrateWithInfinityModel(f, basis, D, field, tracer, seed, !hasConstantFieldDenominator(f, field))
}

// infinitePlaceReductionCouldRun reports whether the infinite-place reduction gate of
// integrateWithInfinityModel can do anything for some integrand on this curve and derivation:
// it needs an extension of degree >= 2 and d/dx as the base derivation. Squarefree
// normalization inside integrateWithInfinityModel keeps both the degree and the base variable.
// A nil basis is read off f's extension, the one integrateWithInfinityModel computes it from.
func infinitePlaceReductionCouldRun(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator) bool {
	var ext *AlgebraicExtension
	switch {
	case basis != nil:
		ext = basis.Extension
	case f != nil:
		ext = f.Extension
	}
	if ext == nil || ext.MinimalPoly == nil || ext.MinimalPoly.Degree() < 2 {
		return false
	}
	return infinitePlaceReductionBaseDerivationOK(ext, D)
}

func hasConstantFieldDenominator(f *AlgebraicFunction, field *polynomial.DifferentialField) bool {
	if field == nil || !field.HasAlgebraicConstants() || f == nil || f.Rep == nil {
		return false
	}
	for _, r := range paisAllCoeffs(f.Rep) {
		for v := range polyMVVars(r.Den) {
			if field.GetAlgebraicConstant(v) != nil {
				return true
			}
		}
	}
	return false
}

func integrateWithInfinityModel(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField, tracer polynomial.Tracer, seed *poleRetrySeed, reduceOverConstants bool) (*IntegrationResult, error) {
	if tracer == nil {
		tracer = polynomial.NoOpTracer{}
	}
	if _, err := validateAlgebraicFunctionForIntegration(f); err != nil {
		return nil, err
	}

	// Function algebra detection (Schultz §7): if the defining polynomial is
	// reducible, decompose into components and integrate on each independently.
	if algebra, ok := DetectFunctionAlgebra(f.Extension); ok && len(algebra.Components) > 1 {
		return IntegrateOnFunctionAlgebra(f, algebra, D, field)
	}

	// Constant-field-extension models (y^2 = u*s(x)^2 with u x-free, e.g. y^2 = c*x^2): y/s is a
	// NEW CONSTANT (sqrt(u)), the function field is really K(sqrt(u))(x), and running the
	// single-field Trager machinery with the wrong constant field silently produced zero
	// antiderivatives (observed: sqrt(c*x^2)/(a+b*x) -> "0" once the cross-variable PolyMVGCD fix
	// let this model through). Decline typed; the polynomial-side degenerate handlers (e.g.
	// tryEulerDegenerateMonomialRadicand) integrate these correctly.
	if f != nil && f.Extension != nil && quadraticConstantSubextensionRadicand(f.Extension) {
		return nil, fmt.Errorf("algebraic integration: quadratic model is a constant-field extension in disguise (radicand = constant * square in %s); single-field Trager machinery does not apply", f.Extension.BaseVar)
	}

	// Normalize quadratic (simple radical) extensions to a squarefree radicand when possible.
	// This avoids misclassification and incorrect log parts for singular curves like y^2 = x^2(x+1),
	// which are birationally equivalent to the squarefree model (y/x)^2 = x+1.
	// Source: Trager/images/Appendix/page_287.png (Appendix A.2, choose y^n = P(...) with no factors
	// of multiplicity >= n; for n=2 extract square factors from the radicand).
	//
	// Only apply this normalization when the integrand actually depends on the algebraic generator.
	// If f is in the base field already (no y present), changing generators is unnecessary and can
	// change the log representation (e.g. log(x) vs 2*log(y)) without improving correctness.
	if f != nil && f.Extension != nil && polyOverFieldContainsVarName(f.Rep, f.Extension.ExtVar) {
		if scale, extSF, ok, err := normalizeQuadraticSquarefree(f.Extension, D); err != nil {
			return nil, err
		} else if ok && scale != nil && !scale.IsOne() && extSF != nil {
			// Rewrite f into the squarefree model using y_old = scale * y_new.
			repSF := scalePolyVar(f.Rep, scale)
			fSF := NewAlgebraicFunction(repSF, extSF)

			// Integrate in the squarefree model without using the full field tower (which
			// may still reference the original algebraic relation).
			resSF, err := integrateWithFieldTracedWhole(fSF, nil, D, algebraicConstantsOnlyField(f.Extension.BaseVar, D, field), tracer)
			if err != nil {
				return nil, err
			}
			if resSF == nil {
				return nil, nil
			}

			// Convert result back to the original model by substituting y_new = y_old/scale.
			invScale := scale.Inv()
			extOld := f.Extension

			var ratPart *AlgebraicFunction
			if resSF.RationalPart != nil {
				ratRep := scalePolyVar(resSF.RationalPart.Rep, invScale)
				ratPart = NewAlgebraicFunction(ratRep, extOld)
			} else {
				ratPart = NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), extOld)
			}

			logTerms := make([]LogTerm, 0, len(resSF.LogTerms))
			for _, lt := range resSF.LogTerms {
				logTerms = append(logTerms, mapLogTermToScaledGenerator(lt, extOld, invScale))
			}

			// Convert any real-log/arctan/arcsin terms produced in the squarefree model
			// by substituting y_new = y_old/scale in their RationalFunc arguments.
			//
			// Source: Trager/images/Appendix/page_287.png (Appendix A.2): we may change the
			// defining polynomial by extracting square factors (n=2) without changing
			// the function field; therefore, expressions in the normalized generator
			// must be mapped back by the inverse scaling substitution.
			var arctanTerms []*polynomial.RealLogTerm
			if len(resSF.ArctanTerms) > 0 {
				// ySub := y_old/scale = y_old * invScale
				yRF := polynomial.NewRationalFunc(polynomial.NewPolyVar(extOld.ExtVar), polynomial.NewPolyConst(big.NewRat(1, 1)))
				ySub := yRF.Mul(invScale).Simplify()
				subs := map[string]*polynomial.RationalFunc{extOld.ExtVar: ySub}

				arctanTerms = make([]*polynomial.RealLogTerm, 0, len(resSF.ArctanTerms))
				for _, t := range resSF.ArctanTerms {
					if t == nil {
						continue
					}
					coeff := t.Coeff
					arg := t.Arg
					var err error
					if coeff != nil && (polyMVContainsVar(coeff.Num, extOld.ExtVar) || polyMVContainsVar(coeff.Den, extOld.ExtVar)) {
						coeff, err = substituteRationalWithMap(coeff, subs)
						if err != nil {
							return nil, err
						}
					}
					if arg != nil && (polyMVContainsVar(arg.Num, extOld.ExtVar) || polyMVContainsVar(arg.Den, extOld.ExtVar)) {
						arg, err = substituteRationalWithMap(arg, subs)
						if err != nil {
							return nil, err
						}
					}
					arctanTerms = append(arctanTerms, &polynomial.RealLogTerm{
						Coeff:    coeff,
						Arg:      arg,
						IsArctan: t.IsArctan,
						IsArcsin: t.IsArcsin,
					})
				}
			}

			// Carry the rest of the outcome across too. Dropping it (as this used to) turned a
			// typed decline of the normalised problem into a bare IsElementary=false with no
			// remainder and no reason, which the caller printed as "Non-elementary integral".
			mapBack := func(a *AlgebraicFunction) *AlgebraicFunction {
				if a == nil || a.Rep == nil {
					return a
				}
				return NewAlgebraicFunction(scalePolyVar(a.Rep, invScale), extOld)
			}
			mapBackAll := func(as []*AlgebraicFunction) []*AlgebraicFunction {
				if as == nil {
					return nil
				}
				out := make([]*AlgebraicFunction, len(as))
				for i, a := range as {
					out[i] = mapBack(a)
				}
				return out
			}
			var cert *NonElementaryCertificate
			if resSF.Certificate != nil {
				c := *resSF.Certificate
				c.AlgebraicPart = mapBack(c.AlgebraicPart)
				c.Remainder = mapBack(c.Remainder)
				c.FirstKindRemainder = mapBack(c.FirstKindRemainder)
				c.SecondKindDifferentials = mapBackAll(c.SecondKindDifferentials)
				cert = &c
			}
			return &IntegrationResult{
				RationalPart:            ratPart,
				LogTerms:                logTerms,
				ArctanTerms:             arctanTerms,
				IsElementary:            resSF.IsElementary,
				NonElementaryRemainder:  mapBack(resSF.NonElementaryRemainder),
				FirstKindRemainder:      mapBack(resSF.FirstKindRemainder),
				SecondKindDifferentials: mapBackAll(resSF.SecondKindDifferentials),
				SecondKindCoefficients:  resSF.SecondKindCoefficients,
				Certificate:             cert,
				// A scope marker, not a certificate: the caller re-verifies the mapped result
				// against THIS f before certifyHyperellipticPellResult sets VerifiedExactly
				// (Ferratica-umy91). VerifiedExactly itself is not carried across.
				completedByPellBlock: resSF.completedByPellBlock,
			}, nil
		}
	}

	// Radical exponent normalization (Ferratica-0y53q.8, Trager App. A.2, printed p.290):
	// a simple radical y^n = c*prod A_j^(e_j) whose model exceeds the integral-basis guard is
	// integrated on w^n = c^a*prod A_j^(a*e_j mod n), w = y^a/G, the same function field with a
	// smaller model, and the outcome is transported back through w -> y^a/G (exact, branch-free;
	// radical_exponent_normalize.go). Only when no basis was supplied and the integrand involves
	// y, as for the quadratic normalization above.
	if basis == nil && f != nil && f.Extension != nil && polyOverFieldContainsVarName(f.Rep, f.Extension.ExtVar) {
		if out, nerr, handled := integrateViaRadicalExponentNormalization(f, D, tracer); handled {
			return out, nerr
		}
	}

	// Ensure basis is available
	if basis == nil && f.Extension != nil {

		var err error
		basis, err = ComputeIntegralBasis(f.Extension)
		if err != nil {
			// Ferratica-orelk: the first-kind certificate needs no integral basis. When the
			// integrand ITSELF is a nonzero differential holomorphic at every place of a pure radical
			// curve, it is proved non-elementary where the basis guard would only decline.
			if res, ok := firstKindRadicalIntegrandOutcome(f, D, field); ok {
				return res, nil
			}
			// Map a singular-resolution failure (integral closure could not normalize the
			// affine singular support) to a typed singular decline rather than a raw internal
			// error, so callers see "singular_model_requires_normalization" / budget reasons.
			return nil, classifyAlgebraicResolutionError(fmt.Errorf("ComputeIntegralBasis failed: %w", err), f.Extension)
		}
	}
	if _, err := validateIntegralBasisForField(basis, f.Extension); err != nil {
		return nil, err
	}
	if field == nil && basis != nil && basis.Extension != nil && basis.Extension.BaseVar != "" {
		field = polynomial.NewDifferentialField(basis.Extension.BaseVar)
	}
	if D == nil {
		if field != nil && field.DerivOp != nil {
			D = field.DerivOp
		} else if basis != nil && basis.Extension != nil && basis.Extension.BaseVar != "" {
			D = polynomial.CreateBaseDiffOperator(basis.Extension.BaseVar)
		}
	}

	// 0. Polynomial numerator reduction for quadratic extensions
	// For integrands like x²/√(1-x²), we have deg(numerator) >= deg(radicand)/2
	// which requires reduction before Hermite. This implements Bronstein Ch. 7, p. 268.
	accumulatedG := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), f.Extension)
	currentF := f
	for {
		extraG, newF, ok := reducePolynomialNumeratorQuadratic(currentF, f.Extension, D, field)
		if !ok {
			break
		}
		accumulatedG = accumulatedG.Add(extraG)
		currentF = newF
	}

	// Exact part extraction (Trager's algorithm):
	// For quadratic y²=p(x), if integrand has component c·p'(x)/(2y) = D(c·y),
	// extract it before Hermite to capture algebraic antiderivatives.
	// Example: (1-x)/y with y²=1-x² decomposes as:
	//   (1-x) = 1·(-x) + 1 where p'(x)/2 = -x
	//   So exact part = y, remainder = 1/y → arcsin(x)
	if exactPart, remainder, ok := extractExactPartQuadratic(currentF, f.Extension, D, field); ok {
		accumulatedG = accumulatedG.Add(exactPart)
		currentF = remainder
	}

	// 1. Hermite Reduction
	// Decompose f into f = v' + h, where h has only simple poles.
	g, h, err := HermiteReduceWithField(currentF, basis, D, field)
	if err != nil {
		if basis != nil && basis.Extension != nil {
			if expRes, ok, expErr := tryIntegrateAppendixA24ExpCase(currentF, basis.Extension, D); expErr == nil && ok && expRes != nil {
				expRes.RationalPart = expRes.RationalPart.Add(accumulatedG)
				return expRes, nil
			}
		}
		if errors.Is(err, ErrHermiteReductionStalled) {
			return buildNonElementaryResultWithReason(
				accumulatedG,
				currentF,
				nil,
				basis,
				D,
				"unsupported algebraic Hermite reduction: repeated-pole reduction did not decrease the multiplicity measure",
			), nil
		}
		if errors.Is(err, ErrHermiteCoprimalityRequired) {
			return buildNonElementaryResultWithReason(
				accumulatedG,
				currentF,
				nil,
				basis,
				D,
				"unsupported algebraic Hermite reduction: modular inverse preconditions require a normalized or split function-field model",
			), nil
		}
		if errors.Is(err, ErrHermiteLocalSystemInconsistent) {
			// Trager proves system (6) uniquely solvable in his setting (Ch.4 printed p.267: K(z)(y)
			// with d/dz and gcd(V, V') = 1), so an inconsistent system modulo V is not a statement
			// about the integrand; its preconditions were violated (a special factor V of D(u) over a
			// monomial base u, where D V = 0 mod V, or a non-constant generator left in the
			// coefficients). Undecided, never a verdict (Ferratica-s3bey).
			return buildNonElementaryResultWithReason(
				accumulatedG,
				currentF,
				nil,
				basis,
				D,
				"unsupported algebraic Hermite reduction: local system (6) is inconsistent modulo V; Trager Ch.4 p.267 proves it uniquely solvable in his setting, so its preconditions are violated (a special factor of D, or a non-constant generator in the coefficients); this is not a verdict",
			), nil
		}
		if errors.Is(err, ErrHermiteInvariantFailed) {
			return buildNonElementaryResultWithReason(
				accumulatedG,
				currentF,
				nil,
				basis,
				D,
				"unsupported algebraic Hermite reduction: exact decomposition invariant failed",
			), nil
		}
		return nil, fmt.Errorf("HermiteReduce failed: %w", err)
	}
	// Validate Hermite's decomposition of the PREPROCESSED remainder, currentF = D(g) + h, before
	// the exact parts removed above are added back. The check used to run after g had absorbed
	// accumulatedG while still comparing against currentF, so it failed by exactly D(accumulatedG)
	// for every integrand whose preprocessing extracted anything (sqrt(a+b*x+c*x^2) alone: g = x/2*y
	// from the polynomial reduction, h = currentF untouched) and threw Hermite's reduction away
	// (Ferratica-gulq3). f = D(accumulatedG) + currentF holds exactly by construction of the
	// preprocessing identities, so certifying currentF = D(g) + h certifies f = D(g+accumulatedG) + h.
	// "By construction" is not a check: an outcome is recorded verified against f only after
	// recordVerifiedOverRemainder checks f = D(g) + h itself (Ferratica-ua9ub).
	forceLogPart := false
	if g != nil && h != nil {
		gDeriv, derr := g.Deriv(D)
		if derr != nil {
			forceLogPart = true
		} else {
			minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
			diff := gDeriv.Add(h).Add(currentF.Scale(minusOne))
			diffZero := diff.Rep == nil || diff.Rep.IsZero()
			if field != nil && !diffZero {
				diffZero = polyOverFieldZeroInField(diff.Rep, field)
			}
			if !diffZero {
				forceLogPart = true
			}
		}
	}
	if forceLogPart {
		// Fall back to log-part integration on the preprocessed remainder, keeping the exact parts
		// the preprocessing certified.
		tracer.AddStep("Hermite reduction",
			"Exact decomposition verification did not certify D(g)+h=f for the preprocessed remainder, so that remainder is sent unreduced to the logarithmic stage.",
			fmt.Sprintf("h = %s", compactAlgebraicTraceFormula(currentF.String())))
		g = accumulatedG
		h = currentF
	} else {
		// Add accumulated G from polynomial reduction
		g = g.Add(accumulatedG)
		tracer.AddStep("Hermite reduction",
			"Decomposed f = D(g)+h and verified the exact invariant in the function field.",
			fmt.Sprintf("g = %s; h = %s",
				compactAlgebraicTraceFormula(g.String()),
				compactAlgebraicTraceFormula(h.String())))
	}

	// 1b. For genus-0 quadratic extensions (y² = f(x)), try rational parameterization
	// on the original polynomial h BEFORE any reduction transforms.
	// This is crucial for the c=0 case (y² = ax² + bx) because reduceQuadraticPolynomialRemainder
	// modifies the coefficients, which breaks the parameterization substitution.
	// For c≠0 cases (like sqrt(x²+1)), the existing reduction + log path works better.
	// 1b. For genus-0 quadratic extensions (y² = f(x)), try rational parameterization
	// on the original polynomial h BEFORE any reduction transforms.
	// This is crucial for the c=0 case (y² = ax² + bx) because:
	// 1. reduceQuadraticPolynomialRemainder modifies coefficients causing param failure.
	// 2. Integrands like y/x (with poles) are valid for parameterization but failed checks.
	if h.Extension != nil && h.Extension.MinimalPoly != nil {
		minPoly := h.Extension.MinimalPoly
		// Check if this is a c=0 case: minimal poly is y² + ax² + bx (no constant term)
		// MinimalPoly.Const = -(ax² + bx + c), so c=0 means Const has no x^0 term.
		//
		// IMPORTANT: This parameterization only works when baseVar has unit derivative D(baseVar)=1.
		// When baseVar is transcendental (like u=tan(x) with D(u)=1+u²), the parameterization
		// produces incorrect results. Skip this path for transcendental extensions.
		isC0Case := false
		isLinearCase := false
		baseVarIsTranscendental := baseVarHasNonConstantDeriv(h.Extension.BaseVar, D)
		if !baseVarIsTranscendental && minPoly.Const != nil && !minPoly.Const.IsZero() {
			zPoly, err := polyMVToPolyOverField(minPoly.Const.Num.Neg(), h.Extension.BaseVar)
			if err == nil {
				if minPoly.Const.Den.IsOne() {
					// no scaling
				} else if minPoly.Const.Den.Var == "" && minPoly.Const.Den.Head == nil && minPoly.Const.Den.Const != nil {
					// Scale by constant denominator so we can inspect degree.
					invDen := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), minPoly.Const.Den)
					zPoly = zPoly.Mul(polynomial.NewPolyOverFieldConst(invDen))
				} else {
					zPoly = nil
				}
			}
			if zPoly != nil {
				if zPoly.Degree() == 2 && (zPoly.Const == nil || zPoly.Const.IsZero()) {
					isC0Case = true
				}
				if zPoly.Degree() == 1 {
					isLinearCase = true
				}
			}
		}

		// Try parameterization for c=0 (poles like y/x) and for nested radicals
		// where the base field contains a sqrt variable (extraSubs).
		if !baseVarIsTranscendental {
			if params, ok := tryRationalParameterization(h.Extension, D, h); ok {
				allowParam := isC0Case || isLinearCase || params.superelliptic || params.linearRadical ||
					(params.extraSubs != nil && len(params.extraSubs) > 0)
				if allowParam {
					if res, err := integrateViaRationalParameterizationInField(h, params, D, field, tracer); err == nil && res != nil {
						// Combine with Hermite result g
						gTotal := g.Add(res.RationalPart)

						out := &IntegrationResult{
							RationalPart: gTotal,
							LogTerms:     res.LogTerms,
							ArctanTerms:  res.ArctanTerms,
							IsElementary: res.IsElementary,
						}
						// The pullback is mapped back without a derivative check. Check it against h
						// for the record (Ferratica-ua9ub); the answer is returned either way,
						// as before. Terms the record-only check cannot differentiate cheaply
						// (logTermsCheapToRecord: a RootSum is traced only over Q, in degree <= 2) are
						// not checked and leave the result unrecorded, and so does a basis on another
						// extension object (equal model, other pointer: the verifier's arithmetic
						// would panic on it, and this route never ran it before).
						if res.IsElementary && basis != nil && basis.Extension == h.Extension &&
							logTermsCheapToRecord(res.LogTerms, h.Extension, field) &&
							verifyIntegrationResultExactly(h, res, basis, D, field) {
							recordVerifiedOverRemainder(out, f, g, h, D, field)
						}
						return out, nil
					}
				}
			}
		}
	}

	// 1c. Polynomial remainder smoothing for quadratic extensions.
	// For integrands like √(x²+1), Hermite reduction leaves a polynomial remainder h = y
	// with no poles, which causes the logarithmic step to miss residues at infinity.
	// Pull out a derivative term (x/2)*y to expose a 1/y tail that the log reducer
	// can handle: y = ((x/2)*y)' + (2Z - xZ')/(4y), with y² = Z.
	if extraG, newH, ok := reduceQuadraticPolynomialRemainder(h, basis.Extension, D); ok {
		g = g.Add(extraG)
		h = newH
	}

	// 1d. Aggressive algebraic rationalization for nested radicals.
	// Reduce coefficients modulo all algebraic minimal polynomials in the tower so that
	// expressions like r(x)/y become polynomial in y when possible (e.g., x/y with y²=x).
	// Source: Trager/images/Chapter 2/page-247.png (p.245, any algebraic function satisfies a
	// unique monic irreducible polynomial; elements are represented modulo that relation).
	if field != nil && h != nil && h.Rep != nil {
		// IMPORTANT: never reduce modulo the current extension variable itself.
		// The normalization step (radicand -> y^2) would introduce y into coefficients,
		// violating the k(x)[y]/<M(y)> representation used by the algorithms here.
		// Source: Trager/images/Chapter 2/page-247.png (Integral Basis representation over K(x)[y]).
		if reduced := polynomial.ReducePolyOverFieldModAlgebraicSkipVar(h.Rep, field, h.Extension.ExtVar); reduced != nil {
			h = NewAlgebraicFunction(reduced, h.Extension)
		}
	}

	// 1e. Quadratic reciprocal rationalization: replace (c/y) with (c/Z)*y when y^2 = Z.
	// This moves simple 1/y factors into the polynomial part so nested radicals can be
	// integrated by the polynomial path instead of residue reduction.
	// Source: Trager/images/Appendix/page_286.png (Appendix A.1, basis {1,y,...,y^{n-1}} and
	// reduction by y^n = f).
	if h != nil && h.Extension != nil && h.Extension.MinimalPoly != nil {
		if reduced, ok := rationalizeQuadraticReciprocal(h.Rep, h.Extension); ok {
			h = NewAlgebraicFunction(reduced, h.Extension)
		}
	}

	// 2. Check whether h is genuinely pole-free, not merely polynomial in the extension
	// generator. A coefficient such as y/Z(x) is polynomial in y after reciprocal
	// rationalization but still has finite places above the zeros of Z. Trager Ch.4 Theorem 4.5
	// leaves those simple-pole remainders for the Ch.5 logarithmic/residue step; sending them to
	// the polynomial RDE first creates unnecessary coefficient swell and can fail to terminate.
	//
	// A remainder with such poles is DIVERTED: the first pass sends it to the logarithmic part, and
	// the router records it in seed so that the pole-diversion retry of integrateWithFieldTracedWhole
	// runs the polynomial route on exactly this remainder (retryDivertedRemainder,
	// Ferratica-l50rt). Everything before this point does not depend on the diversion, so the
	// retry need not repeat it.
	polynomialInExtension := !forceLogPart && isPolynomialInExtension(h)
	diverted := polynomialInExtension && hasFiniteUnramifiedBaseCoefficientPoles(h, field)
	isPoly := polynomialInExtension && !diverted
	if diverted && seed != nil {
		seed.record(f, g, h, basis, D, field)
	}

	if isPoly {
		if res, ok := polynomialRouteOutcome(f, g, h, basis, D, field, tracer); ok {
			return res, nil
		}
	}

	// 2b. Infinite-place reduction (Schultz §4.3, eqs. (4.7)-(4.9), pp.11-13; Ferratica-
	// tyluj). Hermite reduction above removes multiple poles at FINITE places only, and Trager's
	// Ch.4 results (Thm 4.5 / Cor 4.6, printed p.270) assume the integrand has no poles at
	// infinity (the point is moved there first, printed p.265). For degree >= 3 nothing removed
	// multiple poles over x = ∞, so the log part below was built for a differential whose
	// infinite places are not simple poles, and the residues it read there were not residues. On
	// degree 2 the quadratic routes above reduce only a remainder polynomial in x; y/x on
	// y^2 = a+b*x^2+c*x^4 kept its triple poles at infinity, so degree 2 runs the reduction too
	// (Ferratica-umy91).
	// The reduction writes h = D(v) + h' with v integral and h' dx having at most simple poles at
	// every infinite place (verified exactly), and is a no-op when h already has that form. A
	// failed or inconsistent reduction is a DECLINE of this step only: the previous route runs on
	// the unchanged h, and no verdict is drawn from it (infinite_place_reduction.go).
	if reduceOverConstants && !hIsZeroAlgebraic(h) && basis != nil && basis.Extension != nil && basis.Extension.MinimalPoly != nil &&
		basis.Extension.MinimalPoly.Degree() >= 2 {
		red, status, why := reduceInfinitePlacePoles(h, basis, D, field)
		switch status {
		case infinitePlaceReductionApplied:
			g = g.Add(red.Exact)
			h = red.Remainder
			tracer.AddStep("Infinite-place reduction",
				fmt.Sprintf("The Hermite remainder had poles of order > 1 over x = ∞ (Schultz bound N = %d); solved Schultz (4.7)-(4.9) in a basis normal at infinity for an integral v with h - D(v) having at most simple poles there, verified exactly.", red.N),
				fmt.Sprintf("v = %s; h' = %s",
					compactAlgebraicTraceFormula(red.Exact.String()),
					compactAlgebraicTraceFormula(h.String())))
			if hIsZeroAlgebraic(h) {
				return recordVerifiedOverRemainder(&IntegrationResult{RationalPart: g, IsElementary: true}, f, g, h, D, field), nil
			}
		case infinitePlaceReductionNoSolution, infinitePlaceReductionDeclined:
			tracer.AddStep("Infinite-place reduction",
				fmt.Sprintf("Not applied (%s: %s); the remainder is passed on unchanged and no verdict is drawn from this step.", status, why),
				"")
		}
	}

	// 3. Logarithmic Part
	// Integrate h to get logarithmic terms.
	// This step MUST run even if h is a polynomial - polynomial integrands can
	// have log parts when the differential form has residues.
	if !isPoly && basis != nil && basis.Extension != nil && basis.Extension.MinimalPoly != nil && basis.Extension.MinimalPoly.Degree() > 2 {
		if shiftedRes, used := tryIntegrateWithBranchSafeModelShift(h, basis, D, field); used && shiftedRes != nil && shiftedRes.IsElementary {
			rat := g
			if shiftedRes.RationalPart != nil {
				rat = rat.Add(shiftedRes.RationalPart)
			}
			shiftedRes.RationalPart = rat
			return shiftedRes, nil
		}
	}

	// Every elementary outcome below integrates this h on top of gBeforeLogPart. logPartVerified
	// records that the log terms and the exact parts added to g were checked by differentiation
	// against h, so the final result is verified against f once f = D(gBeforeLogPart) + h holds.
	gBeforeLogPart := g
	logPartVerified := false
	var logPartProof proofSink
	logTerms, err := integrateLogPartWithProof(h, basis, D, field, tracer, &logPartProof)
	if err != nil {
		if errors.Is(err, ErrNonElementaryLogPart) {
			reason := "logarithmic reduction proved no elementary logarithmic part"
			var logErr *NonElementaryLogPartError
			if errors.As(err, &logErr) && strings.TrimSpace(logErr.Reason) != "" {
				reason = logErr.Reason
			}
			res := buildNonElementaryResultWithReason(
				g,
				h,
				nil,
				basis,
				D,
				reason,
			)
			attachTypedLogPartProof(res, logErr)
			// The mixed resultant criterion is a statement about h; it is one about the integrand
			// only through f = D(g) + h, which is re-checked exactly before the proof is kept.
			if res.Certificate != nil && res.Certificate.MixedResultantCriterion != nil && !decomposesExactly(f, g, h, D, field) {
				res.Certificate.MixedResultantCriterion = nil
			}
			return res, nil
		}
		// Infinity-residue typed decline (Phase 6E): computeResiduePolynomialAtInfinity is an
		// over-approximation, so before surfacing the decline, attempt the VERIFIED residue-free
		// outcomes. The exact solve proves elementarity directly. The obstruction's exact
		// reconstruction proves only that h has no FINITE pole; it is the obstruction's own
		// infinity-residue check (Schultz Lemma 5.2/5.5 removal of the residues at ∞, exact
		// Laurent residues of h itself) that proves h second kind, and it DECLINES whenever h
		// has a nonzero residue over ∞ — the case the Pell/torsion routes below decide. Before
		// Ferratica-zoqh1 the reconstruction was taken as a residue proof, and elementary
		// integrands such as (3x⁴+4x)/√(x⁴+2x) (= x·y + log(x³+1+x·y)/3) were certified
		// non-elementary here.
		if errors.Is(err, ErrInfinityResidueLogPartUnsupported) {
			if res, ok := tryResidueFreeVerifiedOutcomes(f, g, h, basis, D, field); ok {
				return recordVerifiedOverRemainder(res, f, g, h, D, field), nil
			}
			// Phase 6F: Abel's Pell construction realizes the infinity-divisor log part when the
			// divisor [∞₊−∞₋] is torsion (Trager's thesis example resolves here natively).
			if res, ok := tryInfinityPellLogOutcome(g, h, basis, D); ok {
				return recordVerifiedOverRemainder(res, f, g, h, D, field), nil
			}
			// Phase 6G: certified NON-torsion of [∞₊−∞₋] (incompatible good-reduction orders)
			// plus exact nonzero infinity residues prove non-elementarity (Davenport's variant).
			if cert, ok := certifyInfinityDivisorNonTorsion(h, basis, D); ok && cert != nil {
				res := buildNonElementaryResultWithReason(
					g, h, nil, basis, D,
					fmt.Sprintf("certified non-elementary (infinity divisor non-torsion): %s", cert.Description))
				if res.Certificate != nil {
					res.Certificate.InfinityNonTorsion = cert
				}
				return res, nil
			}
			// Bead qjoq: the same infinity-divisor decision over K = Q(params) for a radicand
			// with SYMBOLIC coefficients (Phases 6F/6G only read rational coefficients). Every
			// precondition is re-certified exactly and every elementary answer is verified by
			// differentiation before it is returned; anything undecided continues below.
			if res, ok := tryHyperellipticInfinityTorsionOutcome(g, h, basis, D, field, tracer); ok && res != nil {
				return recordVerifiedOverRemainder(res, f, g, h, D, field), nil
			}
			// Trager Ch.4 §4.2 (printed p.265): move a regular finite point a0 to infinity by
			// x = a0 + 1/s, integrate the transformed differential in s (where poles that were
			// at infinity are now finite, so Hermite reduction removes them there), and map the
			// result back. Only accepted when the mapped answer is re-verified EXACTLY in the
			// original field (Thm 4.5 / Cor 4.6, printed p.270).
			if res, ok := tryIntegrateByPointAtInfinityShift(h, D, field); ok {
				res.RationalPart = g.Add(res.RationalPart)
				tracer.AddStep("Point at infinity moved",
					"The remainder has poles of order > 1 over x = ∞, so (Trager §4.2) a regular point was moved to infinity by x = a + 1/s, integrated there and mapped back; the result is verified exactly in the original field.",
					"")
				return recordVerifiedOverRemainder(res, f, g, h, D, field), nil
			}
			return nil, fmt.Errorf("IntegrateLogPart failed: %w", err)
		}
		var egUnsupported *ElementaryGeneratorUnsupportedError
		if errors.As(err, &egUnsupported) && len(egUnsupported.CandidateTerms) > 0 &&
			basis != nil && basis.Extension != nil && basis.Extension.MinimalPoly != nil &&
			basis.Extension.MinimalPoly.Degree() >= 3 {
			// The lattice pipeline constructed certificate-backed residue-correct terms whose
			// dlog sum differs from h; if the difference is an EXACT differential, complete
			// h = D(G) + Σ dlog(terms) and return the full elementary result.
			if G, ok := completeLogPartWithExactRemainder(h, egUnsupported.CandidateTerms, basis, D, field); ok {
				return recordVerifiedOverRemainder(&IntegrationResult{
					RationalPart: g.Add(G),
					LogTerms:     egUnsupported.CandidateTerms,
					IsElementary: true,
				}, f, g, h, D, field), nil
			}
			// Phase 6A: the terms are residue-certified, so ω = h − Σ dlog(terms) has zero finite
			// residues, and h is elementary ⟺ ω exact once ω is also residue-free over ∞. The
			// obstruction PROVES that itself (Ferratica-zoqh1: on the cubic models it
			// supports, gcd(3, deg M) = 1 leaves one place over ∞, whose residue vanishes by the
			// residue theorem) and then a nonzero class PROVES non-elementarity (Schultz
			// Lemma 5.3/5.5).
			if omega, okRem := logPartRemainderAfterTerms(h, egUnsupported.CandidateTerms, basis, D, field); okRem {
				if obstruction, okObs, oerr := CertifyFirstSecondKindObstruction(omega, basis, D); oerr == nil && okObs && obstruction != nil {
					res := buildNonElementaryResultWithReason(
						g, h, egUnsupported.CandidateTerms, basis, D,
						fmt.Sprintf("certified non-elementary (first/second-kind obstruction): %s", obstruction.Description))
					if res.Certificate != nil {
						res.Certificate.FirstSecondKindObstruction = obstruction
						if classification, okC := buildAbelianIntegralClassification(obstruction, basis); okC {
							res.Certificate.AbelianClassification = classification
						}
					}
					return res, nil
				}
				// Ferratica-c557b: when the remainder is instead HOLOMORPHIC at every
				// place (and nonzero), Liouville + Trager Lemma 4.4 prove the integral
				// non-elementary whatever the candidate terms are. This covers curves whose
				// holomorphic basis the obstruction above does not know (y^3 = cubic with
				// gcd(n, d) = 3). Every check is exact; any decline continues below.
				holo, okHolo, herr := CertifyHolomorphicRemainder(omega, basis, D, field)
				if herr == nil && okHolo && holo != nil {
					res := buildNonElementaryResultWithReason(
						g, h, egUnsupported.CandidateTerms, basis, D,
						"certified_non_elementary_holomorphic_remainder: certified non-elementary (holomorphic remainder): "+holo.Description)
					if res.Certificate != nil {
						res.Certificate.HolomorphicRemainder = holo
					}
					return res, nil
				}
			}
		}
		return nil, fmt.Errorf("IntegrateLogPart failed: %w", err)
	}

	// Exact derivative verification gate (plan R3.2/R1.4). For quadratic extensions a
	// PARTIAL log part is legitimate (subtractLogDerivatives below completes the algebraic
	// remainder). For degree >= 3 the returned terms must either integrate h exactly, or
	// differ from it by an EXACT remainder that completeLogPartWithExactRemainder solves
	// (h = D(G) + Σ dlog(terms), G re-verified). Otherwise a verified MISMATCH means the
	// construction is unsound or genuinely incomplete (e.g. a first/second-kind component)
	// — decline honestly (an integration failure, NOT a non-elementary verdict). An UNABLE
	// outcome keeps the previous behavior, so this gate only ratchets soundness upward.
	if len(logTerms) > 0 && basis != nil && basis.Extension != nil &&
		basis.Extension.MinimalPoly != nil && basis.Extension.MinimalPoly.Degree() >= 3 {
		// A route that already discharged THIS obligation hands back a capability owning the
		// exact target and the exact differentiated terms. Re-running the identical
		// deterministic proof on identical inputs cannot establish anything the completed one
		// did not, so accept it. Every result without such a capability — which is every other
		// log-part route — runs the gate below exactly as before.
		alreadyProven := logPartProof.get().covers(h, logTerms)
		if alreadyProven {
			mrlDebugf("routing gate: exact derivative proof already completed for these terms; not recomputing")
		}
		verified, mismatch, verr := verifyLogPartDerivativeUnlessProven(alreadyProven, h, logTerms, basis, D, field)
		logPartVerified = verr == nil && verified
		if verr == nil && mismatch {
			// Completion attempt: residue-correct terms whose dlog sum differs from h by an
			// EXACT differential give h = D(G) + Σ dlog(terms). RischDEAlgebraic decides
			// exactness constructively (non-exact first/second-kind remainders decline), and
			// the returned G is re-verified by differentiation before acceptance.
			if G, ok := completeLogPartWithExactRemainder(h, logTerms, basis, D, field); ok {
				g = g.Add(G)
				logPartVerified = true
			} else if rebuilt, ok := rebuildMultiOrbitLogPart(h, basis, D, field); ok && len(rebuilt) > 0 {
				// The per-orbit gcd constructions emitted arguments with spurious divisor
				// support (e.g. div(y+3z) picking up the x²−x−1 points for
				// ∫((x−1)²(x+1))^(1/3)/x² dx); the K-machinery reassembly is exactly
				// verified against h before acceptance, so using it here is sound.
				logTerms = rebuilt
				logPartVerified = true
			} else if completed, ok := completeLogPartWithUnitAtInfinity(h, logTerms, basis, D, field); ok {
				// The terms reproduce the finite residues but were balanced at infinity by a
				// multiple of one infinite place instead of by the residues there (Trager Ch.5
				// §5.3, printed p.278: the divisor runs over ALL places). The remainder is then the
				// logarithmic derivative of a unit, whose divisor is read off the exact rational
				// residues at the places over x = ∞; the completed sum is verified exactly
				// (infinity_unit_completion.go, Ferratica-tyluj).
				tracer.AddStep("Unit at infinity",
					"The finite-residue log terms were completed by the logarithm of a unit whose divisor carries the residues at the places over x = ∞; the sum was verified exactly.",
					"")
				logTerms = completed
				logPartVerified = true
			} else if completed, _, ok := kCompleteOrbitCandidateAtInfinity(h, logTerms, freshInfinityRootSumVar(basis.Extension), basis, D, field); ok {
				// y^3 = cubic: the same completion with the closed-form infinity lines, which also
				// covers residues at infinity that are not rational (k_divisor_sum_order.go).
				logTerms = completed
				logPartVerified = true
			} else if pe, okPF := pureFibreProofForRemainder(h, basis, D, field); okPF {
				// The candidate failed and nothing completed it, but h is a pure G(x)·y^e whose
				// residue divisor class is PROVED nonzero by the cyclic automorphism and a certified
				// non-torsion fibre class (residue_fibre_proof.go): no log part exists to find.
				res := buildNonElementaryResultWithReason(g, h, nil, basis, D, pe.Reason)
				attachTypedLogPartProof(res, pe)
				return res, nil
			} else {
				// A typed DECLINE (ErrLogPartVerificationFailed), never a verdict: the candidate
				// failed its exact check and no completion reproduced h. Callers outside this
				// package treat it as "not handled" and continue with their other routes.
				return nil, &LogPartVerificationError{Reason: "constructed logarithmic part failed exact derivative verification (sum of log derivatives != reduced remainder); declining instead of returning an unsound result"}
			}
		}
	}

	// If h is non-zero but IntegrateLogPart returned no log terms,
	// this indicates a non-elementary integral (e.g., elliptic integrals).
	// The Rothstein-Trager algorithm only produces log terms when the integral
	// is elementary with logarithmic antiderivatives.
	hIsZero := h == nil || h.Rep == nil || h.Rep.IsZero()
	if len(logTerms) == 0 && !hIsZero {
		// The residue polynomial had no nonzero roots, so h should be residue-free and
		// (Liouville) elementary ⟺ exact. Try the constructive exact solve, then the certified
		// first/second-kind obstruction (Phase 6B/6D): pure first/second-kind integrands like
		// ∫dx/(x²+2)^(1/3) and ∫dx/√(x³+1) — Chebyshev-non-elementary binomial differentials —
		// get a PROVED verdict instead of a descriptive decline. Both attempts are verified, and
		// the obstruction re-proves h residue-free at every place over ∞ itself rather than
		// trusting this branch's residue-polynomial reading (Ferratica-zoqh1); declines
		// keep the previous descriptive result.
		if res, ok := tryResidueFreeVerifiedOutcomes(f, g, h, basis, D, field); ok {
			return recordVerifiedOverRemainder(res, f, g, h, D, field), nil
		}
		// h is non-zero but we couldn't find log terms - likely non-elementary
		return buildNonElementaryResultWithReason(
			g,
			h,
			nil,
			basis,
			D,
			"no logarithmic terms found for non-zero reduced remainder",
		), nil
	}

	// 3b. Remove logarithmic derivatives and integrate the remaining exact part.
	// This handles cases where h has simple poles but still contributes an algebraic
	// part beyond the logarithmic terms (e.g., sqrt(1-x^2)/x).
	completedAtInfinity := false
	completedByPellBlock := false
	if len(logTerms) > 0 && basis != nil && basis.Extension != nil && basis.Extension.MinimalPoly != nil {
		if basis.Extension.MinimalPoly.Degree() == 2 {
			completed := false
			if !quadraticLogTermsNeedTraceCompletion(logTerms) {
				// Rational-residue quadratic terms already live in the curve field.
				// Preserve the direct subtraction path: it supports legacy arcsin/log
				// representations and produces their established clean forms. If the
				// direct RDE cannot close the remainder, the exact trace route below
				// remains a complete fallback for representable terms.
				exactPart, legacyOK, legacyVerified, err := completeQuadraticRationalLogPart(h, logTerms, basis, D, field)
				if err != nil {
					return nil, err
				}
				if legacyOK {
					g = g.Add(exactPart)
					completed = true
					logPartVerified = legacyVerified
				}
			}

			if !completed && !logTermsCarryVerifyAs(logTerms) && logPartProof.get().covers(h, logTerms) {
				// The route that built these terms already proved sum dlog(terms) = h exactly, in
				// the field, for this very h and these very terms (the verifiedLogPart capability
				// is identity-based). The remainder completeLogPartWithExactRemainder would form,
				// h - sum dlog(terms), is therefore zero and its answer is the zero rational part.
				// Differentiating every term a second time proves nothing new; on
				// x/((10+x^3+6*sqrt(3))*sqrt(1+x^3)) it was a quarter of the run (14 RootSum
				// terms, each an 8x8 solve over Q(sqrt(3))(x)).
				//
				// ONLY for terms without a VerifyAs list. The proof differentiates a term's VerifyAs
				// representation when it has one (logTermDerivativeViaCtx) and never the term's own
				// printed argument, whereas the completion below differentiates the printed term
				// (logTermDerivative). For such a term the second pass checks a different object, so
				// it is not a repeat and is kept (the emitters that attach VerifyAs run under
				// BL_REDUCED_GENERATOR).
				mrlDebugf("quadratic trace completion: exact derivative proof already completed for these terms; remainder is zero")
				verifiedLogPartReuses.Add(1)
				completed = true
				logPartVerified = true
			}

			if !completed {
				// RootSum terms and rational terms not closed by the direct RDE are
				// reconstructed by the exact residue-field trace and re-verified.
				if exactPart, ok := completeLogPartWithExactRemainder(h, logTerms, basis, D, field); ok {
					g = g.Add(exactPart)
					completed = true
					logPartVerified = true
				}
			}

			if !completed {
				// Some place decompositions become principal only after combining
				// residue divisors. The combined term still passes the same exact
				// trace/RDE/differentiation certificate before acceptance.
				if combined, ok, combErr := combineResidueLogTerm(h, logTerms, basis, D); combErr == nil && ok {
					altLogs := []LogTerm{combined}
					if exactPart, exactOK := completeLogPartWithExactRemainder(h, altLogs, basis, D, field); exactOK {
						g = g.Add(exactPart)
						logTerms = altLogs
						completed = true
						logPartVerified = true
					}
				}
			}
			if !completed {
				// The finite terms can be right while the residues at the places over x = ∞ are
				// still missing: on a conic they are the log block of the remainder's residues
				// there, and the completed sum is verified exactly (Ferratica-oc2bi).
				if all, exactPart, okInf := completeQuadraticLogPartAtInfinity(h, logTerms, basis, D, field); okInf {
					tracer.AddStep("Residues at infinity",
						"The finite-residue log terms were completed by the logarithm whose divisor carries the residues at the two places over x = ∞ of the conic; the sum was verified exactly.",
						"")
					g = g.Add(exactPart)
					logTerms = all
					completed = true
					completedAtInfinity = true
					logPartVerified = true
				}
			}
			if !completed {
				// The same completion on a curve of genus >= 1, y^2 = M with deg M even >= 4: the
				// infinity block is the logarithm of the Pell unit whose divisor is N*(Q(-z) - Q(z)),
				// N the order of that class (hyperelliptic_infinity_pell_block.go,
				// Ferratica-umy91). The completed sum is verified exactly.
				if all, exactPart, okInf := completeHyperellipticLogPartAtInfinity(h, logTerms, basis, D, field); okInf {
					tracer.AddStep("Residues at infinity",
						"The finite-residue log terms were completed by the logarithm of the Pell unit whose divisor carries the residues at the two places over x = ∞ (Trager Ch.5 p.278, Ch.6 §6.1-6.3); the sum was verified exactly.",
						"")
					g = g.Add(exactPart)
					logTerms = all
					completed = true
					completedByPellBlock = true
					logPartVerified = true
				}
			}
			if !completed {
				// Branch-blind arguments over a nonlinear pole prime can collapse the two
				// conjugate ±c residues onto the SAME x-only argument, cancelling to a net
				// zero log part (Hearn #13, Ferratica-34en: residues ±5/2 over
				// 2x²−1 emitted ±(5/2)·log(c·(2x²−1)) — the true term is the y-dependent
				// atanh). Rebuild the log part through the certified K machinery (the
				// divisor-sum construction realizes branch-aware blocks over nonlinear
				// primes) and retry the exact completion; bounded and memoized, so
				// genuinely non-elementary declines pay one attempt per unique remainder.
				if rebuilt, okR := rebuildMultiOrbitLogPart(h, basis, D, field); okR && len(rebuilt) > 0 {
					if exactPart, exactOK := completeLogPartWithExactRemainder(h, rebuilt, basis, D, field); exactOK {
						g = g.Add(exactPart)
						logTerms = rebuilt
						completed = true
						logPartVerified = true
					}
				}
			}
			// One computation serves both blocks below: over Q(params) it is the expensive step.
			var torsionCert *QuadraticTorsionLogPartCertificate
			var torsionWhy string
			if !completed {
				// The certified route for TORSION residue divisors: rebuild the log part from exact
				// generators of l·(D_z − ι(D_z)) and prove the remainder holomorphic and nonzero (or a
				// nonzero first/second-kind class). An uncertified remainder declines into the
				// undecided result below (quadratic_torsion_log_part.go). An EXACTLY ZERO remainder is
				// the elementary case: the torsion terms ARE the log part, and the same exact
				// completion as for every other log part verifies and emits them. Before batch 09 that
				// case fell through as a decline, so (1-x)/((2+x)*sqrt(-1+x^3)) (residue divisor of
				// order 3 on y^2 = x^3 - 1, RUBI 1.3.2) read undecided with its log part in hand.
				var torsionTerms []LogTerm
				torsionCert, torsionTerms, torsionWhy = certifyQuadraticTorsionLogPartRemainder(h, basis, D, field)
				if torsionCert == nil && len(torsionTerms) > 0 {
					if exactPart, exactOK := completeLogPartWithExactRemainder(h, torsionTerms, basis, D, field); exactOK {
						tracer.AddStep("Torsion log part",
							"Each residue divisor D_z - iota(D_z) is torsion; the log part was rebuilt from exact generators of its order (Trager Ch.5 p.278, Ch.6 Cor 6.5) and the remainder verified exactly zero.",
							"")
						g = g.Add(exactPart)
						logTerms = torsionTerms
						completed = true
						logPartVerified = true
					} else if all, exactPart, okInf := completeHyperellipticLogPartAtInfinity(h, torsionTerms, basis, D, field); okInf {
						// The torsion terms carry the finite residues exactly (their divisors have no
						// support at infinity), so what they leave is the residues at the two places
						// over x = ∞: the Pell block closes them (Ferratica-umy91).
						tracer.AddStep("Torsion log part",
							"Each finite residue divisor D_z - iota(D_z) is torsion; the log part was rebuilt from exact generators of its order (Trager Ch.5 p.278, Ch.6 Cor 6.5), completed at the two places over x = ∞ by the logarithm of the Pell unit (Trager Ch.6 §6.1-6.3), and the remainder verified exactly zero.",
							"")
						g = g.Add(exactPart)
						logTerms = all
						completed = true
						completedByPellBlock = true
						logPartVerified = true
					} else {
						mrlDebugf("quadratic torsion log part complete but the exact completion declined")
					}
				}
			}
			if !completed {
				cert, why := torsionCert, torsionWhy
				if cert != nil {
					// No log terms on the result: an outcome carrying integrated structure is
					// classified partial_residual, not proved_non_elementary. The torsion log part
					// stays on the certificate (cert.LogPart), as at the other certificate sites.
					res := buildNonElementaryResultWithReason(
						g, h, nil, basis, D,
						"certified_non_elementary_quadratic_torsion_log_part: certified non-elementary (torsion log part, uncancellable remainder): "+cert.Description)
					if res.Certificate != nil {
						res.Certificate.QuadraticTorsionLogPart = cert
					}
					return res, nil
				}
				mrlDebugf("quadratic torsion log part declined: %s", why)
				// A DECLINE, not a verdict. The remainder h − Σ c·dlog(v) not closing proves
				// non-elementarity only if (1) the subtracted terms carry the full residue divisor,
				// i.e. each v generates a multiple of Trager's divisor D_i for a Q-basis of ALL the
				// residues (printed pp.273-274, construction p.278) — then any elementary
				// representation differs from them by a residue-free logarithmic part, which is zero
				// (p.273), and h − Σ c·dlog(v) would be exact — and (2) its non-exactness is PROVED,
				// not merely unfound. Neither holds here: logTerms is whatever IntegrateLogPart
				// assembled (for x/((x+1)·√(1+x⁴)) it was the branch-blind orbit argument y + 2z,
				// which fails the exact derivative check; that row is now proved by the torsion route
				// above), and the completions above are searches that decline.
				// So the result carries a descriptive reason and no typed certificate, and the
				// polynomial layer reports it as undecided (provesNonElementary) -- unless h is a pure
				// G(x)·y on y² = M whose residue divisor class is PROVED nonzero by the hyperelliptic
				// involution and a certified non-torsion fibre class (residue_fibre_proof.go), which
				// needs none of the subtracted terms.
				if pe, okPF := pureFibreProofForRemainder(h, basis, D, field); okPF {
					res := buildNonElementaryResultWithReason(g, h, nil, basis, D, pe.Reason)
					attachTypedLogPartProof(res, pe)
					return res, nil
				}
				return buildNonElementaryResultWithReason(
					g, h, logTerms, basis, D,
					"undecided: the remainder after logarithmic derivative subtraction was not shown exact in the algebraic field (the subtracted log terms are not certified to carry the residue divisor, so this is not a non-elementarity proof)",
				), nil
			}
		}
	}

	res := &IntegrationResult{
		RationalPart:         g,
		LogTerms:             logTerms,
		IsElementary:         true,
		completedAtInfinity:  completedAtInfinity,
		completedByPellBlock: completedByPellBlock,
	}
	// With no log terms h is zero here (a nonzero h without them returned above), so g alone must
	// differentiate to f.
	if logPartVerified || len(logTerms) == 0 {
		recordVerifiedOverRemainder(res, f, gBeforeLogPart, h, D, field)
	}
	return res, nil
}

// mapLogTermToScaledGenerator rewrites a log term computed with the generator y_new of a
// rescaled model (y_new = invScale·y_old) into the original model. Every function-field element
// the term carries changes representation: Argument, and AlgArgument, which is also an element's
// Rep (a polynomial in the extension variable whose coefficients may carry the RootSum
// parameter; see algebraicLogTermDerivative). Rescaling only Argument, as the normalised branch
// used to, printed RootSum terms in the WRONG generator: the answer for
// ∫(3+2/x)^3/(2+5/x^2)^(5/2) dx was rejected by the branch-safe numeric check at every sample.
// VerifyAs terms describe the same function and are mapped the same way.
func mapLogTermToScaledGenerator(lt LogTerm, extOld *AlgebraicExtension, invScale *polynomial.RationalFunc) LogTerm {
	out := lt
	yVar := extOld.ExtVar
	if lt.Argument != nil && lt.Argument.Rep != nil {
		out.Argument = NewAlgebraicFunction(scalePolyVar(lt.Argument.Rep, invScale), extOld)
	}
	if lt.AlgArgument != nil {
		if lt.AlgArgument.Var == yVar || lt.AlgArgument.Head == nil {
			out.AlgArgument = scalePolyVar(lt.AlgArgument, invScale)
		} else {
			// A polynomial in another variable whose coefficients carry y: substitute
			// y_new = invScale·y in each coefficient (a field isomorphism, so exact).
			yImage := invScale.Mul(polynomial.NewRationalFunc(polynomial.NewPolyVar(yVar), polynomial.NewPolyConst(big.NewRat(1, 1))))
			subs := map[string]*polynomial.RationalFunc{yVar: yImage}
			mapped := polynomial.NewPolyOverFieldZero()
			okAll := true
			if lt.AlgArgument.Const != nil && !lt.AlgArgument.Const.IsZero() {
				if c, err := substituteRationalWithMap(lt.AlgArgument.Const, subs); err == nil {
					mapped = mapped.Add(polynomial.NewPolyOverFieldConst(c))
				} else {
					okAll = false
				}
			}
			for t := lt.AlgArgument.Head; t != nil && okAll; t = t.Next {
				if c, err := substituteRationalWithMap(t.Coeff, subs); err == nil {
					mapped = mapped.Add(polynomial.NewPolyOverFieldMonomial(lt.AlgArgument.Var, c, t.Exp))
				} else {
					okAll = false
				}
			}
			if okAll {
				out.AlgArgument = mapped
			}
		}
	}
	if len(lt.VerifyAs) > 0 {
		out.VerifyAs = make([]LogTerm, len(lt.VerifyAs))
		for i, v := range lt.VerifyAs {
			out.VerifyAs[i] = mapLogTermToScaledGenerator(v, extOld, invScale)
		}
	}
	return out
}

// quadraticLogTermsNeedTraceCompletion distinguishes algebraic-residue RootSum
// terms from ordinary rational-residue logarithms. Only the former require the
// residue-field trace machinery in logTermDerivative.
func quadraticLogTermsNeedTraceCompletion(terms []LogTerm) bool {
	for _, term := range terms {
		if term.CoeffPoly != nil || term.IsAlgebraic() {
			return true
		}
	}
	return false
}

// completeQuadraticRationalLogPart performs the classical in-field subtraction
// for rational-residue logarithms and solves the remaining exact differential.
// The returned primitive is differentiated back before it is accepted. Terms
// unsupported by the legacy representation preserve its established behavior;
// algebraic-residue terms are filtered by the caller and use trace completion.
//
// verified reports that h = D(exactPart) + Σ d(terms) was checked exactly with each term's own
// derivative (Ferratica-ua9ub). The pass-through for unsupported terms checks nothing, and
// subtractLogDerivatives differentiates every term with an argument as c·log(v), which is not the
// derivative of an IsArctan term (tryConstructArcsinhLog emits them). In both cases the outcome is
// unchanged and verified comes from verifyIntegrationResultExactly instead, which differentiates
// arctan terms as such and arcsin terms where their branch is decided. These terms carry no
// RootSum (the caller sends those to the trace completion), so that check is cheap.
func completeQuadraticRationalLogPart(
	h *AlgebraicFunction,
	terms []LogTerm,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (exactPart *AlgebraicFunction, ok bool, verified bool, err error) {
	remainder, supported, err := subtractLogDerivatives(h, terms, D)
	if err != nil {
		return nil, false, false, fmt.Errorf("failed to subtract log derivatives: %w", err)
	}
	// subtractLogDerivatives returns a zero h unchanged without differentiating any term, so its
	// zero remainder proves nothing about nonempty terms.
	checkedAsLogs := len(terms) == 0 || (h != nil && h.Rep != nil && !h.Rep.IsZero())
	for _, term := range terms {
		if term.IsArctan || term.IsArcsin || term.IsAlgebraic() {
			checkedAsLogs = false
		}
	}
	zero := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), basis.Extension)
	accept := func(exactPart *AlgebraicFunction) (*AlgebraicFunction, bool, bool, error) {
		if checkedAsLogs {
			return exactPart, true, true, nil
		}
		candidate := &IntegrationResult{RationalPart: exactPart, LogTerms: terms, IsElementary: true}
		return exactPart, true, verifyIntegrationResultExactly(h, candidate, basis, D, field), nil
	}
	if !supported {
		checkedAsLogs = false
		return accept(zero)
	}
	if remainder == nil || remainder.Rep == nil {
		return nil, false, false, nil
	}
	zeroRem := remainder.Rep.IsZero()
	if !zeroRem && field != nil {
		zeroRem = polyOverFieldZeroInField(remainder.Rep, field)
	}
	if zeroRem {
		return accept(zero)
	}

	deRes, solveErr := polynomial.RischDEAlgebraic(
		polynomial.NewPolyOverFieldZero(), remainder.Rep,
		basis.Extension.MinimalPoly, basis.Extension.ExtVar, D, field,
	)
	if solveErr != nil || deRes == nil || !deRes.HasSolution || deRes.Y == nil {
		return nil, false, false, nil
	}
	exactPart = NewAlgebraicFunction(deRes.Y, basis.Extension)
	dExact, derr := exactPart.Deriv(D)
	if derr != nil {
		return nil, false, false, nil
	}
	minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
	if !algebraicFunctionIsZero(dExact.Add(remainder.Scale(minusOne))) {
		return nil, false, false, nil
	}
	return accept(exactPart)
}

// polynomialRouteOutcome runs the polynomial route (step 2 of integrateWithInfinityModel) on the
// Hermite remainder h of f = D(g) + h. It returns the result for f and true when the route's
// candidate differentiates back to h exactly; otherwise it returns nil and false, and h goes on to
// the logarithmic part unchanged. The pole-diversion retry runs the same step on the remainder the
// first pass diverted (retryDivertedRemainder).
func polynomialRouteOutcome(f, g, h *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField, tracer polynomial.Tracer) (*IntegrationResult, bool) {
	polyInt, err := integratePolynomialInExtensionWithField(h, D, field)
	// The step takes the candidates it always took: a nonzero rational part, or log terms.
	// A candidate made only of arctan terms (the half-angle form -2*arctan((y-1)/x) of
	// arcsin(x)) still continues to the logarithmic part, which writes it as arcsin.
	taken := err == nil && polyInt != nil && polyInt.IsElementary &&
		((polyInt.RationalPart != nil && polyInt.RationalPart.Rep != nil && !polyInt.RationalPart.Rep.IsZero()) ||
			len(polyInt.LogTerms) > 0)
	if taken {
		// Verification is part of acceptance: the candidate is returned only once it
		// differentiates back to h exactly, log and arctan terms included. Results with logs
		// used to be trusted unchecked, which let a wrong log argument and a partial
		// remainder through as elementary (Ferratica-hryqo). A failed or unsupported
		// check is a decline of this step: h continues to the logarithmic part unchanged.
		//
		// A check that cannot finish is unsupported too (Ferratica-pm4fb). The genus-0
		// fallback inside this step (integrateViaRationalParameterizationInField) residue-reduces
		// the whole t-line integrand at once, so the residues of different poles share ONE
		// squarefree residue polynomial: on (1-a^2*x^2)^(3/2)/((1-a*x)^2*(c+d*x)) it is the quartic
		// [-d^4(ac+d)z^2 + (d-ac)^3]*[d^4 z^2 + (ac-2d)^2] over K = Q(a,c,d), and differentiating
		// a RootSum over it takes the compositum Bareiss solve over K(x,z), which allocated
		// 310 GB in 4 minutes without finishing. The CLAUDE.md §7 override of
		// parametricRootSumVerifiable (Ferratica-xxwqk) declines such terms everywhere
		// else a parametric conic answer is checked; applied here, the integrand reaches the
		// genus-0 completion (tryParametricConicCompletion), which splits the residues per pole
		// into quadratic residue fields that quadraticRootSumLogDerivative differentiates in
		// closed form. The guard is scoped to the integrands that completion serves
		// (isParametricConicIntegrand: symbolic parameters, no algebraic constants), so every
		// other candidate is checked exactly as before. The correct version verifies these
		// RootSums at bounded cost over K and drops the guard (Ferratica-xpvm3).
		checkable := !isParametricConicIntegrand(h, basis, D, field) ||
			logTermsVerifiableAtBoundedCost(polyInt.LogTerms)
		if checkable && verifyIntegrationResultExactly(h, polyInt, basis, D, field) {
			return recordVerifiedOverRemainder(&IntegrationResult{
				RationalPart: g.Add(polyInt.RationalPart),
				LogTerms:     polyInt.LogTerms,
				ArctanTerms:  polyInt.ArctanTerms,
				IsElementary: true,
			}, f, g, h, D, field), true
		}
		tracer.AddStep("Polynomial part",
			"The polynomial-route candidate did not differentiate back to the integrand exactly (or could not be checked); it is discarded and no verdict is drawn from this step.",
			"")
	}
	return nil, false
}

// isPolynomialInExtension checks if f is a polynomial in y over k(x)
// (i.e., has no poles - all coefficients have denominator 1).
// isPolynomialInExtension checks if an AlgebraicFunction is a polynomial in the extension
// variable (i.e. denominators of coefficients are free of the extension variable).
func isPolynomialInExtension(f *AlgebraicFunction) bool {
	if f == nil || f.Rep == nil {
		return true
	}

	// By representation, AlgebraicFunction.Rep is a polynomial in the extension
	// variable. Coefficients may be rational functions in the base field; that
	// does not make the function non-polynomial in the extension.
	extVar := ""
	if f.Extension != nil {
		extVar = f.Extension.ExtVar
	}
	if extVar == "" {
		return true
	}

	coeffInBase := func(r *polynomial.RationalFunc) bool {
		if r == nil {
			return true
		}
		n := polyMVContainsVar(r.Num, extVar)
		if n {
			return false
		}
		d := polyMVContainsVar(r.Den, extVar)
		if d {
			return false
		}
		return !d
	}

	if !coeffInBase(f.Rep.Const) {
		return false
	}
	for t := f.Rep.Head; t != nil; t = t.Next {
		if !coeffInBase(t.Coeff) {
			return false
		}
	}
	return true
}

// hasFiniteUnramifiedBaseCoefficientPoles reports whether some coefficient of f, viewed in the
// power basis of the extension generator, has denominator support away from the ramification
// locus of the x-map. A denominator supported entirely on the minimal polynomial's discriminant
// can be a coordinate artifact of the derivation d/dx: for example, differentiating an integral
// element introduces the inverse of F_y even though the differential itself remains regular.
// Such a term must retain the polynomial/RDE route. Any denominator factor left after repeatedly
// removing gcds with the discriminant represents unramified finite-place support and sends the
// Hermite-reduced remainder directly to Trager's logarithmic reduction.
func hasFiniteUnramifiedBaseCoefficientPoles(
	f *AlgebraicFunction,
	field *polynomial.DifferentialField,
) bool {
	if f == nil || f.Rep == nil || f.Extension == nil || f.Extension.BaseVar == "" {
		return false
	}
	baseVar := f.Extension.BaseVar
	// The support test below classifies the differential h dx in a normalized base coordinate.
	// In a mixed tower based on t=exp(x), log(x), tan(x), ... one must also include the divisor of
	// dt/dx. Until that full relative valuation is represented, preserve the established exact
	// polynomial/RDE route instead of applying an x-coordinate pole shortcut to t.
	if field != nil && field.DerivOp != nil {
		dBase := field.DerivOp.VarDeriv[baseVar]
		if dBase == nil || !dBase.IsOne() {
			return false
		}
	}
	disc, err := polynomial.ComputeDiscriminant(f.Extension.MinimalPoly)
	if err != nil || disc == nil || disc.Num == nil || disc.Num.IsZero() {
		return hasFiniteBaseCoefficientDenominator(f)
	}
	discPoly := polynomial.PolyMVToPolyOverField(disc.Num, baseVar)
	if discPoly == nil || discPoly.IsZero() || discPoly.Degree() <= 0 {
		return hasFiniteBaseCoefficientDenominator(f)
	}

	algebraicConstants := field != nil && field.HasAlgebraicConstants()
	ops := newFieldPolyOps(field)
	gcd, divide := ops.gcd, ops.divide
	hasUnramifiedSupport := func(r *polynomial.RationalFunc) bool {
		if r == nil || r.Den == nil || !polyMVContainsVar(r.Den, baseVar) {
			return false
		}
		// A parameter specialisation can PROVE unramified support without a gcd over the
		// rational-function field; it never proves its absence, which stays with the exact
		// strip below (pole_support_specialization.go, Ferratica-2bt70).
		if !algebraicConstants && specializationProvesUnramifiedSupport(r.Den, disc.Num, baseVar) {
			return true
		}
		remaining := polynomial.PolyMVToPolyOverField(r.Den, baseVar)
		if remaining == nil || remaining.IsZero() {
			return true
		}
		// An undecided strip (a failed gcd or an inexact division) keeps the established
		// reading: the denominator is treated as carrying unramified support.
		rest, ok := stripDiscriminantSupport(remaining, discPoly, gcd, divide)
		return !ok || rest.Degree() > 0
	}
	if hasUnramifiedSupport(f.Rep.Const) {
		return true
	}
	for term := f.Rep.Head; term != nil; term = term.Next {
		if hasUnramifiedSupport(term.Coeff) {
			return true
		}
	}
	return false
}

func hasFiniteBaseCoefficientDenominator(f *AlgebraicFunction) bool {
	if f == nil || f.Rep == nil || f.Extension == nil || f.Extension.BaseVar == "" {
		return false
	}
	baseVar := f.Extension.BaseVar
	hasDenominator := func(r *polynomial.RationalFunc) bool {
		return r != nil && r.Den != nil && polyMVContainsVar(r.Den, baseVar)
	}
	if hasDenominator(f.Rep.Const) {
		return true
	}
	for term := f.Rep.Head; term != nil; term = term.Next {
		if hasDenominator(term.Coeff) {
			return true
		}
	}
	return false
}

func rationalizeQuadraticReciprocal(p *polynomial.PolyOverField, ext *AlgebraicExtension) (*polynomial.PolyOverField, bool) {
	if p == nil || p.IsZero() || ext == nil || ext.MinimalPoly == nil {
		return p, false
	}
	if ext.MinimalPoly.Degree() != 2 || ext.MinimalPoly.Const == nil {
		return p, false
	}
	yVar := ext.ExtVar
	if yVar == "" {
		return p, false
	}
	z := ext.MinimalPoly.Const.Neg() // y^2 = Z
	if z == nil || z.IsZero() {
		return p, false
	}

	out := polynomial.NewPolyOverFieldZero()
	varName := p.Var
	if varName == "" {
		varName = ext.ExtVar
	}
	if varName == "" && p.Head != nil {
		return p, false
	}
	changed := false

	addTerm := func(exp int, coeff *polynomial.RationalFunc) {
		if coeff == nil || coeff.IsZero() {
			return
		}
		if exp == 0 {
			out = out.Add(polynomial.NewPolyOverFieldConst(coeff))
			return
		}
		if varName == "" {
			return
		}
		out = out.Add(polynomial.NewPolyOverFieldMonomial(varName, coeff, exp))
	}

	handleCoeff := func(exp int, coeff *polynomial.RationalFunc) {
		r, ok := splitReciprocalY(coeff, yVar)
		if !ok {
			addTerm(exp, coeff)
			return
		}
		changed = true
		if exp == 0 {
			// (r/y) = (r/Z)*y
			addTerm(1, r.Div(z))
			return
		}
		// (r/y)*y^exp = r*y^{exp-1}
		addTerm(exp-1, r)
	}

	if p.Const != nil && !p.Const.IsZero() {
		handleCoeff(0, p.Const)
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		handleCoeff(t.Exp, t.Coeff)
	}

	if !changed {
		return p, false
	}
	return out, true
}

func splitReciprocalY(coeff *polynomial.RationalFunc, yVar string) (*polynomial.RationalFunc, bool) {
	if coeff == nil || coeff.IsZero() {
		return nil, false
	}
	if polyMVContainsVar(coeff.Num, yVar) {
		return nil, false
	}
	den := coeff.Den
	if den == nil || den.IsZero() {
		return nil, false
	}
	if den.Var != yVar || den.Head == nil || den.Head.Exp != 1 || den.Head.Next != nil || den.Const != nil {
		return nil, false
	}
	// Denominator is c*y with constant c (possibly 1).
	cCoeff := den.Head.Coeff
	if cCoeff == nil || cCoeff.IsZero() || !cCoeff.IsConstant() {
		return nil, false
	}
	numRF := polynomial.NewRationalFunc(coeff.Num, polynomial.NewPolyConst(big.NewRat(1, 1)))
	if cCoeff.IsOne() {
		return numRF, true
	}
	cRat := polynomial.NewRationalFunc(cCoeff, polynomial.NewPolyConst(big.NewRat(1, 1)))
	return numRF.Div(cRat), true
}

// integratePolynomialInExtension integrates a polynomial in y over k[x].
// It solves the differential equation g' = f for g in the extension.
//
// For genus 0 curves (y^2 = linear or quadratic polynomial):
//   - Uses the fast quadratic solver via Risch DE
//
// For genus >= 1 curves (e.g., elliptic curves y^2 = x^3 + x):
//   - Uses Riemann-Roch space search
func integratePolynomialInExtension(f *AlgebraicFunction, D *polynomial.DiffOperator) (*IntegrationResult, error) {
	return integratePolynomialInExtensionWithField(f, D, nil)
}

func integratePolynomialInExtensionWithField(f *AlgebraicFunction, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (*IntegrationResult, error) {
	if f == nil || f.Rep.IsZero() {
		zero := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), f.Extension)
		return &IntegrationResult{RationalPart: zero, IsElementary: true}, nil
	}

	ext := f.Extension
	minPoly := ext.MinimalPoly

	deg := minPoly.Degree()
	if deg < 2 {
		return nil, fmt.Errorf("integratePolynomialInExtension: invalid extension degree %d", deg)
	}

	// Dispatch to higher-degree handler when needed
	if deg != 2 {
		return integratePolynomialInExtensionGeneralWithField(f, D, field)
	}

	// Compute integral basis to determine genus
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		// Fall back to genus 0 assumption (quadratic solver) which returns Function (no logs)
		// Wrap it in IntegrationResult
		polyRes, err := integrateQuadraticPolynomial(f, ext, D, field)
		if err != nil {
			return nil, err
		}
		return convertPolynomialIntegrationResult(polyRes, ext)
	}

	// Compute genus of the curve
	g, _ := GenusFull(basis)

	// Genus 0: Use the quadratic polynomial solver with RischDEParametric.
	// This correctly extracts both the algebraic part (v*y) and the logarithmic
	// residue (c) that generates terms like c*log(x+y).
	// Note: We previously tried parameterization first, but that method does not
	// extract the logarithmic residue for polynomial integrands like (x^2+9)*y.
	if g == 0 {
		polyRes, err := integrateQuadraticPolynomial(f, ext, D, field)
		if err != nil {
			return nil, err
		}
		return convertPolynomialIntegrationResult(polyRes, ext)
	}

	// Genus >= 1: Use Riemann-Roch space search
	// This handles elliptic curves like y^2 = x^3 + x
	result, err := IntegrateViaRiemannRochInField(f, basis, D, field)
	if err != nil {
		// The Riemann-Roch search failed: decline (nil). Not a proof of non-elementarity.
		return nil, nil
	}

	// A nil result is a DECLINE: no antiderivative was found in the search span (its divisor is a
	// heuristic bound, see IntegrateViaRiemannRoch). The caller continues with the log part.

	// Wrap AlgebraicFunction result
	if result == nil {
		return nil, nil
	}
	return &IntegrationResult{RationalPart: result, IsElementary: true}, nil
}

// integratePolynomialInExtensionGeneral handles higher-degree extensions.
// For degree 2 it delegates to the existing quadratic handler; for simple radicals y^n = f(x)
// it solves a diagonal coupled RDE; other cases remain unimplemented.
func integratePolynomialInExtensionGeneral(f *AlgebraicFunction, D *polynomial.DiffOperator) (*IntegrationResult, error) {
	return integratePolynomialInExtensionGeneralWithField(f, D, nil)
}

func integratePolynomialInExtensionGeneralWithField(f *AlgebraicFunction, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (*IntegrationResult, error) {
	if f == nil || f.Extension == nil || f.Extension.MinimalPoly == nil {
		return nil, fmt.Errorf("integratePolynomialInExtensionGeneral: nil input")
	}
	deg := f.Extension.MinimalPoly.Degree()
	if deg < 2 {
		return nil, fmt.Errorf("integratePolynomialInExtensionGeneral: invalid extension degree %d", deg)
	}
	if deg == 2 {
		return integratePolynomialInExtensionWithField(f, D, field)
	}

	ext := f.Extension
	min := ext.MinimalPoly

	// Simple radical y^n = f(x)
	if radicand, n, ok := isSimpleRadical(min, ext); ok {
		if D == nil {
			return nil, fmt.Errorf("integratePolynomialInExtensionGeneral: derivation required for radical extension")
		}
		gCoeffs := extractAlgebraicCoeffs(f, n)
		fPrime := D.DerivRationalFunc(radicand)
		if fPrime == nil {
			fPrime = polynomial.NewRationalZero()
		}

		sys := &RadicalCoupledSystem{
			N:       n,
			F:       radicand,
			FPrime:  fPrime,
			G:       gCoeffs,
			D:       D,
			BaseVar: ext.BaseVar,
			Field:   field,
		}

		hCoeffs, err := sys.Solve()
		if err != nil || hCoeffs == nil {
			return nil, err
		}
		alg := reconstructFromCoeffs(hCoeffs, ext)
		return &IntegrationResult{RationalPart: alg, IsElementary: true}, nil
	}

	// Non-radical higher-degree: build full coupling matrix and attempt triangular/diagonal solve.
	n := min.Degree()
	gCoeffs := extractAlgebraicCoeffs(f, n)
	sys := &GeneralCoupledSystem{
		N:       n,
		Ext:     ext,
		G:       gCoeffs,
		D:       D,
		BaseVar: ext.BaseVar,
		Field:   field,
	}
	if err := sys.BuildMatrix(); err != nil {
		return nil, err
	}
	hCoeffs, err := sys.Solve()
	if err != nil || hCoeffs == nil {
		// Try a bounded polynomial ansatz first; it is exact-verified and avoids
		// expensive tower-recursive coupled solving on many polynomial instances.
		if ansatz, ok := solvePolynomialCoupledSystemAnsatz(sys.A, gCoeffs, D, ext.BaseVar, field); ok {
			hCoeffs = ansatz
		} else {
			// Fallback to the richer coupled ODE solver when basic elimination and
			// polynomial ansatz do not yield a verified solution.
			coupled := &CoupledODESystem{
				A:        sys.A,
				B:        gCoeffs,
				D:        D,
				FieldVar: ext.BaseVar,
				Field:    field,
			}
			fallback, fbErr := coupled.Solve()
			if fbErr == nil && fallback != nil {
				hCoeffs = fallback
			} else if err != nil {
				return nil, err
			} else if fbErr != nil {
				return nil, fbErr
			} else {
				return nil, fmt.Errorf("integratePolynomialInExtensionGeneral: no solution found")
			}
		}
	}

	alg := reconstructFromCoeffs(hCoeffs, ext)
	return &IntegrationResult{RationalPart: alg, IsElementary: true}, nil
}

func subtractLogDerivatives(h *AlgebraicFunction, logTerms []LogTerm, D *polynomial.DiffOperator) (*AlgebraicFunction, bool, error) {
	if h == nil || h.Rep == nil || h.Rep.IsZero() {
		return h, true, nil
	}
	if D == nil {
		return nil, false, fmt.Errorf("subtractLogDerivatives: missing derivation")
	}

	remainder := h
	for _, term := range logTerms {
		if term.IsArcsin || term.IsAlgebraic() || term.Argument == nil || term.Coeff == nil {
			return remainder, false, nil
		}
		if term.Argument.Rep == nil || term.Argument.Rep.IsZero() {
			return remainder, false, nil
		}

		vDeriv, err := term.Argument.Deriv(D)
		if err != nil {
			return nil, false, err
		}
		vInv, err := term.Argument.Inv()
		if err != nil {
			return nil, false, err
		}
		logDeriv := vDeriv.Mul(vInv)
		if term.Coeff != nil && !term.Coeff.IsOne() {
			logDeriv = logDeriv.Scale(term.Coeff)
		}

		minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
		remainder = remainder.Add(logDeriv.Scale(minusOne))
	}

	return remainder, true, nil
}

// isSimpleRadicalBaseX checks whether the minimal polynomial is y^n - x,
// i.e. monic with only a constant term -x in the base variable.
func isSimpleRadicalBaseX(min *polynomial.PolyOverField, ext *AlgebraicExtension) bool {
	if min == nil || min.Var != ext.ExtVar {
		return false
	}
	if min.Head == nil || !min.Head.Coeff.IsOne() {
		return false
	}
	if min.Head.Next != nil {
		return false
	}
	if min.Const == nil || !min.Const.Den.IsOne() {
		return false
	}
	radicand := min.Const.Neg()
	if radicand.IsZero() {
		return false
	}
	num := radicand.Num
	if num == nil || num.Var != ext.BaseVar || num.Degree() != 1 {
		return false
	}
	// Ensure it is exactly x (no constant term).
	if num.Const != nil && num.Const.Sign() != 0 {
		return false
	}
	if num.Head == nil || num.Head.Exp != 1 || num.Head.Next != nil {
		return false
	}
	if !num.Head.Coeff.IsConstant() {
		return false
	}
	if num.Head.Coeff.Const == nil || num.Head.Coeff.Const.Sign() != 1 {
		return false
	}
	return true
}

// isSimpleRadical checks whether the minimal polynomial has the form y^n - f(x).
// Returns the radicand f(x), the degree n, and whether the pattern matched.
func isSimpleRadical(min *polynomial.PolyOverField, ext *AlgebraicExtension) (*polynomial.RationalFunc, int, bool) {
	if min == nil || min.Var != ext.ExtVar {
		return nil, 0, false
	}
	if min.Head == nil || !min.Head.Coeff.IsOne() || min.Head.Next != nil {
		return nil, 0, false
	}
	n := min.Head.Exp
	if n < 2 {
		return nil, 0, false
	}
	if min.Const == nil {
		return nil, 0, false
	}
	radicand := min.Const.Neg()
	return radicand, n, true
}

// isNonRadicalAlgebraic identifies minimal polynomials that are not simple radicals.
// A simple radical has the form y^n - f(x) with no intermediate powers of y.
// Returns true when there exists a term y^k with 0 < k < n.
func isNonRadicalAlgebraic(min *polynomial.PolyOverField, ext *AlgebraicExtension) bool {
	if min == nil || ext == nil || min.Var != ext.ExtVar || min.Head == nil {
		return false
	}
	n := min.Head.Exp
	for t := min.Head.Next; t != nil; t = t.Next {
		if t.Exp > 0 && t.Exp < n {
			return true
		}
	}
	return false
}

// extractAlgebraicCoeffs returns the coefficients of f with respect to powers
// of the extension variable up to degree n-1. Missing coefficients are zero.
func extractAlgebraicCoeffs(f *AlgebraicFunction, n int) []*polynomial.RationalFunc {
	coeffs := make([]*polynomial.RationalFunc, n)
	for i := range coeffs {
		coeffs[i] = polynomial.NewRationalZero()
	}
	if f == nil || f.Rep == nil {
		return coeffs
	}
	if f.Rep.Const != nil {
		coeffs[0] = f.Rep.Const
	}
	for t := f.Rep.Head; t != nil; t = t.Next {
		if t.Exp >= 0 && t.Exp < n {
			coeffs[t.Exp] = t.Coeff
		}
	}
	return coeffs
}

// reconstructFromCoeffs builds an algebraic function Σ coeffs[i] * y^i.
func reconstructFromCoeffs(coeffs []*polynomial.RationalFunc, ext *AlgebraicExtension) *AlgebraicFunction {
	if ext == nil {
		return nil
	}
	res := &polynomial.PolyOverField{Var: ext.ExtVar, Const: polynomial.NewRationalZero()}
	if len(coeffs) > 0 && coeffs[0] != nil && !coeffs[0].IsZero() {
		res.Const = coeffs[0]
	}
	for i := 1; i < len(coeffs); i++ {
		c := coeffs[i]
		if c == nil || c.IsZero() {
			continue
		}
		term := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, c, i)
		res = res.Add(term)
	}
	return NewAlgebraicFunction(res, ext)
}

// parameterizeSuperellipticGenusZero parameterizes the genus-0 superelliptic curve
// y^n = c·(x−a)^(n−1)·(x−b) (n >= 3, a ≠ b, c ≠ 0, a, b, c rational) by s = y/(x−a):
//
//	s^n = c·(x−b)/(x−a)  ⇒  x(s) = (a·s^n − c·b)/(s^n − c),
//	x − a = c(a−b)/(s^n − c),  y(s) = s·c(a−b)/(s^n − c),
//	dx/ds = −n·c(a−b)·s^(n−1)/(s^n − c)².
//
// This is the shape behind RUBI-audit declines like ∫((x−1)²(x+1))^(1/3)/x² dx, whose
// correct logarithmic arguments (e.g. (y+x−1)/(y−x+1)) have poles at a SINGLE infinite
// place and therefore cannot be realized by the polynomial candidate spans of the residue
// machinery; on a rational curve the parameterization integrates the whole differential
// exactly instead.
func parameterizeSuperellipticGenusZero(ext *AlgebraicExtension, tVar string) (*rationalParameterization, bool) {
	min := ext.MinimalPoly
	n := min.Degree()
	if n < 3 || ext.BaseVar == "" || ext.ExtVar == "" {
		return nil, false
	}

	// Radicand M(x) = −Const with a constant denominator.
	Z := min.Const.Neg()
	if !Z.Den.IsOne() && !(Z.Den.Var == "" && Z.Den.Head == nil && Z.Den.Const != nil) {
		return nil, false
	}
	if polyMVContainsVar(Z.Num, ext.ExtVar) {
		return nil, false
	}
	zPoly, err := polyMVToPolyOverField(Z.Num, ext.BaseVar)
	if err != nil || zPoly == nil || zPoly.Degree() != n {
		return nil, false
	}
	if !Z.Den.IsOne() {
		invDen := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), Z.Den)
		zPoly = zPoly.Mul(polynomial.NewPolyOverFieldConst(invDen))
	}

	// Shape check via squarefree decomposition: exactly one linear part at multiplicity 1
	// (x−b) and one linear part at multiplicity n−1 (x−a).
	sqFactors, err := polynomial.Squarefree(zPoly)
	if err != nil {
		return nil, false
	}
	var a, b *big.Rat
	for i := 1; i < len(sqFactors); i++ {
		f := sqFactors[i]
		if f == nil || f.Degree() <= 0 {
			continue
		}
		if f.Degree() != 1 {
			return nil, false
		}
		roots, rerr := extractRootsOfFactor(f)
		if rerr != nil || len(roots) != 1 {
			return nil, false
		}
		r, ok := ratFromConstRationalFunc(roots[0])
		if !ok {
			return nil, false
		}
		switch i {
		case 1:
			b = r
		case n - 1:
			a = r
		default:
			return nil, false
		}
	}
	if a == nil || b == nil || a.Cmp(b) == 0 {
		return nil, false
	}
	cRF := zPoly.LeadingCoeff()
	c, ok := ratFromConstRationalFunc(cRF)
	if !ok || c.Sign() == 0 {
		return nil, false
	}

	// Exactness check: c·(x−a)^(n−1)·(x−b) must reproduce M(x) coefficient-for-coefficient.
	xMinus := func(r *big.Rat) *polynomial.PolyOverField {
		return polynomial.NewPolyOverFieldMonomial(ext.BaseVar, polynomial.NewRationalOne(), 1).
			Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(new(big.Rat).Neg(r))))
	}
	recon := polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(new(big.Rat).Set(c)))
	fa := xMinus(a)
	for i := 0; i < n-1; i++ {
		recon = recon.Mul(fa)
	}
	recon = recon.Mul(xMinus(b))
	if diff := recon.Sub(zPoly); diff != nil && !diff.IsZero() {
		return nil, false
	}

	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	sRat := polynomial.NewRationalFunc(polynomial.NewPolyVar(tVar), one)
	aRat := polynomial.NewRationalConst(a)
	bRat := polynomial.NewRationalConst(b)
	cRat := polynomial.NewRationalConst(c)
	nRat := polynomial.NewRationalConst(big.NewRat(int64(n), 1))

	sN := sRat
	for i := 1; i < n; i++ {
		sN = sN.Mul(sRat)
	}
	sN1 := sRat
	for i := 1; i < n-1; i++ {
		sN1 = sN1.Mul(sRat)
	}
	den := sN.Sub(cRat)
	cab := cRat.Mul(aRat.Sub(bRat))

	xOfT := sN.Mul(aRat).Sub(cRat.Mul(bRat)).Div(den)
	yOfT := sRat.Mul(cab).Div(den)
	dxdt := nRat.Mul(cab).Mul(sN1).Div(den.Mul(den)).Neg()

	// Back substitution: t = y/(x−a).
	yRF := polynomial.NewRationalFunc(polynomial.NewPolyVar(ext.ExtVar), one)
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar(ext.BaseVar), one)
	backSub := yRF.Div(xRF.Sub(aRat))

	return &rationalParameterization{
		paramVar:      tVar,
		baseVar:       ext.BaseVar,
		extVar:        ext.ExtVar,
		xOfT:          xOfT,
		yOfT:          yOfT,
		dxdt:          dxdt,
		backSub:       backSub,
		superelliptic: true,
	}, true
}

// parameterizeLinearRadicalGenusZero parameterizes the genus-0 simple radical extension
// y^n = a·x + b (n >= 3, a ≠ 0) by t = y:
//
//	x(t) = (t^n − b)/a,   y(t) = t,   dx/dt = n·t^(n−1)/a,   t = y.
//
// Since x = (y^n − b)/a lies in K(y), K(x, y) = K(y) is a rational function field and the two
// maps are mutually inverse, so f(x, y) dx is the rational differential f(x(t), t)·x'(t) dt
// (Trager App. A, Trager/images/Appendix/page_286.png, printed p.289: a simple radical
// extension; here its generator alone generates the field). It is the n >= 3 counterpart of the
// "Linear" case of tryRationalParameterization, which did this for n = 2 only: without it
// (a+b·x)^(4/3)/(x^2·(c+d·x)) went to the residue machinery over Q(a, b, c, d) and did not
// return (Ferratica-ms5r2).
//
// a and b are constants of K (Trager Ch.1, printed p.237: K does not depend on x). They may
// involve symbolic parameters, so a ≠ 0 is meant in K = Q(params); a generator of the tower with
// a nonzero derivative is not a constant and the parameterization declines.
func parameterizeLinearRadicalGenusZero(ext *AlgebraicExtension, D *polynomial.DiffOperator, integrands ...*AlgebraicFunction) (*rationalParameterization, bool) {
	min := ext.MinimalPoly
	if min == nil || ext.BaseVar == "" || ext.ExtVar == "" {
		return nil, false
	}
	// A simple radical of degree n >= 3: the minimal polynomial is the binomial y^n − M(x).
	n := min.Degree()
	if n < 3 || min.Head == nil || min.Head.Exp != n || min.Head.Coeff == nil || !min.Head.Coeff.IsOne() ||
		min.Head.Next != nil || min.Const == nil {
		return nil, false
	}

	// Radicand M(x) = −Const. Its denominator must be a constant of K (free of x and y).
	Z := min.Const.Neg()
	if Z == nil || Z.Num == nil || Z.Den == nil ||
		polyMVContainsVar(Z.Den, ext.BaseVar) || polyMVContainsVar(Z.Den, ext.ExtVar) ||
		polyMVContainsVar(Z.Num, ext.ExtVar) {
		return nil, false
	}
	zPoly, err := polyMVToPolyOverField(Z.Num, ext.BaseVar)
	if err != nil || zPoly == nil || zPoly.Degree() != 1 {
		return nil, false
	}
	if !Z.Den.IsOne() {
		invDen := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), Z.Den)
		zPoly = zPoly.Mul(polynomial.NewPolyOverFieldConst(invDen))
	}
	a := zPoly.LeadingCoeff()
	b := zPoly.Const
	if b == nil {
		b = polynomial.NewRationalZero()
	}
	if a == nil || a.IsZero() {
		return nil, false
	}
	for _, c := range []*polynomial.RationalFunc{a, b} {
		if polyMVContainsVar(c.Num, ext.BaseVar) || polyMVContainsVar(c.Den, ext.BaseVar) ||
			polyMVContainsVar(c.Num, ext.ExtVar) || polyMVContainsVar(c.Den, ext.ExtVar) {
			return nil, false
		}
		if D != nil {
			if dc := D.DerivRationalFunc(c); dc == nil || !dc.IsZero() {
				return nil, false
			}
		}
	}

	// t must be a NEW transcendental over K. a, b and the integrand's coefficients carry symbolic
	// parameters, and one of them may itself be called t: (t+b*x)^(4/3)/(x^2*(c+d*x)) would then
	// have its constant t identified with the parameter in x(t) = (t^3 - t)/b.
	tVar := freshChartParameterName(ext, D, integrands...)
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	tRat := polynomial.NewRationalFunc(polynomial.NewPolyVar(tVar), one)
	tN1 := powRationalFuncLocal(tRat, n-1)
	xOfT := tN1.Mul(tRat).Sub(b).Div(a)
	dxdt := tN1.Mul(polynomial.NewRationalConst(big.NewRat(int64(n), 1))).Div(a)

	// Certify the map exactly, as conicParameterizationIsBirational does for a conic:
	// (x(t), y(t)) lies on y^n = a·x + b and dx/dt is the derivative of x(t). With t = y these
	// make K(x, y) -> K(t) and K(t) -> K(x, y) mutually inverse.
	if !a.Mul(xOfT).Add(b).Sub(tN1.Mul(tRat)).Simplify().IsZero() ||
		!differentiateRationalInT(xOfT, tVar).Sub(dxdt).Simplify().IsZero() {
		return nil, false
	}

	return &rationalParameterization{
		paramVar:      tVar,
		baseVar:       ext.BaseVar,
		extVar:        ext.ExtVar,
		xOfT:          xOfT,
		yOfT:          tRat,
		dxdt:          dxdt,
		backSub:       polynomial.NewRationalFunc(polynomial.NewPolyVar(ext.ExtVar), one),
		linearRadical: true,
	}, true
}

// freshChartParameterName returns the name of a chart's parameter: t when nothing else is called
// t, else t1, t2, ... It must be new against the curve, the derivation's generators and the
// integrands' coefficients, because the chart's variable is a new transcendental over K and a
// constant of K with the same name (a symbolic parameter t, or an integration variable t) would be
// identified with it (Ferratica-ms5r2, Ferratica-nrent).
func freshChartParameterName(ext *AlgebraicExtension, D *polynomial.DiffOperator, integrands ...*AlgebraicFunction) string {
	used := parameterizationUsedNames(ext, D, integrands...)
	name := "t"
	for i := 1; used[name]; i++ {
		name = fmt.Sprintf("t%d", i)
	}
	return name
}

// parameterizationUsedNames collects every variable name that already means something where a
// parameterization of ext is used: the curve's own variables and coefficients, the generators the
// derivation knows, and the coefficients of the integrands.
func parameterizationUsedNames(ext *AlgebraicExtension, D *polynomial.DiffOperator, integrands ...*AlgebraicFunction) map[string]bool {
	used := map[string]bool{}
	if ext != nil {
		used[ext.BaseVar] = true
		used[ext.ExtVar] = true
		collectPolyOverFieldVarNames(ext.MinimalPoly, used)
	}
	if D != nil {
		for v := range D.VarDeriv {
			used[v] = true
		}
	}
	for _, f := range integrands {
		if f != nil {
			collectPolyOverFieldVarNames(f.Rep, used)
		}
	}
	return used
}

// collectPolyOverFieldVarNames adds p's own variable and every variable of its coefficients.
func collectPolyOverFieldVarNames(p *polynomial.PolyOverField, used map[string]bool) {
	if p == nil {
		return
	}
	if p.Var != "" {
		used[p.Var] = true
	}
	add := func(r *polynomial.RationalFunc) {
		if r == nil {
			return
		}
		for _, v := range collectPolyMVVars(r.Num) {
			used[v] = true
		}
		for _, v := range collectPolyMVVars(r.Den) {
			used[v] = true
		}
	}
	add(p.Const)
	for t := p.Head; t != nil; t = t.Next {
		add(t.Coeff)
	}
}

type rationalParameterization struct {
	paramVar string
	baseVar  string
	extVar   string
	// x(t), y(t)
	xOfT *polynomial.RationalFunc
	yOfT *polynomial.RationalFunc
	// dx/dt
	dxdt    *polynomial.RationalFunc
	backSub *polynomial.RationalFunc
	// extraSubs for nested variables (e.g., y1 -> y1(t))
	extraSubs map[string]*polynomial.RationalFunc
	// superelliptic marks the genus-0 radical family y^n = c·(x−a)^(n−1)·(x−b), n >= 3.
	superelliptic bool
	// linearRadical marks the genus-0 radical family y^n = a·x + b, n >= 3.
	linearRadical bool
}

// tryRationalParameterization detects genus-0 conics y^2 = f(x) that admit a rational parameterization.
// Supported forms:
//   - Linear: f(x) = a*x + b
//   - Quadratic: f(x) = a*x^2 + b*x + c with square discriminant
//   - Nested Radical: y^2 = x - y1 where y1^2 = x (implies y^2 = y1^2 - y1)
//
// and, for a radical y^n = M(x) with n >= 3:
//   - Superelliptic: M(x) = c*(x-a)^(n-1)*(x-b) (parameterizeSuperellipticGenusZero)
//   - Linear: M(x) = a*x + b (parameterizeLinearRadicalGenusZero)
//
// integrands are the functions the caller is about to pull back (optional). They only inform the
// choice of a parameter name that no constant of an integrand already carries.
func tryRationalParameterization(ext *AlgebraicExtension, D *polynomial.DiffOperator, integrands ...*AlgebraicFunction) (*rationalParameterization, bool) {
	min := ext.MinimalPoly
	if min == nil {
		return nil, false
	}
	// One parameter name for whichever chart applies, new against the curve and the integrands.
	tVar := freshChartParameterName(ext, D, integrands...)
	// Superelliptic genus-0 family y^n = c·(x−a)^(n−1)·(x−b) (n >= 3): rational via
	// s = y/(x−a), s^n = c·(x−b)/(x−a).
	if min.Degree() >= 3 && min.Head != nil && min.Head.Exp == min.Degree() &&
		min.Head.Coeff != nil && min.Head.Coeff.IsOne() && min.Head.Next == nil && min.Const != nil {
		if p, ok := parameterizeSuperellipticGenusZero(ext, tVar); ok {
			return p, true
		}
		// Linear radicand y^n = a·x + b (n >= 3): rational via t = y.
		if p, ok := parameterizeLinearRadicalGenusZero(ext, D, integrands...); ok {
			return p, true
		}
		return nil, false
	}
	if min.Degree() != 2 || min.Head == nil || min.Head.Exp != 2 || !min.Head.Coeff.IsOne() || min.Head.Next != nil || min.Const == nil {
		return nil, false
	}

	// Minimal polynomial is y^2 + const, so y^2 = Z = -const.
	Z := min.Const.Neg()

	// Require Z to be a polynomial in base variable (denominator 1)
	if !Z.Den.IsOne() {
		// If denominator is pure constant, we can proceed
		if Z.Den.Var == "" && Z.Den.Head == nil && Z.Den.Const != nil {
			// ok
		} else {
			return nil, false
		}
	}

	// Convert Z (RationalFunc) to PolyOverField in BaseVar
	zPoly, err := polyMVToPolyOverField(Z.Num, ext.BaseVar)
	if err != nil {
		return nil, false
	}
	// Scale by Den constant inverse if needed
	if !Z.Den.IsOne() {
		invDen := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), Z.Den)
		zPoly = zPoly.Mul(polynomial.NewPolyOverFieldConst(invDen))
	}

	deg := zPoly.Degree()

	// Check if linear: y^2 = a*x + b
	if deg == 1 {
		a := zPoly.LeadingCoeff() // RationalFunc
		b := zPoly.Const          // RationalFunc
		if b == nil {
			b = polynomial.NewRationalZero()
		}

		if isOne(a) {
			// Check if b contains a sqrt(x) variable.
			if b != nil && !b.IsZero() {
				if D != nil {
					for v, deriv := range D.VarDeriv {
						if v == ext.BaseVar {
							continue
						}
						// Check if b contains variable v
						if polyMVContainsVar(b.Num, v) {
							if isReciprocalOfTwoVar(deriv, v) {
								// Check sign of v in b
								// b = s*v
								bPoly, err := polyMVToPolyOverField(b.Num, v)
								if err == nil && bPoly.Degree() == 1 && b.Den.IsOne() {
									if bPoly.Const.IsZero() {
										lc := bPoly.LeadingCoeff()
										if lc.IsOne() {
											// b = +v
											return parameterizeHyperbolaNested(ext.BaseVar, v, ext.ExtVar, tVar, 1)
										} else if lc.Num.IsConstant() && lc.Num.Const.Num().Cmp(big.NewInt(-1)) == 0 && lc.Den.IsOne() {
											// b = -v
											return parameterizeHyperbolaNested(ext.BaseVar, v, ext.ExtVar, tVar, -1)
										}
									}
								}
							}
						}
					}
				}
			}
		}

		// Fallback to standard linear parameterization
		tPoly := polynomial.NewPolyVar(tVar)
		tRat := polynomial.NewRationalFunc(tPoly, polynomial.NewPolyConst(big.NewRat(1, 1)))
		tSq := tRat.Mul(tRat)

		num := tSq.Sub(b)
		den := a
		xOfT := num.Div(den)

		// dx/dt = 2t/a
		twoRat := polynomial.NewRationalConst(big.NewRat(2, 1))
		dxdt := tRat.Mul(twoRat).Div(a)

		// Back substitution: t = y
		rep := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), 1)
		backSub, err := polyOverFieldToRationalFuncExact(rep)
		if err != nil {
			return nil, false
		}

		return &rationalParameterization{
			paramVar: tVar,
			baseVar:  ext.BaseVar,
			extVar:   ext.ExtVar,
			xOfT:     xOfT,
			yOfT:     tRat,
			dxdt:     dxdt,
			backSub:  backSub,
		}, true
	}

	// Check if quadratic: y^2 = a*x^2 + b*x + c
	if deg == 2 {
		// Extract coefficients of Z(x) = zPoly(x)
		var a, b, c *polynomial.RationalFunc

		c = zPoly.Const
		if c == nil {
			c = polynomial.NewRationalZero()
		}

		for t := zPoly.Head; t != nil; t = t.Next {
			if t.Exp == 2 {
				a = t.Coeff
			} else if t.Exp == 1 {
				b = t.Coeff
			}
		}

		if a == nil {
			a = polynomial.NewRationalZero()
		}
		if b == nil {
			b = polynomial.NewRationalZero()
		}

		// Case 1: a is a perfect square (handles hyperbolas and parabolas)
		if kRat, ok := isPerfectSquareRat(a); ok && kRat.Sign() != 0 {
			tPoly := polynomial.NewPolyVar(tVar)
			tRat := polynomial.NewRationalFunc(tPoly, polynomial.NewPolyConst(big.NewRat(1, 1)))
			tSq := tRat.Mul(tRat)
			k := polynomial.NewRationalConst(kRat)

			// Let y = kx + t. Then (kx+t)^2 = ax^2 + bx + c
			// k^2 x^2 + 2ktx + t^2 = ax^2 + bx + c
			// 2ktx + t^2 = bx + c  (since k^2 = a)
			// (2kt - b)x = c - t^2
			// x = (c - t^2) / (2kt - b)
			num := c.Sub(tSq)
			twoK := k.Mul(polynomial.NewRationalConst(big.NewRat(2, 1)))
			den := tRat.Mul(twoK).Sub(b)

			xOfT := num.Div(den)
			dxdt := differentiateRationalInT(xOfT, tVar)

			// y(t) = k*x(t) + t
			yOfT := k.Mul(xOfT).Add(tRat)

			// BackSub: t = y - kx
			yPoly := polynomial.NewPolyVar(ext.ExtVar)
			xPoly := polynomial.NewPolyVar(ext.BaseVar)
			yRep := polynomial.NewRationalFunc(yPoly, polynomial.NewPolyConst(big.NewRat(1, 1)))
			xRep := polynomial.NewRationalFunc(xPoly, polynomial.NewPolyConst(big.NewRat(1, 1)))
			tRep := yRep.Sub(k.Mul(xRep))
			backSub := tRep

			return &rationalParameterization{
				paramVar: tVar,
				baseVar:  ext.BaseVar,
				extVar:   ext.ExtVar,
				xOfT:     xOfT,
				yOfT:     yOfT,
				dxdt:     dxdt,
				backSub:  backSub,
			}, true
		}

		// Case 2: c is a perfect square (handles circles and other ellipses)
		if kRat, ok := isPerfectSquareRat(c); ok {
			tPoly := polynomial.NewPolyVar(tVar)
			tRat := polynomial.NewRationalFunc(tPoly, polynomial.NewPolyConst(big.NewRat(1, 1)))
			tSq := tRat.Mul(tRat)
			k := polynomial.NewRationalConst(kRat)

			// Let y = tx + k. Then (tx+k)^2 = ax^2 + bx + c
			// t^2 x^2 + 2tkx + k^2 = ax^2 + bx + c
			// (t^2 - a)x = b - 2tk (since k^2 = c)
			// x = (b - 2tk) / (t^2 - a)
			twoK := k.Mul(polynomial.NewRationalConst(big.NewRat(2, 1)))
			num := b.Sub(tRat.Mul(twoK))
			den := tSq.Sub(a)

			xOfT := num.Div(den)
			dxdt := differentiateRationalInT(xOfT, tVar)

			// y(t) = t*x(t) + k
			yOfT := tRat.Mul(xOfT).Add(k)

			// BackSub: t = (y - k) / x
			yPoly := polynomial.NewPolyVar(ext.ExtVar)
			xPoly := polynomial.NewPolyVar(ext.BaseVar)
			yRep := polynomial.NewRationalFunc(yPoly, polynomial.NewPolyConst(big.NewRat(1, 1)))
			xRep := polynomial.NewRationalFunc(xPoly, polynomial.NewPolyConst(big.NewRat(1, 1)))
			tRep := yRep.Sub(k).Div(xRep)
			backSub := tRep

			return &rationalParameterization{
				paramVar: tVar,
				baseVar:  ext.BaseVar,
				extVar:   ext.ExtVar,
				xOfT:     xOfT,
				yOfT:     yOfT,
				dxdt:     dxdt,
				backSub:  backSub,
			}, true
		}
	}

	return nil, false
}

func isPerfectSquareRat(r *polynomial.RationalFunc) (*big.Rat, bool) {
	if r == nil || !r.IsConstant() {
		return nil, false
	}
	val, ok := constRat(r)
	if !ok || val.Sign() < 0 {
		return nil, false
	}
	if val.Sign() == 0 {
		return big.NewRat(0, 1), true
	}
	// Check num and den
	num := val.Num()
	den := val.Denom()
	sNum := new(big.Int).Sqrt(num)
	if new(big.Int).Mul(sNum, sNum).Cmp(num) != 0 {
		return nil, false
	}
	sDen := new(big.Int).Sqrt(den)
	if new(big.Int).Mul(sDen, sDen).Cmp(den) != 0 {
		return nil, false
	}
	return new(big.Rat).SetFrac(sNum, sDen), true
}

func constRat(r *polynomial.RationalFunc) (*big.Rat, bool) {
	if r == nil || !r.IsConstant() {
		return nil, false
	}
	num := r.Num.Const
	if num == nil {
		num = big.NewRat(0, 1)
	}
	den := r.Den.Const
	if den == nil {
		den = big.NewRat(1, 1)
	}
	return new(big.Rat).Quo(num, den), true
}

func isOne(r *polynomial.RationalFunc) bool {
	return r != nil && r.IsOne()
}

func isReciprocalOfTwoVar(r *polynomial.RationalFunc, v string) bool {
	if r == nil {
		return false
	}
	if !r.Num.IsOne() {
		return false
	}
	// Check Den is 2*v
	denPoly, err := polyMVToPolyOverField(r.Den, v)
	if err != nil {
		return false
	}
	if denPoly.Degree() != 1 {
		return false
	}

	lc := denPoly.LeadingCoeff()
	two := polynomial.NewRationalConst(big.NewRat(2, 1))
	if !lc.Sub(two).IsZero() {
		return false
	}

	if !denPoly.Const.IsZero() {
		return false
	}
	return true
}

func parameterizeHyperbolaNested(baseVar, y1Var, y2Var, tVar string, sign int) (*rationalParameterization, bool) {
	t := polynomial.NewPolyVar(tVar)
	tRat := polynomial.NewRationalFunc(t, polynomial.NewPolyConst(big.NewRat(1, 1)))
	one := polynomial.NewRationalOne()
	tSq := tRat.Mul(tRat)
	oneMinusTSq := one.Sub(tSq)

	var y1OfT *polynomial.RationalFunc

	if sign == -1 {
		// y1(t) = 1 / (1-t^2)
		y1OfT = one.Div(oneMinusTSq)
	} else {
		// sign == 1
		// y1(t) = t^2 / (1-t^2)
		y1OfT = tSq.Div(oneMinusTSq)
	}

	// x(t) = y1(t)^2
	xOfT := y1OfT.Mul(y1OfT)

	// y2(t) = t / (1-t^2)
	yOfT := tRat.Div(oneMinusTSq)

	// dx/dt
	dxdt := differentiateRationalInT(xOfT, tVar)

	// BackSub: t = y2 / y1 for -1?
	// For sign -1: y1 = 1/D, y2 = t/D. => y2/y1 = t.
	// For sign +1: y1 = t^2/D, y2 = t/D. => y2/y1 NOT t.
	// y1/y2 = t.
	// So for sign 1: t = y1/y2.

	var backSub *polynomial.RationalFunc
	y2Poly := polynomial.NewPolyVar(y2Var)
	y1Poly := polynomial.NewPolyVar(y1Var)

	if sign == -1 {
		backSub = polynomial.NewRationalFunc(y2Poly, y1Poly)
	} else {
		backSub = polynomial.NewRationalFunc(y1Poly, y2Poly)
	}

	return &rationalParameterization{
		paramVar: tVar,
		baseVar:  baseVar,
		extVar:   y2Var,
		xOfT:     xOfT,
		yOfT:     yOfT,
		dxdt:     dxdt,
		backSub:  backSub,
		extraSubs: map[string]*polynomial.RationalFunc{
			y1Var: y1OfT,
		},
	}, true
}

func tryIntegrateWithBranchSafeModelShift(
	f *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (*IntegrationResult, bool) {
	if f == nil || basis == nil || basis.Extension == nil {
		return nil, false
	}
	// Trager Ch.5.4 model-change is for the standard base-variable derivation.
	if D != nil && basis.Extension.BaseVar != "" {
		dBase := D.VarDeriv[basis.Extension.BaseVar]
		if dBase == nil || !dBase.IsOne() {
			return nil, false
		}
	}
	if atomic.LoadInt64(&branchSafeModelShiftDepth) != 0 {
		return nil, false
	}

	alreadySafe, err := modelShiftAvoidsBranchPoles(f, basis)
	if err != nil || alreadySafe {
		return nil, false
	}

	m, fShift, _, basisShift, err := ChooseModelShiftAvoidingBranchPoles(f, basis.Extension, nil)
	if err != nil || fShift == nil || basisShift == nil {
		return nil, false
	}

	atomic.AddInt64(&branchSafeModelShiftDepth, 1)
	defer atomic.AddInt64(&branchSafeModelShiftDepth, -1)

	shiftedRes, err := IntegrateWithField(fShift, basisShift, D, field)
	if err != nil || shiftedRes == nil {
		return nil, false
	}

	mapped, err := mapIntegrationResultFromModelShift(shiftedRes, f.Extension, m)
	if err != nil || mapped == nil {
		return nil, false
	}
	return mapped, true
}

func mapIntegrationResultFromModelShift(
	in *IntegrationResult,
	ext *AlgebraicExtension,
	m int,
) (*IntegrationResult, error) {
	if in == nil || ext == nil {
		return in, nil
	}

	mRat := big.NewRat(int64(m), 1)
	xMinusMY := polynomial.NewPolyVar(ext.BaseVar).Sub(
		polynomial.NewPolyVar(ext.ExtVar).Mul(polynomial.NewPolyConst(mRat)),
	)
	subs := map[string]*polynomial.RationalFunc{
		ext.BaseVar: polynomial.NewRationalFunc(xMinusMY, polynomial.NewPolyConst(big.NewRat(1, 1))),
	}

	mapAlg := func(a *AlgebraicFunction) (*AlgebraicFunction, error) {
		if a == nil {
			return nil, nil
		}
		r := zPolyToRationalFunc(a.Rep)
		rSub, err := substituteRationalWithMap(r, subs)
		if err != nil {
			return nil, err
		}
		aSub, ok := rationalToAlgebraic(rSub, ext)
		if !ok {
			return nil, fmt.Errorf("mapIntegrationResultFromModelShift: failed to map algebraic function")
		}
		return aSub, nil
	}

	mapPoly := func(p *polynomial.PolyOverField) (*polynomial.PolyOverField, error) {
		return substitutePolyOverFieldWithMap(p, subs)
	}

	out := &IntegrationResult{
		IsElementary: in.IsElementary,
	}

	var err error
	out.RationalPart, err = mapAlg(in.RationalPart)
	if err != nil {
		return nil, err
	}

	if len(in.LogTerms) > 0 {
		out.LogTerms = make([]LogTerm, 0, len(in.LogTerms))
		for _, lt := range in.LogTerms {
			mapped := lt
			if lt.Coeff != nil {
				mapped.Coeff, err = substituteRationalWithMap(lt.Coeff, subs)
				if err != nil {
					return nil, err
				}
			}
			if lt.Argument != nil {
				mapped.Argument, err = mapAlg(lt.Argument)
				if err != nil {
					return nil, err
				}
			}
			if lt.CoeffPoly != nil {
				mapped.CoeffPoly, err = mapPoly(lt.CoeffPoly)
				if err != nil {
					return nil, err
				}
			}
			if lt.AlgArgument != nil {
				mapped.AlgArgument, err = mapPoly(lt.AlgArgument)
				if err != nil {
					return nil, err
				}
			}
			if lt.RootCoeffPoly != nil {
				mapped.RootCoeffPoly, err = mapPoly(lt.RootCoeffPoly)
				if err != nil {
					return nil, err
				}
			}
			out.LogTerms = append(out.LogTerms, mapped)
		}
	}

	if len(in.ArctanTerms) > 0 {
		out.ArctanTerms = make([]*polynomial.RealLogTerm, 0, len(in.ArctanTerms))
		for _, at := range in.ArctanTerms {
			if at == nil {
				continue
			}
			mapped := &polynomial.RealLogTerm{
				IsArctan: at.IsArctan,
				IsArcsin: at.IsArcsin,
			}
			if at.Coeff != nil {
				mapped.Coeff, err = substituteRationalWithMap(at.Coeff, subs)
				if err != nil {
					return nil, err
				}
			}
			if at.Arg != nil {
				mapped.Arg, err = substituteRationalWithMap(at.Arg, subs)
				if err != nil {
					return nil, err
				}
			}
			out.ArctanTerms = append(out.ArctanTerms, mapped)
		}
	}

	out.NonElementaryRemainder, err = mapAlg(in.NonElementaryRemainder)
	if err != nil {
		return nil, err
	}
	out.FirstKindRemainder, err = mapAlg(in.FirstKindRemainder)
	if err != nil {
		return nil, err
	}
	if len(in.SecondKindDifferentials) > 0 {
		out.SecondKindDifferentials = make([]*AlgebraicFunction, 0, len(in.SecondKindDifferentials))
		for _, sk := range in.SecondKindDifferentials {
			mapped, mapErr := mapAlg(sk)
			if mapErr != nil {
				return nil, mapErr
			}
			out.SecondKindDifferentials = append(out.SecondKindDifferentials, mapped)
		}
	}
	if len(in.SecondKindCoefficients) > 0 {
		out.SecondKindCoefficients = append([]*big.Rat(nil), in.SecondKindCoefficients...)
	}

	if in.Certificate != nil {
		out.Certificate = &NonElementaryCertificate{
			Reason:                 in.Certificate.Reason,
			SecondKindCoefficients: append([]*big.Rat(nil), in.Certificate.SecondKindCoefficients...),
		}
		out.Certificate.AlgebraicPart, err = mapAlg(in.Certificate.AlgebraicPart)
		if err != nil {
			return nil, err
		}
		out.Certificate.Remainder, err = mapAlg(in.Certificate.Remainder)
		if err != nil {
			return nil, err
		}
		out.Certificate.FirstKindRemainder, err = mapAlg(in.Certificate.FirstKindRemainder)
		if err != nil {
			return nil, err
		}
		if len(in.Certificate.LogPart) > 0 {
			out.Certificate.LogPart = append([]LogTerm(nil), out.LogTerms...)
		}
		if len(in.Certificate.SecondKindDifferentials) > 0 {
			out.Certificate.SecondKindDifferentials = make([]*AlgebraicFunction, 0, len(in.Certificate.SecondKindDifferentials))
			for _, sk := range in.Certificate.SecondKindDifferentials {
				mapped, mapErr := mapAlg(sk)
				if mapErr != nil {
					return nil, mapErr
				}
				out.Certificate.SecondKindDifferentials = append(out.Certificate.SecondKindDifferentials, mapped)
			}
		}
		out.Certificate.Decomposition = in.Certificate.Decomposition
	}

	return out, nil
}

func substitutePolyOverFieldWithMap(
	p *polynomial.PolyOverField,
	subs map[string]*polynomial.RationalFunc,
) (*polynomial.PolyOverField, error) {
	if p == nil {
		return nil, nil
	}

	out := polynomial.NewPolyOverFieldZero()
	if p.Const != nil {
		c, err := substituteRationalWithMap(p.Const, subs)
		if err != nil {
			return nil, err
		}
		if c != nil && !c.IsZero() {
			out = out.Add(polynomial.NewPolyOverFieldConst(c))
		}
	}

	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil {
			continue
		}
		c, err := substituteRationalWithMap(t.Coeff, subs)
		if err != nil {
			return nil, err
		}
		if c == nil || c.IsZero() {
			continue
		}
		out = out.Add(polynomial.NewPolyOverFieldMonomial(p.Var, c, t.Exp))
	}

	return out, nil
}

func differentiateRationalInT(r *polynomial.RationalFunc, t string) *polynomial.RationalFunc {
	// Determine derivative using DiffOperator

	op := &polynomial.DiffOperator{
		VarDeriv: map[string]*polynomial.RationalFunc{
			t: polynomial.NewRationalOne(),
		},
	}
	res := op.DerivRationalFunc(r)

	return res
}

// integrateViaRationalParameterization reduces the integral to a rational function in the parameter t.
func integrateViaRationalParameterization(f *AlgebraicFunction, params *rationalParameterization, D *polynomial.DiffOperator, tracers ...polynomial.Tracer) (*IntegrationResult, error) {
	return integrateViaRationalParameterizationInField(f, params, D, nil, tracers...)
}

// integrateViaRationalParameterizationInField is integrateViaRationalParameterization for an
// integrand of the differential field outerField (nil: unknown). When the constants of outerField
// contain sqrt(-1), the rational image in the parameter t is integrated over a field that records
// it (polynomial.ImaginaryUnitConstantFieldSpec: the imaginary unit ONLY), so the base-case
// integrator can take squarefree factorizations and gcds over K = Q(i)(params) instead of with i
// as an indeterminate (Ferratica-klwpd, polynomial/integrate_imaginary_partial_fractions.go).
func integrateViaRationalParameterizationInField(f *AlgebraicFunction, params *rationalParameterization, D *polynomial.DiffOperator, outerField *polynomial.DifferentialField, tracers ...polynomial.Tracer) (*IntegrationResult, error) {
	if f == nil || params == nil {
		return nil, fmt.Errorf("integrateViaRationalParameterization: nil input")
	}

	// GUARD (Ferratica-ms5r2): the parameter must be a NEW transcendental over K. If the
	// integrand's coefficients (or the curve) already use its name for a constant of K -- a
	// symbolic parameter called t -- the substitution below would identify the two and integrate
	// a different function: 1/(x*(t+b*x)^(1/3)) pulled back with x(t) = (t^3 - t)/b. Decline;
	// the caller falls back to the residue machinery.
	collision := map[string]bool{}
	collectPolyOverFieldVarNames(f.Rep, collision)
	if f.Extension != nil {
		collectPolyOverFieldVarNames(f.Extension.MinimalPoly, collision)
	}
	if collision[params.paramVar] {
		return nil, fmt.Errorf("integrateViaRationalParameterization: parameter name %q already denotes a constant of the integrand or of the curve", params.paramVar)
	}

	// Transform f(x,y) -> R(t)
	// We use the parameterization map x(t), y(t)
	// f(x,y) can have coefficients in K[x]. We need to substitute x -> x(t).

	coeffSubs := map[string]*polynomial.RationalFunc{
		f.Extension.BaseVar: params.xOfT,
	}
	// Add extra substitutions (e.g. y1 -> y1(t))
	if params.extraSubs != nil {
		for k, v := range params.extraSubs {
			coeffSubs[k] = v
		}
	}

	total := polynomial.NewRationalZero()

	// Coefficients lie in K(x); with nothing but x to replace, compose in K[x] directly
	// (composeBaseVarRational) instead of the per-variable PolyMV recursion, whose t-dependent
	// partial sums do not cancel over a parametric K (bd y1od) and swelled without bound on
	// x·(c·x+d)³·sqrt(a·x²+b·x)/(a·x+b)³. Same substitution, same result.
	substituteCoeff := func(r *polynomial.RationalFunc) (*polynomial.RationalFunc, error) {
		if len(coeffSubs) == 1 {
			if out, ok := composeBaseVarRational(r, f.Extension.BaseVar, params.xOfT); ok {
				return out, nil
			}
		}
		return substituteRationalWithMap(r, coeffSubs)
	}

	if f.Rep.Const != nil {
		c, err := substituteCoeff(f.Rep.Const)
		if err != nil {
			return nil, err
		}
		total = total.Add(c)
	}

	for t := f.Rep.Head; t != nil; t = t.Next {
		coeff, err := substituteCoeff(t.Coeff)
		if err != nil {
			return nil, err
		}
		pow := powRationalFuncLocal(params.yOfT, t.Exp)
		total = total.Add(coeff.Mul(pow))
	}

	total = total.Mul(params.dxdt)
	if total == nil {
		return nil, nil
	}

	// GUARD (Ferratica-hr3o): Trager's setting requires the coefficient field K to
	// consist of CONSTANTS (thesis Ch.1, printed p.237: "not dependent on x"). Substituting
	// {baseVar: x(t)} (+ extraSubs) into f's coefficients and then integrating `total` as a
	// rational function of t silently treats every OTHER surviving generator as if it were a
	// constant of K -- correct for a genuine field constant (e.g. a symbolic parameter a with
	// D(a) = 0), but WRONG for a non-constant generator such as a second radical y1 (D(y1) != 0)
	// the parameterization does not know how to substitute: for h = y2/(y1*x), `total` reduces
	// to 2*y2/y1 whose derivative differs from h by b*y2/(y1^3*x^2) != 0 -- a wrong answer that
	// was shipped to users. Reject any leftover baseVar/extVar (correct substitution should
	// already have removed them) or any OTHER generator the DiffOperator marks non-constant;
	// params.paramVar (t) itself is always exempt.
	if badVar, bad := rationalParameterizationHasNonConstantVar(total, params, D); bad {
		return nil, fmt.Errorf("integrateViaRationalParameterization: coefficient still depends on non-constant generator %q after substitution (Trager requires K = constants, thesis Ch.1 printed p.237)", badVar)
	}

	// Adjust for derivation of the base variable: D(g) = f
	// ... (logic for D(y1) division) ...
	if D != nil {
		if deriv, ok := D.VarDeriv[params.baseVar]; ok && deriv != nil && !deriv.IsOne() {
			total = total.Div(deriv)
		}
	}

	if total.IsZero() {
		zero := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), f.Extension)
		return &IntegrationResult{RationalPart: zero, IsElementary: true}, nil
	}

	// Integrate the rational function in t.
	field := polynomial.NewDifferentialField(params.paramVar)
	field.DerivOp.VarDeriv[params.paramVar] = polynomial.NewRationalOne()
	field.ConstField = polynomial.ImaginaryUnitConstantFieldSpec(outerField)
	if field.ConstField == nil && outerField != nil && outerField.ConstField != nil && len(outerField.ConstField.AlgebraicConstants) == 1 {
		// The image's coefficients still carry the outer field's promoted algebraic constant
		// (sqrt(35) as c1, c1^2 = 35), and the rational base case must know its relation: over Q
		// with c1 read as a free symbol, the Rothstein-Trager resultant of RUBI 1.2.1.3
		// (5+10*x+sqrt(35))/((2+3*x+5*x^2)*sqrt(1+2*x)) is not seen to be the perfect square it is
		// over Q(sqrt(35)), and the root sum doubles its roots (Ferratica-uzrxh;
		// polynomial.residueFactorsOverNumberField factors the resultant over K).
		field.ConstField = outerField.ConstField
	}
	if D != nil {
		for v, dv := range D.VarDeriv {
			if v != params.extVar {
				// dv is df/dx. We need df/dt = df/dx * dx/dt
				// Also substitute x -> x(t) in dv
				substDv, err := substituteRationalWithMap(dv, coeffSubs)
				if err != nil {
					return nil, err
				}
				newDv := substDv.Mul(params.dxdt)
				field.DerivOp.VarDeriv[v] = newDv
			}
		}
	}

	// Convert total (RationalFunc) to PolyOverField in t
	// We use the exported helper to handle t-dependent coefficients properly.
	num := polynomial.PolyMVToPolyOverField(total.Num, params.paramVar)
	den := polynomial.PolyMVToPolyOverField(total.Den, params.paramVar)

	intRes, err := polynomial.Integrate(num, den, field, tracers...)
	if err != nil || intRes == nil {
		return nil, err
	}

	if !intRes.IsElementary {
		return nil, nil
	}

	// Map Rational Part back to AlgebraicFunction
	var algRatPart *AlgebraicFunction
	ratNum := intRes.RationalPartNum
	ratDen := intRes.RationalPartDen
	if ratDen == nil {
		ratDen = polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	}

	if ratNum != nil && !ratNum.IsZero() {
		ratFunc, err := polyOverFieldFracToRationalFuncExact(ratNum, ratDen)
		if err != nil {
			return nil, err
		}

		// Substitute t back to an expression in x,y.
		backSubs := map[string]*polynomial.RationalFunc{
			params.paramVar: params.backSub,
		}
		backSubbed, err := substituteRationalWithMap(ratFunc, backSubs)
		if err != nil {
			return nil, err
		}

		algRatPart, _ = rationalToAlgebraic(backSubbed, f.Extension)
	}

	if algRatPart == nil {
		algRatPart = NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), f.Extension)
	}

	// Propagate Log Terms
	// Convert t-logs to y-logs
	var mappedLogs []LogTerm

	// Helper to map a t-polynomial to AlgebraicFunction
	mapArg := func(argT *polynomial.PolyOverField, zVar string) (*AlgebraicFunction, error) {
		// Convert ArgT which uses 't' to RationalFunc(t, z) (?)
		// ... (comments) ...

		resFunc := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), f.Extension)

		if argT.Const != nil && !argT.Const.IsZero() {
			constVal := argT.Const
			c := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(constVal), f.Extension)
			resFunc = resFunc.Add(c)
		}

		// Use backSub as AlgebraicFunction
		// backSub is RationalFunc(y,x).
		backSubAlg, ok := rationalToAlgebraic(params.backSub, f.Extension)
		if !ok {
			return nil, fmt.Errorf("failed to convert backSub parameter")
		}
		// ...

		// PolyOverField keeps its terms in DESCENDING exponent order (Head is the leading
		// term), so each power is built on its own: advancing a running power upward only, as
		// this loop used to, reused t^2 for the t term of t^2 + t and mapped the argument wrong
		// (Ferratica-34ns).
		powers := map[int]*AlgebraicFunction{1: backSubAlg}
		var powOf func(k int) *AlgebraicFunction
		powOf = func(k int) *AlgebraicFunction {
			if p, ok := powers[k]; ok {
				return p
			}
			p := powOf(k / 2).Mul(powOf(k - k/2))
			powers[k] = p
			return p
		}
		for t := argT.Head; t != nil; t = t.Next {
			if t.Exp < 1 {
				return nil, fmt.Errorf("unexpected non-positive exponent %d in log argument", t.Exp)
			}
			c := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(t.Coeff), f.Extension)
			resFunc = resFunc.Add(c.Mul(powOf(t.Exp)))
		}
		return resFunc, nil
	}

	for _, lp := range intRes.LogParts {
		if lp.IsArctan || lp.HasAlgebraicCoeff() || lp.CoeffPoly == nil {
			// LogTerm has no RootSum-of-arctan shape and no algebraic-constant coefficient;
			// dropping the term would return a silently incomplete integral, so decline and
			// let the caller fall back.
			return nil, nil
		}
		// Map Argument
		mappedArg, err := mapArg(lp.ArgPoly, "") // zVar implicit in Coeffs
		if err != nil {
			// A term that cannot be mapped cannot be dropped either: that would return an
			// incomplete integral.
			return nil, nil
		}

		// A degree-0 CoeffPoly is the rational integrator's encoding of a RATIONAL residue:
		// the term is CoeffPoly.Const * log(ArgPoly), not a RootSum (resolveLogCoefficient in
		// polynomial reads it the same way). Read as a RootSum it has no roots, and the term
		// silently vanished from the integral (Ferratica-34ns).
		if lp.CoeffPoly.Degree() == 0 {
			if lp.RootCoeffPoly != nil || lp.CoeffPoly.Const == nil {
				return nil, nil
			}
			mappedLogs = append(mappedLogs, LogTerm{Coeff: lp.CoeffPoly.Const, Argument: mappedArg})
			continue
		}

		// A degree-1 CoeffPoly α·z + β is not a root sum either: its single root z0 = −β/α lies
		// in K, so the term is the plain logarithm c(z0)·log(v(t, z0)) of a residue in K. The
		// residue machinery emits exactly that plain term for the same integral (dy/(y−1) on
		// y^3 = x is 1·log(y−1)), and the consumers of LogTerm.Coeff and the base-field
		// simplification below read only plain terms, so the linear-radical chart emits it too.
		if params.linearRadical && lp.CoeffPoly.Degree() == 1 {
			if term, ok := plainLogTermOfLinearRootSum(lp, mapArg); ok {
				mappedLogs = append(mappedLogs, term)
				continue
			}
		}

		mappedLogs = append(mappedLogs, LogTerm{
			Coeff:     nil, // polynomial.LogPart uses CoeffPoly
			CoeffPoly: lp.CoeffPoly,
			Argument:  mappedArg,
			// The RootSum coefficient c(z); nil keeps Trager's normalized c(z) = z.
			RootCoeffPoly:     lp.RootCoeffPoly,
			ExplicitQuadratic: lp.ExplicitQuadratic,
			// AlgArgument is strictly PolyOverField, we use Argument (AlgebraicFunction) for mapped logs
		})
	}

	// Validate mapped log terms - if any have zero/nil arguments, the mapping failed
	// and we should return nil to allow fallback to IntegrateLogPart
	for _, lt := range mappedLogs {
		if lt.Argument == nil || lt.Argument.Rep == nil || lt.Argument.Rep.IsZero() {
			return nil, nil
		}
	}

	// Map RealLogParts: c * log(u(t)) -> c * log(u(backSub))
	for _, rt := range intRes.RealLogParts {
		if rt == nil || rt.Arg == nil {
			continue
		}
		backSubbed, err := substituteRationalWithMap(rt.Arg, map[string]*polynomial.RationalFunc{
			params.paramVar: params.backSub,
		})
		if err != nil {
			continue
		}
		// Convert backSubbed (RationalFunc) to AlgebraicFunction for LogTerm
		resFunc, _ := rationalToAlgebraic(backSubbed, f.Extension)

		mappedLogs = append(mappedLogs, LogTerm{
			Coeff:    rt.Coeff,
			Argument: resFunc,
		})
	}

	// Map arctan parts: arctan(t) -> arctan(backSub) where backSub = y/x
	var arctanParts []*polynomial.RealLogTerm
	for _, at := range intRes.ArctanParts {
		if at == nil || at.Arg == nil {
			continue
		}
		// Substitute t -> backSub in the arctan argument
		backSubbed, err := substituteRationalWithMap(at.Arg, map[string]*polynomial.RationalFunc{
			params.paramVar: params.backSub,
		})
		if err != nil {
			continue
		}
		arctanParts = append(arctanParts, &polynomial.RealLogTerm{
			Coeff:    at.Coeff,
			Arg:      backSubbed,
			IsArctan: true,
		})
	}

	// The chart writes every logarithm in t = y, so an integral whose answer lies in K(x) comes
	// back through y: dx/x on y^3 = x is 3·dt/t = 3·log(y). Apply the finalization of the
	// generator-based log terms (integrateLogPartWithProof): c·log(v) with v^k in K(x) becomes
	// (c/k)·log(v^k), an identity of derivatives (log_term_simplify.go).
	if params.linearRadical {
		if simplified, changed := simplifyLogTermsByRootInK(mappedLogs); changed {
			mappedLogs = simplified
		}
	}

	return &IntegrationResult{
		RationalPart: algRatPart,
		LogTerms:     mappedLogs,
		ArctanTerms:  arctanParts,
		IsElementary: true,
	}, nil
}

// plainLogTermOfLinearRootSum reads a LogPart whose CoeffPoly α·z + β has degree 1 as the plain
// term c(z0)·log(v(t, z0)), z0 = −β/α (c(z) = z unless RootCoeffPoly says otherwise), and maps its
// argument with mapArg. It is exact: the sum over the roots of a linear polynomial has one term.
// ok = false leaves the LogPart to the caller's root-sum mapping (a zero coefficient, a root that
// still mentions z, a failed substitution).
func plainLogTermOfLinearRootSum(
	lp polynomial.LogPart,
	mapArg func(argT *polynomial.PolyOverField, zVar string) (*AlgebraicFunction, error),
) (LogTerm, bool) {
	cp := lp.CoeffPoly
	if cp == nil || cp.Degree() != 1 || cp.Var == "" || lp.ArgPoly == nil {
		return LogTerm{}, false
	}
	lead := cp.LeadingCoeff()
	if lead == nil || lead.IsZero() {
		return LogTerm{}, false
	}
	z0 := polynomial.NewRationalZero()
	if cp.Const != nil {
		z0 = cp.Const.Neg().Div(lead)
	}
	if polyMVContainsVar(z0.Num, cp.Var) || polyMVContainsVar(z0.Den, cp.Var) {
		return LogTerm{}, false
	}
	atRoot := map[string]*polynomial.RationalFunc{cp.Var: z0}

	coeff := z0
	if rc := lp.RootCoeffPoly; rc != nil && !rc.IsZero() {
		coeff = polynomial.NewRationalZero()
		if rc.Const != nil {
			coeff = rc.Const
		}
		for t := rc.Head; t != nil; t = t.Next {
			coeff = coeff.Add(t.Coeff.Mul(powRationalFuncLocal(z0, t.Exp)))
		}
	}
	if coeff == nil || coeff.IsZero() {
		return LogTerm{}, false
	}

	arg := polynomial.NewPolyOverFieldZero()
	if lp.ArgPoly.Const != nil && !lp.ArgPoly.Const.IsZero() {
		c, err := substituteRationalWithMap(lp.ArgPoly.Const, atRoot)
		if err != nil || c == nil {
			return LogTerm{}, false
		}
		arg = arg.Add(polynomial.NewPolyOverFieldConst(c))
	}
	for t := lp.ArgPoly.Head; t != nil; t = t.Next {
		c, err := substituteRationalWithMap(t.Coeff, atRoot)
		if err != nil || c == nil {
			return LogTerm{}, false
		}
		arg = arg.Add(polynomial.NewPolyOverFieldMonomial(lp.ArgPoly.Var, c, t.Exp))
	}
	mapped, err := mapArg(arg, "")
	if err != nil || mapped == nil || mapped.Rep == nil || mapped.Rep.IsZero() {
		return LogTerm{}, false
	}
	// A rational leading coefficient is a spurious scalar of the generator: log(c − y) and
	// log(y − c) have the same derivative.
	if lc, ok := ratFromConstRationalFunc(mapped.Rep.LeadingCoeff()); ok && lc.Sign() != 0 && mapped.Rep.Degree() >= 1 {
		mapped = mapped.Scale(polynomial.NewRationalConst(new(big.Rat).Inv(lc)))
	}
	return LogTerm{Coeff: coeff, Argument: mapped}, true
}

// rationalParameterizationHasNonConstantVar reports the first (deterministically ordered)
// variable appearing in total's numerator or denominator that
// integrateViaRationalParameterization is NOT entitled to treat as a constant of K:
// params.baseVar or params.extVar (a correct substitution should already have removed them), or
// any OTHER tower generator the DiffOperator marks non-constant (a present, nonzero VarDeriv
// entry -- e.g. a second radical y1 with D(y1) != 0). params.paramVar (t) is always allowed, and
// so is any other generator that genuinely is a field constant (D(.) == 0 or absent from
// VarDeriv, e.g. a symbolic parameter). When D is nil, VarDeriv is unavailable, so only
// baseVar/extVar are checked.
func rationalParameterizationHasNonConstantVar(
	total *polynomial.RationalFunc,
	params *rationalParameterization,
	D *polynomial.DiffOperator,
) (string, bool) {
	if total == nil || params == nil {
		return "", false
	}
	seen := make(map[string]bool)
	for _, v := range collectPolyMVVars(total.Num) {
		seen[v] = true
	}
	for _, v := range collectPolyMVVars(total.Den) {
		seen[v] = true
	}
	if len(seen) == 0 {
		return "", false
	}

	names := make([]string, 0, len(seen))
	for v := range seen {
		names = append(names, v)
	}
	sort.Strings(names)
	for _, v := range names {
		if v == params.paramVar {
			continue
		}
		if v == params.baseVar || v == params.extVar {
			return v, true
		}
		if D != nil {
			if deriv, ok := D.VarDeriv[v]; ok && deriv != nil && !deriv.IsZero() {
				return v, true
			}
		}
	}
	return "", false
}

// extractExactPartQuadratic extracts the "exact" part of a quadratic algebraic integrand.
//
// For a quadratic extension y² = p(x) with D(y) = p'(x)/(2y):
//   - Integrand A(x)/y represented as (A(x)/p(x))*y after rationalization
//   - Decompose: A(x) = c·p'(x)/2 + r(x) where c is constant
//   - Then A(x)/y = c·p'(x)/(2y) + r(x)/y = D(c·y) + r(x)/y
//   - Extract c·y as exact part, r(x)/y as remainder
//
// For example, with y² = 1-x² and integrand (1-x)/y:
//   - A(x) = 1-x, p'(x) = -2x, so p'(x)/2 = -x
//   - Decompose: 1-x = c·(-x) + r → c=1, r=1 (since -x = 1·(-x) leaves 1)
//   - Exact part: 1·y = sqrt(1-x²), remainder: 1/y → arcsin(x)
//
// Returns (exactPart, remainder, extracted) where integrand = D(exactPart) + remainder.
func extractExactPartQuadratic(f *AlgebraicFunction, ext *AlgebraicExtension, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (*AlgebraicFunction, *AlgebraicFunction, bool) {
	if ext == nil || ext.MinimalPoly == nil || ext.MinimalPoly.Degree() != 2 {
		return nil, nil, false
	}

	// Only apply when the base variable has unit derivation: D(baseVar) = 1.
	// This ensures we're in a pure algebraic extension over Q(x), not a mixed
	// transcendental-algebraic tower like exp(x) + sqrt(exp(2x)+1).
	if D != nil {
		if deriv, ok := D.VarDeriv[ext.BaseVar]; ok && deriv != nil {
			if !deriv.IsConstant() || deriv.Num == nil || deriv.Den == nil ||
				deriv.Num.Const == nil || deriv.Den.Const == nil {
				return nil, nil, false
			}
			if deriv.Num.Const.Cmp(big.NewRat(1, 1)) != 0 || deriv.Den.Const.Cmp(big.NewRat(1, 1)) != 0 {
				return nil, nil, false
			}
		}
	}

	// Get p(x) from minimal poly: y² = -minPoly.Const = p(x)
	if ext.MinimalPoly.Const == nil {
		return nil, nil, false
	}
	p := ext.MinimalPoly.Const.Neg()
	if p.Den == nil || !p.Den.IsOne() {
		return nil, nil, false // Only handle polynomial radicands
	}

	// Compute p'(x) and p'(x)/2
	pPoly, err := polyMVToPolyOverField(p.Num, ext.BaseVar)
	if err != nil {
		return nil, nil, false
	}
	pPrime, err := pPoly.Differentiate()
	if err != nil || pPrime.IsZero() {
		return nil, nil, false
	}
	half := polynomial.NewRationalConst(big.NewRat(1, 2))
	pPrimeHalf := pPrime.Mul(polynomial.NewPolyOverFieldConst(half)) // p'(x)/2

	if f == nil || f.Rep == nil {
		return nil, nil, false
	}

	// Extract y-coefficient from f (which represents A(x)/p(x) for original A(x)/y)
	var yCoeff *polynomial.RationalFunc
	for t := f.Rep.Head; t != nil; t = t.Next {
		if t.Exp == 1 && t.Coeff != nil && !t.Coeff.IsZero() {
			yCoeff = t.Coeff
		} else if t.Exp > 1 && t.Coeff != nil && !t.Coeff.IsZero() {
			return nil, nil, false // Higher powers not handled
		}
	}

	if yCoeff == nil || yCoeff.IsZero() {
		return nil, nil, false
	}

	// yCoeff = A(x)/p(x) where A(x) was the original numerator
	// Extract A(x): if yCoeff = num/den and den includes p(x), then A(x) = num/(den/p(x))
	// More generally: A(x) = yCoeff * p(x)
	aPoly := yCoeff.Mul(polynomial.NewRationalFunc(p.Num, polynomial.NewPolyConst(big.NewRat(1, 1))))

	// A(x) must be a polynomial in x over K. A denominator that is a CONSTANT of the derivation
	// (a rational number, or a polynomial in the parameters such as 16*c) is exact to divide by in
	// K; only the base variable or a tower generator in the denominator makes A(x) non-polynomial.
	// The guard used to admit rational numbers only (Den.Var == ""), so a parametric constant
	// denominator declined the extraction (Ferratica-gulq3, same defect class as ttnva).
	if !aPoly.Den.IsOne() {
		if polyMVContainsVar(aPoly.Den, ext.BaseVar) || polyMVContainsVar(aPoly.Den, ext.ExtVar) ||
			polyMVContainsNonConstantVar(aPoly.Den, ext.BaseVar, D, field) {
			return nil, nil, false
		}
	}

	// Convert A(x) to PolyOverField
	aPolyField, err := polyMVToPolyOverField(aPoly.Num, ext.BaseVar)
	if err != nil {
		return nil, nil, false
	}
	// Adjust for the constant denominator if present
	if !aPoly.Den.IsOne() {
		denVal := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), aPoly.Den)
		aPolyField = aPolyField.Mul(polynomial.NewPolyOverFieldConst(denVal))
	}

	// Decompose: A(x) = c·(p'(x)/2) + r(x)
	// We're looking for the coefficient of the p'(x)/2 term in A(x)
	// This is polynomial division: c = leading term alignment

	// For simple cases where p'(x)/2 is linear (like -x for p=1-x²):
	// c is the coefficient of the x-term in A(x), divided by coeff of x in p'(x)/2

	if pPrimeHalf.Degree() == 1 {
		// p'(x)/2 = a*x + b for some a,b
		// Find coefficient of x in p'(x)/2
		var pPrimeHalfLeadCoeff *polynomial.RationalFunc
		for t := pPrimeHalf.Head; t != nil; t = t.Next {
			if t.Exp == 1 {
				pPrimeHalfLeadCoeff = t.Coeff
				break
			}
		}
		if zeroInConstantField(pPrimeHalfLeadCoeff, field) {
			return nil, nil, false
		}

		// Find coefficient of x in A(x)
		var aLinearCoeff *polynomial.RationalFunc
		for t := aPolyField.Head; t != nil; t = t.Next {
			if t.Exp == 1 {
				aLinearCoeff = t.Coeff
				break
			}
		}
		if aLinearCoeff == nil || aLinearCoeff.IsZero() {
			return nil, nil, false // No x-term in A(x), no exact part
		}

		// c = aLinearCoeff / pPrimeHalfLeadCoeff. It must be a constant of the derivation, which
		// includes the symbolic parameters: D(c*y) = c*D(y) for every c with D(c) = 0, and Trager
		// finds the rational part over the ground field K itself, "no extension of the ground
		// field was necessary" (Ch.5, printed p.271, Trager/images/Chapter 5/page_270.png). The
		// test used to be RationalFunc.IsConstant, i.e. a rational NUMBER, so over K = Q(a,b,c,d)
		// the exact part of (b+2*c*x)^2*sqrt(a+b*x+c*x^2) -- c = b*(4*a*c+b^2)/(16*c) -- was never
		// extracted, the remainder kept a pole of order 2 over x = infinity, and the core declined an
		// elementary genus-0 integral (Ferratica-gulq3).
		c := aLinearCoeff.Div(pPrimeHalfLeadCoeff)
		if c == nil || c.IsZero() || !rationalFuncIsDerivationConstant(c, ext, D, field) {
			return nil, nil, false
		}

		// remainder r(x) = A(x) - c*p'(x)/2
		cPolyField := polynomial.NewPolyOverFieldConst(c)
		cTimesPPrimeHalf := pPrimeHalf.Mul(cPolyField)
		rPolyField := aPolyField.Sub(cTimesPPrimeHalf)

		// Build exactPart = c*y
		exactRep := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, c, 1)
		exactPart := NewAlgebraicFunction(exactRep, ext)

		// The y⁰ part of f is untouched by the decomposition and stays in the remainder; it used to
		// be dropped, so f ≠ D(exactPart) + remainder whenever f had one (Ferratica-hryqo).
		baseRep := polynomial.NewPolyOverFieldZero()
		if f.Rep.Const != nil && !f.Rep.Const.IsZero() {
			baseRep = polynomial.NewPolyOverFieldConst(f.Rep.Const)
		}

		// Build remainder = r(x)/y in represented form = (r(x)/p(x))*y
		if rPolyField.IsZero() {
			return exactPart, NewAlgebraicFunction(baseRep, ext), true
		}

		// r(x)/y = r(x)*y/p(x) = (r(x)/p(x))*y
		rPolyRF, err := polyOverFieldToRationalFuncExact(rPolyField)
		if err != nil {
			return nil, nil, false
		}
		rOverP := rPolyRF.Div(polynomial.NewRationalFunc(p.Num, polynomial.NewPolyConst(big.NewRat(1, 1))))
		remainderRep := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, rOverP, 1).Add(baseRep)
		remainder := NewAlgebraicFunction(remainderRep, ext)

		return exactPart, remainder, true
	}

	return nil, nil, false
}

// rationalFuncIsDerivationConstant reports whether r is a constant of the derivation D on the
// function field K(x)[y]/(minpoly): free of the base variable, of the extension variable and of
// every tower generator. Symbolic parameters (constants of K) are accepted; with D == nil nothing
// but a rational number is known to be constant (polyMVContainsNonConstantVar).
func rationalFuncIsDerivationConstant(r *polynomial.RationalFunc, ext *AlgebraicExtension, D *polynomial.DiffOperator, field *polynomial.DifferentialField) bool {
	if r == nil || ext == nil {
		return false
	}
	for _, p := range []*polynomial.PolyMV{r.Num, r.Den} {
		if p == nil {
			continue
		}
		if polyMVContainsVar(p, ext.BaseVar) || polyMVContainsVar(p, ext.ExtVar) ||
			polyMVContainsNonConstantVar(p, ext.BaseVar, D, field) {
			return false
		}
	}
	return true
}

// reducePolynomialNumeratorQuadratic reduces polynomial numerators in quadratic extensions.
// For integrands of the form p(x)/√(f(x)) with y^2 = f(x) quadratic, we solve for u(x)
// such that:
//
//	p(x) = u'(x)*f(x) + (u(x)*f'(x))/2 + r(x)  with deg(r) < 2
//
// Then:
//
//	p(x)/y = D(u(x)*y) + r(x)/y
//
// This yields an algebraic part u(x)*y and a reduced remainder r(x)/y that produces
// the correct logarithmic term. This is the quadratic reduction in Bronstein Ch. 7.
//
// Returns (extraG, newH, true) where ∫ h = extraG + ∫ newH, or (nil, nil, false) if not applicable.
func reducePolynomialNumeratorQuadratic(h *AlgebraicFunction, ext *AlgebraicExtension, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (*AlgebraicFunction, *AlgebraicFunction, bool) {
	if ext == nil || ext.MinimalPoly == nil || ext.MinimalPoly.Degree() != 2 {
		return nil, nil, false
	}

	// Only apply when the base variable has unit derivation (D(x) = 1).
	if D != nil {
		if deriv, ok := D.VarDeriv[ext.BaseVar]; ok && deriv != nil {
			if !deriv.IsConstant() || deriv.Num == nil || deriv.Den == nil || deriv.Num.Const == nil || deriv.Den.Const == nil {
				return nil, nil, false
			}
			if deriv.Num.Const.Cmp(big.NewRat(1, 1)) != 0 || deriv.Den.Const.Cmp(big.NewRat(1, 1)) != 0 {
				return nil, nil, false
			}
		}
	}

	// Check if h has the form B(x) * y where y² = f(x) and B(x) has poles from 1/f(x)
	// This arises from x²/√(1-x²) being represented as -x²·y/(x²-1) with y²=1-x²
	if h == nil || h.Rep == nil {
		return nil, nil, false
	}

	if h.Rep.Const != nil && !h.Rep.Const.IsZero() {
		return nil, nil, false
	}

	// Extract the coefficient of y (which is B(x) = p(x)/f(x) for p(x)/√f integrands)
	var B *polynomial.RationalFunc
	for t := h.Rep.Head; t != nil; t = t.Next {
		if t.Exp == 1 {
			if B == nil {
				B = t.Coeff
			} else {
				B = B.Add(t.Coeff)
			}
		} else if t.Exp > 1 && t.Coeff != nil && !t.Coeff.IsZero() {
			return nil, nil, false // Only handle y^1 case
		}
	}

	if B == nil || B.IsZero() {
		return nil, nil, false
	}

	// Get f(x) from minimal poly: y² = -minPoly.Const = f(x)
	if ext.MinimalPoly.Const == nil {
		return nil, nil, false
	}
	f := ext.MinimalPoly.Const.Neg()
	if f.Den == nil || !f.Den.IsOne() {
		return nil, nil, false
	}
	// Parameters are constants of the derivation and the reduction below is plain arithmetic in
	// K[x] with K = Q(params) (the division is by the leading coefficient of the radicand times an
	// integer, nonzero in K). Only another GENERATOR of the tower (a variable with a nonzero
	// derivative) would make the identity d(u*y)/dx = (u'*f + u*f'/2)/y false here. The guard
	// used to reject every symbol other than x, parameters included, so
	// (d+e*x)^3*(d^2-e^2*x^2)^(7/2) = P(x)*y with deg P = 9 was never reduced: Hermite left h =
	// P*y, the residue step met a pole of order about 12 at infinity and the core declined, after
	// which the string cascade's Euler chart produced a candidate whose exact verification ran for
	// minutes (Ferratica-ttnva).
	if polyMVContainsNonConstantVar(f.Num, ext.BaseVar, D, field) {
		return nil, nil, false
	}

	// Check if B = p(x)/f(x) for some polynomial p(x)
	// This means B.Den should be related to f.Den * f.Num
	fPoly, err := polyMVToPolyOverField(f.Num, ext.BaseVar)
	if err != nil || !f.Den.IsOne() {
		return nil, nil, false
	}

	// For the 1-x² case: fPoly = 1 - x² (degree 2)
	// B.Den should be x²-1 (same up to sign) for x²/√(1-x²)
	fDeg := fPoly.Degree()
	if fDeg != 2 {
		return nil, nil, false // Only handle quadratic radicands for now
	}

	// Check if B.Den is proportional to fPoly or a factor of it
	bDenPoly, err := polyMVToPolyOverField(B.Den, ext.BaseVar)
	if err != nil {
		return nil, nil, false
	}

	if polyMVContainsNonConstantVar(B.Num, ext.BaseVar, D, field) || polyMVContainsNonConstantVar(B.Den, ext.BaseVar, D, field) {
		return nil, nil, false
	}

	if zeroInConstantField(fPoly.LeadingCoeff(), field) || zeroInConstantField(bDenPoly.LeadingCoeff(), field) {
		return nil, nil, false
	}

	bNumPoly, err := polyMVToPolyOverField(B.Num, ext.BaseVar)
	if err != nil {
		return nil, nil, false
	}

	var pPoly *polynomial.PolyOverField

	// Case 1: Standard form B.Den ~ f(x)
	if bDenPoly.Degree() == fDeg {
		// Require exact proportionality: f(x) = c * B.Den(x), c in k.
		quo, rem, divErr := polynomial.PolyDivide(fPoly, bDenPoly)
		if divErr != nil || !rem.IsZero() || quo.Degree() != 0 || quo.Const == nil || quo.Const.IsZero() {
			return nil, nil, false
		}
		scale := quo.Const
		pPoly = bNumPoly.Mul(polynomial.NewPolyOverFieldConst(scale))
	} else if bDenPoly.Degree() < fDeg {
		// Case 2: Cancellation form B.Den | f(x)
		// e.g. (x^2+x)/sqrt(1-x^2) -> x/((1-x)y) -> B=x/(1-x). f=1-x^2. Den=1-x.
		quo, rem, err := polynomial.PolyDivide(fPoly, bDenPoly)
		if err == nil && rem.IsZero() {
			// Restore full numerator: p(x) = B.Num * quo
			pPoly = bNumPoly.Mul(quo)
		} else {
			return nil, nil, false
		}
	} else {
		return nil, nil, false
	}

	// Bronstein reduction applies if deg(p) >= deg(f)/2
	// For quadratic y^2=f(x), deg(f)=2, so if deg(p) >= 1
	if pPoly.Degree() < 1 { // Was: bNumPoly.Degree() < 2
		// If using pPoly, check is against fDeg/2
		// Or strictly: reduction reduces degree by 1 each step.
		// If deg(p) < deg(f)/2, we are reduced.
		// For deg(f)=2, reduced if deg(p)=0. So if deg(p)>=1, we reduce.
		return nil, nil, false
	}

	// Compute u such that p = u'*f + u*f'/2 + r, deg(r) < 2
	fPrime, err := fPoly.Differentiate()
	if err != nil {
		return nil, nil, false
	}
	half := polynomial.NewRationalConst(big.NewRat(1, 2))
	fPrimeHalf := fPrime.Mul(polynomial.NewPolyOverFieldConst(half))

	a2 := fPoly.LeadingCoeff()
	if a2 == nil || a2.IsZero() {
		return nil, nil, false
	}

	u := polynomial.NewPolyOverFieldZero()
	r := pPoly
	for r.Degree() >= 2 {
		d := r.Degree()
		lc := r.LeadingCoeff()
		if lc == nil || lc.IsZero() {
			break
		}

		den := a2.Mul(polynomial.NewRationalConst(big.NewRat(int64(d), 1)))
		if den.IsZero() {
			return nil, nil, false
		}

		termCoeff := lc.Div(den)
		term := polynomial.NewPolyOverFieldMonomial(ext.BaseVar, termCoeff, d-1)
		u = u.Add(term)

		termPrime, err := term.Differentiate()
		if err != nil {
			return nil, nil, false
		}

		lTerm := termPrime.Mul(fPoly).Add(term.Mul(fPrimeHalf))
		r = r.Sub(lTerm)
	}

	if u.IsZero() {
		return nil, nil, false
	}

	// extraG = u*y
	uRat, err := polyOverFieldToRationalFuncExact(u)
	if err != nil {
		return nil, nil, false
	}
	extraGRep := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, uRat, 1)
	extraG := NewAlgebraicFunction(extraGRep, ext)

	// newH = r/y = (r/f)*y
	rRat, err := polyOverFieldToRationalFuncExact(r)
	if err != nil {
		return nil, nil, false
	}
	reducedB := rRat.Div(f)
	newHRep := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, reducedB, 1)
	newH := NewAlgebraicFunction(newHRep, ext)

	return extraG, newH, true
}

// reduceQuadraticPolynomialRemainder peels off a derivative term from a polynomial
// remainder in a quadratic extension to expose simple poles for the logarithmic step.
//
// Specifically, when h = A + B·y with y² = Z(x) and B ≠ 0, we take g = (x/2)·B·y.
// Then h - D(g) = A + [(2Z - xZ')·B - 2xZ·B']/(4y), which has a 1/y tail whose residues
// are detected by IntegrateLogPart. Returns (g, h - D(g), true) when applied; otherwise
// returns (nil, nil, false) or (nil, nil, false).
func reduceQuadraticPolynomialRemainder(h *AlgebraicFunction, ext *AlgebraicExtension, D *polynomial.DiffOperator) (*AlgebraicFunction, *AlgebraicFunction, bool) {
	if ext == nil || ext.MinimalPoly == nil || ext.MinimalPoly.Degree() != 2 {
		return nil, nil, false
	}
	if isArcsinhPattern(h, ext) {
		return nil, nil, false
	}
	if !isPolynomialInExtension(h) {
		return nil, nil, false
	}
	// Only apply when the base variable has unit derivation (D(x) = 1).
	if D != nil {
		if deriv, ok := D.VarDeriv[ext.BaseVar]; ok && deriv != nil {
			if !deriv.IsConstant() || deriv.Num == nil || deriv.Den == nil || deriv.Num.Const == nil || deriv.Den.Const == nil {
				return nil, nil, false
			}
			if deriv.Num.Const.Cmp(big.NewRat(1, 1)) != 0 || deriv.Den.Const.Cmp(big.NewRat(1, 1)) != 0 {
				return nil, nil, false
			}
		}
	}

	// Extract the linear coefficient B of y in h; bail if higher powers appear.
	var B *polynomial.RationalFunc
	for t := h.Rep.Head; t != nil; t = t.Next {
		if t.Exp == 1 {
			if B == nil {
				B = t.Coeff
			} else {
				B = B.Add(t.Coeff)
			}
		} else if t.Exp > 1 && t.Coeff != nil && !t.Coeff.IsZero() {
			return nil, nil, false
		}
	}
	if B == nil || B.IsZero() {
		return nil, nil, false
	}

	// Heuristic: If B decays (deg(Num) < deg(Den)), do not reduce.
	// This avoids transforming simple poles like 1/y into complex expressions.
	if ext != nil && ext.BaseVar != "" {
		nDeg := polyMVDegreeOfVar(B.Num, ext.BaseVar)
		dDeg := polyMVDegreeOfVar(B.Den, ext.BaseVar)
		if nDeg < dDeg {
			return nil, nil, false
		}
	}

	// Build g = (x/2) * B * y.
	half := polynomial.NewRationalConst(big.NewRat(1, 2))
	xRat := polynomial.NewRationalFunc(polynomial.NewPolyVar(ext.BaseVar), polynomial.NewPolyConst(big.NewRat(1, 1)))
	gCoeff := B.Mul(xRat).Mul(half)

	// This step runs AFTER Hermite reduction, whose output has only simple finite poles
	// (Trager Ch.4 Cor 4.6, printed p.270) — the precondition of the residue formula of
	// Ch.5 Thm 5.2 (printed p.275), which evaluates r·g/D' at simple roots of D. Subtracting
	// D(g) keeps that invariant only when g has no finite poles, i.e. is integral; then dg
	// has no finite poles either and the step reshapes h only at infinity, which is its sole
	// purpose. g = C·y has minimal polynomial T² − C²·Z, so by Trager Ch.2 (printed p.245)
	// g is integral iff C²·Z ∈ K[x]. For y² = (2x+5)/x and B = (x−5)/(4(2x+5)) the
	// unguarded step reintroduced a double pole at the ramified place x = −5/2, the pole
	// denominator stopped being squarefree, R(z) vanished identically and ∫(2+5/x)^(-5/2) dx
	// was reported non-elementary; over Q(a,b,c,d) the same step blew the remainder up to
	// degree 35 and the residue resultant never returned.
	if !quadraticMultipleOfGeneratorIsIntegral(gCoeff, ext) {
		return nil, nil, false
	}
	gRep := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, gCoeff, 1)
	g := NewAlgebraicFunction(gRep, ext)

	// Compute h - D(g).
	gDeriv, err := g.Deriv(D)
	if err != nil {
		return nil, nil, false
	}
	minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
	hReduced := h.Add(gDeriv.Scale(minusOne))

	return g, hReduced, true
}

// quadraticMultipleOfGeneratorIsIntegral reports whether C·y is integral over K[x] for the
// model y² = Z. Its minimal polynomial is T² − C²·Z, so by Trager Ch.2 (printed p.245, "a
// function is integral over K[x] if and only if the coefficients [of its monic minimal
// polynomial] are in K[x]") this holds iff C²·Z has no denominator in the base variable.
// Anything it cannot decide (a non-pure quadratic model, a coefficient outside K(x)) is
// reported as not integral, so callers only transform when integrality is proved.
func quadraticMultipleOfGeneratorIsIntegral(C *polynomial.RationalFunc, ext *AlgebraicExtension) bool {
	if C == nil || ext == nil || ext.MinimalPoly == nil || ext.MinimalPoly.Degree() != 2 {
		return false
	}
	if C.IsZero() {
		return true
	}
	min := ext.MinimalPoly
	if min.Head == nil || min.Head.Exp != 2 || min.Head.Coeff == nil || !min.Head.Coeff.IsOne() || min.Head.Next != nil || min.Const == nil {
		return false
	}
	norm := C.Mul(C).Mul(min.Const.Neg())
	num, err := polyMVToPolyOverField(norm.Num, ext.BaseVar)
	if err != nil {
		return false
	}
	den, err := polyMVToPolyOverField(norm.Den, ext.BaseVar)
	if err != nil || den.IsZero() {
		return false
	}
	if den.Degree() <= 0 {
		return true
	}
	g, err := polynomial.PolyGCD(num, den)
	if err != nil || g == nil || g.Degree() <= 0 {
		return false
	}
	q, rem, err := polynomial.PolyDivide(den, g)
	return err == nil && rem.IsZero() && q.Degree() <= 0
}

// integrateQuadraticPolynomial handles the case where the extension is y^2 = Z.
// We seek g = u + v*y such that g' = A + B*y.
// This decouples into:
//  1. u' = A  (Standard Integration)
//  2. v' + (Z'/2Z)*v = B (Risch Differential Equation)
//     This transforms to the polynomial parametric equation:
//     Z*v' + (Z'/2)*v = Z*B - c
//     where c is a constant residue that generates a logarithmic term.
func integrateQuadraticPolynomial(f *AlgebraicFunction, ext *AlgebraicExtension, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (*polynomial.IntegrationResult, error) {
	if D == nil {
		return nil, fmt.Errorf("differential operator required")
	}

	// Construct a DifferentialField for the subfield k(baseVar) with any transcendentals
	// from D, excluding the algebraic extension variable.
	// IMPORTANT: For A-part integration, we need to use the original field's base variable
	// (typically "x"), not the algebraic extension's BaseVar (which may be transcendental like u1=tan(x)).
	// This allows proper integration of A when A depends on transcendental extensions.

	// Find the true base variable by looking for D(v) = 1 (constant derivative)
	trueBaseVar := ext.BaseVar // fallback
	for v, dv := range D.VarDeriv {
		if v != ext.ExtVar && dv != nil && dv.IsConstant() {
			if dv.Num != nil && dv.Num.Const != nil && dv.Den != nil && dv.Den.Const != nil {
				if dv.Num.Const.Cmp(big.NewRat(1, 1)) == 0 && dv.Den.Const.Cmp(big.NewRat(1, 1)) == 0 {
					trueBaseVar = v
					break
				}
			}
		}
	}

	newSubField := func() *polynomial.DifferentialField {
		sf := polynomial.NewDifferentialField(trueBaseVar)
		if D != nil {
			for v, dv := range D.VarDeriv {
				if v != ext.ExtVar {
					sf.DerivOp.VarDeriv[v] = dv
				}
			}
		}
		// Copy extensions from the original field (excluding algebraic extension)
		// This enables proper hypertangent integration for A-part
		if field != nil {
			// The declared parameters belong to every derived field (ParameterRegistry): the coupled solver of the B-part
			// refutes a linear system at a parameter point only over them (Ferratica-qxosg).
			sf.FreeParameters = field.FreeParameters
			for _, fieldExt := range field.Extensions {
				if fieldExt.Var != ext.ExtVar {
					sf.Extensions = append(sf.Extensions, fieldExt)
				}
			}
		}
		return sf
	}
	subField := newSubField()
	// The A-part may carry the imaginary unit: integrate it over Q(i) with i^2 + 1 = 0 known, not
	// with i free (Ferratica-hdo74; same convention as integrateViaRationalParameterization
	// and the klwpd base case: only i is passed, other algebraic constants stay as before). Only the
	// A-part's base-case integration gets it: the B-part Risch DE below keeps subField as before,
	// because its constant-field reduction over Q(i)(params) swelled RUBI 1.1.1.4 line 67
	// (c*i+d*i*x)/(sqrt(c+d*x)*sqrt(e+f*x)*sqrt(g+h*x)) from 54 s to > 360 s. A solution the
	// i-free RDE finds is still a solution over K; it only cannot certify "no solution".
	aField := subField
	if spec := polynomial.ImaginaryUnitConstantFieldSpec(field); spec != nil {
		aField = newSubField()
		aField.ConstField = spec
	}

	// 1. Extract Z from minimal poly y^2 - Z = 0
	// Minimal poly is y^2 + Const. So Z = -Const.
	if ext.MinimalPoly.Const == nil {
		return nil, fmt.Errorf("invalid quadratic minimal polynomial (no constant term)")
	}
	Z := ext.MinimalPoly.Const.Neg() // Z is a RationalFunc

	// 2. Compute Z'
	ZPrime := D.DerivRationalFunc(Z)

	// 3. Extract A and B from f = A + B*y
	var A *polynomial.RationalFunc
	if f.Rep.Const != nil {
		A = f.Rep.Const
	} else {
		A = polynomial.NewRationalZero()
	}

	var B *polynomial.RationalFunc
	for t := f.Rep.Head; t != nil; t = t.Next {
		if t.Exp == 1 {
			B = t.Coeff
		} else if t.Exp > 1 {
			return nil, fmt.Errorf("integrand has degree > 1 in y, not supported yet")
		}
	}
	if B == nil {
		B = polynomial.NewRationalZero()
	}

	// Result accumulation
	var rationalNum *polynomial.PolyOverField
	var rationalDen *polynomial.PolyOverField
	var logParts []polynomial.LogPart
	var arctanParts []*polynomial.RealLogTerm
	isElementary := true

	// 4. Solve u' = A (base-field integration)
	if !A.IsZero() {
		// Convert A to PolyOverField inputs for integration.
		// A is a RationalFunc in the base variable (ext.BaseVar), but it might be a fraction P/Q.
		// We must pass it as num/den to Integrate, otherwise RationalFuncToPolyOverField
		// will fail to polynomialize P/Q and return it as a "constant" coefficient, breaking
		// the integrator's assumption that coefficients are free of the integration variable.
		var aNum, aDen *polynomial.PolyOverField

		// Integrate reads its input in the top generator of aField, which need not be ext.BaseVar: the
		// base x of sqrt(x) under a tangent made it mix polynomials in x and in tan(x) and panic.
		aVar := aField.GetTopVariable()

		// Create 1 as PolyMV for helpers
		onePoly := polynomial.NewPolyConst(big.NewRat(1, 1))

		// Extract Numerator of A as PolyOverField
		aNumRf := polynomial.NewRationalFunc(A.Num, onePoly)
		aNum = polynomial.RationalFuncToPolyOverField(aNumRf, aVar)

		// Extract Denominator of A as PolyOverField
		aDenRf := polynomial.NewRationalFunc(A.Den, onePoly)
		aDen = polynomial.RationalFuncToPolyOverField(aDenRf, aVar)

		// Recursively integrate A in the subfield
		subResult, err := polynomial.Integrate(aNum, aDen, aField)
		if err != nil {
			return nil, fmt.Errorf("integration of rational part A failed: %w", err)
		}
		if !subResult.IsElementary {
			isElementary = false
		}

		// Accumulate results
		if subResult.RationalPartNum != nil {
			// u is in the base field, lift to extension (constant wrt y)
			subNumRF, err := polyOverFieldToRationalFuncExact(subResult.RationalPartNum)
			if err != nil {
				return nil, fmt.Errorf("failed converting subfield numerator to rational function: %w", err)
			}
			rationalNum = polynomial.RationalFuncToPolyOverField(subNumRF, ext.ExtVar)
			if subResult.RationalPartDen != nil {
				subDenRF, err := polyOverFieldToRationalFuncExact(subResult.RationalPartDen)
				if err != nil {
					return nil, fmt.Errorf("failed converting subfield denominator to rational function: %w", err)
				}
				rationalDen = polynomial.RationalFuncToPolyOverField(subDenRF, ext.ExtVar)
			} else {
				rationalDen = polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
			}
		}
		logParts = append(logParts, subResult.LogParts...)
		arctanParts = append(arctanParts, subResult.ArctanParts...)
	} else {
		rationalNum = polynomial.NewPolyOverFieldZero()
		rationalDen = polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	}

	// 5. Solve v' + (Z'/2Z)*v = B
	if logCoeff, ok := matchQuadraticLogCoeff(Z, B, D, ext.BaseVar); ok {
		logPart, ok := quadraticReciprocalLogPart(Z, logCoeff, D, ext.BaseVar, ext.ExtVar)
		if !ok {
			return nil, fmt.Errorf("no logarithm over K for the reciprocal radical of %s", Z)
		}
		logParts = append(logParts, logPart)
		return &polynomial.IntegrationResult{
			RationalPartNum: rationalNum,
			RationalPartDen: rationalDen,
			LogParts:        logParts,
			ArctanParts:     arctanParts,
			IsElementary:    isElementary,
		}, nil
	}

	// Use rational RDE solver when:
	// 1. B or Z have non-trivial denominators in baseVar, OR
	// 2. baseVar itself is transcendental with non-constant derivative (e.g., u=tan(x) where D(u)=1+u²)
	//    In this case, the polynomial RDE solver would compute D(u)=1 incorrectly.
	baseVarIsTranscendental := baseVarHasNonConstantDeriv(ext.BaseVar, D)
	if baseVarIsTranscendental && fieldHasAlgebraicVar(field, ext.BaseVar) {
		baseVarIsTranscendental = false
	}
	transBaseVar := ext.BaseVar
	scale, shift, ok := linearBaseVarForm(Z, transBaseVar)
	if !ok && Z != nil && Z.Den != nil && Z.Den.IsOne() && Z.Num != nil && Z.Num.Var != "" && Z.Num.Var != ext.ExtVar {
		candVar := Z.Num.Var
		if baseVarHasNonConstantDeriv(candVar, D) {
			if candScale, candShift, candOK := linearBaseVarForm(Z, candVar); candOK {
				transBaseVar = candVar
				scale, shift, ok = candScale, candShift, true
			}
		}
	}
	transBaseVarIsTranscendental := baseVarHasNonConstantDeriv(transBaseVar, D)
	if transBaseVarIsTranscendental && fieldHasAlgebraicVar(field, transBaseVar) {
		transBaseVarIsTranscendental = false
	}
	if transBaseVarIsTranscendental && ok &&
		!rationalFuncContainsOtherVar(B, transBaseVar) &&
		!rationalFuncContainsOtherVar(ZPrime, transBaseVar) {
		transRes, handled, err := integrateTranscendentalRadicand(B, ZPrime, ext, transBaseVar, scale, shift, field)
		if err != nil {
			return nil, fmt.Errorf("transcendental radicand integration failed: %w", err)
		}
		if handled && transRes != nil {
			rationalNum, rationalDen = combineRationalParts(rationalNum, rationalDen, transRes.RationalPartNum, transRes.RationalPartDen)
			logParts = append(logParts, transRes.LogParts...)
			arctanParts = append(arctanParts, transRes.ArctanParts...)
			if !transRes.IsElementary {
				isElementary = false
			}
			return &polynomial.IntegrationResult{
				RationalPartNum: rationalNum,
				RationalPartDen: rationalDen,
				LogParts:        logParts,
				ArctanParts:     arctanParts,
				IsElementary:    isElementary,
			}, nil
		}
	}

	useRationalRDE := baseVarIsTranscendental ||
		rationalFuncContainsOtherVar(B, ext.BaseVar) ||
		rationalFuncContainsOtherVar(Z, ext.BaseVar) ||
		polyMVContainsVar(B.Den, ext.BaseVar) ||
		polyMVContainsVar(Z.Den, ext.BaseVar)
	var vRat *polynomial.RationalFunc

	if useRationalRDE {
		half := polynomial.NewRationalConst(big.NewRat(1, 2))
		fRDE := ZPrime.Mul(half).Div(Z)
		var hasSol bool
		var err error
		fieldVar := ext.BaseVar
		if subField != nil {
			if topVar := subField.GetTopVariable(); topVar != "" {
				fieldVar = topVar
			}
		}
		vRat, hasSol, err = polynomial.RischDEGeneralFromRF(fRDE, B, subField.DerivOp, subField, fieldVar)
		if err != nil {
			return nil, fmt.Errorf("quadratic RDE solver failed: %w", err)
		}
		if !hasSol {
			isElementary = false
		}
		residualIsZero := true
		if hasSol && vRat != nil && !vRat.IsZero() {
			// Verify the solution against the full derivation; correct if a residual remains.
			Dv := D.DerivRationalFunc(vRat)
			residual := B.Sub(Dv.Add(fRDE.Mul(vRat))).Simplify()
			residualIsZero = residual == nil || residual.IsZero()
			if subField != nil && !residualIsZero {
				residualIsZero = polynomial.IsZeroInField(residual, subField)
			}
			if !residualIsZero {
				corrVar := fieldVar
				if !polyMVContainsVar(residual.Num, fieldVar) && !polyMVContainsVar(residual.Den, fieldVar) {
					corrVar = ext.BaseVar
				}
				corr, corrOK, corrErr := polynomial.RischDEGeneralFromRF(fRDE, residual, subField.DerivOp, subField, corrVar)
				if corrErr == nil && corrOK && corr != nil && !corr.IsZero() {
					vCandidate := vRat.Add(corr)
					DvCand := D.DerivRationalFunc(vCandidate)
					check := B.Sub(DvCand.Add(fRDE.Mul(vCandidate))).Simplify()
					checkZero := check == nil || check.IsZero()
					if subField != nil && !checkZero {
						checkZero = polynomial.IsZeroInField(check, subField)
					}
					if checkZero {
						vRat = vCandidate
						residualIsZero = true
					}
				}
			}
			if !residualIsZero {
				// Treat as no rational solution when the residual can't be eliminated.
				hasSol = false
				vRat = nil
				isElementary = false
			}
		}
		if !hasSol && !baseVarIsTranscendental {
			// Fallback: use genus-0 rational parameterization to recover log terms
			// when the rational RDE has no solution.
			if params, ok := tryRationalParameterization(ext, D, f); ok {
				if paramRes, err := integrateViaRationalParameterizationInField(f, params, D, field); err == nil && paramRes != nil {
					return algebraicResultToPolynomial(paramRes, ext.BaseVar)
				}
			}
		}
	} else {
		// Convert Z, B to PolyOverField (they are RationalFuncs in subfield).
		ZPoly := polynomial.RationalFuncToPolyOverField(Z, ext.BaseVar)
		BPoly := polynomial.RationalFuncToPolyOverField(B, ext.BaseVar)

		v, rem, solved, err := solveQuadraticPolynomialRDE(ZPoly, BPoly, subField.DerivOp, ext.BaseVar)
		if err != nil {
			return nil, fmt.Errorf("quadratic polynomial RDE solver failed: %w", err)
		}
		// ∫B·y dx = v·y + ∫rem/y dx. The remainder is a logarithm over K only when the leading
		// coefficient of Z is a square in K (quadraticReciprocalLog).
		if solved && rem != nil && !rem.IsZero() {
			remRat, err := polyOverFieldToRationalFuncExact(rem)
			if err != nil {
				return nil, fmt.Errorf("failed converting polynomial RDE remainder to rational function: %w", err)
			}
			dBase := D.DerivRationalFunc(polynomial.NewRationalFunc(polynomial.NewPolyVar(ext.BaseVar), polynomial.NewPolyConst(big.NewRat(1, 1))))
			var logPart polynomial.LogPart
			if dBase != nil && !dBase.IsZero() {
				logPart, solved = quadraticReciprocalLogPart(Z, remRat.Div(dBase), D, ext.BaseVar, ext.ExtVar)
			} else {
				solved = false
			}
			if solved {
				logParts = append(logParts, logPart)
			}
		}
		if !solved {
			// Same fallback as the rational branch: the genus-0 rational parameterization. Otherwise
			// decline (nil result), so the caller continues with the logarithmic part.
			if params, ok := tryRationalParameterization(ext, D, f); ok {
				if paramRes, err := integrateViaRationalParameterizationInField(f, params, D, field); err == nil && paramRes != nil {
					return algebraicResultToPolynomial(paramRes, ext.BaseVar)
				}
			}
			return nil, nil
		}
		if v != nil && !v.IsZero() {
			vRat, err = polyOverFieldToRationalFuncExact(v)
			if err != nil {
				return nil, fmt.Errorf("failed converting polynomial RDE solution to rational function: %w", err)
			}
		}
	}

	// 6. Construct result
	// Rational part from v: v * y
	if vRat != nil && !vRat.IsZero() {
		// v is in the base field. Lift it to PolyOverField(y) and add v*y.
		yTerm := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, vRat, 1)

		// Convert u to term
		uNum := rationalNum
		uDen := rationalDen

		// We want (uNum/uDen) + (vRat/1)*y
		// = (uNum + vRat*y*uDen) / uDen
		term2 := yTerm.Mul(uDen)

		rationalNum = uNum.Add(term2)
		// rationalDen remains uDen
	}

	return &polynomial.IntegrationResult{
		RationalPartNum: rationalNum,
		RationalPartDen: rationalDen,
		LogParts:        logParts,
		ArctanParts:     arctanParts,
		IsElementary:    isElementary,
	}, nil
}

func integrateTranscendentalRadicand(B, ZPrime *polynomial.RationalFunc, ext *AlgebraicExtension, baseVar string, scale, shift *polynomial.RationalFunc, field *polynomial.DifferentialField) (*polynomial.IntegrationResult, bool, error) {
	if B == nil || B.IsZero() {
		return nil, false, nil
	}
	if ext == nil || baseVar == "" || ext.ExtVar == "" {
		return nil, false, fmt.Errorf("missing algebraic extension variables")
	}
	if ZPrime == nil || ZPrime.IsZero() {
		return nil, false, fmt.Errorf("invalid radicand derivative")
	}

	yVar := ext.ExtVar
	yPoly := polynomial.NewPolyVar(yVar)
	ySquared := yPoly.Mul(yPoly)
	ySquaredRF := polynomial.NewRationalFunc(ySquared, polynomial.NewPolyConst(big.NewRat(1, 1)))

	baseSub := ySquaredRF
	if shift != nil && !shift.IsZero() {
		baseSub = baseSub.Sub(shift)
	}
	if scale != nil && !scale.IsZero() && !scale.IsOne() {
		baseSub = baseSub.Div(scale)
	}

	subs := map[string]*polynomial.RationalFunc{baseVar: baseSub}
	bSub, err := substituteRationalWithMap(B, subs)
	if err != nil {
		return nil, false, err
	}
	zPrimeSub, err := substituteRationalWithMap(ZPrime, subs)
	if err != nil {
		return nil, false, err
	}
	if zPrimeSub == nil || zPrimeSub.IsZero() {
		return nil, false, fmt.Errorf("radicand derivative vanished after substitution")
	}

	two := polynomial.NewRationalConst(big.NewRat(2, 1))
	integrand := bSub.Mul(two).Mul(ySquaredRF).Div(zPrimeSub).Simplify()

	num := polynomial.PolyMVToPolyOverField(integrand.Num, yVar)
	den := polynomial.PolyMVToPolyOverField(integrand.Den, yVar)

	yField := polynomial.NewDifferentialField(yVar)
	yField.ConstField = polynomial.ImaginaryUnitConstantFieldSpec(field) // i stays algebraic (hdo74)
	result, err := polynomial.Integrate(num, den, yField)
	if err != nil {
		return nil, false, err
	}
	return result, true, nil
}

func combineRationalParts(num1, den1, num2, den2 *polynomial.PolyOverField) (*polynomial.PolyOverField, *polynomial.PolyOverField) {
	if num1 == nil {
		num1 = polynomial.NewPolyOverFieldZero()
	}
	if den1 == nil || den1.IsZero() {
		den1 = polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	}
	if num2 == nil {
		num2 = polynomial.NewPolyOverFieldZero()
	}
	if den2 == nil || den2.IsZero() {
		den2 = polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	}
	if num2.IsZero() {
		return num1, den1
	}
	if num1.IsZero() {
		return num2, den2
	}
	return num1.Mul(den2).Add(num2.Mul(den1)), den1.Mul(den2)
}

func linearBaseVarForm(r *polynomial.RationalFunc, baseVar string) (*polynomial.RationalFunc, *polynomial.RationalFunc, bool) {
	if r == nil || r.IsZero() {
		return nil, nil, false
	}
	if r.Den == nil || !r.Den.IsOne() {
		return nil, nil, false
	}
	num := r.Num
	if num == nil || num.Var != baseVar || num.Head == nil || num.Head.Exp != 1 {
		return nil, nil, false
	}
	if num.Head.Coeff == nil || !num.Head.Coeff.IsConstant() || num.Head.Coeff.Const == nil {
		return nil, nil, false
	}
	scale := new(big.Rat).Set(num.Head.Coeff.Const)
	if scale.Sign() == 0 {
		return nil, nil, false
	}
	shift := big.NewRat(0, 1)
	if num.Const != nil {
		shift = new(big.Rat).Set(num.Const)
	}
	if num.Head.Next != nil {
		if num.Head.Next.Exp != 0 || num.Head.Next.Next != nil {
			return nil, nil, false
		}
		if num.Head.Next.Coeff == nil || !num.Head.Next.Coeff.IsConstant() || num.Head.Next.Coeff.Const == nil {
			return nil, nil, false
		}
		if shift.Sign() != 0 {
			shift = shift.Add(shift, num.Head.Next.Coeff.Const)
		} else {
			shift = new(big.Rat).Set(num.Head.Next.Coeff.Const)
		}
	}
	return polynomial.NewRationalConst(scale), polynomial.NewRationalConst(shift), true
}

// quadraticReciprocalLog returns s and L = y + s·x + b/(2s) with D(log L) = s·D(x)/y on
// y² = Z = a·x² + b·x + c, where s² = a in the coefficient field K. With u = s·x + b/(2s),
// D(Z) = (2s²·x + b)·D(x) = 2s·u·D(x), so D(y) = s·u·D(x)/y and D(y + u) = s·D(x)·(y + u)/y.
// For Z = x² + K this is log(x + y), the only argument the polynomial route used to emit.
//
// ok=false when a is not a square in K: ∫dx/y then needs the constant √a (its residues at the
// two places over x = ∞ are ±1/√a), which the logarithmic part adjoins and this route must not
// invent (Trager Ch.1, printed p.238).
func quadraticReciprocalLog(Z *polynomial.RationalFunc, baseVar, extVar string) (s *polynomial.RationalFunc, arg *polynomial.PolyOverField, ok bool) {
	if Z == nil || Z.Den == nil || polyMVContainsVar(Z.Den, baseVar) || polyMVContainsVar(Z.Den, extVar) {
		return nil, nil, false
	}
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	a, b, _, ok := radicandQuadraticCoeffsInK(polynomial.NewRationalFunc(Z.Num, one), baseVar)
	if !ok {
		return nil, nil, false
	}
	den := polynomial.NewRationalFunc(Z.Den, one)
	a, b = a.Div(den), b.Div(den)
	s, ok = exactSquareRootInK(a)
	if !ok || s == nil || s.IsZero() {
		return nil, nil, false
	}
	u := s.Mul(polynomial.NewRationalFunc(polynomial.NewPolyVar(baseVar), one))
	if !b.IsZero() {
		u = u.Add(b.Div(s.Mul(polynomial.NewRationalConst(big.NewRat(2, 1)))))
	}
	arg = polynomial.NewPolyOverFieldMonomial(extVar, polynomial.NewRationalOne(), 1).Add(polynomial.NewPolyOverFieldConst(u))
	return s, arg, true
}

// quadraticReciprocalLogPart is ∫r·D(x)/y dx = (r/s)·log(y + s·x + b/(2s)) for a constant r; see
// quadraticReciprocalLog for when it declines.
func quadraticReciprocalLogPart(Z, r *polynomial.RationalFunc, D *polynomial.DiffOperator, baseVar, extVar string) (polynomial.LogPart, bool) {
	s, arg, ok := quadraticReciprocalLog(Z, baseVar, extVar)
	if !ok || r == nil {
		return polynomial.LogPart{}, false
	}
	if dr := D.DerivRationalFunc(r); dr == nil || !dr.IsZero() {
		return polynomial.LogPart{}, false
	}
	return polynomial.LogPart{CoeffPoly: polynomial.NewPolyOverFieldConst(r.Div(s)), ArgPoly: arg}, true
}

// baseVarHasNonConstantDeriv checks if the given variable has a non-constant derivative
// in the differential operator. This detects transcendental variables like u=tan(x)
// where D(u) = 1+u² rather than 1.
func baseVarHasNonConstantDeriv(varName string, D *polynomial.DiffOperator) bool {
	if D == nil || D.VarDeriv == nil {
		return false
	}
	dVar, exists := D.VarDeriv[varName]
	if !exists || dVar == nil {
		return false
	}
	// Check if D(var) is non-constant
	// A constant derivative would be just a number (like 1 for D(x)=1)
	// Non-constant means the derivative involves variables (like 1+u² for D(u))
	numIsConst := dVar.Num.Var == "" || (dVar.Num.Head == nil && dVar.Num.Const != nil)
	denIsConst := dVar.Den.Var == "" || (dVar.Den.Head == nil && dVar.Den.Const != nil)
	if numIsConst && denIsConst {
		return false // D(var) is a constant
	}
	return true // D(var) involves variables
}

func fieldHasAlgebraicVar(field *polynomial.DifferentialField, varName string) bool {
	if field == nil || varName == "" {
		return false
	}
	for _, ext := range field.Extensions {
		if ext == nil || ext.Type != polynomial.ExtensionAlgebraic {
			continue
		}
		if ext.Var == varName {
			return true
		}
	}
	return false
}

func matchQuadraticLogCoeff(Z, B *polynomial.RationalFunc, D *polynomial.DiffOperator, baseVar string) (*polynomial.RationalFunc, bool) {
	if Z == nil || B == nil || D == nil || B.IsZero() {
		return nil, false
	}
	if polyMVContainsVar(Z.Den, baseVar) {
		return nil, false
	}

	zPoly := polynomial.RationalFuncToPolyOverField(Z, baseVar)
	if zPoly.Var != baseVar || zPoly.Degree() != 2 || zPoly.Head == nil || zPoly.Head.Exp != 2 || zPoly.Head.Coeff == nil || !zPoly.Head.Coeff.IsOne() {
		return nil, false
	}
	if zPoly.Head.Next != nil {
		return nil, false
	}
	if zPoly.Const != nil {
		if polyMVContainsVar(zPoly.Const.Num, baseVar) || polyMVContainsVar(zPoly.Const.Den, baseVar) {
			return nil, false
		}
	}

	basePolyMV := polynomial.NewPolyVar(baseVar)
	baseRat := polynomial.NewRationalFunc(basePolyMV, polynomial.NewPolyConst(big.NewRat(1, 1)))
	dBase := D.DerivRationalFunc(baseRat)
	if dBase == nil || dBase.IsZero() {
		return nil, false
	}
	ratio := B.Mul(Z).Div(dBase)
	if deriv := D.DerivRationalFunc(ratio); deriv != nil && deriv.IsZero() {
		return ratio, true
	}

	return nil, false
}

// solveQuadraticPolynomialRDE finds the polynomial part of ∫B·y dx on y² = Z, Z and B in K[x]:
// a polynomial v and a remainder r with
//
//	Z·D(v) + (D(Z)/2)·v + r = Z·B,   deg r < deg Z - 1,
//
// so that D(v·y) = (Z·D(v) + (D(Z)/2)·v)·y/Z gives ∫B·y dx = v·y + ∫r/y dx. This is Schultz
// (4.7)-(4.9), p.13, for the integral basis {1, y}: η = y, E = b = Z, deg v ≤ deg B + 1 by (4.9),
// and the g-part r has deg r + δ < deg b, so r is a constant when deg Z = 2.
//
// L(v) = Z·D(v) + (D(Z)/2)·v maps x^k to degree k + deg Z - 1 with leading coefficient
// D(x)·lc(Z)·(k + deg Z/2) ≠ 0, so cancelling the leading term of the remainder strictly lowers its
// degree, and the reduction ends after at most deg B + 2 steps (one per degree from deg(Z·B) down
// to deg Z - 1). The previous loop allowed deg B + 1, one short whenever Z has a linear term, and
// handed the non-constant leftover back as a log coefficient (Ferratica-hryqo).
//
// ok=false means no (v, r) of this shape: r ≠ 0 with deg Z ≠ 2, where ∫r/y dx is not the
// logarithm the caller builds, or a reduction step that did not lower the degree. It is a decline of
// this route only, never a proof of non-elementarity.
func solveQuadraticPolynomialRDE(Z, B *polynomial.PolyOverField, D *polynomial.DiffOperator, fieldVar string) (v, r *polynomial.PolyOverField, ok bool, err error) {
	if Z == nil || Z.IsZero() {
		return nil, nil, false, fmt.Errorf("Z must be non-zero")
	}
	if B == nil || B.IsZero() {
		return polynomial.NewPolyOverFieldZero(), polynomial.NewPolyOverFieldZero(), true, nil
	}
	DZ, err := D.DerivPolyOverField(Z)
	if err != nil {
		return nil, nil, false, fmt.Errorf("failed to compute D(Z): %w", err)
	}
	halfDZ := DZ.Mul(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(1, 2))))
	applyL := func(p *polynomial.PolyOverField) (*polynomial.PolyOverField, error) {
		Dp, err := D.DerivPolyOverField(p)
		if err != nil {
			return nil, err
		}
		return Z.Mul(Dp).Add(halfDZ.Mul(p)), nil
	}

	degZ := Z.Degree()
	v = polynomial.NewPolyOverFieldZero()
	r = Z.Mul(B)
	for maxSteps := B.Degree() + 2; !r.IsZero() && r.Degree() >= degZ-1; maxSteps-- {
		if maxSteps <= 0 {
			return nil, nil, false, nil
		}
		k := r.Degree() - degZ + 1
		monomial := polynomial.NewPolyOverFieldMonomial(fieldVar, polynomial.NewRationalOne(), k)
		Lk, err := applyL(monomial)
		if err != nil {
			return nil, nil, false, err
		}
		if Lk.Degree() != r.Degree() || Lk.LeadingCoeff().IsZero() {
			return nil, nil, false, nil
		}
		coeff := polynomial.NewPolyOverFieldConst(r.LeadingCoeff().Div(Lk.LeadingCoeff()))
		next := r.Sub(Lk.Mul(coeff))
		if !next.IsZero() && next.Degree() >= r.Degree() {
			return nil, nil, false, nil
		}
		v = v.Add(monomial.Mul(coeff))
		r = next
	}
	if !r.IsZero() && degZ != 2 {
		return nil, nil, false, nil
	}
	return v, r, true, nil
}

// convertPolynomialIntegrationResult converts a polynomial.IntegrationResult to an algebraic.IntegrationResult.
func convertPolynomialIntegrationResult(res *polynomial.IntegrationResult, ext *AlgebraicExtension) (*IntegrationResult, error) {
	if res == nil {
		return nil, nil
	}

	// 1. Convert RationalPart
	// The polynomial result has RationalPartNum (u + v*y) and RationalPartDen (usually 1).
	// We need to construct an AlgebraicFunction.
	// Assume Den is 1 for now (standard for algebraic integration of polynomials).
	// If Den != 1, we would need to invert it in the field, which requires Extended GCD in the extension.
	var ratPart *AlgebraicFunction
	if res.RationalPartNum != nil {
		// Lift Num/Den to AlgebraicFunction
		// If Den is not 1, we treat it as Num * (1/Den).
		// Currently integrateQuadraticPolynomial guarantees Den=1 derived from u.
		// If needed, implement generalized division.
		ratPart = NewAlgebraicFunction(res.RationalPartNum, ext)
	} else {
		ratPart = NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
	}

	// 2. Convert LogParts
	var logTerms []LogTerm
	for _, lp := range res.LogParts {
		// New LogTerm from polynomial LogPart
		term := LogTerm{}

		// Check if coefficient is constant (rational)
		if lp.CoeffPoly != nil && lp.CoeffPoly.Degree() < 1 {
			// Rational coefficient c
			term.Coeff = lp.CoeffPoly.Const

			// Argument is a polynomial in y (the extension variable).
			// Wrap it in AlgebraicFunction.
			term.Argument = NewAlgebraicFunction(lp.ArgPoly, ext)
		} else {
			// Algebraic coefficient (Sigma notation)
			term.CoeffPoly = lp.CoeffPoly
			term.AlgArgument = lp.ArgPoly
		}
		logTerms = append(logTerms, term)
	}

	return &IntegrationResult{
		RationalPart: ratPart,
		LogTerms:     logTerms,
		ArctanTerms:  res.ArctanParts,
		IsElementary: res.IsElementary,
	}, nil
}

// tryIntegrateAppendixA24ExpCase handles Trager Appendix A.2.4 (theta = exp(v))
// by viewing the radical generator as a hyperexponential monomial when the
// extension has the special shape y^n = theta with theta = baseVar and theta' = eta*theta.
func tryIntegrateAppendixA24ExpCase(
	f *AlgebraicFunction,
	ext *AlgebraicExtension,
	D *polynomial.DiffOperator,
) (*IntegrationResult, bool, error) {
	if f == nil || ext == nil || ext.MinimalPoly == nil || D == nil || D.VarDeriv == nil {
		return nil, false, nil
	}
	n, theta, ok := appendixA24SimpleRadicalOverBaseVar(ext)
	if !ok {
		return nil, false, nil
	}

	dTheta, ok := D.VarDeriv[ext.BaseVar]
	if !ok || dTheta == nil || dTheta.IsZero() {
		return nil, false, nil
	}
	eta := dTheta.Div(theta).Simplify()
	if eta == nil || eta.IsZero() {
		return nil, false, nil
	}
	// eta must live in the coefficient field, not depend on y.
	if polyMVContainsVar(eta.Num, ext.ExtVar) || polyMVContainsVar(eta.Den, ext.ExtVar) {
		return nil, false, nil
	}
	// Nor on theta: Trager App. A.2 (printed p.290, Trager/images/Appendix/page_287.png) needs
	// E = F(theta) with theta transcendental over F and theta'/theta = v' for some v in F. An eta
	// that mentions theta is not in F, so theta is not an exponential monomial over F. Observed
	// (Ferratica-hdo74): baseVar = y1 with D(y1) = -u/y1, i.e. y1 = sqrt(1-u^2) ALGEBRAIC
	// over k(u), gave eta = -u/y1^2 and a 70 s Risch DE run outside the theorem.
	if polyMVContainsVar(eta.Num, ext.BaseVar) || polyMVContainsVar(eta.Den, ext.BaseVar) {
		return nil, false, nil
	}

	oneOverN := polynomial.NewRationalConst(big.NewRat(1, int64(n)))
	yRF := polynomial.NewRationalFunc(
		polynomial.NewPolyVar(ext.ExtVar),
		polynomial.NewPolyConst(big.NewRat(1, 1)),
	)
	dY := eta.Mul(oneOverN).Mul(yRF).Simplify()

	// Convert the algebraic-function representation to a k(y)-rational function.
	fr := zPolyToRationalFunc(f.Rep)
	if fr == nil || fr.Den == nil || fr.Den.IsZero() {
		return nil, false, nil
	}
	fNum := polynomial.PolyMVToPolyOverField(fr.Num, ext.ExtVar)
	fDen := polynomial.PolyMVToPolyOverField(fr.Den, ext.ExtVar)
	if fNum == nil || fDen == nil || fDen.IsZero() {
		return nil, false, nil
	}

	Dh := D.Clone()
	if Dh == nil {
		Dh = &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{}}
	}
	if Dh.VarDeriv == nil {
		Dh.VarDeriv = map[string]*polynomial.RationalFunc{}
	}
	Dh.VarDeriv[ext.ExtVar] = dY

	hyperField := &polynomial.DifferentialField{
		BaseVar: ext.BaseVar,
		Extensions: []*polynomial.Extension{{
			Var:   ext.ExtVar,
			Type:  polynomial.ExtensionExp,
			Deriv: dY,
		}},
		DerivOp: Dh,
	}

	hyperRes, err := polynomial.IntegrateHyperexponential(fNum, fDen, hyperField, ext.ExtVar)
	if err != nil {
		return nil, false, err
	}
	if len(hyperRes.ExpLogParts) > 0 {
		// This conversion path currently maps only standard log terms.
		return nil, false, nil
	}

	ratNum := hyperRes.GNum
	if ratNum == nil {
		ratNum = polynomial.NewPolyOverFieldZero()
	}
	ratDen := hyperRes.GDen
	if ratDen == nil || ratDen.IsZero() {
		ratDen = polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	}
	if hyperRes.PolyPart != nil && !hyperRes.PolyPart.IsZero() {
		ratNum = ratNum.Add(hyperRes.PolyPart.Mul(ratDen))
	}

	ratPart, err := rationalToAlgebraicFunction(ratNum, ratDen, ext)
	if err != nil {
		return nil, false, err
	}

	var logTerms []LogTerm
	for _, lp := range hyperRes.LogParts {
		term := LogTerm{}
		if lp.CoeffPoly != nil && lp.CoeffPoly.Degree() < 1 {
			term.Coeff = lp.CoeffPoly.Const
			term.Argument = NewAlgebraicFunction(lp.ArgPoly, ext)
		} else {
			term.CoeffPoly = lp.CoeffPoly
			term.AlgArgument = lp.ArgPoly
		}
		logTerms = append(logTerms, term)
	}

	return &IntegrationResult{
		RationalPart: ratPart,
		LogTerms:     logTerms,
		IsElementary: hyperRes.IsElementary,
	}, true, nil
}

func appendixA24SimpleRadicalOverBaseVar(ext *AlgebraicExtension) (int, *polynomial.RationalFunc, bool) {
	if ext == nil || ext.MinimalPoly == nil || ext.ExtVar == "" || ext.BaseVar == "" {
		return 0, nil, false
	}
	m := ext.MinimalPoly
	if m.Var != ext.ExtVar || m.Head == nil || m.Head.Next != nil {
		return 0, nil, false
	}
	n := m.Head.Exp
	if n <= 1 || m.Head.Coeff == nil || !m.Head.Coeff.IsOne() {
		return 0, nil, false
	}
	if m.Const == nil || m.Const.IsZero() || !m.Const.Den.IsOne() {
		return 0, nil, false
	}
	theta := m.Const.Neg().Simplify()
	if theta == nil || theta.IsZero() || !theta.Den.IsOne() {
		return 0, nil, false
	}

	num := theta.Num
	if num == nil || num.Var != ext.BaseVar || num.Const != nil || num.Head == nil || num.Head.Next != nil {
		return 0, nil, false
	}
	if num.Head.Exp != 1 || num.Head.Coeff == nil || !num.Head.Coeff.IsOne() {
		return 0, nil, false
	}
	return n, theta, true
}

// --- Helpers for rational parameterization ---

func extractCoeff(p *polynomial.PolyMV, baseVar string, exp int) (*big.Rat, bool) {
	if p == nil || p.IsZero() {
		return big.NewRat(0, 1), true
	}
	if p.Var == "" {
		if exp == 0 {
			if p.Const == nil {
				return big.NewRat(0, 1), true
			}
			return new(big.Rat).Set(p.Const), true
		}
		return big.NewRat(0, 1), true
	}
	if p.Var != baseVar {
		return nil, false
	}
	if exp == 0 && p.Const != nil {
		return new(big.Rat).Set(p.Const), true
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp == exp {
			if t.Coeff.Var != "" || t.Coeff.Head != nil {
				return nil, false
			}
			if t.Coeff.Const == nil {
				return big.NewRat(0, 1), true
			}
			return new(big.Rat).Set(t.Coeff.Const), true
		}
	}
	return big.NewRat(0, 1), true
}

func isPerfectSquareInt(n *big.Int) (*big.Int, bool) {
	if n.Sign() < 0 {
		return nil, false
	}
	root := new(big.Int).Sqrt(n)
	if new(big.Int).Mul(root, root).Cmp(n) == 0 {
		return root, true
	}
	return nil, false
}

func sqrtRat(r *big.Rat) (*big.Rat, bool) {
	if r.Sign() < 0 {
		return nil, false
	}
	num := r.Num()
	den := r.Denom()
	rootNum, ok := isPerfectSquareInt(num)
	if !ok {
		return nil, false
	}
	rootDen, ok := isPerfectSquareInt(den)
	if !ok {
		return nil, false
	}
	return new(big.Rat).SetFrac(rootNum, rootDen), true
}

func powRationalFuncLocal(r *polynomial.RationalFunc, exp int) *polynomial.RationalFunc {
	if exp <= 0 {
		return polynomial.NewRationalOne()
	}
	result := polynomial.NewRationalOne()
	base := r
	n := exp
	for n > 0 {
		if n&1 == 1 {
			result = result.Mul(base)
		}
		n >>= 1
		if n > 0 {
			base = base.Mul(base)
		}
	}
	return result
}

// composeBaseVarRational returns r(x := sub) for r ∈ K(x), where K may carry symbolic
// parameters, by homogenised composition in K[x]: with sub = P/Q and N = Σ n_i x^i of degree
// d, N(P/Q) = (Σ n_i·P^i·Q^(d−i)) / Q^d, and likewise for the denominator. Every sum is taken
// over polynomials, so the only fractions ever added have constant (parameter-only)
// denominators. ok is false when r or sub is not of that shape; callers then fall back to the
// general substitution.
func composeBaseVarRational(r *polynomial.RationalFunc, baseVar string, sub *polynomial.RationalFunc) (*polynomial.RationalFunc, bool) {
	if r == nil || sub == nil || baseVar == "" {
		return nil, false
	}
	if r.IsZero() {
		return polynomial.NewRationalZero(), true
	}
	if polyMVContainsVar(sub.Num, baseVar) || polyMVContainsVar(sub.Den, baseVar) {
		return nil, false
	}
	P := polynomial.NewRationalFunc(sub.Num, polynomial.NewPolyConst(big.NewRat(1, 1)))
	Q := polynomial.NewRationalFunc(sub.Den, polynomial.NewPolyConst(big.NewRat(1, 1)))
	compose := func(p *polynomial.PolyMV) (*polynomial.RationalFunc, int, bool) {
		poly, err := polyMVToPolyOverField(p, baseVar)
		if err != nil {
			return nil, 0, false
		}
		d := poly.Degree()
		if d <= 0 {
			if poly.IsZero() {
				return polynomial.NewRationalZero(), 0, true
			}
			return poly.LeadingCoeff(), 0, true
		}
		coeff := make([]*polynomial.RationalFunc, d+1)
		if poly.Const != nil && !poly.Const.IsZero() {
			coeff[0] = poly.Const
		}
		for t := poly.Head; t != nil; t = t.Next {
			if t.Exp < 0 || t.Exp > d {
				return nil, 0, false
			}
			coeff[t.Exp] = t.Coeff
		}
		pPow := make([]*polynomial.RationalFunc, d+1)
		qPow := make([]*polynomial.RationalFunc, d+1)
		pPow[0], qPow[0] = polynomial.NewRationalOne(), polynomial.NewRationalOne()
		for i := 1; i <= d; i++ {
			pPow[i] = pPow[i-1].Mul(P)
			qPow[i] = qPow[i-1].Mul(Q)
		}
		sum := polynomial.NewRationalZero()
		for i := 0; i <= d; i++ {
			if coeff[i] == nil || coeff[i].IsZero() {
				continue
			}
			sum = sum.Add(coeff[i].Mul(pPow[i]).Mul(qPow[d-i]))
		}
		return sum, d, true
	}
	num, dn, ok := compose(r.Num)
	if !ok {
		return nil, false
	}
	den, dd, ok := compose(r.Den)
	if !ok || den.IsZero() {
		return nil, false
	}
	// r(P/Q) = (Ñ/Q^dn) / (M̃/Q^dd) = Ñ·Q^(dd−dn) / M̃.
	out := num.Div(den)
	if dd > dn {
		out = out.Mul(powRationalFuncLocal(Q, dd-dn))
	} else if dn > dd {
		out = out.Div(powRationalFuncLocal(Q, dn-dd))
	}
	return out, true
}

func substituteRationalWithMap(r *polynomial.RationalFunc, subs map[string]*polynomial.RationalFunc) (*polynomial.RationalFunc, error) {
	if r == nil || r.IsZero() {
		return polynomial.NewRationalZero(), nil
	}
	num, err := substitutePolyMVWithMap(r.Num, subs)
	if err != nil {
		return nil, err
	}
	den, err := substitutePolyMVWithMap(r.Den, subs)
	if err != nil {
		return nil, err
	}
	if den.IsZero() {
		return nil, errSubstitutionZeroDenominator
	}
	return num.Div(den), nil
}

// errSubstitutionZeroDenominator is returned by substituteRationalWithMap when the denominator
// vanishes at the substituted point, i.e. the rational function has a pole there.
var errSubstitutionZeroDenominator = errors.New("substitution resulted in zero denominator")

func substitutePolyMVWithMap(p *polynomial.PolyMV, subs map[string]*polynomial.RationalFunc) (*polynomial.RationalFunc, error) {
	if p == nil || p.IsZero() {
		return polynomial.NewRationalZero(), nil
	}

	// Determine the base for this level (variable replacement or plain variable)
	base := polynomial.NewRationalOne()
	if p.Var != "" {
		if sub, ok := subs[p.Var]; ok {
			base = sub
		} else {
			base = polynomial.NewRationalFunc(polynomial.NewPolyVar(p.Var), polynomial.NewPolyConst(big.NewRat(1, 1)))
		}
	}

	res := polynomial.NewRationalZero()

	if p.Const != nil {
		res = res.Add(polynomial.NewRationalConst(p.Const))
	}

	for t := p.Head; t != nil; t = t.Next {
		coeff, err := substitutePolyMVWithMap(t.Coeff, subs)
		if err != nil {
			return nil, err
		}
		term := coeff
		if t.Exp > 0 {
			term = term.Mul(powRationalFuncLocal(base, t.Exp))
		}
		res = res.Add(term)
	}

	return res, nil
}

func polyOverFieldContainsVarName(p *polynomial.PolyOverField, varName string) bool {
	if p == nil || p.IsZero() || varName == "" {
		return false
	}
	// Univariate in p.Var: if this is the target variable and degree>0, it contains it.
	if p.Var == varName && p.Head != nil {
		return true
	}
	// Also scan coefficients (they are RationalFunc over PolyMV).
	if p.Const != nil && (polyMVContainsVar(p.Const.Num, varName) || polyMVContainsVar(p.Const.Den, varName)) {
		return true
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff != nil && (polyMVContainsVar(t.Coeff.Num, varName) || polyMVContainsVar(t.Coeff.Den, varName)) {
			return true
		}
	}
	return false
}

func polyMVContainsVar(p *polynomial.PolyMV, varName string) bool {
	visited := make(map[*polynomial.PolyMV]bool)
	return polyMVContainsVarSafe(p, varName, visited)
}

func polyMVContainsVarSafe(p *polynomial.PolyMV, varName string, visited map[*polynomial.PolyMV]bool) bool {
	if p == nil || p.IsZero() {
		return false
	}
	if visited[p] {
		return false // Cycle detected; assume doesn't contain var (or return error? assumes false to break loop)
	}
	visited[p] = true

	// Debug removed
	if p.Var == varName {
		return true
	}
	for t := p.Head; t != nil; t = t.Next {
		if polyMVContainsVarSafe(t.Coeff, varName, visited) {
			return true
		}
	}
	return false
}

func polyMVContainsOtherVar(p *polynomial.PolyMV, baseVar string) bool {
	visited := make(map[*polynomial.PolyMV]bool)
	return polyMVContainsOtherVarSafe(p, baseVar, visited)
}

func polyMVContainsOtherVarSafe(p *polynomial.PolyMV, baseVar string, visited map[*polynomial.PolyMV]bool) bool {
	if p == nil || p.IsZero() {
		return false
	}
	if visited[p] {
		return false
	}
	visited[p] = true

	if p.Var != "" && p.Var != baseVar {
		return true
	}
	for t := p.Head; t != nil; t = t.Next {
		if polyMVContainsOtherVarSafe(t.Coeff, baseVar, visited) {
			return true
		}
	}
	return false
}

// polyMVContainsNonConstantVar reports whether p mentions a variable other than baseVar that is
// NOT a constant of the derivation D: a tower generator (any variable with a nonzero derivative
// entry) or, when D is nil, any other variable at all. A symbolic parameter (no derivative entry, or
// listed in D.ConstantVars) and an algebraic constant of field (entry D(c) = 0) are constants of K and are
// accepted. Coefficients are not reduced modulo the relation of an algebraic constant, so a caller that
// divides by a leading coefficient asks zeroInConstantField first; a caller that passes no field cannot,
// and gets no algebraic constants (Ferratica-g9bqr).
func polyMVContainsNonConstantVar(p *polynomial.PolyMV, baseVar string, D *polynomial.DiffOperator, field *polynomial.DifferentialField) bool {
	if D == nil {
		return polyMVContainsOtherVar(p, baseVar)
	}
	vars := map[string]bool{}
	polyMVVariablesInto(p, vars)
	for v := range vars {
		if v == baseVar {
			continue
		}
		if D.ConstantVars != nil && D.ConstantVars[v] {
			continue
		}
		dv, generator := D.VarDeriv[v]
		// DifferentialField.AddAlgebraicConstant records D(c) = 0.
		algebraicConstant := field != nil && dv != nil && dv.IsZero() && field.GetAlgebraicConstant(v) != nil
		if generator && !algebraicConstant {
			return true
		}
	}
	return false
}

// zeroInConstantField reports that c is zero modulo the relations of the field's algebraic constants, such as c1^2 - 2 for
// c1 = sqrt(2). A formally nonzero c with that property must not be divided by, nor counted as a leading coefficient.
func zeroInConstantField(c *polynomial.RationalFunc, field *polynomial.DifferentialField) bool {
	return c == nil || c.IsZero() || field != nil && polynomial.IsZeroInField(c, field)
}

// polyMVVariablesInto adds every variable name occurring in p to vars.
func polyMVVariablesInto(p *polynomial.PolyMV, vars map[string]bool) {
	if p == nil || p.IsZero() {
		return
	}
	if p.Var != "" {
		vars[p.Var] = true
	}
	for t := p.Head; t != nil; t = t.Next {
		polyMVVariablesInto(t.Coeff, vars)
	}
}

func rationalFuncContainsOtherVar(r *polynomial.RationalFunc, baseVar string) bool {
	if r == nil || r.IsZero() {
		return false
	}
	return polyMVContainsOtherVar(r.Num, baseVar) || polyMVContainsOtherVar(r.Den, baseVar)
}

// rationalToAlgebraic converts a rational function in x,y to an AlgebraicFunction when it is linear in y.
func rationalToAlgebraic(r *polynomial.RationalFunc, ext *AlgebraicExtension) (*AlgebraicFunction, bool) {
	if r == nil {
		return nil, false
	}

	// Convert Num and Den to algebraic functions in ext.ExtVar
	numPoly := polynomial.PolyMVToPolyOverField(r.Num, ext.ExtVar)
	denPoly := polynomial.PolyMVToPolyOverField(r.Den, ext.ExtVar)

	numAlg := NewAlgebraicFunction(numPoly, ext)
	denAlg := NewAlgebraicFunction(denPoly, ext)

	// Compute Num / Den algebraically (inverting Den modulo MinimalPoly)
	denInv, err := denAlg.Inv()
	if err != nil {
		return nil, false
	}
	res := numAlg.Mul(denInv)
	return res, true
}

// init registers the algebraic integrator with the polynomial package.
// This allows the polynomial.Integrate function to handle algebraic extensions.
func init() {
	polynomial.RegisterAlgebraicIntegrator(integrateFromPolynomial)
}

// integrateFromPolynomial is the bridge function that converts from the polynomial
// package's representation to the algebraic package's representation.
// D is the differential operator from the field tower for proper derivation.
func integrateFromPolynomial(fNum, fDen, minimalPoly *polynomial.PolyOverField, baseVar, extVar string, D *polynomial.DiffOperator, field *polynomial.DifferentialField, tracer polynomial.Tracer) (*polynomial.IntegrationResult, error) {
	if tracer == nil {
		tracer = polynomial.NoOpTracer{}
	}
	// 0. Trager's setting is K(u)(y) with d/du. Over a monomial base variable (u = tan(..),
	// exp(..)) the tower's derivation is D = D(u)·d/du, whose special factors defeat the Hermite
	// step; integrate f/D(u) with d/du instead (see rewriteToStandardBaseDerivation).
	if rw, ok := rewriteToStandardBaseDerivation(fNum, fDen, minimalPoly, baseVar, extVar, D, field); ok {
		tracer.AddStep("Base derivation", rw.describe(baseVar), "")
		res, err := integrateFromPolynomial(rw.fNum, rw.fDen, minimalPoly, baseVar, extVar, rw.D, rw.field, tracer)
		if err != nil {
			return nil, err
		}
		if res != nil && res.NonElementaryPart != nil && !res.NonElementaryPart.IsZero() {
			// The remainder is an integrand w.r.t. d/du; w.r.t. D it is h times that.
			res.NonElementaryPart = res.NonElementaryPart.Mul(rw.h).Simplify()
		}
		return res, nil
	}

	// 0b. Over a constant field containing sqrt(-1), put the integrand into lowest terms over
	// K = Q(i)(params): a factor common to numerator and denominator only modulo i^2+1 (for
	// example 1+u^2 = (1+i*u)(1-i*u) against a+i*a*u, which the step above has just introduced by
	// dividing by D(u) = f*(1+u^2)) is not cancelled by the ordinary free-symbol simplification,
	// and the residue construction then yields a root sum that is degenerate at i^2 = -1. A
	// presentation change only, never a decision; it declines (integrand unchanged) outside its
	// hypotheses. See polynomial/integrate_imaginary_constant_cancel.go (Ferratica-klwpd).
	if nNum, nDen, did := polynomial.NormalizeIntegrandOverImaginaryUnit(fNum, fDen, extVar, baseVar, field, tracer); did {
		fNum, fDen = nNum, nDen
	}

	// 0c. Galois descent over i (Trager App. A.1, printed pp.289-290; Ferratica-sat8k):
	// integrate the i-free parts f0, f1 of f = f0 + i*f1 over the i-free constant field instead of
	// computing on the lift where i is transcendental. Declines outside its hypotheses.
	if res, ok := integrateByImaginaryConjugateDescent(fNum, fDen, minimalPoly, baseVar, extVar, D, field, tracer); ok {
		return res, nil
	}

	// 1. Create the algebraic extension
	ext := NewAlgebraicExtension(minimalPoly, baseVar, extVar)
	tracer.PushSection("Algebraic Function Field (Trager)")
	defer tracer.PopSection()
	tracer.AddStep("Curve model",
		fmt.Sprintf("K(%s)[%s]/<minimal polynomial> (Trager Ch.5; validated presentation)", baseVar, extVar),
		minimalPoly.String())

	// Fast path: superelliptic simple-radical extension with linear radicand.
	//
	// If y^n = u(x) where u is affine-linear in x with constant derivative u'≠0,
	// then:
	//   D(u·y) = u'·y + u·D(y) = u'·y + u·(u'/(n·y^(n-1))) = u'·y + (u'/n)·y
	//         = ((n+1)/n)·u'·y
	// so:
	//   ∫ y dx = (n/(n+1))·(u/u')·y.
	//
	// This avoids expensive integral-basis construction for very common cases like
	// y^3 = x + a^2 with integrand y (see `polynomial/mixed_algebraic_constant_test.go`).
	if fast, ok := tryIntegrateExtVarOverLinearRadicand(fNum, fDen, minimalPoly, baseVar, extVar, D); ok {
		return fast, nil
	}

	// 2. Compute the integral basis. A simple radical whose model exceeds the integral-basis
	// guard but normalizes below it (y^4 = (x^3+x)^3 -> w^4 = x^3+x, Trager App. A.2, printed
	// p.290; Ferratica-0y53q.8) is passed on WITHOUT a basis: IntegrateWithFieldTraced
	// then integrates on the normalized model and transports the answer back.
	var basis *IntegralBasis
	var err error
	if _, normalizes := planRadicalExponentNormalization(ext, D); !normalizes {
		basis, err = ComputeIntegralBasis(ext)
	}
	if err == nil && basis != nil {
		tracer.AddStep("Integral basis",
			fmt.Sprintf("computed %d module generators for the integral closure (normal-at-infinity form; Trager Ch.6 p.280)", len(basis.Elements)), "")
	}
	if err != nil {
		// Some algebraic curves (notably higher-genus elliptic/superelliptic
		// presentations) can hit current integral-basis descent limitations.
		// For integration callers, report this as a conservative non-elementary
		// remainder instead of a hard error.
		if isIntegralBasisIterationFailure(err) {
			// Ferratica-orelk: a holomorphic nonzero integrand on a pure radical curve is
			// proved non-elementary without an integral basis.
			if res, ok := firstKindRadicalBridgeOutcome(fNum, fDen, ext, D, field); ok {
				traceAlgebraicOutcome(tracer, res, nil)
				return algebraicResultToPolynomial(res, ext.BaseVar)
			}
			nonElem, convErr := polyOverFieldFracToRationalFuncExact(fNum, fDen)
			if convErr != nil {
				return nil, fmt.Errorf("failed to convert non-elementary remainder to rational form: %w", convErr)
			}
			nonElem = nonElem.Simplify()
			return &polynomial.IntegrationResult{
				RationalPartNum:   polynomial.NewPolyOverFieldZero(),
				RationalPartDen:   polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()),
				IsElementary:      false,
				NonElementaryPart: nonElem,
			}, nil
		}
		return nil, fmt.Errorf("failed to compute integral basis: %w", err)
	}

	// 3. Convert the integrand fNum/fDen to an AlgebraicFunction
	// The integrand is (fNum/fDen) in the extension K(x)[y]/<minimalPoly>

	// Pre-processing: If fNum or fDen are constants but contain the extension variable,
	// reformulate them as proper polynomials in the extension variable.
	// This handles cases like x*y1 (where mainVar=y1, but x is outer variable),
	// preventing "isPolynomialInExtension" from rejecting valid polynomials.
	if fNum.Var == "" && fNum.Const != nil && polyMVContainsVar(fNum.Const.Num, extVar) {
		fNum = reformulateMixedPolynomial(fNum.Const.Num, extVar)
	}
	if fDen.Var == "" && fDen.Const != nil && polyMVContainsVar(fDen.Const.Num, extVar) {
		fDen = reformulateMixedPolynomial(fDen.Const.Num, extVar)
	}

	f, err := rationalToAlgebraicFunction(fNum, fDen, ext)
	if err != nil {
		return nil, fmt.Errorf("failed to convert integrand: %w", err)
	}

	// 4. Integrate with the differential operator
	result, err := IntegrateWithFieldTraced(f, basis, D, field, tracer)
	result, err = restoreGenusZeroPriorForBridge(result, err, fNum, fDen, minimalPoly, baseVar, extVar, field)
	traceAlgebraicOutcome(tracer, result, err)
	if err != nil {
		// The infinity-residue typed decline (Phase 6E) means the algebraic core cannot decide
		// this integrand — it may well be elementary with an infinity-divisor log term. For the
		// polynomial tower this must be a DECLINE-AND-CONTINUE, not a fatal error: the string
		// cascade has independent routes (e.g. the pseudo-elliptic Pell/continued-fraction
		// handler solves Trager's ∫x/√(x⁴+10x²−96x−71)dx). Report the conservative
		// non-elementary-remainder shape the tower already treats as "core declined"; the
		// honest typed error remains the contract at the algebraic API itself.
		// A degenerate residue polynomial is the same kind of undecided outcome.
		// A resultant guardrail overrun over Q(params) (polynomial.ErrCoefficientWorkBudget,
		// Ferratica-kj3a) is likewise "not decided here".
		// A residue polynomial R(z) whose coefficients still contain a non-constant generator
		// (ErrResidueCoefficientsNotConstant, Ferratica-v33p) is the same kind of
		// undecided outcome. Trager's residue construction needs R in K[z] with K the constants
		// (Trager Ch.1 printed p.237; Ch.5 printed p.275, "R can be computed without extending the
		// coefficient field"), so a leftover generator (the base variable, or a lower radical y1
		// with D(y1) != 0) means Trager's setting was violated UPSTREAM: the integrand involves a
		// lower non-constant generator that the caller could not descend (for example the
		// App. A.1 split of a radical compositum, Trager/images/Appendix/page_286.png and
		// page_287.png, printed pp.289-290, declined, and Integrate fell through to this wrapper
		// with y1 still in the coefficients). That is "not decided here", not a failure of the
		// integrand: the cascade's other routes (for example the two-linear-radicand t-space
		// route) may still answer, whereas a hard error ships "integration failed" for an
		// elementary integrand such as (1-2*x)^(3/2)*sqrt(3+5*x)/(2+3*x). The result is
		// reasonless and uncertified, never a non-elementary verdict (declining is not a proof).
		// A constructed log part that failed its exact derivative check with no completion
		// (ErrLogPartVerificationFailed, Ferratica-tyluj) is likewise undecided: the
		// construction missed, the integrand may be elementary, and the cascade's other routes
		// must still run instead of the user's integral failing with a hard error.
		if errors.Is(err, ErrInfinityResidueLogPartUnsupported) || errors.Is(err, ErrResiduePolynomialDegenerate) ||
			errors.Is(err, polynomial.ErrCoefficientWorkBudget) || errors.Is(err, ErrResidueCoefficientsNotConstant) ||
			errors.Is(err, ErrLogPartVerificationFailed) {
			nonElem, convErr := polyOverFieldFracToRationalFuncExact(fNum, fDen)
			if convErr != nil {
				return nil, fmt.Errorf("failed to convert undecided remainder to rational form: %w", convErr)
			}
			nonElem = nonElem.Simplify()
			return &polynomial.IntegrationResult{
				RationalPartNum:   polynomial.NewPolyOverFieldZero(),
				RationalPartDen:   polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()),
				IsElementary:      false,
				NonElementaryPart: nonElem,
			}, nil
		}
		// Constant-field-extension typed decline (quadraticConstantSubextensionRadicand):
		// the curve model y^2 = u*s(x)^2 hides a new constant sqrt(u), so the single-field
		// Trager machinery is out of contract. This must DECLINE-AND-CONTINUE so the
		// polynomial-side degenerate handlers (which treat sqrt(u) as a genuine constant
		// and integrate correctly) get to answer, rather than surfacing a hard error.
		if isIntegralBasisIterationFailure(err) {
			nonElem, convErr := polyOverFieldFracToRationalFuncExact(fNum, fDen)
			if convErr != nil {
				return nil, fmt.Errorf("failed to convert non-elementary remainder to rational form: %w", convErr)
			}
			nonElem = nonElem.Simplify()
			return &polynomial.IntegrationResult{
				RationalPartNum:   polynomial.NewPolyOverFieldZero(),
				RationalPartDen:   polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()),
				IsElementary:      false,
				NonElementaryPart: nonElem,
			}, nil
		}
		return nil, fmt.Errorf("algebraic integration failed: %w", err)
	}

	// 5. Convert result back to polynomial.IntegrationResult
	return algebraicResultToPolynomial(result, ext.BaseVar)
}

func isIntegralBasisIterationFailure(err error) bool {
	if err == nil {
		return false
	}
	msg := strings.ToLower(err.Error())
	return strings.Contains(msg, "integral basis iteration cycled") ||
		strings.Contains(msg, "without discriminant descent") ||
		strings.Contains(msg, "did not decrease discriminant square factors") ||
		strings.Contains(msg, "integral basis iteration exceeded") ||
		strings.Contains(msg, "integral basis model too large") ||
		// Modular-reduction limitation during integral-basis descent: a denominator
		// that is not invertible modulo the minimal polynomial (nontrivial gcd with
		// it, i.e. it vanishes on part of the curve) stalls the current basis
		// algorithm. This is a computational limitation, not a proof, so degrade to a
		// conservative non-elementary remainder rather than surfacing a hard
		// integration error. Triggered e.g. by sqrt(A^2+B^2*sin(x)^2)/sin(x).
		strings.Contains(msg, "not invertible mod") ||
		strings.Contains(msg, "not coprime") ||
		// Parametric curves whose discriminant factors have genuinely
		// rational-function (non-polynomial) coefficients over the parameter
		// field are a current integral-basis limitation, not a proof of
		// non-integrality — degrade to the conservative non-elementary
		// remainder rather than a hard error.
		strings.Contains(msg, "non-polynomial coefficients over the parameter field") ||
		// Constant-field-extension typed decline (quadraticConstantSubextensionRadicand):
		// the quadratic model y^2 = u*s(x)^2 hides a new constant sqrt(u) (e.g. y^2 = c*x^2),
		// so Trager's single-field algorithm is out of contract. Degrade to the conservative
		// non-elementary remainder so the polynomial-side degenerate handlers can answer.
		strings.Contains(msg, "constant-field extension in disguise") ||
		// Basis normalization at infinity over a curve whose leading coefficients carry
		// tower generators (e.g. an unharmonized tan(2x) beside tan(x)) is a typed
		// evalAtInfinity decline (Ferratica-wdwa made it error instead of
		// panic). It is a representation limitation, not an integrality proof; the
		// escaped hard error blocked the whole cascade so the trig-carrier last-resort
		// never ran on sqrt(cot(2x)/cot(x)) (Ferratica-cwlz). Degrade to the
		// conservative non-elementary remainder like the other basis limitations.
		strings.Contains(msg, "leading coefficient at infinity is not a nonzero rational constant")
}

func tryIntegrateExtVarOverLinearRadicand(
	fNum, fDen, minimalPoly *polynomial.PolyOverField,
	baseVar, extVar string,
	D *polynomial.DiffOperator,
) (*polynomial.IntegrationResult, bool) {
	if fNum == nil || fDen == nil || minimalPoly == nil {
		return nil, false
	}
	if baseVar == "" || extVar == "" {
		return nil, false
	}
	if D == nil || D.VarDeriv == nil {
		return nil, false
	}

	// Integrand must be exactly y (i.e. extVar^1) with denominator 1.
	if !fDen.IsOne() {
		return nil, false
	}
	if fNum.Var != extVar || fNum.Degree() != 1 || fNum.Head == nil || fNum.Head.Exp != 1 {
		return nil, false
	}
	if fNum.Const != nil && !fNum.Const.IsZero() {
		return nil, false
	}
	if fNum.Head.Coeff == nil || !fNum.Head.Coeff.IsOne() {
		return nil, false
	}
	if fNum.Head.Next != nil {
		// Ensure it is a single monomial.
		return nil, false
	}

	// Minimal polynomial must be y^n - u(x) with no intermediate y terms.
	if minimalPoly.Var != extVar || minimalPoly.Head == nil {
		return nil, false
	}
	n := minimalPoly.Degree()
	if n <= 1 {
		return nil, false
	}
	if minimalPoly.Head.Exp != n || minimalPoly.Head.Coeff == nil || !minimalPoly.Head.Coeff.IsOne() {
		return nil, false
	}
	if minimalPoly.Head.Next != nil {
		return nil, false
	}
	if minimalPoly.Const == nil || minimalPoly.Const.IsZero() {
		return nil, false
	}

	u := minimalPoly.Const.Neg() // u = -const term

	// IMPORTANT: This fast-path is only correct when the derivation on baseVar is constant
	// (i.e. D(D(baseVar)) = 0) and the radicand u is affine-linear in baseVar with
	// coefficients constant under D. Otherwise the formula produces the antiderivative
	// w.r.t. baseVar rather than the actual derivation.
	dBaseVar, ok := D.VarDeriv[baseVar]
	if !ok || dBaseVar == nil || dBaseVar.IsZero() {
		return nil, false
	}
	if !D.DerivRationalFunc(dBaseVar).IsZero() {
		return nil, false
	}

	// Require u to be affine in x with u' constant and non-zero.
	if u.Den == nil || u.Den.IsZero() || polyMVContainsVar(u.Den, baseVar) {
		return nil, false
	}

	// Interpret u.Num as a polynomial in baseVar even when its canonical top-level
	// variable differs (e.g. parameters like "a" can become the PolyMV.Var).
	uNumPOF, err := polynomial.PolyMVToPolyOverFieldByVar(u.Num, baseVar)
	if err != nil || uNumPOF == nil || uNumPOF.IsZero() {
		return nil, false
	}
	if uNumPOF.Degree() != 1 {
		return nil, false
	}
	lin := uNumPOF.LeadingCoeff()
	if lin == nil || lin.IsZero() {
		return nil, false
	}
	// linear coefficient must be constant w.r.t D
	if !D.DerivRationalFunc(lin).IsZero() {
		return nil, false
	}
	if uNumPOF.Const != nil && !D.DerivRationalFunc(uNumPOF.Const).IsZero() {
		return nil, false
	}

	denRF := polynomial.NewRationalFunc(u.Den, polynomial.NewPolyConst(big.NewRat(1, 1)))
	uPrime := lin.Mul(dBaseVar).Div(denRF)
	if uPrime.IsZero() {
		return nil, false
	}

	// coeff = (n/(n+1)) * (u/u') = (n/(n+1)) * (u.Num/linearCoeff)
	nRat := big.NewRat(int64(n), 1)
	n1Rat := big.NewRat(int64(n+1), 1)
	scale := polynomial.NewRationalConst(new(big.Rat).Quo(nRat, n1Rat))
	coeff := u.Div(uPrime).Mul(scale).Simplify()

	num := polynomial.NewPolyOverFieldMonomial(extVar, coeff, 1)
	den := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	return &polynomial.IntegrationResult{
		RationalPartNum: num,
		RationalPartDen: den,
		IsElementary:    true,
	}, true
}

// rationalToAlgebraicFunction converts fNum/fDen to an AlgebraicFunction.
func rationalToAlgebraicFunction(fNum, fDen *polynomial.PolyOverField, ext *AlgebraicExtension) (*AlgebraicFunction, error) {
	// Create numerator and denominator as AlgebraicFunctions
	numFunc := NewAlgebraicFunction(fNum, ext)
	denFunc := NewAlgebraicFunction(fDen, ext)

	// Compute num/den
	denInv, err := denFunc.Inv()
	if err != nil {
		return nil, fmt.Errorf("denominator is not invertible: %w", err)
	}

	return numFunc.Mul(denInv), nil
}

// algebraicResultToPolynomial converts the algebraic IntegrationResult back to polynomial form.
func algebraicResultToPolynomial(result *IntegrationResult, baseVar string) (*polynomial.IntegrationResult, error) {
	// Convert the rational part
	var ratNum, ratDen *polynomial.PolyOverField
	if result.RationalPart != nil && !result.RationalPart.Rep.IsZero() {
		// Try to simplify using the minimal polynomial relation
		ratNum = SimplifyRationalPartWithMinPoly(result.RationalPart)
		if ratNum == nil || ratNum.IsZero() {
			ratNum = result.RationalPart.Rep
		}
		ratDen = polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	} else {
		ratNum = polynomial.NewPolyOverFieldZero()
		ratDen = polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	}

	// Convert log terms
	var logParts []polynomial.LogPart
	var arctanParts []*polynomial.RealLogTerm

	// Include existing arctan terms from parameterization
	if result.ArctanTerms != nil {
		arctanParts = append(arctanParts, result.ArctanTerms...)
	}

	for _, lt := range result.LogTerms {
		// An arctan term's argument is a genuine field element and may involve the extension
		// variable, so it is carried through as a PolyMV (RealLogTerm.Arg may mention y1, the
		// same way a real log argument like log(x + y1) does).
		if lt.IsArctan {
			if lt.Argument == nil || lt.Argument.Rep == nil {
				continue
			}
			argRat, cerr := polynomial.PolyOverFieldToRationalFuncMultivariate(lt.Argument.Rep)
			if cerr != nil || argRat == nil {
				continue
			}
			arctanParts = append(arctanParts, &polynomial.RealLogTerm{
				Coeff:    lt.Coeff,
				Arg:      argRat,
				IsArctan: true,
			})
			continue
		}
		// Check if this is an arcsin term - add as RealLogTerm with IsArcsin=true
		if lt.IsArcsin {
			var argRat *polynomial.RationalFunc
			if lt.Argument != nil && lt.Argument.Rep != nil && lt.Argument.Rep.Const != nil {
				argRat = lt.Argument.Rep.Const
			} else if lt.Argument != nil && lt.Argument.Rep != nil {
				// Convert PolyOverField to RationalFunc for simple cases
				argRat = lt.Argument.Rep.Const
				if argRat == nil {
					// Fallback: use string to create a simple x RationalFunc
					argRat = polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
				}
			}
			arctanParts = append(arctanParts, &polynomial.RealLogTerm{
				Coeff:    lt.Coeff,
				Arg:      argRat,
				IsArcsin: true,
			})
			continue
		}

		var logPart polynomial.LogPart

		if lt.IsAlgebraic() {
			// Algebraic coefficient case: Σ_{CoeffPoly(α)=0} α·log(AlgArgument)
			// Only simplify coefficients when the residue polynomial is constant in the
			// base variable and the argument does NOT depend on the root variable.
			argPoly := lt.AlgArgument
			if lt.Argument != nil && lt.Argument.Rep != nil && !lt.Argument.Rep.IsZero() {
				argPoly = lt.Argument.Rep
			}
			if lt.BaseFieldArgument {
				if p, ok := baseFieldLogArgPoly(lt.Argument, baseVar); ok {
					argPoly = p
				}
			}
			simplifiedCoeff := lt.CoeffPoly
			// When a separate coefficient c(z) is carried, P's roots are paired with c, so
			// rewriting P would silently repair the pairing. Only simplify the bare-z form.
			if lt.CoeffPoly != nil && lt.RootCoeffPoly == nil {
				zVar := lt.CoeffPoly.Var
				coeffDependsOnBase := baseVar != "" && polyOverFieldDependsOnVarName(lt.CoeffPoly, baseVar)
				if !coeffDependsOnBase && (zVar == "" || !polyOverFieldDependsOnVarName(argPoly, zVar)) {
					simplifiedCoeff = simplifyCoeffPoly(lt.CoeffPoly)
				}
			}
			logPart = polynomial.LogPart{
				CoeffPoly:         simplifiedCoeff,
				ArgPoly:           simplifyLogArg(argPoly),
				RootCoeffPoly:     lt.RootCoeffPoly,
				ExplicitQuadratic: lt.ExplicitQuadratic,
				ExplicitRootPair:  lt.ExplicitRootPair && lt.RootCoeffPoly == nil,
				ExplicitRootPairConstantNorm: lt.ExplicitRootPair && lt.ExplicitRootPairConstantNorm &&
					lt.RootCoeffPoly == nil,
			}
		} else {
			// Rational coefficient case: c·log(v)
			logPart = polynomial.LogPart{
				CoeffPoly: polynomial.NewPolyOverFieldConst(lt.Coeff),
				ArgPoly:   lt.Argument.Rep,
			}
		}
		logParts = append(logParts, logPart)
	}

	return &polynomial.IntegrationResult{
		RationalPartNum:        ratNum,
		RationalPartDen:        ratDen,
		LogParts:               logParts,
		ArctanParts:            arctanParts,
		IsElementary:           result.IsElementary,
		NonElementaryReason:    certifiedNonElementaryReason(result),
		NonElementarySemantics: certifiedNonElementarySemantics(result),
		NonElementaryByMixedLogCase: certifiedNonElementaryReason(result) != "" &&
			result.Certificate.MixedLogCase != nil,
		// The conversion above carries the verified log terms and rational part unchanged
		// (only display simplifications of equal elements), so the certificate travels with it.
		CertifiedInFunctionField: result.IsElementary && result.VerifiedExactly,
	}, nil
}

// certifiedNonElementaryReason threads the PROVED reason to the polynomial layer (empty for
// elementary results and for conservative/descriptive declines), so outcome classification can
// distinguish certified non-elementary verdicts from unsupported cases.
func certifiedNonElementaryReason(result *IntegrationResult) string {
	if result == nil || result.IsElementary || result.Certificate == nil {
		return ""
	}
	if result.Certificate.provesNonElementary() {
		return result.Certificate.Reason
	}
	return ""
}

// certifiedNonElementarySemantics preserves the strongest exact AFF outcome
// across the algebraic -> polynomial package boundary. The classification is
// evidence-based: an Abelian outcome is emitted only when the exact
// first/second-kind reconstruction certificate is attached and verified.
func certifiedNonElementarySemantics(result *IntegrationResult) polynomial.IntegrationSemanticStatus {
	if result == nil || result.IsElementary || result.Certificate == nil {
		return ""
	}
	if classification := result.Certificate.AbelianClassification; classification != nil &&
		classification.ReconstructionVerified {
		return polynomial.IntegrationSemanticCertifiedAbelianIntegral
	}
	if result.Certificate.provesNonElementary() {
		return polynomial.IntegrationSemanticProvedNonElementary
	}
	return ""
}

// simplifyCoeffPoly tries to simplify an algebraic coefficient polynomial
// by computing the sum of its roots. For example, if P = -4z(z-1), the
// roots are 0 and 1, and their sum is 1, so we return a constant polynomial.
func simplifyCoeffPoly(p *polynomial.PolyOverField) *polynomial.PolyOverField {
	if p == nil || p.IsZero() {
		return p
	}

	// If constant, return as-is
	if p.Degree() == 0 {
		return p
	}

	// For linear: z + c has root -c, so coefficient is -c
	if p.Degree() == 1 {
		lc := p.LeadingCoeff()
		cc := p.Const
		if lc != nil && cc != nil {
			// root = -cc/lc
			negCC := cc.Neg()
			rootVal := negCC.Div(lc)
			return polynomial.NewPolyOverFieldConst(rootVal)
		}
		if lc != nil && cc == nil {
			// Root is 0
			return polynomial.NewPolyOverFieldConst(polynomial.NewRationalZero())
		}
	}

	// For quadratic az² + bz + c: roots sum to -b/a (Vieta's formulas)
	if p.Degree() == 2 {
		// Get leading coefficient (a)
		a := p.LeadingCoeff()

		// Get coefficient of z^1 (b)
		var b *polynomial.RationalFunc
		for t := p.Head; t != nil; t = t.Next {
			if t.Exp == 1 {
				b = t.Coeff
				break
			}
		}
		if b == nil {
			b = polynomial.NewRationalZero()
		}

		if a != nil && !a.IsZero() {
			// Sum of roots = -b/a
			negB := b.Neg()
			sumOfRoots := negB.Div(a)
			return polynomial.NewPolyOverFieldConst(sumOfRoots)
		}
	}

	// For higher degrees or if can't simplify, return original
	return p
}

func polyOverFieldDependsOnVarName(p *polynomial.PolyOverField, varName string) bool {
	if p == nil || varName == "" {
		return false
	}
	if p.Var == varName {
		return true
	}
	for t := p.Head; t != nil; t = t.Next {
		if rationalFuncDependsOnVarName(t.Coeff, varName) {
			return true
		}
	}
	if p.Const != nil && rationalFuncDependsOnVarName(p.Const, varName) {
		return true
	}
	return false
}

func rationalFuncDependsOnVarName(r *polynomial.RationalFunc, varName string) bool {
	if r == nil || varName == "" {
		return false
	}
	return polyMVContainsVar(r.Num, varName) || polyMVContainsVar(r.Den, varName)
}

// simplifyLogArg simplifies the log argument polynomial by removing
// negative leading coefficients. log(-u) is equivalent to log(u) + iπ,
// and for indefinite integration the constant iπ can be absorbed into C.
func simplifyLogArg(p *polynomial.PolyOverField) *polynomial.PolyOverField {
	if p == nil || p.IsZero() {
		return p
	}

	// Check if leading coefficient is negative
	lc := p.LeadingCoeff()
	if lc == nil {
		// Constant polynomial
		if p.Const != nil && !p.Const.IsZero() {
			// Check if constant is negative
			if constRat := extractConstantRat(p.Const); constRat != nil && constRat.Sign() < 0 {
				return p.Neg()
			}
		}
		return p
	}

	// Check if lc is a negative constant
	if lcRat := extractConstantRat(lc); lcRat != nil && lcRat.Sign() < 0 {
		return p.Neg()
	}

	return p
}

// extractConstantRat extracts a rational constant from a RationalFunc if it's constant.
func extractConstantRat(rf *polynomial.RationalFunc) *big.Rat {
	if rf == nil {
		return nil
	}
	if rf.Num.Degree() == 0 && rf.Den.Degree() == 0 {
		if rf.Num.Const != nil && rf.Den.Const != nil && rf.Den.Const.Sign() != 0 {
			result := new(big.Rat).Set(rf.Num.Const)
			result.Quo(result, rf.Den.Const)
			return result
		}
	}
	return nil
}

func polyMVDegreeOfVar(p *polynomial.PolyMV, varName string) int {
	if p == nil || p.IsZero() {
		return -1
	}
	if p.Var == varName {
		if p.Head != nil {
			return p.Head.Exp
		}
		return 0
	}
	maxDeg := 0
	if p.Const == nil {
		maxDeg = -1
	}
	for t := p.Head; t != nil; t = t.Next {
		d := polyMVDegreeOfVar(t.Coeff, varName)
		if d > maxDeg {
			maxDeg = d
		}
	}
	if maxDeg < 0 {
		return 0
	}
	return maxDeg
}

func solvePolynomialCoupledSystemAnsatz(
	A [][]*polynomial.RationalFunc,
	G []*polynomial.RationalFunc,
	D *polynomial.DiffOperator,
	baseVar string,
	field *polynomial.DifferentialField,
) ([]*polynomial.RationalFunc, bool) {
	if D == nil || baseVar == "" || len(G) == 0 {
		return nil, false
	}

	n := len(G)
	maxDeg := 0
	updateDeg := func(r *polynomial.RationalFunc) {
		if r == nil || r.IsZero() {
			return
		}
		nd := polyMVDegreeOfVar(r.Num, baseVar)
		dd := polyMVDegreeOfVar(r.Den, baseVar)
		if nd > maxDeg {
			maxDeg = nd
		}
		if dd > maxDeg {
			maxDeg = dd
		}
	}
	for i := range A {
		for j := range A[i] {
			updateDeg(A[i][j])
		}
	}
	for _, g := range G {
		updateDeg(g)
	}

	degBound := maxDeg + 1
	if degBound < 0 {
		degBound = 0
	}
	const maxDegreeCap = 6
	if degBound > maxDegreeCap {
		return nil, false
	}

	denoms := make([]*polynomial.PolyOverField, 0)
	addDenom := func(r *polynomial.RationalFunc) {
		if r == nil || r.IsZero() || r.Den == nil || r.Den.IsOne() {
			return
		}
		denoms = append(denoms, reformulateMixedPolynomial(r.Den, baseVar))
	}
	for i := range A {
		for j := range A[i] {
			addDenom(A[i][j])
		}
	}
	for _, g := range G {
		addDenom(g)
	}
	commonDen, err := polynomial.PolyLCMList(denoms)
	if err != nil || commonDen == nil || commonDen.IsZero() {
		commonDen = polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	}
	commonDenRF, err := polyOverFieldToRationalFuncExact(commonDen)
	if err != nil {
		return nil, false
	}

	rhsPolys := make([]*polynomial.PolyOverField, n)
	for i := 0; i < n; i++ {
		rhs := polynomial.NewRationalZero()
		if i < len(G) && G[i] != nil {
			rhs = G[i]
		}
		rhs = rhs.Mul(commonDenRF).Simplify()
		if rhs.Den != nil && !rhs.Den.IsOne() {
			return nil, false
		}
		rhsPolys[i] = reformulateMixedPolynomial(rhs.Num, baseVar)
	}

	unknowns := n * (degBound + 1)
	lhsPolys := make([][]*polynomial.PolyOverField, unknowns)

	for idx := 0; idx < unknowns; idx++ {
		comp := idx / (degBound + 1)
		pow := idx % (degBound + 1)

		hPoly := polyMVVarPow(baseVar, pow)
		hRF := polynomial.NewRationalFunc(hPoly, polynomial.NewPolyConst(big.NewRat(1, 1)))
		dh := D.DerivRationalFunc(hRF)

		lhsPolys[idx] = make([]*polynomial.PolyOverField, n)
		for i := 0; i < n; i++ {
			term := polynomial.NewRationalZero()
			if i == comp {
				term = term.Add(dh)
			}
			if i < len(A) && comp < len(A[i]) && A[i][comp] != nil && !A[i][comp].IsZero() {
				term = term.Add(A[i][comp].Mul(hRF))
			}
			if term == nil || term.IsZero() {
				lhsPolys[idx][i] = polynomial.NewPolyOverFieldZero()
				continue
			}
			term = term.Mul(commonDenRF).Simplify()
			if term.Den != nil && !term.Den.IsOne() {
				return nil, false
			}
			lhsPolys[idx][i] = reformulateMixedPolynomial(term.Num, baseVar)
		}
	}

	maxDegs := make([]int, n)
	for i := 0; i < n; i++ {
		maxDegs[i] = polyOverFieldDegree(rhsPolys[i])
	}
	for idx := 0; idx < unknowns; idx++ {
		for i := 0; i < n; i++ {
			d := polyOverFieldDegree(lhsPolys[idx][i])
			if d > maxDegs[i] {
				maxDegs[i] = d
			}
		}
	}

	eqCount := 0
	for i := 0; i < n; i++ {
		eqCount += maxDegs[i] + 1
	}
	aug := polynomial.NewRFMatrix(eqCount, unknowns+1)

	row := 0
	for i := 0; i < n; i++ {
		for k := 0; k <= maxDegs[i]; k++ {
			for idx := 0; idx < unknowns; idx++ {
				aug.Set(row, idx, polyOverFieldCoeffAt(lhsPolys[idx][i], k))
			}
			aug.Set(row, unknowns, polyOverFieldCoeffAt(rhsPolys[i], k))
			row++
		}
	}

	var solution []*polynomial.RationalFunc
	if field != nil {
		solution, err = polynomial.SolveLinearSystemAugmentedWithField(aug, field)
	} else {
		solution, err = polynomial.SolveLinearSystemAugmented(aug)
	}
	if err != nil || len(solution) != unknowns {
		return nil, false
	}

	for _, coeff := range solution {
		if coeff == nil {
			continue
		}
		if !polynomial.IsConstantInField(coeff, field) && !polynomial.IsConstantWithDerivation(coeff, D) {
			return nil, false
		}
	}

	H := make([]*polynomial.RationalFunc, n)
	for i := 0; i < n; i++ {
		poly := polynomial.NewPolyOverFieldZero()
		for k := 0; k <= degBound; k++ {
			coeff := solution[i*(degBound+1)+k]
			if coeff == nil || coeff.IsZero() {
				continue
			}
			term := polynomial.NewPolyOverFieldMonomial(baseVar, coeff, k)
			poly = poly.Add(term)
		}
		if poly.IsZero() {
			H[i] = polynomial.NewRationalZero()
			continue
		}
		hRF, err := polynomial.PolyOverFieldToRationalFuncMultivariate(poly)
		if err != nil {
			return nil, false
		}
		H[i] = hRF
	}

	if !verifyCoupledSystemSolution(A, G, H, D, field, baseVar) {
		return nil, false
	}

	return H, true
}

func polyMVVarPow(varName string, exp int) *polynomial.PolyMV {
	if exp <= 0 {
		return polynomial.NewPolyConst(big.NewRat(1, 1))
	}
	res := polynomial.NewPolyVar(varName)
	for i := 1; i < exp; i++ {
		res = res.Mul(polynomial.NewPolyVar(varName))
	}
	return res
}

func polyOverFieldToRationalFuncExact(p *polynomial.PolyOverField) (*polynomial.RationalFunc, error) {
	if p == nil || p.IsZero() {
		return polynomial.NewRationalZero(), nil
	}
	return polynomial.PolyOverFieldToRationalFuncMultivariate(p)
}

func polyOverFieldFracToRationalFuncExact(num, den *polynomial.PolyOverField) (*polynomial.RationalFunc, error) {
	numRF, err := polyOverFieldToRationalFuncExact(num)
	if err != nil {
		return nil, err
	}
	if den == nil || den.IsZero() {
		den = polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	}
	denRF, err := polyOverFieldToRationalFuncExact(den)
	if err != nil {
		return nil, err
	}
	if denRF == nil || denRF.IsZero() {
		return nil, fmt.Errorf("division by zero in PolyOverField fraction conversion")
	}
	return numRF.Div(denRF), nil
}

func polyOverFieldDegree(p *polynomial.PolyOverField) int {
	if p == nil || p.IsZero() {
		return 0
	}
	if p.Var == "" {
		return 0
	}
	return p.Degree()
}

func polyOverFieldCoeffAt(p *polynomial.PolyOverField, exp int) *polynomial.RationalFunc {
	if p == nil || p.IsZero() {
		return polynomial.NewRationalZero()
	}
	if p.Var == "" {
		if exp == 0 {
			if p.Const != nil {
				return p.Const
			}
		}
		return polynomial.NewRationalZero()
	}
	if exp == 0 {
		if p.Const != nil {
			return p.Const
		}
		return polynomial.NewRationalZero()
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp == exp {
			if t.Coeff != nil {
				return t.Coeff
			}
			return polynomial.NewRationalZero()
		}
		if t.Exp < exp {
			break
		}
	}
	return polynomial.NewRationalZero()
}

func verifyCoupledSystemSolution(
	A [][]*polynomial.RationalFunc,
	G []*polynomial.RationalFunc,
	H []*polynomial.RationalFunc,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
	baseVar string,
) bool {
	if D == nil {
		return false
	}
	n := len(G)
	for i := 0; i < n; i++ {
		lhs := polynomial.NewRationalZero()
		if i < len(H) && H[i] != nil {
			lhs = lhs.Add(D.DerivRationalFunc(H[i]))
		}
		for j := 0; j < n; j++ {
			if i >= len(A) || j >= len(A[i]) {
				continue
			}
			if A[i][j] == nil || A[i][j].IsZero() || H[j] == nil || H[j].IsZero() {
				continue
			}
			lhs = lhs.Add(A[i][j].Mul(H[j]))
		}
		rhs := polynomial.NewRationalZero()
		if i < len(G) && G[i] != nil {
			rhs = G[i]
		}
		diff := lhs.Sub(rhs).Simplify()
		if field != nil {
			if !polynomial.IsZeroInField(diff, field) {
				return false
			}
		} else if !diff.IsZero() {
			return false
		}
	}
	return true
}

// reformulateMixedPolynomial rewrites a PolyMV so that targetVar becomes the main variable.
// This is used to normalize inputs like x*y1 into PolyOverField(y1).
func reformulateMixedPolynomial(p *polynomial.PolyMV, targetVar string) *polynomial.PolyOverField {
	if p == nil || p.IsZero() {
		return polynomial.NewPolyOverFieldZero()
	}

	// Helper to extract terms
	// Returns map[exp] -> PolyMV (coefficient in other variables)
	coefficients := make(map[int]*polynomial.PolyMV)

	var recurse func(poly *polynomial.PolyMV, multiplier *polynomial.PolyMV)
	recurse = func(poly *polynomial.PolyMV, multiplier *polynomial.PolyMV) {
		if poly == nil || poly.IsZero() {
			return
		}

		if poly.Var == "" {
			if poly.Const != nil && poly.Const.Sign() != 0 {
				term := multiplier.Mul(polynomial.NewPolyConst(poly.Const))
				if coefficients[0] == nil {
					coefficients[0] = term
				} else {
					coefficients[0] = coefficients[0].Add(term)
				}
			}
			return
		}

		if poly.Var == targetVar {
			// Found target variable
			for t := poly.Head; t != nil; t = t.Next {
				term := multiplier.Mul(t.Coeff)
				if coefficients[t.Exp] == nil {
					coefficients[t.Exp] = term
				} else {
					coefficients[t.Exp] = coefficients[t.Exp].Add(term)
				}
			}
			// Constant term
			if poly.Const != nil && poly.Const.Sign() != 0 {
				term := multiplier.Mul(polynomial.NewPolyConst(poly.Const))
				if coefficients[0] == nil {
					coefficients[0] = term
				} else {
					coefficients[0] = coefficients[0].Add(term)
				}
			}
			return
		}

		// Recurse using generic multiplication
		for t := poly.Head; t != nil; t = t.Next {
			varTerm := polynomial.NewPolyVar(poly.Var)
			powTerm := polynomial.NewPolyConst(big.NewRat(1, 1))
			for i := 0; i < t.Exp; i++ {
				powTerm = powTerm.Mul(varTerm)
			}
			newMult := multiplier.Mul(powTerm)
			recurse(t.Coeff, newMult)
		}

		if poly.Const != nil && poly.Const.Sign() != 0 {
			term := multiplier.Mul(polynomial.NewPolyConst(poly.Const))
			if coefficients[0] == nil {
				coefficients[0] = term
			} else {
				coefficients[0] = coefficients[0].Add(term)
			}
		}
	}

	recurse(p, polynomial.NewPolyConst(big.NewRat(1, 1)))

	// Build result
	var res *polynomial.PolyOverField
	for exp, coeff := range coefficients {
		if coeff == nil || coeff.IsZero() {
			continue
		}
		coeffRat := polynomial.NewRationalFunc(coeff, polynomial.NewPolyConst(big.NewRat(1, 1)))
		term := polynomial.NewPolyOverFieldMonomial(targetVar, coeffRat, exp)
		if res == nil {
			res = term
		} else {
			res = res.Add(term)
		}
	}
	if res == nil {
		return polynomial.NewPolyOverFieldZero()
	}
	return res
}

// maxExactRemainderCoefficientTerms bounds the coefficient weight (numerator plus denominator
// terms) of the remainder completeLogPartWithExactRemainder hands to RischDEAlgebraic; see the
// section 7 note at its use.
const maxExactRemainderCoefficientTerms = 4000

// completeLogPartWithExactRemainder attempts h = D(G) + Σ dlog(terms) for degree ≥ 3 towers:
// the terms are residue-correct (certificate-backed), so h − Σ dlog(terms) has no finite
// residues; when that remainder is an EXACT differential, RischDEAlgebraic finds G
// constructively (a non-exact remainder — a first/second-kind component, i.e. a genuinely
// non-elementary integrand — has no solution and this declines). The remainder is computed
// exactly for both rational-coefficient and RootSum log terms, and the returned G is
// re-verified by differentiation before acceptance.
func completeLogPartWithExactRemainder(
	h *AlgebraicFunction,
	terms []LogTerm,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (*AlgebraicFunction, bool) {
	if h == nil || h.Rep == nil || basis == nil || basis.Extension == nil ||
		basis.Extension.MinimalPoly == nil || D == nil {
		return nil, false
	}
	ext := basis.Extension
	minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))

	remainder, okRem := logPartRemainderAfterTerms(h, terms, basis, D, field)
	if !okRem {
		return nil, false
	}
	// Reduce modulo the coefficient field before deciding. Over K = ℚ(α) the residual is zero only
	// after m(α) is applied; the unreduced test misses an exactly-cancelling remainder and sends
	// the zero differential to RischDEAlgebraic (the G8/G13 defect at a third gate).
	if algebraicFunctionIsZeroInField(remainder, field) {
		return NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext), true
	}
	// CLAUDE.md section 7 override (Ferratica-g85c4): a structural budget on the remainder
	// handed to RischDEAlgebraic. Over Q(a,b,c,d,e) the conic completion of RUBI 1.2.2.4's
	// x/((d+e*x^2)*(a+b*x^2+c*x^4)^(3/2)) (after u = x^2) leaves a remainder that is nonzero at
	// random rational parameter points, with one coefficient of 166 KB and parameter powers like
	// e^65: the finite log term does not cancel the residue at d+e*u, and the algebraic RDE then
	// runs for hours (RdeNormalDenominator's gcd) before it could report that no G exists. A
	// remainder above the budget declines here (ok = false, "not handled", never a verdict) and the
	// caller keeps its previous outcome. The correct version completes the log part exactly on the
	// parametric conic so that the remainder is zero; see the bead for the family.
	if w := polynomial.PolyOverFieldCoefficientWeight(remainder.Rep, maxExactRemainderCoefficientTerms); w > maxExactRemainderCoefficientTerms {
		return nil, false
	}

	deField := field
	if deField == nil {
		deField = polynomial.NewDifferentialField(ext.BaseVar)
	}
	deRes, err := polynomial.RischDEAlgebraic(
		polynomial.NewPolyOverFieldZero(), remainder.Rep, ext.MinimalPoly, ext.ExtVar, D, deField)
	if err != nil || deRes == nil || !deRes.HasSolution || deRes.Y == nil {
		return nil, false
	}
	G := NewAlgebraicFunction(deRes.Y, ext)
	dG, derr := G.Deriv(D)
	if derr != nil {
		return nil, false
	}
	// Same reduction on the ACCEPTANCE test: D(G) equals the remainder only modulo the constant's
	// relation. Fail-closed, so an undecidable coefficient rejects G rather than accepting it.
	if !algebraicFunctionIsZeroInField(dG.Add(remainder.Scale(minusOne)), field) {
		return nil, false
	}
	return G, true
}

// logPartRemainderAfterTerms computes ω = h − Σ dlog(terms) exactly (rational-coefficient and
// RootSum log terms alike, via logTermDerivative).
//
// THE COEFFICIENT FIELD IS A HYPOTHESIS, NOT AN OPTION. A RootSum term carrying RootCoeffPoly
// c(z) over K denotes Σ_{P(z)=0} c(z)·log v(z), whose derivative is the RELATIVE trace
// Tr_{L/K}(c(z)·v'/v). Bronstein Theorem 3.2.4 defines that trace over "the distinct embeddings of
// E in K̄ over K" — the embeddings that FIX K — so the orbit cannot be identified without knowing
// K. Called field-less, logTermDerivative cannot form it and declines, which made this function
// return false and left the 0e20 target declining downstream of a log part that had already
// verified exactly (Ferratica-ci6k). Passing no field is a missing hypothesis, not a
// default; nil keeps the historic ℚ-only behaviour for callers that genuinely have no K.
func logPartRemainderAfterTerms(
	h *AlgebraicFunction,
	terms []LogTerm,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	fields ...*polynomial.DifferentialField,
) (*AlgebraicFunction, bool) {
	if h == nil || h.Rep == nil || basis == nil || basis.Extension == nil || D == nil {
		return nil, false
	}
	// CLAUDE.md section 7 override (Ferratica-g85c4): the derivative of a RootSum log term
	// over Q(params) is a product of the term's argument with its derivative and the residue
	// polynomial's coefficients (quadraticRootSumLogDerivative); for RUBI 1.2.2.4's
	// x^7/((d+e*x^2)*(a+b*x^2+c*x^4)^(3/2)) that product alone never finished. The same structural
	// budget as the remainder bounds the inputs: h and every term's argument and residue polynomial.
	// Past it this declines (ok = false, "not handled", never a verdict).
	if polynomial.PolyOverFieldCoefficientWeight(h.Rep, maxExactRemainderCoefficientTerms) > maxExactRemainderCoefficientTerms {
		return nil, false
	}
	for _, term := range terms {
		for _, q := range []*polynomial.PolyOverField{term.AlgArgument, term.CoeffPoly, term.RootCoeffPoly} {
			if q != nil && polynomial.PolyOverFieldCoefficientWeight(q, maxExactRemainderCoefficientTerms) > maxExactRemainderCoefficientTerms {
				return nil, false
			}
		}
		if term.Argument != nil && term.Argument.Rep != nil &&
			polynomial.PolyOverFieldCoefficientWeight(term.Argument.Rep, maxExactRemainderCoefficientTerms) > maxExactRemainderCoefficientTerms {
			return nil, false
		}
	}
	sum := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), basis.Extension)
	for _, term := range terms {
		d, ok, derr := logTermDerivativeMemoized(term, basis, D, fields...)
		if derr != nil || !ok || d == nil {
			return nil, false
		}
		sum = sum.Add(d)
	}
	minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
	return h.Add(sum.Scale(minusOne)), true
}

// tryResidueFreeVerifiedOutcomes attempts the two VERIFIED outcomes available for a reduced
// differential h with no (usable) logarithmic part: the constructive exact solve
// (h = D(G), RischDE + re-verification ⇒ elementary) and the first/second-kind obstruction
// (proved non-elementary with Abelian classification). Both carry their own proofs, so they are
// sound wherever they succeed. The obstruction's exact reconstruction only shows h has no finite
// pole; residue-freeness over x = ∞ is a SEPARATE hypothesis that CertifyFirstSecondKindObstruction
// proves exactly (and declines without) — an exact reconstruction alone is not a residue proof
// (Ferratica-zoqh1). When both decline, a pure radical curve y^n = c*f^k gets the direct
// first-kind certificate (h dx holomorphic and nonzero, Ferratica-orelk), transferred to f
// only after f = D(g) + h is re-checked exactly. ok=false leaves the caller's previous behavior.
func tryResidueFreeVerifiedOutcomes(
	f *AlgebraicFunction,
	g *AlgebraicFunction,
	h *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (*IntegrationResult, bool) {
	if basis == nil || basis.Extension == nil || basis.Extension.MinimalPoly == nil ||
		basis.Extension.MinimalPoly.Degree() < 2 {
		return nil, false
	}
	if G, ok := completeLogPartWithExactRemainder(h, nil, basis, D, field); ok {
		return &IntegrationResult{
			RationalPart: g.Add(G),
			LogTerms:     nil,
			IsElementary: true,
		}, true
	}
	if obstruction, okObs, oerr := CertifyFirstSecondKindObstruction(h, basis, D); oerr == nil && okObs && obstruction != nil {
		res := buildNonElementaryResultWithReason(
			g, h, nil, basis, D,
			fmt.Sprintf("certified non-elementary (first/second-kind obstruction): %s", obstruction.Description))
		if res.Certificate != nil {
			res.Certificate.FirstSecondKindObstruction = obstruction
			if classification, okC := buildAbelianIntegralClassification(obstruction, basis); okC {
				res.Certificate.AbelianClassification = classification
			}
		}
		return res, true
	}
	if res, ok := firstKindRadicalOutcome(f, g, h, basis, D, field); ok {
		return res, true
	}
	return nil, false
}

// traceAlgebraicOutcome emits the final-certificate trace section for the AFF core outcome
// (plan Phase 8: curve model / integral basis / final certificate visibility).
func traceAlgebraicOutcome(tracer polynomial.Tracer, result *IntegrationResult, err error) {
	if tracer == nil {
		return
	}
	if err != nil {
		tracer.AddStep("Declined", err.Error(), "")
		return
	}
	if result == nil {
		return
	}
	if result.IsElementary {
		// Same evidence rule as for non-elementary outcomes: "Certified verdict" only for a
		// result the core differentiated back to this integrand (Ferratica-ua9ub).
		if result.verifiedAgainstIntegrand() {
			tracer.AddStep("Elementary",
				fmt.Sprintf("rational part plus %d logarithmic term(s); exact in the function field", len(result.LogTerms)), "")
			tracer.AddStep("Certified verdict",
				"verified elementary primitive in the algebraic function field: its exact derivative equals the integrand", "")
			return
		}
		tracer.AddStep("Elementary",
			fmt.Sprintf("rational part plus %d logarithmic term(s)", len(result.LogTerms)), "")
		tracer.AddStep("Unverified (no certificate)",
			"the core did not differentiate this primitive back to the integrand; it is a candidate, and the verification that follows decides it", "")
		return
	}
	if result.Certificate == nil {
		tracer.AddStep("Non-elementary (descriptive)", "no structured certificate", "")
		return
	}
	cert := result.Certificate
	if cert.Reason != "" {
		// Same evidence rule as the polynomial bridge: a reason without a typed proof is a
		// decline, and the public boundary reports it as undecided.
		if cert.provesNonElementary() {
			tracer.AddStep("Certified verdict", cert.Reason, "")
		} else {
			tracer.AddStep("Undecided (no certificate)", cert.Reason, "")
		}
	}
	traceCertificateWitnesses(tracer, cert)
}

// traceCertificateWitnesses prints the witnesses of cert's typed proofs, and those of the y¹
// component's proof when the verdict was transferred from it.
func traceCertificateWitnesses(tracer polynomial.Tracer, cert *NonElementaryCertificate) {
	if cert == nil {
		return
	}
	if c := cert.YDegreeComponent; c.proves() {
		tracer.AddStep("y-degree component (Trager App. A.1)", c.Description, "")
		traceCertificateWitnesses(tracer, c.Certificate)
	}
	if c := cert.FinitePlaceOrbitNonTorsion; c != nil {
		curve := c.Radicand
		if curve == "" {
			curve = fmt.Sprintf("x⁴ + %d", c.RadicandConst)
		}
		tracer.AddStep("Good-reduction witness",
			fmt.Sprintf("[P₊−P₋] orders %v in Jac(F_%d) vs %v in Jac(F_%d) on y² = %s; Hensel isolation witness p = %d",
				c.OrdersP, c.PrimeP, c.OrdersQ, c.PrimeQ, curve, c.IsolationPrime), "")
	}
	if c := cert.ResidueLatticeNonTorsion; c != nil {
		tracer.AddStep("Good-reduction witness",
			fmt.Sprintf("residue-lattice combination divisor C_%d: order %d in Jac(F_%d) vs %d in Jac(F_%d) (%s)",
				c.Direction, c.OrderP, c.PrimeP, c.OrderQ, c.PrimeQ, c.Proof), "")
	}
	if c := cert.ResidueOrbitNonTorsion; c != nil {
		tracer.AddStep("Good-reduction witness",
			fmt.Sprintf("residue-orbit place class of the degree-%d orbit (%s): %s", c.FactorDeg, c.Proof, c.Description), "")
		if w := c.Relation; w != nil {
			tracer.AddStep("Residue relation module", w.Description, "")
		}
	}
	if c := cert.QuadraticTorsionLogPart; c != nil {
		var orders []string
		for _, o := range c.Orbits {
			s := fmt.Sprintf("%s: l = %d", o.Orbit, o.Order)
			if o.OrderPinned && len(o.Reductions) > 0 {
				s += fmt.Sprintf(", the only order allowed by %s (Trager Cor 6.5)",
					quadraticTorsionOrderBound{Reductions: o.Reductions}.describe())
			}
			orders = append(orders, s)
		}
		proof := "holomorphic and nonzero at every place (exact checks)"
		if c.Obstruction != nil {
			proof = "a nonzero first/second-kind class (exact obstruction)"
		}
		tracer.AddStep("Torsion log part",
			fmt.Sprintf("generators with div(u_z) = l·(D_z − ι(D_z)) [%s]; remainder %s",
				strings.Join(orders, "; "), proof),
			compactAlgebraicTraceFormula(c.Remainder.String()))
	}
	if cert.InfinityNonTorsion != nil {
		c := cert.InfinityNonTorsion
		tracer.AddStep("Good-reduction witness",
			fmt.Sprintf("[∞₊−∞₋] order %d in Jac(F_%d) vs %d in Jac(F_%d) (mod-p Pell degrees)",
				c.OrderP, c.PrimeP, c.OrderQ, c.PrimeQ), "")
	}
	if cert.FirstSecondKindObstruction != nil {
		o := cert.FirstSecondKindObstruction
		tracer.AddStep("First/second-kind obstruction",
			fmt.Sprintf("first-kind coefficient %s; exact span bound r=%d; identity re-verified coefficient-wise; residues proved zero at every place (%d over x = ∞, residue-free=%v)",
				ratDisplay(o.FirstKindCoefficient), o.ExactSpanBound, o.InfinitePlaces, o.ResidueFreeVerified), "")
	}
	if cert.HolomorphicRemainder != nil {
		tracer.AddStep("Holomorphic remainder",
			fmt.Sprintf("h - sum dlog(terms) is a nonzero differential holomorphic at every place; R(Z) monomial of degree %d; %d infinity segment(s) checked",
				cert.HolomorphicRemainder.ResidueDegree, len(cert.HolomorphicRemainder.InfinityBounds)), "")
	}
	if c := cert.FirstKindRadical; c != nil {
		tracer.AddStep("First-kind differential",
			fmt.Sprintf("y^%d = c·f^%d with f squarefree of degree %d: %d nonzero term(s) c_j·y^j·dx, each with denominator dividing f^k_j and nonnegative order at the %d place(s) over x = ∞; integrand = D(g) + h re-checked exactly",
				c.N, c.RadicandPower, c.RadicandDegree, len(c.Terms), c.InfinitePlaces), "")
	}
	if c := cert.MixedLogCase; c != nil {
		tracer.AddStep("Logarithmic mixed case (Bronstein 1990)",
			fmt.Sprintf("%s: %s", c.Step, c.Theorem), "")
	}
	if c := cert.MixedExponentialCase; c != nil {
		tracer.AddStep("Exponential mixed case (Bronstein 1990)",
			fmt.Sprintf("%s: %s", c.Step, c.Theorem), "")
	}
	if c := cert.MixedResultantCriterion; c != nil {
		tracer.AddStep("Mixed resultant criterion",
			fmt.Sprintf("R(z) = %s; coefficient of z^%d in R/lc(R): %s, derivative %s ≠ 0 (%s)",
				c.Resultant, c.ZDegree, c.Coefficient, c.Derivative, c.Proof), "")
	}
	if cert.AbelianClassification != nil {
		tracer.AddStep("Abelian classification", cert.AbelianClassification.Description, "")
	}
}

func compactAlgebraicTraceFormula(s string) string {
	s = strings.TrimSpace(s)
	const maxTraceFormulaLen = 360
	if len(s) <= maxTraceFormulaLen {
		return s
	}
	return s[:maxTraceFormulaLen] + " ... [truncated]"
}
