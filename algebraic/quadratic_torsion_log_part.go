package algebraic

import (
	"fmt"
	"math/big"
	"strings"
	"sync"

	"ferratica/polynomial"
)

// Torsion log part on a quadratic curve, and the remainder certificate built on it.
//
// THE CASE. On y² = M(x) with an integrand odd in y, the residues at the two places over a pole
// x0 are opposite: the hyperelliptic involution ι: y ↦ −y negates the differential and swaps the
// places, so res_{ιQ} = −res_Q. For a residue orbit P(z) (an irreducible factor of Trager's R(z),
// K = Q[z]/(P)) let D_z be the divisor of the places with residue z. Then ι(D_z) is the divisor of
// the places with residue −z, and D_z, ι(D_z) are disjoint (a place in both would have residue
// z = −z = 0). The degree-0 divisor that decides the orbit is D_z − ι(D_z), NOT D_z minus poles at
// infinity: x/((x+1)·√(1+x⁴)) has residues ∓1/√2 at P± = (−1, ±√2), [P₋ − P₊] has order 2, and
// 2·P₋ is linearly equivalent to no divisor supported at infinity, so every construction that puts
// the generator's poles at infinity (the order ladder, the order-l divisor sum) finds nothing,
// while u = (y + √2·(x² + x + 1))/(x + 1)² has div(u) = 2·(P₋ − P₊): its numerator has norm
// 2(x²+x+1)² − (x⁴+1) = (x+1)⁴ and vanishes at P₋ only.
//
// THE SEARCH. Let Q(x) be the product of the K-primes under D_z (one per branch block; over each
// root of Q the two places are a residue-z place and its ι-image). A function u with
// div(u) ≥ l·D_z − l·ι(D_z) is u = N/Q^l with N regular at every finite place, N vanishing to order
// ≥ 2l on D_z, and N having at most the poles of Q^l at infinity. Its divisor has degree 0, so
// div(u) = l·(D_z − ι(D_z)) EXACTLY, and such a u exists iff that divisor is principal; the space
// is at most one-dimensional (two functions with the same divisor have a constant quotient).
//
//   - Span. M squarefree with rational coefficients, so the integral closure of K[x] is K[x][y]
//     (basis {1, y}). In doubled units (v₂(x) = −2, v₂(y) = −deg M at every place over ∞, which
//     is the true valuation for odd deg M, one ramified place, and twice it for even deg M), A(x) +
//     B(x)·y has pole order max(2·deg A, 2·deg B + deg M) at the worst place over ∞: the leading
//     terms of A and B·y can cancel at no more than one of the places, since y has opposite signs
//     at the two places for even deg M, and the parities differ for odd deg M. So the span
//     {xʲ, xʲ·y : 2j + i·deg M ≤ 2l·deg Q} is EXACTLY L(l·div_∞(Q)) ∩ K[x][y].
//   - Conditions. At an unramified residue place x − x0 is a uniformizer (Trager p.277), and N
//     vanishes to order ≥ 2l there iff N(x, Y_q) ≡ 0 (mod q^{2l}) for the Hensel lift Y_q of the
//     residue branch (kHenselLiftBranch, Modern Computer Algebra §9.4). These are the condition
//     rows of the order-2l divisor sum (kDivisorSumOrderContext.conditionRows).
//   - Confirmation. deg_x Norm(N) = 2l·deg Q (kFiniteDivisorIsExactOrderL) is checked exactly,
//     which says N has no finite zero besides 2l·D_z. A failure here contradicts the argument above
//     and DECLINES.
//
// THE LOG PART. Each orbit contributes Σ_{P(z)=0} (z/(2l))·log u_z. At a place with residue ρ the
// orbit of ρ contributes (ρ/(2l))·l = ρ/2, and the orbit of −ρ (the same orbit when P is even)
// contributes (−ρ/(2l))·(−l) = ρ/2, so the sum reproduces every finite residue.
//
// THE CERTIFICATE. ω = h − Σ dlog(terms) is computed exactly (logPartRemainderAfterTerms). The log
// part is a PROPOSAL; what proves non-elementarity is one of the two existing certificates on ω:
//
//   - CertifyHolomorphicRemainder: ω holomorphic at every place and nonzero. If h were
//     elementary, ω − dV would be a residue-free combination of logarithmic differentials, which
//     vanishes (Trager Ch.5 §1, printed p.273, eq. (3)), so ω = dV, V has no poles (Lemma 4.4,
//     printed p.269) and ω = 0.
//   - CertifyFirstSecondKindObstruction: ω residue-free at every place (proved there) and not
//     exact, by Schultz Lemma 5.3/5.5 (printed pp.18-21); the same p.273 argument makes "h
//     elementary" equivalent to "ω exact".
//
// Neither depends on the log part being right: a wrong generator leaves residues in ω and both
// certificates decline. An ω that is exactly zero means the log part is complete and the integral
// is ELEMENTARY; this route then declines and leaves the answer to the elementary routes, which
// already integrate such inputs (it is a proof-only route).
//
// SCOPE (declines, never verdicts): a degree-2 binomial model y² = M(x), M ∈ Q[x] squarefree, with
// integral basis {1, y}; no algebraic constants in the coefficient field (CertifyHolomorphicRemainder
// works over Q(params) only, and kDivisorSumOrderContext over Q[z]/(P)); the plain derivation d/dx
// with no other tower generator; h odd in y; every nonzero
// orbit's places unramified and covered by branch blocks (kResidueBranchBlocks).
//
// THE ORDERS TRIED. The class [D_z − ι(D_z)] is reduced at degree-one primes of K
// (quadratic_torsion_order_bound.go). By Trager Ch.6 Thm 6.4 / Cor 6.5 (printed p.283) two
// reductions of different characteristic either contradict every torsion order (the class is
// non-torsion: no torsion log part exists, and the route declines without searching) or leave
// exactly one possible order N, and then l = N is the ONLY order searched: the class is torsion iff
// N·(D_z − ι(D_z)) is principal, so finding nothing there is a decline too. Neither outcome is a
// verdict here; a non-torsion class needs the finite-place certificate's own proof. CLAUDE.md §7
// guardrail, kept ONLY as the fallback when fewer than two usable primes are found: the search
// then stops at quadraticTorsionMaxOrder and at quadraticTorsionMaxRows conditions (l <= 8 for one
// linear pole prime; with one reduction (p, ord_p) only the orders ord_p·p^a under that cap are
// tried). Exhausting it is a coverage limit, not a proof of non-torsion. Declines are memoized per
// remainder (quadraticTorsionDeclineCache).
//
// Sources: Trager, Integration of Algebraic Functions, Ch.4 Lemma 4.4 (printed p.269), Thm 4.5 /
// Cor 4.6 (p.270); Ch.5 §1 eq. (2)-(3) and the trace argument (pp.273-274), Thm 5.1 (p.274), the
// divisor construction (p.278); Ch.6 §6.2 Thm 6.4 / Cor 6.5 (p.283); Schultz, Trager's Algorithm
// Revisited, §5 (pp.16-21).

// quadraticTorsionMaxOrder caps the order l of the generator search when fewer than two good
// reductions are available (CLAUDE.md §7 guardrail, the fallback of the file comment). It matches
// kDivisorSumMaxOrder.
const quadraticTorsionMaxOrder = kDivisorSumMaxOrder

// quadraticTorsionMaxRows caps the number of K-linear conditions 2l·deg Q of one attempt in the same
// fallback (CLAUDE.md §7 guardrail). The cost is the condition rows (the Hensel lift and the
// evaluations modulo q^{2l}), whose coefficients swell with the precision. MEASURED on
// x/((x+2)·√(1+x⁴)) (K = Q[z]/(17z² − 4), a non-torsion class, so every order is tried) before the
// reduction bound existed: l = 1..8 cost 0.27 s in all, while l = 9..12 added 2.4 s more. 16 rows
// reach l = 8 for a single linear pole prime and l = 4 for a quadratic one, so the fallback misses
// the orders 9, 10 and 12 of Mazur's list and the larger orders over number fields. With two good
// reductions the cap does not apply: the order is pinned by Trager Ch.6 Thm 6.4 / Cor 6.5. Exhaustion
// is never a verdict.
const quadraticTorsionMaxRows = 16

// quadraticTorsionDeclineCache memoizes the declines of certifyQuadraticTorsionLogPartRemainder per
// (presentation signature, integral basis, remainder). The degree-2 completion site is reached more than once per
// integration (the core re-runs on the same remainder from other routes), and a non-torsion orbit
// pays the whole order search each time. Only declines are stored: they carry no extension-bound
// value, so no re-binding is needed, and the route is deterministic in its inputs.
var quadraticTorsionDeclineCache = struct {
	mu sync.Mutex
	m  map[string]string
}{m: map[string]string{}}

// The basis is part of the key (Codex review of PR #237): the scope check accepts only the basis
// {1, y}, so a call with another valid basis of the same ring, e.g. {1, y+1}, declines, and keyed
// without the basis that decline would answer a later call with {1, y} on the same remainder.
func quadraticTorsionDeclineKey(h *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField) string {
	return rescuePresentationSignature(basis.Extension, D, field) + "|basis{" + integralBasisSignature(basis.Elements) + "}|" + h.Rep.String()
}

// QuadraticTorsionOrbit records the generator found for one residue orbit.
type QuadraticTorsionOrbit struct {
	// Orbit is the irreducible factor P(z) of Trager's residue polynomial; K = Q[z]/(P).
	Orbit *polynomial.PolyOverField
	// Order is the order of the class: the smallest l with l·(D_z − ι(D_z)) principal. Every
	// smaller l was either tried (an empty nullspace in the exact Riemann-Roch span) or excluded by
	// the reductions (Trager Cor 6.5, see quadratic_torsion_order_bound.go).
	Order int
	// PoleDegree is deg Q = Σ deg of the K-primes under D_z.
	PoleDegree int
	// Generator is u_z = N/Q^l ∈ K(x)[y], div(u_z) = l·(D_z − ι(D_z)).
	Generator *polynomial.PolyOverField
	// Reductions are the orders of the class at degree-one primes of K, and OrderPinned reports
	// that they (or genus 0) left Order as the only possible torsion order, so it was the only l
	// tried.
	Reductions  []QuadraticTorsionReduction
	OrderPinned bool
}

// QuadraticTorsionLogPartCertificate PROVES non-elementarity on a quadratic curve whose residue
// divisors are torsion: the remainder after the torsion log part carries a nonzero class that no
// logarithmic part can cancel. Exactly one of Holomorphic and Obstruction is set, and it is the
// proof; Orbits and LogPart record the construction that produced its input.
type QuadraticTorsionLogPartCertificate struct {
	Orbits      []QuadraticTorsionOrbit
	LogPart     []LogTerm
	Remainder   *AlgebraicFunction
	Holomorphic *HolomorphicRemainderCertificate
	Obstruction *FirstSecondKindObstructionCertificate
	Description string
	// SourceCitations name the theorems the verdict rests on.
	SourceCitations []string
}

// quadraticTorsionModelDegree returns deg M when the model is in scope: y² = M(x) with M ∈ Q[x]
// squarefree and basis elements c₀ and c₁·y.
func quadraticTorsionModelDegree(basis *IntegralBasis) (int, bool) {
	if basis == nil || basis.Extension == nil || basis.Extension.MinimalPoly == nil ||
		basis.Extension.MinimalPoly.Degree() != 2 {
		return 0, false
	}
	M, ok := extensionRadicand(basis.Extension)
	if !ok {
		return 0, false
	}
	mPoly := polynomial.PolyMVToPolyOverField(M, basis.Extension.BaseVar)
	if mPoly == nil || mPoly.Degree() < 1 {
		return 0, false
	}
	// gcd(M, M') over K, K = Q or Q(params) (quadratic_torsion_parametric.go).
	if !superellipticRadicandIsSquarefree(mPoly) {
		return 0, false
	}
	var seen [2]bool
	for _, b := range basis.Elements {
		if b == nil || b.Rep == nil || b.Rep.IsZero() {
			continue
		}
		d := b.Rep.Degree()
		if d < 0 || d > 1 || seen[d] {
			return 0, false
		}
		var c *polynomial.RationalFunc
		if d == 0 {
			c = b.Rep.Const
		} else {
			if b.Rep.Const != nil && !b.Rep.Const.IsZero() {
				return 0, false
			}
			c = b.Rep.Head.Coeff
		}
		if _, ok := ratFromConstRationalFunc(c); !ok {
			return 0, false
		}
		seen[d] = true
	}
	if !seen[0] || !seen[1] {
		return 0, false
	}
	return mPoly.Degree(), true
}

// algebraicFunctionOddInY reports h = a(x)·y with a ≠ 0, i.e. ι*h = −h.
func algebraicFunctionOddInY(h *AlgebraicFunction) bool {
	if h == nil || h.Rep == nil || h.Rep.IsZero() || h.Rep.Degree() != 1 {
		return false
	}
	return h.Rep.Const == nil || h.Rep.Const.IsZero()
}

// quadraticAntiInvariantGenerator searches the order-l generator of D_z − ι(D_z) for the orbit of
// ctx (see the file comment). found=false with fatal=false: l·(D_z − ι(D_z)) is not principal (the
// span is exact, so this is a fact about l, not about the class). fatal=true: an arithmetic step
// failed or a check contradicted the model; the caller declines.
func quadraticAntiInvariantGenerator(ctx *kDivisorSumOrderContext, degM, l int) (gen *polynomial.PolyOverField, found, fatal bool) {
	k, ext := ctx.k, ctx.ext
	bound := 2 * l * ctx.dTotal
	xVar := ext.BaseVar
	var cands []kOrderCand
	for bi, b := range ctx.basisElems {
		w0 := b.Rep.Degree() * degM
		for j := 0; 2*j+w0 <= bound; j++ {
			xPow := polynomial.NewRationalOne()
			for i := 0; i < j; i++ {
				xPow = xPow.Mul(polynomial.NewRationalFunc(polynomial.NewPolyVar(xVar), polynomial.NewPolyConst(big.NewRat(1, 1))))
			}
			cands = append(cands, kOrderCand{fn: b.Scale(xPow), bi: bi, j: j})
		}
	}
	if len(cands) == 0 {
		return nil, false, false
	}
	ctx.cands, ctx.candBmax = cands, 0
	if k.eliminationWork != nil && 2*l*ctx.dTotal > quadraticTorsionParametricMaxRows {
		mrlDebugf("quadratic torsion generator: %d conditions over Q(params) exceed the cap", 2*l*ctx.dTotal)
		return nil, false, true
	}
	rows, ok := ctx.conditionRows(2 * l)
	if !ok {
		mrlDebugf("quadratic torsion generator: condition rows unavailable at l=%d", l)
		return nil, false, true
	}
	null, err := kNullspaceBasis(rows, len(cands), k)
	if err != nil {
		mrlDebugf("quadratic torsion generator: nullspace failed at l=%d: %v", l, err)
		return nil, false, true
	}
	if k.eliminationWork != nil {
		mrlDebugf("quadratic torsion generator: elimination work %d at l=%d", quadraticTorsionParametricEliminationWork-k.eliminationWork.remaining, l)
	}
	switch len(null) {
	case 0:
		return nil, false, false
	case 1:
	default:
		// L(l·(ι(D_z) − D_z)) has dimension at most one; more means the span is not the space.
		mrlDebugf("quadratic torsion generator: nullspace of dimension %d at l=%d", len(null), l)
		return nil, false, true
	}
	var N *polynomial.PolyOverField
	for i, c := range null[0] {
		if c == nil || k.isZero(c) {
			continue
		}
		piece := cands[i].fn.Scale(c).Rep
		if N == nil {
			N = piece
		} else {
			N = N.Add(piece)
		}
	}
	if N == nil || N.IsZero() {
		return nil, false, true
	}
	if exact, judged := kFiniteDivisorIsExactOrderL(N, ext, 2*l, ctx.dTotal, k); !exact || !judged {
		mrlDebugf("quadratic torsion generator: divisor check exact=%v judged=%v at l=%d", exact, judged, l)
		return nil, false, true
	}
	Q := kxPoly{polynomial.NewRationalOne()}
	for _, blk := range ctx.blocks {
		if Q = k.kxMul(Q, blk.q); Q == nil {
			return nil, false, true
		}
	}
	Ql := k.kxPowFull(Q, l)
	if Ql == nil {
		return nil, false, true
	}
	qRF := polynomial.NewRationalZero()
	xPow := polynomial.NewRationalOne()
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar(xVar), polynomial.NewPolyConst(big.NewRat(1, 1)))
	for i := 0; i < len(Ql); i++ {
		if c := k.kxAt(Ql, i); !k.isZero(c) {
			qRF = qRF.Add(c.Mul(xPow))
		}
		xPow = xPow.Mul(xRF)
	}
	if qRF.IsZero() {
		return nil, false, true
	}
	u := NewAlgebraicFunction(N, ext).Scale(polynomial.NewRationalOne().Div(qRF))
	if u == nil || u.Rep == nil || u.Rep.IsZero() {
		return nil, false, true
	}
	return u.Rep, true, false
}

// quadraticTorsionLogPart builds the torsion log part of h, one term per nonzero residue orbit.
// ok=false is a decline with its reason.
func quadraticTorsionLogPart(
	h *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) ([]QuadraticTorsionOrbit, []LogTerm, string, bool) {
	return quadraticTorsionLogPartFrom(h, basis, D, field, nil)
}

// quadraticTorsionResidues is the residue data of h, for a caller that already computed it. Over
// Q(params) the resultant behind it is the expensive part of the route's preamble.
type quadraticTorsionResidues struct {
	A               *AlgebraicFunction
	DPrime, den, Rz *polynomial.PolyOverField
	ramParts        *residueRamificationParts
	factors         []*polynomial.PolyOverField
}

// quadraticTorsionLogPartFrom is quadraticTorsionLogPart with optional precomputed residue data.
func quadraticTorsionLogPartFrom(
	h *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
	given *quadraticTorsionResidues,
) ([]QuadraticTorsionOrbit, []LogTerm, string, bool) {
	degM, ok := quadraticTorsionModelDegree(basis)
	if !ok {
		return nil, nil, "model is not y^2 = M(x) with M in Q[x] squarefree and basis {1, y}", false
	}
	M, ok := extensionRadicand(basis.Extension)
	if !ok {
		return nil, nil, "model is not y^2 = M(x) with M in Q[x] squarefree and basis {1, y}", false
	}
	if field != nil && field.HasAlgebraicConstants() {
		return nil, nil, "the coefficient field carries algebraic constants", false
	}
	// The divisor and differential arguments are about h·dx on the curve over Q(params)(x): a tower
	// generator or a base derivation other than d/dx (x = t a monomial, dx = dt/D(t)) changes the
	// differential, and CertifyFirstSecondKindObstruction does not check the derivation itself.
	if !holomorphicPlainBaseDerivation(D, basis.Extension.BaseVar, basis.Extension.ExtVar) {
		return nil, nil, "the derivation is not plain d/dx", false
	}
	if field != nil {
		for _, e := range field.Extensions {
			if e == nil || e.Type != polynomial.ExtensionAlgebraic || e.Var != basis.Extension.ExtVar {
				return nil, nil, "the field carries a tower generator other than the curve's y", false
			}
		}
	}
	if !algebraicFunctionOddInY(h) {
		return nil, nil, "the remainder is not odd in y", false
	}
	ext := basis.Extension
	parametric := quadraticTorsionInputIsParametric(M, nil, h, ext)
	if parametric && degM <= 2 {
		return nil, nil, "a conic over Q(params): genus 0 has its own routes", false
	}
	var A *AlgebraicFunction
	var DPrime, denomPoly, Rz *polynomial.PolyOverField
	var ramParts *residueRamificationParts
	var factors []*polynomial.PolyOverField
	if given != nil {
		A, DPrime, denomPoly, Rz, ramParts, factors = given.A, given.DPrime, given.den, given.Rz, given.ramParts, given.factors
	} else {
		coords, err := getCoordinates(h, basis, polynomial.NoOpTracer{})
		if err != nil {
			return nil, nil, "integral-basis coordinates unavailable", false
		}
		var denoms []*polynomial.PolyOverField
		for _, c := range coords {
			if c == nil || c.Den.IsOne() {
				continue
			}
			d, derr := polyMVToPolyOverField(c.Den, ext.BaseVar)
			if derr != nil {
				return nil, nil, "coordinate denominator is not a polynomial in x", false
			}
			denoms = append(denoms, d)
		}
		denomPoly, _ = polynomial.PolyLCMList(denoms)
		if denomPoly == nil || denomPoly.Degree() < 1 {
			return nil, nil, "no finite poles", false
		}
		A = h.Scale(polynomial.NewRationalFunc(polyOverFieldToPolyMV(denomPoly), polynomial.NewPolyConst(big.NewRat(1, 1))))
		DPrime, Rz, ramParts, err = computeResiduePolynomialWithRamification(A, denomPoly, basis, D, field)
		if err != nil || Rz == nil || Rz.IsZero() {
			return nil, nil, "residue polynomial unavailable", false
		}
		if _, bad := residuePolynomialNonConstantVar(Rz, ext.BaseVar, D, field); bad {
			return nil, nil, "residue polynomial has non-constant coefficients", false
		}
		factors, err = factorResiduePolynomial(Rz, field)
		if err != nil || len(factors) == 0 {
			return nil, nil, "residue factorization failed", false
		}
	}
	var orbits []QuadraticTorsionOrbit
	var terms []LogTerm
	seen := map[string]bool{}
	for _, factor := range factors {
		if factor == nil || factor.Degree() < 1 || factor.Var == "" {
			continue
		}
		if factor.Degree() == 1 && (factor.Const == nil || factor.Const.IsZero()) {
			continue // the zero residue contributes no logarithm
		}
		key := factor.String()
		if seen[key] {
			continue // a repeated factor is several places of ONE orbit; its blocks cover them all
		}
		seen[key] = true
		orbitA := eq410Numerator(A, ramParts.forFactor(factor))
		var ctx *kDivisorSumOrderContext
		var okCtx bool
		var bound quadraticTorsionOrderBound
		if parametric {
			// The constant field is Q(params): quadratic_torsion_parametric.go. The order comes first:
			// it is arithmetic over Q and rejects most inputs before any work over Q(params).
			if ramParts.forFactor(factor) > 1 {
				return nil, nil, fmt.Sprintf("orbit %s: a ramified residue class over Q(params)", factor), false
			}
			bound = quadraticTorsionParametricOrderBound(factor, parametricResidueInput{
				A: orbitA, DPrime: DPrime, den: denomPoly, Rz: Rz, f: h, basis: basis, D: D, field: field,
			}, degM)
			if !bound.Pinned && !bound.NonTorsion {
				return nil, nil, fmt.Sprintf("orbit %s: too few good integer points to pin the order over Q(params)", factor), false
			}
			if bound.Pinned && bound.Order < quadraticTorsionParametricMinOrder &&
				(tangentLineConstructionsServeOrbit(factor, ext, field) || degM%2 != 0) {
				return nil, nil, fmt.Sprintf("orbit %s: order %d over Q(params) is left to the tangent-line constructions", factor, bound.Order), false
			}
			if okCtx = bound.NonTorsion; !okCtx {
				ctx, okCtx = newParametricQuadraticOrderContext(factor, orbitA, DPrime, denomPoly, M, basis)
			}
		} else {
			ctx, okCtx = newKDivisorSumOrderContext(factor, orbitA, DPrime, denomPoly, basis)
			if okCtx {
				bound = quadraticTorsionClassOrderBound(ctx, M, degM)
			}
		}
		if !okCtx {
			return nil, nil, fmt.Sprintf("orbit %s: residue branch blocks out of scope", factor), false
		}
		if bound.NonTorsion {
			return nil, nil, fmt.Sprintf("orbit %s: [D_z - iota D_z] has %s, which no torsion order reduces to (Trager Cor 6.5): the class is non-torsion, so it has no torsion log part (not a verdict here)", factor, bound.describe()), false
		}
		var gen *polynomial.PolyOverField
		order := 0
		for _, l := range bound.searchOrders(ctx.dTotal) {
			g, found, fatal := quadraticAntiInvariantGenerator(ctx, degM, l)
			if fatal {
				return nil, nil, fmt.Sprintf("orbit %s: generator search failed at order %d", factor, l), false
			}
			if found {
				gen, order = g, l
				break
			}
		}
		if gen == nil {
			if bound.Pinned {
				return nil, nil, fmt.Sprintf("orbit %s: %d*(D_z - iota D_z) is not principal at the only order the reductions allow (%s; Trager Cor 6.5), so the class is non-torsion and has no torsion log part (not a verdict here)", factor, bound.Order, bound.describe()), false
			}
			return nil, nil, fmt.Sprintf("orbit %s: fewer than two good reductions, and no order l within the search cap makes l*(D_z - iota D_z) principal (a coverage limit, not a verdict)", factor), false
		}
		term, okTerm := quadraticTorsionTerm(factor, gen, order, ext)
		if !okTerm {
			return nil, nil, fmt.Sprintf("orbit %s: term assembly failed", factor), false
		}
		if parametric && order < quadraticTorsionParametricMinOrder {
			// The low orders admitted for orbits no tangent line serves (quadratic_torsion_parametric.go,
			// Ferratica-umy91) take the explicit two-root display the tangent-line forms of those
			// orders print in, so the routes that re-parse a printed primitive can read them. Display
			// only (explicitQuadraticOrbitDisplay: the same sum, term by term); every caller verifies
			// the terms exactly afterwards. Orders from 3 on keep their established rendering.
			term = explicitQuadraticOrbitDisplay(term)
		}
		orbits = append(orbits, QuadraticTorsionOrbit{
			Orbit: factor, Order: order, PoleDegree: ctx.dTotal, Generator: gen,
			Reductions: bound.Reductions, OrderPinned: bound.Pinned,
		})
		terms = append(terms, term)
	}
	if len(terms) == 0 {
		return nil, nil, "no nonzero residue orbit", false
	}
	return orbits, terms, "", true
}

// quadraticTorsionTerm emits Σ_{P(z)=0} (z/(2l))·log u(z). A linear P (a rational residue z0) is
// emitted in the rational form (z0/(2l))·log u(z0).
func quadraticTorsionTerm(P, gen *polynomial.PolyOverField, l int, ext *AlgebraicExtension) (LogTerm, bool) {
	scale := big.NewRat(1, int64(2*l))
	if P.Degree() == 1 {
		z0, ok := quadraticTorsionTermRoot(P)
		if !ok {
			return LogTerm{}, false
		}
		arg, err := substitutePolyOverFieldRF(gen, P.Var, z0)
		if err != nil || arg == nil || arg.IsZero() {
			return LogTerm{}, false
		}
		return LogTerm{
			Coeff:    z0.Mul(polynomial.NewRationalConst(scale)),
			Argument: NewAlgebraicFunction(arg, ext),
		}, true
	}
	return LogTerm{
		CoeffPoly:     P,
		RootCoeffPoly: polynomial.NewPolyOverFieldMonomial(P.Var, polynomial.NewRationalConst(scale), 1),
		AlgArgument:   gen,
	}, true
}

// quadraticTorsionCompleteReason is the decline reason when the torsion log part leaves an exactly
// zero remainder: the integral IS elementary, and the terms are returned beside the reason so the
// caller can complete the elementary answer with them (completeLogPartWithExactRemainder).
const quadraticTorsionCompleteReason = "the torsion log part is complete: the integral is elementary"

// quadraticTorsionResidualReason is the decline reason when the torsion log part leaves a nonzero
// remainder that neither certificate proves uncancellable. The torsion terms are returned beside it
// (as completeTerms): they carry the FINITE residues exactly, since every generator has
// div(u_z) = l*(D_z - iota(D_z)) with no support at infinity, so what they leave can still be the
// residues at the two places over x = infinity, which the Pell block closes
// (completeHyperellipticLogPartAtInfinity, Ferratica-umy91). Before that the terms were
// dropped here, and sqrt(1+2*x^2+3*x^4)/x read undecided with its finite log part in hand.
const quadraticTorsionResidualReason = "the remainder after the torsion log part is neither certified holomorphic nor a certified first/second-kind obstruction"

// certifyQuadraticTorsionLogPartRemainder runs the route: the torsion log part, the exact remainder,
// and the holomorphic-remainder or first/second-kind certificate on it. A nil certificate is a
// decline with its reason, never a verdict. When the torsion log part leaves an exactly zero
// remainder there is nothing to certify as non-elementary; the reason is then
// quadraticTorsionCompleteReason and the terms come back as completeTerms, which the ELEMENTARY
// completion at the call site verifies and emits. Before batch 09 that case was a bare decline, and
// (1-x)/((2+x)*sqrt(-1+x^3)) (RUBI 1.3.2: the residue divisor on y^2 = x^3 - 1 has order 3) read
// undecided although this very route had built its log part. A nonzero remainder that no
// certificate proves uncancellable comes back the same way, with quadraticTorsionResidualReason, so
// the call site can still complete it at infinity; that outcome is not memoized, since the cache
// holds reasons and not terms.
func certifyQuadraticTorsionLogPartRemainder(
	h *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (cert *QuadraticTorsionLogPartCertificate, completeTerms []LogTerm, why string) {
	if h == nil || h.Rep == nil || basis == nil || basis.Extension == nil {
		return nil, nil, "no remainder"
	}
	key := quadraticTorsionDeclineKey(h, basis, D, field)
	quadraticTorsionDeclineCache.mu.Lock()
	why, hit := quadraticTorsionDeclineCache.m[key]
	quadraticTorsionDeclineCache.mu.Unlock()
	if hit && why != quadraticTorsionCompleteReason {
		return nil, nil, why
	}
	cert, completeTerms, why = certifyQuadraticTorsionLogPartRemainderUncached(h, basis, D, field)
	if cert == nil && len(completeTerms) == 0 {
		quadraticTorsionDeclineCache.mu.Lock()
		if len(quadraticTorsionDeclineCache.m) >= soleOrbitRescueCacheCap {
			quadraticTorsionDeclineCache.m = map[string]string{}
		}
		quadraticTorsionDeclineCache.m[key] = why
		quadraticTorsionDeclineCache.mu.Unlock()
	}
	return cert, completeTerms, why
}

func certifyQuadraticTorsionLogPartRemainderUncached(
	h *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (*QuadraticTorsionLogPartCertificate, []LogTerm, string) {
	orbits, terms, why, ok := quadraticTorsionLogPart(h, basis, D, field)
	if !ok {
		return nil, nil, why
	}
	omega, ok := logPartRemainderAfterTerms(h, terms, basis, D, field)
	if !ok || omega == nil {
		return nil, nil, "the remainder after the torsion log part could not be formed"
	}
	if hIsZeroAlgebraic(omega) {
		return nil, terms, quadraticTorsionCompleteReason
	}
	cert := &QuadraticTorsionLogPartCertificate{
		Orbits:    orbits,
		LogPart:   terms,
		Remainder: omega,
		SourceCitations: []string{
			"Trager, Integration of Algebraic Functions, Ch.5 §1 eq. (2)-(3), printed p.273: a residue-free combination of logarithmic differentials vanishes",
			"Trager Ch.4 Lemma 4.4, printed p.269: v_P(dV) = v_P(V) - 1 at a pole of V",
			"Trager Ch.5 Thm 5.1, printed p.274, and the divisor construction, printed p.278",
		},
	}
	if holo, okHolo, herr := CertifyHolomorphicRemainder(omega, basis, D, field); herr == nil && okHolo && holo != nil {
		cert.Holomorphic = holo
		cert.SourceCitations = append(cert.SourceCitations, holo.SourceCitations...)
	} else if obs, okObs, oerr := CertifyFirstSecondKindObstruction(omega, basis, D); oerr == nil && okObs && obs != nil {
		cert.Obstruction = obs
		cert.SourceCitations = append(cert.SourceCitations,
			"Schultz, Trager's Algorithm for Integration of Algebraic Functions Revisited, §5 Lemma 5.3/5.5, printed pp.18-21")
		cert.SourceCitations = append(cert.SourceCitations, obs.SourceCitations...)
	} else {
		return nil, terms, quadraticTorsionResidualReason
	}
	var parts []string
	pinned := false
	for _, o := range cert.Orbits {
		if len(o.Reductions) > 0 {
			b := quadraticTorsionOrderBound{Reductions: o.Reductions}
			parts = append(parts, fmt.Sprintf("%s: order %d; reductions %s", o.Orbit, o.Order, b.describe()))
		} else {
			parts = append(parts, fmt.Sprintf("%s: order %d", o.Orbit, o.Order))
		}
		pinned = pinned || o.OrderPinned
	}
	if pinned {
		cert.SourceCitations = append(cert.SourceCitations,
			"Trager Ch.6 §6.2 Thm 6.4 / Cor 6.5, printed p.283: good reduction preserves the prime-to-p part of a torsion order, so two reductions pin the order searched")
	}
	kind := "holomorphic and nonzero"
	if cert.Obstruction != nil {
		kind = "a nonzero first/second-kind class"
	}
	cert.Description = fmt.Sprintf(
		"every residue divisor D_z - iota(D_z) is torsion (%s), realized exactly by generators u_z with div(u_z) = l*(D_z - iota(D_z)); the remainder after the log part sum (z/(2l))*log(u_z) is %s, which no logarithmic part can cancel (Trager p.273, Lemma 4.4)",
		strings.Join(parts, "; "), kind)
	return cert, nil, ""
}
