package polynomial

// Odd-parity chain-rule substitution for parametric trig/radical integrands
// (Ferratica-mdz9k).
//
// The carrier route tryIntegrateTrigOddCofactorSubstitutionWithWork refuses any integrand with
// parameters and any non-rational slope dtheta/dx, so the RUBI 4.1.7 family
//
//	sin(e+f*x)^3 * sqrt(a+b*sin(e+f*x)^2),   csc(e+f*x)^5 * sqrt(a+b*sin(e+f*x)^2),
//	sec(e+f*x)^3 / sqrt(a+b*sin(e+f*x)^2),   csc(e+f*x) * (a+b*sin(e+f*x)^2)^p, ...
//
// never reaches the substitution although the substituted images are integrated quickly by the
// existing pipeline. This route does the substitution with a symbolic slope and without ever
// introducing sqrt(1-u^2).

import (
	"fmt"
	"math/big"
	"math/cmplx"
	"sort"
	"strconv"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// oddParityMaxExponent bounds the integer exponents the route reads off a trig power. A larger
// exponent is treated as not-an-integer-literal (the factor then falls into the chain class, which
// the parity walk rejects when it is a bare trig power), so the route declines instead of building
// an enormous image.
const oddParityMaxExponent = 1000

type oddParityChart struct {
	// kept is the trig function that becomes the substitution variable (u = kept(theta)); even is
	// the other one, which may occur in the chain factors only under even integer powers.
	kept, even string
	// jacobianNegative: D(u) = -beta*sin(theta) for u = cos(theta), +beta*cos(theta) for u = sin(theta).
	jacobianNegative bool
	// kappa marks the EVEN-parity charts: the exponent of even(theta) in the integrand is even, the
	// image carries the half-integer power (1-u^2)^((N-1)/2), and the antiderivative is
	// kappa*H(kept(theta)) with kappa = even(theta)/sqrt(even(theta)^2) locally constant.
	kappa bool
	// shifted marks the SHIFTED charts for linear radicands: w = 1 - kept(theta), the image carries
	// the Jacobian factors w^(-1/2) (2-w)^(-1/2) and the antiderivative is
	// kappa'' * H(1 - kept(theta)) with kappa'' = even(theta) / (sqrt(1-kept(theta)) sqrt(1+kept(theta))).
	// jacobianNegative then means D(w) = -beta*cos(theta) (w = 1 - sin theta).
	shifted bool
	// shiftPlus uses w=1+kept instead of w=1-kept, with the opposite
	// Jacobian sign. Both charts are useful for affine radical factors.
	shiftPlus bool
	// tangent marks the TANGENT charts u = tan(theta) / u = cot(theta) (integrate_trig_tangent_chart.go):
	// plain charts (no kappa, no shifted factor; the antiderivative is H(kept(theta)) exactly) whose image
	// is built by the (R,k) recursion instead of the sin/cos factorization, so `even` is unused.
	// jacobianNegative then means D(u) = -beta*(1+u^2) (u = cot theta).
	tangent bool
	// euler marks the EULER chart w = e^(i*theta) (integrate_trig_euler_chart.go): a plain chart whose
	// image is a function of w alone, built by the Euler formulas rather than by a sin/cos
	// factorization, and whose back-substitution is w -> exp(i*theta) instead of kept(theta); `kept`
	// and `even` are unused.
	euler bool
	// reciprocal marks the RECIPROCAL charts v = sec(theta) / v = csc(theta)
	// (integrate_trig_reciprocal_chart.go): plain chart C / S followed by the Moebius change v = 1/u,
	// offered when a radicand of the plain image has a negative power of u and the reciprocal image has
	// polynomial radicands. jacobianNegative then means h = -(1/beta)(...) (v = csc theta).
	reciprocal bool
	// squared marks a reciprocal chart followed by the square pullback w = v^2 (w = sec(theta)^2 or
	// csc(theta)^2), used when the image is odd in v and a radicand is an even polynomial of degree
	// >= 4 in v; the back-substitution is w -> kept(theta)^2.
	squared bool
	// halfAngle marks the HALF-ANGLE chart t = tan(theta/2) (integrate_trig_half_angle_chart.go), used only by
	// tryIntegrateTrigHalfAngleChart: a plain chart whose back-substitution is t -> tan(theta/2); `kept`
	// and `even` are unused.
	halfAngle bool
	// hyperbolic marks the HYPERBOLIC odd-parity charts (integrate_hyperbolic_odd_parity_chain.go):
	// kept and even are then sinh/cosh instead of sin/cos, the complement of u^2 is u^2-1 (u = cosh)
	// or 1+u^2 (u = sinh) (oddParityComplement), and the factor walk and substitution read the
	// hyperbolic family. Every other flag is unused by these charts.
	hyperbolic bool
	// postFailureAppell marks a two-binomial image offered only after the
	// original elementary search declined. Its Appell primitive can be tried
	// directly without repeating the elementary search on the image curve.
	postFailureAppell bool
}

var (
	oddParityChartCos = oddParityChart{kept: "cos", even: "sin", jacobianNegative: true}
	oddParityChartSin = oddParityChart{kept: "sin", even: "cos", jacobianNegative: false}
	// kappa charts (even exponent of the complement function)
	oddParityChartKappaSin = oddParityChart{kept: "sin", even: "cos", jacobianNegative: false, kappa: true}
	oddParityChartKappaCos = oddParityChart{kept: "cos", even: "sin", jacobianNegative: true, kappa: true}
	// shifted charts (linear radicands in cos / in sin)
	oddParityChartShiftCos = oddParityChart{kept: "cos", even: "sin", jacobianNegative: false, shifted: true}
	oddParityChartShiftSin = oddParityChart{kept: "sin", even: "cos", jacobianNegative: true, shifted: true}
	// tangent charts (tried after every other chart)
	oddParityChartTan = oddParityChart{kept: "tan", jacobianNegative: false, tangent: true}
	oddParityChartCot = oddParityChart{kept: "cot", jacobianNegative: true, tangent: true}
	// hyperbolic tangent charts u = tanh / u = coth (integrate_hyperbolic_odd_parity_chain.go): the image
	// is built by the same (R,k) recursion with D(u) = +beta*(1-u^2) for both, so jacobianNegative is false.
	oddParityChartTanh = oddParityChart{kept: "tanh", jacobianNegative: false, tangent: true, hyperbolic: true}
	oddParityChartCoth = oddParityChart{kept: "coth", jacobianNegative: false, tangent: true, hyperbolic: true}
	// Euler chart w = exp(i*theta), used only by tryIntegrateTrigEulerChart (never offered by oddParityPlan).
	oddParityChartEuler = oddParityChart{euler: true}
)

// tryIntegrateTrigOddParityChain integrates F = K * sin(theta)^Ns * cos(theta)^Nc * Prod E_i,
// theta = alpha + beta*x with beta = dtheta/dx a nonzero expression free of x (a symbolic
// parameter is fine), by the chain-rule substitution u = cos(theta) or u = sin(theta).
//
// THEOREM (Bronstein, Symbolic Integration I, section 3.2, Lemma 3.2.2 -- the chain rule for a
// derivation with constant coefficients: D(H(u)) = H'(u) * D(u)).
//
// Chart C (u = cos theta, D(u) = -beta*sin theta). Applies when Ns is ODD and every other
// x-dependent factor E_i contains sin(theta) ONLY under even integer powers sin(theta)^(2j) (cos
// may occur anywhere). Then, exactly,
//
//	sin(theta)^Ns = sin(theta) * (1-cos^2 theta)^((Ns-1)/2)           [(Ns-1)/2 an integer]
//	F = -(1/beta) * K * (1-u^2)^((Ns-1)/2) * u^Nc * Prod E_i(u) * D(u)
//
// where E_i(u) is E_i with every sin(theta)^(2j) replaced by (1-u^2)^j and every cos(theta) by u.
// Hence  int F dx = H(cos theta)  for any antiderivative H in u of
// h(u) = -(1/beta) K (1-u^2)^((Ns-1)/2) u^Nc Prod E_i(u).
//
// Chart S (u = sin theta, D(u) = beta*cos theta) is the mirror image: Nc odd and every other
// factor contains cos(theta) only under even powers; h(u) = (1/beta) K (1-u^2)^((Nc-1)/2) u^Ns
// Prod E_i(u), int F dx = H(sin theta).
//
// EVEN-PARITY KAPPA CHARTS (tried after the odd charts). When the exponent of the complement
// function is EVEN, e.g. sin^4 * (a+b sin^2)^p or cot^2 * (a+b sin^2)^p, no odd factor is available
// to absorb the differential, and (1-u^2)^((N-1)/2) has a half-integer exponent. Chart S' (u = sin
// theta, Nc even, cos only under even powers in every E_i): let
//
//	kappa = cos(theta) / sqrt(cos(theta)^2)        (principal sqrt)
//
// Then kappa^2 = 1 and D(kappa) = 0 wherever cos(theta) is nonzero and cos^2 is off the cut of the
// principal sqrt: kappa is LOCALLY CONSTANT (it is algebraic over the constants, Bronstein,
// Symbolic Integration I, Lemma 3.3.2, a derivation kills such elements). With u = sin theta the
// value (1-u^2) is the value cos(theta)^2, so its principal power (1-u^2)^((Nc-1)/2) equals
// sqrt(cos^2)^(Nc-1) = kappa^(Nc-1) cos^(Nc-1) = kappa cos^(Nc-1) (Nc-1 is odd). Hence with
//
//	h(u) = (1/beta) K (1-u^2)^((Nc-1)/2) u^Ns Prod E_i(u)         [cos^(2j) -> (1-u^2)^j, sin -> u]
//
// and H' = h:  D(kappa H(sin theta)) = kappa h(sin theta) beta cos theta = kappa^2 cos^(Nc-1) cos theta
// K sin^Ns Prod E_i = F, so  int F dx = kappa H(sin theta).  The mirror chart C' (Ns even, sin only
// under even powers, u = cos theta, kappa' = sin/sqrt(sin^2), h = -(1/beta) K (1-u^2)^((Ns-1)/2)
// u^Nc Prod E_i) gives kappa' H(cos theta).
//
// WHY NO BRANCH IS CHOSEN (odd charts). The substitution never introduces sqrt(1-u^2): the odd factor
// sin(theta) is consumed whole by the differential D(u), and the remaining even power is the
// integer power (1-u^2)^m. sin^2 = 1-cos^2 is an identity of VALUES, so each radicand inside an E_i
// takes the same complex value before and after the replacement and its principal radical is
// unchanged. The identity F dx = h(u) du therefore holds pointwise, not merely in an abstract
// differential field.
//
// Pure rational trig integrands are not this route's job (the Risch trig machinery decides them):
// the route declines unless some x-dependent factor carries a radical, a fractional power or a
// non-numeric exponent.
//
// ACCEPTANCE. The inner antiderivative of the image is accepted when innerOutcomeEvidenceFor
// certifies it (exactProof = true). Otherwise a candidate formula from the inner integration is
// returned only if the back-substituted answer passes the both-sign complex numeric verifier
// (verifyRenderedAnswerNumeric == renderedMatch against the ORIGINAL integrand), with
// exactProof = false. A decline is "not handled", never a verdict about the integral.
//
// FURTHER FAMILIES, each demanding a certified FINAL answer (requireFinal):
//   - quartic binomials: (1-u^2)^(-k) is split through (1+u^2)^k (1-u^4)^(-k) when every u of the
//     chain sits under a power divisible by 4, giving x^m (A+B x^4)^p (C+D x^4)^q images;
//   - shifted charts (w = 1 - cos theta, answer kappa” H(1 - cos theta)) for radicals of linear
//     functions of cos or sin; a radical (alpha (1 -+ cos))^q is merged with the Jacobian as
//     kappa3 alpha^q (1 -+ cos)^q, kappa3 = (alpha z)^q / (alpha^q z^q) locally constant (Lemma 3.3.2);
//   - the parity split of cos^q R(cos): cos^q = kappa_q (cos^2)^(q/2), R = E(c^2) + c O(c^2), the odd
//     part through u = sin and the even part through the kappa chart S'.
//
// TANGENT CHARTS (tried after every chart above; integrate_trig_tangent_chart.go). When the radicals
// are radicals of tan/cot (sin^2 * sqrt(d tan), sqrt(d cot), (b tan)^(2/3), ...) the half-angle model
// of the field builder makes sqrt(d tan) an elliptic curve although the integrand lies in
// Q(u)(sqrt(d u)) for u = tan(theta). With cos^2 = 1/(1+u^2) and sin = u cos as identities of VALUES,
// every monomial sin^m cos^n of even total degree is u^m (1+u^2)^(-(m+n)/2), a radicand is replaced by
// an expression of the same value (its principal radical is unchanged: no branch is chosen), and the
// integrand is G(tan theta) exactly. The chain rule (Bronstein, Symbolic Integration I, section 3.2,
// Lemma 3.2.2: D(H(u)) = H'(u) D(u) with D(u) = beta (1+u^2)) gives int F dx = H(tan theta) for any
// antiderivative H of h(u) = G(u)/(beta (1+u^2)); the cot chart (u = cot theta, D(u) = -beta (1+u^2),
// h = -G/(beta (1+u^2))) is the mirror image. Bioche's rule (invariance under theta -> theta + pi),
// made exact. Both are plain charts (no kappa, no shifted factor); a root-sum inner answer, which
// parser.Parse cannot read, is back-substituted as text for these charts only. The cot chart is
// tried first when the original integrand has cot( inside a radical and no tan( inside a radical.
//
// When both charts apply (Ns and Nc both odd, chain factors free of the other function) chart C is
// tried first and chart S only if C declines: both are exact, and the two images can differ in
// difficulty (e.g. cot^3 * sqrt(a+b sin^2): the u = cos image integrates to a RootSum, the u = sin
// image to an elementary answer).
func tryIntegrateTrigOddParityChain(expr ast.Expr, variable string, exactProof *bool, parent *IntegrateOptions) (string, bool) {
	if exactProof != nil {
		*exactProof = false
	}
	theta, uVar, cands, ok := oddParityPlan(expr, variable)
	if !ok {
		return "", false
	}
	// Elliptic integrals stay with the elliptic routes (Ferratica-mdz9k): when every radical of
	// the integrand is a square root (no symbolic exponent, no other denominator), a kappa or shifted
	// chart answer is taken only if it is ELEMENTARY. Otherwise sqrt(sin(x)), sqrt(cos(x)) and
	// sqrt(1-1/2*sin(x)^2) shipped AppellF1 forms in place of the EllipticE answers the elliptic
	// routes give (TestEllipticESqrtIsol, TestAdditionalEdgeCases).
	halfOnly := oddParitySquareRootsOnly(expr)
	// Kappa and shifted charts of an integrand the elliptic reduction owns run in the post-failure
	// chain, after that reduction (oddParityEllipticOwned, Ferratica-adqxn).
	deferred := halfOnly && oddParityEllipticOwned(expr, variable)
	for _, cand := range cands {
		if deferred && oddParityIsKappaOrShifted(cand) {
			continue
		}
		if answer, proof, ok := oddParityIntegrateCandidate(expr, theta, cand, uVar, variable, parent); ok {
			if halfOnly && oddParityIsKappaOrShifted(cand) && oddParityHasSpecialFunction(answer) {
				continue
			}
			if exactProof != nil {
				*exactProof = proof
			}
			return answer, true
		}
	}
	return "", false
}

// oddParityCandidate is one applicable chart with its substitution image h(u) (h(w) for a shifted chart).
type oddParityCandidate struct {
	chart oddParityChart
	image ast.Expr
	// split, when non-empty, is the same image written as a SUM of simpler images (a polynomial
	// factor g(w) of a shifted chart re-expanded in powers of the radical base R, so each term is
	// c_i R^(q+i) w^(-1/2) (2-w)^(-1/2), a pure binomial-product image; or the quartic-binomial
	// split of (1-u^2)^(-k)). It is what gets integrated; image is kept for the identity checks.
	split []ast.Expr
	// extra are locally constant factors (functions of theta, free of the integration variable's
	// image) that multiply the antiderivative: the kappa3 of a merged linear radical.
	extra []ast.Expr
	// parts, when non-empty, replaces chart/image/split/extra: the candidate is the SUM of several
	// chart applications (the parity split of cos^q R(cos)).
	parts []oddParityPart
	// requireFinal: the answer is accepted only if the branch-aware complex-AD certificate (or, for
	// an answer without special functions, the rendered numeric Match) certifies the FINAL answer
	// against the original integrand, even when every inner answer is certified.
	requireFinal bool
	// mergedRadicals marks a candidate whose image was built by merging square roots
	// (mergeImageSquareRoots, mergeTopLevelSquareRootFactors): a last-resort fallback, always tried
	// after every other candidate, so no input an older candidate answers pays for its inner integration.
	mergedRadicals bool
}

// oddParityPart is one chart application inside a candidate: the images are integrated and summed,
// mapped back by the chart, and multiplied by the chart's own locally constant factor and by the
// extra locally constant factors.
type oddParityPart struct {
	chart  oddParityChart
	images []ast.Expr
	extra  []ast.Expr
}

// asParts returns the parts of a candidate (a single part for the one-chart candidates).
func (c oddParityCandidate) asParts() []oddParityPart {
	if len(c.parts) > 0 {
		return c.parts
	}
	images := c.split
	if len(images) == 0 {
		images = []ast.Expr{c.image}
	}
	return []oddParityPart{{chart: c.chart, images: images, extra: c.extra}}
}

// oddParityPlan recognizes the family exactly and builds the substitution images. It performs no
// integration. ok=false means "not handled".
func oddParityPlan(expr ast.Expr, variable string) (theta ast.Expr, uVar string, cands []oddParityCandidate, ok bool) {
	return oddParityPlanWith(expr, variable, false)
}

// oddParityPlanWith is oddParityPlan; withMerged also offers the merged-radical kappa candidates
// (mergedRadicals), which only the post-failure fallback trigOddParityMergedFallbackOutcome asks for: in
// the pre-exact route they would claim inputs the route used to decline and preempt later routes
// (sec(c+d*x)^(3/2)*(A+B*sec+C*sec^2)/sqrt(a+a*sec) belongs to constant-ratio-square-radicand).
func oddParityPlanWith(expr ast.Expr, variable string, withMerged bool) (theta ast.Expr, uVar string, cands []oddParityCandidate, ok bool) {
	if expr == nil || variable == "" || !containsTrigCall(expr) ||
		!oddParityHasRadicalOrSymbolicPower(expr, variable) {
		return nil, "", nil, false
	}

	working, theta, thetaStr, beta, ok := oddParityPrepare(expr, variable)
	if !ok {
		return nil, "", nil, false
	}

	factors := &oddParityFactors{sign: 1, coef: big.NewRat(1, 1)}
	if !factors.collect(working, 1, variable, thetaStr) || factors.coef.Sign() == 0 {
		return nil, "", nil, false
	}

	// Chart choice: C when Ns is odd and every chain factor is sin-even, else S when Nc is odd and
	// every chain factor is cos-even, else the kappa charts S' (Nc even, cos-even chain) and C' (Ns
	// even, sin-even chain), else decline. When several charts apply (Ns and Nc odd, chain
	// factors free of the other function) the second is tried only if the first one declines: both
	// are exact, and the images can differ wildly in difficulty (a RootSum answer for one, an
	// elementary one for the other). The odd charts come first and the kappa charts last.
	uVar = freshVariableName("u", expr)
	var reciprocalCands, mergedCands []oddParityCandidate
	for _, cand := range []struct {
		chart       oddParityChart
		oddN, keptN int
	}{
		{oddParityChartCos, factors.ns, factors.nc},
		{oddParityChartSin, factors.nc, factors.ns},
		{oddParityChartKappaSin, factors.nc, factors.ns},
		{oddParityChartKappaCos, factors.ns, factors.nc},
	} {
		// Odd charts need an odd exponent of the differential-absorbing function, kappa charts an
		// even one (Go's % keeps the sign of the dividend, so test against zero).
		if (cand.oddN%2 == 0) != cand.chart.kappa {
			continue
		}
		// A kappa chart exists for the family x^m (a+b x^2)^p (1-x^2)^q: after the Jacobian factor
		// is removed the image must be EVEN in u, i.e. the remaining power of u is even and every
		// occurrence of u in a chain factor is under an even power. Anything else (a radical of a
		// linear function of u, a half-integer power of u, ...) is a general radical composite,
		// which is declined here instead of being sent to the exact core.
		if cand.chart.kappa && cand.keptN%2 != 0 {
			continue
		}
		chain := make([]ast.Expr, len(factors.chain))
		good, notEven := true, false
		for i, t := range factors.chain {
			factor := t.expr
			if !cand.chart.kappa {
				factor = oddParityDistributeTrigPowers(factor)
			}
			sub, ok := oddParitySubstitute(factor, cand.chart, thetaStr, uVar, variable)
			if !ok {
				good = false
				break
			}
			chain[i] = oddParityExpandRadicands(sub, uVar)
			if cand.chart.kappa && !oddParityEvenInU(chain[i], uVar) {
				notEven = true
			}
		}
		if !good {
			continue
		}
		oc := oddParityCandidate{
			chart: cand.chart,
			image: oddParityBuildImage(factors, chain, cand.chart, cand.oddN, cand.keptN, beta, uVar),
		}
		if notEven {
			// A kappa image that is not even in u is a general radical composite and is declined, unless its
			// square roots merge into ONE radical of degree <= 2 (mergeImageSquareRoots): (sec(x)-cos(x))^(-1/2)
			// has the u = cos image ((1-u^2)/u)^(-1/2) / sqrt(1-u^2) = kappa * u^(1/2)/(1-u^2). The locally
			// constant kappa multiplies the antiderivative and the FINAL answer must be checked
			// (Ferratica-3pgle).
			merged, kappaU, okM := mergeImageSquareRoots(oc.image, uVar, collectFreeParams(oc.image, uVar))
			if !okM {
				continue
			}
			oc.image = merged
			oc.extra = append(oc.extra, substituteSymbolAST(kappaU, uVar, ast.NewCall(cand.chart.kept, cloneExprAST(theta))))
			oc.requireFinal = true
			oc.mergedRadicals = true
			mergedCands = append(mergedCands, oc)
			continue
		}
		// QUARTIC BINOMIALS: with (1-u^2)^(-k), k >= 1, and every u of the chain under a power
		// divisible by 4, the image (a+b u^4)^p u^m (1-u^2)^(-k) is split through
		// (1-u^2)^(-k) = (1+u^2)^k (1-u^4)^(-k) (exact as values: (1-u^2)(1+u^2) = 1-u^4) into
		// sum_j C(k,j) u^(m+2j) (a+b u^4)^p (1-u^4)^(-k), each a x^m (A+B x^4)^p (C+D x^4)^q image.
		if !cand.chart.kappa && (cand.oddN-1)/2 < 0 && oddParityQuarticChain(chain, uVar) {
			oc.split = oddParityQuarticSplit(factors, chain, cand.chart, cand.oddN, cand.keptN, beta, uVar)
			oc.requireFinal = true
		}
		// RECIPROCAL chart (v = sec / csc, integrate_trig_reciprocal_chart.go), tried BEFORE every
		// plain chart when the plain image has a radicand with a negative power of u (a radical of tan^2
		// or cot^2) and the reciprocal image has polynomial radicands only: for a radical of cot^2 the
		// u = cos image has radicands rational in (1-u^2), and only the csc chart (from u = sin) helps.
		if !cand.chart.kappa {
			if rc, okR := oddParityReciprocalCandidate(factors, cand.chart, chain, cand.oddN, cand.keptN, thetaStr, beta, uVar, variable); okR {
				reciprocalCands = append(reciprocalCands, rc)
			}
		}
		cands = append(cands, oc)
	}
	if len(reciprocalCands) > 0 {
		cands = append(reciprocalCands, cands...)
	}
	// Shifted charts for radicals of linear functions of cos (or sin), tried last.
	otherApplied := len(cands) > 0
	for _, sh := range []oddParityChart{oddParityChartShiftCos, oddParityChartShiftSin} {
		complement := factors.ns
		if sh.kept == "sin" {
			complement = factors.nc
		}
		if complement != 0 {
			if !withMerged {
				continue
			}
			sh.postFailureAppell = true
		}
		appendShifted := func(chart oddParityChart) {
			if img, split, extra, merged, ok := oddParityShiftedImage(factors, chart, theta, thetaStr, beta, uVar, variable, otherApplied); ok {
				cands = append(cands, oddParityCandidate{chart: chart, image: img, split: split, extra: extra, requireFinal: merged || chart.postFailureAppell, mergedRadicals: chart.postFailureAppell})
			}
		}
		if sh.postFailureAppell {
			plus := sh
			plus.shiftPlus, plus.jacobianNegative = true, !sh.jacobianNegative
			appendShifted(plus)
		}
		appendShifted(sh)
	}
	// Parity split of cos^q R(cos) (or sin^q R(sin)), tried last.
	cands = append(cands, oddParityParitySplit(factors, working, theta, thetaStr, beta, uVar, variable)...)
	// TANGENT charts u = tan(theta) / u = cot(theta) (integrate_trig_tangent_chart.go), offered when
	// no chart above applies (an even-parity radical every older chart declines, an elliptic
	// sqrt(1 - k^2 sin^2), has no tangent image either: its tan-chart radicand has a (1+u^2)
	// denominator). They are tried FIRST only when their image needs strictly fewer radicals than the
	// best older candidate (oddParityFewerRadicals): a+b*sec(theta)^2 has the single tan-chart radical
	// (a+b+b*u^2)^p, where the kappa charts carry (a+b/(1-u^2))^p next to sqrt(1-u^2), a compositum of
	// two radicals the inner pipeline grinds on for a minute and then declines (Ferratica-3pgle).
	// Every other input keeps its chart, and the older charts stay as fallbacks.
	if all := oddParityTangentCandidates(expr, working, thetaStr, beta, uVar, variable); len(all) > 0 {
		var tangent []oddParityCandidate
		for _, tc := range all {
			if tc.mergedRadicals {
				mergedCands = append(mergedCands, tc)
				continue
			}
			tangent = append(tangent, tc)
		}
		if len(tangent) > 0 {
			if len(cands) == 0 {
				cands = tangent
			} else if oddParityFewerRadicals(tangent[0], cands, uVar) {
				cands = append(tangent, cands...)
			}
		}
	}
	// Merged-radical candidates come last, after every other chart, and only when asked for.
	if withMerged {
		cands = append(cands, mergedCands...)
	}
	if len(cands) == 0 {
		return nil, "", nil, false
	}
	return theta, uVar, cands, true
}

// oddParityPrepare normalizes the integrand to sin/cos form, reads off the single common trig
// argument theta (which must depend on the variable) and the slope beta = dtheta/dx, which must be a
// nonzero expression free of the variable (a symbolic parameter is fine). ok=false is "not handled".
func oddParityPrepare(expr ast.Expr, variable string) (working, theta ast.Expr, thetaStr string, beta ast.Expr, ok bool) {
	return oddParityPrepareWith(expr, variable, true)
}

// oddParityPrepareWith is oddParityPrepare with the multiple-angle reduction optional. The Euler chart
// (integrate_trig_euler_chart.go) keeps one literal argument: its image of the reduced
// sqrt(a+i*a*tan(x))*tan(2*x) is a quartic root sum the inner integration spends minutes on.
func oddParityPrepareWith(expr ast.Expr, variable string, reduceMultiples bool) (working, theta ast.Expr, thetaStr string, beta ast.Expr, ok bool) {
	working = oddParityNormalizeTrig(rewriteTrigToSinCos(cloneExprAST(expr)))
	theta, ok = commonTrigArgument(working)
	if !ok && reduceMultiples {
		// Integer multiples of one argument (sin(2*theta) next to sin(theta)): de Moivre rewrites them
		// as polynomials in sin(phi), cos(phi) of one base (integrate_trig_multiple_angle.go).
		if reduced, rok := trigReduceMultipleAngles(working, variable); rok {
			working = oddParityNormalizeTrig(reduced)
			theta, ok = commonTrigArgument(working)
		}
	}
	if !ok || !containsVariable(theta, variable) {
		return nil, nil, "", nil, false
	}
	thetaStr = strings.TrimSpace(formatExpr(theta))
	beta, ok = oddParityAffineSlope(thetaStr, variable)
	if !ok {
		return nil, nil, "", nil, false
	}
	return working, theta, thetaStr, beta, true
}

// oddParityAffineSlope returns beta = d theta / dx, which must be a nonzero expression free of the
// variable (a symbolic parameter is fine). ok=false is "not handled".
func oddParityAffineSlope(thetaStr, variable string) (beta ast.Expr, ok bool) {
	dText, err := DifferentiateString(thetaStr, variable)
	if err != nil {
		return nil, false
	}
	beta, err = parseStandaloneExpr(dText)
	if err != nil || beta == nil || containsVariable(beta, variable) {
		return nil, false
	}
	if c, isConst := extractNumericConstant(beta); isConst && c.Sign() == 0 {
		return nil, false
	}
	return beta, true
}

// oddParityIsKappaOrShifted reports whether a candidate uses a kappa or shifted chart (or the parity
// split, which is built from them).
func oddParityIsKappaOrShifted(c oddParityCandidate) bool {
	for _, part := range c.asParts() {
		if part.chart.kappa || part.chart.shifted {
			return true
		}
	}
	return false
}

// oddParityIntegrateCandidate integrates every part of the candidate with the inner pipeline, maps the
// answers back, sums them and applies the acceptance rule of tryIntegrateTrigOddParityChain.
func oddParityIntegrateCandidate(expr, theta ast.Expr, cand oddParityCandidate, uVar, variable string, parent *IntegrateOptions) (answer string, exact, ok bool) {
	parts := cand.asParts()
	var total ast.Expr
	allCertified := true
	vetoed := len(parts) > 1 || cand.requireFinal
	var imageTexts []string
	for _, part := range parts {
		back, certified, texts, ok := oddParityIntegratePart(expr, theta, part, uVar, variable, parent)
		if !ok {
			return "", false, false
		}
		imageTexts = append(imageTexts, texts...)
		if !certified {
			allCertified = false
		}
		if part.chart.kappa || part.chart.shifted || part.chart.tangent || part.chart.reciprocal {
			vetoed = true
		}
		if total == nil {
			total = back
		} else {
			total = ast.NewAdd(total, back)
		}
	}
	if total == nil {
		return "", false, false
	}
	imageText := strings.Join(imageTexts, " + ")
	answer = strings.TrimSpace(formatExpr(total))
	if answer == "" {
		return "", false, false
	}

	integrand := strings.TrimSpace(formatExpr(expr))
	special := oddParityHasSpecialFunction(answer)
	if allCertified && !cand.requireFinal {
		// A kappa, shifted or tangent answer additionally gets an independent check of the FINAL answer,
		// which can only veto: a decisive refutation declines, an inconclusive check does not.
		if vetoed && oddParityFinalAnswerRefuted(integrand, answer, variable, special) {
			reportInnerEvidenceDecline("trig-odd-parity-chain", "final kappa/shifted/tangent answer refuted", imageText)
			return "", false, false
		}
		return answer, true, true
	}
	// No inner certificate, or the candidate demands a certified FINAL answer: the formula is only a
	// candidate. Accept it on the branch-aware complex-AD certificate for AppellF1 /
	// Hypergeometric2F1 answers (which the rendered verifier cannot evaluate), or a both-sign
	// complex numeric Match against the ORIGINAL integrand; anything else is a decline.
	if special {
		if !verifyHypergeometricAnswerByComplexAD(integrand, answer, variable).Certifies() {
			reportInnerEvidenceDecline("trig-odd-parity-chain", "complex-AD verification of the final answer did not certify", imageText)
			return "", false, false
		}
		return answer, allCertified, true
	}
	if verifyRenderedAnswerNumeric(integrand, answer, variable) != renderedMatch {
		reportInnerEvidenceDecline("trig-odd-parity-chain", "numeric verification of the final answer did not match", imageText)
		return "", false, false
	}
	return answer, allCertified, true
}

// oddParityIntegratePart integrates the images of one part with the inner pipeline and returns the
// back-substituted antiderivative of their sum (times the chart's and the part's locally constant
// factors), whether every inner answer was certified, and the image texts.
// parent is the request the chart is a stage of (nil for none): the image is integrated as a stage of
// it (inheritRequestLimits), so it shares the request's algebraic-core memo with every other route
// that sends the same image (Ferratica-yb5nk).
func oddParityIntegratePart(expr, theta ast.Expr, part oddParityPart, uVar, variable string, parent *IntegrateOptions) (back ast.Expr, certified bool, imageTexts []string, ok bool) {
	chart := part.chart
	var sum ast.Expr
	certified = true
	for _, image := range part.images {
		imageText := strings.TrimSpace(formatExpr(image))
		if imageText == "" {
			return nil, false, nil, false
		}
		// The image must be a function of u alone.
		if parsedImage, perrs := parser.Parse(imageText); len(perrs) > 0 || parsedImage == nil ||
			containsVariable(parsedImage, variable) {
			return nil, false, nil, false
		}
		imageTexts = append(imageTexts, imageText)

		params := oddParityParams(expr, image, variable, uVar)
		// Parameters that differ only by case (RUBI's A and a, B and b) are renamed for the inner
		// call; the renaming is undone on the inner answer. A renaming of constants is an
		// isomorphism of the coefficient field.
		renames := oddParityCaseRenames(params, uVar, variable)
		innerText, innerParams := imageText, params
		if len(renames) > 0 {
			innerImage := image
			innerParams = make([]string, len(params))
			for i, name := range params {
				innerParams[i] = name
				if to, ok := renames[name]; ok {
					innerParams[i] = to
				}
			}
			for from, to := range renames {
				innerImage = substituteSymbolAST(innerImage, from, &ast.Symbol{Name: to})
			}
			innerText = strings.TrimSpace(formatExpr(innerImage))
		}
		// Half-angle and shifted images with cube (or higher) roots that are two-binomial products go straight to
		// the AppellF1 builder, which certifies its answer by complex AD: the full pipeline first runs
		// the exact core on the radical compositum. Shifted charts can instead enter a costly divisor
		// order calculation even though this same exact Appell identity applies (p7n1z). This is a
		// special-function construction, never a non-elementarity verdict. Earlier elementary charts
		// retain their order, and square-root-only images retain their elliptic owners.
		if chart.postFailureAppell || (chart.halfAngle || chart.shifted) && trigImageHasHighIndexRadical(innerText) {
			if parsedInner, perr := parseStandaloneExpr(innerText); perr == nil && parsedInner != nil {
				if direct, directOK := trigBinomialImagePrimitive(parsedInner, uVar); directOK {
					if innerAnswer, derr := parseStandaloneExpr(direct); derr == nil && innerAnswer != nil && !containsVariable(innerAnswer, variable) {
						for from, to := range renames {
							innerAnswer = substituteSymbolAST(innerAnswer, to, &ast.Symbol{Name: from})
						}
						if sum == nil {
							sum = innerAnswer
						} else {
							sum = ast.NewAdd(sum, innerAnswer)
						}
						continue
					}
				}
			}
			// A resonant exponent can make the Appell representation singular
			// even though the square-root image is elementary (for example
			// sqrt(2-u)/(u*(u-1))). Keep that image with the full conic/rational
			// integration pipeline. Only higher-root images retain the existing
			// direct-builder scope: three binomials there can rebuild the costly
			// compositum that this chart does not promise to integrate.
			if trigImageHasHighIndexRadical(innerText) {
				return nil, false, nil, false
			}
		}
		outcome, err := integrateInnerOutcomeWith(innerText, uVar, innerParams, inheritRequestLimits(parent))
		if err != nil || outcome == nil {
			return nil, false, nil, false
		}
		if outcome.Status != IntegrationStatusSuccess && outcome.Status != IntegrationStatusUnsupported {
			return nil, false, nil, false
		}
		formatted := strings.TrimSpace(outcome.Formatted)
		if formatted == "" || isNonElementaryOutputString(formatted) ||
			strings.Contains(strings.ToLower(formatted), "non-elementary") {
			return nil, false, nil, false
		}
		// The inner pipeline spells a cube-root generator cbrt(E), the REAL cube root of a negative
		// real, while an image written E^(1/3) carries the principal power: the two differ by a cube root
		// of unity wherever E < 0. A hyperbolic chart keeps the spelling of its image
		// (hyperbolicPrincipalCubeRootText, integrate_hyperbolic_odd_parity_chain.go).
		if chart.hyperbolic && !strings.Contains(strings.ToLower(innerText), "cbrt(") {
			formatted = hyperbolicPrincipalCubeRootText(formatted)
		}
		innerAnswer, perrs := parser.Parse(formatted)
		if len(perrs) > 0 || innerAnswer == nil {
			// A root-sum answer (Sigma_{z: P(z)=0} ..., which parser.Parse cannot read) is carried as
			// TEXT (integrate_trig_tangent_chart.go): the back-substitution u -> kept(theta) (1 -
			// kept(theta) for a shifted chart, exp(i theta) for the Euler chart) is applied token by
			// token, and the chart's locally constant factor multiplies the opaque text below exactly as
			// it multiplies a parsed answer. Parametric radicals make a root sum the normal inner answer:
			// sin * sqrt(a + b tan^2) has the u = cos image sqrt(a + b (1-u^2)/u^2), whose log part has
			// the residues +-sqrt(b)/2, outside Q(a, b) (batch 13).
			// An uncertified inner root sum is still a candidate: the acceptance rule of the caller then
			// demands a both-sign numeric Match of the FINAL answer against the original integrand.
			if strings.Contains(formatted, "Σ") {
				if text, textOK := chartBackSubstituteText(formatted, uVar, variable, chartBackSubstitutionText(chart, theta), renames); textOK {
					if evidenceOK, _ := innerOutcomeEvidenceFor(innerText, uVar, outcome); !evidenceOK {
						certified = false
					}
					opaque := ast.Expr(&ast.Symbol{Name: text})
					if sum == nil {
						sum = opaque
					} else {
						sum = ast.NewAdd(sum, opaque)
					}
					continue
				}
			}
			reportInnerEvidenceDecline("trig-odd-parity-chain", "inner answer did not parse", imageText)
			return nil, false, nil, false
		}
		if containsVariable(innerAnswer, variable) {
			return nil, false, nil, false
		}
		if evidenceOK, _ := innerOutcomeEvidenceFor(innerText, uVar, outcome); !evidenceOK {
			certified = false
		}
		for from, to := range renames {
			innerAnswer = substituteSymbolAST(innerAnswer, to, &ast.Symbol{Name: from})
		}
		if sum == nil {
			sum = innerAnswer
		} else {
			sum = ast.NewAdd(sum, innerAnswer)
		}
	}
	if sum == nil {
		return nil, false, nil, false
	}

	// Back-substitution, built from clones of the SAME theta AST: u -> kept(theta) (w -> 1 -
	// kept(theta) for a shifted chart). A kappa chart multiplies the result by the locally constant
	// kappa = even(theta)/sqrt(even(theta)^2), a shifted chart by the locally constant
	// kappa'' = even(theta)/(sqrt(1-kept(theta))*sqrt(1+kept(theta))), and the part's extra factors
	// (kappa3, kappa_q) multiply on top.
	keptCall := func() ast.Expr { return ast.NewCall(chart.kept, cloneExprAST(theta)) }
	evenCall := func() ast.Expr { return ast.NewCall(chart.even, cloneExprAST(theta)) }
	var replacement ast.Expr
	switch {
	case chart.euler:
		// w = exp(i*theta): the Euler chart's back-substitution (integrate_trig_euler_chart.go).
		replacement = ast.NewCall("exp", ast.NewMul(trigEulerImaginaryUnit(), cloneExprAST(theta)))
	case chart.halfAngle:
		// t = tan(theta/2): the half-angle chart's back-substitution (integrate_trig_half_angle_chart.go).
		replacement = trigHalfAngleReplacement(theta)
	default:
		replacement = keptCall()
	}
	if chart.shifted {
		if chart.shiftPlus {
			replacement = ast.NewAdd(ast.NewNumberLiteral(big.NewRat(1, 1)), keptCall())
		} else {
			replacement = ast.NewSub(ast.NewNumberLiteral(big.NewRat(1, 1)), keptCall())
		}
	}
	if chart.squared {
		replacement = ast.NewPower(keptCall(), ast.NewNumberLiteral(big.NewRat(2, 1)))
	}
	back = substituteSymbolAST(sum, uVar, replacement)
	switch {
	case chart.kappa:
		kappa := ast.NewDiv(evenCall(), ast.NewCall("sqrt", ast.NewPower(evenCall(), ast.NewNumberLiteral(big.NewRat(2, 1)))))
		back = ast.NewMul(kappa, back)
	case chart.shifted:
		one := func() ast.Expr { return ast.NewNumberLiteral(big.NewRat(1, 1)) }
		kappa := ast.NewDiv(evenCall(), ast.NewMul(
			ast.NewCall("sqrt", ast.NewSub(one(), keptCall())),
			ast.NewCall("sqrt", ast.NewAdd(one(), keptCall()))))
		back = ast.NewMul(kappa, back)
	}
	for _, factor := range part.extra {
		back = ast.NewMul(cloneExprAST(factor), back)
	}
	return back, certified, imageTexts, true
}

// oddParityHasSpecialFunction reports whether the answer is built from AppellF1/Hypergeometric2F1 or the
// Legendre integrals elliptic_f/elliptic_e/elliptic_pi, which verifyRenderedAnswerNumeric does not evaluate
// (verifyHypergeometricAnswerByComplexAD does). The Legendre names matter since RUBI batch 21: the cubic and
// quartic elliptic routes answer the chart images, and a Legendre chart answer must neither pass as elementary
// (the halfOnly rule of the chart loop leaves elliptic integrals to the elliptic routes) nor skip the
// complex-AD veto.
func oddParityHasSpecialFunction(answer string) bool {
	lower := strings.ToLower(answer)
	for _, name := range []string{"appellf1", "hypergeometric2f1", "elliptic_f(", "elliptic_e(", "elliptic_pi("} {
		if strings.Contains(lower, name) {
			return true
		}
	}
	return false
}

// oddParityFinalAnswerRefuted is the veto-only check of a finished answer against the integrand: a
// decisive refutation (rendered Mismatch, or a Refuted complex-AD record), never mere inconclusiveness.
func oddParityFinalAnswerRefuted(integrand, answer, variable string, special bool) bool {
	if special {
		return verifyHypergeometricAnswerByComplexAD(integrand, answer, variable).Refuted()
	}
	return verifyRenderedAnswerNumeric(integrand, answer, variable) == renderedMismatch
}

// oddParityTerm is a factor base with its signed integer exponent (negative = denominator).
type oddParityTerm struct {
	expr ast.Expr
	mult int
}

// oddParityFactors is the factorization F = sign * coef * K * sin^ns * cos^nc * Prod E_i.
type oddParityFactors struct {
	sign   int
	coef   *big.Rat        // pure numeric factors, folded
	consts []oddParityTerm // variable-free, non-numeric factors
	chain  []oddParityTerm // x-dependent factors other than sin(theta)/cos(theta) powers
	ns, nc int
	// hyperbolic: the factor set is read in the hyperbolic family, ns/nc being the exponents of
	// sinh(theta)/cosh(theta) (integrate_hyperbolic_odd_parity_chain.go).
	hyperbolic bool
}

// collect decomposes e (raised to the integer power mult) into the classes above. Integer powers
// of products and quotients are distributed, which is exact for integer exponents.
func (f *oddParityFactors) collect(e ast.Expr, mult int, variable, thetaStr string) bool {
	if e == nil || mult > oddParityMaxExponent || mult < -oddParityMaxExponent {
		return false
	}
	if !containsVariable(e, variable) {
		if c, ok := extractNumericConstant(e); ok {
			if c.Sign() == 0 {
				if mult < 0 {
					return false
				}
				f.coef = new(big.Rat) // 0^mult
				return true
			}
			f.coef.Mul(f.coef, powRat(c, big.NewInt(int64(mult))))
			return true
		}
		f.consts = append(f.consts, oddParityTerm{expr: e, mult: mult})
		return true
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus && mult%2 != 0 {
			f.sign = -f.sign
		}
		return f.collect(n.Expr, mult, variable, thetaStr)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			return f.collect(n.Left, mult, variable, thetaStr) && f.collect(n.Right, mult, variable, thetaStr)
		case ast.BinaryDiv:
			return f.collect(n.Left, mult, variable, thetaStr) && f.collect(n.Right, -mult, variable, thetaStr)
		case ast.BinaryPow:
			if k, ok := oddParityIntLiteral(n.Right); ok {
				return f.collect(n.Left, mult*k, variable, thetaStr)
			}
		}
	case *ast.CallExpr:
		if f.hyperbolic {
			return f.collectHyperbolicCall(n, mult, variable, thetaStr)
		}
		if name, arg, ok := oddParityTrigCall(n); ok && arg == thetaStr {
			if name == "sin" {
				f.ns += mult
			} else {
				f.nc += mult
			}
			return true
		}
	}
	f.chain = append(f.chain, oddParityTerm{expr: e, mult: mult})
	return true
}

// collectHyperbolicCall is the call case of collect for the hyperbolic family: sinh(theta)^mult
// and cosh(theta)^mult feed ns and nc, a circular call at the variable is a decline (it has no image
// under a hyperbolic chart and must never be counted silently), a hyperbolic call other than
// sinh/cosh at theta cannot survive the sinh/cosh rewrite and is a decline too, and any other call
// is a chain factor.
func (f *oddParityFactors) collectHyperbolicCall(n *ast.CallExpr, mult int, variable, thetaStr string) bool {
	if _, _, isCircular := oddParityTrigCall(n); isCircular && containsVariable(n.Args[0], variable) {
		return false
	}
	if name, arg, ok := oddParityFamilyCall(n, true); ok && arg == thetaStr {
		switch name {
		case "sinh":
			f.ns += mult
		case "cosh":
			f.nc += mult
		default:
			return false
		}
		return true
	}
	f.chain = append(f.chain, oddParityTerm{expr: n, mult: mult})
	return true
}

// oddParityBuildImage assembles h(u) = (+-1/beta) K (1-u^2)^((oddN-1)/2) u^keptN Prod E_i(u) as an AST
// ((oddN-1)/2 is a half-integer for the kappa charts). The complement 1-u^2 is
// oddParityComplement(chart, uVar): u^2-1 for u = cosh and 1+u^2 for u = sinh in the hyperbolic family.
func oddParityBuildImage(f *oddParityFactors, chain []ast.Expr, chart oddParityChart, oddN, keptN int,
	beta ast.Expr, uVar string) ast.Expr {
	var nums, dens []ast.Expr
	pow := func(base ast.Expr, p int) ast.Expr {
		if p == 1 {
			return base
		}
		return ast.NewPower(base, ast.NewNumberLiteral(big.NewRat(int64(p), 1)))
	}
	place := func(base ast.Expr, p int) {
		switch {
		case p > 0:
			nums = append(nums, pow(base, p))
		case p < 0:
			dens = append(dens, pow(base, -p))
		}
	}

	// placeHalf places base^(q/2) for an odd integer q: sqrt(base) for q = +-1, else a rational power.
	placeHalf := func(base ast.Expr, q int) {
		half := func(m int) ast.Expr {
			if m == 1 {
				return ast.NewCall("sqrt", base)
			}
			return ast.NewPower(base, ast.NewNumberLiteral(big.NewRat(int64(m), 2)))
		}
		if q > 0 {
			nums = append(nums, half(q))
		} else {
			dens = append(dens, half(-q))
		}
	}

	sign := f.sign
	if chart.jacobianNegative {
		sign = -sign
	}
	coef := new(big.Rat).Set(f.coef)
	if coef.Sign() < 0 {
		sign = -sign
		coef.Neg(coef)
	}
	// numerator literal sign*|numerator|, denominator literal |denominator|
	numLit := new(big.Int).Set(coef.Num())
	if sign < 0 {
		numLit.Neg(numLit)
	}
	if numLit.Cmp(big.NewInt(1)) != 0 {
		nums = append(nums, ast.NewNumberLiteral(new(big.Rat).SetInt(numLit)))
	}
	if coef.Denom().Cmp(big.NewInt(1)) != 0 {
		dens = append(dens, ast.NewNumberLiteral(new(big.Rat).SetInt(coef.Denom())))
	}
	// 1/beta
	if c, isConst := extractNumericConstant(beta); !isConst || c.Cmp(big.NewRat(1, 1)) != 0 {
		dens = append(dens, cloneExprAST(beta))
	}
	for _, t := range f.consts {
		place(cloneExprAST(t.expr), t.mult)
	}
	u := func() ast.Expr { return &ast.Symbol{Name: uVar} }
	complement := oddParityComplement(chart, uVar)
	if chart.kappa {
		// (1-u^2)^((oddN-1)/2) with oddN even: an odd numerator over 2.
		placeHalf(complement, oddN-1)
	} else {
		place(complement, (oddN-1)/2)
	}
	place(u(), keptN)
	for i, t := range f.chain {
		place(chain[i], t.mult)
	}

	num := multiplyExprs(nums)
	if len(dens) == 0 {
		return num
	}
	return ast.NewDiv(num, multiplyExprs(dens))
}

// oddParitySubstitute returns e with the chart's kept function replaced by u and every even-function
// power even^(2j) by (1-u^2)^j. ok=false when the even function occurs in any other way, when the
// integration variable occurs outside a trig argument, or when another trig call survives.
func oddParitySubstitute(e ast.Expr, chart oddParityChart, thetaStr, uVar, variable string) (ast.Expr, bool) {
	switch n := e.(type) {
	case nil:
		return nil, false
	case *ast.NumberLiteral:
		return n, true
	case *ast.Symbol:
		if n.Name == variable {
			return nil, false
		}
		return n, true
	case *ast.UnaryExpr:
		inner, ok := oddParitySubstitute(n.Expr, chart, thetaStr, uVar, variable)
		if !ok {
			return nil, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, true
	case *ast.CallExpr:
		if name, arg, isTrig := oddParityFamilyCall(n, chart.hyperbolic); isTrig {
			if arg == thetaStr && name == chart.kept {
				return &ast.Symbol{Name: uVar}, true
			}
			return nil, false // a bare even function, or a trig call at another argument
		}
		if chart.hyperbolic {
			// A circular call at the variable has no image under a hyperbolic chart.
			if _, _, isCircular := oddParityTrigCall(n); isCircular && containsVariable(n.Args[0], variable) {
				return nil, false
			}
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			img, ok := oddParitySubstitute(a, chart, thetaStr, uVar, variable)
			if !ok {
				return nil, false
			}
			args[i] = img
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}, true
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if call, isCall := n.Left.(*ast.CallExpr); isCall {
				if name, arg, isTrig := oddParityFamilyCall(call, chart.hyperbolic); isTrig && arg == thetaStr && name == chart.even {
					k, isInt := oddParityIntLiteral(n.Right)
					if !isInt || k%2 != 0 {
						return nil, false
					}
					j := k / 2
					if j == 0 {
						return ast.NewNumberLiteral(big.NewRat(1, 1)), true
					}
					comp := oddParityComplement(chart, uVar)
					if j == 1 {
						return comp, true
					}
					return ast.NewPower(comp, ast.NewNumberLiteral(big.NewRat(int64(j), 1))), true
				}
			}
		}
		l, okL := oddParitySubstitute(n.Left, chart, thetaStr, uVar, variable)
		if !okL {
			return nil, false
		}
		r, okR := oddParitySubstitute(n.Right, chart, thetaStr, uVar, variable)
		if !okR {
			return nil, false
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}, true
	}
	return nil, false
}

// oddParityTrigCall reports whether c is a one-argument circular trig call, with its lower-cased
// name and the trimmed text of its argument.
func oddParityTrigCall(c *ast.CallExpr) (name, arg string, ok bool) {
	if c == nil || c.Callee == nil || len(c.Args) != 1 {
		return "", "", false
	}
	name = strings.ToLower(c.Callee.Name)
	if !isCircularTrigName(name) {
		return "", "", false
	}
	return name, strings.TrimSpace(formatExpr(c.Args[0])), true
}

// oddParityFamilyCall is oddParityTrigCall for the circular family (hyperbolic=false) and the
// one-argument hyperbolic calls sinh, cosh, tanh, coth, sech, csch (hyperbolic=true): the lower-cased
// name and the trimmed text of the argument.
func oddParityFamilyCall(c *ast.CallExpr, hyperbolic bool) (name, arg string, ok bool) {
	if !hyperbolic {
		return oddParityTrigCall(c)
	}
	if c == nil || c.Callee == nil || len(c.Args) != 1 {
		return "", "", false
	}
	name = strings.ToLower(c.Callee.Name)
	switch name {
	case "sinh", "cosh", "tanh", "coth", "sech", "csch":
		return name, strings.TrimSpace(formatExpr(c.Args[0])), true
	}
	return "", "", false
}

// oddParityComplement is the polynomial in the chart variable that the even function's square takes
// when the kept function is the variable: 1-u^2 for sin^2 = 1-cos^2 and cos^2 = 1-sin^2, u^2-1 for
// sinh^2 = cosh^2-1 (u = cosh), 1+u^2 for cosh^2 = 1+sinh^2 (u = sinh). Each is an identity of values.
func oddParityComplement(chart oddParityChart, uVar string) ast.Expr {
	one := ast.NewNumberLiteral(big.NewRat(1, 1))
	u2 := ast.NewPower(&ast.Symbol{Name: uVar}, ast.NewNumberLiteral(big.NewRat(2, 1)))
	switch {
	case !chart.hyperbolic:
		return ast.NewSub(one, u2)
	case chart.kept == "cosh":
		return ast.NewSub(u2, one)
	default:
		return ast.NewAdd(one, u2)
	}
}

// oddParityIntLiteral reads a small integer literal (signed) off e.
func oddParityIntLiteral(e ast.Expr) (int, bool) {
	r, ok := extractSimpleRationalLiteral(e)
	if !ok || r == nil || !r.IsInt() || !r.Num().IsInt64() {
		return 0, false
	}
	v := r.Num().Int64()
	if v > oddParityMaxExponent || v < -oddParityMaxExponent {
		return 0, false
	}
	return int(v), true
}

// oddParityHasRadicalOrSymbolicPower reports whether some x-dependent subexpression is a sqrt of
// an x-dependent radicand or a power with a non-integer (fractional or symbolic) exponent.
func oddParityHasRadicalOrSymbolicPower(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") {
			for _, a := range n.Args {
				if containsVariable(a, variable) {
					return true
				}
			}
		}
		for _, a := range n.Args {
			if oddParityHasRadicalOrSymbolicPower(a, variable) {
				return true
			}
		}
	case *ast.UnaryExpr:
		return oddParityHasRadicalOrSymbolicPower(n.Expr, variable)
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow && containsVariable(n.Left, variable) {
			if _, isInt := oddParityIntLiteral(n.Right); !isInt {
				return true
			}
		}
		return oddParityHasRadicalOrSymbolicPower(n.Left, variable) ||
			oddParityHasRadicalOrSymbolicPower(n.Right, variable)
	}
	return false
}

// oddParityNormalizeTrig puts the sin/cos reciprocals produced by rewriteTrigToSinCos
// (1/sin(t), (1/sin(t))^5, ...) into integer-power form sin(t)^(-1), sin(t)^(-5), so that the
// factor walk and the parity walk see a single power of sin(t)/cos(t). Only integer powers of a
// bare sin/cos call are collapsed ((z^m)^k = z^(mk) for integers m, k is exact).
func oddParityNormalizeTrig(e ast.Expr) ast.Expr {
	return oddParityNormalizeFamily(e, false)
}

// oddParityNormalizeFamily is oddParityNormalizeTrig for the circular (sin, cos) or the hyperbolic
// (sinh, cosh) family.
func oddParityNormalizeFamily(e ast.Expr, hyperbolic bool) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: oddParityNormalizeFamily(n.Expr, hyperbolic)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = oddParityNormalizeFamily(a, hyperbolic)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.BinaryExpr:
		l := oddParityNormalizeFamily(n.Left, hyperbolic)
		r := oddParityNormalizeFamily(n.Right, hyperbolic)
		switch n.Op {
		case ast.BinaryDiv:
			if oddParityIsFamilyAtom(r, hyperbolic) {
				inv := oddParityCollapsePow(r, -1)
				if lit, ok := extractSimpleRationalLiteral(l); ok && lit.Cmp(big.NewRat(1, 1)) == 0 {
					return inv
				}
				return &ast.BinaryExpr{Op: ast.BinaryMul, Left: l, Right: inv}
			}
		case ast.BinaryPow:
			if k, ok := oddParityIntLiteral(r); ok && oddParityIsFamilyAtom(l, hyperbolic) {
				return oddParityCollapsePow(l, k)
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}
	}
	return e
}

// oddParityDistributeTrigPowers rewrites, everywhere in e (already in oddParityNormalizeTrig form),
// an integer power of a product with a trig atom among its factors as the product of the powers:
// tan(t)^2 arrives as (sin(t)*cos(t)^(-1))^2 and becomes sin(t)^2*cos(t)^(-2). (AB)^k = A^k B^k for an
// integer k is exact (z^k is single valued). Without it the odd-chart substitution sees sin(t) to
// the first power inside the square and declines although sin(t)^2 is even. It is applied only to
// the chain factors of the odd and reciprocal charts (oddParityPlan): the kappa charts would accept
// the distributed radicals of tan^2 as rational radicands of (1-u^2) that the inner pipeline
// declines, and pre-empt the tangent chart that integrates tan^2 * (a + b tan^2)^p.
func oddParityDistributeTrigPowers(e ast.Expr) ast.Expr {
	return oddParityDistributeFamilyPowers(e, false)
}

// oddParityDistributeFamilyPowers is oddParityDistributeTrigPowers for the circular or the
// hyperbolic family.
func oddParityDistributeFamilyPowers(e ast.Expr, hyperbolic bool) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: oddParityDistributeFamilyPowers(n.Expr, hyperbolic)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = oddParityDistributeFamilyPowers(a, hyperbolic)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.BinaryExpr:
		l := oddParityDistributeFamilyPowers(n.Left, hyperbolic)
		r := oddParityDistributeFamilyPowers(n.Right, hyperbolic)
		if n.Op == ast.BinaryPow {
			if k, ok := oddParityIntLiteral(r); ok && oddParityProductHasFamilyAtom(l, hyperbolic) {
				return oddParityDistributeFamilyIntPow(l, k, hyperbolic)
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}
	}
	return e
}

// oddParityProductHasTrigAtom reports whether e is a product of factors (BinaryMul nodes) at least
// one of which is a sin/cos trig atom.
func oddParityProductHasTrigAtom(e ast.Expr) bool {
	return oddParityProductHasFamilyAtom(e, false)
}

// oddParityProductHasFamilyAtom is oddParityProductHasTrigAtom for the circular or hyperbolic family.
func oddParityProductHasFamilyAtom(e ast.Expr, hyperbolic bool) bool {
	b, ok := e.(*ast.BinaryExpr)
	if !ok || b.Op != ast.BinaryMul {
		return false
	}
	var has func(ast.Expr) bool
	has = func(x ast.Expr) bool {
		if m, isMul := x.(*ast.BinaryExpr); isMul && m.Op == ast.BinaryMul {
			return has(m.Left) || has(m.Right)
		}
		return oddParityIsFamilyAtom(x, hyperbolic)
	}
	return has(b)
}

// oddParityDistributeIntPow returns e^k for an integer k with the power distributed over the
// factors of the product e, collapsing the power of each trig atom.
func oddParityDistributeIntPow(e ast.Expr, k int) ast.Expr {
	return oddParityDistributeFamilyIntPow(e, k, false)
}

// oddParityDistributeFamilyIntPow is oddParityDistributeIntPow for the circular or hyperbolic family.
func oddParityDistributeFamilyIntPow(e ast.Expr, k int, hyperbolic bool) ast.Expr {
	if m, isMul := e.(*ast.BinaryExpr); isMul && m.Op == ast.BinaryMul {
		return &ast.BinaryExpr{Op: ast.BinaryMul,
			Left:  oddParityDistributeFamilyIntPow(m.Left, k, hyperbolic),
			Right: oddParityDistributeFamilyIntPow(m.Right, k, hyperbolic)}
	}
	if oddParityIsFamilyAtom(e, hyperbolic) {
		return oddParityCollapsePow(e, k)
	}
	if k == 1 {
		return e
	}
	return ast.NewPower(e, ast.NewNumberLiteral(big.NewRat(int64(k), 1)))
}

// oddParityIsTrigAtom: sin(t), cos(t), or sin(t)^m / cos(t)^m with m an integer literal.
func oddParityIsTrigAtom(e ast.Expr) bool {
	return oddParityIsFamilyAtom(e, false)
}

// oddParityIsFamilyAtom is oddParityIsTrigAtom for the circular (sin, cos) or the hyperbolic
// (sinh, cosh) family.
func oddParityIsFamilyAtom(e ast.Expr, hyperbolic bool) bool {
	primary := func(name string) bool {
		if hyperbolic {
			return name == "sinh" || name == "cosh"
		}
		return name == "sin" || name == "cos"
	}
	switch n := e.(type) {
	case *ast.CallExpr:
		name, _, ok := oddParityFamilyCall(n, hyperbolic)
		return ok && primary(name)
	case *ast.BinaryExpr:
		if n.Op != ast.BinaryPow {
			return false
		}
		call, isCall := n.Left.(*ast.CallExpr)
		if !isCall {
			return false
		}
		name, _, ok := oddParityFamilyCall(call, hyperbolic)
		if !ok || !primary(name) {
			return false
		}
		_, isInt := oddParityIntLiteral(n.Right)
		return isInt
	}
	return false
}

// oddParityCollapsePow returns atom^k for a trig atom (a bare call or call^m).
func oddParityCollapsePow(atom ast.Expr, k int) ast.Expr {
	base, m := atom, 1
	if b, ok := atom.(*ast.BinaryExpr); ok && b.Op == ast.BinaryPow {
		if mm, isInt := oddParityIntLiteral(b.Right); isInt {
			base, m = b.Left, mm
		}
	}
	return ast.NewPower(base, ast.NewNumberLiteral(big.NewRat(int64(m*k), 1)))
}

// oddParityParams is the sorted-by-first-occurrence union of the free parameters of the original
// integrand and of the image (the integration variable and the substitution variable excluded).
func oddParityParams(expr, image ast.Expr, variable, uVar string) []string {
	seen := map[string]bool{}
	var out []string
	add := func(names []string) {
		for _, n := range names {
			if n == variable || n == uVar || seen[n] {
				continue
			}
			seen[n] = true
			out = append(out, n)
		}
	}
	add(collectFreeParams(expr, variable))
	add(collectFreeParams(image, uVar))
	return out
}

// oddParityExpandRadicands expands, inside every sqrt(...) and every power with a non-integer
// exponent, a base that is a polynomial tree in u over the parameters (a + b*(1-u^2) becomes
// a + b - b*u^2). It is a polynomial identity, so each radicand keeps its value and its principal
// radical is unchanged; it only puts the radicand in the canonical form the inner pipeline's
// binomial-product and quadratic-radical recognizers expect. A base that mentions e/pi/i (which
// the expander may read as constants rather than parameters), that is not a polynomial tree, or
// whose expansion does not reproduce the same values at three test points, is left untouched.
// (ExpandString is not used: its final collect-by-variable step regroups a + b*(1-u^2) as
// a + (1-u^2)*b, which is no more expanded than the input.)
func oddParityExpandRadicands(e ast.Expr, uVar string) ast.Expr {
	expand := func(base ast.Expr) ast.Expr {
		if !oddParityIsPolynomialTree(base) || oddParityMentionsConstantSymbol(base) {
			return base
		}
		poly, ok := oddParityToPoly(base)
		if !ok {
			return base
		}
		expanded := oddParityPolyToAST(poly, uVar)
		if !oddParitySameValues(base, expanded, uVar) {
			return base
		}
		return expanded
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: oddParityExpandRadicands(n.Expr, uVar)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = oddParityExpandRadicands(a, uVar)
		}
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(args) == 1 {
			args[0] = expand(args[0])
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.BinaryExpr:
		l := oddParityExpandRadicands(n.Left, uVar)
		r := oddParityExpandRadicands(n.Right, uVar)
		if n.Op == ast.BinaryPow {
			if _, isInt := oddParityIntLiteral(r); !isInt {
				l = expand(l)
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}
	}
	return e
}

// oddParityIsPolynomialTree: numbers, symbols, +, -, *, unary minus and non-negative integer powers.
func oddParityIsPolynomialTree(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.NumberLiteral, *ast.Symbol:
		return true
	case *ast.UnaryExpr:
		return oddParityIsPolynomialTree(n.Expr)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul:
			return oddParityIsPolynomialTree(n.Left) && oddParityIsPolynomialTree(n.Right)
		case ast.BinaryPow:
			k, ok := oddParityIntLiteral(n.Right)
			return ok && k >= 0 && oddParityIsPolynomialTree(n.Left)
		}
	}
	return false
}

func oddParityMentionsConstantSymbol(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.Symbol:
		switch strings.ToLower(n.Name) {
		case "e", "pi", "i":
			return true
		}
	case *ast.UnaryExpr:
		return oddParityMentionsConstantSymbol(n.Expr)
	case *ast.BinaryExpr:
		return oddParityMentionsConstantSymbol(n.Left) || oddParityMentionsConstantSymbol(n.Right)
	case *ast.CallExpr:
		for _, a := range n.Args {
			if oddParityMentionsConstantSymbol(a) {
				return true
			}
		}
	}
	return false
}

// oddParitySameValues compares two expressions at three fixed complex points with every free
// symbol bound to a distinct value (a sanity guard for the expansion above).
func oddParitySameValues(a, b ast.Expr, uVar string) bool {
	names := map[string]bool{}
	for _, n := range collectFreeParams(a, uVar) {
		names[n] = true
	}
	for _, n := range collectFreeParams(b, uVar) {
		names[n] = true
	}
	for trial := 0; trial < 3; trial++ {
		env := map[string]complex128{strings.ToLower(uVar): complex(0.37+0.21*float64(trial), -0.18+0.11*float64(trial))}
		k := 0
		for name := range names {
			env[strings.ToLower(name)] = complex(1.3+0.37*float64(trial)+0.61*float64(k), 0.23*float64(k+1))
			k++
		}
		va, errA := cdEval(a, "\x00none", env)
		vb, errB := cdEval(b, "\x00none", env)
		if errA != nil || errB != nil {
			return false
		}
		if cmplx.Abs(va.v-vb.v) > 1e-9*(1+cmplx.Abs(va.v)) {
			return false
		}
	}
	return true
}

// oddParityPoly is a multivariate polynomial with rational coefficients; the key of a monomial is
// its sorted "name^k" factors joined by "*" ("" for the constant monomial).
type oddParityPoly map[string]*big.Rat

type oddParityMono map[string]int

func oddParityMonoKey(m oddParityMono) string {
	names := make([]string, 0, len(m))
	for n, k := range m {
		// Negative exponents occur only in the Laurent polynomials of the reciprocal charts.
		if k != 0 {
			names = append(names, n)
		}
	}
	sort.Strings(names)
	parts := make([]string, len(names))
	for i, n := range names {
		parts[i] = n + "^" + strconv.Itoa(m[n])
	}
	return strings.Join(parts, "*")
}

func oddParityMonoFromKey(key string) oddParityMono {
	m := oddParityMono{}
	if key == "" {
		return m
	}
	for _, part := range strings.Split(key, "*") {
		i := strings.LastIndex(part, "^")
		k, _ := strconv.Atoi(part[i+1:])
		m[part[:i]] = k
	}
	return m
}

func (p oddParityPoly) addTerm(key string, c *big.Rat) {
	if c.Sign() == 0 {
		return
	}
	if cur, ok := p[key]; ok {
		cur.Add(cur, c)
		if cur.Sign() == 0 {
			delete(p, key)
		}
		return
	}
	p[key] = new(big.Rat).Set(c)
}

func oddParityPolyAdd(a, b oddParityPoly, negateB bool) oddParityPoly {
	out := oddParityPoly{}
	for k, c := range a {
		out.addTerm(k, c)
	}
	for k, c := range b {
		if negateB {
			out.addTerm(k, new(big.Rat).Neg(c))
		} else {
			out.addTerm(k, c)
		}
	}
	return out
}

func oddParityPolyMul(a, b oddParityPoly) oddParityPoly {
	out := oddParityPoly{}
	for ka, ca := range a {
		ma := oddParityMonoFromKey(ka)
		for kb, cb := range b {
			m := oddParityMono{}
			for n, k := range ma {
				m[n] += k
			}
			for n, k := range oddParityMonoFromKey(kb) {
				m[n] += k
			}
			out.addTerm(oddParityMonoKey(m), new(big.Rat).Mul(ca, cb))
		}
	}
	return out
}

// oddParityToPoly converts a polynomial tree (see oddParityIsPolynomialTree) to a polynomial.
func oddParityToPoly(e ast.Expr) (oddParityPoly, bool) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n.Value == nil {
			return nil, false
		}
		p := oddParityPoly{}
		p.addTerm("", n.Value)
		return p, true
	case *ast.Symbol:
		p := oddParityPoly{}
		p.addTerm(n.Name+"^1", big.NewRat(1, 1))
		return p, true
	case *ast.UnaryExpr:
		inner, ok := oddParityToPoly(n.Expr)
		if !ok {
			return nil, false
		}
		if n.Op == ast.UnaryMinus {
			return oddParityPolyAdd(oddParityPoly{}, inner, true), true
		}
		return inner, true
	case *ast.BinaryExpr:
		l, okL := oddParityToPoly(n.Left)
		if !okL {
			return nil, false
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul:
			r, okR := oddParityToPoly(n.Right)
			if !okR {
				return nil, false
			}
			switch n.Op {
			case ast.BinaryAdd:
				return oddParityPolyAdd(l, r, false), true
			case ast.BinarySub:
				return oddParityPolyAdd(l, r, true), true
			}
			return oddParityPolyMul(l, r), true
		case ast.BinaryPow:
			k, ok := oddParityIntLiteral(n.Right)
			if !ok || k < 0 {
				return nil, false
			}
			out := oddParityPoly{}
			out.addTerm("", big.NewRat(1, 1))
			for i := 0; i < k; i++ {
				out = oddParityPolyMul(out, l)
			}
			return out, true
		}
	}
	return nil, false
}

// oddParityPolyToAST renders a polynomial as a sum of terms, ascending in the degree of uVar and
// then by monomial key; the zero polynomial is the literal 0.
func oddParityPolyToAST(p oddParityPoly, uVar string) ast.Expr {
	if len(p) == 0 {
		return ast.NewNumberLiteral(big.NewRat(0, 1))
	}
	keys := make([]string, 0, len(p))
	for k := range p {
		keys = append(keys, k)
	}
	degU := func(key string) int { return oddParityMonoFromKey(key)[uVar] }
	sort.Slice(keys, func(i, j int) bool {
		if di, dj := degU(keys[i]), degU(keys[j]); di != dj {
			return di < dj
		}
		return keys[i] < keys[j]
	})
	var out ast.Expr
	for _, key := range keys {
		c := p[key]
		mono := oddParityMonoFromKey(key)
		names := make([]string, 0, len(mono))
		for n := range mono {
			names = append(names, n)
		}
		sort.Slice(names, func(i, j int) bool {
			// parameters first, then the substitution variable
			if (names[i] == uVar) != (names[j] == uVar) {
				return names[j] == uVar
			}
			return names[i] < names[j]
		})
		var term ast.Expr
		abs := new(big.Rat).Abs(c)
		if abs.Cmp(big.NewRat(1, 1)) != 0 || len(names) == 0 {
			term = ast.NewNumberLiteral(abs)
		}
		for _, n := range names {
			var f ast.Expr = &ast.Symbol{Name: n}
			if mono[n] != 1 {
				f = ast.NewPower(f, ast.NewNumberLiteral(big.NewRat(int64(mono[n]), 1)))
			}
			if term == nil {
				term = f
			} else {
				term = ast.NewMul(term, f)
			}
		}
		switch {
		case out == nil && c.Sign() < 0:
			out = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: term}
		case out == nil:
			out = term
		case c.Sign() < 0:
			out = ast.NewSub(out, term)
		default:
			out = ast.NewAdd(out, term)
		}
	}
	return out
}

// oddParityEvenInU reports whether every occurrence of the substitution variable in e is the base
// of a power with an even integer exponent (so e is a function of u^2).
func oddParityEvenInU(e ast.Expr, uVar string) bool {
	switch n := e.(type) {
	case *ast.Symbol:
		return n.Name != uVar
	case *ast.UnaryExpr:
		return oddParityEvenInU(n.Expr, uVar)
	case *ast.CallExpr:
		for _, a := range n.Args {
			if !oddParityEvenInU(a, uVar) {
				return false
			}
		}
		return true
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if sym, ok := n.Left.(*ast.Symbol); ok && sym.Name == uVar {
				k, isInt := oddParityIntLiteral(n.Right)
				return isInt && k%2 == 0
			}
		}
		return oddParityEvenInU(n.Left, uVar) && oddParityEvenInU(n.Right, uVar)
	}
	return true
}

// oddParitySubstituteShift returns e with kept(theta) replaced by 1 - w. ok=false when the other
// trig function (or any other trig call) occurs, or the integration variable occurs outside a trig
// argument.
func oddParitySubstituteShift(e ast.Expr, chart oddParityChart, thetaStr, wVar, variable string) (ast.Expr, bool) {
	switch n := e.(type) {
	case nil:
		return nil, false
	case *ast.NumberLiteral:
		return n, true
	case *ast.Symbol:
		if n.Name == variable {
			return nil, false
		}
		return n, true
	case *ast.UnaryExpr:
		inner, ok := oddParitySubstituteShift(n.Expr, chart, thetaStr, wVar, variable)
		if !ok {
			return nil, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, true
	case *ast.CallExpr:
		if name, arg, isTrig := oddParityTrigCall(n); isTrig {
			if arg == thetaStr && name == chart.kept {
				if chart.shiftPlus {
					return ast.NewSub(&ast.Symbol{Name: wVar}, ast.NewNumberLiteral(big.NewRat(1, 1))), true
				}
				return ast.NewSub(ast.NewNumberLiteral(big.NewRat(1, 1)), &ast.Symbol{Name: wVar}), true
			}
			return nil, false
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			img, ok := oddParitySubstituteShift(a, chart, thetaStr, wVar, variable)
			if !ok {
				return nil, false
			}
			args[i] = img
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}, true
	case *ast.BinaryExpr:
		l, okL := oddParitySubstituteShift(n.Left, chart, thetaStr, wVar, variable)
		if !okL {
			return nil, false
		}
		r, okR := oddParitySubstituteShift(n.Right, chart, thetaStr, wVar, variable)
		if !okR {
			return nil, false
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}, true
	}
	return nil, false
}

// oddParityShiftedImage recognizes F = K g(kept) prod (alpha_i + beta_i kept)^q_i with g rational in
// kept(theta), an even integer power of the other trig function, at most two radicals of linear functions of
// kept(theta), and builds the image of the shifted chart w = 1 - kept(theta):
//
//	h(w) = (+-1/beta) K g(1-w) prod (alpha_i + beta_i (1-w))^q_i  w^(-1/2) (2-w)^(-1/2)
//
// (see the doc comment of tryIntegrateTrigOddParityChain). The scope is the family the inner
// AppellF1 route integrates: at least one radical exponent must have a denominator other than 2,
// or else (square roots only) no other chart applies and there is exactly one radical.
func oddParityShiftedImage(f *oddParityFactors, chart oddParityChart, theta ast.Expr, thetaStr string, beta ast.Expr,
	wVar, variable string, otherApplied bool) (image ast.Expr, split, extra []ast.Expr, merged, ok bool) {
	keptN, evenN := f.nc, f.ns
	if chart.kept == "sin" {
		keptN, evenN = f.ns, f.nc
	}
	if evenN%2 != 0 {
		return nil, nil, nil, false, false
	}
	type radical struct {
		base ast.Expr
		expo *big.Rat
		orig ast.Expr // the integrand's own chain term (before the substitution)
		mult int      // its integer multiplicity
	}
	var radicals []radical
	var rationals []oddParityTerm
	canon := func(base ast.Expr) (ast.Expr, int, bool) {
		poly, ok := oddParityToPoly(base)
		if !ok {
			return nil, 0, false
		}
		deg := 0
		for key := range poly {
			if d := oddParityMonoFromKey(key)[wVar]; d > deg {
				deg = d
			}
		}
		rendered := oddParityPolyToAST(poly, wVar)
		if !oddParitySameValues(base, rendered, wVar) {
			return nil, 0, false
		}
		return rendered, deg, true
	}
	for _, t := range f.chain {
		sub, ok := oddParitySubstituteShift(t.expr, chart, thetaStr, wVar, variable)
		if !ok {
			return nil, nil, nil, false, false
		}
		if oddParityIsPolynomialTree(sub) {
			rendered, _, ok := canon(sub)
			if !ok {
				return nil, nil, nil, false, false
			}
			rationals = append(rationals, oddParityTerm{expr: rendered, mult: t.mult})
			continue
		}
		var base ast.Expr
		var q *big.Rat
		switch n := sub.(type) {
		case *ast.CallExpr:
			if n.Callee == nil || !strings.EqualFold(n.Callee.Name, "sqrt") || len(n.Args) != 1 {
				return nil, nil, nil, false, false
			}
			base, q = n.Args[0], big.NewRat(1, 2)
		case *ast.BinaryExpr:
			if n.Op != ast.BinaryPow {
				return nil, nil, nil, false, false
			}
			lit, isLit := extractSimpleRationalLiteral(n.Right)
			if !isLit || lit == nil {
				return nil, nil, nil, false, false
			}
			base, q = n.Left, lit
		default:
			return nil, nil, nil, false, false
		}
		if !oddParityIsPolynomialTree(base) {
			return nil, nil, nil, false, false
		}
		rendered, deg, ok := canon(base)
		if !ok {
			return nil, nil, nil, false, false
		}
		expo := new(big.Rat).Mul(q, big.NewRat(int64(t.mult), 1))
		if expo.IsInt() {
			// (base^q)^mult with an integer exponent is a rational factor of g
			if !expo.Num().IsInt64() || expo.Num().Int64() > oddParityMaxExponent || expo.Num().Int64() < -oddParityMaxExponent {
				return nil, nil, nil, false, false
			}
			rationals = append(rationals, oddParityTerm{expr: rendered, mult: int(expo.Num().Int64())})
			continue
		}
		if deg != 1 {
			return nil, nil, nil, false, false // a radical of a non-linear function of kept(theta)
		}
		radicals = append(radicals, radical{base: rendered, expo: expo, orig: t.expr, mult: t.mult})
	}
	if len(radicals) == 0 || len(radicals) > 2 {
		return nil, nil, nil, false, false
	}
	nonSquare := false
	for _, r := range radicals {
		if r.expo.Denom().Cmp(big.NewInt(2)) != 0 {
			nonSquare = true
		}
	}
	if !nonSquare && (otherApplied || len(radicals) != 1) {
		return nil, nil, nil, false, false
	}

	baseNums, baseDens := oddParityPrefactors(f, chart.jacobianNegative, beta)
	pow := func(base ast.Expr, p int) ast.Expr {
		if p == 1 {
			return base
		}
		return ast.NewPower(base, ast.NewNumberLiteral(big.NewRat(int64(p), 1)))
	}
	w := func() ast.Expr { return &ast.Symbol{Name: wVar} }
	one := func() ast.Expr { return ast.NewNumberLiteral(big.NewRat(1, 1)) }
	twoMinusW := func() ast.Expr { return ast.NewSub(ast.NewNumberLiteral(big.NewRat(2, 1)), w()) }
	radicalFactor := func(base ast.Expr, abs *big.Rat) ast.Expr {
		if abs.Cmp(big.NewRat(1, 2)) == 0 {
			return ast.NewCall("sqrt", cloneExprAST(base))
		}
		return ast.NewPower(cloneExprAST(base), ast.NewNumberLiteral(new(big.Rat).Set(abs)))
	}
	// Jacobian: dx = dw / (beta D-factor), sin(theta) = kappa'' sqrt(w) sqrt(2-w): kept as two
	// separate factors, never merged with each other.
	jacobian := []ast.Expr{ast.NewCall("sqrt", w()), ast.NewCall("sqrt", twoMinusW())}

	nums := append([]ast.Expr(nil), baseNums...)
	dens := append([]ast.Expr(nil), baseDens...)
	place := func(base ast.Expr, p int) {
		switch {
		case p > 0:
			nums = append(nums, pow(base, p))
		case p < 0:
			dens = append(dens, pow(base, -p))
		}
	}
	// placeRat places base^e for a rational e (an integer power, a square root or a rational power).
	placeRat := func(base ast.Expr, e *big.Rat) {
		if e.Sign() == 0 {
			return
		}
		abs := new(big.Rat).Abs(e)
		var factor ast.Expr
		if abs.IsInt() {
			factor = pow(cloneExprAST(base), int(abs.Num().Int64()))
		} else {
			factor = radicalFactor(base, abs)
		}
		if e.Sign() > 0 {
			nums = append(nums, factor)
		} else {
			dens = append(dens, factor)
		}
	}

	// MERGE of a radical (alpha (1 -+ cos))^q = kappa3 alpha^q (1 -+ cos)^q: a linear radical
	// proportional to w = 1 - cos or to 2 - w = 1 + cos merges with the Jacobian's w^(-1/2) or
	// (2-w)^(-1/2) into ONE binomial power, so the image stays a x^m (A+B x)^p (C+D x)^q product.
	// kappa3 = (alpha z)^q / (alpha^q z^q), z = 1 -+ cos(theta), is LOCALLY CONSTANT (its
	// denominator-th power is 1; algebraic over the constants, Bronstein, Symbolic Integration I,
	// Lemma 3.3.2) and is printed exactly like that. A positive rational alpha needs no kappa3.
	// The complementary even power is exactly
	// (1-kept^2)^(evenN/2)=(w*(2-w))^(evenN/2).
	// Combine it with the half-angle Jacobian before matching binomials.
	expW, exp2 := big.NewRat(int64(evenN-1), 2), big.NewRat(int64(evenN-1), 2)
	var generic []radical
	for _, r := range radicals {
		rp, okp := oddParityToPoly(r.base)
		if !okp {
			generic = append(generic, r)
			continue
		}
		rc := oddParityPolyCoeffs(rp, wVar)
		if len(rc) != 2 {
			generic = append(generic, r)
			continue
		}
		c0, c1 := rc[0], rc[1]
		target := ""
		var alpha oddParityPoly
		switch {
		case len(c0) == 0:
			target, alpha = "w", c1
		case len(oddParityPolyAdd(c0, oddParityPolyMul(c1, oddParityPoly{"": big.NewRat(2, 1)}), false)) == 0:
			target, alpha = "2-w", oddParityPolyAdd(oddParityPoly{}, c1, true)
		default:
			generic = append(generic, r)
			continue
		}
		merged = true
		alphaAST := oddParityPolyToAST(alpha, wVar)
		if target == "w" {
			expW.Add(expW, r.expo)
		} else {
			exp2.Add(exp2, r.expo)
		}
		placeRat(alphaAST, r.expo)
		if !(len(alpha) == 1 && alpha[""] != nil && alpha[""].Sign() > 0) {
			keptCall := ast.NewCall(chart.kept, cloneExprAST(theta))
			var z ast.Expr = ast.NewSub(one(), keptCall)
			if (target == "2-w") != chart.shiftPlus {
				z = ast.NewAdd(one(), ast.NewCall(chart.kept, cloneExprAST(theta)))
			}
			var numer ast.Expr
			switch r.mult {
			case 1:
				numer = cloneExprAST(r.orig)
			case -1:
				numer = ast.NewDiv(one(), cloneExprAST(r.orig))
			default:
				numer = ast.NewPower(cloneExprAST(r.orig), ast.NewNumberLiteral(big.NewRat(int64(r.mult), 1)))
			}
			expoLit := func() ast.Expr { return ast.NewNumberLiteral(new(big.Rat).Set(r.expo)) }
			extra = append(extra, ast.NewDiv(numer, ast.NewMul(
				ast.NewPower(cloneExprAST(alphaAST), expoLit()),
				ast.NewPower(z, expoLit()))))
		}
	}

	// The image as is.
	if merged {
		placeRat(w(), expW)
		placeRat(twoMinusW(), exp2)
	} else {
		dens = append(dens, jacobian...)
		place(w(), evenN/2)
		place(twoMinusW(), evenN/2)
	}
	if chart.shiftPlus {
		place(ast.NewSub(w(), one()), keptN)
	} else {
		place(ast.NewSub(one(), w()), keptN)
	}
	for _, r := range rationals {
		place(cloneExprAST(r.expr), r.mult)
	}
	for _, r := range generic {
		abs := new(big.Rat).Abs(r.expo)
		if r.expo.Sign() > 0 {
			nums = append(nums, radicalFactor(r.base, abs))
		} else {
			dens = append(dens, radicalFactor(r.base, abs))
		}
	}
	image = ast.NewDiv(multiplyExprs(nums), multiplyExprs(dens))

	// The split: with ONE radical R = c0 + c1 w and a POLYNOMIAL remaining factor g(w) of degree
	// J >= 1, re-expand g in powers of R, g = sum_i (P_i / c1^J) R^i (exact: w = (R - c0)/c1), so
	// that g R^q = sum_i (P_i/c1^J) R^(q+i) and every term is a pure binomial-product image.
	if len(radicals) == 1 && !merged && keptN >= 0 {
		gPoly := oddParityPoly{"": big.NewRat(1, 1)}
		linear := oddParityPoly{"": big.NewRat(1, 1)}
		linear.addTerm(wVar+"^1", big.NewRat(-1, 1)) // 1 - w
		if chart.shiftPlus {
			linear = oddParityPoly{"": big.NewRat(-1, 1), wVar + "^1": big.NewRat(1, 1)}
		}
		for i := 0; i < keptN; i++ {
			gPoly = oddParityPolyMul(gPoly, linear)
		}
		polynomial := true
		for _, r := range rationals {
			rp, okp := oddParityToPoly(r.expr)
			if !okp || r.mult < 0 {
				polynomial = false
				break
			}
			for i := 0; i < r.mult; i++ {
				gPoly = oddParityPolyMul(gPoly, rp)
			}
		}
		radPoly, okRad := oddParityToPoly(radicals[0].base)
		gc := oddParityPolyCoeffs(gPoly, wVar)
		if polynomial && okRad && len(gc)-1 >= 1 && len(gc)-1 <= 6 {
			rc := oddParityPolyCoeffs(radPoly, wVar)
			if len(rc) == 2 {
				c0, c1 := rc[0], rc[1]
				J := len(gc) - 1
				negC0 := oddParityPolyAdd(oddParityPoly{}, c0, true)
				c1Pow := make([]oddParityPoly, J+1)
				negC0Pow := make([]oddParityPoly, J+1)
				c1Pow[0] = oddParityPoly{"": big.NewRat(1, 1)}
				negC0Pow[0] = oddParityPoly{"": big.NewRat(1, 1)}
				for i := 1; i <= J; i++ {
					c1Pow[i] = oddParityPolyMul(c1Pow[i-1], c1)
					negC0Pow[i] = oddParityPolyMul(negC0Pow[i-1], negC0)
				}
				good := true
				var terms []ast.Expr
				for i := 0; i <= J; i++ {
					pi := oddParityPoly{}
					for j := i; j <= J; j++ {
						binom := new(big.Int).Binomial(int64(j), int64(i))
						term := oddParityPolyMul(oddParityPolyMul(gc[j], negC0Pow[j-i]), c1Pow[J-j])
						pi = oddParityPolyAdd(pi, oddParityPolyMul(term, oddParityPoly{"": new(big.Rat).SetInt(binom)}), false)
					}
					if len(pi) == 0 {
						continue
					}
					tn := append([]ast.Expr(nil), baseNums...)
					td := append(append([]ast.Expr(nil), baseDens...), jacobian...)
					// Every split term retains the complementary even power,
					// just as the unsplit image does: comp^evenN =
					// (w*(2-w))^(evenN/2), including negative evenN.
					for _, base := range []ast.Expr{w(), twoMinusW()} {
						if evenN > 0 {
							tn = append(tn, pow(base, evenN/2))
						} else if evenN < 0 {
							td = append(td, pow(base, -evenN/2))
						}
					}
					if !(len(pi) == 1 && pi[""] != nil && pi[""].Cmp(big.NewRat(1, 1)) == 0) {
						tn = append(tn, oddParityPolyToAST(pi, wVar))
					}
					if J > 0 {
						td = append(td, pow(oddParityPolyToAST(c1, wVar), J))
					}
					e := new(big.Rat).Add(radicals[0].expo, big.NewRat(int64(i), 1))
					if e.IsInt() {
						good = false // cannot happen for a non-integer q, but never emit a polynomial R^k here
						break
					}
					if e.Sign() > 0 {
						tn = append(tn, radicalFactor(radicals[0].base, new(big.Rat).Abs(e)))
					} else {
						td = append(td, radicalFactor(radicals[0].base, new(big.Rat).Abs(e)))
					}
					terms = append(terms, ast.NewDiv(multiplyExprs(tn), multiplyExprs(td)))
				}
				if good && len(terms) > 0 {
					split = terms
				}
			}
		}
	}
	return image, split, extra, merged, true
}

// oddParityPrefactors returns the numerator and denominator factors common to every image: the
// sign (with the Jacobian sign `negative`), the folded numeric coefficient, 1/beta and the
// variable-free non-numeric factors.
func oddParityPrefactors(f *oddParityFactors, negative bool, beta ast.Expr) (nums, dens []ast.Expr) {
	sign := f.sign
	if negative {
		sign = -sign
	}
	coef := new(big.Rat).Set(f.coef)
	if coef.Sign() < 0 {
		sign = -sign
		coef.Neg(coef)
	}
	numLit := new(big.Int).Set(coef.Num())
	if sign < 0 {
		numLit.Neg(numLit)
	}
	if numLit.Cmp(big.NewInt(1)) != 0 {
		nums = append(nums, ast.NewNumberLiteral(new(big.Rat).SetInt(numLit)))
	}
	if coef.Denom().Cmp(big.NewInt(1)) != 0 {
		dens = append(dens, ast.NewNumberLiteral(new(big.Rat).SetInt(coef.Denom())))
	}
	if c, isConst := extractNumericConstant(beta); !isConst || c.Cmp(big.NewRat(1, 1)) != 0 {
		dens = append(dens, cloneExprAST(beta))
	}
	for _, t := range f.consts {
		base := cloneExprAST(t.expr)
		switch {
		case t.mult == 1:
			nums = append(nums, base)
		case t.mult > 1:
			nums = append(nums, ast.NewPower(base, ast.NewNumberLiteral(big.NewRat(int64(t.mult), 1))))
		case t.mult == -1:
			dens = append(dens, base)
		case t.mult < -1:
			dens = append(dens, ast.NewPower(base, ast.NewNumberLiteral(big.NewRat(int64(-t.mult), 1))))
		}
	}
	return nums, dens
}

// oddParityPolyCoeffs splits p by the degree of wVar: out[d] is the coefficient polynomial (in the
// remaining symbols) of wVar^d.
func oddParityPolyCoeffs(p oddParityPoly, wVar string) []oddParityPoly {
	maxd := 0
	for key := range p {
		if d := oddParityMonoFromKey(key)[wVar]; d > maxd {
			maxd = d
		}
	}
	out := make([]oddParityPoly, maxd+1)
	for i := range out {
		out[i] = oddParityPoly{}
	}
	for key, c := range p {
		m := oddParityMonoFromKey(key)
		d := m[wVar]
		delete(m, wVar)
		out[d].addTerm(oddParityMonoKey(m), c)
	}
	return out
}

// oddParityCaseRenames returns, for parameters that differ only by case (A and a), fresh names for
// every one of the group except the all-lower-case (else the first) member, so that no two names the
// inner pipeline sees collide case-insensitively. Fresh names avoid every parameter, the
// substitution variable and the integration variable, case-insensitively.
//
// A fresh name starts with the name it replaces (A -> Aqcap1), so it sorts where that name did: the
// polynomial variable order follows the names, and the multivariate gcds of the inner integration
// depend on it. With the earlier spelling qacap1 the linear parameters A, B, C moved from the front of
// the order to just before the chart variable, and the inner integration of
// sqrt(c+d*tan)*(A+B*tan+C*tan^2)/(a+b*tan)^2 took 15 s instead of 2.4 s (RUBI 4.3.4 row 94;
// Ferratica-ldjf6).
func oddParityCaseRenames(params []string, uVar, variable string) map[string]string {
	groups := map[string][]string{}
	used := map[string]bool{strings.ToLower(uVar): true, strings.ToLower(variable): true}
	for _, name := range params {
		lower := strings.ToLower(name)
		groups[lower] = append(groups[lower], name)
		used[lower] = true
	}
	renames := map[string]string{}
	keys := make([]string, 0, len(groups))
	for k := range groups {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for _, lower := range keys {
		names := groups[lower]
		if len(names) < 2 {
			continue
		}
		sort.Strings(names)
		keep := names[0]
		for _, n := range names {
			if n == lower {
				keep = n
			}
		}
		for _, n := range names {
			if n == keep {
				continue
			}
			for i := 1; ; i++ {
				fresh := n + "qcap" + strconv.Itoa(i)
				if !used[strings.ToLower(fresh)] {
					used[strings.ToLower(fresh)] = true
					renames[n] = fresh
					break
				}
			}
		}
	}
	return renames
}

// oddParitySquareRootsOnly reports whether every non-integer power in e is a half-integer numeric
// power or a sqrt call: no symbolic exponent and no other root index.
func oddParitySquareRootsOnly(e ast.Expr) bool {
	ok := true
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if !ok || n == nil {
			return
		}
		switch t := n.(type) {
		case *ast.BinaryExpr:
			if t.Op == ast.BinaryPow {
				q, isNum := extractNumericConstant(t.Right)
				if !isNum {
					if oddParityHasSymbol(t.Right) {
						ok = false
						return
					}
				} else if !q.IsInt() && q.Denom().Cmp(big.NewInt(2)) != 0 {
					ok = false
					return
				}
			}
			walk(t.Left)
			walk(t.Right)
		case *ast.UnaryExpr:
			walk(t.Expr)
		case *ast.CallExpr:
			if t.Callee != nil && strings.EqualFold(t.Callee.Name, "cbrt") {
				ok = false
				return
			}
			for _, a := range t.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return ok
}

// oddParityHasSymbol reports whether e mentions any symbol (an exponent that is not a number).
func oddParityHasSymbol(e ast.Expr) bool {
	switch t := e.(type) {
	case *ast.Symbol:
		return true
	case *ast.UnaryExpr:
		return oddParityHasSymbol(t.Expr)
	case *ast.BinaryExpr:
		return oddParityHasSymbol(t.Left) || oddParityHasSymbol(t.Right)
	case *ast.CallExpr:
		for _, a := range t.Args {
			if oddParityHasSymbol(a) {
				return true
			}
		}
	}
	return false
}

// oddParityQuarticInU reports whether every occurrence of the substitution variable in e is the base
// of a power whose integer exponent is divisible by 4 (so e is a function of u^4).
func oddParityQuarticInU(e ast.Expr, uVar string) bool {
	switch n := e.(type) {
	case *ast.Symbol:
		return n.Name != uVar
	case *ast.UnaryExpr:
		return oddParityQuarticInU(n.Expr, uVar)
	case *ast.CallExpr:
		for _, a := range n.Args {
			if !oddParityQuarticInU(a, uVar) {
				return false
			}
		}
		return true
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if sym, ok := n.Left.(*ast.Symbol); ok && sym.Name == uVar {
				k, isInt := oddParityIntLiteral(n.Right)
				return isInt && k%4 == 0
			}
		}
		return oddParityQuarticInU(n.Left, uVar) && oddParityQuarticInU(n.Right, uVar)
	}
	return true
}

// oddParityQuarticChain: the chain images are functions of u^4, and at least one mentions u.
func oddParityQuarticChain(chain []ast.Expr, uVar string) bool {
	mentions := false
	for _, c := range chain {
		if !oddParityQuarticInU(c, uVar) {
			return false
		}
		if containsVariable(c, uVar) {
			mentions = true
		}
	}
	return mentions
}

// oddParityQuarticSplit builds the images sum_{j=0..k} C(k,j) u^(keptN+2j) E(u) (1-u^4)^(-k)
// prefactored like oddParityBuildImage, for (oddN-1)/2 = -k.
func oddParityQuarticSplit(f *oddParityFactors, chain []ast.Expr, chart oddParityChart, oddN, keptN int,
	beta ast.Expr, uVar string) []ast.Expr {
	k := -(oddN - 1) / 2
	one := func() ast.Expr { return ast.NewNumberLiteral(big.NewRat(1, 1)) }
	pow := func(base ast.Expr, p int) ast.Expr {
		if p == 1 {
			return base
		}
		return ast.NewPower(base, ast.NewNumberLiteral(big.NewRat(int64(p), 1)))
	}
	var out []ast.Expr
	for j := 0; j <= k; j++ {
		nums, dens := oddParityPrefactors(f, chart.jacobianNegative, beta)
		place := func(base ast.Expr, p int) {
			switch {
			case p > 0:
				nums = append(nums, pow(base, p))
			case p < 0:
				dens = append(dens, pow(base, -p))
			}
		}
		if binom := new(big.Int).Binomial(int64(k), int64(j)); binom.Cmp(big.NewInt(1)) != 0 {
			nums = append(nums, ast.NewNumberLiteral(new(big.Rat).SetInt(binom)))
		}
		u := &ast.Symbol{Name: uVar}
		oneMinusU4 := ast.NewSub(one(), ast.NewPower(u, ast.NewNumberLiteral(big.NewRat(4, 1))))
		place(oneMinusU4, -k)
		place(&ast.Symbol{Name: uVar}, keptN+2*j)
		for i, t := range f.chain {
			place(cloneExprAST(chain[i]), t.mult)
		}
		out = append(out, ast.NewDiv(multiplyExprs(nums), multiplyExprs(dens)))
	}
	return out
}

// oddParityParitySplit recognizes F = K cos(theta)^q R(cos theta) (and the sin mirror) with q a rational
// that is neither an integer nor a half-integer and R a rational function of cos theta (every other
// x-dependent factor a polynomial of cos theta, no sin theta), and splits it by parity.
//
// With kappa_q = cos^q / (cos^2)^(q/2) (kappa_q^denominator = 1: locally constant, Bronstein,
// Symbolic Integration I, Lemma 3.3.2) the power is cos^q = kappa_q (cos^2)^(q/2) exactly. R(c) =
// E(c^2) + c O(c^2) with E = (R(c)+R(-c))/2 and O = (R(c)-R(-c))/(2c), exact. Then, with u = sin theta,
// D(u) = beta cos theta and cos^2 = 1-u^2 (a value identity):
//
//	ODD part   K kappa_q c O(c^2) (c^2)^(q/2) dx = kappa_q (K/beta) O(1-u^2) (1-u^2)^(q/2) du
//	EVEN part  K kappa_q E(c^2) (c^2)^(q/2) dx   = kappa_q kappa2 (K/beta) E(1-u^2) (1-u^2)^((q-1)/2) du
//
// the second because cos theta = kappa2 sqrt(1-u^2), kappa2 = cos/sqrt(cos^2) (locally constant),
// dx = du/(beta cos theta) and 1/kappa2 = kappa2. So  int F dx = kappa_q (H_odd(sin) + kappa2 H_even(sin)).
// Both images are x^m (A + B x^2)^p (1 - x^2)^q products. The sin mirror uses u = cos theta with
// D(u) = -beta sin theta.
//
// The candidate demands a certified FINAL answer (requireFinal).
func oddParityParitySplit(f *oddParityFactors, working, theta ast.Expr, thetaStr string, beta ast.Expr,
	uVar, variable string) []oddParityCandidate {
	var out []oddParityCandidate
	for _, fn := range []string{"cos", "sin"} {
		if cand, ok := oddParityParityFor(f, fn, working, theta, thetaStr, beta, uVar, variable); ok {
			out = append(out, cand)
		}
	}
	return out
}

func oddParityParityFor(f *oddParityFactors, fn string, working, theta ast.Expr, thetaStr string, beta ast.Expr,
	uVar, variable string) (oddParityCandidate, bool) {
	fnN, otherN := f.nc, f.ns
	oddChart, kappaChart := oddParityChartSin, oddParityChartKappaSin
	if fn == "sin" {
		fnN, otherN = f.ns, f.nc
		oddChart, kappaChart = oddParityChartCos, oddParityChartKappaCos
	}
	if otherN != 0 {
		return oddParityCandidate{}, false
	}
	cVar := freshVariableName(uVar+"c", working)
	q := big.NewRat(int64(fnN), 1)
	nonInteger := false
	num := oddParityPoly{"": big.NewRat(1, 1)}
	den := oddParityPoly{"": big.NewRat(1, 1)}
	mulPow := func(acc oddParityPoly, p oddParityPoly, n int) oddParityPoly {
		for i := 0; i < n; i++ {
			acc = oddParityPolyMul(acc, p)
		}
		return acc
	}
	// kappaR collects the locally constant ratios of reciprocal radicals (see the (c^k)^r case below).
	var kappaR []ast.Expr
	for _, t := range f.chain {
		sub, ok := oddParitySubstituteSym(t.expr, fn, thetaStr, cVar, variable)
		if !ok {
			return oddParityCandidate{}, false
		}
		if oddParityIsPolynomialTree(sub) {
			pp, okp := oddParityToPoly(sub)
			if !okp {
				return oddParityCandidate{}, false
			}
			if t.mult >= 0 {
				num = mulPow(num, pp, t.mult)
			} else {
				den = mulPow(den, pp, -t.mult)
			}
			continue
		}
		// A Laurent polynomial c^(-k) P(c) under an integer power (a + b*sec = c^(-1) (a c + b)): the integer
		// power c^(-k*mult) joins q and P^mult the numerator or denominator, exactly (integer powers multiply).
		if lp, okL := oddParityToLaurent(sub, cVar); okL {
			if k := -oddParityMinDegree(lp, cVar); k > 0 {
				shifted := oddParityPolyMul(lp, oddParityPoly{cVar + "^" + strconv.Itoa(k): big.NewRat(1, 1)})
				if oddParityMinDegree(shifted, cVar) >= 0 {
					if t.mult >= 0 {
						num = mulPow(num, shifted, t.mult)
					} else {
						den = mulPow(den, shifted, -t.mult)
					}
					q.Add(q, big.NewRat(int64(-k*t.mult), 1))
					continue
				}
			}
		}
		var r *big.Rat
		// A reciprocal radical (c^k)^r with k a nonzero integer ((cos^-1)^(2/3) from sec^(2/3)): its value is
		// c^(k r) times kappa = (cos^k)^r / cos^(k r), whose principal values differ only by exp(2 pi i r m)
		// (Log(1/c) = -Log(c) + 2 pi i on the negative axis), so kappa^den(r) = 1: algebraic over the constants,
		// a constant (Bronstein Lemma 3.3.2), locally constant, carried as an extra factor of every part.
		if pw, isPow := sub.(*ast.BinaryExpr); isPow && pw.Op == ast.BinaryPow {
			if inner, isInner := pw.Left.(*ast.BinaryExpr); isInner && inner.Op == ast.BinaryPow {
				sym, isSym := inner.Left.(*ast.Symbol)
				k, isInt := oddParityIntLiteral(inner.Right)
				lit, isLit := extractSimpleRationalLiteral(pw.Right)
				if isSym && sym.Name == cVar && isInt && k != 0 && isLit && lit != nil && !lit.IsInt() {
					exp := new(big.Rat).Mul(lit, big.NewRat(int64(k), 1))
					leaf := cloneExprAST(t.expr)
					if t.mult != 1 {
						leaf = ast.NewPower(leaf, ast.NewNumberLiteral(big.NewRat(int64(t.mult), 1)))
					}
					total := new(big.Rat).Mul(exp, big.NewRat(int64(t.mult), 1))
					kappaR = append(kappaR, ast.NewDiv(leaf,
						ast.NewPower(ast.NewCall(fn, cloneExprAST(theta)), ast.NewNumberLiteral(total))))
					q.Add(q, total)
					nonInteger = true
					continue
				}
			}
		}
		switch n := sub.(type) {
		case *ast.CallExpr:
			if n.Callee == nil || !strings.EqualFold(n.Callee.Name, "sqrt") || len(n.Args) != 1 {
				return oddParityCandidate{}, false
			}
			if sym, isSym := n.Args[0].(*ast.Symbol); !isSym || sym.Name != cVar {
				return oddParityCandidate{}, false
			}
			r = big.NewRat(1, 2)
		case *ast.BinaryExpr:
			sym, isSym := n.Left.(*ast.Symbol)
			lit, isLit := extractSimpleRationalLiteral(n.Right)
			if n.Op != ast.BinaryPow || !isSym || sym.Name != cVar || !isLit || lit == nil {
				return oddParityCandidate{}, false
			}
			r = lit
		default:
			return oddParityCandidate{}, false
		}
		q.Add(q, new(big.Rat).Mul(r, big.NewRat(int64(t.mult), 1)))
		nonInteger = true
	}
	if !nonInteger || q.IsInt() || q.Denom().Cmp(big.NewInt(2)) == 0 {
		return oddParityCandidate{}, false
	}
	degree := func(p oddParityPoly) int {
		d := 0
		for key := range p {
			if k := oddParityMonoFromKey(key)[cVar]; k > d {
				d = k
			}
		}
		return d
	}
	if degree(num) > 8 || degree(den) > 8 {
		return oddParityCandidate{}, false
	}

	// R(c) = num(c)/den(c), R(-c) = num(-c)/den(-c): E = (A+B)/(2 Dd), c O = (A-B)/(2 Dd) with
	// A = num(c) den(-c), B = num(-c) den(c), Dd = den(c) den(-c) (even in c).
	negOdd := func(p oddParityPoly) oddParityPoly {
		out := oddParityPoly{}
		for key, c := range p {
			if oddParityMonoFromKey(key)[cVar]%2 != 0 {
				out.addTerm(key, new(big.Rat).Neg(c))
			} else {
				out.addTerm(key, c)
			}
		}
		return out
	}
	half := oddParityPoly{"": big.NewRat(1, 2)}
	A := oddParityPolyMul(num, negOdd(den))
	B := oddParityPolyMul(negOdd(num), den)
	Dd := oddParityPolyMul(den, negOdd(den))
	even := oddParityPolyMul(oddParityPolyAdd(A, B, false), half)
	odd := oddParityPolyMul(oddParityPolyAdd(A, B, true), half)
	// compose turns a polynomial in c with the right parity into a polynomial in u: c^(2k) -> (1-u^2)^k
	// (shift = 0), or c^(2k+1) -> c * (1-u^2)^k, dropping the factor c (shift = 1).
	oneMinusU2 := oddParityPoly{"": big.NewRat(1, 1)}
	oneMinusU2.addTerm(uVar+"^2", big.NewRat(-1, 1))
	compose := func(p oddParityPoly, shift int) (oddParityPoly, bool) {
		out := oddParityPoly{}
		for key, c := range p {
			m := oddParityMonoFromKey(key)
			e := m[cVar] - shift
			if e < 0 || e%2 != 0 {
				return nil, false
			}
			delete(m, cVar)
			term := oddParityPoly{oddParityMonoKey(m): new(big.Rat).Set(c)}
			term = mulPow(term, oneMinusU2, e/2)
			out = oddParityPolyAdd(out, term, false)
		}
		return out, true
	}
	evenU, ok1 := compose(even, 0)
	oddU, ok2 := compose(odd, 1)
	denU, ok3 := compose(Dd, 0)
	if !ok1 || !ok2 || !ok3 || len(denU) == 0 {
		return oddParityCandidate{}, false
	}

	one := func() ast.Expr { return ast.NewNumberLiteral(big.NewRat(1, 1)) }
	fnCall := func() ast.Expr { return ast.NewCall(fn, cloneExprAST(theta)) }
	qLit := func(r *big.Rat) ast.Expr { return ast.NewNumberLiteral(new(big.Rat).Set(r)) }
	kappaQ := ast.NewDiv(
		ast.NewPower(fnCall(), qLit(q)),
		ast.NewPower(ast.NewPower(fnCall(), ast.NewNumberLiteral(big.NewRat(2, 1))), qLit(new(big.Rat).Quo(q, big.NewRat(2, 1)))))

	build := func(chart oddParityChart, numU oddParityPoly, exponent *big.Rat) ast.Expr {
		nums, dens := oddParityPrefactors(f, chart.jacobianNegative, beta)
		if !(len(numU) == 1 && numU[""] != nil && numU[""].Cmp(big.NewRat(1, 1)) == 0) {
			nums = append(nums, oddParityPolyToAST(numU, uVar))
		}
		if !(len(denU) == 1 && denU[""] != nil && denU[""].Cmp(big.NewRat(1, 1)) == 0) {
			dens = append(dens, oddParityPolyToAST(denU, uVar))
		}
		base := ast.NewSub(one(), ast.NewPower(&ast.Symbol{Name: uVar}, ast.NewNumberLiteral(big.NewRat(2, 1))))
		abs := new(big.Rat).Abs(exponent)
		var factor ast.Expr
		switch {
		case abs.Sign() == 0:
		case abs.IsInt():
			factor = ast.NewPower(base, ast.NewNumberLiteral(abs))
		case abs.Cmp(big.NewRat(1, 2)) == 0:
			factor = ast.NewCall("sqrt", base)
		default:
			factor = ast.NewPower(base, ast.NewNumberLiteral(abs))
		}
		if factor != nil {
			if exponent.Sign() > 0 {
				nums = append(nums, factor)
			} else {
				dens = append(dens, factor)
			}
		}
		return ast.NewDiv(multiplyExprs(nums), multiplyExprs(dens))
	}

	extras := func() []ast.Expr {
		out := []ast.Expr{cloneExprAST(kappaQ)}
		for _, k := range kappaR {
			out = append(out, cloneExprAST(k))
		}
		return out
	}
	var parts []oddParityPart
	if len(oddU) > 0 {
		parts = append(parts, oddParityPart{
			chart:  oddChart,
			images: []ast.Expr{build(oddChart, oddU, new(big.Rat).Quo(q, big.NewRat(2, 1)))},
			extra:  extras(),
		})
	}
	if len(evenU) > 0 {
		parts = append(parts, oddParityPart{
			chart:  kappaChart,
			images: []ast.Expr{build(kappaChart, evenU, new(big.Rat).Quo(new(big.Rat).Sub(q, big.NewRat(1, 1)), big.NewRat(2, 1)))},
			extra:  extras(),
		})
	}
	if len(parts) == 0 {
		return oddParityCandidate{}, false
	}
	return oddParityCandidate{chart: parts[0].chart, parts: parts, requireFinal: true}, true
}

// oddParitySubstituteSym returns e with fn(theta) replaced by the symbol sym. ok=false when another
// trig call occurs or the integration variable occurs outside a trig argument.
func oddParitySubstituteSym(e ast.Expr, fn, thetaStr, sym, variable string) (ast.Expr, bool) {
	switch n := e.(type) {
	case nil:
		return nil, false
	case *ast.NumberLiteral:
		return n, true
	case *ast.Symbol:
		if n.Name == variable {
			return nil, false
		}
		return n, true
	case *ast.UnaryExpr:
		inner, ok := oddParitySubstituteSym(n.Expr, fn, thetaStr, sym, variable)
		if !ok {
			return nil, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, true
	case *ast.CallExpr:
		if name, arg, isTrig := oddParityTrigCall(n); isTrig {
			if arg == thetaStr && name == fn {
				return &ast.Symbol{Name: sym}, true
			}
			return nil, false
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			img, ok := oddParitySubstituteSym(a, fn, thetaStr, sym, variable)
			if !ok {
				return nil, false
			}
			args[i] = img
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}, true
	case *ast.BinaryExpr:
		l, okL := oddParitySubstituteSym(n.Left, fn, thetaStr, sym, variable)
		if !okL {
			return nil, false
		}
		r, okR := oddParitySubstituteSym(n.Right, fn, thetaStr, sym, variable)
		if !okR {
			return nil, false
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}, true
	}
	return nil, false
}

// innerOutcomeFailed reports an inner integration that produced no formula.
func innerOutcomeFailed(outcome *IntegrationOutcome, err error) bool {
	if err != nil || outcome == nil {
		return true
	}
	if outcome.Status != IntegrationStatusSuccess && outcome.Status != IntegrationStatusUnsupported {
		return true
	}
	f := strings.TrimSpace(outcome.Formatted)
	return f == "" || isNonElementaryOutputString(f) || strings.Contains(strings.ToLower(f), "non-elementary")
}

// mergeImageSquareRoots merges the top-level square-root factors F = Prod B_i^(p_i) (p_i half-integers,
// at least two distinct radicands, rational in u) of a chart image into one: Yun's decomposition of
// F^2 = Q = T*P^2 (T squarefree polynomial, P rational) gives F = kappa * P * sqrt(T) with
// kappa^2 = Q/(P^2*T) = 1, so kappa is algebraic over the constants and locally constant (Bronstein,
// Symbolic Integration I, Lemma 3.3.2). Taken only when T has degree at most 2 in u (genus 0). It
// returns the merged image and kappa = F/(P*sqrt(T)) as an expression in u.
func mergeImageSquareRoots(image ast.Expr, uVar string, params []string) (ast.Expr, ast.Expr, bool) {
	type radical struct {
		node, base ast.Expr
		p          *big.Rat
	}
	var rads []radical
	var rest []ast.Expr
	var walk func(e ast.Expr, inDen bool) bool
	walk = func(e ast.Expr, inDen bool) bool {
		switch n := e.(type) {
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryMul:
				return walk(n.Left, inDen) && walk(n.Right, inDen)
			case ast.BinaryDiv:
				return walk(n.Left, inDen) && walk(n.Right, !inDen)
			}
		case *ast.UnaryExpr:
			if n.Op == ast.UnaryMinus {
				rest = append(rest, ast.NewNumberLiteral(big.NewRat(-1, 1)))
				return walk(n.Expr, inDen)
			}
		}
		if containsVariable(e, uVar) {
			if base, exp, expSym, ok := peelRadicalFactor(e, uVar); ok && expSym == nil && exp != nil &&
				!exp.IsInt() && new(big.Rat).Mul(exp, big.NewRat(2, 1)).IsInt() {
				p := new(big.Rat).Set(exp)
				if inDen {
					p.Neg(p)
				}
				rads = append(rads, radical{node: e, base: base, p: p})
				return true
			}
		}
		if inDen {
			rest = append(rest, ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), cloneExprAST(e)))
		} else {
			rest = append(rest, cloneExprAST(e))
		}
		return true
	}
	if !walk(image, false) || len(rads) < 2 {
		return nil, nil, false
	}
	distinct := map[string]bool{}
	var q ast.Expr
	for _, r := range rads {
		distinct[strings.TrimSpace(formatExpr(r.base))] = true
		term := ast.NewPower(cloneExprAST(r.base), ast.NewNumberLiteral(new(big.Rat).Mul(r.p, big.NewRat(2, 1))))
		if q == nil {
			q = term
		} else {
			q = ast.NewMul(q, term)
		}
	}
	if len(distinct) < 2 {
		return nil, nil, false
	}
	b := NewFieldBuilderWithParams(uVar, params)
	rf, err := b.BuildNormalized(q)
	if err != nil || rf == nil || b.Field == nil || len(b.Field.Extensions) > 0 {
		return nil, nil, false
	}
	rf = rf.Simplify()
	nsP, nqP, ok1 := squarefreeSquarePartOrConst(convertPolyMVToPolyOverField(rf.Num, uVar))
	dsP, dqP, ok2 := squarefreeSquarePartOrConst(convertPolyMVToPolyOverField(rf.Den, uVar))
	if !ok1 || !ok2 {
		return nil, nil, false
	}
	tP := nqP.Mul(dqP)
	if tP.Degree() > 2 {
		return nil, nil, false
	}
	allowed := map[string]bool{uVar: true}
	for _, name := range params {
		allowed[name] = true
	}
	toAST := func(p *PolyOverField) (ast.Expr, bool) {
		out, perr := parseStandaloneExpr(p.String())
		if perr != nil || out == nil {
			return nil, false
		}
		for _, name := range collectFreeParams(out, uVar) {
			if !allowed[name] {
				return nil, false
			}
		}
		return out, true
	}
	tAST, okT := toAST(tP)
	nsAST, okN := toAST(nsP)
	dAST, okD := toAST(dsP.Mul(dqP))
	if !okT || !okN || !okD {
		return nil, nil, false
	}
	tAST = tcExpandedRadicand(tAST, uVar)
	pAST := tcDiv(nsAST, dAST)
	var sqrtT ast.Expr = ast.NewNumberLiteral(big.NewRat(1, 1))
	if tP.Degree() > 0 || !isOneLiteral(tAST) {
		sqrtT = ast.NewCall("sqrt", tAST)
	}
	merged := tcMul(pAST, sqrtT)
	for _, r := range rest {
		merged = ast.NewMul(merged, r)
	}
	var num, den ast.Expr
	for _, r := range rads {
		node := cloneExprAST(r.node)
		if r.p.Sign() < 0 {
			if den == nil {
				den = node
			} else {
				den = ast.NewMul(den, node)
			}
			continue
		}
		if num == nil {
			num = node
		} else {
			num = ast.NewMul(num, node)
		}
	}
	if num == nil {
		num = ast.NewNumberLiteral(big.NewRat(1, 1))
	}
	f := num
	if den != nil {
		f = ast.NewDiv(num, den)
	}
	kappa := tcDiv(f, tcMul(cloneExprAST(pAST), cloneExprAST(sqrtT)))
	return merged, kappa, true
}

// trigOddParityMergedFallbackOutcome is the post-failure route of integrateExprPipeline that integrates the
// merged-radical kappa candidates of the odd-parity chain ((sec(x)-cos(x))^(-k/2)); see oddParityPlanWith.
func trigOddParityMergedFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !containsTrigCall(parsed) {
		return nil, false
	}
	theta, uVar, cands, ok := oddParityPlanWith(parsed, variable, true)
	if !ok {
		return nil, false
	}
	// The kappa and shifted charts the pre-exact route left to this chain (oddParityEllipticOwned) keep
	// their acceptance rule there: elementary answers only.
	deferred := oddParitySquareRootsOnly(parsed) && oddParityEllipticOwned(parsed, variable)
	for _, cand := range cands {
		deferredChart := deferred && !cand.mergedRadicals && oddParityIsKappaOrShifted(cand)
		if !cand.mergedRadicals && !deferredChart {
			continue
		}
		answer, _, ok := oddParityIntegrateCandidate(parsed, theta, cand, uVar, variable, opts)
		if !ok || deferredChart && oddParityHasSpecialFunction(answer) {
			continue
		}
		ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
		if !ver.Certifies() && verifyRenderedAnswerNumeric(expr, answer, variable) != renderedMatch {
			continue
		}
		reason := "Odd-parity kappa chart with the image's square roots merged into one conic radical (kappa^2 = 1, " +
			"locally constant, Bronstein, Symbolic Integration I, Lemma 3.3.2); the answer was checked against the original integrand."
		if failed != nil {
			reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
		}
		var structured *StructuredTracer
		if opts != nil && opts.CollectTrace {
			structured = NewStructuredTracer(variable)
		}
		tracePushBoth(structured, user, "Post-Failure Merged-Radical Chart")
		traceAddStepBoth(structured, user, "Candidate", "Checked against the original integrand.", answer)
		appendServiceVerificationTrace(structured, ver)
		tracePopBoth(structured, user)
		if ver == nil || !ver.Certifies() {
			// Reached only after a certificate or a both-sign complex Match against the original integrand.
			ver = newVerified("both-sign complex numeric Match against the original integrand (verifyRenderedAnswerNumeric)")
		}
		result := &IntegrationOutcome{
			Expr:           expr,
			Variable:       variable,
			Status:         IntegrationStatusSuccess,
			Formatted:      answer,
			UsedHeuristics: true,
			Certificate: &IntegrationCertificate{
				Engine:       "service-postcore-substitution",
				Method:       "trig-odd-parity-merged-radicals",
				Verified:     ver.Certifies(),
				Verification: ver,
				Reason:       reason,
			},
			Trace: structuredTraceEntries(structured),
		}
		result.Semantics = classifyIntegrationOutcomeSemantics(result)
		result.Certificate.TraceEntries = len(result.Trace)
		return result, true
	}
	return nil, false
}
