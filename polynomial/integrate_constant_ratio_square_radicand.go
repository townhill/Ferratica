package polynomial

// Constant-ratio square radicands (Ferratica-mdz9k).
//
// RUBI 4.1.7 / 4.2.0 integrands such as (a*sin(x)^2)^(5/2), 1/(a-a*sin(x)^2)^(1/2) or
// cot(e+f*x)^2*sqrt(a-a*sin(e+f*x)^2) carry a radical whose radicand is a CONSTANT TIMES A
// SQUARE: P = kappa*Q^2 with kappa free of x. The radical is then a constant multiple of Q, and
// RUBI answers "radical times a cofactor" (-cot(x)*sqrt(a*sin(x)^2)). The generic pipeline
// declined these rows because it adjoins y = sqrt(P) as an algebraic generator of a degree-2
// extension whose minimal polynomial y^2 - kappa*Q^2 is reducible over the constant field's
// closure; the generator is not a new transcendental or a genuine curve, it is kappa^(1/2)*Q.
// The same constancy relates two radicals of the integrand whose radicands differ by a constant
// times a square (b*cos(theta) and cos(theta)), or whose product is one (sec(theta) and cos(theta)).
//
// THEOREM (base case). Let P = kappa*Q^2 with D(kappa) = 0 and Q != 0, and let y = P^(1/2)
// (principal). Then (y/Q)^2 = kappa, so y/Q is algebraic over the constant field. An element
// algebraic over the constants of a differential field is itself a constant (Bronstein, Symbolic
// Integration I, Lemma 3.3.2, in the section on constants of a differential field, 3.3);
// concretely D(y/Q) = 0 wherever Q != 0. The value of y/Q is +-sqrt(kappa) and can jump where P
// crosses the branch cut of the principal square root, which changes the constant but not the
// derivative (it is locally constant; Corless-Jeffrey, The Unwinding Number, SIGSAM Bulletin
// 30(2) 1996, pp.28-31, fix which branch a radical denotes and never alter the algebra). For an
// ODD integer k the principal power satisfies P^(k/2) = (P^(1/2))^k exactly (z^(k/2) = (z^(1/2))^k
// for every z, principal branches), so P^(k/2) = (y/Q)^k * Q^k with (y/Q)^k constant. Hence for
// an integrand
//
//	F = prod_i P_i^(k_i/2) * rest,   P_i = kappa_i * Q_i^2,   k_i odd (negative in a denominator),
//
// we have F = prod_i (y_i/Q_i)^(k_i) * [ prod_i Q_i^(k_i) * rest ] and
//
//	integral F dx = prod_i ( P_i^(k_i/2) / Q_i^(k_i) ) * G,   G = integral( prod_i Q_i^(k_i) * rest ) dx.
//
// Differentiating the right side, the constant prefactor passes through D and D(G) is the bracket,
// so the identity is a proof, not an ansatz. G is any antiderivative of the bracket.
//
// LEMMA (ratio and product of two radicals). Let y1 = P1^(1/2), y2 = P2^(1/2) (principal) and n an
// odd integer.
//   - RATIO: if P1 = kappa*P2*Q^2 with kappa free of x, then u = y1/(y2*Q) has u^2 = P1/(P2 Q^2) =
//     kappa, so u is algebraic over the constants and hence a constant (Lemma 3.3.2 again;
//     locally constant, +-sqrt(kappa)). With P1^(n/2) = y1^n and P2^(n/2) = y2^n,
//     P1^(n/2) = u^n * P2^(n/2) * Q^n. Writing lambda = u^n = P1^(n/2) / (P2^(n/2) Q^n), the
//     integrand F = P1^(n/2) R equals lambda * F' with F' = P2^(n/2) Q^n R, and
//     integral F = lambda * integral F'.
//   - PRODUCT: if P1*P2 = kappa*Q^2, then v = y1*y2/Q has v^2 = kappa, a constant, and
//     P1^(n/2) = v^n * Q^n * P2^(-n/2) with lambda = v^n = P1^(n/2) P2^(n/2) / Q^n: F = lambda * F',
//     F' = Q^n P2^(-n/2) R. The reciprocal pair P1 = sec(theta), P2 = cos(theta) (or csc, sin; or
//     any radicand b/cos(theta)) is the case P1*P2 = kappa with Q = 1; P2 need not occur in the
//     integrand (it is introduced), which turns sec^(k/2) into the cos^(-k/2) the half-angle and
//     odd-parity routes recognise.
//     Both statements hold for every odd n including negative n (a radical in a denominator), and
//     lambda is printed with the integrand's own radical spelling for P1 and the principal power
//     P2^(n/2). Each reduction removes one radical of the integrand (the pair of radicals with
//     equal base merge by z^a z^b = z^(a+b), valid for principal powers), so the loop terminates.
//
// RECOGNIZING P = kappa*Q^2 (exact; the route declines when unsure). Only radical factors are
// candidates: sqrt(P), or P^q with q a non-integer rational whose denominator is exactly 2.
// An integer power of P is an ordinary factor, and any other radical stays in `rest` unchanged.
// P (or P1/P2, P1*P2 for a pair) is split into multiplicative factors (collectMulFactors, with
// sec = cos^-1 and csc = sin^-1 rewritten exactly), the exponents of equal bases are added, and
//  1. Product form. A factor free of x goes to kappa; every x-dependent base must carry an EVEN
//     integer exponent e and then Q gets base^(e/2). Anything else is not a square (a bare sin(x)
//     or x has odd exponent).
//  2. Pythagorean form. An x-dependent base that is a sum S (with an odd exponent e) must be, after
//     replacing the single trig call T(theta), T in {sin, cos}, by a symbol t, a polynomial
//     c0 + c2*t^2 with x-free coefficients (no t^1 term and no other x-dependent factor), with
//     c0 + c2 = 0 and c0 != 0 CERTIFIED exactly over Q(symbols) by radicalStringIsZero. Then
//     S = c0*(1 - T^2) = c0*C(theta)^2 where C is the complementary function (sin <-> cos), so
//     S^e contributes C(theta)^e to Q. A sum whose zero test is not certified is not recognized.
//
// Where checked: the shape tests are syntactic on the parse tree; the only analytic hypothesis
// (c0 + c2 = 0) is decided by the exact Q(symbols) zero test; the inner antiderivative G is
// accepted as EXACT proof only through innerOutcomeEvidenceFor (a verified Success, or a pair
// certified by the field certificates), in which case *exactProof = true. If the inner answer
// printed a readable formula without that evidence, the assembled answer is returned only when
// verifyRenderedAnswerNumeric(integrand, answer) is renderedMatch, with *exactProof = false
// (numeric evidence is not a proof). Otherwise the route declines; a decline is "not handled",
// never a verdict about the integral.
//
// The route is wired into the integration dispatch by integration_special_candidates.go.

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// crsrMaxHalfIndex bounds |k| (the radical is P^(k/2)) and the integer exponents inside P, so the
// cofactor powers stay small.
const crsrMaxHalfIndex = 99

// crsrMaxSteps bounds the reduction loop. Every step removes a radical, so it terminates anyway.
const crsrMaxSteps = 8

// crsrElementaryCalls are the calls an inner answer of a pair or reciprocal reduction may contain.
var crsrElementaryCalls = []string{
	"sqrt", "log", "ln", "exp", "abs",
	"sin", "cos", "tan", "cot", "sec", "csc", "sinh", "cosh", "tanh", "coth", "sech", "csch",
	"atan", "arctan", "atanh", "arctanh", "asin", "arcsin", "acos", "arccos",
	"asinh", "arcsinh", "acosh", "arccosh",
}

// crsrQFactor is one factor base^exp of the square root Q of a recognized radicand
// (P = kappa*Q^2, Q = prod base^exp).
type crsrQFactor struct {
	base ast.Expr
	exp  int64
}

// crsrRad is a radical factor of the current integrand: f is the factor as spelled, inDen its
// placement, p the radicand, k the odd integer with f = p^(k/2), and keff = k (numerator) or -k
// (denominator), so that the factor contributes p^(keff/2) to the integrand.
type crsrRad struct {
	idx   int
	inDen bool
	f     ast.Expr
	p     ast.Expr
	k     int64
	keff  int64
}

// crsrState is the integrand under reduction, sign * prod(num) / prod(den), and the accumulated
// constant multiplier prod(ansNum) / prod(ansDen): the integral of the original integrand is the
// multiplier times the integral of the current one.
type crsrState struct {
	variable string
	sign     int
	num, den []ast.Expr
	ansNum   []ast.Expr
	ansDen   []ast.Expr
	merged   bool
	// halfAngle also recognizes the half-angle squares c0*(1 +- T(theta)) (crsrHalfAngleSquare).
	halfAngle bool
	// quotientSplit also splits a radical of a quotient, (A/B)^(k/2) -> A^(k/2)*B^(-k/2)
	// (quotientStep).
	quotientSplit bool
}

const (
	crsrModeRatio = iota
	crsrModeProduct
)

// tryIntegrateConstantRatioSquareRadicand is the route (a requestRoute): parent is the request it is
// a stage of, nil for none (see integrateConstantRatioSquareRadicand).
func tryIntegrateConstantRatioSquareRadicand(expr ast.Expr, variable string, exactProof *bool, parent *IntegrateOptions) (string, bool) {
	return integrateConstantRatioSquareRadicand(expr, variable, exactProof, false, false, parent)
}

// tryIntegrateHalfAngleSquareRadicand is the same route with the half-angle squares enabled
// (Ferratica-mdz9k): c0*(1 + cos t) = 2*c0*cos(t/2)^2, c0*(1 - cos t) = 2*c0*sin(t/2)^2,
// c0*(1 + sin t) = c0*(sin(t/2) + cos(t/2))^2 and c0*(1 - sin t) = c0*(cos(t/2) - sin(t/2))^2, all
// polynomial identities in sin(t/2), cos(t/2). It is wired AFTER the half-angle substitution and
// odd-parity routes, which give rational-in-T cofactors a cleaner answer; it is for cofactors those
// cannot take, such as x^k*sqrt(a + a*cos(x)) (RUBI 4.2.10).
//
// SCOPE: only integrands in which the variable also occurs OUTSIDE every circular-trig call (an x^k
// or (c+d*x)^k cofactor). A cofactor rational in the trig functions is better served by the exact
// core or the other routes: run on (a+a*sin(t))^(7/2)*(A+B*sin(t))/(c-c*sin(t))^(1/2) it replaced a
// verified answer by a tan(t/4) form with degree-20 polynomials (Ferratica-mdz9k).
func tryIntegrateHalfAngleSquareRadicand(expr ast.Expr, variable string, exactProof *bool, parent *IntegrateOptions) (string, bool) {
	if exactProof != nil {
		*exactProof = false
	}
	if !crsrVariableOutsideTrig(expr, variable) {
		return "", false
	}
	return integrateConstantRatioSquareRadicand(expr, variable, exactProof, true, false, parent)
}

// tryIntegrateTrigRadicalQuotientSplit is the route with one more reduction, wired LAST in the
// parametric trig block (Ferratica-mdz9k): a radical of a quotient (A/B)^(k/2), A and B both
// x-dependent, is (A^(1/2)*B^(-1/2))^k times lambda^k with lambda = (A/B)^(1/2)*B^(1/2)/A^(1/2).
// lambda^2 = 1, so lambda is algebraic over the constants and hence a constant (Bronstein, Symbolic
// Integration I, Lemma 3.3.2; locally constant on the domain), and the split integrand goes to the
// pipeline: sqrt((1-cos(x))/(a-cos(x))) becomes sqrt(1-cos(x))*(a-cos(x))^(-1/2), which the
// half-angle substitution route rationalizes.
func tryIntegrateTrigRadicalQuotientSplit(expr ast.Expr, variable string, exactProof *bool, parent *IntegrateOptions) (string, bool) {
	if exactProof != nil {
		*exactProof = false
	}
	if expr == nil || !containsTrigCall(expr) {
		return "", false
	}
	return integrateConstantRatioSquareRadicand(expr, variable, exactProof, false, true, parent)
}

// crsrVariableOutsideTrig reports whether the variable occurs somewhere other than inside the
// argument of a sin/cos/tan/cot/sec/csc call or of a hyperbolic one.
func crsrVariableOutsideTrig(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.Symbol:
		return n.Name == variable
	case *ast.UnaryExpr:
		return crsrVariableOutsideTrig(n.Expr, variable)
	case *ast.BinaryExpr:
		return crsrVariableOutsideTrig(n.Left, variable) || crsrVariableOutsideTrig(n.Right, variable)
	case *ast.CallExpr:
		if n.Callee != nil {
			switch strings.ToLower(n.Callee.Name) {
			case "sin", "cos", "tan", "cot", "sec", "csc", "sinh", "cosh", "tanh", "coth", "sech", "csch":
				return false
			}
		}
		for _, a := range n.Args {
			if crsrVariableOutsideTrig(a, variable) {
				return true
			}
		}
	}
	return false
}

// crsrReduce runs the reduction loop of the file comment on expr. It returns the final state (whose
// ansNum/ansDen is the locally constant multiplier), the reduced integrand, and how many quotient
// splits were made; ok is false when no radical was reduced. The integral of expr is the multiplier
// times the integral of the reduced integrand.
func crsrReduce(expr ast.Expr, variable string, halfAngle, quotientSplit bool) (st *crsrState, inner ast.Expr, quotientSteps int, ok bool) {
	if expr == nil || variable == "" {
		return nil, nil, 0, false
	}
	root := cloneExprAST(expr)
	nums, dens, sign := collectMulFactors(root)
	st = &crsrState{
		variable:      variable,
		sign:          sign,
		num:           append([]ast.Expr(nil), nums...),
		den:           append([]ast.Expr(nil), dens...),
		halfAngle:     halfAngle,
		quotientSplit: quotientSplit,
	}
	steps := 0
	for iter := 0; iter < crsrMaxSteps; iter++ {
		if st.baseStep() {
			steps++
			continue
		}
		if st.quotientSplit && st.quotientStep() {
			steps++
			quotientSteps++
			st.merged = true
			continue
		}
		if st.pairStep() {
			steps++
			st.merged = true
			continue
		}
		break
	}
	if steps == 0 {
		return nil, nil, 0, false
	}
	if st.merged {
		st.num, st.den = crsrMergePowers(st.num, st.den, variable)
	}
	innerNum := st.num
	if st.sign < 0 {
		innerNum = append([]ast.Expr{ast.NewNumberLiteral(big.NewRat(-1, 1))}, innerNum...)
	}
	return st, crsrAssembleQuotient(innerNum, st.den), quotientSteps, true
}

// integrateConstantRatioSquareRadicand integrates Q^k times the cofactor as an inner request and
// scales by the locally constant ratio. The inner request is a stage of parent
// (inheritRequestLimits): it shares the parent's deadline, work budget and algebraic-core memo, so
// the image is not integrated again by the routes that run after this one (Ferratica-yb5nk).
// A nil parent runs it as a fresh request.
func integrateConstantRatioSquareRadicand(expr ast.Expr, variable string, exactProof *bool, halfAngle, quotientSplit bool, parent *IntegrateOptions) (string, bool) {
	if exactProof != nil {
		*exactProof = false
	}
	st, innerExpr, quotientSteps, ok := crsrReduce(expr, variable, halfAngle, quotientSplit)
	if !ok {
		return "", false
	}
	if quotientSplit && quotientSteps == 0 {
		// No quotient was split, and quotientStep changes nothing when it declines, so this reduction
		// is step for step the one tryIntegrateConstantRatioSquareRadicand made on the same integrand
		// earlier in the same substitution block (integration_special_candidates.go). Its inner
		// request and its verdict are the same too, so running it again only repeats work: on
		// sec(x)^(7/2)/(1+i*tan(x))^4 that repeat cost a second full inner request
		// (Ferratica-cgdwb).
		return "", false
	}
	innerText := strings.TrimSpace(formatExpr(innerExpr))
	integrandText := strings.TrimSpace(formatExpr(expr))
	if innerText == "" || innerText == integrandText {
		return "", false
	}

	params := collectFreeParams(expr, variable)
	outcome, err := integrateInnerOutcomeWith(innerText, variable, params, inheritRequestLimits(parent))
	if err != nil || outcome == nil {
		return "", false
	}
	formatted := strings.TrimSpace(outcome.Formatted)
	if formatted == "" || isNonElementaryOutputString(formatted) || strings.Contains(strings.ToLower(formatted), "non-elementary") {
		reportInnerEvidenceDecline("constant-ratio-square-radicand", "inner integration produced no formula", innerText)
		return "", false
	}
	innerAnti, perr := parseStandaloneExpr(formatted)
	opaqueRootSum := false
	if perr != nil || innerAnti == nil {
		// A root-sum inner answer (Σ_{z: P(z)=0} c(z)*log(v(x,z)), which parser.Parse cannot read) is
		// carried as opaque TEXT, exactly as the odd-parity charts carry theirs: the constant prefactor
		// multiplies the text, and the rendered root-sum verifier (verifyRenderedAnswerNumeric,
		// rootsum_rendered_verify.go) evaluates the product. Without this the route declined on
		// exp(c*(a+b*x))*sqrt(coth(a*c+b*c*x)^2), whose inner answer prints the residues +-1/(b*c) as a
		// root sum, and the exact core's answer, which drops the sign sqrt(coth^2)/coth, shipped
		// (RUBI batch 16, 6.4.2 rows 196-198 DIFFER).
		if !strings.Contains(formatted, "Σ") {
			reportInnerEvidenceDecline("constant-ratio-square-radicand", "inner formula is not readable", innerText)
			return "", false
		}
		innerAnti = &ast.Symbol{Name: "(" + formatted + ")"}
		opaqueRootSum = true
	}
	// A pair or reciprocal reduction transports ELEMENTARY inner answers only: a special-function
	// antiderivative of the reduced radical (Hypergeometric2F1 for cos^(-1/2), an elliptic integral)
	// is a correct answer for it, but the post-core routes own that, as for the half-angle route.
	// An opaque root sum is a log part, elementary by construction; its text is checked for the
	// special-function names the parsed check would have caught.
	if st.merged && (opaqueRootSum && crsrTextHasSpecialFunction(formatted) || !opaqueRootSum && !astCallsWithin(innerAnti, crsrElementaryCalls...)) {
		reportInnerEvidenceDecline("constant-ratio-square-radicand", "inner answer is not elementary", innerText)
		return "", false
	}
	exact, why := innerOutcomeEvidenceFor(innerText, variable, outcome)

	answerExpr := ast.NewMul(crsrAssembleQuotient(st.ansNum, st.ansDen), innerAnti)
	answer := strings.TrimSpace(formatExpr(answerExpr))
	if answer == "" {
		return "", false
	}
	if exact {
		if exactProof != nil {
			*exactProof = true
		}
		return answer, true
	}
	if verifyRenderedAnswerNumeric(integrandText, answer, variable) == renderedMatch {
		return answer, true
	}
	reportInnerEvidenceDecline("constant-ratio-square-radicand", why, innerText)
	return "", false
}

// baseStep replaces every radical whose radicand is kappa*Q^2 by its cofactor Q^k (the base case of
// the theorem above) and reports whether any was found.
func (st *crsrState) baseStep() bool {
	var restNum, restDen []ast.Expr
	var recognized []crsrRad
	var recognizedQ, recognizedRest [][]crsrQFactor
	classify := func(f ast.Expr, inDen bool, out *[]ast.Expr) {
		if base, k, ok := crsrRadicalFactor(f); ok && containsVariable(base, st.variable) {
			var rest []crsrQFactor
			q, isSquare := crsrSquareRootCofactor(base, st.variable)
			if !isSquare && st.halfAngle {
				if hq, ok := crsrHalfAngleSquare(base, st.variable); ok {
					q, isSquare = []crsrQFactor{{base: hq, exp: 1}}, true
				}
			}
			if !isSquare {
				// P = kappa*Q^2*R with Q nontrivial: the square part is extracted (the lemma on
				// partial squares above), the squarefree rest R stays under the radical.
				q, rest, isSquare = crsrSquareRootSplit(base, st.variable)
			}
			if isSquare {
				keff := k
				if inDen {
					keff = -k
				}
				recognized = append(recognized, crsrRad{inDen: inDen, f: f, p: base, k: k, keff: keff})
				recognizedQ = append(recognizedQ, q)
				recognizedRest = append(recognizedRest, rest)
				return
			}
		}
		*out = append(*out, f)
	}
	for _, f := range st.num {
		classify(f, false, &restNum)
	}
	for _, f := range st.den {
		classify(f, true, &restDen)
	}
	if len(recognized) == 0 {
		return false
	}
	for i, r := range recognized {
		st.addFactor(&st.ansNum, &st.ansDen, r.f, r.inDen)
		st.applyQ(&restNum, &restDen, recognizedQ[i], r.keff)
		st.applyRest(&restNum, &restDen, recognizedRest[i], r.keff)
	}
	st.num, st.den = restNum, restDen
	return true
}

// applyRest puts R^(n/2) = prod base^(exp*n/2) into the new integrand and R^(-n/2) into the multiplier,
// for the squarefree rest R of a partial square P = kappa*Q^2*R (n odd, so each power is a half-integer
// unless exp is even).
func (st *crsrState) applyRest(newNum, newDen *[]ast.Expr, rest []crsrQFactor, n int64) {
	for _, rf := range rest {
		e := rf.exp * n // the exponent of base is e/2
		if e == 0 {
			continue
		}
		m := e
		if m < 0 {
			m = -m
		}
		factor := crsrRatPower(rf.base, big.NewRat(m, 2))
		if e > 0 {
			*newNum = append(*newNum, factor)
			st.ansDen = append(st.ansDen, cloneExprAST(factor))
		} else {
			*newDen = append(*newDen, factor)
			st.ansNum = append(st.ansNum, cloneExprAST(factor))
		}
	}
}

// pairStep applies one ratio, product or reciprocal reduction (the lemma above) to the integrand
// and reports whether it did. Equal bases are merged first; the merge is adopted only when a
// reduction is found, so integrands the base case alone settles are not rewritten.
func (st *crsrState) pairStep() bool {
	num, den := crsrMergePowers(st.num, st.den, st.variable)
	rads := crsrScanRadicals(num, den, st.variable)
	for a := 0; a < len(rads); a++ {
		for b := a + 1; b < len(rads); b++ {
			elim, keep := a, b
			ta, tb := len(formatExpr(rads[a].p)), len(formatExpr(rads[b].p))
			if tb > ta || (tb == ta && b > a) {
				elim, keep = b, a
			}
			if q, mode, ok := crsrPairRelation(rads[elim].p, rads[keep].p, st.variable); ok {
				st.applyPair(num, den, rads[elim], rads[keep].p, mode, q)
				return true
			}
		}
	}
	for _, r := range rads {
		if partner, ok := crsrReciprocalPartner(r.p, st.variable); ok {
			st.applyPair(num, den, r, partner, crsrModeProduct, nil)
			return true
		}
	}
	return false
}

// applyPair eliminates the radical r = P1^(n/2) (n = r.keff) in favour of p2 = P2:
// RATIO     F' = P2^(n/2) Q^n R,     lambda = P1^(n/2) / (P2^(n/2) Q^n);
// PRODUCT   F' = P2^(-n/2) Q^n R,    lambda = P1^(n/2) P2^(n/2) / Q^n.
func (st *crsrState) applyPair(num, den []ast.Expr, r crsrRad, p2 ast.Expr, mode int, q []crsrQFactor) {
	var newNum, newDen []ast.Expr
	for i, f := range num {
		if !r.inDen && i == r.idx {
			continue
		}
		newNum = append(newNum, f)
	}
	for i, f := range den {
		if r.inDen && i == r.idx {
			continue
		}
		newDen = append(newDen, f)
	}
	st.addFactor(&st.ansNum, &st.ansDen, r.f, r.inDen)

	n := r.keff
	half, halfInNum := crsrHalfPower(p2, n)
	switch mode {
	case crsrModeRatio:
		// F' carries P2^(n/2); lambda divides by it.
		st.addFactor(&newNum, &newDen, half, !halfInNum)
		st.addFactor(&st.ansNum, &st.ansDen, cloneExprAST(half), halfInNum)
	default:
		// lambda multiplies by P2^(n/2); F' carries P2^(-n/2).
		st.addFactor(&st.ansNum, &st.ansDen, half, !halfInNum)
		inv, invInNum := crsrHalfPower(p2, -n)
		st.addFactor(&newNum, &newDen, inv, !invInNum)
	}
	st.applyQ(&newNum, &newDen, q, n)
	st.num, st.den = newNum, newDen
}

// addFactor appends f to the denominator list when inDen, else to the numerator list.
func (st *crsrState) addFactor(numList, denList *[]ast.Expr, f ast.Expr, inDen bool) {
	if inDen {
		*denList = append(*denList, cloneExprAST(f))
	} else {
		*numList = append(*numList, cloneExprAST(f))
	}
}

// applyQ puts Q^n into the new integrand and Q^(-n) into the multiplier, for Q = prod base^m.
func (st *crsrState) applyQ(newNum, newDen *[]ast.Expr, q []crsrQFactor, n int64) {
	for _, qf := range q {
		e := qf.exp * n
		switch {
		case e > 0:
			*newNum = append(*newNum, crsrIntPower(qf.base, e))
			st.ansDen = append(st.ansDen, crsrIntPower(qf.base, e))
		case e < 0:
			*newDen = append(*newDen, crsrIntPower(qf.base, -e))
			st.ansNum = append(st.ansNum, crsrIntPower(qf.base, -e))
		}
	}
}

// crsrHalfPower returns P^(n/2) for an odd integer n as a factor and whether it belongs in a
// numerator: n > 0 gives P^(n/2) in the numerator, n < 0 gives P^(|n|/2) in the denominator.
func crsrHalfPower(p ast.Expr, n int64) (ast.Expr, bool) {
	m := n
	if m < 0 {
		m = -m
	}
	return crsrRatPower(p, big.NewRat(m, 2)), n > 0
}

// crsrRatPower returns base^r for a positive rational r (sqrt(base) for 1/2, base for 1).
func crsrRatPower(base ast.Expr, r *big.Rat) ast.Expr {
	b := cloneExprAST(base)
	switch {
	case r.IsInt() && r.Num().IsInt64():
		return crsrIntPower(b, r.Num().Int64())
	case r.Cmp(big.NewRat(1, 2)) == 0:
		return ast.NewCall("sqrt", b)
	}
	return ast.NewPower(b, ast.NewDiv(
		ast.NewNumberLiteral(new(big.Rat).SetInt(r.Num())),
		ast.NewNumberLiteral(new(big.Rat).SetInt(r.Denom()))))
}

// crsrScanRadicals lists the radical factors (with x-dependent radicand) of the integrand lists;
// idx is the position within num or den.
func crsrScanRadicals(num, den []ast.Expr, variable string) []crsrRad {
	var out []crsrRad
	scan := func(list []ast.Expr, inDen bool) {
		for i, f := range list {
			base, k, ok := crsrRadicalFactor(f)
			if !ok || !containsVariable(base, variable) {
				continue
			}
			keff := k
			if inDen {
				keff = -k
			}
			out = append(out, crsrRad{idx: i, inDen: inDen, f: f, p: base, k: k, keff: keff})
		}
	}
	scan(num, false)
	scan(den, true)
	return out
}

// crsrRadicalFactor recognizes sqrt(P) and P^q with q a non-integer rational of denominator
// exactly 2, returning P and the odd integer k = 2q.
func crsrRadicalFactor(f ast.Expr) (ast.Expr, int64, bool) {
	switch e := f.(type) {
	case *ast.CallExpr:
		if e.Callee != nil && strings.EqualFold(e.Callee.Name, "sqrt") && len(e.Args) == 1 {
			return e.Args[0], 1, true
		}
	case *ast.BinaryExpr:
		if e.Op != ast.BinaryPow {
			return nil, 0, false
		}
		r, ok := extractNumericConstant(e.Right)
		if !ok || r.IsInt() || r.Denom().Cmp(big.NewInt(2)) != 0 || !r.Num().IsInt64() {
			return nil, 0, false
		}
		k := r.Num().Int64()
		if k > crsrMaxHalfIndex || k < -crsrMaxHalfIndex {
			return nil, 0, false
		}
		return e.Left, k, true
	}
	return nil, 0, false
}

// crsrFactorMap is a product of x-dependent bases with integer exponents, keyed by the printed
// base; x-free factors (the constant kappa) are not recorded.
type crsrFactorMap struct {
	order []string
	base  map[string]ast.Expr
	exp   map[string]int64
}

func newCrsrFactorMap() *crsrFactorMap {
	return &crsrFactorMap{base: map[string]ast.Expr{}, exp: map[string]int64{}}
}

// collect adds mult * (factors of p) to the map. It reports false for a factor it cannot treat
// exactly (a base free of x with x in its exponent, a huge exponent, or a literal zero factor).
func (m *crsrFactorMap) collect(p ast.Expr, variable string, mult int64) bool {
	nums, dens, _ := collectMulFactors(p)
	add := func(f ast.Expr, inDen bool) bool {
		if !containsVariable(f, variable) {
			if c, ok := extractNumericConstant(f); ok && c.Sign() == 0 {
				return false // kappa = 0
			}
			return true // part of kappa
		}
		base, e := f, int64(1)
		if bin, ok := f.(*ast.BinaryExpr); ok && bin.Op == ast.BinaryPow {
			if r, okR := extractNumericConstant(bin.Right); okR && r.IsInt() && r.Num().IsInt64() {
				base, e = bin.Left, r.Num().Int64()
			}
		}
		if !containsVariable(base, variable) {
			return false // x only in the exponent: not a polynomial-type power
		}
		if e > crsrMaxHalfIndex || e < -crsrMaxHalfIndex {
			return false
		}
		if inDen {
			e = -e
		}
		// sec = cos^-1 and csc = sin^-1, exactly.
		if call, ok := base.(*ast.CallExpr); ok && call.Callee != nil && len(call.Args) == 1 {
			switch strings.ToLower(call.Callee.Name) {
			case "sec":
				base, e = ast.NewCall("cos", cloneExprAST(call.Args[0])), -e
			case "csc":
				base, e = ast.NewCall("sin", cloneExprAST(call.Args[0])), -e
			}
			// A hyperbolic function of k*log(U) is a rational function of U^k, exactly
			// (crsrHyperbolicOfLogRational); its factors are collected in turn.
			if rational, ok := crsrHyperbolicOfLogRational(call, variable); ok {
				return m.collect(rational, variable, mult*e)
			}
		}
		key := strings.TrimSpace(formatExpr(base))
		if _, seen := m.exp[key]; !seen {
			m.order = append(m.order, key)
			m.base[key] = cloneExprAST(base)
		}
		m.exp[key] += mult * e
		return true
	}
	for _, f := range nums {
		if !add(f, false) {
			return false
		}
	}
	for _, f := range dens {
		if !add(f, true) {
			return false
		}
	}
	return true
}

// squareRoot classifies the product as kappa*Q^2 and returns Q, or false when it is not provably
// such a product. An empty Q (the product is a constant) is returned only when allowEmpty.
func (m *crsrFactorMap) squareRoot(variable string, allowEmpty bool) ([]crsrQFactor, bool) {
	var q []crsrQFactor
	for _, key := range m.order {
		e := m.exp[key]
		if e == 0 {
			continue
		}
		if e > crsrMaxHalfIndex || e < -crsrMaxHalfIndex {
			return nil, false
		}
		base := m.base[key]
		if e%2 == 0 {
			q = append(q, crsrQFactor{base: cloneExprAST(base), exp: e / 2})
			continue
		}
		c, ok := crsrPythagoreanComplement(base, variable)
		if !ok {
			return nil, false
		}
		q = append(q, crsrQFactor{base: c, exp: e})
	}
	if len(q) == 0 && !allowEmpty {
		return nil, false
	}
	return q, true
}

// crsrSquareRootCofactor recognizes P = kappa*Q^2 (kappa free of x) and returns Q as a list of
// base^exp factors. It declines (false) when P is not provably such a product.
func crsrSquareRootCofactor(p ast.Expr, variable string) ([]crsrQFactor, bool) {
	m := newCrsrFactorMap()
	if !m.collect(p, variable, 1) {
		return nil, false
	}
	return m.squareRoot(variable, false)
}

// crsrPairRelation decides whether P1 = kappa*P2*Q^2 (ratio) or P1*P2 = kappa*Q^2 (product) with
// kappa free of x, returning Q (possibly empty) and the mode.
func crsrPairRelation(p1, p2 ast.Expr, variable string) ([]crsrQFactor, int, bool) {
	ratio := newCrsrFactorMap()
	if ratio.collect(p1, variable, 1) && ratio.collect(p2, variable, -1) {
		if q, ok := ratio.squareRoot(variable, true); ok {
			return q, crsrModeRatio, true
		}
	}
	product := newCrsrFactorMap()
	if product.collect(p1, variable, 1) && product.collect(p2, variable, 1) {
		if q, ok := product.squareRoot(variable, true); ok {
			return q, crsrModeProduct, true
		}
	}
	return nil, 0, false
}

// crsrReciprocalPartner recognizes a radicand kappa/T(theta) with T in {sin, cos} (written sec, csc,
// 1/cos, 1/sin, possibly times x-free factors) and returns T(theta): the partner P2 with
// P1*P2 = kappa and Q = 1.
func crsrReciprocalPartner(p1 ast.Expr, variable string) (ast.Expr, bool) {
	m := newCrsrFactorMap()
	if !m.collect(p1, variable, 1) {
		return nil, false
	}
	var key string
	for _, k := range m.order {
		if m.exp[k] == 0 {
			continue
		}
		if key != "" {
			return nil, false
		}
		key = k
	}
	if key == "" || m.exp[key] != -1 {
		return nil, false
	}
	call, ok := m.base[key].(*ast.CallExpr)
	if !ok || call.Callee == nil || len(call.Args) != 1 || !containsVariable(call.Args[0], variable) {
		return nil, false
	}
	name := strings.ToLower(call.Callee.Name)
	if name != "sin" && name != "cos" {
		return nil, false
	}
	return cloneExprAST(call), true
}

// crsrMergePowers combines factors with equal x-dependent base: base^a * base^b = base^(a+b)
// (principal powers; a sqrt is the exponent 1/2, a denominator factor negates). Factors free of x
// are kept as they are. A total exponent of 0 drops the base.
func crsrMergePowers(num, den []ast.Expr, variable string) ([]ast.Expr, []ast.Expr) {
	type group struct {
		base ast.Expr
		r    *big.Rat
	}
	var order []string
	groups := map[string]*group{}
	var freeNum, freeDen []ast.Expr
	add := func(f ast.Expr, inDen bool) {
		if !containsVariable(f, variable) {
			if inDen {
				freeDen = append(freeDen, f)
			} else {
				freeNum = append(freeNum, f)
			}
			return
		}
		base, r := f, big.NewRat(1, 1)
		switch e := f.(type) {
		case *ast.CallExpr:
			if e.Callee != nil && strings.EqualFold(e.Callee.Name, "sqrt") && len(e.Args) == 1 && containsVariable(e.Args[0], variable) {
				base, r = e.Args[0], big.NewRat(1, 2)
			}
		case *ast.BinaryExpr:
			if e.Op == ast.BinaryPow && containsVariable(e.Left, variable) {
				if c, ok := extractNumericConstant(e.Right); ok {
					base, r = e.Left, c
				}
			}
		}
		if inDen {
			r = new(big.Rat).Neg(r)
		}
		key := strings.TrimSpace(formatExpr(base))
		g, ok := groups[key]
		if !ok {
			g = &group{base: base, r: new(big.Rat)}
			groups[key] = g
			order = append(order, key)
		}
		g.r = new(big.Rat).Add(g.r, r)
	}
	for _, f := range num {
		add(f, false)
	}
	for _, f := range den {
		add(f, true)
	}
	outNum := append([]ast.Expr(nil), freeNum...)
	outDen := append([]ast.Expr(nil), freeDen...)
	for _, key := range order {
		g := groups[key]
		switch g.r.Sign() {
		case 1:
			outNum = append(outNum, crsrRatPower(g.base, g.r))
		case -1:
			outDen = append(outDen, crsrRatPower(g.base, new(big.Rat).Neg(g.r)))
		}
	}
	return outNum, outDen
}

// crsrPythagoreanComplement recognizes a sum c0 + c2*T(theta)^2, T a circular or hyperbolic function,
// c0 and c2 free of x and c0 != 0, whose Pythagorean identity makes it a constant times the square of
// the complementary function C(theta), and returns C(theta):
//
//	c0 + c2 = 0 (exactly):  c0*(1 - sin^2) = c0*cos^2,  c0*(1 - cos^2) = c0*sin^2,
//	                        c0*(1 - cosh^2) = -c0*sinh^2,  c0*(1 - tanh^2) = c0*sech^2,
//	                        c0*(1 - sech^2) = c0*tanh^2,  c0*(1 - coth^2) = -c0*csch^2;
//	c0 - c2 = 0 (exactly):  c0*(1 + sinh^2) = c0*cosh^2,  c0*(1 + csch^2) = c0*coth^2.
//
// The constant (c0 or -c0) is part of kappa (RUBI 6.1.7 / 6.5.3 / 6.6.3 rows (1+sinh(x)^2)^(3/2),
// (1-sech(x)^2)^(3/2), (1+csch(x)^2)^(3/2), batch 16).
func crsrPythagoreanComplement(sum ast.Expr, variable string) (ast.Expr, bool) {
	terms := additiveTermsWithSigns(sum)
	if len(terms) < 2 || len(terms) > 8 {
		return nil, false
	}
	var trigName, thetaText string
	var theta ast.Expr
	coeffs := map[int64][]string{}
	for _, term := range terms {
		nums, dens, sgn := collectMulFactors(term)
		var cn, cd []ast.Expr
		var deg int64
		for _, f := range dens {
			if containsVariable(f, variable) {
				return nil, false
			}
			cd = append(cd, f)
		}
		for _, f := range nums {
			if !containsVariable(f, variable) {
				cn = append(cn, f)
				continue
			}
			base, n := f, int64(1)
			if bin, ok := f.(*ast.BinaryExpr); ok && bin.Op == ast.BinaryPow {
				r, okR := extractNumericConstant(bin.Right)
				if !okR || !r.IsInt() || r.Sign() <= 0 || !r.Num().IsInt64() || r.Num().Int64() > 8 {
					return nil, false
				}
				base, n = bin.Left, r.Num().Int64()
			}
			call, ok := base.(*ast.CallExpr)
			if !ok || call.Callee == nil || len(call.Args) != 1 || !containsVariable(call.Args[0], variable) {
				return nil, false
			}
			name := strings.ToLower(call.Callee.Name)
			if _, known := crsrPythagoreanComplements[name]; !known {
				return nil, false
			}
			text := strings.TrimSpace(formatExpr(call.Args[0]))
			if trigName == "" {
				trigName, thetaText, theta = name, text, call.Args[0]
			} else if name != trigName || text != thetaText {
				return nil, false
			}
			deg += n
		}
		var coef ast.Expr = multiplyExprs(cn)
		if len(cd) > 0 {
			coef = ast.NewDiv(coef, multiplyExprs(cd))
		}
		s := "(" + strings.TrimSpace(formatExpr(coef)) + ")"
		if sgn < 0 {
			s = "(-1)*" + s
		}
		coeffs[deg] = append(coeffs[deg], s)
	}
	if trigName == "" || len(coeffs) != 2 || len(coeffs[0]) == 0 || len(coeffs[2]) == 0 {
		return nil, false
	}
	c0 := "(" + strings.Join(coeffs[0], "+") + ")"
	c2 := "(" + strings.Join(coeffs[2], "+") + ")"
	pair := crsrPythagoreanComplements[trigName]
	relation := c0 + "+" + c2
	if pair.sameSign {
		relation = c0 + "-" + c2
	}
	if !radicalStringIsZero(relation) || radicalStringIsZero(c0) {
		return nil, false
	}
	return ast.NewCall(pair.complement, cloneExprAST(theta)), true
}

// crsrIntPower returns base^n for a positive integer n (base itself when n == 1).
func crsrIntPower(base ast.Expr, n int64) ast.Expr {
	b := cloneExprAST(base)
	if n == 1 {
		return b
	}
	return ast.NewPower(b, ast.NewNumberLiteral(big.NewRat(n, 1)))
}

// crsrAssembleQuotient builds (prod num) / (prod den); an empty numerator is 1.
func crsrAssembleQuotient(num, den []ast.Expr) ast.Expr {
	n := multiplyExprs(num)
	if len(den) == 0 {
		return n
	}
	return ast.NewDiv(n, multiplyExprs(den))
}

// crsrHalfAngleSquare recognizes P = c0 + c1*T(theta), T in {sin, cos, cosh}, c0 and c1 free of x with
// c1 = +-c0 (decided exactly) and c0 != 0, and returns Q with P = kappa*Q^2:
//
//	c0*(1 + cos theta) = 2*c0*cos(theta/2)^2        Q = cos(theta/2)
//	c0*(1 - cos theta) = 2*c0*sin(theta/2)^2        Q = sin(theta/2)
//	c0*(1 + sin theta) = c0*(sin(theta/2) + cos(theta/2))^2
//	c0*(1 - sin theta) = c0*(cos(theta/2) - sin(theta/2))^2
//	c0*(1 + cosh theta) = 2*c0*cosh(theta/2)^2      Q = cosh(theta/2)
//	c0*(1 - cosh theta) = -2*c0*sinh(theta/2)^2     Q = sinh(theta/2)
//
// (the double-angle formulas cos theta = cos^2 - sin^2, sin theta = 2 sin cos of theta/2, with
// sin^2 + cos^2 = 1; identities of values, so the radicand's principal radical is unchanged).
func crsrHalfAngleSquare(p ast.Expr, variable string) (ast.Expr, bool) {
	trigName, theta, _, plus, ok := crsrUnitLinearTrig(p, variable)
	if !ok {
		return nil, false
	}

	half := ast.NewMul(ast.NewNumberLiteral(big.NewRat(1, 2)), cloneExprAST(theta))
	if trigName == "cosh" {
		// c0*(1 + cosh theta) = 2*c0*cosh(theta/2)^2 and c0*(1 - cosh theta) = -2*c0*sinh(theta/2)^2
		// (cosh theta = cosh^2 + sinh^2 = 1 + 2*sinh^2 = 2*cosh^2 - 1 of theta/2), identities of values;
		// the constant -2*c0 of the second form is part of kappa (RUBI 6.2.1:
		// sqrt(a+a*cosh(c+d*x))/x^k, batch 16).
		if plus {
			return ast.NewCall("cosh", cloneExprAST(half)), true
		}
		return ast.NewCall("sinh", cloneExprAST(half)), true
	}
	s := ast.NewCall("sin", cloneExprAST(half))
	c := ast.NewCall("cos", cloneExprAST(half))
	switch {
	case trigName == "cos" && plus:
		return c, true
	case trigName == "cos":
		return s, true
	case trigName == "sin" && plus:
		return ast.NewAdd(s, c), true
	default:
		return ast.NewSub(c, s), true
	}
}

// crsrUnitLinearTrig recognizes P = c0 + c1*T(theta), T in {sin, cos, cosh}, c0 and c1 free of x, c0 != 0 and
// c1 = +-c0, both decided exactly over Q(symbols) by radicalStringIsZero. It returns T, theta, the text of c0 and
// plus = (c1 = c0). An undecided zero test is a decline.
func crsrUnitLinearTrig(p ast.Expr, variable string) (trigName string, theta ast.Expr, k0 string, plus bool, ok bool) {
	terms := additiveTermsWithSigns(p)
	if len(terms) < 2 || len(terms) > 8 {
		return "", nil, "", false, false
	}
	var thetaText string
	var c0, c1 []string
	for _, term := range terms {
		nums, dens, sgn := collectMulFactors(term)
		var cn, cd []ast.Expr
		deg := 0
		for _, f := range dens {
			if containsVariable(f, variable) {
				return "", nil, "", false, false
			}
			cd = append(cd, f)
		}
		for _, f := range nums {
			if !containsVariable(f, variable) {
				cn = append(cn, f)
				continue
			}
			call, ok := f.(*ast.CallExpr)
			if !ok || call.Callee == nil || len(call.Args) != 1 || !containsVariable(call.Args[0], variable) {
				return "", nil, "", false, false
			}
			name := strings.ToLower(call.Callee.Name)
			if name != "sin" && name != "cos" && name != "cosh" {
				return "", nil, "", false, false
			}
			text := strings.TrimSpace(formatExpr(call.Args[0]))
			if trigName == "" {
				trigName, thetaText, theta = name, text, call.Args[0]
			} else if name != trigName || text != thetaText {
				return "", nil, "", false, false
			}
			deg++
		}
		if deg > 1 {
			return "", nil, "", false, false
		}
		var coef ast.Expr = multiplyExprs(cn)
		if len(cd) > 0 {
			coef = ast.NewDiv(coef, multiplyExprs(cd))
		}
		s := "(" + strings.TrimSpace(formatExpr(coef)) + ")"
		if sgn < 0 {
			s = "(-1)*" + s
		}
		if deg == 0 {
			c0 = append(c0, s)
		} else {
			c1 = append(c1, s)
		}
	}
	if trigName == "" || len(c0) == 0 || len(c1) == 0 {
		return "", nil, "", false, false
	}
	k0 = "(" + strings.Join(c0, "+") + ")"
	k1 := "(" + strings.Join(c1, "+") + ")"
	if radicalStringIsZero(k0) {
		return "", nil, "", false, false
	}
	plus = radicalStringIsZero(k1 + "-" + k0)
	minus := !plus && radicalStringIsZero(k1+"+"+k0)
	if !plus && !minus {
		return "", nil, "", false, false
	}
	return trigName, theta, k0, plus, true
}

// quotientStep splits the first radical factor whose radicand is a quotient A/B of two x-dependent
// expressions: P^(k/2) -> A^(k/2) * B^(-k/2), with the constant lambda^k = (P^(1/2)*B^(1/2)/A^(1/2))^k
// moved to the answer multiplier (see tryIntegrateTrigRadicalQuotientSplit).
func (st *crsrState) quotientStep() bool {
	split := func(list []ast.Expr, inDen bool) ([]ast.Expr, bool) {
		for i, f := range list {
			base, k, ok := crsrRadicalFactor(f)
			if !ok {
				continue
			}
			div, isDiv := base.(*ast.BinaryExpr)
			if !isDiv || div.Op != ast.BinaryDiv {
				// A sum with sech/csch terms (a + b*sech(theta)) is the quotient (a*cosh(theta) + b)/cosh(theta)
				// as values (crsrSumToQuotient); RUBI 6.5.3 sqrt(3+3*sech(x)), batch 16.
				if quotient, ok := crsrSumToQuotient(base, st.variable); ok {
					div, isDiv = quotient, true
				}
			}
			if !isDiv || div.Op != ast.BinaryDiv || !containsVariable(div.Left, st.variable) || !containsVariable(div.Right, st.variable) {
				continue
			}
			// The split helps only when one factor is a constant times a half-angle square (1 +- cos t =
			// 2 cos(t/2)^2 / 2 sin(t/2)^2, 1 +- sin t, cosh t +- 1): the remaining radical is then of genus 0
			// for the half-angle routes. ((a cos t + b)/cos t)^(k/2) with b != +-a stays genus 1, and the inner
			// request of the split form spent minutes in the exact core of a parametric elliptic curve before
			// declining (RUBI batch 24, cos(c+d*x)/(a+b*sec(c+d*x))^(5/2)); the elliptic routes take it.
			_, leftSquare := crsrHalfAngleSquare(div.Left, st.variable)
			_, rightSquare := crsrHalfAngleSquare(div.Right, st.variable)
			if !leftSquare && !rightSquare {
				continue
			}
			a, b := cloneExprAST(div.Left), cloneExprAST(div.Right)
			half := func(e ast.Expr, n int64) ast.Expr {
				return ast.NewPower(e, ast.NewNumberLiteral(big.NewRat(n, 2)))
			}
			// lambda = sqrt(P)*sqrt(B)/sqrt(A), spelled with the integrand's own radicand.
			lambda := ast.NewDiv(ast.NewMul(ast.NewCall("sqrt", cloneExprAST(base)), ast.NewCall("sqrt", cloneExprAST(b))),
				ast.NewCall("sqrt", cloneExprAST(a)))
			var lam ast.Expr = lambda
			if k != 1 {
				lam = ast.NewPower(lambda, ast.NewNumberLiteral(big.NewRat(k, 1)))
			}
			if inDen {
				st.ansDen = append(st.ansDen, lam)
			} else {
				st.ansNum = append(st.ansNum, lam)
			}
			out := append([]ast.Expr(nil), list[:i]...)
			out = append(out, ast.NewMul(half(a, k), half(b, -k)))
			out = append(out, list[i+1:]...)
			return out, true
		}
		return list, false
	}
	if out, ok := split(st.num, false); ok {
		st.num = out
		return true
	}
	if out, ok := split(st.den, true); ok {
		st.den = out
		return true
	}
	return false
}

// crsrTextHasSpecialFunction reports a special-function call in a rendered answer carried as text.
func crsrTextHasSpecialFunction(text string) bool {
	lower := strings.ToLower(text)
	for _, name := range []string{"appellf1(", "hypergeometric", "ellipticf(", "elliptice(", "ellipticpi(", "ei(", "li(", "si(", "ci(", "shi(", "chi(", "erf(", "erfi(", "fresnel", "lambertw(", "polylog(", "dilog("} {
		if strings.Contains(lower, name) {
			return true
		}
	}
	return false
}

// crsrPythagoreanComplements maps T to its complementary function C with c0 + c2*T^2 = kappa*C^2 when
// c0 + c2 = 0 (sameSign false) or c0 = c2 (sameSign true), the identities listed at
// crsrPythagoreanComplement.
var crsrPythagoreanComplements = map[string]struct {
	complement string
	sameSign   bool
}{
	"sin":  {"cos", false},
	"cos":  {"sin", false},
	"sinh": {"cosh", true},
	"cosh": {"sinh", false},
	"tanh": {"sech", false},
	"sech": {"tanh", false},
	"coth": {"csch", false},
	"csch": {"coth", true},
}

// crsrSquareRootSplit classifies P = kappa*Q^2*R with kappa free of x, Q a nontrivial x-dependent
// product and R a nonempty product of x-dependent bases with ODD exponents (the squarefree rest). It
// declines when P is a full square (crsrSquareRootCofactor's case), when no square factor exists, or
// when P is not provably such a product. LEMMA (partial squares): y = P^(1/2) (principal) and
// z = R^(1/2) (principal) satisfy (y/(Q*z))^2 = P/(Q^2*R) = kappa, so y/(Q*z) is algebraic over the
// constants and hence a constant (Bronstein, Symbolic Integration I, Lemma 3.3.2; locally constant on
// the domain, +-sqrt(kappa)); for an odd k, P^(k/2) = (y/(Q*z))^k * Q^k * R^(k/2) exactly, and the
// integral of P^(k/2)*rest is lambda times that of Q^k*R^(k/2)*rest with the constant
// lambda = P^(k/2)/(Q^k*R^(k/2)). RUBI 6.5.3 / 6.6.3 (batch 16): sech(2*log(c*x)) =
// 2*(c*x)^2/((c*x)^4+1), whose radical is sqrt(2)*(c*x)/sqrt((c*x)^4+1) up to the constant, and the
// exact core integrates x^m*(c*x)*((c*x)^4+1)^(-1/2) where it declined the original genus-1 model.
func crsrSquareRootSplit(p ast.Expr, variable string) (q, rest []crsrQFactor, ok bool) {
	m := newCrsrFactorMap()
	if !m.collect(p, variable, 1) {
		return nil, nil, false
	}
	for _, key := range m.order {
		e := m.exp[key]
		if e == 0 {
			continue
		}
		if e > crsrMaxHalfIndex || e < -crsrMaxHalfIndex {
			return nil, nil, false
		}
		base := m.base[key]
		if e%2 == 0 {
			q = append(q, crsrQFactor{base: cloneExprAST(base), exp: e / 2})
		} else {
			rest = append(rest, crsrQFactor{base: cloneExprAST(base), exp: e})
		}
	}
	if len(q) == 0 || len(rest) == 0 {
		return nil, nil, false
	}
	return q, rest, true
}

// crsrHyperbolicOfLogRational rewrites T(k*log(U)) (T hyperbolic, k a positive integer literal, U
// depending on the variable) as the rational function of V = U^k it equals as values: with
// exp(k*log(U)) = U^k exactly (exp(Log z) = z for every z != 0),
//
//	sinh = (V^2-1)/(2*V),  cosh = (V^2+1)/(2*V),  tanh = (V^2-1)/(V^2+1),
//	coth = (V^2+1)/(V^2-1),  sech = 2*V/(V^2+1),  csch = 2*V/(V^2-1).
func crsrHyperbolicOfLogRational(call *ast.CallExpr, variable string) (ast.Expr, bool) {
	if call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, false
	}
	name := strings.ToLower(call.Callee.Name)
	switch name {
	case "sinh", "cosh", "tanh", "coth", "sech", "csch":
	default:
		return nil, false
	}
	// k*log(U), log(U)*k or log(U).
	var k *big.Rat
	var logCall *ast.CallExpr
	switch a := call.Args[0].(type) {
	case *ast.CallExpr:
		logCall, k = a, big.NewRat(1, 1)
	case *ast.BinaryExpr:
		if a.Op != ast.BinaryMul {
			return nil, false
		}
		if c, isNum := extractNumericConstant(a.Left); isNum {
			k = c
			logCall, _ = a.Right.(*ast.CallExpr)
		} else if c, isNum := extractNumericConstant(a.Right); isNum {
			k = c
			logCall, _ = a.Left.(*ast.CallExpr)
		}
	}
	if logCall == nil || logCall.Callee == nil || !strings.EqualFold(logCall.Callee.Name, "log") || len(logCall.Args) != 1 ||
		k == nil || !k.IsInt() || k.Sign() <= 0 || !k.Num().IsInt64() || k.Num().Int64() > crsrMaxHalfIndex ||
		!containsVariable(logCall.Args[0], variable) {
		return nil, false
	}
	v := crsrIntPower(logCall.Args[0], k.Num().Int64())
	one := func() ast.Expr { return ast.NewNumberLiteral(big.NewRat(1, 1)) }
	two := func() ast.Expr { return ast.NewNumberLiteral(big.NewRat(2, 1)) }
	v2 := func() ast.Expr { return ast.NewPower(cloneExprAST(v), ast.NewNumberLiteral(big.NewRat(2, 1))) }
	switch name {
	case "sinh":
		return ast.NewDiv(ast.NewSub(v2(), one()), ast.NewMul(two(), cloneExprAST(v))), true
	case "cosh":
		return ast.NewDiv(ast.NewAdd(v2(), one()), ast.NewMul(two(), cloneExprAST(v))), true
	case "tanh":
		return ast.NewDiv(ast.NewSub(v2(), one()), ast.NewAdd(v2(), one())), true
	case "coth":
		return ast.NewDiv(ast.NewAdd(v2(), one()), ast.NewSub(v2(), one())), true
	case "sech":
		return ast.NewDiv(ast.NewMul(two(), cloneExprAST(v)), ast.NewAdd(v2(), one())), true
	default: // csch
		return ast.NewDiv(ast.NewMul(two(), cloneExprAST(v)), ast.NewSub(v2(), one())), true
	}
}

// crsrSumToQuotient writes a sum whose terms are x-free coefficients times at most one reciprocal
// hyperbolic or trig function of one argument (sech(theta) = 1/cosh(theta), csch(theta) = 1/sinh(theta),
// sec(theta) = 1/cos(theta), csc(theta) = 1/sin(theta), or an explicit 1/C(theta)) over the common
// denominator C(theta): a + b*sech(theta) = (a*cosh(theta) + b)/cosh(theta), an identity of values
// wherever C(theta) != 0. ok=false when the sum has no such term, two different denominators, or any
// other x-dependent factor.
func crsrSumToQuotient(sum ast.Expr, variable string) (*ast.BinaryExpr, bool) {
	terms := additiveTermsWithSigns(sum)
	if len(terms) < 2 || len(terms) > 8 {
		return nil, false
	}
	reciprocal := map[string]string{"sech": "cosh", "csch": "sinh", "sec": "cos", "csc": "sin"}
	var denom ast.Expr
	var denomKey string
	type part struct {
		coef    ast.Expr
		divided bool
	}
	var parts []part
	for _, term := range terms {
		nums, dens, sgn := collectMulFactors(term)
		var coefs []ast.Expr
		divided := false
		setDenom := func(c ast.Expr) bool {
			key := strings.TrimSpace(formatExpr(c))
			if denom == nil {
				denom, denomKey = cloneExprAST(c), key
			} else if key != denomKey {
				return false
			}
			if divided {
				return false
			}
			divided = true
			return true
		}
		for _, f := range nums {
			if !containsVariable(f, variable) {
				coefs = append(coefs, f)
				continue
			}
			call, ok := f.(*ast.CallExpr)
			if !ok || call.Callee == nil || len(call.Args) != 1 {
				return nil, false
			}
			direct, known := reciprocal[strings.ToLower(call.Callee.Name)]
			if !known || !setDenom(ast.NewCall(direct, cloneExprAST(call.Args[0]))) {
				return nil, false
			}
		}
		for _, f := range dens {
			if !containsVariable(f, variable) {
				coefs = append(coefs, ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), f))
				continue
			}
			call, ok := f.(*ast.CallExpr)
			if !ok || call.Callee == nil || len(call.Args) != 1 {
				return nil, false
			}
			switch strings.ToLower(call.Callee.Name) {
			case "cosh", "sinh", "cos", "sin":
			default:
				return nil, false
			}
			if !setDenom(call) {
				return nil, false
			}
		}
		var coef ast.Expr = multiplyExprs(coefs)
		if len(coefs) == 0 {
			coef = ast.NewNumberLiteral(big.NewRat(1, 1))
		}
		if sgn < 0 {
			coef = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: coef}
		}
		parts = append(parts, part{coef: coef, divided: divided})
	}
	if denom == nil {
		return nil, false
	}
	var numerator ast.Expr
	anyWhole := false
	for _, pt := range parts {
		term := pt.coef
		if !pt.divided {
			term = ast.NewMul(term, cloneExprAST(denom))
			anyWhole = true
		}
		if numerator == nil {
			numerator = term
		} else {
			numerator = ast.NewAdd(numerator, term)
		}
	}
	if !anyWhole {
		return nil, false // every term already over C: a plain product, not a sum to combine
	}
	return ast.NewDiv(numerator, denom), true
}
