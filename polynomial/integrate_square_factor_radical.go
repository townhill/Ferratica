package polynomial

import (
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateSquareFactorRadicalReduction rescues integrands carrying sqrt(P(x)) where
// the polynomial radicand has a nontrivial SQUARE factor: P = S²·Q by Yun's squarefree
// decomposition, so sqrt(P) = |S|·sqrt(Q) and the reduction sqrt(P) → S·sqrt(Q) turns
// e.g. the quartic radical of ∫(1/x+x)/√((x−2)(x+1)³) dx into the plain sqrt-quadratic
// (x+1)·√(x²−x−2), which the existing machinery integrates (Ferratica-sfz4).
//
// The plain reduction is branch-local (S may be negative on part of the radicand's
// domain), so TWO candidates are checked against the branch-safe numeric derivative
// gate: the direct result, and the sign-carrying variant with sqrt(Q) rewritten back to
// sqrt(P)/S — exact on every branch component for primitives odd in sqrt(Q) (the same
// oddSignCarrySqrts pattern used by the half-angle and trig-carrier routes; RUBI's own
// reference answers carry the original radical for exactly this reason). Where the real
// gate cannot evaluate a single sample (a parametric log part with constant radicals such
// as sqrt(-2*a-2*b)), the sign-carrying candidate is decided by the both-sign complex-AD
// certificate instead (squareFactorCarriedCandidateVerifies). A primitive whose log part is
// a rendered root sum is carried inside its blocks too (squareFactorCarryRadicals). No
// verified candidate — honest decline.
//
// parent is the request the reduction is a stage of (nil: none). The reduced integral is the same
// integral up to a locally constant sign, so the by-parts steps in progress above it still apply
// (primitive_ibp_circular_step.go, Ferratica-481il).
func tryIntegrateSquareFactorRadicalReduction(expr ast.Expr, variable string, parent *IntegrateOptions) (string, bool) {
	if expr == nil || variable == "" || !exprContainsSqrtCall(expr) {
		return "", false
	}

	var targets []squareFactorTarget
	seen := map[string]bool{}
	var collect func(ast.Expr)
	collect = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && strings.ToLower(n.Callee.Name) == "sqrt" && len(n.Args) == 1 {
				argStr := strings.TrimSpace(formatExpr(n.Args[0]))
				if argStr != "" && !seen[argStr] {
					seen[argStr] = true
					if p, err := parseStandalonePoly(argStr, variable); err == nil && p != nil && p.Degree() >= 3 {
						if sPoly, qPoly, ok := squarefreeSquarePart(p); ok && sPoly.Degree() >= 1 {
							targets = append(targets, squareFactorTarget{radicand: argStr, sPoly: sPoly, qPoly: qPoly})
						}
					}
				}
			}
			for _, a := range n.Args {
				collect(a)
			}
		case *ast.UnaryExpr:
			collect(n.Expr)
		case *ast.BinaryExpr:
			collect(n.Left)
			collect(n.Right)
		}
	}
	collect(expr)
	if len(targets) == 0 {
		return "", false
	}

	// Rewrite each sqrt(P) → ±S·sqrt(Q) and integrate the reduced integrand. BOTH sign
	// choices are tried: |S| = +S only where S ≥ 0, and the branch-safe numeric gate can
	// only sample the radicand's domain inside its window — e.g. for (x−2)(x+1)³ that
	// window component is x ∈ (−2,−1], where S = x+1 < 0 and the −S reduction is the
	// exact one. Each candidate (direct, then with sqrt(Q) carried back to sqrt(P)/(±S)
	// for a globally valid form when the primitive is odd in sqrt(Q)) must pass the
	// numeric derivative check (for the sign-carried one, squareFactorCarriedCandidateVerifies);
	// whatever verifies first is returned.
	integrandStr := strings.TrimSpace(formatExpr(expr))
	params := collectFreeParams(expr, variable)
	for _, sign := range []int{1, -1} {
		reduced := cloneExprAST(expr)
		okAll := true
		for _, tg := range targets {
			sAST, sErrs := parser.Parse(tg.sPoly.String())
			qAST, qErrs := parser.Parse(tg.qPoly.String())
			if len(sErrs) > 0 || len(qErrs) > 0 || sAST == nil || qAST == nil {
				return "", false
			}
			var signedS ast.Expr = sAST
			if sign < 0 {
				signedS = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: sAST}
			}
			replacement := ast.NewMul(signedS, ast.NewCall("sqrt", qAST))
			var okR bool
			reduced, okR = replaceSqrtByRadicand(reduced, tg.radicand, variable, replacement)
			if !okR {
				okAll = false
				break
			}
		}
		if !okAll {
			continue
		}
		reducedStr := strings.TrimSpace(formatExpr(reduced))
		if reducedStr == "" {
			continue
		}
		res, ok := integrateSquareFactorReduced(reducedStr, variable, parent)
		if !ok {
			continue
		}
		// Sign-carrying candidate: sqrt(Q) → sqrt(P)/(±S) restores the ORIGINAL radical,
		// exact on both branch components for a primitive odd in sqrt(Q).
		carried, carriedOK := squareFactorCarryRadicals(res, targets, sign, variable, expr)
		carriedVerifies := func() bool {
			return carriedOK && carried != "" && squareFactorCarriedCandidateVerifies(integrandStr, carried, variable, params)
		}
		// A root-sum primitive is returned in the carried form when that verifies: the direct one,
		// F(x, sqrt(Q)), is right only where sign·S > 0, and the numeric check below accepts it from
		// samples on that side alone. Until the residue polynomial was printed with polynomial
		// coefficients the direct root sum did not evaluate, so the carried form was already the answer
		// (TestSquareFactorRadicalRouteRootSum).
		//
		// CLAUDE.md §7 override (scope): the same preference is right for a primitive without a root
		// sum. There the direct form stays first, as shipped; changing it alters the printed answer of
		// rows that pass today and needs a corpus comparison first.
		rootSum := answerHasRootSum(res)
		if rootSum && carriedVerifies() {
			return carried, true
		}
		if verifyAntiderivativeNumeric(integrandStr, res, variable, params) {
			return res, true
		}
		if !rootSum && carriedVerifies() {
			return carried, true
		}
	}
	return "", false
}

// integrateSquareFactorReduced integrates the reduced integrand as a request of its own that keeps
// parent's by-parts steps in progress. With a step in progress the same reduced integrand comes back from
// several remainders, and its outcome is reused (square_factor_reduced_memo.go).
func integrateSquareFactorReduced(reduced, variable string, parent *IntegrateOptions) (string, bool) {
	var work *integrationRouteWork
	if parent != nil {
		work = parent.routeWork.freshKeepingPrimitiveIBPSteps()
	}
	if work == nil {
		return integrateSquareFactorReducedOnWork(reduced, variable, nil)
	}
	return work.squareFactor.once(squareFactorMemoKey(reduced, variable, work.primitiveIBPSteps), func() (string, bool) {
		return integrateSquareFactorReducedOnWork(reduced, variable, work)
	})
}

func integrateSquareFactorReducedOnWork(reduced, variable string, work *integrationRouteWork) (string, bool) {
	outcome, err := integrateStringOutcomeOnWork(reduced, variable, nil, AlgebraicLogDisplayExplicit, work)
	if err != nil || strings.TrimSpace(outcome.Formatted) == "" || strings.Contains(outcome.Formatted, "Non-elementary") {
		return "", false
	}
	return outcome.Formatted, true
}

// squareFactorTarget is one radical sqrt(P) of the integrand whose radicand has a square factor,
// P = S²·Q (squarefreeSquarePart).
type squareFactorTarget struct {
	radicand string // formatted radicand of the original sqrt(P)
	sPoly    *PolyOverField
	qPoly    *PolyOverField
}

// squareFactorCarryRadicals builds the sign-carrying candidate F(x, sqrt(P)/(±S)) from the primitive
// res = F(x, sqrt(Q)) of the reduced integrand: every sqrt(Q) of every target is replaced by
// sqrt(P)/(sign·S). It returns ok=false when some target's sqrt(Q) does not occur in res or res cannot
// be read.
//
// ROOT-SUM ANSWERS (Ferratica-sfz4 follow-up). A primitive whose log part is rendered as
// Σ_{z: R(z) = 0} c(z)*log(v(x, z)) does not parse, and the route used to decline it: the
// reduced integral of 1/(x*sqrt((x-a)*(x+1)^3)) integrates fine but carried nothing back. The
// substitution is applied inside the blocks as well, to the template around them and to each block's
// coefficient and logarithm argument, never to R. This is the embedding argument of the root-sum
// radical transport (radical_branch_transport_rootsum.go): a root sum with R free of x is a finite
// sum over constant roots (Dz = 0), y = sqrt(Q) generates a quadratic extension on which D extends
// uniquely (Bronstein, Symbolic Integration I, Thm 3.2.3 p.82 and Thm 3.2.4(i) p.85), and
// t = sqrt(P)/(sign·S) satisfies t² = Q identically, so y -> t commutes with D and, applied to every
// term with z held fixed, turns an antiderivative of g(x, sqrt(Q)) into one of g(x, t), the original
// integrand. Declined: a block whose bound variable collides with the variable or with a symbol of the
// integrand (the replacement mentions the integrand's parameters, which the binder would capture), a
// defining polynomial R that mentions the variable or carries sqrt(Q), a template that is not a plain
// format string, and a candidate that fails renderTransportedRootSum's text round trip, which makes the
// returned string denote exactly the rewritten blocks.
func squareFactorCarryRadicals(res string, targets []squareFactorTarget, sign int, variable string, integrand ast.Expr) (string, bool) {
	type carry struct {
		q           *PolyOverField
		replacement ast.Expr
	}
	carries := make([]carry, 0, len(targets))
	for _, tg := range targets {
		pAST, pErrs := parser.Parse(tg.radicand)
		sAST, sErrs := parser.Parse(tg.sPoly.String())
		if len(pErrs) > 0 || len(sErrs) > 0 || pAST == nil || sAST == nil {
			return "", false
		}
		var signedS ast.Expr = sAST
		if sign < 0 {
			signedS = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: sAST}
		}
		carries = append(carries, carry{
			q:           tg.qPoly,
			replacement: &ast.BinaryExpr{Op: ast.BinaryDiv, Left: ast.NewCall("sqrt", pAST), Right: signedS},
		})
	}

	if !answerHasRootSum(res) {
		carried := res
		for _, c := range carries {
			carriedAST, cErrs := parser.Parse(carried)
			if len(cErrs) > 0 || carriedAST == nil {
				return "", false
			}
			next, changed := replaceSqrtByPolyEquality(carriedAST, c.q, variable, c.replacement)
			if !changed {
				return "", false
			}
			carried = strings.TrimSpace(formatExpr(next))
		}
		return carried, carried != ""
	}

	tmpl, blocks, err := extractNumericRootSums(res)
	if err != nil || len(blocks) == 0 {
		return "", false
	}
	// renderTransportedRootSum uses the template as a Sprintf format.
	if strings.Count(tmpl, "%") != len(blocks) || strings.Count(tmpl, "%s") != len(blocks) {
		return "", false
	}
	tAST, _, err := rsBuildEnvExpr(res)
	if err != nil || tAST == nil {
		return "", false
	}
	for _, b := range blocks {
		if b.zVar == "" || strings.EqualFold(b.zVar, variable) || b.rootPoly == nil || b.coeff == nil || b.arg == nil ||
			exprMentionsSymbol(integrand, b.zVar) || exprMentionsSymbol(tAST, b.zVar) || exprMentionsSymbol(b.rootPoly, variable) {
			return "", false
		}
	}
	tNew := tAST
	coeffs := make([]ast.Expr, len(blocks))
	args := make([]ast.Expr, len(blocks))
	for i, b := range blocks {
		coeffs[i], args[i] = b.coeff, b.arg
	}
	for _, c := range carries {
		next, changed := replaceSqrtByPolyEquality(tNew, c.q, variable, c.replacement)
		tNew = next
		for i, b := range blocks {
			if _, inR := replaceSqrtByPolyEquality(b.rootPoly, c.q, variable, c.replacement); inR {
				return "", false
			}
			var ch bool
			coeffs[i], ch = replaceSqrtByPolyEquality(coeffs[i], c.q, variable, c.replacement)
			changed = changed || ch
			args[i], ch = replaceSqrtByPolyEquality(args[i], c.q, variable, c.replacement)
			changed = changed || ch
		}
		if !changed {
			return "", false
		}
	}
	// The round trip compares each rewritten part with its re-parsed print, so a part must be a fixed point
	// of print-then-parse. formatExpr is not one in general: the reduced primitive of
	// 1/(x*(x-2)*sqrt(-(x^2+a)*(x+1)^2)) prints a negative literal as (-2654208)*z^5*a^6, which reads back
	// as a negated product and prints with one more pair of parentheses, so the round trip refused the
	// candidate. Unchanged parts are re-emitted from their source text and are left alone.
	var okFP bool
	if formatExpr(tNew) != formatExpr(tAST) {
		if tNew, okFP = printParseFixedPoint(tNew); !okFP {
			return "", false
		}
	}
	for i, b := range blocks {
		if formatExpr(coeffs[i]) != formatExpr(b.coeff) {
			if coeffs[i], okFP = printParseFixedPoint(coeffs[i]); !okFP {
				return "", false
			}
		}
		if formatExpr(args[i]) != formatExpr(b.arg) {
			if args[i], okFP = printParseFixedPoint(args[i]); !okFP {
				return "", false
			}
		}
	}
	return renderTransportedRootSum(tmpl, tAST, tNew, blocks, coeffs, args)
}

// printParseFixedPoint re-reads e from its own printed text until formatExpr(parse(text)) == text, and
// returns that tree. It gives up (ok=false) when the text does not parse or has not settled after four
// passes. The tree it returns denotes the same expression: it is the parse of e's own print.
func printParseFixedPoint(e ast.Expr) (ast.Expr, bool) {
	cur := e
	for pass := 0; pass < 4; pass++ {
		text := formatExpr(cur)
		next, errs := parser.Parse(text)
		if len(errs) > 0 || next == nil {
			return nil, false
		}
		if formatExpr(next) == text {
			return next, true
		}
		cur = next
	}
	return nil, false
}

// squareFactorCarriedCandidateVerifies is the numeric gate for the sign-carrying candidate F(x, sqrt(P)/(±S)).
// The real-sample check decides it when it can; when it ABSTAINS, the both-sign principal-branch complex-AD
// certificate decides instead. A decisive real disagreement is never overridden.
//
// WHY THE REAL CHECK CAN ABSTAIN ON A CORRECT ANSWER. It binds every parameter to a positive value, and the
// log part of the reduced integral carries constant radicals of the parameters whose sign it cannot choose:
// for (1/x+x)/sqrt((x-2)*((a-b)*x+a+b)^3) the residue at x = 0 brings sqrt(-2*a-2*b), imaginary for every
// positive sample, so no sample evaluates and the route declined an elementary integrand, which then
// printed "Non-elementary integral".
//
// WHY THE COMPLEX CHECK IS SOUND HERE, AND ONLY HERE. y = sqrt(P)/(±S) satisfies y² = Q on every region of
// C off the cuts, and the antiderivative F(x, y) of the reduced integrand is an identity in K(x)(y) with
// y² = Q, where y -> -y is an automorphism commuting with D. So F(x, sqrt(P)/(±S)) differentiates to the
// original integrand on every region and for every parameter value (Corless-Jeffrey 1996, Thm 5(b), p.31:
// sqrt(S²·Q) and S·sqrt(Q) differ by the locally constant exp(2πi·K/2) = ±1, which this spelling never
// introduces). The direct candidate S·sqrt(Q) is exact only where that factor is +1, so it is never
// offered to the complex check: it would be refuted, and a real-branch Pass is its only valid acceptance.
// The complex evidence is the certificate of verifyHypergeometricAnswerByComplexAD (two parameter bindings
// of mixed sign, eight off-axis points, every point evaluated, worst relative error < 1e-8), VETOED by a
// confirmed Mismatch of verifyRenderedAnswerNumeric, whose wider sweep (rays round the origin at three
// radii, five bindings) can see a disagreement the certificate's points near the origin miss. A rendered
// Match is not required: a constant radical of the parameters lies on the principal cut at every x for the
// bindings where its radicand is negative, so the sweep skips those bindings whole and its sign-coverage
// rule then declines though nothing disagrees. Measured on (1/x+x)/sqrt((x-2)*((a-b)*x+a+b)^5), whose
// primitive carries sqrt((a-b)^4*(a+b)/2): 94 of 94 samples agree at each binding with a+b > 0, and none
// is usable at the two with a+b < 0.
//
// ROOT-SUM CANDIDATES. verifyHypergeometricAnswerByComplexAD parses the answer, so it skips every
// Σ_{z: R(z) = 0} c(z)*log(v) candidate and could never certify one. Its counterpart for rendered root sums
// is rootSumTransportCheck, the acceptance of the root-sum radical transport: principal-branch complex AD
// of the rendered answer at the off-axis transport samples, at an all-positive and an all-negative binding
// of the parameters, every float64 agreement looser than 1e-7 re-decided at 256 bits, any confirmed or
// unsettled disagreement a refusal, and at least two thirds of the samples agreeing. The same rendered
// Mismatch veto applies. Measured on 1/(x*(x-2)*sqrt(-(x^2+a)*(x+1)^2)): the carried root sum keeps
// sqrt(-(x^2+a)*(x+1)^2), whose radicand is negative for every real x at positive a, so the real check
// abstains; the transport check certifies it and refuses its 101/100 tamper.
func squareFactorCarriedCandidateVerifies(integrand, carried, variable string, params []string) bool {
	switch verifyAntiderivativeNumericVerdict(integrand, carried, variable, params) {
	case numericDerivativePass:
		return true
	case numericDerivativeFail:
		return false
	}
	if answerHasRootSum(carried) {
		if ok, _ := rootSumTransportCheck(carried, integrand, variable, params); !ok {
			return false
		}
		return verifyRenderedAnswerNumeric(integrand, carried, variable) != renderedMismatch
	}
	return verifyHypergeometricAnswerByComplexAD(integrand, carried, variable).Certifies() &&
		verifyRenderedAnswerNumeric(integrand, carried, variable) != renderedMismatch
}

// squarefreeSquarePart computes S, Q with P = S²·Q from Yun's decomposition
// P = lc(P)·m₁·m₂²·m₃³·… with monic layers mᵢ: S = Π mᵢ^⌊i/2⌋ (monic) and
// Q = lc(P)·Π mᵢ^(i mod 2).
//
// MONIC LAYERS (the radicalCompositumSplitRadicand fix of Ferratica-dubei, applied here).
// Squarefree determines each layer only up to a unit and compensates in element 0 (its contract:
// c = lc(P)/Π lc(Aᵢ)^i, a rational function of the parameters). Built from the layers as returned,
// ((a-b)x+a+b)^7 (x²+1) had A₇ = (a-b)^6 ((a-b)x+a+b) and c = 1/(a-b)^42, so Q carried (a-b)^35
// denominators and S a factor (a-b)^18; over Q, (2x+1)^3 (x²+1) split as S = 8x+4,
// Q = (x+1/2)(x²+1)/8. With mᵢ = Aᵢ/lc(Aᵢ), P/lc(P) is monic and equals Π mᵢ^i, so
// P = lc(P)·Π mᵢ^i = S²·Q EXACTLY. Writing mᵢ = pᵢ/lc(pᵢ) for primitive pᵢ and c_P for the content
// of P (Gauss's lemma), Q = c_P·Π_(i odd) lc(pᵢ)^(i-1)·pᵢ·Π_(i even) lc(pᵢ)^i: no parameter
// denominators when P has none. A constant layer is a unit and is absorbed into lc(P) the same way.
func squarefreeSquarePart(p *PolyOverField) (sPoly, qPoly *PolyOverField, ok bool) {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() {
		return nil, nil, false
	}
	factors, err := Squarefree(p)
	if err != nil || len(factors) < 2 {
		return nil, nil, false
	}
	lcP := p.LeadingCoeff()
	if lcP == nil || lcP.IsZero() {
		return nil, nil, false
	}
	sPoly = NewPolyOverFieldConst(rationalOne)
	qPoly = NewPolyOverFieldConst(lcP)
	for i := 1; i < len(factors); i++ {
		f := normalizePolyOverFieldInput(factors[i])
		if f == nil || f.IsZero() {
			return nil, nil, false
		}
		if f.Degree() <= 0 {
			// No factor of multiplicity i (Yun reports the constant 1), or a unit: nothing
			// beyond lc(P).
			continue
		}
		m, monicOK := monicPolyOverFieldForSplitting(f)
		if !monicOK {
			return nil, nil, false
		}
		for j := 0; j < i/2; j++ {
			sPoly = sPoly.Mul(m)
		}
		if i%2 == 1 {
			qPoly = qPoly.Mul(m)
		}
	}
	return sPoly, qPoly, true
}

// replaceSqrtByRadicand replaces the square root of every radicand R that renders exactly as
// `radicand` by the given replacement expression: sqrt(R), and every half-integer power
// R^(k/2) by replacement^k.
//
// R^(k/2) = sqrt(R)^k holds on every branch (Corless-Jeffrey Thm 5(c), p.31, with v = 1/2:
// Im(ln(z)/2) lies in (-pi/2, pi/2], so K(ln(z)/2) = 0), so both spellings are powers of ONE
// generator. Rewriting only the calls left the unreduced radicand, square factor and all, in
// R^(3/2) beside -S*sqrt(Q), and the field then carried two roots for one (Ferratica-481il).
func replaceSqrtByRadicand(e ast.Expr, radicand, variable string, replacement ast.Expr) (ast.Expr, bool) {
	return replaceSqrtPowersWhere(e, variable, replacement, func(r ast.Expr) bool {
		return strings.TrimSpace(formatExpr(r)) == radicand
	})
}

// replaceSqrtByPolyEquality is replaceSqrtByRadicand for every radicand that is the SAME
// polynomial as q (coefficient-level equality, robust against formatting differences).
func replaceSqrtByPolyEquality(e ast.Expr, q *PolyOverField, variable string, replacement ast.Expr) (ast.Expr, bool) {
	return replaceSqrtPowersWhere(e, variable, replacement, func(r ast.Expr) bool {
		cand, err := parseStandalonePoly(strings.TrimSpace(formatExpr(r)), variable)
		if err != nil || cand == nil {
			return false
		}
		diff := cand.Sub(q)
		return diff != nil && diff.IsZero()
	})
}

// replaceSqrtPowersWhere replaces sqrt(R) by replacement and R^(k/2) by replacement^k for every
// radicand R that matches, and reports whether one did.
func replaceSqrtPowersWhere(e ast.Expr, variable string, replacement ast.Expr, matches func(ast.Expr) bool) (ast.Expr, bool) {
	matched := false
	out := substituteSqrtRadicals(e, variable, func(radicand ast.Expr) (ast.Expr, bool) {
		if !matches(radicand) {
			return nil, false
		}
		matched = true
		return cloneExprAST(replacement), true
	})
	return out, matched
}
