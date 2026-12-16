package polynomial

// Odd-parity chain-rule substitution for parametric hyperbolic/radical integrands (RUBI batch 16,
// 6.1.7 / 6.2.7).
//
// The hyperbolic sibling of tryIntegrateTrigOddParityChain (integrate_trig_odd_parity_chain.go,
// Ferratica-mdz9k). RUBI's
//
//	sinh(e+f*x)*sqrt(a+b*sinh(e+f*x)^2),   sinh(e+f*x)^3/(a+b*sinh(e+f*x)^2)^(3/2),
//	csch(e+f*x)*sqrt(a+b*sinh(e+f*x)^2),   cosh(e+f*x)^3*sqrt(a+b*sinh(e+f*x)^2),
//	coth(e+f*x)*sqrt(a+a*sinh(e+f*x)^2),   (a+b*sinh(e+f*x)^2)^p,   coth(x)*sqrt(a+b*sinh(x)), ...
//
// have no chart that substitutes u = cosh(theta) or u = sinh(theta) (the half-angle route handles
// radicals of 1 +- i sinh only), so they never reached an image the pipeline integrates. This route
// does that substitution with a symbolic slope and without ever introducing sqrt(u^2-1) or
// sqrt(1+u^2).
//
// THEOREM (Bronstein, Symbolic Integration I, section 3.2, Lemma 3.2.2 -- the chain rule for a
// derivation with constant coefficients: D(H(u)) = H'(u) * D(u); the identity cosh^2 - sinh^2 = 1).
// Let theta = alpha + beta*x with beta = dtheta/dx nonzero and free of x, so D(sinh theta) = beta
// cosh theta and D(cosh theta) = beta sinh theta. Write F = K sinh(theta)^Ns cosh(theta)^Nc Prod E_i
// with K free of x (tanh = sinh/cosh, coth = cosh/sinh, sech = 1/cosh, csch = 1/sinh are rewritten
// first).
//
// Chart C_h (u = cosh theta, D(u) = +beta sinh theta). Applies when Ns is ODD and every other
// x-dependent factor E_i contains sinh(theta) ONLY under even integer powers sinh(theta)^(2j) (cosh
// may occur anywhere). Then, exactly, sinh^2 = cosh^2 - 1 = u^2 - 1 as values and
//
//	F = (1/beta) K (u^2-1)^((Ns-1)/2) u^Nc Prod E_i(u) D(u)             [(Ns-1)/2 an integer]
//
// where E_i(u) is E_i with every sinh^(2j) replaced by (u^2-1)^j and every cosh by u. Hence
// int F dx = H(cosh theta) for any antiderivative H in u of h(u) = (1/beta) K (u^2-1)^((Ns-1)/2)
// u^Nc Prod E_i(u). The Jacobian sign is POSITIVE here: the circular chart u = cos has D(cos) =
// -beta sin, the hyperbolic one D(cosh) = +beta sinh.
//
// Chart S_h (u = sinh theta, D(u) = beta cosh theta) is the mirror image: Nc odd, cosh only under
// even powers in every E_i, cosh^2 = 1 + u^2, h(u) = (1/beta) K (1+u^2)^((Nc-1)/2) u^Ns Prod E_i(u),
// int F dx = H(sinh theta).
//
// KAPPA CHARTS (even exponent of the complement function). With no odd factor to absorb the
// differential, (1+u^2)^((Nc-1)/2) has a half-integer exponent. Chart S'_h (u = sinh theta, Nc EVEN,
// cosh only under even powers in every E_i): kappa = cosh(theta)/sqrt(cosh(theta)^2) satisfies
// kappa^2 = 1 and D(kappa) = 0 off the cut of the principal sqrt, so it is LOCALLY CONSTANT (it is
// algebraic over the constants, Bronstein, Symbolic Integration I, Lemma 3.3.2). As values 1+u^2 =
// cosh^2, so its principal power (1+u^2)^((Nc-1)/2) = sqrt(cosh^2)^(Nc-1) = kappa cosh^(Nc-1) (Nc-1
// is odd). With h(u) = (1/beta) K (1+u^2)^((Nc-1)/2) u^Ns Prod E_i(u) and H' = h:
// D(kappa H(sinh theta)) = kappa h(sinh theta) beta cosh theta = kappa^2 cosh^(Nc-1) cosh theta K
// sinh^Ns Prod E_i = F, so int F dx = kappa H(sinh theta). The mirror chart C'_h (u = cosh theta, Ns
// EVEN, sinh only under even powers, kappa' = sinh/sqrt(sinh^2), h = (1/beta) K (u^2-1)^((Ns-1)/2)
// u^Nc Prod E_i) gives kappa' H(cosh theta). As in the circular route a kappa image must be EVEN in
// u after the Jacobian factor is removed (the remaining power of u even, u in a chain factor only
// under even powers); anything else is a general radical composite and is declined.
//
// WHY NO BRANCH IS CHOSEN (plain charts). The substitution never introduces sqrt(u^2-1) or
// sqrt(1+u^2): the odd factor is consumed whole by D(u), and the remaining even power is the integer
// power (u^2-1)^m or (1+u^2)^m. sinh^2 = cosh^2 - 1 and cosh^2 = 1 + sinh^2 are identities of
// VALUES, so every radicand inside an E_i takes the same complex value before and after the
// replacement and keeps its principal radical. The identity F dx = h(u) du therefore holds
// pointwise, not merely in an abstract differential field.
//
// TANGENT CHARTS (u = tanh(theta), u = coth(theta); integrate_trig_tangent_chart.go with the builder
// flag `hyperbolic`). They take the integrands the four charts above decline or handle with more
// radicals: EVEN total degree in sinh, cosh with a radical of a polynomial in tanh or coth (sqrt(a+b*tanh^2)*tanh^2,
// (a+b*sech^2)^(-3/2), (a+b*csch^2)^(-1/2)). THEOREM: wherever cosh(theta) != 0 (sinh(theta) != 0 for
// the coth chart), sinh = u cosh and cosh^2 (1-u^2) = 1 are identities of VALUES, so every monomial
// sinh^m cosh^n of even total degree is u^m (1-u^2)^(-(m+n)/2), and a radicand is replaced by an
// expression of the same value (its principal radical is unchanged: no branch is chosen). Since
// D(tanh theta) = beta sech^2 = beta (1-u^2) and D(coth theta) = -beta csch^2 = beta (1-u^2) (Bronstein,
// Symbolic Integration I, section 3.2, Lemma 3.2.2: D(H(u)) = H'(u) D(u)), F = G(u) exactly gives
// int F dx = H(u(theta)) for any antiderivative H of h(u) = G(u) / (beta (1-u^2)): the SAME denominator
// for both charts and no sign flip, unlike the circular cot chart. They are offered when no chart
// above applies, and tried first only when their image needs strictly fewer distinct radicals than
// every other candidate (oddParityFewerRadicals), exactly as in the circular route. The coth chart is
// ordered first when a coth( stands inside a radical and no tanh( does (oddParityPrefersCoth).
//
// SCOPE. Only these six charts. The quartic split, the reciprocal, shifted, parity-split and merged
// candidates of the circular route have no hyperbolic counterpart here, nor has the Q(i) radical
// merge of the tangent chart: an integrand with the imaginary unit is declined by the tangent charts.
// Those shapes decline, and a decline is "not handled", never a verdict about the integral. Pure
// rational hyperbolic integrands are not this route's job (the Risch machinery decides them): the
// route declines unless some x-dependent factor carries a radical, a fractional power or a non-numeric
// exponent.
//
// ACCEPTANCE. Exactly as tryIntegrateTrigOddParityChain: oddParityIntegrateCandidate integrates the
// image with the inner pipeline, back-substitutes u -> kept(theta) (times the locally constant kappa
// for a kappa chart, and the locally constant factors of a tangent chart), accepts a certified inner answer unless the final both-sign complex check of
// the answer against the ORIGINAL integrand refutes it, and otherwise ships a formula only on a
// both-sign numeric Match or a complex-AD certificate of the FINAL answer.

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

var (
	// Plain charts: D(cosh) = +beta sinh and D(sinh) = +beta cosh, so jacobianNegative is false for both.
	oddParityChartCosh = oddParityChart{kept: "cosh", even: "sinh", hyperbolic: true}
	oddParityChartSinh = oddParityChart{kept: "sinh", even: "cosh", hyperbolic: true}
	// Kappa charts (even exponent of the complement function).
	oddParityChartKappaSinh = oddParityChart{kept: "sinh", even: "cosh", kappa: true, hyperbolic: true}
	oddParityChartKappaCosh = oddParityChart{kept: "cosh", even: "sinh", kappa: true, hyperbolic: true}
)

// tryIntegrateHyperbolicOddParityChain integrates F = K sinh(theta)^Ns cosh(theta)^Nc Prod E_i,
// theta = alpha + beta*x with beta = dtheta/dx a nonzero expression free of x (a symbolic parameter
// is fine), by the chain-rule substitution u = cosh(theta) or u = sinh(theta) (see the header
// comment for the theorem). exactProof is set when the inner antiderivative was certified.
func tryIntegrateHyperbolicOddParityChain(expr ast.Expr, variable string, exactProof *bool, parent *IntegrateOptions) (string, bool) {
	if exactProof != nil {
		*exactProof = false
	}
	theta, uVar, cands, ok := oddParityPlanHyperbolic(expr, variable)
	if !ok {
		return "", false
	}
	// Elliptic integrals stay with the elliptic routes, as in the circular route: when every radical
	// is a square root, a kappa chart answer is taken only if it is ELEMENTARY.
	halfOnly := oddParitySquareRootsOnly(expr)
	for _, cand := range cands {
		answer, proof, ok := oddParityIntegrateCandidate(expr, theta, cand, uVar, variable, parent)
		if !ok {
			continue
		}
		if halfOnly && oddParityIsKappaOrShifted(cand) && oddParityHasSpecialFunction(answer) {
			continue
		}
		if exactProof != nil {
			*exactProof = proof
		}
		return answer, true
	}
	return "", false
}

// hyperbolicPrincipalCubeRootText rewrites every call cbrt(E) of an inner answer as ((E)^(1/3)), the
// principal power. THE PROBLEM. The inner pipeline prints the generator y of an extension y^3 = E as
// cbrt(E) (the repo's cbrt is the REAL cube root of a negative real), while an image written E^(1/3)
// denotes the principal power, and the two differ by a cube root of unity zeta wherever E < 0:
// E^(1/3) = zeta * cbrt(E). For the image u^(1/3)/(beta (1-u^2)) with H(y) an antiderivative in the
// generator y, H(cbrt(u)) has the derivative cbrt(u)/(beta (1-u^2)), not u^(1/3)/(beta (1-u^2)), so
// the back-substituted answer for tanh(8*x)^(1/3) would be wrong (by the factor zeta) on the half-line
// where tanh(8*x) < 0, although it agrees at every non-real point (the complex evaluators take cbrt
// to be the principal power there). Substituting y = E^(1/3) -- the same expression the image used --
// makes H(y) an antiderivative of the principal integrand: D(H(Y)) = H'(Y) D(Y) = f(Y) D(u) for the
// generator Y = u^(1/3) of the image itself (Bronstein, Symbolic Integration I, section 3.2, Lemma
// 3.2.2). It is applied only when the image itself has no cbrt call (then every cbrt of the answer
// comes from a generator the inner pipeline introduced), and only to the hyperbolic charts. The
// rewrite is textual and works on balanced parentheses, so it also covers a rendered root sum.
func hyperbolicPrincipalCubeRootText(s string) string {
	const call = "cbrt("
	var out strings.Builder
	for i := 0; i < len(s); {
		if !strings.HasPrefix(s[i:], call) || (i > 0 && hyperbolicIdentifierByte(s[i-1])) {
			out.WriteByte(s[i])
			i++
			continue
		}
		depth, j := 1, i+len(call)
		for ; j < len(s) && depth > 0; j++ {
			switch s[j] {
			case '(':
				depth++
			case ')':
				depth--
			}
		}
		if depth != 0 {
			out.WriteString(s[i:]) // unbalanced: leave the rest untouched
			break
		}
		out.WriteString("((")
		out.WriteString(hyperbolicPrincipalCubeRootText(s[i+len(call) : j-1]))
		out.WriteString(")^(1/3))")
		i = j
	}
	return out.String()
}

// hyperbolicIdentifierByte reports whether b can be part of an identifier, so that "cbrt(" is read as
// a call only at the start of a token (not inside xcbrt( ).
func hyperbolicIdentifierByte(b byte) bool {
	return b == '_' || b >= '0' && b <= '9' || b >= 'a' && b <= 'z' || b >= 'A' && b <= 'Z'
}

// oddParityPrepareHyperbolic normalizes the integrand to sinh/cosh form (tanh, coth, sech, csch
// rewritten), reads off the single common hyperbolic argument theta, which must depend on the
// variable, and the slope beta = dtheta/dx, which must be a nonzero expression free of the variable.
// ok=false is "not handled".
func oddParityPrepareHyperbolic(expr ast.Expr, variable string) (working, theta ast.Expr, thetaStr string, beta ast.Expr, ok bool) {
	working = oddParityNormalizeFamily(rewriteHypToSinhCosh(cloneExprAST(expr)), true)
	theta, ok = commonHyperbolicArgument(working)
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

// oddParityPlanHyperbolic recognizes the family exactly and builds the substitution images of the
// four hyperbolic charts (plain C_h, S_h, then the kappa charts S'_h, C'_h), then the tanh and coth
// tangent charts. It performs no integration. ok=false means "not handled".
func oddParityPlanHyperbolic(expr ast.Expr, variable string) (theta ast.Expr, uVar string, cands []oddParityCandidate, ok bool) {
	if expr == nil || variable == "" || !containsHyperbolicCall(expr) ||
		!oddParityHasRadicalOrSymbolicPower(expr, variable) {
		return nil, "", nil, false
	}
	working, theta, thetaStr, beta, ok := oddParityPrepareHyperbolic(expr, variable)
	if !ok {
		return nil, "", nil, false
	}
	factors := &oddParityFactors{sign: 1, coef: big.NewRat(1, 1), hyperbolic: true}
	if !factors.collect(working, 1, variable, thetaStr) || factors.coef.Sign() == 0 {
		return nil, "", nil, false
	}

	// Plain charts need an odd exponent of the differential-absorbing function, kappa charts an even
	// one (Go's % keeps the sign of the dividend, so test against zero). When both plain charts apply
	// the second is tried only if the first one declines: both are exact.
	uVar = freshVariableName("u", expr)
	for _, cand := range []struct {
		chart       oddParityChart
		oddN, keptN int
	}{
		{oddParityChartCosh, factors.ns, factors.nc},
		{oddParityChartSinh, factors.nc, factors.ns},
		{oddParityChartKappaSinh, factors.nc, factors.ns},
		{oddParityChartKappaCosh, factors.ns, factors.nc},
	} {
		if (cand.oddN%2 == 0) != cand.chart.kappa {
			continue
		}
		// A kappa image must be EVEN in u once the Jacobian factor is removed: the remaining power of
		// u even and u in every chain factor under an even power. Anything else (a radical of a linear
		// function of u, a half-integer power of u, ...) is a general radical composite, declined here.
		if cand.chart.kappa && cand.keptN%2 != 0 {
			continue
		}
		chain := make([]ast.Expr, len(factors.chain))
		good := true
		for i, t := range factors.chain {
			factor := t.expr
			if !cand.chart.kappa {
				factor = oddParityDistributeFamilyPowers(factor, true)
			}
			sub, ok := oddParitySubstitute(factor, cand.chart, thetaStr, uVar, variable)
			if !ok {
				good = false
				break
			}
			chain[i] = oddParityExpandRadicands(sub, uVar)
			if cand.chart.kappa && !oddParityEvenInU(chain[i], uVar) {
				good = false
				break
			}
		}
		if !good {
			continue
		}
		cands = append(cands, oddParityCandidate{
			chart: cand.chart,
			image: oddParityBuildImage(factors, chain, cand.chart, cand.oddN, cand.keptN, beta, uVar),
		})
	}
	// TANGENT charts u = tanh(theta) / u = coth(theta) (integrate_trig_tangent_chart.go, header comment),
	// offered when no chart above applies and tried FIRST only when their image needs strictly fewer
	// radicals than every older candidate, exactly as oddParityPlanWith does for the circular family.
	// There is no merged-radical fallback here, so a merged tangent candidate is never offered.
	if all := oddParityHyperbolicTangentCandidates(expr, working, thetaStr, beta, uVar, variable); len(all) > 0 {
		var tangent []oddParityCandidate
		for _, tc := range all {
			if !tc.mergedRadicals {
				tangent = append(tangent, tc)
			}
		}
		if len(tangent) > 0 {
			if len(cands) == 0 {
				cands = tangent
			} else if oddParityFewerRadicals(tangent[0], cands, uVar) {
				cands = append(tangent, cands...)
			}
		}
	}
	if len(cands) == 0 {
		return nil, "", nil, false
	}
	return theta, uVar, cands, true
}
