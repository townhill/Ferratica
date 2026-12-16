package polynomial

// Trig-monomial radical normalization (Ferratica-klwpd).
//
// RUBI 4.3.0 integrands such as sqrt(b*tan(e+f*x))/(a*sin(e+f*x))^(3/2),
// (d*sec(e+f*x))^(1/2)*sqrt(b*tan(e+f*x)) or 1/(sqrt(a*sin(e+f*x))*sqrt(b*tan(e+f*x))) carry TWO or
// more radicals whose radicands are different trig monomials. The generic pipeline adjoins one
// algebraic generator per radical, and a tower in which sqrt(sec) and sqrt(tan) are independent
// declines, although tan = sin/cos and sec = 1/cos make the product sqrt(sec)*sqrt(tan) a single
// radical sin^(1/2)/cos of a trig monomial, which the odd-parity route integrates in a fraction of a
// second.
//
// THEOREM. Let theta be the one trig argument of the integrand. Each radical factor
//
//	R_j = M_j^(p_j),   p_j = r_j/q_j a non-integer rational literal (sqrt(M) is p = 1/2),
//
// has a TRIG MONOMIAL radicand M_j = c_j * prod T(theta)^n, c_j free of x, T in {sin, cos, tan, cot,
// sec, csc}, n an integer. Through tan = sin/cos, cot = cos/sin, sec = 1/cos and csc = 1/sin (identities
// of values wherever the monomial is defined) M_j = c_j * sin(theta)^a_j * cos(theta)^b_j with integers
// a_j, b_j. Define the normalized factor (principal powers)
//
//	N_j = c_j^(p_j) * sin(theta)^(a_j p_j) * cos(theta)^(b_j p_j).
//
// For an integer q, (z^w)^q = z^(wq) exactly for principal powers (exp(w Log z) raised to the integer
// q is exp(q w Log z)), so with p_j q_j = r_j
//
//	R_j^(q_j) = M_j^(r_j)   and   N_j^(q_j) = c_j^(r_j) * sin(theta)^(a_j r_j) * cos(theta)^(b_j r_j) = M_j^(r_j)
//
// (the last equality is the distribution of an INTEGER power over a product). Hence
// lambda_j = R_j/N_j satisfies lambda_j^(q_j) = 1: lambda_j is algebraic over the constants, therefore
// a constant of the derivation (Bronstein, Symbolic Integration I, section 3.3, Lemma 3.3.2), and
// locally constant on the domain (a function with values in a finite set of roots of unity that is
// differentiable has derivative 0; Corless-Jeffrey, The Unwinding Number, pp.28-31, fix which branch
// a radical denotes and never alter the algebra). A radical in a denominator contributes the
// reciprocal 1/lambda_j, which satisfies the same relation. So lambda = prod lambda_j^(+-1) is a
// constant, and with the NORMALIZED integrand
//
//	G = (non-radical factors) * prod N_j^(+-1)
//	  = (non-radical factors) * prod c_j^(+-p_j) * sin(theta)^A * cos(theta)^B,
//	A = sum +-a_j p_j,  B = sum +-b_j p_j                                   (z^alpha z^beta = z^(alpha+beta)
//	                                                                        for ONE base z, principal powers)
//
// the integrand is F = lambda * G, where lambda = (prod_num R_j / prod_den R_j) / (prod c_j^(+-p_j) *
// sin(theta)^A * cos(theta)^B), and
//
//	integral F dx = lambda * integral G dx.
//
// Differentiating the right side, the constant lambda passes through D and D(H) = G for any
// antiderivative H of G, so the identity is a proof, not an ansatz. The answer prints lambda with the
// integrand's OWN radical spelling for every R_j, so its branch is right on every component of the
// domain. This is the argument of tryIntegrateTrigRadicalQuotientSplit (the radical of a quotient),
// generalized from one radical to a product of radicals with different monomial radicands.
//
// RECOGNITION (exact; the route declines when unsure).
//   - All trig calls whose argument contains the variable must have ONE argument theta (identical as an
//     expression).
//   - A radical factor is sqrt(M) or M^p with p a non-integer rational literal and M containing the
//     variable. EVERY such radicand must be a trig monomial; a sum (sqrt(a + b*tan(x))), a call that is
//     not one of the six circular functions or a power of the bare variable makes the route decline. A
//     power M^e whose exponent is not a numeric literal, with M containing the variable, also declines.
//   - GATE: at least two radical factors whose monomials differ (a_j, b_j) != (a_k, b_k). A single
//     radical, or several radicals that are the same monomial up to a constant, are other routes'
//     (the exact core and constant-ratio-square-radicand) and decline here.
//   - Already-normalized integrands (every radical a bare sin(theta)^p or cos(theta)^p with p > 0, at
//     most one of each) decline, so the inner integration of G cannot re-enter this route.
//   - The combined exponents must leave at most one radical: A or B an integer (see tmrnAnalyze).
//
// WHERE CHECKED. The shape tests are syntactic on the parse tree. The inner antiderivative H is
// accepted as EXACT proof only through innerOutcomeEvidenceFor (a verified Success, or a pair
// certified by the field certificates), and even then a decisive Mismatch of the finished answer
// against the integrand by verifyRenderedAnswerNumeric vetoes it. Without that evidence the answer is
// returned only on a rendered Match. A decline is "not handled", never a verdict about the integral.
//
// The route is wired LAST into the substitutionRoutes of integration_special_candidates.go.

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// tmrnMaxRadicalIndex bounds the numerator and denominator of a radical exponent and of an integer
// power inside a radicand, so the combined exponents A and B stay small.
const tmrnMaxRadicalIndex = 99

// tmrnRadical is a recognized radical factor R = M^p of the integrand.
type tmrnRadical struct {
	f     ast.Expr // the factor as spelled in the integrand
	inDen bool
	p     *big.Rat // the literal exponent of the factor
	pe    *big.Rat // the effective exponent: p in a numerator, -p in a denominator
	c     ast.Expr // the x-free part of the radicand (nil when it is 1)
	a, b  int64    // radicand = c * sin(theta)^a * cos(theta)^b
	bare  bool     // radicand is exactly sin(theta) or cos(theta), with c = 1
}

// tmrnTrigExponents is the (a, b) with T(theta) = sin(theta)^a * cos(theta)^b.
func tmrnTrigExponents(name string) (a, b int64, ok bool) {
	switch name {
	case "sin":
		return 1, 0, true
	case "cos":
		return 0, 1, true
	case "tan":
		return 1, -1, true
	case "cot":
		return -1, 1, true
	case "sec":
		return 0, -1, true
	case "csc":
		return -1, 0, true
	}
	return 0, 0, false
}

// tmrnThetaOf collects the arguments of the circular trig calls (sin, cos, tan, cot, sec, csc) whose
// argument contains the variable. It returns the common argument, or false when there is none or two
// differ.
func tmrnThetaOf(e ast.Expr, variable string) (ast.Expr, bool) {
	var theta ast.Expr
	var thetaText string
	ok := true
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if n == nil || !ok {
			return
		}
		switch v := n.(type) {
		case *ast.CallExpr:
			if v.Callee != nil && len(v.Args) == 1 {
				if _, _, isTrig := tmrnTrigExponents(strings.ToLower(v.Callee.Name)); isTrig && containsVariable(v.Args[0], variable) {
					text := strings.TrimSpace(formatExpr(v.Args[0]))
					if theta == nil {
						theta, thetaText = v.Args[0], text
					} else if text != thetaText {
						ok = false
						return
					}
				}
			}
			for _, a := range v.Args {
				walk(a)
			}
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		}
	}
	walk(e)
	if !ok || theta == nil {
		return nil, false
	}
	return theta, true
}

// tmrnRadicalParts recognizes sqrt(M) and M^p, M containing the variable and p a non-integer rational
// literal. isRadical is false for every other factor. bad is true when f is M^e with M containing the
// variable and e either not a numeric literal or too large: the route declines on such a factor.
func tmrnRadicalParts(f ast.Expr, variable string) (m ast.Expr, p *big.Rat, isRadical, bad bool) {
	switch e := f.(type) {
	case *ast.CallExpr:
		if e.Callee != nil && strings.EqualFold(e.Callee.Name, "sqrt") && len(e.Args) == 1 {
			if !containsVariable(e.Args[0], variable) {
				return nil, nil, false, false
			}
			return e.Args[0], big.NewRat(1, 2), true, false
		}
	case *ast.BinaryExpr:
		if e.Op != ast.BinaryPow || !containsVariable(e.Left, variable) {
			return nil, nil, false, false
		}
		r, ok := extractNumericConstant(e.Right)
		if !ok {
			// x-dependent base with a symbolic exponent: not a rational-literal radical.
			return nil, nil, false, true
		}
		if r.IsInt() {
			return nil, nil, false, false
		}
		if !r.Num().IsInt64() || !r.Denom().IsInt64() ||
			r.Num().Int64() > tmrnMaxRadicalIndex || r.Num().Int64() < -tmrnMaxRadicalIndex ||
			r.Denom().Int64() > tmrnMaxRadicalIndex {
			return nil, nil, false, true
		}
		return e.Left, r, true, false
	}
	return nil, nil, false, false
}

// tmrnParseMonomial decomposes a radicand into c * sin(theta)^a * cos(theta)^b. It reports false when
// the radicand is not a product of an x-free factor and integer powers of circular trig calls.
func tmrnParseMonomial(m ast.Expr, variable string) (c ast.Expr, a, b int64, bare, ok bool) {
	nums, dens, sign := collectMulFactors(cloneExprAST(m))
	var cNum, cDen []ast.Expr
	var trigFactors int
	var single string
	add := func(f ast.Expr, inDen bool) bool {
		if !containsVariable(f, variable) {
			if inDen {
				cDen = append(cDen, f)
			} else {
				cNum = append(cNum, f)
			}
			return true
		}
		base, n := f, int64(1)
		if bin, isBin := f.(*ast.BinaryExpr); isBin && bin.Op == ast.BinaryPow {
			r, okR := extractNumericConstant(bin.Right)
			if !okR || !r.IsInt() || !r.Num().IsInt64() {
				return false
			}
			n = r.Num().Int64()
			if n == 0 || n > tmrnMaxRadicalIndex || n < -tmrnMaxRadicalIndex {
				return false
			}
			base = bin.Left
		}
		call, isCall := base.(*ast.CallExpr)
		if !isCall || call.Callee == nil || len(call.Args) != 1 {
			return false
		}
		name := strings.ToLower(call.Callee.Name)
		ta, tb, isTrig := tmrnTrigExponents(name)
		if !isTrig || !containsVariable(call.Args[0], variable) {
			return false
		}
		if inDen {
			n = -n
		}
		a += ta * n
		b += tb * n
		trigFactors++
		single = name
		if n != 1 {
			single = ""
		}
		return true
	}
	for _, f := range nums {
		if !add(f, false) {
			return nil, 0, 0, false, false
		}
	}
	for _, f := range dens {
		if !add(f, true) {
			return nil, 0, 0, false, false
		}
	}
	if trigFactors == 0 || (a == 0 && b == 0) {
		return nil, 0, 0, false, false
	}
	if len(cNum) > 0 || len(cDen) > 0 || sign < 0 {
		var cc ast.Expr = multiplyExprs(cNum)
		if len(cDen) > 0 {
			cc = ast.NewDiv(cc, multiplyExprs(cDen))
		}
		if sign < 0 {
			cc = ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), cc)
		}
		c = cc
	}
	bare = c == nil && trigFactors == 1 && (single == "sin" || single == "cos")
	return c, a, b, bare, true
}

// tmrnTrigPowerFactor appends sin(theta)^|e| or cos(theta)^|e| (name) for the rational exponent e to
// the numerator (e > 0) or the denominator (e < 0) list; e = 0 appends nothing.
func tmrnTrigPowerFactor(name string, theta ast.Expr, e *big.Rat, num, den *[]ast.Expr) {
	switch e.Sign() {
	case 0:
		return
	case 1:
		*num = append(*num, crsrRatPower(ast.NewCall(name, cloneExprAST(theta)), e))
	default:
		*den = append(*den, crsrRatPower(ast.NewCall(name, cloneExprAST(theta)), new(big.Rat).Neg(e)))
	}
}

// tmrnPlan is the analysis of an integrand the route can normalize: the radical factors, the other
// factors, and the combined exponents.
type tmrnPlan struct {
	theta            ast.Expr
	sign             int
	rads             []tmrnRadical
	restNum, restDen []ast.Expr
	bigA, bigB       *big.Rat // N = prod c_j^(pe_j) * sin^A * cos^B
	normNum, normDen []ast.Expr
}

// tmrnAnalyze decides, syntactically on the parse tree, whether the route applies, and builds the
// normalized factor N. It returns false for every integrand the route must leave alone (see the file
// comment); it never integrates anything.
func tmrnAnalyze(expr ast.Expr, variable string) (*tmrnPlan, bool) {
	if expr == nil || variable == "" || !containsTrigCall(expr) {
		return nil, false
	}
	theta, ok := tmrnThetaOf(expr, variable)
	if !ok {
		return nil, false
	}

	nums, dens, sign := collectMulFactors(cloneExprAST(expr))
	plan := &tmrnPlan{theta: theta, sign: sign}
	classify := func(f ast.Expr, inDen bool) bool {
		m, p, isRad, bad := tmrnRadicalParts(f, variable)
		if bad {
			return false
		}
		if !isRad {
			if inDen {
				plan.restDen = append(plan.restDen, f)
			} else {
				plan.restNum = append(plan.restNum, f)
			}
			return true
		}
		c, a, b, bare, okM := tmrnParseMonomial(m, variable)
		if !okM {
			return false
		}
		pe := new(big.Rat).Set(p)
		if inDen {
			pe.Neg(pe)
		}
		plan.rads = append(plan.rads, tmrnRadical{f: f, inDen: inDen, p: p, pe: pe, c: c, a: a, b: b, bare: bare})
		return true
	}
	for _, f := range nums {
		if !classify(f, false) {
			return nil, false
		}
	}
	for _, f := range dens {
		if !classify(f, true) {
			return nil, false
		}
	}
	rads := plan.rads

	// GATE: two radicals with different monomials.
	different := false
	for i := 1; i < len(rads); i++ {
		if rads[i].a != rads[0].a || rads[i].b != rads[0].b {
			different = true
			break
		}
	}
	if !different {
		return nil, false
	}
	// Already normalized: every radical a bare sin(theta)^p or cos(theta)^p with p > 0, one of each.
	normalized := true
	seen := map[[2]int64]bool{}
	for _, r := range rads {
		key := [2]int64{r.a, r.b}
		if !r.bare || r.p.Sign() <= 0 || seen[key] {
			normalized = false
			break
		}
		seen[key] = true
	}
	if normalized {
		return nil, false
	}

	// Combined exponents A, B and the constants prod c_j^(+-p_j).
	plan.bigA, plan.bigB = new(big.Rat), new(big.Rat)
	for _, r := range rads {
		plan.bigA.Add(plan.bigA, new(big.Rat).Mul(r.pe, big.NewRat(r.a, 1)))
		plan.bigB.Add(plan.bigB, new(big.Rat).Mul(r.pe, big.NewRat(r.b, 1)))
		if r.c == nil {
			continue
		}
		if r.pe.Sign() > 0 {
			plan.normNum = append(plan.normNum, crsrRatPower(r.c, r.pe))
		} else {
			plan.normDen = append(plan.normDen, crsrRatPower(r.c, new(big.Rat).Neg(r.pe)))
		}
	}
	tmrnTrigPowerFactor("sin", theta, plan.bigA, &plan.normNum, &plan.normDen)
	tmrnTrigPowerFactor("cos", theta, plan.bigB, &plan.normNum, &plan.normDen)

	// The normalization pays only when it LEAVES AT MOST ONE RADICAL: sin^A*cos^B with A or B an
	// integer is a single radical (sin^A or cos^B) times a trig polynomial, which the pipeline
	// integrates in a fraction of a second, whereas with both A and B non-integer the image still has
	// two independent radicals and nothing has been reduced. Measured on the 100 RUBI 4.1-4.3 sin/cos/
	// tan/sec/csc rows with two radicals of different monomials: every row whose image has an integer
	// exponent that printed "Non-elementary integral" is now answered (in under 2 s), while the
	// both-non-integer rows ((c sin)^p/(d cos)^q, (a sin)^p (b sec)^q, ...) are unchanged for the
	// pipeline and the failed inner call cost them 1.5 to 3 times their previous time. They are left to
	// the existing routes. A decline is "not handled", never a verdict.
	if !plan.bigA.IsInt() && !plan.bigB.IsInt() {
		return nil, false
	}

	// The normalized image is a constant times sin^A*cos^B whenever the other factors are constants
	// and integer powers of circular trig calls of theta; for an affine theta that integral is
	// elementary only under Chebyshev's condition (tmrnSinCosPowerMayBeElementary). Where it fails the
	// inner pipeline can spend minutes deciding that no elementary answer exists, and this route could
	// not use any special-function answer it found (those belong to the dedicated routes), so it
	// declines without the inner call. A decline is "not handled", never a verdict.
	if astIsAffineInVar(theta, variable) {
		totalA, totalB := new(big.Rat).Set(plan.bigA), new(big.Rat).Set(plan.bigB)
		pure := true
		addRest := func(list []ast.Expr, inDen bool) {
			for _, f := range list {
				if !containsVariable(f, variable) {
					continue
				}
				_, a, b, _, okM := tmrnParseMonomial(f, variable)
				if !okM {
					pure = false
					return
				}
				if inDen {
					a, b = -a, -b
				}
				totalA.Add(totalA, big.NewRat(a, 1))
				totalB.Add(totalB, big.NewRat(b, 1))
			}
		}
		addRest(plan.restNum, false)
		addRest(plan.restDen, true)
		if pure && !tmrnSinCosPowerMayBeElementary(totalA, totalB) {
			return nil, false
		}
	}
	return plan, true
}

// tryIntegrateTrigMonomialRadicalNormalization integrates a product of radicals of different trig
// monomials by writing it as a locally constant multiple of one normalized sin^A*cos^B integrand (see
// the file comment for the theorem).
func tryIntegrateTrigMonomialRadicalNormalization(expr ast.Expr, variable string, exactProof *bool) (string, bool) {
	if exactProof != nil {
		*exactProof = false
	}
	plan, ok := tmrnAnalyze(expr, variable)
	if !ok {
		return "", false
	}

	// G = sign * rest * N.
	gNum := append(append([]ast.Expr(nil), plan.restNum...), cloneExprList(plan.normNum)...)
	gDen := append(append([]ast.Expr(nil), plan.restDen...), cloneExprList(plan.normDen)...)
	if plan.sign < 0 {
		gNum = append([]ast.Expr{ast.NewNumberLiteral(big.NewRat(-1, 1))}, gNum...)
	}
	innerExpr := crsrAssembleQuotient(gNum, gDen)
	innerText := strings.TrimSpace(formatExpr(innerExpr))
	integrandText := strings.TrimSpace(formatExpr(expr))
	if innerText == "" || innerText == integrandText {
		return "", false
	}

	// lambda = (prod_num R / prod_den R) / N, spelled with the integrand's own radicals.
	var lamNum, lamDen []ast.Expr
	for _, r := range plan.rads {
		if r.inDen {
			lamDen = append(lamDen, cloneExprAST(r.f))
		} else {
			lamNum = append(lamNum, cloneExprAST(r.f))
		}
	}
	lamNum = append(lamNum, cloneExprList(plan.normDen)...)
	lamDen = append(lamDen, cloneExprList(plan.normNum)...)
	lambda := crsrAssembleQuotient(lamNum, lamDen)

	params := collectFreeParams(expr, variable)
	outcome, err := integrateInnerOutcome(innerText, variable, params)
	if err != nil || outcome == nil {
		return "", false
	}
	formatted := strings.TrimSpace(outcome.Formatted)
	if formatted == "" || isNonElementaryOutputString(formatted) || strings.Contains(strings.ToLower(formatted), "non-elementary") {
		reportInnerEvidenceDecline("trig-monomial-radical-normalization", "inner integration produced no formula", innerText)
		return "", false
	}
	innerAnti, perr := parseStandaloneExpr(formatted)
	if perr != nil || innerAnti == nil {
		reportInnerEvidenceDecline("trig-monomial-radical-normalization", "inner formula is not readable", innerText)
		return "", false
	}
	// Only ELEMENTARY inner answers are transported: an elliptic or hypergeometric antiderivative of
	// the normalized radical is a correct answer for it, but the dedicated routes own those.
	if !astCallsWithin(innerAnti, crsrElementaryCalls...) {
		reportInnerEvidenceDecline("trig-monomial-radical-normalization", "inner answer is not elementary", innerText)
		return "", false
	}
	exact, why := innerOutcomeEvidenceFor(innerText, variable, outcome)

	answer := strings.TrimSpace(formatExpr(ast.NewMul(lambda, innerAnti)))
	if answer == "" {
		return "", false
	}
	verdict := verifyRenderedAnswerNumeric(integrandText, answer, variable)
	if verdict == renderedMismatch {
		reportInnerEvidenceDecline("trig-monomial-radical-normalization", "assembled answer refuted numerically", innerText)
		return "", false
	}
	if exact {
		if exactProof != nil {
			*exactProof = true
		}
		return answer, true
	}
	if verdict == renderedMatch {
		return answer, true
	}
	reportInnerEvidenceDecline("trig-monomial-radical-normalization", why, innerText)
	return "", false
}

// tmrnSinCosPowerMayBeElementary applies Chebyshev's theorem on binomial differentials to
// integral sin(t)^A cos(t)^B dt = integral u^A (1-u^2)^((B-1)/2) du, u = sin(t) (the form
// x^m (a + b x^n)^p with m = A, n = 2, p = (B-1)/2): for rational A, B the integral is elementary
// only if p, (m+1)/n or (m+1)/n + p is an integer, i.e. A is an odd integer, B is an odd integer or
// A+B is an even integer. It returns false only when all three fail.
func tmrnSinCosPowerMayBeElementary(a, b *big.Rat) bool {
	isOddInt := func(r *big.Rat) bool { return r.IsInt() && r.Num().Bit(0) == 1 }
	if isOddInt(a) || isOddInt(b) {
		return true
	}
	sum := new(big.Rat).Add(a, b)
	return sum.IsInt() && sum.Num().Bit(0) == 0
}

// cloneExprList deep-copies a factor list.
func cloneExprList(list []ast.Expr) []ast.Expr {
	out := make([]ast.Expr, len(list))
	for i, e := range list {
		out[i] = cloneExprAST(e)
	}
	return out
}

// astIsAffineInVar reports whether e is a*variable + b with a, b free of the variable. It is
// deliberately conservative: anything it cannot see through is rejected, which costs coverage
// rather than correctness.
func astIsAffineInVar(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.NumberLiteral, *ast.ComplexLiteral:
		return true
	case *ast.Symbol:
		return n != nil
	case *ast.UnaryExpr:
		return n != nil && astIsAffineInVar(n.Expr, variable)
	case *ast.BinaryExpr:
		if n == nil {
			return false
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			return astIsAffineInVar(n.Left, variable) && astIsAffineInVar(n.Right, variable)
		case ast.BinaryMul:
			lv := astMentionsVar(n.Left, variable)
			rv := astMentionsVar(n.Right, variable)
			if lv && rv {
				return false // variable appears in both factors: degree >= 2
			}
			return astIsAffineInVar(n.Left, variable) && astIsAffineInVar(n.Right, variable)
		case ast.BinaryDiv:
			// variable may occur only in the numerator.
			return !astMentionsVar(n.Right, variable) && astIsAffineInVar(n.Left, variable)
		}
		return false
	}
	return false
}

// astMentionsVar reports whether the named variable occurs anywhere in e.
func astMentionsVar(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.Symbol:
		return n != nil && n.Name == variable
	case *ast.UnaryExpr:
		return n != nil && astMentionsVar(n.Expr, variable)
	case *ast.BinaryExpr:
		return n != nil && (astMentionsVar(n.Left, variable) || astMentionsVar(n.Right, variable))
	case *ast.CallExpr:
		if n == nil {
			return false
		}
		for _, a := range n.Args {
			if astMentionsVar(a, variable) {
				return true
			}
		}
	}
	return false
}
