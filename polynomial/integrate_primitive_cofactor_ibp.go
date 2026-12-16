package polynomial

import (
	"math/big"
	"strconv"
	"strings"

	"ferratica/ast"
)

// tryIntegratePrimitiveCofactorIBP is the LAST-RESORT general integration-by-parts
// reduction for integrands carrying one or more primitive-extension factors
// w ∈ {arcsin, arccos, arctan, ..., asinh, ..., log}:
//
//	∫ f·w dx = w·V − ∫ V·w' dx,   V = ∫f dx.
//
// It generalizes the two mid-cascade IBP routes (tryIntegrateInverseTrigTimesAlgebraicIBP:
// single w, sqrt-quadratic cofactor; tryIntegrateInverseTrigTimesRationalIBP: single w,
// rational cofactor) to the shapes the RUBI audit shows declining (Ferratica-822g):
//
//   - MULTIPLE primitive factors: ∫arcsin(x)·log(x) dx — peeling w = arcsin leaves
//     V = ∫log = x·log(x)−x, and the remainder ∫V/√(1−x²) re-enters this reduction one
//     level deeper for its log factor;
//   - non-quadratic radical cofactors: ∫x³·arcsin(x)/√(1−x⁴) dx (V = −√(1−x⁴)/2);
//   - non-rational towers: ∫log(sin x)/(1+sin x) dx (V = −cos x/(1+sin x), remainder
//     ∫V·cot x is a plain trig integral).
//
// Recursion is through the full IntegrateString pipeline (so each sub-integral gets every
// route), bounded by request-local depth and structural-work caps. The construction is exact whenever V and the
// remainder are (both come from the pipeline); the emitted result must additionally pass
// the branch-safe numeric derivative check, so a wrong sub-result cannot escape. Placed at
// the final would-be "Non-elementary integral" point, it can never preempt a path that
// already succeeds.
type primitiveCofactorCandidate struct {
	factorIndex int
	primitive   ast.Expr
	power       int
}

// matchPrimitiveCofactorCandidate recognizes w(u) and positive integral powers w(u)^n.
// A power is kept as one primitive-extension monomial: expanding it into repeated factors
// would lose the degree that drives Bronstein's IntegratePrimitivePolynomial recurrence.
func matchPrimitiveCofactorCandidate(expr ast.Expr, variable string) (ast.Expr, int, bool) {
	if call, ok := expr.(*ast.CallExpr); ok && call != nil && call.Callee != nil && len(call.Args) == 1 &&
		inverseTrigLogFuncNames[strings.ToLower(strings.TrimSpace(call.Callee.Name))] &&
		containsVariable(call, variable) {
		return call, 1, true
	}
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow {
		return nil, 0, false
	}
	call, ok := pow.Left.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 ||
		!inverseTrigLogFuncNames[strings.ToLower(strings.TrimSpace(call.Callee.Name))] ||
		!containsVariable(call, variable) {
		return nil, 0, false
	}
	exponent, ok := evalNumericRationalConstant(pow.Right)
	if !ok || exponent == nil || !exponent.IsInt() || exponent.Sign() <= 0 || !exponent.Num().IsInt64() {
		return nil, 0, false
	}
	n64 := exponent.Num().Int64()
	if int64(int(n64)) != n64 {
		return nil, 0, false
	}
	return call, int(n64), true
}

func primitivePowerString(primitive string, power int) string {
	if power <= 0 {
		return "1"
	}
	if power == 1 {
		return "(" + primitive + ")"
	}
	return "(" + primitive + ")^" + strconv.Itoa(power)
}

// primitiveDerivativeForIBP returns the algebraic derivative of a primitive generator.
// For arcsec/arccsc the real branch derivative contains |u|.  Writing |u| as sqrt(u^2)
// keeps the sign carrier explicit while remaining in the algebraic coefficient field used
// by the recurrence; dropping it would reverse branches on u < 0.
func primitiveDerivativeForIBP(primitive ast.Expr, variable string) (string, bool) {
	formal, carrier, ok := primitiveDerivativeForIBPParts(primitive, variable)
	if !ok {
		return "", false
	}
	if carrier == "1" {
		return formal, true
	}
	return "(" + carrier + ")*(" + formal + ")", true
}

// primitiveDerivativeForIBPParts separates a locally constant real-branch carrier from
// the formal algebraic derivative.  For arcsec/arccsc,
//
//	D arcsec(u) = (u/sqrt(u^2)) * u'/(u*sqrt(u^2-1)).
//
// The first factor is constant on every interval avoiding u=0.  Keeping it outside the
// algebraic coefficient integrals prevents sqrt(u^2) from obscuring exact cancellations.
func primitiveDerivativeForIBPParts(primitive ast.Expr, variable string) (formal, carrier string, ok bool) {
	call, ok := primitive.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return "", "", false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if name != "arcsec" && name != "asec" && name != "arccsc" && name != "acsc" {
		derivative, err := DifferentiateString(formatExpr(primitive), variable)
		derivative = strings.TrimSpace(derivative)
		return derivative, "1", err == nil && derivative != ""
	}
	arg := strings.TrimSpace(formatExpr(call.Args[0]))
	if arg == "" {
		return "", "", false
	}
	argPrime, err := DifferentiateString(arg, variable)
	if err != nil || strings.TrimSpace(argPrime) == "" {
		return "", "", false
	}
	sign := ""
	if name == "arccsc" || name == "acsc" {
		sign = "-"
	}
	formal = sign + "(" + argPrime + ")/((" + arg + ")*sqrt((" + arg + ")^2-1))"
	carrier = "(" + arg + ")/sqrt((" + arg + ")^2)"
	return formal, carrier, true
}

func constantCarrierPowerString(carrier string, power int) string {
	if carrier == "" || carrier == "1" {
		return "1"
	}
	if power < 0 {
		power = -power
	}
	// The only nontrivial carrier currently produced is u/sqrt(u^2), whose square is 1
	// on every branch interval.  Reduce powers before formatting to keep the certificate
	// compact and preserve inverse carriers (sigma^-1 = sigma).
	power %= 2
	if power == 0 {
		return "1"
	}
	if power == 1 {
		return "(" + carrier + ")"
	}
	return "(" + carrier + ")^" + strconv.Itoa(power)
}

// primitiveDerivativeMultiple integrates A*w^n immediately when A/D(w) is a differential
// constant.  This is the leading constant-coefficient case of limited integration and is
// especially important when the constant is a branch carrier such as sqrt(x^2)/x: it is
// locally constant on every interval avoiding the branch point even though it is not a
// literal rational number.
func primitiveDerivativeMultiple(
	primitive ast.Expr,
	power int,
	cofactor string,
	variable string,
) (string, bool) {
	if primitive == nil || power < 1 || strings.TrimSpace(cofactor) == "" {
		return "", false
	}
	primitiveStr := strings.TrimSpace(formatExpr(primitive))
	primitivePrime, ok := primitiveDerivativeForIBP(primitive, variable)
	if primitiveStr == "" || !ok {
		return "", false
	}
	ratio, ok := differentialConstantRatio(cofactor, primitivePrime, variable)
	if !ok {
		return "", false
	}
	return "(" + ratio + ")/(" + strconv.Itoa(power+1) + ")*" +
		primitivePowerString(primitiveStr, power+1), true
}

// differentialConstantRatio returns num/den when its exact derivative simplifies to zero, that is,
// when the two are proportional up to a (locally) constant factor. "Not proved" reads false.
func differentialConstantRatio(num, den, variable string) (string, bool) {
	ratio, err := SimplifyString("("+num+")/("+den+")", variable)
	if err != nil || strings.TrimSpace(ratio) == "" {
		return "", false
	}
	ratioPrime, err := DifferentiateString(ratio, variable)
	if err != nil || strings.TrimSpace(ratioPrime) == "" {
		return "", false
	}
	ratioPrime, err = SimplifyString(ratioPrime, variable)
	if err != nil || strings.TrimSpace(ratioPrime) != "0" {
		return "", false
	}
	return ratio, true
}

// integratePrimitivePowerCofactor applies Bronstein's primitive-polynomial degree
// reduction to A*w^n.  At degree m it computes the limited-integration decomposition
//
//	A = D(b) + c*D(w),
//
// then uses
//
//	integral A*w^m = b*w^m + c*w^(m+1)/(m+1)
//	                 - m*integral b*D(w)*w^(m-1).
//
// The primitive degree strictly decreases, so the recurrence terminates.  Every coefficient
// integral is delegated to the exact integration pipeline and the caller verifies the final
// result by differentiation.
func integratePrimitivePowerCofactor(
	primitive ast.Expr,
	power int,
	cofactor string,
	variable string,
	work *integrationRouteWork,
) (string, bool) {
	if primitive == nil || power < 1 || strings.TrimSpace(cofactor) == "" {
		return "", false
	}
	primitiveStr := strings.TrimSpace(formatExpr(primitive))
	primitivePrime, carrier, ok := primitiveDerivativeForIBPParts(primitive, variable)
	if primitiveStr == "" || !ok {
		return "", false
	}

	current := strings.TrimSpace(cofactor)
	carrierPower := 0
	pureByParts := true
	terms := make([]string, 0, power+1)
	for degree := power; degree >= 1; degree-- {
		V, ok := integrateStringWithStructuralWork(current, variable, work)
		if !ok {
			return "", false
		}
		b := V
		c := big.NewRat(0, 1)
		if vAST, err := parseStandaloneExpr(V); err == nil && vAST != nil && exprHasNonAlgebraicCall(vAST) {
			var splitOK bool
			b, c, splitOK = splitSamePrimitiveLinearPartWithDerivative(vAST, primitive, variable, primitivePrime)
			if !splitOK {
				if expanded, expandErr := ExpandString(V, variable); expandErr == nil && strings.TrimSpace(expanded) != "" {
					if expandedAST, parseErr := parseStandaloneExpr(expanded); parseErr == nil && expandedAST != nil {
						b, c, splitOK = splitSamePrimitiveLinearPartWithDerivative(
							expandedAST, primitive, variable, primitivePrime,
						)
					}
				}
			}
			if !splitOK {
				return "", false
			}
		}
		b = strings.TrimSpace(b)
		carrierFactor := constantCarrierPowerString(carrier, carrierPower)
		if b != "" && b != "0" {
			terms = append(terms, "("+carrierFactor+")*("+b+")*"+primitivePowerString(primitiveStr, degree))
		}
		if c.Sign() != 0 {
			pureByParts = false
			coeff := new(big.Rat).Quo(c, big.NewRat(int64(degree+1), 1))
			constantCarrier := constantCarrierPowerString(carrier, carrierPower-1)
			terms = append(terms, "("+constantCarrier+")*("+coeff.RatString()+")*"+
				primitivePowerString(primitiveStr, degree+1))
		}
		if b == "" || b == "0" {
			current = "0"
		} else {
			current = "-(" + strconv.Itoa(degree) + ")*(" + b + ")*(" + primitivePrime + ")"
		}
		carrierPower++
	}

	if current != "0" {
		// With c = 0 and power 1 this is the remainder of an ordinary by-parts step: -V*D(w), up to the
		// locally constant carrier that primitivePrime leaves out.
		var base string
		if power == 1 && pureByParts {
			base, ok = work.integratePrimitiveIBPRemainder(current, cofactor, primitivePrime, variable)
		} else {
			base, ok = integrateStringWithStructuralWork(current, variable, work)
		}
		if !ok {
			return "", false
		}
		if strings.TrimSpace(base) != "" && strings.TrimSpace(base) != "0" {
			terms = append(terms, "("+constantCarrierPowerString(carrier, carrierPower)+")*("+base+")")
		}
	}
	if len(terms) == 0 {
		return "0", true
	}
	return strings.Join(terms, " + "), true
}

// rationalizeSqrtConjugateDenominators rewrites every quotient N/(a + s) whose denominator
// is a two-term sum with exactly one term s = m·√R (m and a √-free) into the conjugate form
// N·(a − s)/(a² − m²·R), recursively over the AST. The transform is an exact identity; it
// exposes the plain algebraic form behind substitution images such as −x⁴/(2 − 2·√(1−x⁴))
// = −1/2 − √(1−x⁴)/2 once the caller re-simplifies. Returns changed=false when nothing
// matched.
func rationalizeSqrtConjugateDenominators(e ast.Expr) (ast.Expr, bool) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		inner, changed := rationalizeSqrtConjugateDenominators(n.Expr)
		if !changed {
			return e, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, true
	case *ast.CallExpr:
		changedAny := false
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			na, ch := rationalizeSqrtConjugateDenominators(a)
			args[i] = na
			changedAny = changedAny || ch
		}
		if !changedAny {
			return e, false
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}, true
	case *ast.BinaryExpr:
		left, chL := rationalizeSqrtConjugateDenominators(n.Left)
		right, chR := rationalizeSqrtConjugateDenominators(n.Right)
		out := &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}
		if n.Op != ast.BinaryDiv {
			return out, chL || chR
		}
		a, s, m, R, ok := splitSqrtConjugateSum(right)
		if !ok {
			return out, chL || chR
		}
		conj := &ast.BinaryExpr{Op: ast.BinarySub, Left: a, Right: s}
		mSq := &ast.BinaryExpr{Op: ast.BinaryMul, Left: m, Right: m}
		newDen := &ast.BinaryExpr{
			Op:    ast.BinarySub,
			Left:  &ast.BinaryExpr{Op: ast.BinaryMul, Left: a, Right: a},
			Right: &ast.BinaryExpr{Op: ast.BinaryMul, Left: mSq, Right: R},
		}
		newNum := &ast.BinaryExpr{Op: ast.BinaryMul, Left: left, Right: conj}
		return &ast.BinaryExpr{Op: ast.BinaryDiv, Left: newNum, Right: newDen}, true
	default:
		return e, false
	}
}

// splitSqrtConjugateSum matches den = a + m·√R where exactly one additive term carries a
// radical (m·√R, m √-free) and a is the sum of the remaining √-free terms (possibly several
// uncollected ones, e.g. x⁴ + 1 − x⁴ − 2·√(1−x⁴) + 1). Returns the √-free part a, the full
// radical term s = m·√R as it appears in the sum, the coefficient m, and the radicand R.
func splitSqrtConjugateSum(den ast.Expr) (a, s, m, R ast.Expr, ok bool) {
	terms := collectAddTerms(den)
	if len(terms) < 2 {
		return nil, nil, nil, nil, false
	}
	var freeTerms []ast.Expr
	for _, term := range terms {
		if !exprContainsSqrtCall(term) {
			freeTerms = append(freeTerms, term)
			continue
		}
		coeff, radicand, okSplit := splitSingleSqrtMultiple(term)
		if !okSplit || s != nil {
			return nil, nil, nil, nil, false // unsupported radical shape or a second radical term
		}
		s, m, R = term, coeff, radicand
	}
	if s == nil || len(freeTerms) == 0 {
		return nil, nil, nil, nil, false
	}
	a = freeTerms[0]
	for _, t := range freeTerms[1:] {
		a = &ast.BinaryExpr{Op: ast.BinaryAdd, Left: a, Right: t}
	}
	return a, s, m, R, true
}

// splitSingleSqrtMultiple matches term = m·sqrt(R) with m √-free (any factor order, unary
// minus folded into m). Returns m and R.
func splitSingleSqrtMultiple(term ast.Expr) (ast.Expr, ast.Expr, bool) {
	neg := false
	for {
		u, isU := term.(*ast.UnaryExpr)
		if !isU || u.Op != ast.UnaryMinus {
			break
		}
		neg = !neg
		term = u.Expr
	}
	var factors []ast.Expr
	collectMulFactorsSimple(term, &factors)
	var coeffs []ast.Expr
	var radicand ast.Expr
	for _, f := range factors {
		if call, isCall := f.(*ast.CallExpr); isCall && call.Callee != nil &&
			strings.ToLower(call.Callee.Name) == "sqrt" && len(call.Args) == 1 {
			if radicand != nil {
				return nil, nil, false // more than one radical factor
			}
			radicand = call.Args[0]
			continue
		}
		if exprContainsSqrtCall(f) {
			return nil, nil, false
		}
		coeffs = append(coeffs, f)
	}
	if radicand == nil {
		return nil, nil, false
	}
	m := multiplyExprs(coeffs)
	if neg {
		m = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: m}
	}
	return m, radicand, true
}

// countSqrtCalls counts sqrt call nodes in the expression (nested occurrences included).
func countSqrtCalls(e ast.Expr) int {
	switch n := e.(type) {
	case *ast.CallExpr:
		c := 0
		if n.Callee != nil && strings.ToLower(n.Callee.Name) == "sqrt" {
			c++
		}
		for _, a := range n.Args {
			c += countSqrtCalls(a)
		}
		return c
	case *ast.UnaryExpr:
		return countSqrtCalls(n.Expr)
	case *ast.BinaryExpr:
		return countSqrtCalls(n.Left) + countSqrtCalls(n.Right)
	}
	return 0
}

func tryIntegratePrimitiveCofactorIBPWithWork(expr ast.Expr, variable string, work *integrationRouteWork) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	if work == nil || !work.enterPrimitiveIBP() {
		return "", false
	}
	defer work.leavePrimitiveIBP()
	// Parameter-free scope (see exprHasSymbolsOtherThan).
	if exprHasSymbolsOtherThan(expr, variable) {
		return "", false
	}
	numFactors, denFactors, sign := collectMulFactors(expr)
	neg := sign < 0

	var candidates []primitiveCofactorCandidate
	for i, f := range numFactors {
		if primitive, power, ok := matchPrimitiveCofactorCandidate(f, variable); ok {
			candidates = append(candidates, primitiveCofactorCandidate{
				factorIndex: i,
				primitive:   primitive,
				power:       power,
			})
		}
	}
	if len(candidates) == 0 {
		return "", false
	}

	exprStr := strings.TrimSpace(formatExpr(expr))
	if exprStr == "" {
		return "", false
	}
	integrandStr := exprStr
	if neg {
		integrandStr = "-(" + exprStr + ")"
	}

	for _, candidate := range candidates {
		idx := candidate.factorIndex
		w := candidate.primitive
		// Primitive arguments carrying MULTIPLE radicals (e.g. arcsin(√(1+x)−√x)) produce
		// w' and remainder integrals over nested-radical towers with prohibitive exact
		// arithmetic — and such shapes sit behind quick-decline degree guards
		// (TestInverseTrigNestedRadical_DeclinesHardVariants asserts they decline in
		// seconds). None of the shapes this route rescues need more than one radical in
		// the argument.
		if call, isCall := w.(*ast.CallExpr); isCall && len(call.Args) == 1 &&
			countSqrtCalls(call.Args[0]) >= 2 {
			continue
		}
		wStr := strings.TrimSpace(formatExpr(w))
		if wStr == "" {
			continue
		}

		var rest []ast.Expr
		for i, f := range numFactors {
			if i != idx {
				rest = append(rest, f)
			}
		}
		fExpr := multiplyExprs(rest)
		if len(denFactors) > 0 {
			fExpr = &ast.BinaryExpr{Op: ast.BinaryDiv, Left: fExpr, Right: multiplyExprs(denFactors)}
		}
		// A constant cofactor means ∫c·w, which the primitive-extension core already
		// handles; nothing to rescue here.
		if !containsVariable(fExpr, variable) {
			continue
		}
		fStr := strings.TrimSpace(formatExpr(fExpr))
		if fStr == "" {
			continue
		}
		if candidate.power == 1 && work.undoesPrimitiveIBPStep(w, fStr, variable) {
			continue
		}
		if out, ok := primitiveDerivativeMultiple(w, candidate.power, fStr, variable); ok {
			if neg {
				out = "-(" + out + ")"
			}
			if verifyAntiderivativeNumeric(integrandStr, out, variable, nil) {
				return out, true
			}
		}

		if candidate.power >= 1 {
			out, ok := integratePrimitivePowerCofactor(w, candidate.power, fStr, variable, work)
			if ok {
				if neg {
					out = "-(" + out + ")"
				}
				if verifyAntiderivativeNumeric(integrandStr, out, variable, nil) {
					return out, true
				}
			}
			// For w^n with n > 1, Bronstein's primitive-polynomial recurrence is the
			// degree-reducing route.  For n = 1, failure of that recurrence does not
			// settle the integral: a distinct primitive in the cofactor (for example
			// log(x) in arcsin(x)*log(x)) need not admit the same-primitive limited-
			// integration split, while ordinary integration by parts can still reduce
			// the problem to an algebraic remainder.  Fall through to that exact route.
			if candidate.power > 1 {
				continue
			}
		}

		V, okV := integrateStringWithStructuralWork(fStr, variable, work)
		if !okV {
			continue
		}
		wPrime, ok := primitiveDerivativeForIBP(w, variable)
		if !ok {
			continue
		}

		// Some routes hand back V in an unsimplified substitution image (e.g.
		// ∫x³/√(1−x⁴) as (−1−((√(1−x⁴)−1)/x²)²)⁻¹ instead of −1/2−√(1−x⁴)/2), which
		// blocks the remainder integral; retry with the CAS-simplified form.
		vCandidates := []string{V}
		seenV := map[string]bool{canonicalExprText(V): true}
		appendCandidate := func(s string) {
			s = strings.TrimSpace(s)
			key := canonicalExprText(s)
			if s == "" || seenV[key] {
				return
			}
			seenV[key] = true
			vCandidates = append(vCandidates, s)
		}
		if simplified, serr := SimplifyString(V, variable); serr == nil {
			appendCandidate(simplified)
			// A conjugate denominator a ± m·√R (e.g. −x⁴/(2−2·√(1−x⁴))) hides the plain
			// algebraic form (−1/2−√(1−x⁴)/2 here); rationalize and re-simplify.
			if vAST, perr := parseStandaloneExpr(simplified); perr == nil && vAST != nil {
				if rationalized, changed := rationalizeSqrtConjugateDenominators(vAST); changed {
					if reSimplified, rserr := SimplifyString(formatExpr(rationalized), variable); rserr == nil {
						appendCandidate(reSimplified)
					}
				}
			}
		}
		for _, vc := range vCandidates {
			rem, okRem := work.integratePrimitiveIBPRemainder("("+vc+")*("+wPrime+")", fStr, wPrime, variable)
			if !okRem {
				continue
			}

			out := "(" + wStr + ")*(" + vc + ") - (" + rem + ")"
			if neg {
				out = "-(" + out + ")"
			}
			// Branch-safe numeric gate: the by-parts identity is exact, but V and rem come
			// from long pipelines — only a differentiation-checked result is returned.
			if verifyAntiderivativeNumeric(integrandStr, out, variable, nil) {
				return out, true
			}
		}
	}
	return "", false
}
