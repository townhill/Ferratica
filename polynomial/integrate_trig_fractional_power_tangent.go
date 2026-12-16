package polynomial

import (
	"math/big"
	"sort"
	"strconv"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateTrigFractionalPowerViaTangent integrates a single-base-argument circular-trig monomial
//
//	C · sin(u)^m · cos(u)^n        (u = a + b·x affine, b a nonzero rational, m,n rational)
//
// in the ALGEBRAIC case where m or n is non-integer and the net exponent m+n is an EVEN integer.
// (Double angles of sine, sin(2u), are first folded in via sin(2u)=2·sin(u)·cos(u); the resulting
// power of the constant 2 is carried symbolically so e.g. sin(2u)^(7/2) contributes 2^(7/2).)
//
// With m+n even, the tangent substitution t=tan(u) turns the integral into a binomial differential
// with an INTEGER (1+t²) exponent:
//
//	∫ sin(u)^m cos(u)^n du = ∫ t^m (1+t²)^p dt,   p = -(m+n)/2 - 1 ∈ ℤ
//
// which the further substitution t=v^D (D = denominator of m) rationalizes exactly:
//
//	= D ∫ v^(mD+D-1) (1+v^(2D))^p dv
//
// — a rational (or polynomial, for p≥0) integrand in v=tan(u)^(1/D). By Chebyshev's theorem on
// binomial differentials this case (p∈ℤ) is always elementary. We integrate the polynomial part by
// the power rule and hand the PROPER rational remainder to the rational integrator (which yields the
// real log/arctan partial-fraction primitive), then back-substitute v=tan(u)^(1/D).
//
// This is exactly the family — e.g. ∫sin(x)^7/sin(2x)^(7/2) dx = 2^(-7/2)∫tan(x)^(7/2) dx — that
// otherwise has no elementary-candidate handler (the trig matchers reject fractional powers and the
// mixed argument), so it falls to the heavy Si/Ci / parallel-Risch machinery and blows up.
func tryIntegrateTrigFractionalPowerViaTangent(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	rationalConst := big.NewRat(1, 1)
	var factors []trigBinomialFactor
	if !collectTrigBinomialFactors(expr, big.NewRat(1, 1), variable, rationalConst, &factors) {
		return "", false
	}
	if len(factors) == 0 || rationalConst.Sign() == 0 {
		return "", false
	}

	// Base argument: the trig factor with the smallest |scale| (others must be commensurate).
	baseIdx := 0
	for i := 1; i < len(factors); i++ {
		if new(big.Rat).Abs(factors[i].scale).Cmp(new(big.Rat).Abs(factors[baseIdx].scale)) < 0 {
			baseIdx = i
		}
	}
	baseScale := new(big.Rat).Set(factors[baseIdx].scale)
	baseOffset := new(big.Rat).Set(factors[baseIdx].offset)
	baseArg := factors[baseIdx].argAST

	two := big.NewRat(2, 1)
	m := new(big.Rat)      // net sine exponent
	n := new(big.Rat)      // net cosine exponent
	twoExp := new(big.Rat) // net exponent of the constant 2 from sin double-angle reductions

	for _, f := range factors {
		if f.scale.Cmp(baseScale) == 0 && f.offset.Cmp(baseOffset) == 0 {
			applyTrigExponent(f.fn, f.exp, m, n)
			continue
		}
		// sin(2u) = 2 sin(u) cos(u): the only multiple angle that stays a monomial under a
		// fractional power, so it is the only one that can mix with sin(u)/cos(u) factors here.
		dblScale := new(big.Rat).Mul(baseScale, two)
		dblOffset := new(big.Rat).Mul(baseOffset, two)
		if f.fn == "sin" && f.scale.Cmp(dblScale) == 0 && f.offset.Cmp(dblOffset) == 0 {
			m.Add(m, f.exp)
			n.Add(n, f.exp)
			twoExp.Add(twoExp, f.exp)
			continue
		}
		return "", false
	}

	// Algebraic case only: integer-power trig monomials are handled by the dedicated reducers.
	if m.IsInt() && n.IsInt() {
		return "", false
	}
	// p = -(m+n)/2 - 1 must be an integer ⇔ (m+n) is an even integer.
	sum := new(big.Rat).Add(m, n)
	half := new(big.Rat).Quo(sum, two)
	if !sum.IsInt() || !half.IsInt() {
		return "", false
	}
	p := new(big.Rat).Sub(new(big.Rat).Neg(half), big.NewRat(1, 1))
	if !p.IsInt() || !p.Num().IsInt64() {
		return "", false
	}
	pInt := p.Num().Int64()

	// Scope to m+n ≤ 0 (i.e. p ≥ -1): the (1+t²) exponent is then -1 (single power) or the
	// integrand is a Laurent polynomial, so after rationalization the proper part is over
	// (1+v^(2D))^1 (or nothing) and the rational integrator returns the REAL log/arctan primitive.
	// This is the fractional tan/cot power family — ∫tan(u)^r, ∫cot(u)^r, sin^m·cos^(-m) — and the
	// reported ∫sin(x)^7/sin(2x)^(7/2)=2^(-7/2)∫tan(x)^(7/2). The m+n>0 case (p≤-2) is also
	// elementary but needs real partial fractions over (1+v^(2D))^|p|; see follow-up.
	if sum.Sign() > 0 {
		return "", false
	}

	// D = common denominator of m (= denominator of n, since m+n ∈ ℤ); D ≥ 2 in the algebraic case.
	if !m.Denom().IsInt64() {
		return "", false
	}
	D := m.Denom().Int64()
	if D < 2 || D > 64 {
		return "", false
	}
	if !m.Num().IsInt64() {
		return "", false
	}
	K := m.Num().Int64() + D - 1 // exponent of v in the numerator monomial (may be negative)
	// K may be < 0: the rationalized integrand then carries a v^(-|K|) factor — a pole of order |K|
	// at v=0 (the sine exponent m < -(D-1)/D, e.g. ∫cos^a/sin(2u)^b, ∫cot(u)^r for r ≤ -(D-1)/D).
	// This is fully handled downstream by integrateRationalizedTrigBinomial: the p<0 branch folds
	// v^|K| into the denominator (denomShift), yielding a PROPER rational 1/(v^|K|·(1+v^(2D))^|p|)
	// whose real log/arctan + negative-power primitive the rational integrator returns; the p≥0
	// branch integrates the Laurent polynomial term by term (incl. the deg=-1 → log(v) term). Back-
	// substituting v=tan(u)^(1/D) gives clean negative fractional powers of tan. K≥0 is the original
	// sin/sin(2u) family (no pole at the origin). Both are elementary by Chebyshev's theorem (p∈ℤ).

	// Integrate ∫ v^K (1+v^(2D))^p dv in the auxiliary variable v.
	vAnti, ok := integrateRationalizedTrigBinomial(K, D, pInt)
	if !ok {
		return "", false
	}

	// Back-substitute v = tan(u)^(1/D).
	vSym := "v"
	parsedAnti, errs := parser.Parse(vAnti)
	if len(errs) > 0 || parsedAnti == nil {
		return "", false
	}
	tanPow := &ast.BinaryExpr{
		Op:    ast.BinaryPow,
		Left:  ast.NewCall("tan", cloneExprAST(baseArg)),
		Right: ratToAST(big.NewRat(1, D)),
	}
	substituted := substituteSymbolAST(parsedAnti, vSym, tanPow)

	// Leading factor: rationalConst · D / baseScale · 2^twoExp. Split 2^twoExp into a rational part
	// and a fractional power-of-two left in symbolic form.
	leadRat := new(big.Rat).Mul(rationalConst, big.NewRat(D, 1))
	leadRat.Quo(leadRat, baseScale)
	ratPow2, fracPow2 := splitPowerOfTwo(twoExp)
	leadRat.Mul(leadRat, ratPow2)

	resultExpr := ast.Expr(substituted)
	if fracPow2.Sign() != 0 {
		resultExpr = ast.NewMul(
			&ast.BinaryExpr{Op: ast.BinaryPow, Left: ratToAST(big.NewRat(2, 1)), Right: ratToAST(fracPow2)},
			resultExpr,
		)
	}
	if leadRat.Cmp(big.NewRat(1, 1)) != 0 {
		resultExpr = ast.NewMul(ratToAST(leadRat), resultExpr)
	}
	out := strings.TrimSpace(formatExpr(resultExpr))
	if out == "" {
		return "", false
	}
	return out, true
}

// tryIntegrateTrigFractionalRationalViaTangent is the same Chebyshev/tangent
// theorem as tryIntegrateTrigFractionalPowerViaTangent, but with a rational
// function of t=tan(u) in front. The monomial handler above covers
// C*sin(u)^m*cos(u)^n. This handler covers
//
//	R(t) * t^r * (1+t^2)^q,  t=tan(u),
//
// produced exactly from same-argument circular trig expressions using
// sin(u)=t/sqrt(1+t^2), cos(u)=1/sqrt(1+t^2), sin(2u)=2t/(1+t^2), and
// cos(2u)=(1-t^2)/(1+t^2). If q-1 is integral after dx=dt/(u'(1+t^2)) and
// r has finite denominator D, t=v^D reduces the integral to a rational
// integral in v. This is not a table lookup: it is the standard tangent
// rationalization used for rational functions in sin/cos, extended by
// Chebyshev's binomial rationalization for the remaining fractional t power.
func tryIntegrateTrigFractionalRationalViaTangent(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	baseScale, baseOffset, baseArg, ok := chooseFractionalTrigTangentBase(expr, variable)
	if !ok || baseScale == nil || baseScale.Sign() == 0 || baseArg == nil {
		return "", false
	}
	rep, ok := buildTrigFractionalTanRep(expr, variable, baseScale, baseOffset)
	if !ok || rep == nil {
		return "", false
	}

	// dx = dt/(u'*(1+t^2)).
	rep = rep.clone()
	rep.qExp.Sub(rep.qExp, big.NewRat(1, 1))
	if !rep.qExp.IsInt() || !rep.qExp.Num().IsInt64() {
		return "", false
	}
	qInt := rep.qExp.Num().Int64()

	if !rep.tExp.Denom().IsInt64() {
		return "", false
	}
	D := rep.tExp.Denom().Int64()
	if D < 2 || D > 64 {
		return "", false
	}
	tScaled := new(big.Rat).Mul(rep.tExp, big.NewRat(D, 1))
	if !tScaled.IsInt() || !tScaled.Num().IsInt64() {
		return "", false
	}
	K := tScaled.Num().Int64() + D - 1

	numV := polyMapSubstitutePower(rep.rat.num, D)
	denV := polyMapSubstitutePower(rep.rat.den, D)
	qPow := polyBinomialPow(D, absI64(qInt)) // (1+v^(2D))^|qInt|
	if qInt >= 0 {
		numV = polyMulMap(numV, qPow)
	} else {
		denV = polyMulMap(denV, qPow)
	}
	if K >= 0 {
		numV = polyMulMap(numV, map[int64]*big.Rat{K: big.NewRat(1, 1)})
	} else {
		denV = polyMulMap(denV, map[int64]*big.Rat{-K: big.NewRat(1, 1)})
	}
	if tbzPolyDegree(numV) < 0 || tbzPolyDegree(denV) < 0 {
		return "", false
	}

	rationalV := "(" + polyMapToString(numV) + ")/(" + polyMapToString(denV) + ")"
	vAnti, err := integrateStringSentinel(rationalV, "v")
	if err != nil || strings.TrimSpace(vAnti) == "" || strings.Contains(vAnti, "Non-elementary") {
		return "", false
	}

	parsedAnti, errs := parser.Parse(vAnti)
	if len(errs) > 0 || parsedAnti == nil {
		return "", false
	}
	tanPow := &ast.BinaryExpr{
		Op:    ast.BinaryPow,
		Left:  ast.NewCall("tan", cloneExprAST(baseArg)),
		Right: ratToAST(big.NewRat(1, D)),
	}
	resultExpr := ast.Expr(substituteSymbolAST(parsedAnti, "v", tanPow))

	// Leading factor D/u' and any remaining fractional power of the constant 2.
	leadRat := new(big.Rat).Quo(big.NewRat(D, 1), baseScale)
	ratPow2, fracPow2 := splitPowerOfTwo(rep.twoExp)
	leadRat.Mul(leadRat, ratPow2)
	if fracPow2.Sign() != 0 {
		resultExpr = ast.NewMul(
			&ast.BinaryExpr{Op: ast.BinaryPow, Left: ratToAST(big.NewRat(2, 1)), Right: ratToAST(fracPow2)},
			resultExpr,
		)
	}
	if leadRat.Cmp(big.NewRat(1, 1)) != 0 {
		resultExpr = ast.NewMul(ratToAST(leadRat), resultExpr)
	}
	out := strings.TrimSpace(formatExpr(resultExpr))
	if out == "" {
		return "", false
	}
	return out, true
}

// tryIntegrateTrigRootRationalViaTangent integrates same-argument circular-trig
// expressions that are rational after the exact substitutions
//
//	t = tan(theta),   v^D = t.
//
// This extends tryIntegrateTrigFractionalRationalViaTangent from a single
// fractional t^r factor to a full rational function in v.  It is still a
// theorem route, not a table match: sin(theta)=v^D/sqrt(1+v^(2D)),
// cos(theta)=1/sqrt(1+v^(2D)), dx=D*v^(D-1)/(theta'*(1+v^(2D)))dv.  The route
// accepts only cases where every residual (1+v^(2D))-power is integral, so the
// transformed problem is an ordinary rational integral in v.
func tryIntegrateTrigRootRationalViaTangent(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	baseScale, baseOffset, baseArg, ok := chooseFractionalTrigTangentBase(expr, variable)
	if !ok || baseScale == nil || baseScale.Sign() == 0 || baseArg == nil {
		return "", false
	}
	D, ok := chooseTanRootTrigDenominator(expr, variable, baseScale, baseOffset)
	if !ok || D < 2 || D > 64 {
		return "", false
	}
	rep, ok := buildTanRootTrigRep(expr, variable, baseScale, baseOffset, D)
	if !ok || rep == nil {
		// A sum whose terms rationalize into DIFFERENT half-integer classes has no
		// single rep; integrate the terms separately and verify the assembled sum.
		return tryTanRootTrigQuotientSumSplit(expr, variable)
	}

	rep = rep.clone()
	rep.qExp.Sub(rep.qExp, big.NewRat(1, 1)) // dx contributes 1/(1+t^2).
	if !rep.qExp.IsInt() || !rep.qExp.Num().IsInt64() {
		// Half-integer residual (1+t²)-power: the v-problem is algebraic, not
		// rational — delegate it with the radical explicit.
		return tanRootTrigHalfIntegerResidual(expr, rep, D, baseScale, baseArg, variable)
	}
	qInt := rep.qExp.Num().Int64()

	numV := polyCloneMap(rep.rat.num)
	denV := polyCloneMap(rep.rat.den)
	qPow := polyBinomialPow(D, absI64(qInt))
	if qInt >= 0 {
		numV = polyMulMap(numV, qPow)
	} else {
		denV = polyMulMap(denV, qPow)
	}
	numV = polyMulMap(numV, map[int64]*big.Rat{D - 1: big.NewRat(1, 1)})

	leadRat := new(big.Rat).Quo(big.NewRat(D, 1), baseScale)
	ratPow2, fracPow2 := splitPowerOfTwo(rep.twoExp)
	leadRat.Mul(leadRat, ratPow2)
	numV = polyScaleMap(numV, leadRat)

	vAnti, ok := integrateRationalMapPreferLinearSplit(numV, denV)
	if !ok || strings.TrimSpace(vAnti) == "" {
		return "", false
	}
	parsedAnti, errs := parser.Parse(vAnti)
	if len(errs) > 0 || parsedAnti == nil {
		return "", false
	}
	tanPow := &ast.BinaryExpr{
		Op:    ast.BinaryPow,
		Left:  ast.NewCall("tan", cloneExprAST(baseArg)),
		Right: ratToAST(big.NewRat(1, D)),
	}
	resultExpr := ast.Expr(substituteSymbolAST(parsedAnti, "v", tanPow))
	if fracPow2.Sign() != 0 {
		resultExpr = ast.NewMul(
			&ast.BinaryExpr{Op: ast.BinaryPow, Left: ratToAST(big.NewRat(2, 1)), Right: ratToAST(fracPow2)},
			resultExpr,
		)
	}
	out := strings.TrimSpace(formatExpr(resultExpr))
	if out == "" {
		return "", false
	}
	return out, true
}

// tanRootTrigHalfIntegerResidual finishes the t=tan(theta), v^D=t reduction when the
// residual (1+t²)-exponent q (dx already folded in) is a HALF-integer: the v-problem
//
//	∫ leadRat · (num/den)(v) · v^(D−1) · (1+v^(2D))^k · sqrt(1+v^(2D)) dv,   q = k + 1/2
//
// is algebraic in v, so it is delegated to the full pipeline (simple-radical curve) and
// back-substituted. The fractional sin/cos → v splitting inside the rep is only
// branch-local (sqrt(AB)=sqrt(A)·sqrt(B) needs matching signs), so unlike the rational
// case the assembled result must pass the numeric derivative gate before being returned.
func tanRootTrigHalfIntegerResidual(expr ast.Expr, rep *tanRootTrigRep, D int64, baseScale *big.Rat, baseArg ast.Expr, variable string) (string, bool) {
	if rep == nil || rep.qExp == nil || baseArg == nil {
		return "", false
	}
	if rep.qExp.Denom().Cmp(big.NewInt(2)) != 0 || !rep.qExp.Num().IsInt64() {
		return "", false
	}
	k := rep.qExp.Num().Int64() >> 1 // floor(q): q = k + 1/2 with the numerator odd

	numV := polyCloneMap(rep.rat.num)
	denV := polyCloneMap(rep.rat.den)
	qPow := polyBinomialPow(D, absI64(k))
	if k >= 0 {
		numV = polyMulMap(numV, qPow)
	} else {
		denV = polyMulMap(denV, qPow)
	}
	numV = polyMulMap(numV, map[int64]*big.Rat{D - 1: big.NewRat(1, 1)})

	leadRat := new(big.Rat).Quo(big.NewRat(D, 1), baseScale)
	ratPow2, fracPow2 := splitPowerOfTwo(rep.twoExp)
	leadRat.Mul(leadRat, ratPow2)
	numV = polyScaleMap(numV, leadRat)
	if tbzPolyDegree(numV) < 0 || tbzPolyDegree(denV) < 0 {
		return "", false
	}

	radical := "sqrt(1 + v^" + strconv.FormatInt(2*D, 10) + ")"
	integrand := "((" + polyMapToString(numV) + ")*" + radical + ")/(" + polyMapToString(denV) + ")"
	vAnti, ok := integrateStringWithStructuralWorkExact(integrand, "v", newIntegrationRouteWork())
	if !ok || strings.TrimSpace(vAnti) == "" || strings.Contains(vAnti, "Non-elementary") {
		return "", false
	}
	parsedAnti, errs := parser.Parse(vAnti)
	if len(errs) > 0 || parsedAnti == nil {
		return "", false
	}
	tanPow := &ast.BinaryExpr{
		Op:    ast.BinaryPow,
		Left:  ast.NewCall("tan", cloneExprAST(baseArg)),
		Right: ratToAST(big.NewRat(1, D)),
	}
	resultExpr := ast.Expr(substituteSymbolAST(parsedAnti, "v", tanPow))
	if fracPow2.Sign() != 0 {
		resultExpr = ast.NewMul(
			&ast.BinaryExpr{Op: ast.BinaryPow, Left: ratToAST(big.NewRat(2, 1)), Right: ratToAST(fracPow2)},
			resultExpr,
		)
	}
	out := strings.TrimSpace(formatExpr(resultExpr))
	if out == "" {
		return "", false
	}
	integrandStr := strings.TrimSpace(formatExpr(expr))
	if integrandStr == "" || !verifyAntiderivativeNumeric(integrandStr, out, variable, nil) {
		return "", false
	}
	return out, true
}

// tryTanRootTrigQuotientSumSplit handles quotients (T₁ ± T₂ ± …)/den whose terms
// rationalize into DIFFERENT half-integer (1+t²) classes under t=tan(theta), v^D=t —
// e.g. (cos(2x) − sqrt(sin(2x)))/sqrt(cos³x·sinx), where one term is rational in v and
// the other carries sqrt(1+v⁴). No single tanRootTrigRep exists for the sum, so each
// term/den is integrated by the same route and the assembled sum must pass the numeric
// derivative gate (RUBI audit, Ferratica-ts9y).
func tryTanRootTrigQuotientSumSplit(expr ast.Expr, variable string) (string, bool) {
	div, ok := expr.(*ast.BinaryExpr)
	if !ok || div == nil || div.Op != ast.BinaryDiv {
		return "", false
	}
	type signedTerm struct {
		e   ast.Expr
		neg bool
	}
	var terms []signedTerm
	var flatten func(e ast.Expr, neg bool) bool
	flatten = func(e ast.Expr, neg bool) bool {
		switch n := e.(type) {
		case *ast.UnaryExpr:
			if n.Op == ast.UnaryMinus {
				return flatten(n.Expr, !neg)
			}
			return flatten(n.Expr, neg)
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryAdd {
				return flatten(n.Left, neg) && flatten(n.Right, neg)
			}
			if n.Op == ast.BinarySub {
				return flatten(n.Left, neg) && flatten(n.Right, !neg)
			}
		}
		terms = append(terms, signedTerm{e: e, neg: neg})
		return len(terms) <= 6
	}
	if !flatten(div.Left, false) || len(terms) < 2 {
		return "", false
	}
	var parts []string
	for _, tm := range terms {
		quot := &ast.BinaryExpr{Op: ast.BinaryDiv, Left: cloneExprAST(tm.e), Right: cloneExprAST(div.Right)}
		anti, okT := tryIntegrateTrigRootRationalViaTangent(quot, variable)
		if !okT || strings.TrimSpace(anti) == "" {
			return "", false
		}
		if tm.neg {
			parts = append(parts, "-("+anti+")")
		} else {
			parts = append(parts, "("+anti+")")
		}
	}
	out := strings.Join(parts, " + ")
	integrandStr := strings.TrimSpace(formatExpr(expr))
	if integrandStr == "" || !verifyAntiderivativeNumeric(integrandStr, out, variable, nil) {
		return "", false
	}
	return out, true
}

// tryIntegrateTanRootRationalViaTangent integrates rational functions of
//
//	v = tan(theta)^(1/D),        theta = a + b*x, b in Q*
//
// by the exact substitutions tan(theta)=v^D and
// dx = D*v^(D-1)/(b*(1+v^(2D))) dv.  This is the same rationalizing
// simple-radical step used by the fractional sin/cos handlers above, but it
// starts from expressions that are already rational in tan(theta)^(1/D), e.g.
// tan(x)/(sqrt(tan(x))-1)^2.  Those expressions used to fall through to the
// generic algebraic tower path, which eventually integrated the same rational
// v-problem but only after very expensive quartic root splitting.
//
// Source basis: Trager Appendix A treats y^n in F as a simple radical
// extension and reduces computable radical-compositum terms to simple radical
// extensions; after t=tan(theta), this route is exactly F=Q(t), y=v, y^D=t.
func tryIntegrateTanRootRationalViaTangent(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	baseScale, baseOffset, baseArg, D, ok := chooseTanRootRationalBase(expr, variable)
	if !ok || baseScale == nil || baseScale.Sign() == 0 || baseArg == nil || D < 2 || D > 64 {
		return "", false
	}
	rat, ok := buildTanRootRationalMap(expr, variable, baseScale, baseOffset, D)
	if !ok || tbzPolyDegree(rat.num) < 0 || tbzPolyDegree(rat.den) < 0 {
		return "", false
	}

	leadRat := new(big.Rat).Quo(big.NewRat(D, 1), baseScale)
	numV := polyScaleMap(polyMulMap(rat.num, map[int64]*big.Rat{D - 1: big.NewRat(1, 1)}), leadRat)
	denV := polyMulMap(rat.den, polyBinomialPow(D, 1))
	vAnti, ok := integrateRationalMapPreferLinearSplit(numV, denV)
	if !ok || strings.TrimSpace(vAnti) == "" {
		return "", false
	}

	parsedAnti, errs := parser.Parse(vAnti)
	if len(errs) > 0 || parsedAnti == nil {
		return "", false
	}
	tanPow := &ast.BinaryExpr{
		Op:    ast.BinaryPow,
		Left:  ast.NewCall("tan", cloneExprAST(baseArg)),
		Right: ratToAST(big.NewRat(1, D)),
	}
	resultExpr := ast.Expr(substituteSymbolAST(parsedAnti, "v", tanPow))
	out := strings.TrimSpace(formatExpr(resultExpr))
	if out == "" {
		return "", false
	}
	return out, true
}

type tanRootTrigRep struct {
	rat    tanRationalMap
	qExp   *big.Rat
	twoExp *big.Rat
}

func (r *tanRootTrigRep) clone() *tanRootTrigRep {
	if r == nil {
		return nil
	}
	return &tanRootTrigRep{
		rat:    tanRatClone(r.rat),
		qExp:   new(big.Rat).Set(r.qExp),
		twoExp: new(big.Rat).Set(r.twoExp),
	}
}

func newTanRootTrigConst(c *big.Rat) *tanRootTrigRep {
	return &tanRootTrigRep{
		rat:    tanRatConst(c),
		qExp:   new(big.Rat),
		twoExp: new(big.Rat),
	}
}

func chooseTanRootTrigDenominator(expr ast.Expr, variable string, baseScale, baseOffset *big.Rat) (int64, bool) {
	den := int64(1)
	if !collectTanRootTrigDenominators(expr, variable, baseScale, baseOffset, big.NewRat(1, 1), &den) {
		return 0, false
	}
	return den, true
}

func collectTanRootTrigDenominators(expr ast.Expr, variable string, baseScale, baseOffset, mult *big.Rat, den *int64) bool {
	if expr == nil || mult == nil || den == nil {
		return false
	}
	if _, ok := evalNumericRat(expr); ok {
		return true
	}
	if call, ok := expr.(*ast.CallExpr); ok && call != nil && call.Callee != nil && len(call.Args) == 1 {
		name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
		switch name {
		case "sqrt":
			return collectTanRootTrigDenominators(call.Args[0], variable, baseScale, baseOffset, new(big.Rat).Quo(mult, big.NewRat(2, 1)), den)
		case "cbrt":
			return collectTanRootTrigDenominators(call.Args[0], variable, baseScale, baseOffset, new(big.Rat).Quo(mult, big.NewRat(3, 1)), den)
		case "sin", "cos", "tan", "cot", "sec", "csc":
			scale, offset, okAff := parseAffineArg(formatExpr(call.Args[0]), variable)
			if !okAff || scale == nil || offset == nil {
				return false
			}
			two := big.NewRat(2, 1)
			base := scale.Cmp(baseScale) == 0 && offset.Cmp(baseOffset) == 0
			double := scale.Cmp(new(big.Rat).Mul(baseScale, two)) == 0 && offset.Cmp(new(big.Rat).Mul(baseOffset, two)) == 0
			if !base && !double {
				return false
			}
			if name == "cos" || name == "sec" {
				if double && !mult.IsInt() {
					return false
				}
				return true
			}
			if double && name != "sin" {
				return false
			}
			if !mult.Denom().IsInt64() {
				return false
			}
			*den = int64(lcmInt(int(*den), int(mult.Denom().Int64())))
			return true
		default:
			return false
		}
	}
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		return true
	case *ast.Symbol:
		return false
	case *ast.UnaryExpr:
		if n == nil {
			return false
		}
		return collectTanRootTrigDenominators(n.Expr, variable, baseScale, baseOffset, mult, den)
	case *ast.BinaryExpr:
		if n == nil {
			return false
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul:
			return collectTanRootTrigDenominators(n.Left, variable, baseScale, baseOffset, mult, den) &&
				collectTanRootTrigDenominators(n.Right, variable, baseScale, baseOffset, mult, den)
		case ast.BinaryDiv:
			return collectTanRootTrigDenominators(n.Left, variable, baseScale, baseOffset, mult, den) &&
				collectTanRootTrigDenominators(n.Right, variable, baseScale, baseOffset, new(big.Rat).Neg(mult), den)
		case ast.BinaryPow:
			exp, ok := extractSimpleRationalLiteral(n.Right)
			if !ok || exp == nil {
				return false
			}
			return collectTanRootTrigDenominators(n.Left, variable, baseScale, baseOffset, new(big.Rat).Mul(mult, exp), den)
		default:
			return false
		}
	default:
		return false
	}
}

func buildTanRootTrigRep(expr ast.Expr, variable string, baseScale, baseOffset *big.Rat, D int64) (*tanRootTrigRep, bool) {
	if expr == nil {
		return nil, false
	}
	if c, ok := evalNumericRat(expr); ok {
		return newTanRootTrigConst(c), true
	}
	if fn, arg, exp, ok := matchTrigRationalPower(expr); ok {
		return tanRootTrigAtomRep(fn, arg, exp, variable, baseScale, baseOffset, D)
	}
	switch n := expr.(type) {
	case *ast.Symbol:
		return nil, false
	case *ast.UnaryExpr:
		if n == nil {
			return nil, false
		}
		rep, ok := buildTanRootTrigRep(n.Expr, variable, baseScale, baseOffset, D)
		if !ok || rep == nil {
			return nil, false
		}
		switch n.Op {
		case ast.UnaryPlus:
			return rep, true
		case ast.UnaryMinus:
			rep.rat = tanRatScale(rep.rat, big.NewRat(-1, 1))
			return rep, true
		default:
			return nil, false
		}
	case *ast.BinaryExpr:
		if n == nil {
			return nil, false
		}
		if n.Op == ast.BinaryPow {
			if base, okBase := evalNumericRat(n.Left); okBase {
				if exp, okExp := extractSimpleRationalLiteral(n.Right); okExp && exp != nil {
					intPart, fracPart := splitPowerOfRational(base, exp)
					if intPart == nil || fracPart == nil || fracPart.Sign() != 0 {
						return nil, false
					}
					return newTanRootTrigConst(intPart), true
				}
			}
			exp, okExp := extractSimpleRationalLiteral(n.Right)
			if !okExp || exp == nil {
				return nil, false
			}
			baseRep, okBase := buildTanRootTrigRep(n.Left, variable, baseScale, baseOffset, D)
			if !okBase || baseRep == nil {
				return nil, false
			}
			return tanRootTrigRepPowRational(baseRep, exp)
		}
		left, okL := buildTanRootTrigRep(n.Left, variable, baseScale, baseOffset, D)
		right, okR := buildTanRootTrigRep(n.Right, variable, baseScale, baseOffset, D)
		if !okL || !okR || left == nil || right == nil {
			return nil, false
		}
		switch n.Op {
		case ast.BinaryAdd:
			return tanRootTrigRepAdd(left, right, 1, D)
		case ast.BinarySub:
			return tanRootTrigRepAdd(left, right, -1, D)
		case ast.BinaryMul:
			return tanRootTrigRepMul(left, right), true
		case ast.BinaryDiv:
			return tanRootTrigRepDiv(left, right), true
		default:
			return nil, false
		}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil || len(n.Args) != 1 {
			return nil, false
		}
		name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
		if name != "sqrt" && name != "cbrt" {
			return nil, false
		}
		inner, ok := buildTanRootTrigRep(n.Args[0], variable, baseScale, baseOffset, D)
		if !ok || inner == nil {
			return nil, false
		}
		den := int64(2)
		if name == "cbrt" {
			den = 3
		}
		return tanRootTrigRepPowRational(inner, big.NewRat(1, den))
	default:
		return nil, false
	}
}

func tanRootTrigAtomRep(fn string, arg ast.Expr, exp *big.Rat, variable string, baseScale, baseOffset *big.Rat, D int64) (*tanRootTrigRep, bool) {
	scale, offset, ok := parseAffineArg(formatExpr(arg), variable)
	if !ok || scale == nil || offset == nil || exp == nil {
		return nil, false
	}
	two := big.NewRat(2, 1)
	base := scale.Cmp(baseScale) == 0 && offset.Cmp(baseOffset) == 0
	double := scale.Cmp(new(big.Rat).Mul(baseScale, two)) == 0 && offset.Cmp(new(big.Rat).Mul(baseOffset, two)) == 0
	if !base && !double {
		return nil, false
	}
	rep := newTanRootTrigConst(big.NewRat(1, 1))
	vPower := func(e *big.Rat) (tanRationalMap, bool) {
		kRat := new(big.Rat).Mul(e, big.NewRat(D, 1))
		if !kRat.IsInt() || !kRat.Num().IsInt64() {
			return tanRationalMap{}, false
		}
		return tanRatMonomial(kRat.Num().Int64(), big.NewRat(1, 1)), true
	}
	switch fn {
	case "sin":
		pow, ok := vPower(exp)
		if !ok {
			return nil, false
		}
		rep.rat = pow
		if double {
			rep.qExp.Neg(exp)
			rep.twoExp.Set(exp)
			return rep, true
		}
		rep.qExp.Neg(new(big.Rat).Quo(exp, two))
	case "cos":
		if double {
			if !exp.IsInt() {
				return nil, false
			}
			baseRep := newTanRootTrigConst(big.NewRat(1, 1))
			baseRep.rat = tanRatFromPoly(map[int64]*big.Rat{0: big.NewRat(1, 1), 2 * D: big.NewRat(-1, 1)})
			baseRep.qExp.Set(big.NewRat(-1, 1))
			return tanRootTrigRepPowRational(baseRep, exp)
		}
		rep.qExp.Neg(new(big.Rat).Quo(exp, two))
	case "tan":
		if double {
			return nil, false
		}
		pow, ok := vPower(exp)
		if !ok {
			return nil, false
		}
		rep.rat = pow
	case "cot":
		if double {
			return nil, false
		}
		pow, ok := vPower(new(big.Rat).Neg(exp))
		if !ok {
			return nil, false
		}
		rep.rat = pow
	case "sec":
		if double {
			return nil, false
		}
		rep.qExp.Quo(exp, two)
	case "csc":
		if double {
			return nil, false
		}
		pow, ok := vPower(new(big.Rat).Neg(exp))
		if !ok {
			return nil, false
		}
		rep.rat = pow
		rep.qExp.Quo(exp, two)
	default:
		return nil, false
	}
	return rep, true
}

func tanRootTrigRepMul(a, b *tanRootTrigRep) *tanRootTrigRep {
	return &tanRootTrigRep{
		rat:    tanRatMul(a.rat, b.rat),
		qExp:   new(big.Rat).Add(a.qExp, b.qExp),
		twoExp: new(big.Rat).Add(a.twoExp, b.twoExp),
	}
}

func tanRootTrigRepDiv(a, b *tanRootTrigRep) *tanRootTrigRep {
	return &tanRootTrigRep{
		rat:    tanRatDiv(a.rat, b.rat),
		qExp:   new(big.Rat).Sub(a.qExp, b.qExp),
		twoExp: new(big.Rat).Sub(a.twoExp, b.twoExp),
	}
}

func tanRootTrigRepAdd(a, b *tanRootTrigRep, sign int, D int64) (*tanRootTrigRep, bool) {
	baseQ, dqA, dqB, ok := commonExponentBase(a.qExp, b.qExp)
	if !ok {
		return nil, false
	}
	baseTwo, d2A, d2B, ok := commonExponentBase(a.twoExp, b.twoExp)
	if !ok {
		return nil, false
	}
	ra := tanRootScaleByQAndTwo(a.rat, D, dqA, d2A)
	rb := tanRootScaleByQAndTwo(b.rat, D, dqB, d2B)
	if sign < 0 {
		rb = tanRatScale(rb, big.NewRat(-1, 1))
	}
	return &tanRootTrigRep{
		rat:    tanRatAdd(ra, rb),
		qExp:   baseQ,
		twoExp: baseTwo,
	}, true
}

func tanRootScaleByQAndTwo(r tanRationalMap, D, qPow, twoPow int64) tanRationalMap {
	out := tanRatClone(r)
	if qPow > 0 {
		out.num = polyMulMap(out.num, polyBinomialPow(D, qPow))
	}
	if twoPow > 0 {
		out.num = polyScaleMap(out.num, pow2Rat(twoPow))
	}
	return out
}

func tanRootTrigRepPowRational(rep *tanRootTrigRep, exp *big.Rat) (*tanRootTrigRep, bool) {
	if rep == nil || exp == nil {
		return nil, false
	}
	if exp.IsInt() {
		if !exp.Num().IsInt64() {
			return nil, false
		}
		n := exp.Num().Int64()
		out := newTanRootTrigConst(big.NewRat(1, 1))
		for i := int64(0); i < absI64(n); i++ {
			out = tanRootTrigRepMul(out, rep)
		}
		if n < 0 {
			out = tanRootTrigRepDiv(newTanRootTrigConst(big.NewRat(1, 1)), out)
		}
		return out, true
	}
	coeff, deg, ok := tanRatMonomialCoeffDegree(rep.rat)
	if !ok || coeff == nil || coeff.Sign() <= 0 {
		return nil, false
	}
	degRat := new(big.Rat).Mul(big.NewRat(deg, 1), exp)
	if !degRat.IsInt() || !degRat.Num().IsInt64() {
		return nil, false
	}
	ratPart, twoPart, ok := rationalConstantPowerParts(coeff, exp)
	if !ok || ratPart == nil || twoPart == nil {
		return nil, false
	}
	return &tanRootTrigRep{
		rat:    tanRatMonomial(degRat.Num().Int64(), ratPart),
		qExp:   new(big.Rat).Mul(rep.qExp, exp),
		twoExp: new(big.Rat).Add(new(big.Rat).Mul(rep.twoExp, exp), twoPart),
	}, true
}

func tanRatMonomial(deg int64, coeff *big.Rat) tanRationalMap {
	if coeff == nil || coeff.Sign() == 0 {
		return tanRatConst(big.NewRat(0, 1))
	}
	if deg >= 0 {
		return tanRationalMap{num: map[int64]*big.Rat{deg: new(big.Rat).Set(coeff)}, den: map[int64]*big.Rat{0: big.NewRat(1, 1)}}
	}
	return tanRationalMap{num: map[int64]*big.Rat{0: new(big.Rat).Set(coeff)}, den: map[int64]*big.Rat{-deg: big.NewRat(1, 1)}}
}

func tanRatMonomialCoeffDegree(r tanRationalMap) (*big.Rat, int64, bool) {
	if len(r.num) != 1 || len(r.den) != 1 {
		return nil, 0, false
	}
	var nDeg, dDeg int64
	var nCoeff, dCoeff *big.Rat
	for d, c := range r.num {
		nDeg, nCoeff = d, c
	}
	for d, c := range r.den {
		dDeg, dCoeff = d, c
	}
	if nCoeff == nil || dCoeff == nil || dCoeff.Sign() == 0 {
		return nil, 0, false
	}
	return new(big.Rat).Quo(nCoeff, dCoeff), nDeg - dDeg, true
}

func chooseTanRootRationalBase(expr ast.Expr, variable string) (*big.Rat, *big.Rat, ast.Expr, int64, bool) {
	var args []trigBinomialFactor
	if !collectTanRootRationalArgs(expr, variable, &args) || len(args) == 0 {
		return nil, nil, nil, 0, false
	}
	baseIdx := 0
	denLCM := int64(1)
	for i, f := range args {
		if f.fn != "tan" || f.exp == nil || !f.exp.Denom().IsInt64() {
			return nil, nil, nil, 0, false
		}
		denLCM = int64(lcmInt(int(denLCM), int(f.exp.Denom().Int64())))
		if i > 0 && new(big.Rat).Abs(f.scale).Cmp(new(big.Rat).Abs(args[baseIdx].scale)) < 0 {
			baseIdx = i
		}
	}
	if denLCM < 2 {
		return nil, nil, nil, 0, false
	}
	return new(big.Rat).Set(args[baseIdx].scale), new(big.Rat).Set(args[baseIdx].offset), args[baseIdx].argAST, denLCM, true
}

func collectTanRootRationalArgs(expr ast.Expr, variable string, out *[]trigBinomialFactor) bool {
	if expr == nil {
		return false
	}
	if fn, arg, exp, ok := matchTrigRationalPower(expr); ok {
		if fn != "tan" || exp == nil {
			return false
		}
		scale, offset, okAff := parseAffineArg(formatExpr(arg), variable)
		if !okAff || scale == nil || scale.Sign() == 0 {
			return false
		}
		if offset == nil {
			offset = new(big.Rat)
		}
		*out = append(*out, trigBinomialFactor{fn: fn, argAST: arg, scale: scale, offset: offset, exp: exp})
		return true
	}
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		return true
	case *ast.Symbol:
		// This rational-map backend currently has Q coefficients.  Symbolic
		// constants need a coefficient-field version, not silent treatment as
		// numeric units.
		return false
	case *ast.UnaryExpr:
		return n != nil && collectTanRootRationalArgs(n.Expr, variable, out)
	case *ast.BinaryExpr:
		if n == nil {
			return false
		}
		if n.Op == ast.BinaryPow {
			if exp, ok := extractSimpleRationalLiteral(n.Right); ok && exp != nil && exp.IsInt() {
				return collectTanRootRationalArgs(n.Left, variable, out)
			}
			// Non-integer powers must have been a direct tan(theta)^r atom.
			return false
		}
		return collectTanRootRationalArgs(n.Left, variable, out) && collectTanRootRationalArgs(n.Right, variable, out)
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return false
		}
		name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
		if (name == "sqrt" || name == "cbrt") && len(n.Args) == 1 {
			return collectTanRootRationalArgs(n.Args[0], variable, out)
		}
		return false
	default:
		return false
	}
}

func buildTanRootRationalMap(expr ast.Expr, variable string, baseScale, baseOffset *big.Rat, D int64) (tanRationalMap, bool) {
	if expr == nil {
		return tanRationalMap{}, false
	}
	if c, ok := evalNumericRat(expr); ok {
		return tanRatConst(c), true
	}
	if fn, arg, exp, ok := matchTrigRationalPower(expr); ok {
		if fn != "tan" || exp == nil {
			return tanRationalMap{}, false
		}
		scale, offset, okAff := parseAffineArg(formatExpr(arg), variable)
		if !okAff || scale == nil || offset == nil || scale.Cmp(baseScale) != 0 || offset.Cmp(baseOffset) != 0 {
			return tanRationalMap{}, false
		}
		degRat := new(big.Rat).Mul(exp, big.NewRat(D, 1))
		if !degRat.IsInt() || !degRat.Num().IsInt64() {
			return tanRationalMap{}, false
		}
		deg := degRat.Num().Int64()
		if deg >= 0 {
			return tanRationalMap{num: map[int64]*big.Rat{deg: big.NewRat(1, 1)}, den: map[int64]*big.Rat{0: big.NewRat(1, 1)}}, true
		}
		return tanRationalMap{num: map[int64]*big.Rat{0: big.NewRat(1, 1)}, den: map[int64]*big.Rat{-deg: big.NewRat(1, 1)}}, true
	}
	switch n := expr.(type) {
	case *ast.Symbol:
		return tanRationalMap{}, false
	case *ast.UnaryExpr:
		rep, ok := buildTanRootRationalMap(n.Expr, variable, baseScale, baseOffset, D)
		if !ok {
			return tanRationalMap{}, false
		}
		switch n.Op {
		case ast.UnaryPlus:
			return rep, true
		case ast.UnaryMinus:
			return tanRatScale(rep, big.NewRat(-1, 1)), true
		default:
			return tanRationalMap{}, false
		}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if base, okBase := evalNumericRat(n.Left); okBase {
				if exp, okExp := extractSimpleRationalLiteral(n.Right); okExp && exp != nil {
					intPart, fracPart := splitPowerOfRational(base, exp)
					if intPart == nil || fracPart == nil || fracPart.Sign() != 0 {
						return tanRationalMap{}, false
					}
					return tanRatConst(intPart), true
				}
			}
			exp, okExp := extractSimpleRationalLiteral(n.Right)
			if !okExp || exp == nil || !exp.IsInt() || !exp.Num().IsInt64() {
				return tanRationalMap{}, false
			}
			baseRep, okBase := buildTanRootRationalMap(n.Left, variable, baseScale, baseOffset, D)
			if !okBase {
				return tanRationalMap{}, false
			}
			return tanRatPowIntegerMap(baseRep, exp.Num().Int64()), true
		}
		left, okL := buildTanRootRationalMap(n.Left, variable, baseScale, baseOffset, D)
		right, okR := buildTanRootRationalMap(n.Right, variable, baseScale, baseOffset, D)
		if !okL || !okR {
			return tanRationalMap{}, false
		}
		switch n.Op {
		case ast.BinaryAdd:
			return tanRatAdd(left, right), true
		case ast.BinarySub:
			return tanRatAdd(left, tanRatScale(right, big.NewRat(-1, 1))), true
		case ast.BinaryMul:
			return tanRatMul(left, right), true
		case ast.BinaryDiv:
			return tanRatDiv(left, right), true
		default:
			return tanRationalMap{}, false
		}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil || len(n.Args) != 1 {
			return tanRationalMap{}, false
		}
		name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
		if name == "sqrt" || name == "cbrt" {
			inner, ok := buildTanRootRationalMap(n.Args[0], variable, baseScale, baseOffset, D)
			if !ok {
				return tanRationalMap{}, false
			}
			den := int64(2)
			if name == "cbrt" {
				den = 3
			}
			// Only monomial tan powers have a rational root in this Q[v]
			// representation; sqrt(1+tan(x)) belongs to the affine-tan
			// radical route, not this rational-in-root-tan route.
			if len(inner.num) == 1 && len(inner.den) == 1 {
				nDeg, nCoeffOK := singleMonomialDegreeCoeffOne(inner.num)
				dDeg, dCoeffOK := singleMonomialDegreeCoeffOne(inner.den)
				if nCoeffOK && dCoeffOK && (nDeg-dDeg)%den == 0 {
					deg := (nDeg - dDeg) / den
					if deg >= 0 {
						return tanRationalMap{num: map[int64]*big.Rat{deg: big.NewRat(1, 1)}, den: map[int64]*big.Rat{0: big.NewRat(1, 1)}}, true
					}
					return tanRationalMap{num: map[int64]*big.Rat{0: big.NewRat(1, 1)}, den: map[int64]*big.Rat{-deg: big.NewRat(1, 1)}}, true
				}
			}
		}
		return tanRationalMap{}, false
	default:
		return tanRationalMap{}, false
	}
}

type tanRationalPowerRep struct {
	rat    tanRationalMap
	tExp   *big.Rat
	qExp   *big.Rat
	twoExp *big.Rat
}

type tanRationalMap struct {
	num map[int64]*big.Rat
	den map[int64]*big.Rat
}

func (r *tanRationalPowerRep) clone() *tanRationalPowerRep {
	if r == nil {
		return nil
	}
	return &tanRationalPowerRep{
		rat:    tanRatClone(r.rat),
		tExp:   new(big.Rat).Set(r.tExp),
		qExp:   new(big.Rat).Set(r.qExp),
		twoExp: new(big.Rat).Set(r.twoExp),
	}
}

func newTanRepConst(c *big.Rat) *tanRationalPowerRep {
	return &tanRationalPowerRep{
		rat:    tanRatConst(c),
		tExp:   new(big.Rat),
		qExp:   new(big.Rat),
		twoExp: new(big.Rat),
	}
}

func chooseFractionalTrigTangentBase(expr ast.Expr, variable string) (*big.Rat, *big.Rat, ast.Expr, bool) {
	var args []trigBinomialFactor
	if !collectTrigAffineArgs(expr, variable, &args) || len(args) == 0 {
		return nil, nil, nil, false
	}
	baseIdx := 0
	for i := 1; i < len(args); i++ {
		if new(big.Rat).Abs(args[i].scale).Cmp(new(big.Rat).Abs(args[baseIdx].scale)) < 0 {
			baseIdx = i
		}
	}
	return new(big.Rat).Set(args[baseIdx].scale), new(big.Rat).Set(args[baseIdx].offset), args[baseIdx].argAST, true
}

func collectTrigAffineArgs(expr ast.Expr, variable string, out *[]trigBinomialFactor) bool {
	if expr == nil {
		return false
	}
	if fn, arg, exp, ok := matchTrigRationalPower(expr); ok {
		scale, offset, okAff := parseAffineArg(formatExpr(arg), variable)
		if !okAff || scale == nil || scale.Sign() == 0 || exp == nil {
			return false
		}
		*out = append(*out, trigBinomialFactor{fn: fn, argAST: arg, scale: scale, offset: offset, exp: exp})
		return true
	}
	switch n := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol:
		return true
	case *ast.UnaryExpr:
		return n != nil && collectTrigAffineArgs(n.Expr, variable, out)
	case *ast.BinaryExpr:
		if n == nil {
			return false
		}
		return collectTrigAffineArgs(n.Left, variable, out) && collectTrigAffineArgs(n.Right, variable, out)
	case *ast.CallExpr:
		// sqrt/cbrt around a composite expression may contain trig powers.
		if n == nil || n.Callee == nil {
			return false
		}
		name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
		if (name == "sqrt" || name == "cbrt") && len(n.Args) == 1 {
			return collectTrigAffineArgs(n.Args[0], variable, out)
		}
		return false
	default:
		return false
	}
}

func buildTrigFractionalTanRep(expr ast.Expr, variable string, baseScale, baseOffset *big.Rat) (*tanRationalPowerRep, bool) {
	if expr == nil {
		return nil, false
	}
	if c, ok := evalNumericRat(expr); ok {
		return newTanRepConst(c), true
	}
	if fn, arg, exp, ok := matchTrigRationalPower(expr); ok {
		return trigAtomTanRep(fn, arg, exp, variable, baseScale, baseOffset)
	}
	switch n := expr.(type) {
	case *ast.Symbol:
		return nil, false
	case *ast.UnaryExpr:
		if n == nil {
			return nil, false
		}
		rep, ok := buildTrigFractionalTanRep(n.Expr, variable, baseScale, baseOffset)
		if !ok || rep == nil {
			return nil, false
		}
		switch n.Op {
		case ast.UnaryPlus:
			return rep, true
		case ast.UnaryMinus:
			rep.rat = tanRatScale(rep.rat, big.NewRat(-1, 1))
			return rep, true
		default:
			return nil, false
		}
	case *ast.BinaryExpr:
		if n == nil {
			return nil, false
		}
		if n.Op == ast.BinaryPow {
			// Powers of a numeric constant are needed for coefficients such as 2^(5/2).
			if base, okBase := evalNumericRat(n.Left); okBase {
				if exp, okExp := extractSimpleRationalLiteral(n.Right); okExp && exp != nil {
					intPart, fracPart := splitPowerOfRational(base, exp)
					if intPart == nil || fracPart == nil || fracPart.Sign() != 0 {
						return nil, false
					}
					return newTanRepConst(intPart), true
				}
			}
			if exp, okExp := extractSimpleRationalLiteral(n.Right); okExp && exp != nil {
				baseRep, okBase := buildTrigFractionalTanRep(n.Left, variable, baseScale, baseOffset)
				if !okBase || baseRep == nil {
					return nil, false
				}
				return tanRepPowRational(baseRep, exp)
			}
			return nil, false
		}
		left, okL := buildTrigFractionalTanRep(n.Left, variable, baseScale, baseOffset)
		right, okR := buildTrigFractionalTanRep(n.Right, variable, baseScale, baseOffset)
		if !okL || !okR || left == nil || right == nil {
			return nil, false
		}
		switch n.Op {
		case ast.BinaryAdd:
			return tanRepAdd(left, right, 1)
		case ast.BinarySub:
			return tanRepAdd(left, right, -1)
		case ast.BinaryMul:
			return tanRepMul(left, right), true
		case ast.BinaryDiv:
			return tanRepDiv(left, right), true
		default:
			return nil, false
		}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil || len(n.Args) != 1 {
			return nil, false
		}
		name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
		if name != "sqrt" && name != "cbrt" {
			return nil, false
		}
		inner, ok := buildTrigFractionalTanRep(n.Args[0], variable, baseScale, baseOffset)
		if !ok || inner == nil {
			return nil, false
		}
		den := int64(2)
		if name == "cbrt" {
			den = 3
		}
		return tanRepPowRational(inner, big.NewRat(1, den))
	default:
		return nil, false
	}
}

func trigAtomTanRep(fn string, arg ast.Expr, exp *big.Rat, variable string, baseScale, baseOffset *big.Rat) (*tanRationalPowerRep, bool) {
	scale, offset, ok := parseAffineArg(formatExpr(arg), variable)
	if !ok || scale == nil || offset == nil || exp == nil {
		return nil, false
	}
	two := big.NewRat(2, 1)
	base := scale.Cmp(baseScale) == 0 && offset.Cmp(baseOffset) == 0
	double := scale.Cmp(new(big.Rat).Mul(baseScale, two)) == 0 && offset.Cmp(new(big.Rat).Mul(baseOffset, two)) == 0
	if !base && !double {
		return nil, false
	}
	rep := newTanRepConst(big.NewRat(1, 1))
	switch fn {
	case "sin":
		if double {
			rep.rat = tanRatConst(big.NewRat(1, 1))
			rep.tExp.Set(exp)
			rep.qExp.Neg(exp)
			rep.twoExp.Set(exp)
			return rep, true
		}
		rep.tExp.Set(exp)
		rep.qExp.Neg(new(big.Rat).Quo(exp, two))
	case "cos":
		if double {
			base := newTanRepConst(big.NewRat(1, 1))
			base.rat = tanRatFromPoly(map[int64]*big.Rat{0: big.NewRat(1, 1), 2: big.NewRat(-1, 1)})
			base.qExp.Set(big.NewRat(-1, 1))
			return tanRepPowInteger(base, exp)
		}
		rep.qExp.Neg(new(big.Rat).Quo(exp, two))
	case "tan":
		if double {
			return nil, false
		}
		rep.tExp.Set(exp)
	case "cot":
		if double {
			return nil, false
		}
		rep.tExp.Neg(exp)
	case "sec":
		if double {
			return nil, false
		}
		rep.qExp.Quo(exp, two)
	case "csc":
		if double {
			return nil, false
		}
		rep.tExp.Neg(exp)
		rep.qExp.Quo(exp, two)
	default:
		return nil, false
	}
	return rep, true
}

func tanRepPowInteger(rep *tanRationalPowerRep, exp *big.Rat) (*tanRationalPowerRep, bool) {
	if rep == nil || exp == nil || !exp.IsInt() || !exp.Num().IsInt64() {
		return nil, false
	}
	n := exp.Num().Int64()
	if absI64(n) > 16 {
		return nil, false
	}
	out := newTanRepConst(big.NewRat(1, 1))
	for i := int64(0); i < absI64(n); i++ {
		out = tanRepMul(out, rep)
	}
	if n < 0 {
		out = tanRepDiv(newTanRepConst(big.NewRat(1, 1)), out)
	}
	return out, true
}

func tanRepPowRational(rep *tanRationalPowerRep, exp *big.Rat) (*tanRationalPowerRep, bool) {
	if rep == nil || exp == nil {
		return nil, false
	}
	if exp.IsInt() {
		return tanRepPowInteger(rep, exp)
	}
	c, ok := tanRatConstant(rep.rat)
	if !ok || c == nil || c.Sign() <= 0 {
		return nil, false
	}
	ratPart, twoPart, ok := rationalConstantPowerParts(c, exp)
	if !ok {
		return nil, false
	}
	return &tanRationalPowerRep{
		rat:    tanRatConst(ratPart),
		tExp:   new(big.Rat).Mul(rep.tExp, exp),
		qExp:   new(big.Rat).Mul(rep.qExp, exp),
		twoExp: new(big.Rat).Add(new(big.Rat).Mul(rep.twoExp, exp), twoPart),
	}, true
}

func tanRepMul(a, b *tanRationalPowerRep) *tanRationalPowerRep {
	return &tanRationalPowerRep{
		rat:    tanRatMul(a.rat, b.rat),
		tExp:   new(big.Rat).Add(a.tExp, b.tExp),
		qExp:   new(big.Rat).Add(a.qExp, b.qExp),
		twoExp: new(big.Rat).Add(a.twoExp, b.twoExp),
	}
}

func tanRepDiv(a, b *tanRationalPowerRep) *tanRationalPowerRep {
	return &tanRationalPowerRep{
		rat:    tanRatDiv(a.rat, b.rat),
		tExp:   new(big.Rat).Sub(a.tExp, b.tExp),
		qExp:   new(big.Rat).Sub(a.qExp, b.qExp),
		twoExp: new(big.Rat).Sub(a.twoExp, b.twoExp),
	}
}

func tanRepAdd(a, b *tanRationalPowerRep, sign int) (*tanRationalPowerRep, bool) {
	baseT, dtA, dtB, ok := commonExponentBase(a.tExp, b.tExp)
	if !ok {
		return nil, false
	}
	baseQ, dqA, dqB, ok := commonExponentBase(a.qExp, b.qExp)
	if !ok {
		return nil, false
	}
	baseTwo, d2A, d2B, ok := commonExponentBase(a.twoExp, b.twoExp)
	if !ok {
		return nil, false
	}
	ra := tanRatScaleByMonomials(a.rat, dtA, dqA, d2A)
	rb := tanRatScaleByMonomials(b.rat, dtB, dqB, d2B)
	if sign < 0 {
		rb = tanRatScale(rb, big.NewRat(-1, 1))
	}
	return &tanRationalPowerRep{
		rat:    tanRatAdd(ra, rb),
		tExp:   baseT,
		qExp:   baseQ,
		twoExp: baseTwo,
	}, true
}

func commonExponentBase(a, b *big.Rat) (*big.Rat, int64, int64, bool) {
	diff := new(big.Rat).Sub(a, b)
	if !diff.IsInt() || !diff.Num().IsInt64() {
		return nil, 0, 0, false
	}
	if a.Cmp(b) <= 0 {
		db := new(big.Rat).Sub(b, a)
		if !db.IsInt() || !db.Num().IsInt64() {
			return nil, 0, 0, false
		}
		return new(big.Rat).Set(a), 0, db.Num().Int64(), true
	}
	da := new(big.Rat).Sub(a, b)
	if !da.IsInt() || !da.Num().IsInt64() {
		return nil, 0, 0, false
	}
	return new(big.Rat).Set(b), da.Num().Int64(), 0, true
}

func tanRatConst(c *big.Rat) tanRationalMap {
	if c == nil || c.Sign() == 0 {
		return tanRationalMap{num: map[int64]*big.Rat{}, den: map[int64]*big.Rat{0: big.NewRat(1, 1)}}
	}
	return tanRationalMap{num: map[int64]*big.Rat{0: new(big.Rat).Set(c)}, den: map[int64]*big.Rat{0: big.NewRat(1, 1)}}
}

func tanRatFromPoly(p map[int64]*big.Rat) tanRationalMap {
	return tanRationalMap{num: polyCloneMap(p), den: map[int64]*big.Rat{0: big.NewRat(1, 1)}}
}

func tanRatClone(r tanRationalMap) tanRationalMap {
	return tanRationalMap{num: polyCloneMap(r.num), den: polyCloneMap(r.den)}
}

func tanRatScale(r tanRationalMap, c *big.Rat) tanRationalMap {
	out := tanRatClone(r)
	out.num = polyScaleMap(out.num, c)
	return out
}

func tanRatAdd(a, b tanRationalMap) tanRationalMap {
	num := polySubMap(polyMulMap(a.num, b.den), polyScaleMap(polyMulMap(b.num, a.den), big.NewRat(-1, 1)))
	return tanRationalMap{num: num, den: polyMulMap(a.den, b.den)}
}

func tanRatMul(a, b tanRationalMap) tanRationalMap {
	return tanRationalMap{num: polyMulMap(a.num, b.num), den: polyMulMap(a.den, b.den)}
}

func tanRatDiv(a, b tanRationalMap) tanRationalMap {
	return tanRationalMap{num: polyMulMap(a.num, b.den), den: polyMulMap(a.den, b.num)}
}

func tanRatConstant(r tanRationalMap) (*big.Rat, bool) {
	if len(r.num) == 0 {
		return big.NewRat(0, 1), true
	}
	if len(r.num) != 1 || len(r.den) != 1 {
		return nil, false
	}
	n, okN := r.num[0]
	d, okD := r.den[0]
	if !okN || !okD || n == nil || d == nil || d.Sign() == 0 {
		return nil, false
	}
	return new(big.Rat).Quo(n, d), true
}

func tanRatPowIntegerMap(rep tanRationalMap, n int64) tanRationalMap {
	if n == 0 {
		return tanRatConst(big.NewRat(1, 1))
	}
	base := tanRatClone(rep)
	if n < 0 {
		base = tanRatDiv(tanRatConst(big.NewRat(1, 1)), base)
		n = -n
	}
	out := tanRatConst(big.NewRat(1, 1))
	for i := int64(0); i < n; i++ {
		out = tanRatMul(out, base)
	}
	return out
}

func singleMonomialDegreeCoeffOne(p map[int64]*big.Rat) (int64, bool) {
	if len(p) != 1 {
		return 0, false
	}
	for d, c := range p {
		return d, c != nil && c.Cmp(big.NewRat(1, 1)) == 0
	}
	return 0, false
}

func tanRatScaleByMonomials(r tanRationalMap, tPow, qPow, twoPow int64) tanRationalMap {
	out := tanRatClone(r)
	if tPow > 0 {
		out.num = polyMulMap(out.num, map[int64]*big.Rat{tPow: big.NewRat(1, 1)})
	}
	if qPow > 0 {
		out.num = polyMulMap(out.num, polyBinomialPow(1, qPow))
	}
	if twoPow > 0 {
		out.num = polyScaleMap(out.num, pow2Rat(twoPow))
	}
	return out
}

func rationalConstantPowerParts(base, exp *big.Rat) (*big.Rat, *big.Rat, bool) {
	if base == nil || exp == nil || base.Sign() <= 0 {
		return nil, nil, false
	}
	if base.Cmp(big.NewRat(1, 1)) == 0 {
		return big.NewRat(1, 1), new(big.Rat), true
	}
	if exp.IsInt() && exp.Num().IsInt64() {
		return powRatInt(base, exp.Num().Int64()), new(big.Rat), true
	}
	if twoExp, ok := rationalPowerOfTwoExponent(base); ok {
		return big.NewRat(1, 1), new(big.Rat).Mul(twoExp, exp), true
	}
	if exact, ok := powRatRationalExact(base, exp); ok {
		return exact, new(big.Rat), true
	}
	return nil, nil, false
}

func splitPowerOfRational(base, exp *big.Rat) (*big.Rat, *big.Rat) {
	if base == nil || exp == nil || base.Sign() <= 0 {
		return nil, nil
	}
	if base.Cmp(big.NewRat(2, 1)) == 0 {
		return splitPowerOfTwo(exp)
	}
	if !exp.IsInt() || !exp.Num().IsInt64() {
		return nil, big.NewRat(1, 1)
	}
	return powRatInt(base, exp.Num().Int64()), new(big.Rat)
}

func powRatRationalExact(base, exp *big.Rat) (*big.Rat, bool) {
	if base == nil || exp == nil || base.Sign() <= 0 {
		return nil, false
	}
	if exp.IsInt() {
		if !exp.Num().IsInt64() {
			return nil, false
		}
		return powRatInt(base, exp.Num().Int64()), true
	}
	if !exp.Num().IsInt64() || !exp.Denom().IsInt64() {
		return nil, false
	}
	p := exp.Num().Int64()
	q := exp.Denom().Int64()
	if q <= 0 || q > 64 {
		return nil, false
	}
	numRoot, okNum := intNthRootExact(base.Num(), q)
	denRoot, okDen := intNthRootExact(base.Denom(), q)
	if !okNum || !okDen {
		return nil, false
	}
	root := new(big.Rat).SetFrac(numRoot, denRoot)
	return powRatInt(root, p), true
}

func intNthRootExact(n *big.Int, q int64) (*big.Int, bool) {
	if n == nil || n.Sign() < 0 || q <= 0 {
		return nil, false
	}
	if q == 1 || n.Sign() == 0 || n.Cmp(big.NewInt(1)) == 0 {
		return new(big.Int).Set(n), true
	}
	lo := big.NewInt(1)
	hi := new(big.Int).Lsh(big.NewInt(1), uint(n.BitLen()/int(q)+2))
	one := big.NewInt(1)
	for lo.Cmp(hi) <= 0 {
		mid := new(big.Int).Add(lo, hi)
		mid.Rsh(mid, 1)
		pow := new(big.Int).Exp(mid, big.NewInt(q), nil)
		switch pow.Cmp(n) {
		case 0:
			return mid, true
		case -1:
			lo.Add(mid, one)
		default:
			hi.Sub(mid, one)
		}
	}
	return nil, false
}

func rationalPowerOfTwoExponent(r *big.Rat) (*big.Rat, bool) {
	if r == nil || r.Sign() <= 0 {
		return nil, false
	}
	numExp, okNum := intPowerOfTwoExponent(r.Num())
	denExp, okDen := intPowerOfTwoExponent(r.Denom())
	if !okNum || !okDen {
		return nil, false
	}
	return big.NewRat(numExp-denExp, 1), true
}

func intPowerOfTwoExponent(n *big.Int) (int64, bool) {
	if n == nil || n.Sign() <= 0 {
		return 0, false
	}
	if n.Cmp(big.NewInt(1)) == 0 {
		return 0, true
	}
	if new(big.Int).And(n, new(big.Int).Sub(n, big.NewInt(1))).Sign() != 0 {
		return 0, false
	}
	return int64(n.BitLen() - 1), true
}

func powRatInt(base *big.Rat, n int64) *big.Rat {
	out := big.NewRat(1, 1)
	if n < 0 {
		for i := int64(0); i < -n; i++ {
			out.Quo(out, base)
		}
		return out
	}
	for i := int64(0); i < n; i++ {
		out.Mul(out, base)
	}
	return out
}

func pow2Rat(n int64) *big.Rat {
	return powRatInt(big.NewRat(2, 1), n)
}

func polyCloneMap(p map[int64]*big.Rat) map[int64]*big.Rat {
	out := make(map[int64]*big.Rat, len(p))
	for d, c := range p {
		if c == nil || c.Sign() == 0 {
			continue
		}
		out[d] = new(big.Rat).Set(c)
	}
	return out
}

func polyScaleMap(p map[int64]*big.Rat, c *big.Rat) map[int64]*big.Rat {
	out := make(map[int64]*big.Rat, len(p))
	if c == nil || c.Sign() == 0 {
		return out
	}
	for d, a := range p {
		if a == nil || a.Sign() == 0 {
			continue
		}
		v := new(big.Rat).Mul(a, c)
		if v.Sign() != 0 {
			out[d] = v
		}
	}
	return out
}

func polyMapSubstitutePower(p map[int64]*big.Rat, D int64) map[int64]*big.Rat {
	out := make(map[int64]*big.Rat, len(p))
	for d, c := range p {
		if c == nil || c.Sign() == 0 {
			continue
		}
		out[d*D] = new(big.Rat).Set(c)
	}
	return out
}

func absI64(v int64) int64 {
	if v < 0 {
		return -v
	}
	return v
}

// integrateRationalizedTrigBinomial returns ∫ v^K (1+v^(2D))^p dv as a string in the variable v,
// for integer p. The polynomial part is integrated by the power rule; the proper rational remainder
// (when p<0) is handed to the rational integrator, which produces the real log/arctan primitive.
func integrateRationalizedTrigBinomial(K, D, p int64) (string, bool) {
	if D <= 0 {
		return "", false
	}
	if p >= 0 {
		// Polynomial (Laurent) integrand: v^K · Σ_i C(p,i) v^(2D·i).
		var terms []string
		for i := int64(0); i <= p; i++ {
			coeff := new(big.Rat).SetInt(new(big.Int).Binomial(p, i))
			deg := K + 2*D*i
			terms = append(terms, integrateLaurentMonomial(coeff, deg))
		}
		out := joinSignedTerms(filterEmptyStrings(terms))
		if strings.TrimSpace(out) == "" {
			return "", false
		}
		return out, true
	}

	// p < 0: numerator monomial v^K over denominator (1+v^(2D))^|p|.
	absP := -p
	denom := polyBinomialPow(D, absP) // (1+v^(2D))^|p|, constant term 1

	var terms []string
	// Build the PROPER remainder over the squarefree-pole-free factor (1+v^(2D))^|p|, which the
	// rational integrator renders in REAL log/arctan form. The principal part at the v=0 pole (only
	// present when K<0) is split off and integrated by the power rule, so (1+v^(2D))^|p| is always
	// integrated IN ISOLATION — a coexisting v=0 pole would otherwise force a complex RootSum.
	var properNum map[int64]*big.Rat
	if K < 0 {
		// Pole of order s=|K| at v=0. Partial-fraction 1/(v^s·denom) = principal + B(v)/denom:
		//   principal = Σ_{i=0}^{s-1} c_i v^(i-s)   (c = power-series inverse of denom mod v^s),
		//   B(v)      = (1 − denom·Σ_{i<s} c_i v^i)/v^s   (exact division, deg B < deg denom).
		s := -K
		cinv := seriesInverse(denom, s)
		pLow := map[int64]*big.Rat{}
		for i := int64(0); i < s; i++ {
			if c, ok := cinv[i]; ok && c.Sign() != 0 {
				pLow[i] = c
				terms = append(terms, integrateLaurentMonomial(c, i-s))
			}
		}
		one := map[int64]*big.Rat{0: big.NewRat(1, 1)}
		properNum = polyExactDivByPow(polySubMap(one, polyMulMap(denom, pLow)), s)
	} else {
		// K ≥ 0: no v=0 pole. Reduce v^K modulo denom; the quotient is a polynomial (power rule) and
		// the remainder is the proper numerator over denom.
		quot, rem := polyDivide(map[int64]*big.Rat{K: big.NewRat(1, 1)}, denom)
		for _, deg := range tbzDegreesDescending(quot) {
			c := quot[deg]
			if c.Sign() == 0 {
				continue
			}
			terms = append(terms, integrateLaurentMonomial(c, deg))
		}
		properNum = rem
	}

	// Proper part properNum(v) / (1+v^(2D))^|p|: hand to the rational integrator (real primitive).
	if len(properNum) > 0 {
		numStr := polyMapToString(properNum)
		if strings.TrimSpace(stripOuterParens(numStr)) != "0" && numStr != "" {
			denomStr := "(1+v^(" + i64(2*D) + "))"
			if absP != 1 {
				denomStr += "^" + i64(absP)
			}
			properRes, err := integrateStringSentinel("("+numStr+")/("+denomStr+")", "v")
			if err != nil || properRes == "" || properRes == "Non-elementary integral" {
				return "", false
			}
			terms = append(terms, properRes)
		}
	}
	out := joinSignedTerms(filterEmptyStrings(terms))
	if strings.TrimSpace(out) == "" {
		return "", false
	}
	return out, true
}

// integrateLaurentMonomial returns ∫ coeff·v^deg dv as a string: coeff/(deg+1)·v^(deg+1), or
// coeff·log(v) when deg == -1.
func integrateLaurentMonomial(coeff *big.Rat, deg int64) string {
	if coeff == nil || coeff.Sign() == 0 {
		return ""
	}
	if deg == -1 {
		return renderCoeffTimes(coeff, "log(v)")
	}
	d1 := big.NewRat(deg+1, 1)
	c := new(big.Rat).Quo(coeff, d1)
	switch deg + 1 {
	case 0:
		return ""
	case 1:
		return renderCoeffTimes(c, "v")
	}
	return renderCoeffTimes(c, "v^"+i64(deg+1))
}

// --- factor collection -----------------------------------------------------

type trigBinomialFactor struct {
	fn     string
	scale  *big.Rat
	offset *big.Rat
	exp    *big.Rat // signed exponent (denominator factors are negated)
	argAST ast.Expr
}

func collectTrigBinomialFactors(e ast.Expr, expSign *big.Rat, variable string, rationalConst *big.Rat, factors *[]trigBinomialFactor) bool {
	switch node := e.(type) {
	case *ast.UnaryExpr:
		switch node.Op {
		case ast.UnaryMinus:
			rationalConst.Neg(rationalConst)
			return collectTrigBinomialFactors(node.Expr, expSign, variable, rationalConst, factors)
		case ast.UnaryPlus:
			return collectTrigBinomialFactors(node.Expr, expSign, variable, rationalConst, factors)
		}
		return false
	case *ast.BinaryExpr:
		switch node.Op {
		case ast.BinaryMul:
			return collectTrigBinomialFactors(node.Left, expSign, variable, rationalConst, factors) &&
				collectTrigBinomialFactors(node.Right, expSign, variable, rationalConst, factors)
		case ast.BinaryDiv:
			neg := new(big.Rat).Neg(expSign)
			return collectTrigBinomialFactors(node.Left, expSign, variable, rationalConst, factors) &&
				collectTrigBinomialFactors(node.Right, neg, variable, rationalConst, factors)
		}
	}
	if fn, arg, e2, ok := matchTrigRationalPower(e); ok {
		argStr := strings.TrimSpace(stripOuterParens(formatExpr(arg)))
		aff, ok := detectAffineTrigArg(argStr, variable)
		if !ok || aff == nil || aff.Scale == nil || aff.Scale.Sign() == 0 {
			return false
		}
		off := aff.Offset
		if off == nil {
			off = new(big.Rat)
		}
		*factors = append(*factors, trigBinomialFactor{
			fn:     fn,
			scale:  new(big.Rat).Set(aff.Scale),
			offset: new(big.Rat).Set(off),
			exp:    new(big.Rat).Mul(e2, expSign),
			argAST: arg,
		})
		return true
	}
	if val, ok := extractNumericConstant(e); ok && val != nil {
		if expSign.Sign() > 0 {
			rationalConst.Mul(rationalConst, val)
		} else {
			if val.Sign() == 0 {
				return false
			}
			rationalConst.Quo(rationalConst, val)
		}
		return true
	}
	return false
}

func applyTrigExponent(fn string, eff, m, n *big.Rat) {
	switch fn {
	case "sin":
		m.Add(m, eff)
	case "cos":
		n.Add(n, eff)
	case "tan":
		m.Add(m, eff)
		n.Sub(n, eff)
	case "cot":
		m.Sub(m, eff)
		n.Add(n, eff)
	case "sec":
		n.Sub(n, eff)
	case "csc":
		m.Sub(m, eff)
	}
}

// splitPowerOfTwo splits 2^e = 2^i · 2^f (i = floor(e), f ∈ [0,1)) into the rational factor 2^i and
// the leftover fractional exponent f.
func splitPowerOfTwo(e *big.Rat) (ratFactor *big.Rat, frac *big.Rat) {
	if e == nil || e.Sign() == 0 {
		return big.NewRat(1, 1), new(big.Rat)
	}
	i := new(big.Int).Div(e.Num(), e.Denom()) // Euclidean division: floor for positive denominator
	frac = new(big.Rat).Sub(e, new(big.Rat).SetInt(i))
	ratFactor = big.NewRat(1, 1)
	pow := new(big.Int).Abs(i)
	twoPow := new(big.Int).Exp(big.NewInt(2), pow, nil)
	if i.Sign() >= 0 {
		ratFactor.SetInt(twoPow)
	} else {
		ratFactor.SetFrac(big.NewInt(1), twoPow)
	}
	return ratFactor, frac
}

// --- small dense univariate polynomial helpers (degree -> coefficient) ------

// polyBinomialPow returns (1 + v^(2D))^e as a degree->coeff map.
func polyBinomialPow(D, e int64) map[int64]*big.Rat {
	out := map[int64]*big.Rat{}
	for i := int64(0); i <= e; i++ {
		out[2*D*i] = new(big.Rat).SetInt(new(big.Int).Binomial(e, i))
	}
	return out
}

// polyMulMap returns the product a·b as a degree->coeff map.
func polyMulMap(a, b map[int64]*big.Rat) map[int64]*big.Rat {
	out := map[int64]*big.Rat{}
	for da, ca := range a {
		if ca.Sign() == 0 {
			continue
		}
		for db, cb := range b {
			if cb.Sign() == 0 {
				continue
			}
			term := new(big.Rat).Mul(ca, cb)
			if cur, ok := out[da+db]; ok {
				cur.Add(cur, term)
				if cur.Sign() == 0 {
					delete(out, da+db)
				}
			} else {
				out[da+db] = term
			}
		}
	}
	return out
}

// polySubMap returns a−b as a degree->coeff map.
func polySubMap(a, b map[int64]*big.Rat) map[int64]*big.Rat {
	out := map[int64]*big.Rat{}
	for d, c := range a {
		if c.Sign() != 0 {
			out[d] = new(big.Rat).Set(c)
		}
	}
	for d, c := range b {
		if c.Sign() == 0 {
			continue
		}
		if cur, ok := out[d]; ok {
			cur.Sub(cur, c)
			if cur.Sign() == 0 {
				delete(out, d)
			}
		} else {
			out[d] = new(big.Rat).Neg(c)
		}
	}
	return out
}

// polyExactDivByPow divides a polynomial exactly by v^s (every term of degree < s must vanish, which
// holds by construction here). Returns the degree->coeff map of the quotient.
func polyExactDivByPow(p map[int64]*big.Rat, s int64) map[int64]*big.Rat {
	out := map[int64]*big.Rat{}
	for d, c := range p {
		if c.Sign() == 0 {
			continue
		}
		out[d-s] = new(big.Rat).Set(c)
	}
	return out
}

// seriesInverse returns the first s coefficients (degrees 0..s-1) of the power-series inverse of q,
// i.e. c with q·c ≡ 1 (mod v^s). Requires q[0] ≠ 0. Computed by the standard recurrence
// c_0 = 1/q_0, c_k = −(1/q_0)·Σ_{j=1}^{k} q_j·c_{k-j}.
func seriesInverse(q map[int64]*big.Rat, s int64) map[int64]*big.Rat {
	c := map[int64]*big.Rat{}
	q0 := q[0]
	if q0 == nil || q0.Sign() == 0 {
		return c
	}
	inv0 := new(big.Rat).Inv(q0)
	for k := int64(0); k < s; k++ {
		if k == 0 {
			c[0] = new(big.Rat).Set(inv0)
			continue
		}
		acc := new(big.Rat)
		for j := int64(1); j <= k; j++ {
			qj, ok := q[j]
			if !ok || qj.Sign() == 0 {
				continue
			}
			ck, ok := c[k-j]
			if !ok || ck.Sign() == 0 {
				continue
			}
			acc.Add(acc, new(big.Rat).Mul(qj, ck))
		}
		acc.Mul(acc, inv0)
		acc.Neg(acc)
		c[k] = acc
	}
	return c
}

func tbzPolyDegree(p map[int64]*big.Rat) int64 {
	deg := int64(-1)
	for d, c := range p {
		if c.Sign() != 0 && d > deg {
			deg = d
		}
	}
	return deg
}

// tbzDegreesDescending returns the degrees present in p, highest first. Answer terms are
// appended in this order: a map range would print them in a different order on each call
// (Ferratica-mbltg).
func tbzDegreesDescending(p map[int64]*big.Rat) []int64 {
	degs := make([]int64, 0, len(p))
	for deg := range p {
		degs = append(degs, deg)
	}
	sort.Slice(degs, func(i, j int) bool { return degs[i] > degs[j] })
	return degs
}

// polyDivide returns quotient and remainder of num / den (deg(rem) < deg(den)).
func polyDivide(num, den map[int64]*big.Rat) (quot, rem map[int64]*big.Rat) {
	quot = map[int64]*big.Rat{}
	rem = map[int64]*big.Rat{}
	for d, c := range num {
		if c.Sign() != 0 {
			rem[d] = new(big.Rat).Set(c)
		}
	}
	denDeg := tbzPolyDegree(den)
	if denDeg < 0 {
		return quot, rem
	}
	denLead := den[denDeg]
	for {
		rDeg := tbzPolyDegree(rem)
		if rDeg < denDeg {
			break
		}
		shift := rDeg - denDeg
		factor := new(big.Rat).Quo(rem[rDeg], denLead)
		quot[shift] = factor
		for d, c := range den {
			term := new(big.Rat).Mul(c, factor)
			cur, ok := rem[d+shift]
			if !ok {
				cur = new(big.Rat)
			}
			cur = new(big.Rat).Sub(cur, term)
			if cur.Sign() == 0 {
				delete(rem, d+shift)
			} else {
				rem[d+shift] = cur
			}
		}
	}
	return quot, rem
}

type rationalLinearFactor struct {
	root *big.Rat
	mult int
}

func integrateRationalMapPreferLinearSplit(num, den map[int64]*big.Rat) (string, bool) {
	if tbzPolyDegree(num) < 0 || tbzPolyDegree(den) < 0 {
		return "", false
	}
	terms := []string{}
	quot, rem := polyDivide(num, den)
	for _, deg := range tbzDegreesDescending(quot) {
		if c := quot[deg]; c != nil && c.Sign() != 0 {
			terms = append(terms, integrateLaurentMonomial(c, deg))
		}
	}
	if len(rem) == 0 {
		return joinSignedTerms(filterEmptyStrings(terms)), true
	}
	splitTerms, ok := integrateProperRationalWithLinearSplit(rem, den)
	if ok {
		terms = append(terms, splitTerms...)
		out := joinSignedTerms(filterEmptyStrings(terms))
		return strings.TrimSpace(out), strings.TrimSpace(out) != ""
	}
	rationalV := "(" + polyMapToString(rem) + ")/(" + polyMapToString(den) + ")"
	vAnti, err := integrateStringSentinel(rationalV, "v")
	if err != nil || strings.TrimSpace(vAnti) == "" || strings.Contains(vAnti, "Non-elementary") {
		return "", false
	}
	terms = append(terms, vAnti)
	out := joinSignedTerms(filterEmptyStrings(terms))
	return strings.TrimSpace(out), strings.TrimSpace(out) != ""
}

func integrateProperRationalWithLinearSplit(num, den map[int64]*big.Rat) ([]string, bool) {
	factors, cofactor, ok := rationalLinearFactorsOfMap(den)
	if !ok || len(factors) == 0 {
		return nil, false
	}
	qDeg := tbzPolyDegree(cofactor)
	if qDeg < 0 {
		return nil, false
	}
	denDeg := tbzPolyDegree(den)
	if denDeg <= 0 {
		return nil, false
	}

	type basisTerm struct {
		kind string
		root *big.Rat
		pow  int
		deg  int64
		poly map[int64]*big.Rat
	}
	var basis []basisTerm
	for _, f := range factors {
		for k := 1; k <= f.mult; k++ {
			divisor := polyLinearFactorPow(f.root, k)
			q, r := polyDivide(den, divisor)
			if len(r) != 0 {
				return nil, false
			}
			basis = append(basis, basisTerm{kind: "linear", root: new(big.Rat).Set(f.root), pow: k, poly: q})
		}
	}
	if qDeg > 0 {
		qBasis, r := polyDivide(den, cofactor)
		if len(r) != 0 {
			return nil, false
		}
		for d := int64(0); d < qDeg; d++ {
			basis = append(basis, basisTerm{kind: "cofactor", deg: d, poly: polyMulMap(map[int64]*big.Rat{d: big.NewRat(1, 1)}, qBasis)})
		}
	}
	if len(basis) != int(denDeg) {
		return nil, false
	}

	matrix := make([][]*big.Rat, int(denDeg))
	rhs := make([]*big.Rat, int(denDeg))
	for row := int64(0); row < denDeg; row++ {
		rowIdx := int(row)
		matrix[rowIdx] = make([]*big.Rat, len(basis))
		for col, b := range basis {
			if c, ok := b.poly[row]; ok && c != nil {
				matrix[rowIdx][col] = new(big.Rat).Set(c)
			} else {
				matrix[rowIdx][col] = new(big.Rat)
			}
		}
		if c, ok := num[row]; ok && c != nil {
			rhs[rowIdx] = new(big.Rat).Set(c)
		} else {
			rhs[rowIdx] = new(big.Rat)
		}
	}
	sol, ok := solveRationalLinearSystem(matrix, rhs)
	if !ok || len(sol) != len(basis) {
		return nil, false
	}

	terms := []string{}
	cofactorNum := map[int64]*big.Rat{}
	for i, b := range basis {
		c := sol[i]
		if c == nil || c.Sign() == 0 {
			continue
		}
		switch b.kind {
		case "linear":
			terms = append(terms, integrateLinearPrincipalPart(c, b.root, b.pow))
		case "cofactor":
			cofactorNum[b.deg] = new(big.Rat).Set(c)
		}
	}
	if len(cofactorNum) > 0 && qDeg > 0 {
		res, ok := integrateCofactorByMonomialLinearity(cofactorNum, cofactor)
		if !ok {
			rationalV := "(" + polyMapToString(cofactorNum) + ")/(" + polyMapToString(cofactor) + ")"
			var err error
			res, err = integrateStringSentinel(rationalV, "v")
			if err != nil || strings.TrimSpace(res) == "" || strings.Contains(res, "Non-elementary") {
				return nil, false
			}
		}
		terms = append(terms, res)
	}
	return filterEmptyStrings(terms), true
}

func integrateCofactorByMonomialLinearity(num, den map[int64]*big.Rat) (string, bool) {
	if len(num) == 0 {
		return "", true
	}
	if !isOnePlusPurePower(den) {
		return "", false
	}
	var terms []string
	degs := make([]int64, 0, len(num))
	for d := range num {
		degs = append(degs, d)
	}
	sort.Slice(degs, func(i, j int) bool { return degs[i] < degs[j] })
	denStr := polyMapToString(den)
	for _, d := range degs {
		c := num[d]
		if c == nil || c.Sign() == 0 {
			continue
		}
		mono := polyMapToString(map[int64]*big.Rat{d: c})
		res, err := integrateStringSentinel("("+mono+")/("+denStr+")", "v")
		if err != nil || strings.TrimSpace(res) == "" || strings.Contains(res, "Non-elementary") {
			return "", false
		}
		terms = append(terms, res)
	}
	out := joinSignedTerms(filterEmptyStrings(terms))
	return strings.TrimSpace(out), strings.TrimSpace(out) != ""
}

func isOnePlusPurePower(p map[int64]*big.Rat) bool {
	if len(p) != 2 {
		return false
	}
	c0, ok0 := p[0]
	if !ok0 || c0 == nil || c0.Cmp(big.NewRat(1, 1)) != 0 {
		return false
	}
	for d, c := range p {
		if d == 0 {
			continue
		}
		return d > 1 && c != nil && c.Cmp(big.NewRat(1, 1)) == 0
	}
	return false
}

func integrateLinearPrincipalPart(coeff, root *big.Rat, pow int) string {
	if coeff == nil || coeff.Sign() == 0 || root == nil || pow <= 0 {
		return ""
	}
	lin := linearFactorString(root)
	if pow == 1 {
		return renderCoeffTimes(coeff, "log("+lin+")")
	}
	denomPow := pow - 1
	c := new(big.Rat).Quo(coeff, big.NewRat(int64(-denomPow), 1))
	body := "1/(" + lin + ")"
	if denomPow > 1 {
		body = "1/((" + lin + ")^" + i64(int64(denomPow)) + ")"
	}
	return renderCoeffTimes(c, body)
}

func linearFactorString(root *big.Rat) string {
	if root == nil || root.Sign() == 0 {
		return "v"
	}
	if root.Sign() > 0 {
		return "v - " + root.RatString()
	}
	return "v + " + new(big.Rat).Neg(root).RatString()
}

func rationalLinearFactorsOfMap(p map[int64]*big.Rat) ([]rationalLinearFactor, map[int64]*big.Rat, bool) {
	cur := polyCloneMap(p)
	var factors []rationalLinearFactor
	for {
		root, ok := findRationalRootMap(cur)
		if !ok {
			break
		}
		mult := 0
		for {
			q, rem := polyDivideByLinearRoot(cur, root)
			if rem == nil || rem.Sign() != 0 {
				break
			}
			cur = q
			mult++
			if tbzPolyDegree(cur) <= 0 {
				break
			}
		}
		if mult == 0 {
			break
		}
		factors = append(factors, rationalLinearFactor{root: new(big.Rat).Set(root), mult: mult})
		if tbzPolyDegree(cur) <= 0 {
			break
		}
	}
	return factors, cur, true
}

func findRationalRootMap(p map[int64]*big.Rat) (*big.Rat, bool) {
	if tbzPolyDegree(p) <= 0 {
		return nil, false
	}
	cands, ok := rationalRootCandidatesMap(p)
	if !ok {
		return nil, false
	}
	for _, r := range cands {
		if polyEvalRat(p, r).Sign() == 0 {
			return r, true
		}
	}
	return nil, false
}

func rationalRootCandidatesMap(p map[int64]*big.Rat) ([]*big.Rat, bool) {
	deg := tbzPolyDegree(p)
	if deg <= 0 {
		return nil, false
	}
	lcm := big.NewInt(1)
	for _, c := range p {
		if c == nil {
			continue
		}
		lcm = lcmBig(lcm, c.Denom())
		if lcm.BitLen() > 52 {
			return nil, false
		}
	}
	intCoeffs := map[int64]*big.Int{}
	for d, c := range p {
		if c == nil || c.Sign() == 0 {
			continue
		}
		v := new(big.Int).Mul(c.Num(), new(big.Int).Quo(new(big.Int).Set(lcm), c.Denom()))
		intCoeffs[d] = v
	}
	lead := intCoeffs[deg]
	if lead == nil || lead.Sign() == 0 || !new(big.Int).Abs(lead).IsInt64() {
		return nil, false
	}
	constant := intCoeffs[0]
	if constant == nil {
		return []*big.Rat{big.NewRat(0, 1)}, true
	}
	if !new(big.Int).Abs(constant).IsInt64() {
		return nil, false
	}
	pDivs := positiveDivisorsI64(absBigIntI64(constant))
	qDivs := positiveDivisorsI64(absBigIntI64(lead))
	seen := map[string]bool{}
	var out []*big.Rat
	for _, pn := range pDivs {
		for _, qd := range qDivs {
			for _, sign := range []int64{1, -1} {
				r := big.NewRat(sign*pn, qd)
				key := r.RatString()
				if !seen[key] {
					seen[key] = true
					out = append(out, r)
				}
			}
		}
	}
	sort.Slice(out, func(i, j int) bool { return out[i].Cmp(out[j]) < 0 })
	return out, true
}

func positiveDivisorsI64(n int64) []int64 {
	if n < 0 {
		n = -n
	}
	if n == 0 {
		return []int64{0}
	}
	var out []int64
	for d := int64(1); d*d <= n; d++ {
		if n%d == 0 {
			out = append(out, d)
			if d != n/d {
				out = append(out, n/d)
			}
		}
	}
	sort.Slice(out, func(i, j int) bool { return out[i] < out[j] })
	return out
}

func absBigIntI64(x *big.Int) int64 {
	if x == nil {
		return 0
	}
	return new(big.Int).Abs(x).Int64()
}

func polyEvalRat(p map[int64]*big.Rat, x *big.Rat) *big.Rat {
	if x == nil {
		return new(big.Rat)
	}
	acc := new(big.Rat)
	for d, c := range p {
		if c == nil || c.Sign() == 0 {
			continue
		}
		term := new(big.Rat).Set(c)
		if d > 0 {
			term.Mul(term, powRatInt(x, d))
		}
		acc.Add(acc, term)
	}
	return acc
}

func polyDivideByLinearRoot(p map[int64]*big.Rat, root *big.Rat) (map[int64]*big.Rat, *big.Rat) {
	deg := tbzPolyDegree(p)
	if deg <= 0 || root == nil {
		return map[int64]*big.Rat{}, polyEvalRat(p, root)
	}
	q := map[int64]*big.Rat{}
	b := coeffAtDegree(p, deg)
	q[deg-1] = new(big.Rat).Set(b)
	for k := deg - 1; k >= 1; k-- {
		b = new(big.Rat).Add(coeffAtDegree(p, k), new(big.Rat).Mul(root, b))
		if b.Sign() != 0 {
			q[k-1] = new(big.Rat).Set(b)
		}
	}
	rem := new(big.Rat).Add(coeffAtDegree(p, 0), new(big.Rat).Mul(root, b))
	return q, rem
}

func coeffAtDegree(p map[int64]*big.Rat, d int64) *big.Rat {
	if c, ok := p[d]; ok && c != nil {
		return new(big.Rat).Set(c)
	}
	return new(big.Rat)
}

func polyLinearFactorPow(root *big.Rat, pow int) map[int64]*big.Rat {
	base := map[int64]*big.Rat{1: big.NewRat(1, 1)}
	if root != nil && root.Sign() != 0 {
		base[0] = new(big.Rat).Neg(root)
	}
	out := map[int64]*big.Rat{0: big.NewRat(1, 1)}
	for i := 0; i < pow; i++ {
		out = polyMulMap(out, base)
	}
	return out
}

func solveRationalLinearSystem(a [][]*big.Rat, b []*big.Rat) ([]*big.Rat, bool) {
	n := len(a)
	if n == 0 || len(b) != n {
		return nil, false
	}
	for i := range a {
		if len(a[i]) != n {
			return nil, false
		}
	}
	mat := make([][]*big.Rat, n)
	for i := 0; i < n; i++ {
		mat[i] = make([]*big.Rat, n+1)
		for j := 0; j < n; j++ {
			if a[i][j] == nil {
				mat[i][j] = new(big.Rat)
			} else {
				mat[i][j] = new(big.Rat).Set(a[i][j])
			}
		}
		if b[i] == nil {
			mat[i][n] = new(big.Rat)
		} else {
			mat[i][n] = new(big.Rat).Set(b[i])
		}
	}
	for col := 0; col < n; col++ {
		pivot := -1
		for row := col; row < n; row++ {
			if mat[row][col].Sign() != 0 {
				pivot = row
				break
			}
		}
		if pivot < 0 {
			return nil, false
		}
		if pivot != col {
			mat[pivot], mat[col] = mat[col], mat[pivot]
		}
		pv := new(big.Rat).Set(mat[col][col])
		for j := col; j <= n; j++ {
			mat[col][j].Quo(mat[col][j], pv)
		}
		for row := 0; row < n; row++ {
			if row == col || mat[row][col].Sign() == 0 {
				continue
			}
			factor := new(big.Rat).Set(mat[row][col])
			for j := col; j <= n; j++ {
				mat[row][j].Sub(mat[row][j], new(big.Rat).Mul(factor, mat[col][j]))
			}
		}
	}
	out := make([]*big.Rat, n)
	for i := 0; i < n; i++ {
		out[i] = new(big.Rat).Set(mat[i][n])
	}
	return out, true
}

// polyMapToString renders a degree->coeff polynomial as a parseable expression in v.
func polyMapToString(p map[int64]*big.Rat) string {
	maxDeg := tbzPolyDegree(p)
	if maxDeg < 0 {
		return "0"
	}
	var terms []string
	for d := maxDeg; d >= 0; d-- {
		c, ok := p[d]
		if !ok || c.Sign() == 0 {
			continue
		}
		switch d {
		case 0:
			terms = append(terms, renderCoeffTimes(c, "1"))
		case 1:
			terms = append(terms, renderCoeffTimes(c, "v"))
		default:
			terms = append(terms, renderCoeffTimes(c, "v^"+i64(d)))
		}
	}
	out := joinSignedTerms(filterEmptyStrings(terms))
	if out == "" {
		return "0"
	}
	return out
}

func i64(v int64) string {
	return new(big.Int).SetInt64(v).String()
}
