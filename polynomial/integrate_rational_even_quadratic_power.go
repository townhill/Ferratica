package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateRationalOverEvenQuadraticPower integrates N(u)/(u^k · (B2·u^2+B0)^n) where N is a
// polynomial in u (coefficients may be parametric), k ≥ 0, n ≥ 1, and Q=B2·u^2+B0 is an EVEN
// quadratic with x-free coefficients B2≠0,B0≠0. All finite poles are u=0 (order k) and the
// conjugate pair from Q (order n); partial fractions over the parameter field need only truncated
// power-series arithmetic at u=0 plus a linear solve for the Q-tower coefficients — no root-finding
// over the splitting field and no subresultant/Groebner residue reduction (which swells
// super-exponentially over a multi-parameter coefficient field: RUBI 1.1.1
// 1/((a+b*x)^4*(c+d*x)^(3/2)) via u=sqrt(c+d*x) spun >2h). Every term integrates in closed form:
// the u=0 principal part and the ∫u/Q^j pieces by the power rule (with log at the boundary), each
// ∫1/Q^j reduced to ∫1/Q by the standard recurrence. After making Q monic, the base case is
// ∫du/(u²+B0) = arctan(u/sqrt(B0))/sqrt(B0), using one shared algebraic square root. Result
// verified by the exact partial-fraction identity, then integrated term-wise.
//
// DETECT: expr = Div(N, D). N must be numeratorIsPolynomialInVar in `variable`. D must be a
// product of: an optional variable^k (or bare variable), exactly ONE factor Pow(Qbase, n) (or bare
// Qbase) whose base Qbase parses to an even quadratic B2·variable^2+B0 with x-free coefficients and
// NO linear term, and any number of x-free constant factors (folded into an overall unit). Gated to
// the parametric family only (exprHasFreeParameters) — purely numeric even-quadratic rationals keep
// their existing numeric arctan routes. Orders are determined by the input.
//
// PARTIAL FRACTIONS over the parameter field K=ℚ(params): after splitting off the polynomial part P
// by one exact PolyOverField division (numPoly = P·den + R, den = u^k·Q^n, deg R < deg den), the
// remainder is decomposed as
//
//	R  ==  Σ_{i=1}^{k} a_i·u^{k-i}·Q^n  +  Σ_{j=1}^{n} (C_j·u+D_j)·u^k·Q^{n-j}
//
// by solving the square (k+2n)×(k+2n) linear system obtained from equating coefficients of
// u^0..u^{k+2n-1} on both sides — exact Gauss-Jordan elimination over RationalFunc via
// SolveLinearSystem. Multivariate coefficients are specialized only after the
// same reduction has been performed over a single formal quadratic coefficient.
//
// CORRECTNESS CERTIFICATE (mandatory, before assembly): the decomposition is verified EXACTLY as a
// PolyOverField identity in u over K,
//
//	P·den + Σ_i a_i·u^{k-i}·Q^n + Σ_j (C_j·u+D_j)·u^k·Q^{n-j}  ==  numPoly
//
// via Sub + IsZero (mirroring multiLinearPowerPartialFractionIdentityHolds). A failed identity
// declines outright — nothing is shipped on a heuristic or ill-conditioned solve.
//
// Each proved term then integrates by a textbook exact formula: the polynomial part and the u=0
// principal part by the power rule (log at the boundary term), and each (C_j u+D_j)/Q^j term via
//
//	∫ C_j·u/Q^j du = C_j/(2·B2) · [ log(Q) if j=1 ; Q^{1-j}/(1-j) if j≥2 ]
//	∫ D_j/Q^j du   = D_j·I_j,  I_1 = ∫du/Q,  I_j = u/(2·B0·(j-1)·Q^{j-1}) + (2j-3)/(2·B0·(j-1))·I_{j-1}
//	I_1 = arctan(u/sqrt(B0))/sqrt(B0) after the exact monic normalization Q=u²+B0
//
// The I_j recurrence is expanded bottom-up (independent of the D_j) into, for each j, a rational
// part Σ_m coeff_m·u/Q^m (m=1..j-1) plus a scalar λ_j multiplying I_1; the D_j-weighted sums of
// these are accumulated once and emitted as a handful of power-rule terms plus one arctan term.
//
// CORRECTNESS CERTIFICATE (arctan): the partial-fraction identity above is proved exactly over K,
// and every term's antiderivative is a textbook exact formula (power rule / log / the ∫1/Q^j
// recurrence bottoming at arctan). If s²=B0, then
// d/du[arctan(u/s)/s] = (1/s²)/(1+u²/s²) = 1/(u²+B0). Reusing the SAME s is essential:
// sqrt(1/B0)/sqrt(B0)=1/B0 is false for principal symbolic square roots when B0 is negative, and
// previously reversed the sign of every hyperbolic member of this family. For B0<0 this arctan is
// the complex presentation of the equivalent real atanh/log primitive, up to a branch constant.
// The exact partial-fraction certificate plus this single-radical identity certifies the assembled
// result without re-entering the expensive generic verifier.
func tryIntegrateRationalOverEvenQuadraticPower(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}

	// PARAMETRIC-ONLY GATE: mirrors the sibling handlers — purely numeric even-quadratic
	// rationals stay on the existing numeric arctan routes.
	if !exprHasFreeParameters(expr, variable) {
		return "", false
	}

	// Robust shape recovery via the field builder rather than a literal AST match: the caller is
	// frequently a recursively-substituted integrand (e.g. the linear-radicand handler passes
	// 1/((a+b*(u^2-c)/d)^4*u^3)*(2*u)/d for sqrt(c+d*x) integrals — a top-level product of
	// divisions, not a clean N/(u^k*Q^n)). Normalizing to a single rational function in `variable`
	// over the parameter field and then FACTORING the denominator as u^k*(u^2+rho)^n handles every
	// spelling of the same integrand.
	fb := NewFieldBuilder(variable)
	rf, rfErr := fb.BuildNormalized(expr)
	if rfErr != nil || rf == nil || fb.Field == nil || len(fb.Field.Extensions) != 0 {
		return "", false
	}
	numPoly := convertPolyMVToPolyOverField(rf.Num, variable)
	denPoly := convertPolyMVToPolyOverField(rf.Den, variable)
	if numPoly == nil || numPoly.IsZero() || denPoly == nil || denPoly.IsZero() || denPoly.Degree() < 2 {
		return "", false
	}

	k, rho, n, denLead, okf := factorEvenQuadraticPowerDenominator(denPoly, variable)
	if !okf {
		return "", false
	}
	if n < 1 || k < 0 {
		return "", false
	}
	// The identities below depend on one constant rho, not on how rho is
	// expressed in K. For multivariate coefficients, reduce each numerator
	// monomial over Q(r) first and specialize r=rho only in the output.
	// Linearity commutes with this specialization. This replaces the former
	// parameter-count decline, without changing or truncating Hermite reduction.
	if n >= 3 {
		paramSet := map[string]bool{}
		collectFreeSymbols(expr, paramSet)
		delete(paramSet, variable)
		delete(paramSet, "pi")
		if len(paramSet) > 2 {
			return integrateEvenQuadraticWithFormalCoefficient(expr, variable, fb, numPoly, k, rho, n, denLead)
		}
	}
	// den = denLead * u^k * (u^2+rho)^n, so fold denLead into the numerator and use the MONIC
	// atom Q = u^2 + rho (B2=1, B0=rho); the overall unit is then 1.
	if denLead == nil || denLead.IsZero() {
		return "", false
	}
	if !denLead.IsOne() {
		numPoly = scalePolyOverField(numPoly, denLead.Inv().Simplify())
	}
	B2 := rationalOne
	B0 := rho
	unit := rationalOne
	qBaseAST, qErr := parser.Parse(fmt.Sprintf("%s^2 + (%s)", variable, rho.String()))
	if len(qErr) > 0 || qBaseAST == nil {
		return "", false
	}
	_ = unit

	// Q(u) = B2*u^2 + B0, built directly from the exact B2/B0 RationalFuncs (never from the raw
	// expr), and Q^n by repeated multiplication.
	Q := NewPolyOverFieldMonomial(variable, B2, 2).Add(NewPolyOverFieldConst(B0))
	if Q.IsZero() {
		return "", false
	}
	// qPow[p] = Q^p for p = 0..n-1 (needed for the Q^{n-j} cofactors below); Qn = Q^n.
	qPow := make([]*PolyOverField, n)
	cur := NewPolyOverFieldConst(rationalOne)
	for p := 0; p < n; p++ {
		qPow[p] = cur
		cur = cur.Mul(Q)
	}
	Qn := cur
	uK := NewPolyOverFieldConst(rationalOne)
	if k > 0 {
		uK = NewPolyOverFieldMonomial(variable, rationalOne, k)
	}
	den := uK.Mul(Qn)
	if den.IsZero() {
		return "", false
	}

	P, R, divErr := PolyDivide(numPoly, den)
	if divErr != nil || P == nil || R == nil {
		return "", false
	}

	// Build the basis polynomials for the k+2n unknowns {a_1..a_k, C_1..C_n, D_1..D_n}:
	//   a_i basis (i=1..k): u^{k-i} * Q^n
	//   C_j basis (j=1..n): u^{k+1} * Q^{n-j}
	//   D_j basis (j=1..n): u^{k}   * Q^{n-j}
	size := k + 2*n
	basis := make([]*PolyOverField, 0, size)
	for i := 1; i <= k; i++ {
		uPow := NewPolyOverFieldConst(rationalOne)
		if k-i > 0 {
			uPow = NewPolyOverFieldMonomial(variable, rationalOne, k-i)
		}
		basis = append(basis, uPow.Mul(Qn))
	}
	uKPlus1 := NewPolyOverFieldMonomial(variable, rationalOne, k+1)
	for j := 1; j <= n; j++ {
		basis = append(basis, uKPlus1.Mul(qPow[n-j]))
	}
	for j := 1; j <= n; j++ {
		basis = append(basis, uK.Mul(qPow[n-j]))
	}
	if len(basis) != size {
		return "", false
	}

	M := NewRFMatrix(size, size)
	bvec := make([]*RationalFunc, size)
	for row := 0; row < size; row++ {
		for col := 0; col < size; col++ {
			M.Set(row, col, coeffAtPolyOverField(basis[col], row))
		}
		bvec[row] = coeffAtPolyOverField(R, row)
	}
	sol, solErr := SolveLinearSystem(M, bvec)
	if solErr != nil || len(sol) != size {
		return "", false
	}
	a := sol[0:k]
	Cs := sol[k : k+n]
	Ds := sol[k+n : k+2*n]

	// EXACT IDENTITY PROOF (the handler's whole verification — see the function comment):
	// P·den + Σ_i a_i·u^{k-i}·Q^n + Σ_j (C_j·u+D_j)·u^k·Q^{n-j} == numPoly as PolyOverField in
	// `variable` over K.
	lhs := P.Mul(den)
	for i := 1; i <= k; i++ {
		lhs = lhs.Add(NewPolyOverFieldConst(a[i-1]).Mul(basis[i-1]))
	}
	for j := 1; j <= n; j++ {
		cTerm := NewPolyOverFieldConst(Cs[j-1]).Mul(basis[k+j-1])
		dTerm := NewPolyOverFieldConst(Ds[j-1]).Mul(basis[k+n+j-1])
		lhs = lhs.Add(cTerm).Add(dTerm)
	}
	if !lhs.Sub(numPoly).IsZero() {
		return "", false
	}

	wStr := strings.TrimSpace(formatExpr(qBaseAST))
	if wStr == "" {
		return "", false
	}
	atoms := rationalOverEvenQuadraticAtoms(B2, B0)

	terms := make([]string, 0, size+P.Degree()+1)

	// Polynomial part (only present for an improper numerator): p_t·u^t integrates to
	// p_t·u^{t+1}/(t+1).
	for t := 0; t <= P.Degree(); t++ {
		pt := coeffAtPolyOverField(P, t)
		if pt == nil || pt.IsZero() {
			continue
		}
		coeff := multiLinearPowerReduceCoefficient(pt.Div(NewRationalFuncFromInt(t+1)).Simplify(), atoms)
		if coeff == nil || coeff.IsZero() {
			continue
		}
		terms = append(terms, formatSignedPowerTerm(coeff.String(), variable, t+1))
	}

	// Principal part at u=0: a_1/u -> a_1*log(u); a_i/u^i (i>=2) -> a_i*u^{1-i}/(1-i).
	for i := 1; i <= k; i++ {
		ai := a[i-1]
		if ai == nil || ai.IsZero() {
			continue
		}
		ai = multiLinearPowerReduceCoefficient(ai.Simplify(), atoms)
		if ai == nil || ai.IsZero() {
			continue
		}
		if i == 1 {
			terms = append(terms, fmt.Sprintf("(%s)*log(%s)", ai.String(), variable))
			continue
		}
		e := 1 - i
		coeff := multiLinearPowerReduceCoefficient(ai.Div(NewRationalFuncFromInt(e)).Simplify(), atoms)
		if coeff == nil || coeff.IsZero() {
			continue
		}
		terms = append(terms, formatSignedPowerTerm(coeff.String(), variable, e))
	}

	// C_j*u/Q^j piece: j=1 -> C_1/(2*B2)*log(Q); j>=2 -> -C_j/(2*B2*(j-1)) / Q^{j-1}.
	twoB2 := NewRationalFuncFromInt(2).Mul(B2)
	for j := 1; j <= n; j++ {
		cj := Cs[j-1]
		if cj == nil || cj.IsZero() {
			continue
		}
		if j == 1 {
			coeff := multiLinearPowerReduceCoefficient(cj.Div(twoB2).Simplify(), atoms)
			if coeff == nil || coeff.IsZero() {
				continue
			}
			terms = append(terms, fmt.Sprintf("(%s)*log(%s)", coeff.String(), wStr))
			continue
		}
		denom := NewRationalFuncFromInt(j - 1).Mul(twoB2)
		coeff := multiLinearPowerReduceCoefficient(cj.Div(denom).Neg().Simplify(), atoms)
		if coeff == nil || coeff.IsZero() {
			continue
		}
		terms = append(terms, formatSignedPowerTerm(coeff.String(), wStr, -(j-1)))
	}

	// D_j*I_j pieces: expand the ∫1/Q^j recurrence bottom-up into, for each j, a rational part
	// Σ_m ratParts[j][m]*u/Q^m (m=1..j-1) plus a scalar lambda[j] multiplying I_1 — independent of
	// the D_j themselves — then accumulate the D_j-weighted sums once.
	twoB0 := NewRationalFuncFromInt(2).Mul(B0)
	ratParts := make([]map[int]*RationalFunc, n+1) // 1-indexed by j
	lambda := make([]*RationalFunc, n+1)
	if n >= 1 {
		ratParts[1] = map[int]*RationalFunc{}
		lambda[1] = rationalOne
	}
	for j := 2; j <= n; j++ {
		denomJ := NewRationalFuncFromInt(j - 1).Mul(twoB0)
		factor := NewRationalFuncFromInt(2*j - 3).Div(denomJ).Simplify()
		newRat := map[int]*RationalFunc{
			j - 1: NewRationalFuncFromInt(1).Div(denomJ).Simplify(),
		}
		for m, c := range ratParts[j-1] {
			contrib := factor.Mul(c).Simplify()
			if existing, exists := newRat[m]; exists {
				newRat[m] = existing.Add(contrib).Simplify()
			} else {
				newRat[m] = contrib
			}
		}
		ratParts[j] = newRat
		lambda[j] = factor.Mul(lambda[j-1]).Simplify()
	}

	totalRat := map[int]*RationalFunc{}
	totalLambda := rationalZero
	for j := 1; j <= n; j++ {
		dj := Ds[j-1]
		if dj == nil || dj.IsZero() {
			continue
		}
		for m, c := range ratParts[j] {
			contrib := dj.Mul(c).Simplify()
			if existing, exists := totalRat[m]; exists {
				totalRat[m] = existing.Add(contrib).Simplify()
			} else {
				totalRat[m] = contrib
			}
		}
		totalLambda = totalLambda.Add(dj.Mul(lambda[j])).Simplify()
	}

	for m := 1; m < n; m++ {
		c, exists := totalRat[m]
		if !exists || c == nil || c.IsZero() {
			continue
		}
		c = multiLinearPowerReduceCoefficient(c.Simplify(), atoms)
		if c == nil || c.IsZero() {
			continue
		}
		if m == 1 {
			terms = append(terms, fmt.Sprintf("(%s)*%s/(%s)", c.String(), variable, wStr))
		} else {
			terms = append(terms, fmt.Sprintf("(%s)*%s/(%s)^%d", c.String(), variable, wStr, m))
		}
	}

	totalLambda = multiLinearPowerReduceCoefficient(totalLambda.Simplify(), atoms)
	if totalLambda != nil && !totalLambda.IsZero() {
		// Q has been normalized to u²+B0 above. Use the same algebraic
		// constant s=sqrt(B0) in both positions; splitting it into
		// sqrt(1/B0) and sqrt(B0) changes the branch sign for B0<0.
		b0 := multiLinearPowerReduceCoefficient(B0.Simplify(), atoms)
		terms = append(terms, fmt.Sprintf("(%s)*arctan(%s/sqrt(%s))/sqrt(%s)", totalLambda.String(), variable, b0.String(), b0.String()))
	}

	if len(terms) == 0 {
		return "", false
	}

	sumStr := strings.Join(terms, " + ")
	outAST, outErrs := parser.Parse(sumStr)
	if len(outErrs) > 0 || outAST == nil {
		return "", false
	}
	out := strings.TrimSpace(formatExpr(rewriteNeutralElements(outAST)))
	if out == "" {
		return "", false
	}
	// Restore any symbolic constants (e.g. a bare "e" or "pi" parameter name) that BuildNormalized
	// mapped to internal constant variables while building B2/B0/num via the shared builder.
	if substituted := strings.TrimSpace(fb.FormatWithSubstitution(out)); substituted != "" {
		out = substituted
	}

	// No generic differentiation pass here: the exact partial-fraction identity was proved above,
	// and each assembled term follows an exact recurrence whose base case uses one shared radical
	// (see the correctness certificate in the function comment).
	return out, true
}

// Trager Appendix A.2.1 (printed p.291) removes repeated coprime poles
// by a polynomial congruence over the constant field. Proving that congruence
// with a formal coefficient r proves it after r=rho, provided rho != 0.
// factorEvenQuadraticPowerDenominator has already checked this condition
// and the complete denominator identity. Numerator coefficients stay outside
// the universal reduction, so no multivariate power expansion is needed here.
func integrateEvenQuadraticWithFormalCoefficient(expr ast.Expr, variable string, fb *FieldBuilder, numerator *PolyOverField, k int, rho *RationalFunc, n int, lead *RationalFunc) (string, bool) {
	if lead == nil || lead.IsZero() || rho == nil || rho.IsZero() {
		return "", false
	}
	r := freshVariableName("quadraticCoefficient", expr)
	parts := make([]string, 0)
	for degree := 0; degree <= numerator.Degree(); degree++ {
		c := coeffAtPolyOverField(numerator, degree)
		if c == nil || c.IsZero() {
			continue
		}
		image := fmt.Sprintf("%s/((%s^2+%s)^%d)", formatIntegerPower(variable, int64(degree-k)), variable, r, n)
		parsed, errs := parser.Parse(image)
		if len(errs) != 0 || parsed == nil {
			return "", false
		}
		// Exactly one free parameter: this calls the same solver without
		// re-entering formalization or invoking a different integration route.
		primitive, ok := tryIntegrateRationalOverEvenQuadraticPower(parsed, variable)
		if !ok {
			return "", false
		}
		primitive, ok = substituteFreshPrimitiveVariable(primitive, r, "("+fb.FormatWithSubstitution(rho.String())+")")
		if !ok {
			return "", false
		}
		coefficient := fb.FormatWithSubstitution(c.Div(lead).String())
		parts = append(parts, "("+coefficient+")*("+primitive+")")
	}
	return strings.Join(parts, " + "), len(parts) != 0
}

// collectRationalOverEvenQuadraticDenominatorFactors flattens denExpr's multiplicative chain and
// classifies each factor as: an x-free constant (folded into unit), the bare-variable power u^k (at
// most one such factor), or the single Pow(Qbase, n)/bare-Qbase factor whose base is an EVEN
// quadratic in `variable` with x-free coefficients and no linear term. Any other x-dependent shape
// (a second distinct quadratic-like factor, a non-affine/non-quadratic factor, a variable-power
// factor appearing twice, ...) is unrecognized, so the caller must decline entirely.
// factorEvenQuadraticPowerDenominator factors a denominator polynomial (in `variable`, coefficients
// in the parameter field) as  den = leadC · u^k · (u^2 + rho)^n , returning k (the multiplicity of
// the u=0 pole), rho (= B0/B2 of the even quadratic, normalized monic), n, and leadC. It requires
// the non-u^k part to be EVEN in u (no odd-degree terms) and an exact perfect n-th power of a monic
// even quadratic — verified by reconstructing leadC·u^k·(u^2+rho)^n and comparing to den exactly, so
// a denominator of any other shape (distinct quadratics, odd quadratic, irreducible non-quadratic
// factors) is cleanly rejected. rho is recovered from the top two even coefficients:
// (u^2+rho)^n = u^{2n} + n·rho·u^{2n-2} + …, so rho = r_{2n-2}/(n·r_{2n}).
func factorEvenQuadraticPowerDenominator(den *PolyOverField, variable string) (k int, rho *RationalFunc, n int, leadC *RationalFunc, ok bool) {
	if den == nil || den.IsZero() {
		return 0, nil, 0, nil, false
	}
	deg := den.Degree()
	// k = lowest degree with a nonzero coefficient (multiplicity of u=0).
	k = -1
	for d := 0; d <= deg; d++ {
		if c := coeffAtPolyOverField(den, d); c != nil && !c.IsZero() {
			k = d
			break
		}
	}
	if k < 0 {
		return 0, nil, 0, nil, false
	}
	restDeg := deg - k
	if restDeg < 2 || restDeg%2 != 0 {
		return 0, nil, 0, nil, false
	}
	n = restDeg / 2
	// The u^k-deflated remainder must be even: every odd-degree coefficient (relative to u^k) zero.
	for t := 1; t <= restDeg; t += 2 {
		if c := coeffAtPolyOverField(den, k+t); c != nil && !c.IsZero() {
			return 0, nil, 0, nil, false
		}
	}
	r2n := coeffAtPolyOverField(den, k+restDeg)
	if r2n == nil || r2n.IsZero() {
		return 0, nil, 0, nil, false
	}
	r2nm2 := coeffAtPolyOverField(den, k+restDeg-2)
	if r2nm2 == nil {
		r2nm2 = rationalZero
	}
	rho = r2nm2.Div(NewRationalFuncFromInt(n).Mul(r2n)).Simplify()
	leadC = r2n
	// Exact verification: den == leadC · u^k · (u^2+rho)^n.
	Q := NewPolyOverFieldMonomial(variable, rationalOne, 2).Add(NewPolyOverFieldConst(rho))
	recon := NewPolyOverFieldConst(leadC)
	for i := 0; i < n; i++ {
		recon = recon.Mul(Q)
	}
	if k > 0 {
		recon = recon.Mul(NewPolyOverFieldMonomial(variable, rationalOne, k))
	}
	if diff := den.Sub(recon); diff == nil || !diff.IsZero() {
		return 0, nil, 0, nil, false
	}
	return k, rho, n, leadC, true
}

// field-builder factorization above, but this documents the exact shape and may back a fast path.
//
//nolint:unused // retained as the structural (literal-AST) detector; the active path is the
func collectRationalOverEvenQuadraticDenominatorFactors(denExpr ast.Expr, variable string, fb *FieldBuilder) (k int, B2, B0 *RationalFunc, n int, qBaseAST ast.Expr, unit *RationalFunc, ok bool) {
	flat := flattenMulASTFactors(denExpr)
	unit = rationalOne
	kSeen := false
	qSeen := false
	for _, f := range flat {
		if f == nil {
			return 0, nil, nil, 0, nil, nil, false
		}
		if !containsVariable(f, variable) {
			constRF, okc := buildXFreeRationalFuncViaBuilder(f, variable, fb)
			if !okc || constRF == nil || constRF.IsZero() {
				return 0, nil, nil, 0, nil, nil, false
			}
			unit = unit.Mul(constRF).Simplify()
			continue
		}
		base := f
		exp := 1
		if pw, isPow := f.(*ast.BinaryExpr); isPow && pw.Op == ast.BinaryPow {
			nRat, litOK := extractSimpleRationalLiteral(pw.Right)
			if !litOK || nRat == nil || !nRat.IsInt() {
				return 0, nil, nil, 0, nil, nil, false
			}
			nInt := nRat.Num()
			if nInt.Sign() <= 0 || nInt.Cmp(big.NewInt(40)) > 0 {
				return 0, nil, nil, 0, nil, nil, false
			}
			exp = int(nInt.Int64())
			base = pw.Left
		}
		if sym, isSym := base.(*ast.Symbol); isSym && sym.Name == variable {
			if kSeen {
				return 0, nil, nil, 0, nil, nil, false
			}
			kSeen = true
			k = exp
			continue
		}
		if qSeen {
			return 0, nil, nil, 0, nil, nil, false
		}
		b2, b0, qOK := evenQuadraticCoeffsRFViaBuilder(base, variable, fb)
		if !qOK {
			return 0, nil, nil, 0, nil, nil, false
		}
		qSeen = true
		B2, B0 = b2, b0
		n = exp
		qBaseAST = base
	}
	if !qSeen {
		return 0, nil, nil, 0, nil, nil, false
	}
	if unit == nil || unit.IsZero() {
		return 0, nil, nil, 0, nil, nil, false
	}
	return k, B2, B0, n, qBaseAST, unit, true
}

// evenQuadraticCoeffsRFViaBuilder mirrors linearRadicandAffineCoeffsRFViaBuilder's detection
// boundary (x-free coefficients, radical-free, built through the SHARED builder fb so any tagged
// constant like a bare "e"/"pi" stays restorable via fb.FormatWithSubstitution), but requires base
// to be a genuine EVEN quadratic B2·variable^2+B0 in `variable`: degree exactly 2, zero linear
// coefficient, and both B2 and B0 nonzero.
func evenQuadraticCoeffsRFViaBuilder(base ast.Expr, variable string, fb *FieldBuilder) (B2, B0 *RationalFunc, ok bool) {
	rf, err := fb.BuildNormalized(base)
	if err != nil || rf == nil || fb.Field == nil || len(fb.Field.Extensions) != 0 {
		return nil, nil, false
	}
	if rf.Den == nil || !rf.Den.IsConstant() || rf.Den.Const == nil || rf.Den.Const.Sign() == 0 {
		return nil, nil, false
	}
	denInv := new(big.Rat).Inv(new(big.Rat).Set(rf.Den.Const))
	gPoly := rf.Num.Mul(NewPolyConst(denInv))
	pof := convertPolyMVToPolyOverField(gPoly, variable)
	if pof == nil || pof.Degree() != 2 {
		return nil, nil, false
	}
	b2RF := coeffAtPolyOverField(pof, 2)
	if b2RF == nil || b2RF.IsZero() {
		return nil, nil, false
	}
	b1RF := coeffAtPolyOverField(pof, 1)
	if b1RF != nil && !b1RF.IsZero() {
		return nil, nil, false
	}
	b0RF := pof.Const
	if b0RF == nil {
		b0RF = rationalZero
	}
	if b0RF.IsZero() {
		return nil, nil, false
	}
	return b2RF, b0RF, true
}

// rationalOverEvenQuadraticAtoms returns the finite set of non-constant polynomial "atoms" that can
// occur as factors of any displayed coefficient's denominator here: B2, B0, and B2·B0 (numerators
// and denominators of each, in case B2/B0 itself carried an x-free fractional form). Every
// RationalFunc operation in this handler only ever multiplies/divides by these values (plus
// integers), so trial division by this list (via multiLinearPowerReduceCoefficient, reused from
// integrate_multi_linear_power_partial_fractions.go) reaches the fully reduced form without any
// polynomial GCD.
func rationalOverEvenQuadraticAtoms(B2, B0 *RationalFunc) []*PolyMV {
	var atoms []*PolyMV
	add := func(p *PolyMV) {
		if p == nil || p.IsZero() || p.IsConstant() {
			return
		}
		atoms = append(atoms, p)
	}
	addRF := func(r *RationalFunc) {
		if r == nil || r.IsZero() {
			return
		}
		add(r.Num)
		add(r.Den)
	}
	addRF(B2)
	addRF(B0)
	addRF(B2.Mul(B0).Simplify())
	return atoms
}
