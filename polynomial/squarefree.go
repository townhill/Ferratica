package polynomial

import (
	"errors"
	"fmt"
	"sort"
)

// Squarefree performs a square-free factorization of a polynomial A using Yun's algorithm.
// It returns a slice [c, A_1, A_2, ..., A_m], where A_i is the i-th square-free factor, such
// that
//
//	A = c * A_1 * A_2^2 * A_3^3 * ... * A_m^m
//
// EXACTLY (Ferratica-ol8n). The layers A_1..A_m are pairwise coprime and squarefree, but
// each is determined only up to a unit of the coefficient field (Bronstein, Symbolic Integration
// I, Definition 1.7.2, p.28), and the field-normalized gcds of Yun's loop leave a unit on each.
// Element 0 is therefore c = lc(A) / prod_i lc(A_i)^i: the content of A TIMES the unit the layers
// leave over. It equals the gcd content of A whenever the layers already multiply back to
// A / content(A) exactly (A monic, A squarefree, A with only monic layers, ...), but in general it
// can be NEGATIVE (A = -(x-1)^2 (x-2) gives c = -1) and, over Q(params), a RATIONAL FUNCTION of
// the parameters ((a*x+1)^2 gives c = 1/a^2 with A_2 = a^2*x + a). Callers must not read element
// 0 as a gcd content, and must expect it to depend on the parameters.
func Squarefree(A *PolyOverField) ([]*PolyOverField, error) {
	A = normalizePolyOverFieldInput(A)
	if A.IsZero() {
		return []*PolyOverField{NewPolyOverFieldZero()}, nil
	}

	// c <- content(A)
	c := A.Content()

	// S <- A/c
	S, err := A.PrimitivePart()
	if err != nil {
		return nil, err
	}

	// S' <- dS/dx
	S_prime, err := S.Differentiate()
	if err != nil {
		return nil, err
	}

	// S_bar <- gcd(S, S'), S_star <- S / S_bar, Y <- S' / S_bar
	_, S_star, Y, err := squarefreeGCDAndQuotients(S, S_prime, "squarefree S/S_bar", "squarefree S'/S_bar")
	if err != nil {
		return nil, err
	}

	k := 1
	var factors []*PolyOverField
	factors = append(factors, NewPolyOverFieldConst(c))

	for {
		// dS_star_dx <- dS*/dx
		dS_star_dx, err := S_star.Differentiate()
		if err != nil {
			return nil, err
		}

		// Z <- Y - dS*/dx
		Z := Y.Sub(dS_star_dx)
		if Z.IsZero() {
			break
		}

		// A_k <- gcd(S*, Z), S* <- S* / A_k, Y <- Z / A_k
		A_k, nextStar, nextY, err := squarefreeGCDAndQuotients(S_star, Z, "squarefree internal S*/A_k", "squarefree internal Z/A_k")
		if err != nil {
			return nil, err
		}
		factors = append(factors, A_k)
		S_star, Y = nextStar, nextY

		k++
	}

	// The last factor is the remaining S_star
	// Include it if it's not the identity (1), even if it's a constant
	if !S_star.IsOne() {
		factors = append(factors, S_star)
	}

	// THE EXACT UNIT (Ferratica-ol8n). Yun's loop above divides by NORMALIZED (monic)
	// gcds, so each layer A_i is right only up to a unit of the coefficient field and the
	// leftover unit accumulates in the last layer: before this change Squarefree((2x+1)^2 (3x+1)^2)
	// returned [1, 1, 36x^2+30x+6] whose product is 36*A, Squarefree((2x+1)^3) = [1, 1, 1, 8x+4]
	// had product 64*A, Squarefree(-(x-1)^2 (x-2)) = [1, x-2, -x+1] had product -A, and
	// Squarefree((a*x+1)^2) = [1, 1, a^2*x + a] had product a^2*A. The documented identity
	// A = c A_1 A_2^2 ... A_m^m was false for every non-monic input with a multiplicity layer.
	//
	// Sources. Bronstein, Symbolic Integration I, Sec 1.7: Definition 1.7.2 (p.28) allows ANY
	// distribution of units among the A_i, and p.28 writes the decomposition as
	// A = (content(A) A_1) prod_{i>=2} A_i^i; Musser's Squarefree (p.29) returns
	// ((c S^-) A_1, A_2, ..., A_k), i.e. it folds the leftover unit S^- into the constant; Yun's
	// Squarefree (p.32) returns (c A_1, ..., A_k) and is exact only with exact D[x] gcds.
	// von zur Gathen & Gerhard, Modern Computer Algebra, Algorithm 14.21 (Yun) requires a MONIC
	// input for the same reason. (Printed pages; Bronstein/PDFs/1 Algebraic Preliminaries.pdf,
	// chapter-PDF page = printed page.)
	//
	// Yun's correctness (Bronstein Lemma 1.7.2 and eq. (1.19), pp.30-31) makes prod A_i^i
	// proportional to S = A/c, and every division in the loop is exact
	// (squarefreeGCDAndQuotients verifies it), so the proportionality constant is read off the
	// leading coefficients:
	//
	//	c' = lc(A) / prod_{i=1..m} lc(A_i)^i      (an element of the coefficient field)
	//
	// gives A = c' * prod A_i^i EXACTLY, with the layers UNCHANGED. A constant layer (a trailing
	// S_star kept "even if it's a constant", or a layer equal to 1) contributes its own value,
	// which is its leading coefficient. The degree identity sum_i i*deg(A_i) = deg(A) is Yun's
	// invariant; it is checked because the unit is meaningless without it, and a violation is an
	// error, never a wrong list.
	//
	// c' is the gcd content c times the leftover unit, so it can be negative and, over Q(params), a
	// rational function of the parameters. When c' equals c (the input was already exact) the
	// SAME object as before is returned, so the output is byte for byte unchanged.
	unit, err := squarefreeExactUnit(A, factors[1:])
	if err != nil {
		return nil, err
	}
	if !rationalFuncEqual(unit, c) {
		factors[0] = NewPolyOverFieldConst(unit)
	}

	return factors, nil
}

// squarefreeExactUnit returns c' = lc(A) / prod_{i=1..m} lc(A_i)^i for the layers
// A_1..A_m of A's square-free factorization, so that A = c' * A_1 * A_2^2 * ... * A_m^m exactly
// (Ferratica-ol8n; see the comment at its use in Squarefree for the sources and the
// argument). It returns an error when the layers do not satisfy Yun's degree identity
// sum_i i*deg(A_i) = deg(A), since the leading-coefficient ratio then says nothing.
func squarefreeExactUnit(A *PolyOverField, layers []*PolyOverField) (*RationalFunc, error) {
	degSum := 0
	den := rationalOne
	for i, layer := range layers {
		mult := i + 1
		if layer == nil || layer.IsZero() {
			return nil, fmt.Errorf("squarefree: layer %d of the square-free factorization is zero", mult)
		}
		degSum += mult * layer.Degree()
		lc := layer.LeadingCoeff()
		if lc.IsOne() {
			continue
		}
		den = den.Mul(powRationalFunc(lc, mult))
	}
	if degSum != A.Degree() {
		return nil, fmt.Errorf("squarefree: the layers have weighted degree sum_i i*deg(A_i) = %d but deg(A) = %d, so A = c * prod A_i^i has no constant c", degSum, A.Degree())
	}
	if den.IsOne() {
		// Every layer is monic (or constant 1): c' = lc(A), no field arithmetic needed.
		return A.LeadingCoeff(), nil
	}
	unit, err := A.LeadingCoeff().DivSafe(den)
	if err != nil {
		return nil, fmt.Errorf("squarefree: the layers' leading-coefficient product is zero: %w", err)
	}
	return unit.Simplify(), nil
}

// squarefreeGCD computes gcd(a, b) using a subresultant-PRS-first strategy to
// avoid coefficient blow-ups in square-free factorization, with a conservative
// fallback to the Euclidean algorithm for unsupported coefficient shapes.
func squarefreeGCD(a, b *PolyOverField) (*PolyOverField, error) {
	return polyGCDSubresultantFirst(a, b, "squarefree")
}

// squarefreeGCDAndQuotients returns g = gcd(a, b), normalized for exact division, together
// with a/g and b/g. When the gcd came from Brown's modular algorithm its cofactors are used
// directly (they are exact by construction); otherwise the quotients are exact divisions.
func squarefreeGCDAndQuotients(a, b *PolyOverField, labelA, labelB string) (g, qa, qb *PolyOverField, err error) {
	g, qa, qb, err = polyGCDSubresultantFirstWithCofactors(a, b, "squarefree")
	if err != nil {
		return nil, nil, nil, err
	}
	if qa != nil && qb != nil {
		return g, qa, qb, nil
	}
	// The subresultant PRS returns an ASSOCIATE gamma*q of the primitive gcd q, and over Q(params)
	// the content gamma can be large: for the residue polynomial R(z) = q(z)^2 of
	// x^3*(A+B*x^2)/(a+b*x^2+c*x^4)^3 (|q| under 1 KB, coefficients of degree 12 in a, b, c) the PRS
	// gcd of R and R' has coefficients of degree 54, i.e. deg gamma = 42. Content() cannot remove it
	// (its multivariate gcd gives up on those coefficients and reports 1), the monic normalization
	// below then turns every coefficient into an irreducible 50 KB fraction, the exact quotient R/g
	// comes back with 491 KB of coefficients for a quadratic, and SplitFactor's product of the
	// layers never finished (1.6 TB allocated in the RUBI batch-08 run; Ferratica-g85c4).
	//
	// The content is PROVED nontrivial by degrees: q divides a and b in Q[params][x] (Gauss's lemma),
	// so its degree in the parameters is at most min(pd(a), pd(b)); a PRS gcd of higher parameter
	// degree carries a content of positive degree. Only then is Brown's modular gcd worth its budget:
	// it computes the primitive gcd by evaluation and interpolation (Brown Sec 4.3 Algorithm M,
	// Sec 4.5 Algorithm P, pp.489-494), never sees the content, and certifies its candidate by the
	// exact cofactors and the cofactor coprimality certificate (brownGCDPolyOverField). Running it
	// FIRST was wrong: on a degree-52 pair in four parameters it burned 1m40s of its budget and
	// failed where the PRS took 0.6 s. A Brown decline leaves the previous normalization path.
	if g.Degree() > 0 && squarefreeInputsParametric(a, b) &&
		polyOverFieldParameterDegree(g, a.Var) > minInt(polyOverFieldParameterDegree(a, a.Var), polyOverFieldParameterDegree(b, a.Var)) {
		if gb, qab, qbb, ok := brownGCDNormalizedWithQuotients(a, b, squarefreeBrownEvaluationLimit); ok {
			return gb, qab, qbb, nil
		}
	}
	g, err = normalizeGCDForExactDivision(g)
	if err != nil {
		return nil, nil, nil, err
	}
	if qa, err = exactDividePolyOverField(labelA, a, g); err != nil {
		return nil, nil, nil, err
	}
	if qb, err = exactDividePolyOverField(labelB, b, g); err != nil {
		return nil, nil, nil, err
	}
	return g, qa, qb, nil
}

// polyOverFieldParameterDegree is the largest total degree, in every variable other than mainVar,
// of a coefficient numerator of p (coefficient denominators are units of K(params) and ignored).
func polyOverFieldParameterDegree(p *PolyOverField, mainVar string) int {
	best := 0
	visit := func(c *RationalFunc) {
		if c == nil || c.Num == nil || c.Num.IsZero() {
			return
		}
		for key := range polyMVToDense(c.Num) {
			total := 0
			for v, e := range decodeMonomial(key) {
				if v != mainVar {
					total += e
				}
			}
			if total > best {
				best = total
			}
		}
	}
	visit(p.Const)
	for t := p.Head; t != nil; t = t.Next {
		visit(t.Coeff)
	}
	return best
}

// squarefreeBrownEvaluationLimit is the evaluation budget of the Brown gcd that Yun's loop runs when
// the PRS gcd is proved non-primitive (squarefreeGCDAndQuotients). CLAUDE.md section 7 override
// (Ferratica-g85c4): a work guard, not a verdict. The default brownMaxEvaluations (50000) is
// below the dense lower bound of the residue polynomial named there (five parameters, degrees 4, 4,
// 10, 20, 10: 63525 images) and the run itself needed more than 200000; 2000000 images finish it in
// about two seconds. A decline past this budget leaves the PRS gcd and its normalization, which are
// exact but may not finish; the correct version has no cap.
const squarefreeBrownEvaluationLimit = 2000000

// squarefreeInputsParametric reports whether a or b has a coefficient that mentions a variable
// other than the main variable (a parameter or a lower tower generator), i.e. whether the gcd is
// over K(params)[x] rather than Q[x].
func squarefreeInputsParametric(a, b *PolyOverField) bool {
	mainVar := a.Var
	if mainVar == "" {
		mainVar = b.Var
	}
	vars := map[string]bool{}
	collectPolyOverFieldCoeffVars(a, vars)
	collectPolyOverFieldCoeffVars(b, vars)
	delete(vars, mainVar)
	return len(vars) > 0
}

// polyGCDSubresultantFirst computes gcd(a, b) over K[x] by running a subresultant PRS
// and verifying the candidate by exact division, falling back to a verified Euclidean
// gcd when the coefficient shape is unsupported or the candidate fails verification.
//
// Why the PRS comes first (Ferratica-kqm3). PolyGCD is the naive monic Euclidean
// algorithm: it removes no content, so over a rational FUNCTION field K = Q(a, b) every
// division step compounds the coefficients. Measured on
// p = (1+2*a*x+x^2)*(1+2*a*x+2*b*x^2+2*a*x^3+x^4) and Dp = dp/dx, PolyGCD's remainder
// sequence goes 4 -> 5 -> 15 -> 280 -> 8669 monomials in (a, b) and 11 -> 27 -> 133 ->
// 9679 -> 1813309 coefficient bits, and does not finish; the subresultant PRS returns
// the same answer (gcd = 1) in 39ms. This is the transcendental-parameter twin of the
// algebraic-constant swell documented on SpecialPolynomialWithField.
//
// The mathematics is unchanged: the last nonzero element of a subresultant PRS is an
// associate of the gcd, so this computes the same gcd exactly. It only avoids the
// content growth that the monic remainder sequence carries along.
//
// label prefixes the diagnostics so a failure names the caller that produced it.
func polyGCDSubresultantFirst(a, b *PolyOverField, label string) (*PolyOverField, error) {
	g, _, _, err := polyGCDSubresultantFirstWithCofactors(a, b, label)
	return g, err
}

// polyGCDSubresultantFirstWithCofactors is polyGCDSubresultantFirst that also returns
// qa = a/g and qb = b/g when it has them for free (the Brown path); otherwise qa, qb are nil.
//
// When the subresultant PRS declines on its coefficient-work budget, Brown's modular algorithm
// (gcd_brown_multivariate.go, Ferratica-vibh) is tried before the budget error is
// returned. It never sees the content that swells the PRS: for the Hermite denominator
// (a+b*x^2)^2*(c+d*x^2)*(e+f*x^2) over Q(a..f) it returns a+b*x^2 in milliseconds where the
// PRS declined. A Brown decline (a guardrail) returns the original budget error unchanged.
func polyGCDSubresultantFirstWithCofactors(a, b *PolyOverField, label string) (*PolyOverField, *PolyOverField, *PolyOverField, error) {
	g, err := polyGCDSubresultantFirstCore(a, b, label)
	if err == nil || !errors.Is(err, errPolynomialCoefficientWorkBudget) {
		return g, nil, nil, err
	}
	if gb, qa, qb, ok := brownGCDNormalizedWithQuotients(a, b); ok {
		return gb, qa, qb, nil
	}
	return nil, nil, nil, err
}

// brownGCDNormalizedWithQuotients runs Brown's algorithm on a, b (after clearing x-free
// coefficient denominators) and returns the gcd normalized as normalizeGCDForExactDivision
// does, with the matching exact quotients a/g and b/g.
//
// limits optionally overrides the evaluation budget (brownMaxEvaluationsLimit) for this call.
func brownGCDNormalizedWithQuotients(a, b *PolyOverField, limits ...int) (g, qa, qb *PolyOverField, ok bool) {
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)
	integral := func(p *PolyOverField) (*PolyOverField, *PolyMV, bool) {
		_, lcm := clearPolyDenominators(p)
		if lcm == nil || lcm.IsOne() {
			return p, nil, true
		}
		if p.Var == "" || polyMVDependsOnVar(lcm, p.Var) {
			return nil, nil, false
		}
		return makeIntegralPoly(p, lcm), lcm, true
	}
	ai, lcmA, okA := integral(a)
	bi, lcmB, okB := integral(b)
	if !okA || !okB {
		return nil, nil, nil, false
	}
	g0, ha, hb, bok := brownGCDPolyOverField(ai, bi, limits...)
	if !bok {
		return nil, nil, nil, false
	}
	gN, err := normalizeGCDForExactDivision(g0)
	if err != nil {
		return nil, nil, nil, false
	}
	// g0 = u*gN with u = lc_x(g0) (gN is monic), and ai = a*lcmA, so a = gN*(u*ha/lcmA).
	u := g0.LeadingCoeff()
	if g0.Degree() == 0 {
		u = g0.Const
	}
	if u == nil || u.IsZero() {
		return nil, nil, nil, false
	}
	scaleA, scaleB := u, u
	if lcmA != nil {
		scaleA = u.Div(NewRationalFunc(lcmA, polyOne))
	}
	if lcmB != nil {
		scaleB = u.Div(NewRationalFunc(lcmB, polyOne))
	}
	return gN, scalePolyOverField(ha, scaleA.Simplify()), scalePolyOverField(hb, scaleB.Simplify()), true
}

// polyGCDSubresultantFirstCore is the PRS-first gcd itself (see polyGCDSubresultantFirst).
func polyGCDSubresultantFirstCore(a, b *PolyOverField, label string) (*PolyOverField, error) {
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)
	if a.IsZero() {
		return b, nil
	}
	if b.IsZero() {
		return a, nil
	}
	// Over K[x], every nonzero degree-0 polynomial is a unit.  The gcd of a
	// nonzero constant with any nonzero polynomial is therefore 1 under the
	// same generic coefficient-field assumptions used by Hermite reduction.
	if a.Degree() == 0 || b.Degree() == 0 {
		return NewPolyOverFieldConst(rationalOne), nil
	}
	if _, err := resolveFieldVarErr(b, a); err != nil {
		return nil, err
	}

	aForPRS := a
	if _, lcmA := clearPolyDenominators(a); lcmA != nil && !lcmA.IsOne() {
		if a.Var == "" || !polyMVDependsOnVar(lcmA, a.Var) {
			aForPRS = makeIntegralPoly(a, lcmA)
		} else {
			return verifiedEuclideanGCD(a, b, label)
		}
	}

	bForPRS := b
	if _, lcmB := clearPolyDenominators(b); lcmB != nil && !lcmB.IsOne() {
		if b.Var == "" || !polyMVDependsOnVar(lcmB, b.Var) {
			bForPRS = makeIntegralPoly(b, lcmB)
		} else {
			return verifiedEuclideanGCD(a, b, label)
		}
	}

	// Ferratica-e2sz: a coprimality certificate at a specialization (MCA Cor 6.20 +
	// Lemma 6.25) answers gcd = 1 without the PRS, whose content swell over Q(params) is what
	// trips its work budget. Same result as a completed PRS; nonconstant gcds fall through.
	if polyCoprimeCertifiedBySpecialization(aForPRS, bForPRS) {
		return NewPolyOverFieldConst(rationalOne), nil
	}

	prs, err := subresultantPRSWithCoefficientWorkLimit(
		aForPRS, bForPRS, maxIntegralSubresultantPseudoDivisionWork,
	)
	if err != nil {
		if errors.Is(err, errPolynomialCoefficientWorkBudget) {
			return nil, err
		}
		return verifiedEuclideanGCD(a, b, label)
	}

	var g *PolyOverField
	for i := len(prs) - 1; i >= 0; i-- {
		if prs[i] != nil && !prs[i].IsZero() {
			g = prs[i]
			break
		}
	}
	if g == nil {
		return NewPolyOverFieldZero(), nil
	}

	g, err = normalizeGCDForExactDivision(g)
	if err != nil {
		return nil, err
	}
	if polyOverFieldDivides(a, g) && polyOverFieldDivides(b, g) {
		return g, nil
	}

	fallback, fallbackErr := verifiedEuclideanGCD(a, b, label)
	if fallbackErr == nil {
		return fallback, nil
	}

	return nil, fmt.Errorf("%s: GCD returned non-divisor\ncandidate:\n%s\nagainst derivative:\n%s\nfallback_error=%v",
		label,
		exactDivisionDiagnostic(label+" gcd candidate / first input", a, g, nil, nil),
		exactDivisionDiagnostic(label+" gcd candidate / second input", b, g, nil, nil),
		fallbackErr)
}

// maxCoprimeSpecializationPoints bounds the evaluation points polyCoprimeCertifiedBySpecialization
// tries. Only a point with a constant gcd is a certificate; a nonconstant gcd at every point
// just leaves the decision to the PRS, so the bound never affects correctness.
const maxCoprimeSpecializationPoints = 3

// polyCoprimeCertifiedBySpecialization returns true only when it has PROVED gcd(a, b) = 1 in
// K[x], where K is the fraction field of Q[v_1..v_m] and v_1..v_m are the symbols occurring in
// the coefficients of a and b (the same field the subresultant PRS below works over, which
// also treats every coefficient symbol as an indeterminate). false means "not decided here".
//
// Certificate (von zur Gathen & Gerhard, Modern Computer Algebra, 3rd ed., Cor. 6.20 p.156 and
// Lemma 6.25 p.158; pdf/done/Modern Computer Algebra.md sections 6.3-6.4). Let R be the
// localization of Q[v_1..v_m] at the coefficient denominators, a UFD, and I the kernel of the
// evaluation phi: v_j -> c_j (R/I = Q). If phi(lc(a)) != 0 then, by Lemma 6.25, res(a, b)
// vanishes modulo I iff gcd(phi(a), phi(b)) is nonconstant. So one point with
// gcd(phi(a), phi(b)) = 1 gives res(a, b)(c) != 0, hence res(a, b) != 0, hence a and b are
// coprime by Cor. 6.20. The gcd at the point is a univariate gcd over Q.
//
// Why here (Ferratica-as7d): the PRS over K = Q(a, b, c, d, e, f) declines on its
// coefficient-work budget for the square-free test of (a+b*x^2)*(c+d*x^2)*(e+f*x^2) although the
// answer is 1, and that decline sank the radical-compositum split, the integral basis of the
// descended curve, and the field builder. baseFieldRothsteinTragerResidues
// (log_derivative_recognition.go) certifies square-freeness over K the same way.
func polyCoprimeCertifiedBySpecialization(a, b *PolyOverField) bool {
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)
	if a == nil || b == nil || a.IsZero() || b.IsZero() || a.Degree() <= 0 || b.Degree() <= 0 {
		return false
	}
	if a.Var != b.Var {
		return false
	}
	paramSet := map[string]bool{}
	collect := func(p *PolyOverField) {
		addRF := func(c *RationalFunc) {
			if c == nil {
				return
			}
			for _, v := range collectPolyVariables(c.Num) {
				paramSet[v] = true
			}
			for _, v := range collectPolyVariables(c.Den) {
				paramSet[v] = true
			}
		}
		addRF(p.Const)
		for t := p.Head; t != nil; t = t.Next {
			addRF(t.Coeff)
		}
	}
	collect(a)
	collect(b)
	if paramSet[a.Var] {
		// A coefficient mentions the main variable itself: not an element of K[x] as this
		// certificate models it.
		return false
	}
	if len(paramSet) == 0 {
		// Coefficients already in Q: the PRS is the cheap computation, nothing to certify.
		return false
	}
	params := make([]string, 0, len(paramSet))
	for v := range paramSet {
		params = append(params, v)
	}
	sort.Strings(params)

	primes := rtSpecializationPrimes(maxCoprimeSpecializationPoints * len(params))
	for k := 0; k < maxCoprimeSpecializationPoints; k++ {
		subs := rtSpecializationSubs(params, primes, k)
		sa, errA := substituteInPolyOverFieldCoeffs(a, subs)
		sb, errB := substituteInPolyOverFieldCoeffs(b, subs)
		if errA != nil || errB != nil || sa == nil || sb == nil {
			// A coefficient denominator vanishes at this point: phi is undefined there.
			continue
		}
		sa = normalizePolyOverFieldInput(sa)
		sb = normalizePolyOverFieldInput(sb)
		if !polyOverFieldCoeffsArePureRationals(sa) || !polyOverFieldCoeffsArePureRationals(sb) {
			continue
		}
		if sa.Degree() != a.Degree() {
			// phi(lc(a)) = 0: Lemma 6.25's hypothesis fails at this point.
			continue
		}
		if sb.IsZero() {
			continue
		}
		if sb.Degree() == 0 {
			// b's image is a nonzero constant: gcd(phi(a), phi(b)) = 1.
			return true
		}
		g, err := polyGCDEuclidean(sa, sb)
		if err != nil || g == nil || g.IsZero() {
			continue
		}
		if g.Degree() == 0 {
			return true
		}
	}
	return false
}

func verifiedEuclideanGCD(a, b *PolyOverField, label string) (*PolyOverField, error) {
	g, err := polyGCDEuclidean(a, b)
	if err != nil {
		return nil, err
	}
	g, err = normalizeGCDForExactDivision(g)
	if err != nil {
		return nil, err
	}
	if polyOverFieldDivides(a, g) && polyOverFieldDivides(b, g) {
		return g, nil
	}
	return nil, fmt.Errorf("%s: Euclidean GCD returned non-divisor\ncandidate:\n%s\nagainst derivative:\n%s",
		label,
		exactDivisionDiagnostic(label+" Euclidean gcd / first input", a, g, nil, nil),
		exactDivisionDiagnostic(label+" Euclidean gcd / second input", b, g, nil, nil))
}
