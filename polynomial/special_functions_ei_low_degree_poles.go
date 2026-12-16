package polynomial

// Exponential carrier times a rational function whose poles are not all affine over the coefficient
// field (Ferratica-b15, RUBI 6.1.2):
//
//	sinh(a+b*(c+d*x)^(1/3))/x,   sinh(a+b*(c+d*x)^(1/3))/x^2.
//
// The linear-radical offset-root route pulls these back by y = (c+d*x)^(1/3), c = s^3, to
// exp(lambda*y) times a rational function whose denominator y^3 - s^3 = (y - s)*(y^2 + s*y + s^2) has a
// quadratic factor that does not split over Q(params). The affine-pole routes of
// special_functions_phase3_ei_partial_fraction.go decline it, as they do exp(x)/(x^2+1).
//
// THEOREM (Ei partial fractions over the splitting field of the pole polynomial). Let K = Q(params),
// t a hyperexponential with Dt = lambda*t, lambda in K*, and P/D in K(y) with D = c * Q_1 * Q_2^2 * ... *
// Q_m^m the squarefree decomposition (Bronstein, Symbolic Integration I, Def. 1.7.2, p.28).
//
//  1. Partial fractions. P/D is the sum of a polynomial A and terms N_ij/Q_i^j with deg N_ij < deg Q_i
//     (Bronstein Thm 2.7.1; the Q_i are pairwise coprime, so the Chinese remainder theorem applies).
//  2. Polynomial part. Put S = sum_{j>=0} (-1)^j A^(j)/lambda^(j+1). Then lambda*S + S' = A, so
//     D(t*S) = t*A.
//  3. Hermite-type reduction of a repeated pole. Let Q be squarefree, k >= 2, deg N < deg Q. Q' is a unit
//     modulo Q, so there is a unique U with deg U < deg Q and (k-1)*U*Q' = -N (mod Q); put
//     W = (N + (k-1)*U*Q')/Q, a polynomial. Then
//     D(t*U/Q^(k-1)) = t*((lambda*U + U')*Q - (k-1)*U*Q')/Q^k, hence
//     t*N/Q^k = D(t*U/Q^(k-1)) + t*(W - lambda*U - U')/Q^(k-1),
//     and the new numerator again has degree < deg Q. Iterating reaches k = 1 (the exponential analogue
//     of Bronstein Section 2.2 Hermite reduction, with the derivative of t folded into the numerator;
//     this is the hyperexponential case of the Risch differential equation, Section 5.9).
//  4. Simple poles. For squarefree F and deg M < deg F, M/F = sum over the roots theta of F of
//     (M(theta)/F'(theta))/(y - theta) (Bronstein Thm 2.7.1), and D(t(theta)*Ei(lambda*(y - theta))) =
//     t(theta)*exp(lambda*(y - theta))*(1/(y - theta)) = t(y)/(y - theta) because t(y) = t(theta)*
//     exp(lambda*(y - theta)) and Ei'(z) = exp(z)/z (NIST Handbook 6.2.5). A linear F = A*y + B has the
//     root -B/A. A quadratic F = A*y^2 + B*y + C with discriminant Delta has the roots
//     theta = (-B +- r)/(2*A), r^2 = Delta, and for M = p1*y + p0 the residues are rho +- sigma/r with
//     rho = p1/(2*A) and sigma = p0 - p1*B/(2*A) (M(theta) = p1*theta + p0, F'(theta) = +-r). The two
//     terms are symmetric under r -> -r, so the choice of the square root is immaterial.
//
// Every identity is proved in K[y] by exact polynomial arithmetic before the answer is emitted; a
// failed check declines. The Ei route never claims non-elementarity: a decline here is "not handled".
//
// SCOPE (CLAUDE.md §7: what is incomplete, and why).
//   - A squarefree layer of degree >= 3 is split over K by the repo's factorizers, which exist for
//     rational coefficients (FactorUnivariateQ) and for ONE parameter (FactorBivariateQ, Kronecker
//     substitution); a layer with two or more parameters and degree >= 3 declines, as does any factor of
//     degree >= 3 (its roots need a RootSum, which the pushed-forward routes cannot re-read).
//     The correct version would factor over Q(params) in any number of parameters.
//   - A returned factor is never assumed irreducible: a reducible quadratic is still handled correctly
//     by the quadratic formula, and a reducible factor of degree >= 3 declines.

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// eiLowDegreeMaxDenominatorDegree bounds the work: Squarefree, PartialFraction and the factorizers run over
// Q(params), whose cost grows quickly with the degree (the offset-root route needs n <= 4).
const eiLowDegreeMaxDenominatorDegree = 8

// eiPoleContext carries the shared data of one run: the builder (parameter naming), the display forms
// of the carrier and its rate, and the rate as an element of K.
type eiPoleContext struct {
	variable string
	fb       *FieldBuilder
	lambda   *RationalFunc
	rateExpr ast.Expr
	carrier  ast.Expr
	eiTerms  int // Ei terms emitted so far
}

// tryIntegrateHyperexpRationalLowDegreePoleEi is the third attempt of tryIntegrateHyperexpRationalLinearPoleEi.
func tryIntegrateHyperexpRationalLowDegreePoleEi(numAST, denAST, rateExpr, carrierExpr ast.Expr, variable string) (string, bool) {
	fb := NewFieldBuilder(variable)
	num, okN := polynomialNumeratorOverSharedParameterField(numAST, variable, fb)
	den, okD := polynomialNumeratorOverSharedParameterField(denAST, variable, fb)
	if !okN || !okD || num == nil || den == nil || num.IsZero() || den.IsZero() {
		return "", false
	}
	if den.Degree() < 1 || den.Degree() > eiLowDegreeMaxDenominatorDegree {
		return "", false
	}
	lambda, ok := eiRateInParameterField(rateExpr, variable, fb)
	if !ok {
		return "", false
	}
	ctx := &eiPoleContext{variable: variable, fb: fb, lambda: lambda, rateExpr: rateExpr, carrier: carrierExpr}

	layers, err := Squarefree(den)
	if err != nil || len(layers) < 2 {
		return "", false
	}
	var denominators []*PolyOverField
	var exponents []int
	product := NewPolyOverFieldConst(rationalOne)
	for i := 1; i < len(layers); i++ {
		layer := layers[i]
		if layer == nil || layer.IsZero() || layer.Degree() <= 0 {
			continue
		}
		power, err := polyPow(layer, i)
		if err != nil {
			return "", false
		}
		denominators = append(denominators, layer)
		exponents = append(exponents, i)
		product = product.Mul(power)
	}
	if len(denominators) == 0 {
		return "", false
	}
	contentPoly, rem, err := PolyDivide(den, product)
	if err != nil || rem == nil || !rem.IsZero() || contentPoly == nil || contentPoly.IsZero() || contentPoly.Degree() > 0 {
		return "", false
	}
	content := coeffAtPolyOverField(contentPoly, 0)
	if content == nil || content.IsZero() {
		return "", false
	}
	scaledNum := num
	if !content.IsOne() {
		scaledNum = scalePolyOverField(num, content.Inv().Simplify())
	}

	pf, err := PartialFraction(scaledNum, denominators, exponents)
	if err != nil || pf == nil || len(pf.Terms) != len(denominators) {
		return "", false
	}
	if !certifyHyperexpAffinePartialFractions(scaledNum, product, pf, denominators) {
		return "", false
	}

	var terms []ast.Expr
	if pf.PolynomialPart != nil && !pf.PolynomialPart.IsZero() {
		term, ok := ctx.polynomialPartTerm(pf.PolynomialPart)
		if !ok {
			return "", false
		}
		terms = append(terms, term)
	}
	for _, pfTerm := range pf.Terms {
		layerTerms, ok := ctx.layerTerms(pfTerm.Denominator, pfTerm.Numerators)
		if !ok {
			return "", false
		}
		terms = append(terms, layerTerms...)
	}
	// An answer with no Ei term is elementary, and the exact core owns elementary results (their
	// spelling stays what it was before this attempt existed). Only a genuine Ei answer ships from here.
	if len(terms) == 0 || ctx.eiTerms == 0 {
		return "", false
	}
	out := strings.TrimSpace(formatExpr(joinAdditiveExprs(terms)))
	if out == "" {
		return "", false
	}
	if substituted := strings.TrimSpace(fb.FormatWithSubstitution(out)); substituted != "" {
		out = substituted
	}
	return normalizeKeptPatternResult(out), true
}

// eiRateInParameterField reads the carrier rate as an element of K = Q(params): it must not depend on the
// integration variable and must not need an extension of the field.
func eiRateInParameterField(rateExpr ast.Expr, variable string, fb *FieldBuilder) (*RationalFunc, bool) {
	if rateExpr == nil || exprDependsOnVariable(rateExpr, variable) {
		return nil, false
	}
	rf, err := fb.BuildNormalized(rateExpr)
	if err != nil || rf == nil || rf.IsZero() || fb.Field == nil || len(fb.Field.Extensions) != 0 {
		return nil, false
	}
	if polyHasVariable(rf.Num, variable) || polyHasVariable(rf.Den, variable) {
		return nil, false
	}
	return rf.Simplify(), true
}

// polynomialPartTerm is t*S with lambda*S + S' = A (checked exactly).
func (c *eiPoleContext) polynomialPartTerm(a *PolyOverField) (ast.Expr, bool) {
	invLambda := c.lambda.Inv().Simplify()
	s := NewPolyOverFieldZero()
	deriv := a
	scale := invLambda
	sign := rationalOne
	for deriv != nil && !deriv.IsZero() {
		s = s.Add(scalePolyOverField(deriv, sign.Mul(scale).Simplify()))
		next, err := deriv.Differentiate()
		if err != nil {
			return nil, false
		}
		deriv = next
		scale = scale.Mul(invLambda).Simplify()
		sign = sign.Neg()
	}
	sPrime, err := s.Differentiate()
	if err != nil {
		return nil, false
	}
	if !scalePolyOverField(s, c.lambda).Add(sPrime).Sub(a).IsZero() {
		return nil, false
	}
	sAST, ok := polyOverFieldDisplayAST(s, c.variable)
	if !ok {
		return nil, false
	}
	return ast.NewMul(cloneExprAST(c.carrier), sAST), true
}

// layerTerms integrates sum_j N_j/Q^j (j = 1..len(nums), deg N_j < deg Q, Q squarefree) times the carrier:
// the Hermite-type reduction of the repeated poles followed by the simple-pole Ei terms.
func (c *eiPoleContext) layerTerms(q *PolyOverField, nums []*PolyOverField) ([]ast.Expr, bool) {
	e := len(nums)
	if q == nil || q.IsZero() || q.Degree() < 1 || e < 1 {
		return nil, false
	}
	qPrime, err := q.Differentiate()
	if err != nil || qPrime.IsZero() {
		return nil, false
	}
	cur := make([]*PolyOverField, e)
	for j, n := range nums {
		if n == nil {
			n = NewPolyOverFieldZero()
		}
		if !n.IsZero() && n.Degree() >= q.Degree() {
			return nil, false
		}
		cur[j] = n
	}

	v := NewPolyOverFieldZero()
	for k := e; k >= 2; k-- {
		nk := cur[k-1]
		if nk.IsZero() {
			continue
		}
		kq := scalePolyOverField(qPrime, NewRationalConst(big.NewRat(int64(k-1), 1)))
		inv, err := PolyModInverse(kq, q)
		if err != nil || inv == nil {
			return nil, false
		}
		_, u, err := PolyDivide(nk.Neg().Mul(inv), q)
		if err != nil || u == nil {
			return nil, false
		}
		numer := nk.Add(u.Mul(kq))
		w, rem, err := PolyDivide(numer, q)
		if err != nil || w == nil || rem == nil || !rem.IsZero() {
			return nil, false
		}
		if !w.Mul(q).Sub(numer).IsZero() {
			return nil, false
		}
		uPrime, err := u.Differentiate()
		if err != nil {
			return nil, false
		}
		next := w.Sub(scalePolyOverField(u, c.lambda)).Sub(uPrime)
		if !next.IsZero() && next.Degree() >= q.Degree() {
			return nil, false
		}
		cur[k-2] = cur[k-2].Add(next)
		qPow, err := polyPow(q, e-k)
		if err != nil {
			return nil, false
		}
		v = v.Add(u.Mul(qPow))
	}

	// The layer identity, cleared of denominators by Q^m (m = e-1), with D(t*V/Q^m) accounted for:
	//   lambda*V*Q + V'*Q - m*V*Q' + N_1'*Q^m == sum_j N_j*Q^(e-j),
	// where N_1' = cur[0] is the simple-pole numerator left by the reduction.
	m := e - 1
	if !c.layerIdentityHolds(q, qPrime, v, cur[0], nums, m) {
		return nil, false
	}

	var terms []ast.Expr
	if !v.IsZero() {
		vAST, ok := polyOverFieldDisplayAST(v, c.variable)
		qAST, okQ := polyOverFieldDisplayAST(q, c.variable)
		if !ok || !okQ {
			return nil, false
		}
		elementary := ast.NewDiv(ast.NewMul(cloneExprAST(c.carrier), vAST), positiveIntegerPowerAST(qAST, m))
		terms = append(terms, elementary)
	}
	simple, ok := c.simplePoleTerms(cur[0], q)
	if !ok {
		return nil, false
	}
	return append(terms, simple...), true
}

func (c *eiPoleContext) layerIdentityHolds(q, qPrime, v, n1 *PolyOverField, nums []*PolyOverField, m int) bool {
	vPrime, err := v.Differentiate()
	if err != nil {
		return false
	}
	qm, err := polyPow(q, m)
	if err != nil {
		return false
	}
	lhs := scalePolyOverField(v.Mul(q), c.lambda).
		Add(vPrime.Mul(q)).
		Sub(scalePolyOverField(v.Mul(qPrime), NewRationalConst(big.NewRat(int64(m), 1)))).
		Add(n1.Mul(qm))
	rhs := NewPolyOverFieldZero()
	for j := 1; j <= len(nums); j++ {
		if nums[j-1] == nil || nums[j-1].IsZero() {
			continue
		}
		power, err := polyPow(q, len(nums)-j)
		if err != nil {
			return false
		}
		rhs = rhs.Add(nums[j-1].Mul(power))
	}
	return lhs.Sub(rhs).IsZero()
}

// simplePoleTerms integrates t*N/Q for squarefree Q and deg N < deg Q as Ei terms, splitting Q over K into
// factors of degree 1 and 2.
func (c *eiPoleContext) simplePoleTerms(n, q *PolyOverField) ([]ast.Expr, bool) {
	if n == nil || n.IsZero() {
		return nil, true
	}
	factors, unit, ok := splitSquarefreeOverParameterField(q, c.variable)
	if !ok || unit == nil || unit.IsZero() {
		return nil, false
	}
	for _, f := range factors {
		if f.Degree() < 1 || f.Degree() > 2 {
			return nil, false
		}
	}
	scaled := n
	if !unit.IsOne() {
		scaled = scalePolyOverField(n, unit.Inv().Simplify())
	}
	numerators := []*PolyOverField{scaled}
	if len(factors) > 1 {
		ones := make([]int, len(factors))
		for i := range ones {
			ones[i] = 1
		}
		product := NewPolyOverFieldConst(rationalOne)
		for _, f := range factors {
			product = product.Mul(f)
		}
		pf, err := PartialFraction(scaled, factors, ones)
		if err != nil || pf == nil || len(pf.Terms) != len(factors) {
			return nil, false
		}
		if pf.PolynomialPart != nil && !pf.PolynomialPart.IsZero() {
			return nil, false
		}
		if !certifyHyperexpAffinePartialFractions(scaled, product, pf, factors) {
			return nil, false
		}
		numerators = numerators[:0]
		for _, term := range pf.Terms {
			if len(term.Numerators) != 1 {
				return nil, false
			}
			numerators = append(numerators, term.Numerators[0])
		}
	}
	var terms []ast.Expr
	for i, f := range factors {
		m := numerators[i]
		if m == nil || m.IsZero() {
			continue
		}
		var piece []ast.Expr
		switch f.Degree() {
		case 1:
			piece, ok = c.linearPoleTerms(f, m)
		default:
			piece, ok = c.quadraticPoleTerms(f, m)
		}
		if !ok {
			return nil, false
		}
		terms = append(terms, piece...)
	}
	return terms, true
}

// linearPoleTerms is residue*t(theta)*Ei(lambda*(y-theta)) for F = A*y + B, theta = -B/A, residue = M/A.
func (c *eiPoleContext) linearPoleTerms(f, m *PolyOverField) ([]ast.Expr, bool) {
	if m.Degree() > 0 {
		return nil, false
	}
	a, b := coeffAtPolyOverField(f, 1), coeffAtPolyOverField(f, 0)
	if a == nil || a.IsZero() {
		return nil, false
	}
	theta := b.Neg().Div(a).Simplify()
	residue := coeffAtPolyOverField(m, 0).Div(a).Simplify()
	thetaAST, okT := rationalFuncDisplayAST(theta)
	residueAST, okR := rationalFuncDisplayAST(residue)
	if !okT || !okR {
		return nil, false
	}
	return []ast.Expr{c.eiTerm(residueAST, thetaAST)}, true
}

// quadraticPoleTerms is the pair of Ei terms of the two roots of F = A*y^2 + B*y + C (step 4 of the theorem).
func (c *eiPoleContext) quadraticPoleTerms(f, m *PolyOverField) ([]ast.Expr, bool) {
	if m.Degree() > 1 {
		return nil, false
	}
	a, b, cc := coeffAtPolyOverField(f, 2), coeffAtPolyOverField(f, 1), coeffAtPolyOverField(f, 0)
	p1, p0 := coeffAtPolyOverField(m, 1), coeffAtPolyOverField(m, 0)
	if a == nil || a.IsZero() || b == nil || cc == nil || p1 == nil || p0 == nil {
		return nil, false
	}
	two := NewRationalConst(big.NewRat(2, 1))
	four := NewRationalConst(big.NewRat(4, 1))
	twoA := two.Mul(a).Simplify()
	disc := b.Mul(b).Sub(four.Mul(a).Mul(cc)).Simplify()
	if disc.IsZero() {
		return nil, false
	}
	rho := p1.Div(twoA).Simplify()
	sigma := p0.Sub(p1.Mul(b).Div(twoA)).Simplify()
	// M(theta) = p1*theta + p0 with theta = (-B + s*r)/(2A): the residue is rho + s*sigma/r.
	if !rho.Mul(twoA).Sub(p1).Simplify().IsZero() || !rho.Mul(b).Add(sigma).Sub(p0).Simplify().IsZero() {
		return nil, false
	}
	var rAST ast.Expr
	if root, isSquare := exactSquareRootRF(disc); isSquare && root != nil && !root.IsZero() &&
		root.Mul(root).Sub(disc).Simplify().IsZero() {
		var ok bool
		if rAST, ok = rationalFuncDisplayAST(root); !ok {
			return nil, false
		}
	} else {
		discAST, ok := rationalFuncDisplayAST(disc)
		if !ok {
			return nil, false
		}
		rAST = ast.NewCall("sqrt", discAST)
	}
	aAST, okA := rationalFuncDisplayAST(twoA)
	bAST, okB := rationalFuncDisplayAST(b)
	rhoAST, okRho := rationalFuncDisplayAST(rho)
	sigmaAST, okSigma := rationalFuncDisplayAST(sigma)
	if !okA || !okB || !okRho || !okSigma {
		return nil, false
	}
	var out []ast.Expr
	for _, sign := range []int{1, -1} {
		signedR := cloneExprAST(rAST)
		if sign < 0 {
			signedR = negateExprAST(signedR)
		}
		theta := ast.NewDiv(ast.NewAdd(negateExprAST(cloneExprAST(bAST)), signedR), cloneExprAST(aAST))
		residue := cloneExprAST(rhoAST)
		if !sigma.IsZero() {
			ratio := ast.Expr(ast.NewDiv(cloneExprAST(sigmaAST), cloneExprAST(rAST)))
			if sign < 0 {
				residue = ast.NewSub(residue, ratio)
			} else {
				residue = ast.NewAdd(residue, ratio)
			}
		}
		out = append(out, c.eiTerm(rewriteNeutralElements(residue), rewriteNeutralElements(theta)))
	}
	return out, true
}

// eiTerm is residue * t(theta) * Ei(lambda*(y - theta)), the primitive of residue*t(y)/(y - theta).
func (c *eiPoleContext) eiTerm(residue, theta ast.Expr) ast.Expr {
	c.eiTerms++
	arg := ast.NewMul(cloneExprAST(c.rateExpr), rewriteNeutralElements(ast.NewSub(ast.NewVariable(c.variable), cloneExprAST(theta))))
	ei := ast.Expr(ast.NewCall("Ei", arg))
	// t(theta) = 1 at theta = 0 for a carrier exp(m*y) or base^(m*y) (no constant in the exponent).
	if !isNumericRationalExpr(theta, big.NewRat(0, 1)) {
		shift := rewriteNeutralElements(substituteSymbolAST(cloneExprAST(c.carrier), c.variable, cloneExprAST(theta)))
		ei = ast.NewMul(shift, ei)
	}
	if isNumericRationalExpr(residue, big.NewRat(1, 1)) {
		return rewriteNeutralElements(ei)
	}
	return rewriteNeutralElements(ast.NewMul(residue, ei))
}

// polyOverFieldDisplayAST writes a polynomial over K as an expression in the variable.
func polyOverFieldDisplayAST(p *PolyOverField, variable string) (ast.Expr, bool) {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() {
		return ast.NewNumberLiteral(big.NewRat(0, 1)), true
	}
	var terms []ast.Expr
	for d := 0; d <= p.Degree(); d++ {
		coeff := coeffAtPolyOverField(p, d)
		if coeff == nil || coeff.IsZero() {
			continue
		}
		coeffAST, ok := rationalFuncDisplayAST(coeff)
		if !ok {
			return nil, false
		}
		switch {
		case d == 0:
			terms = append(terms, coeffAST)
		case coeff.IsOne():
			terms = append(terms, positiveIntegerPowerAST(ast.NewVariable(variable), d))
		default:
			terms = append(terms, ast.NewMul(coeffAST, positiveIntegerPowerAST(ast.NewVariable(variable), d)))
		}
	}
	return joinAdditiveExprs(terms), true
}

// splitSquarefreeOverParameterField writes a squarefree q in K[y] as unit * prod(factors) with every factor
// of positive degree, verifying the product exactly. A polynomial of degree <= 2 is its own factor. The
// factors are NOT claimed irreducible; the product identity is the only claim. ok=false means "could not
// split" (see SCOPE above).
func splitSquarefreeOverParameterField(q *PolyOverField, variable string) ([]*PolyOverField, *RationalFunc, bool) {
	q = normalizePolyOverFieldInput(q)
	if q == nil || q.IsZero() || q.Degree() < 1 {
		return nil, nil, false
	}
	if q.Degree() <= 2 {
		return []*PolyOverField{q}, rationalOne, true
	}
	var raw []*PolyOverField
	if polyOverFieldCoeffsArePureRationals(q) {
		factors, err := FactorUnivariateQ(q)
		if err != nil {
			return nil, nil, false
		}
		raw = factors
	} else {
		mv, ok := q.ToPolyMVOK()
		if !ok || mv == nil || len(collectPolyVariables(mv)) != 2 {
			return nil, nil, false
		}
		factors, err := FactorBivariateQ(mv)
		if err != nil {
			return nil, nil, false
		}
		for _, f := range factors {
			fp, err := polyMVToPolyOverFieldByVar(f, variable)
			if err != nil || fp == nil {
				return nil, nil, false
			}
			raw = append(raw, fp)
		}
	}
	var factors []*PolyOverField
	product := NewPolyOverFieldConst(rationalOne)
	for _, f := range raw {
		if f == nil || f.IsZero() || f.Degree() < 1 {
			continue
		}
		factors = append(factors, f)
		product = product.Mul(f)
	}
	if len(factors) == 0 {
		return nil, nil, false
	}
	quo, rem, err := PolyDivide(q, product)
	if err != nil || quo == nil || rem == nil || !rem.IsZero() || quo.IsZero() || quo.Degree() > 0 {
		return nil, nil, false
	}
	unit := coeffAtPolyOverField(quo, 0)
	if unit == nil || unit.IsZero() {
		return nil, nil, false
	}
	if !product.Mul(NewPolyOverFieldConst(unit)).Sub(q).IsZero() {
		return nil, nil, false
	}
	return factors, unit, true
}
