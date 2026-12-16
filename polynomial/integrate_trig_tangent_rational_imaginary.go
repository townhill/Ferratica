package polynomial

// Rational functions of tan over Q(i)(params) by the tan chart and linear partial fractions
// (Ferratica-gc9ai).
//
// 1/((a+i*a*tan(e+f*x))^3*(c+d*tan(e+f*x))^3) has no radical, so the odd-parity and Euler routes leave it
// to the core, which reached an answer only after about 150 s of parametric gcds modulo i^2+1 spread over
// the hyperexponential case, the Q(i) partial fractions of the base case and a heuristic Risch pass (RUBI
// 4.3.2.1 row 1099). In the tan chart u = tan(theta) the integrand is R(u)/(beta*(1+u^2)), a rational
// function whose denominator splits into linear factors over K = Q(i)(params): 1+u^2 = (u-i)(u+i) and
// a + i*a*u = i*a*(u-i). Written with its poles merged over K, 1/((i*a)^3*(u-i)^4*(u+i)*(c+d*u)^3*f), it is
// integrated in well under a second by the multi-linear partial-fraction route, whose exact identity
// certifies the partial fractions.

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// tryIntegrateTanRationalOverImaginaryUnit integrates F(sin theta, cos theta) of even total parity, with
// the imaginary unit and a parameter and without a radical, through the tan chart. THEOREM: as for the
// tan chart of trig-odd-parity-chain-substitution (F = G(u) as an identity of values, D(u) = beta*(1+u^2),
// chain rule, Bronstein Lemma 3.2.2); the image is then rewritten, value-checked, with its denominator
// as a product of linear factors over Q(i)(params) (tangentChartLinearFactorImage). Acceptance is the
// chart's (oddParityIntegrateCandidate): a certified inner answer ships unless the final numeric check
// refutes it. (_, false) means "not handled".
func tryIntegrateTanRationalOverImaginaryUnit(expr ast.Expr, variable string, exactProof *bool, parent *IntegrateOptions) (string, bool) {
	if exactProof != nil {
		*exactProof = false
	}
	if expr == nil || variable == "" || !astMentionsImaginaryUnit(expr) || !containsTrigCall(expr) ||
		oddParityHasRadicalOrSymbolicPower(expr, variable) || !exprHasFreeParameters(expr, variable) {
		return "", false
	}
	working, theta, thetaStr, beta, ok := oddParityPrepare(expr, variable)
	if !ok || theta == nil {
		return "", false
	}
	uVar := freshVariableName("u", expr)
	b := &tangentChartBuilder{thetaStr: thetaStr, variable: variable, uVar: uVar}
	image, ok := b.image(working, beta)
	if !ok {
		return "", false
	}
	linear, ok := tangentChartLinearFactorImage(image, uVar)
	if !ok {
		return "", false
	}
	answer, exact, ok := oddParityIntegrateCandidate(expr, theta, oddParityCandidate{chart: oddParityChartTan, image: linear}, uVar, variable, parent)
	if !ok {
		return "", false
	}
	if exactProof != nil {
		*exactProof = exact
	}
	return answer, true
}

// tangentChartLinearFactorImage rewrites a rational function of u over K = Q(i)(params) as
// N(u) / prod_j (u - r_j)^(m_j) with distinct r_j in K, the denominator made monic and every power merged
// over K (a + i*a*u and u - i are proportional over K although not as polynomials in the indeterminate i,
// so they must become one factor before partial fractions that treat i as a symbol). The candidate roots
// are those of the linear factors of the image's denominator and the roots in Q(i) of its quadratic
// factors with numeric coefficients (1 + u^2 = (u - i)(u + i)); each multiplicity is the number of exact
// divisions of the denominator by u - r_j in K[u], and the denominator must split completely. The result
// is checked to take the same values as the image. ok = false when the field lacks i, the image is not a
// rational function of u, or the denominator does not split over K.
func tangentChartLinearFactorImage(image ast.Expr, uVar string) (result ast.Expr, ok bool) {
	defer func() {
		if recover() != nil {
			result, ok = nil, false
		}
	}()
	builder := NewFieldBuilderWithParams(uVar, collectFreeParams(image, uVar))
	rf, err := builder.Build(image)
	if err != nil || rf == nil || rf.IsZero() || builder.imagVar != "i" || builder.Field == nil ||
		len(builder.Field.Extensions) > 0 || !constantFieldContainsImaginaryUnit(builder.Field) {
		return nil, false
	}
	k := newKArith(builder.Field, uVar)
	if k == nil {
		return nil, false
	}
	numPF, err1 := polyMVToPolyOverFieldByVar(rf.Num, uVar)
	denPF, err2 := polyMVToPolyOverFieldByVar(rf.Den, uVar)
	if err1 != nil || err2 != nil {
		return nil, false
	}
	num, den, fracOK := k.monicFraction(numPF, denPF)
	if !fracOK || den.Degree() < 1 {
		return nil, false
	}

	// Candidate roots from the factors of the image's denominator, built with the same builder so that
	// i and the parameters are the same variables.
	var cands []*RationalFunc
	_, dens, _ := collectMulFactors(cloneExprAST(image))
	for _, f := range dens {
		base := f
		if bin, isBin := f.(*ast.BinaryExpr); isBin && bin.Op == ast.BinaryPow {
			if lit, isLit := extractSimpleRationalLiteral(bin.Right); isLit && lit != nil && lit.IsInt() && lit.Sign() > 0 {
				base = bin.Left
			}
		}
		if !exprMentionsSymbol(base, uVar) {
			continue
		}
		brf, bErr := builder.Build(cloneExprAST(base))
		if bErr != nil || brf == nil || polyHasVariable(brf.Den, uVar) {
			continue
		}
		bp, cErr := polyMVToPolyOverFieldByVar(brf.Num, uVar)
		if cErr != nil {
			continue
		}
		if bp, cErr = k.canon(bp); cErr != nil {
			continue
		}
		cands = append(cands, tangentChartRootsInK(k, bp)...)
	}
	if len(cands) == 0 {
		return nil, false
	}

	// Multiplicities by exact division; the denominator must split completely.
	rest := den
	type pole struct {
		root *RationalFunc
		mult int
	}
	var poles []pole
	uPoly := NewPolyOverFieldVar(uVar)
	for _, r := range cands {
		lin, linErr := k.sub(uPoly, NewPolyOverFieldConst(r))
		if linErr != nil {
			return nil, false
		}
		m := 0
		for rest.Degree() >= 1 {
			q, rem, dErr := k.divmod(rest, lin)
			if dErr != nil || !rem.IsZero() {
				break
			}
			rest, m = q, m+1
		}
		if m > 0 {
			poles = append(poles, pole{root: r, mult: m})
		}
	}
	if rest.Degree() != 0 || len(poles) == 0 {
		return nil, false
	}
	// Lowest terms over K: a numerator factor u - r_j that exists only modulo i^2+1
	// ((a+i*a*u)^8 over (1+u^2)^9 shares (u-i)^8) is divided out, by exact division in K[u], so the
	// partial fractions see the reduced pole orders.
	for j := range poles {
		lin, linErr := k.sub(uPoly, NewPolyOverFieldConst(poles[j].root))
		if linErr != nil {
			return nil, false
		}
		for poles[j].mult > 0 && num.Degree() >= 1 {
			q, rem, dErr := k.divmod(num, lin)
			if dErr != nil || !rem.IsZero() {
				break
			}
			num, poles[j].mult = q, poles[j].mult-1
		}
	}
	kept := poles[:0]
	for _, p := range poles {
		if p.mult > 0 {
			kept = append(kept, p)
		}
	}
	poles = kept
	if len(poles) == 0 {
		return nil, false // a polynomial image: the ordinary pipeline is cheaper than partial fractions
	}
	parse := func(s string) (ast.Expr, bool) {
		e, pErr := parseStandaloneExpr(strings.TrimSpace(s))
		return e, pErr == nil && e != nil
	}
	numE, okN := parse(num.String())
	restE, okR := parse(rest.String())
	if !okN || !okR {
		return nil, false
	}
	// Each pole r = p/q (p, q polynomials in the parameters and i) becomes the factor q*u - p with
	// polynomial coefficients, the form the multi-linear partial-fraction route reads (it declines a
	// factor such as u + c/d); (u - r)^m = (q*u - p)^m / q^m, so q^m joins the numerator.
	numFactors := []ast.Expr{numE}
	var denFactors []ast.Expr
	if !rest.IsZero() && !(rest.Degree() == 0 && rest.LeadingCoeff() != nil && rest.LeadingCoeff().IsOne()) {
		denFactors = append(denFactors, restE)
	}
	for _, p := range poles {
		pE, okP := trigEulerPolyExpr(p.root.Num)
		qE, okQ := trigEulerPolyExpr(p.root.Den)
		if !okP || !okQ {
			return nil, false
		}
		var lin ast.Expr = &ast.Symbol{Name: uVar}
		if !p.root.Den.IsOne() {
			lin = tcMul(cloneExprAST(qE), lin)
			numFactors = append(numFactors, crsrIntPower(qE, int64(p.mult)))
		}
		lin = ast.NewSub(lin, pE)
		denFactors = append(denFactors, crsrIntPower(lin, int64(p.mult)))
	}
	result = crsrAssembleQuotient(numFactors, denFactors)
	if !oddParitySameValues(image, result, uVar) {
		return nil, false
	}
	return result, true
}

// tangentChartRootsInK returns the roots in K of a polynomial factor p of degree 1, or of degree 2 with
// numeric coefficients and a discriminant that is plus or minus the square of a rational number (roots in
// Q(i)); nothing otherwise.
func tangentChartRootsInK(k *kArith, p *PolyOverField) []*RationalFunc {
	switch p.Degree() {
	case 1:
		lc := coeffAtPolyOverField(p, 1)
		inv, err := k.inv(lc)
		if err != nil {
			return nil
		}
		c0 := coeffAtPolyOverField(p, 0)
		if c0 == nil {
			c0 = NewRationalZero()
		}
		r, err := CanonicalizeRationalFuncInConstantField(c0.Neg().Mul(inv), k.field)
		if err != nil || r == nil {
			return nil
		}
		return []*RationalFunc{r}
	case 2:
		var c [3]*big.Rat
		for j := 0; j <= 2; j++ {
			cj := coeffAtPolyOverField(p, j)
			if cj == nil {
				c[j] = new(big.Rat)
				continue
			}
			v, isConst := ratValueIfConstant(cj)
			if !isConst {
				return nil
			}
			c[j] = v
		}
		if c[2].Sign() == 0 {
			return nil
		}
		// u = (-c1 +- sqrt(disc)) / (2 c2), disc = c1^2 - 4 c0 c2.
		disc := new(big.Rat).Sub(new(big.Rat).Mul(c[1], c[1]), new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(c[0], c[2])))
		imag := disc.Sign() < 0
		s, isSquare := ratSquareRootQ(new(big.Rat).Abs(disc))
		if !isSquare {
			return nil
		}
		twoC2 := new(big.Rat).Mul(big.NewRat(2, 1), c[2])
		re := new(big.Rat).Quo(new(big.Rat).Neg(c[1]), twoC2)
		half := new(big.Rat).Quo(s, twoC2)
		var out []*RationalFunc
		for _, sign := range []int64{1, -1} {
			h := new(big.Rat).Mul(half, big.NewRat(sign, 1))
			var r *RationalFunc
			if imag {
				r = NewRationalConst(re).Add(NewRationalConst(h).Mul(NewRationalFunc(NewPolyVar("i"), polyOne)))
			} else {
				r = NewRationalConst(new(big.Rat).Add(re, h))
			}
			rc, err := CanonicalizeRationalFuncInConstantField(r, k.field)
			if err != nil || rc == nil {
				return nil
			}
			out = append(out, rc)
		}
		return out
	}
	return nil
}

// ratSquareRootQ returns s >= 0 with s^2 = v for a nonnegative rational v that is a perfect square.
func ratSquareRootQ(v *big.Rat) (*big.Rat, bool) {
	if v.Sign() < 0 {
		return nil, false
	}
	num, den := new(big.Int).Sqrt(v.Num()), new(big.Int).Sqrt(v.Denom())
	if new(big.Int).Mul(num, num).Cmp(v.Num()) != 0 || new(big.Int).Mul(den, den).Cmp(v.Denom()) != 0 {
		return nil, false
	}
	return new(big.Rat).SetFrac(num, den), true
}
