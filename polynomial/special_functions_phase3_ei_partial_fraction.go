package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateHyperexpRationalLinearPoleEi integrates a constant-rate
// hyperexponential carrier times a rational function whose denominator splits
// into affine factors over the coefficient field. Repeated poles use
//
//	K_1(W) = exp(-lambda*alpha/beta) * Ei(lambda*W/beta) / beta,
//	K_m(W) = lambda*K_(m-1)(W)/((m-1)*beta)
//	         - exp(lambda*x)/((m-1)*beta*W^(m-1)),
//
// where W=alpha+beta*x. The rational partial fraction decomposition is proved
// by an exact polynomial identity before these termwise primitives are emitted.
// This is the affine-pole specialization of Bronstein's hyperexponential Risch
// differential equation reduction (Section 5.9); the displayed recurrence is
// obtained by differentiating exp(lambda*x)/W^(m-1).
//
// The Ei terms of one pole are added (special_term_coefficients.go). When every
// sum is proved zero the integral is elementary, and the answer is the remaining
// terms t*E/W^k and the polynomial part, with no Ei (Ferratica-h3ae8). The
// route does not leave those integrals to the exact core: its denominator bound
// stalls on two non-monic affine poles, which the recurrence answers at once.
func tryIntegrateHyperexpRationalLinearPoleEi(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	residual, rateExpr, carrierExpr, ok := splitSingleHyperexpCarrier(expr, variable)
	if !ok || residual == nil || rateExpr == nil || carrierExpr == nil {
		return "", false
	}
	// 4^x has the rate log(4), which the integrand does not spell: relate it to a log(2) of the cofactor, or the zero
	// tests below read the two as independent. Square roots stay as the request relates them.
	if related, changed := relateDependentNumericConstants(ast.NewMul(rateExpr, residual), false); changed {
		product, isProduct := related.(*ast.BinaryExpr)
		if !isProduct || product.Op != ast.BinaryMul {
			return "", false
		}
		rateExpr, residual = product.Left, product.Right
	}
	rateExpr = rewriteNeutralElements(rateExpr)
	rateStr := strings.TrimSpace(formatExpr(rateExpr))
	if rateStr == "" || rateStr == "0" {
		return "", false
	}

	numAST, denAST, ok := splitProperRationalAST(residual, variable)
	if !ok {
		return "", false
	}
	// Keep the established canonical display for genuinely distinct simple
	// poles. It is also cheaper than constructing the complete decomposition.
	if out, ok := tryIntegrateExpRationalDistinctSimplePoleEi(residual, rateExpr, variable); ok {
		return out, true
	}
	if data, ok := buildHyperexpAffinePartialFractions(residual, numAST, denAST, variable); ok {
		// The coefficients are read back in the integrand's spelling (coefficientAST), where a symbol clog_21 or c1 of
		// the integrand would be the builder's log(2) or pi.
		if builderTookASymbolName(data.builder, expr) {
			return "", false
		}
		if out, ok := formatHyperexpAffinePartialFractionIntegral(data, rateExpr, carrierExpr, variable); ok {
			return out, true
		}
	}
	// Poles that do not split into affine factors over the coefficient field: irreducible quadratic
	// factors and Hermite-reduced repeated poles (special_functions_ei_low_degree_poles.go). Tried last,
	// so every answer the two attempts above produce is unchanged.
	return tryIntegrateHyperexpRationalLowDegreePoleEi(numAST, denAST, rateExpr, carrierExpr, variable)
}

func tryIntegrateExpRationalDistinctSimplePoleEi(residual, rateExpr ast.Expr, variable string) (string, bool) {
	numAST, denAST, ok := splitProperRationalAST(residual, variable)
	if !ok {
		return "", false
	}
	numPoly, err := BuildPolyOverField(numAST, variable)
	if err != nil || numPoly == nil {
		return "", false
	}
	denPoly, err := BuildPolyOverField(denAST, variable)
	if err != nil || denPoly == nil || denPoly.IsZero() || denPoly.Degree() < 1 || denPoly.Degree() > 8 {
		return "", false
	}
	if numPoly.Degree() >= denPoly.Degree() {
		return "", false
	}

	roots, ok := simpleLinearRootsForDenominator(denAST, denPoly, variable)
	if !ok || len(roots) == 0 || len(roots) != denPoly.Degree() {
		return "", false
	}
	denDerivAST, err := differentiateStandaloneRealAST(denAST, variable)
	if err != nil || denDerivAST == nil {
		return "", false
	}
	denDerivAST = rewriteNeutralElements(denDerivAST)

	terms := make([]string, 0, len(roots))
	for _, root := range roots {
		root = rewriteNeutralElements(root)
		numAtRoot := rewriteNeutralElements(substituteSymbolAST(cloneExprAST(numAST), variable, cloneExprAST(root)))
		denDerivAtRoot := rewriteNeutralElements(substituteSymbolAST(cloneExprAST(denDerivAST), variable, cloneExprAST(root)))
		residue, ok := formatSimplePoleResidue(numAtRoot, denDerivAtRoot)
		if !ok {
			return "", false
		}
		if residue == "0" || constantProvedZero(numAtRoot) {
			continue
		}

		expShiftArg := formatSimplifiedSpecialArg(ast.NewMul(cloneExprAST(rateExpr), cloneExprAST(root)))
		eiArg := formatSimplifiedSpecialArg(ast.NewMul(
			cloneExprAST(rateExpr),
			rewriteNeutralElements(ast.NewSub(ast.NewVariable(variable), cloneExprAST(root))),
		))
		if eiArg == "" || eiArg == "0" {
			return "", false
		}

		factors := []string{residue}
		if expShiftArg != "" && expShiftArg != "0" {
			factors = append(factors, "exp("+expShiftArg+")")
		}
		factors = append(factors, "Ei("+eiArg+")")
		terms = append(terms, stripParensAroundNumericCoeff(formatSymbolicProduct(factors...)))
	}
	out := strings.TrimSpace(joinSignedTerms(terms))
	if out == "" {
		return "", false
	}
	return normalizeKeptPatternResult(out), true
}

type hyperexpAffinePartialFractionData struct {
	pf        *PartialFractionResult
	factors   []multiLinearPowerFactor
	builder   *FieldBuilder
	atoms     []*PolyMV
	certified bool
}

// buildHyperexpAffinePartialFractions first uses the written affine factors,
// which is robust over symbolic parameter fields. If the denominator was
// expanded, it falls back to the complete rational partial-fraction engine.
// Both routes are accepted only after exact cross-multiplied reconstruction.
func buildHyperexpAffinePartialFractions(residual, numAST, denAST ast.Expr, variable string) (*hyperexpAffinePartialFractionData, bool) {
	if data, ok := buildExplicitHyperexpAffinePartialFractions(numAST, denAST, variable); ok {
		return data, true
	}
	return buildFactoredHyperexpAffinePartialFractions(residual, variable)
}

func buildExplicitHyperexpAffinePartialFractions(numAST, denAST ast.Expr, variable string) (*hyperexpAffinePartialFractionData, bool) {
	fb := NewFieldBuilder(variable)
	raw, unit, ok := collectMultiLinearPowerDenominatorFactors(denAST, variable, fb, false)
	if !ok || len(raw) == 0 {
		return nil, false
	}
	factors, unit, ok := mergeProportionalMultiLinearPowerFactors(raw, unit)
	if !ok || len(factors) == 0 {
		return nil, false
	}
	totalOrder := 0
	for _, factor := range factors {
		totalOrder += factor.n
	}
	if totalOrder <= 0 {
		return nil, false
	}

	numPoly, ok := polynomialNumeratorOverSharedParameterField(numAST, variable, fb)
	if !ok || numPoly == nil || unit == nil || unit.IsZero() {
		return nil, false
	}
	if !unit.IsOne() {
		numPoly = scalePolyOverField(numPoly, unit.Inv().Simplify())
	}

	factorPolys := make([]*PolyOverField, len(factors))
	exponents := make([]int, len(factors))
	totalDen := NewPolyOverFieldConst(rationalOne)
	for i, factor := range factors {
		factorPoly := NewPolyOverFieldMonomial(variable, factor.beta, 1)
		if !factor.alpha.IsZero() {
			factorPoly = factorPoly.Add(NewPolyOverFieldConst(factor.alpha))
		}
		factorPolys[i] = factorPoly
		exponents[i] = factor.n
		factorPower, err := polyPow(factorPoly, factor.n)
		if err != nil {
			return nil, false
		}
		totalDen = totalDen.Mul(factorPower)
	}

	pf, err := PartialFraction(numPoly, factorPolys, exponents)
	if err != nil || pf == nil || len(pf.Terms) != len(factors) {
		return nil, false
	}
	if !certifyHyperexpAffinePartialFractions(numPoly, totalDen, pf, factorPolys) {
		return nil, false
	}
	return &hyperexpAffinePartialFractionData{
		pf:        pf,
		factors:   factors,
		builder:   fb,
		atoms:     multiLinearPowerDenominatorAtoms(factors, unit),
		certified: true,
	}, true
}

func buildFactoredHyperexpAffinePartialFractions(residual ast.Expr, variable string) (*hyperexpAffinePartialFractionData, bool) {
	fb := NewFieldBuilder(variable)
	rf, err := fb.BuildNormalized(residual)
	if err != nil || rf == nil || fb.Field == nil || len(fb.Field.Extensions) != 0 {
		return nil, false
	}
	num := convertPolyMVToPolyOverField(rf.Num, variable)
	den := convertPolyMVToPolyOverField(rf.Den, variable)
	if num == nil || den == nil || den.IsZero() || den.Degree() <= 0 {
		return nil, false
	}
	pf, err := fullPartialFractionFromNumDen(num, den)
	if err != nil || pf == nil || len(pf.Terms) == 0 {
		return nil, false
	}

	factors := make([]multiLinearPowerFactor, len(pf.Terms))
	factorPolys := make([]*PolyOverField, len(pf.Terms))
	for i, term := range pf.Terms {
		d := normalizePolyOverFieldInput(term.Denominator)
		if d == nil || d.IsZero() || d.Degree() != 1 || len(term.Numerators) == 0 {
			return nil, false
		}
		beta := coeffAtPolyOverField(d, 1)
		alpha := coeffAtPolyOverField(d, 0)
		if beta == nil || beta.IsZero() || alpha == nil {
			return nil, false
		}
		baseAST, parseErrs := parser.Parse(d.String())
		if len(parseErrs) > 0 || baseAST == nil {
			return nil, false
		}
		factors[i] = multiLinearPowerFactor{
			alpha: alpha, beta: beta, n: len(term.Numerators), baseAST: baseAST,
		}
		factorPolys[i] = d
	}
	if !certifyHyperexpAffinePartialFractions(num, den, pf, factorPolys) {
		return nil, false
	}
	return &hyperexpAffinePartialFractionData{
		pf:        pf,
		factors:   factors,
		builder:   fb,
		atoms:     multiLinearPowerDenominatorAtoms(factors, rationalOne),
		certified: true,
	}, true
}

func polynomialNumeratorOverSharedParameterField(expr ast.Expr, variable string, fb *FieldBuilder) (*PolyOverField, bool) {
	rf, err := fb.BuildNormalized(expr)
	if err != nil || rf == nil || fb.Field == nil || len(fb.Field.Extensions) != 0 {
		return nil, false
	}
	num := convertPolyMVToPolyOverField(rf.Num, variable)
	den := convertPolyMVToPolyOverField(rf.Den, variable)
	if num == nil || den == nil || den.IsZero() || den.Degree() != 0 {
		return nil, false
	}
	denConst := den.LeadingCoeff()
	if denConst == nil || denConst.IsZero() {
		return nil, false
	}
	if !denConst.IsOne() {
		num = scalePolyOverField(num, denConst.Inv().Simplify())
	}
	return num, true
}

// certifyHyperexpAffinePartialFractions proves pf == targetNum/targetDen by
// clearing the product of the returned affine factors. It does not trust the
// decomposition merely because PartialFraction returned without an error.
func certifyHyperexpAffinePartialFractions(targetNum, targetDen *PolyOverField, pf *PartialFractionResult, factorPolys []*PolyOverField) bool {
	if targetNum == nil || targetDen == nil || targetDen.IsZero() || pf == nil || len(pf.Terms) != len(factorPolys) {
		return false
	}
	total := NewPolyOverFieldConst(rationalOne)
	for i, factor := range factorPolys {
		if factor == nil || factor.IsZero() || len(pf.Terms[i].Numerators) == 0 || !pf.Terms[i].Denominator.Sub(factor).IsZero() {
			return false
		}
		power, err := polyPow(factor, len(pf.Terms[i].Numerators))
		if err != nil {
			return false
		}
		total = total.Mul(power)
	}
	lhs := NewPolyOverFieldZero()
	if pf.PolynomialPart != nil && !pf.PolynomialPart.IsZero() {
		lhs = pf.PolynomialPart.Mul(total)
	}
	for i, term := range pf.Terms {
		for j, numerator := range term.Numerators {
			if numerator == nil || numerator.IsZero() {
				continue
			}
			cofactor := NewPolyOverFieldConst(rationalOne)
			for k, factor := range factorPolys {
				exponent := len(pf.Terms[k].Numerators)
				if k == i {
					exponent -= j + 1
				}
				power, err := polyPow(factor, exponent)
				if err != nil {
					return false
				}
				cofactor = cofactor.Mul(power)
			}
			lhs = lhs.Add(numerator.Mul(cofactor))
		}
	}
	return lhs.Mul(targetDen).Sub(targetNum.Mul(total)).IsZero()
}

func rationalFuncDisplayAST(value *RationalFunc) (ast.Expr, bool) {
	if value == nil {
		return nil, false
	}
	parsed, errs := parser.Parse(value.String())
	return parsed, len(errs) == 0 && parsed != nil
}

func positiveIntegerPowerAST(base ast.Expr, exponent int) ast.Expr {
	if exponent <= 0 {
		return ast.NewNumberLiteral(big.NewRat(1, 1))
	}
	if exponent == 1 {
		return cloneExprAST(base)
	}
	return ast.NewPower(cloneExprAST(base), ast.NewNumberLiteral(big.NewRat(int64(exponent), 1)))
}

func factorialRationalFunc(n int) *RationalFunc {
	value := big.NewInt(1)
	for i := 2; i <= n; i++ {
		value.Mul(value, big.NewInt(int64(i)))
	}
	return NewRationalConst(new(big.Rat).SetInt(value))
}

// splitSingleHyperexpCarrier extracts one factor t with Dt/t constant in the
// integration variable. Unlike splitSingleExpCarrier, it deliberately uses the
// shared hyperexponential matcher, so a^(m*x) is represented by the exact rate
// m*log(a) while the original carrier spelling is preserved in rational terms.
func splitSingleHyperexpCarrier(expr ast.Expr, variable string) (residual, rate, carrier ast.Expr, ok bool) {
	type signedFactor struct {
		expr ast.Expr
		sign int
	}
	var factors []signedFactor
	var collect func(ast.Expr, int)
	collect = func(e ast.Expr, sign int) {
		if e == nil {
			return
		}
		if b, isBinary := e.(*ast.BinaryExpr); isBinary && b != nil {
			switch b.Op {
			case ast.BinaryMul:
				collect(b.Left, sign)
				collect(b.Right, sign)
				return
			case ast.BinaryDiv:
				collect(b.Left, sign)
				collect(b.Right, -sign)
				return
			}
		}
		factors = append(factors, signedFactor{expr: e, sign: sign})
	}
	collect(expr, 1)

	var nums, dens []ast.Expr
	for _, factor := range factors {
		k, t, matched := matchHyperexpCarrier(factor.expr, variable)
		if matched {
			if rate != nil {
				return nil, nil, nil, false
			}
			if factor.sign < 0 {
				rate = negateExprAST(k)
				carrier = ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), cloneExprAST(t))
			} else {
				rate = k
				carrier = t
			}
			continue
		}
		if factor.sign >= 0 {
			nums = append(nums, factor.expr)
		} else {
			dens = append(dens, factor.expr)
		}
	}
	if rate == nil || carrier == nil {
		return nil, nil, nil, false
	}
	numerator := buildMulFromFactors(nums)
	if len(dens) == 0 {
		return rewriteNeutralElements(numerator), rewriteNeutralElements(rate), rewriteNeutralElements(carrier), true
	}
	denominator := buildMulFromFactors(dens)
	return rewriteNeutralElements(ast.NewDiv(numerator, denominator)), rewriteNeutralElements(rate), rewriteNeutralElements(carrier), true
}

func splitProperRationalAST(expr ast.Expr, variable string) (ast.Expr, ast.Expr, bool) {
	if expr == nil || variable == "" {
		return nil, nil, false
	}
	if bin, ok := expr.(*ast.BinaryExpr); ok && bin != nil && bin.Op == ast.BinaryDiv {
		if bin.Left == nil || bin.Right == nil {
			return nil, nil, false
		}
		return rewriteNeutralElements(bin.Left), rewriteNeutralElements(bin.Right), true
	}
	return nil, nil, false
}

func simpleLinearRootsForDenominator(denAST ast.Expr, denPoly *PolyOverField, variable string) ([]ast.Expr, bool) {
	if denAST == nil || denPoly == nil || denPoly.Degree() <= 0 {
		return nil, false
	}

	if roots, ok := simpleLinearRootsFromExplicitProduct(denAST, variable); ok && len(roots) == denPoly.Degree() {
		return roots, true
	}

	factors, err := FactorUnivariateQ(denPoly)
	if err != nil || len(factors) == 0 {
		return nil, false
	}
	roots := make([]ast.Expr, 0, denPoly.Degree())
	seen := make(map[string]bool, denPoly.Degree())
	for _, factor := range factors {
		if factor == nil || factor.IsZero() {
			return nil, false
		}
		if factor.Degree() == 0 {
			continue
		}
		root, ok := rootOfRationalLinearPoly(factor)
		if !ok || root == nil {
			return nil, false
		}
		key := formatExpr(rewriteNeutralElements(cloneExprAST(root)))
		if key == "" || seen[key] {
			return nil, false
		}
		seen[key] = true
		roots = append(roots, root)
	}
	return roots, len(roots) == denPoly.Degree()
}

func simpleLinearRootsFromExplicitProduct(denAST ast.Expr, variable string) ([]ast.Expr, bool) {
	var factors []ast.Expr
	collectMulFactorsSimple(denAST, &factors)
	if len(factors) == 0 {
		return nil, false
	}
	roots := make([]ast.Expr, 0, len(factors))
	seen := make(map[string]bool, len(factors))
	for _, factor := range factors {
		if factor == nil {
			return nil, false
		}
		if !exprDependsOnVariable(factor, variable) {
			continue
		}
		root, ok := rootOfExplicitLinearFactorOverConstants(factor, variable)
		if !ok || root == nil {
			return nil, false
		}
		root = rewriteNeutralElements(root)
		key := formatExpr(cloneExprAST(root))
		if key == "" || seen[key] {
			return nil, false
		}
		seen[key] = true
		roots = append(roots, root)
	}
	if len(roots) == 0 {
		return nil, false
	}
	return roots, true
}

// rootOfExplicitLinearFactorOverConstants returns the root of A*x+B where A and
// B live in the coefficient field, i.e. are independent of the integration
// variable. This is deliberately broader than matchSymbolicSimpleLinearFactor,
// which is shared by older rational-log code and only accepts rational x-slopes.
func rootOfExplicitLinearFactorOverConstants(expr ast.Expr, variable string) (ast.Expr, bool) {
	if expr == nil || variable == "" {
		return nil, false
	}
	terms := additiveTermsWithSigns(expr)
	if len(terms) == 0 {
		return nil, false
	}

	coeffTerms := make([]ast.Expr, 0, len(terms))
	constTerms := make([]ast.Expr, 0, len(terms))
	for _, term := range terms {
		if exprContainsSymbol(term, variable) {
			coeff, ok := linearVariableTermCoeffExpr(term, variable)
			if !ok || coeff == nil || exprDependsOnVariable(coeff, variable) {
				return nil, false
			}
			coeffTerms = append(coeffTerms, rewriteNeutralElements(coeff))
			continue
		}
		constTerms = append(constTerms, cloneExprAST(term))
	}
	if len(coeffTerms) == 0 {
		return nil, false
	}

	coeff := rewriteNeutralElements(joinAdditiveExprs(coeffTerms))
	if rat, ok := evalNumericRationalConstant(coeff); ok && rat != nil && rat.Sign() == 0 {
		return nil, false
	}
	coeffStr := strings.TrimSpace(formatExpr(coeff))
	if coeffStr == "" || coeffStr == "0" {
		return nil, false
	}

	constPart := rewriteNeutralElements(joinAdditiveExprs(constTerms))
	if isNumericRationalExpr(coeff, big.NewRat(1, 1)) {
		return rewriteNeutralElements(negateExprAST(constPart)), true
	}
	if isNumericRationalExpr(coeff, big.NewRat(-1, 1)) {
		return rewriteNeutralElements(constPart), true
	}
	return rewriteNeutralElements(ast.NewDiv(negateExprAST(constPart), coeff)), true
}

func linearVariableTermCoeffExpr(expr ast.Expr, variable string) (ast.Expr, bool) {
	if expr == nil || variable == "" {
		return nil, false
	}
	switch e := expr.(type) {
	case *ast.Symbol:
		if e != nil && e.Name == variable {
			return ast.NewNumberLiteral(big.NewRat(1, 1)), true
		}
	case *ast.UnaryExpr:
		if e == nil {
			return nil, false
		}
		coeff, ok := linearVariableTermCoeffExpr(e.Expr, variable)
		if !ok || coeff == nil {
			return nil, false
		}
		switch e.Op {
		case ast.UnaryPlus:
			return coeff, true
		case ast.UnaryMinus:
			return rewriteNeutralElements(ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), coeff)), true
		default:
			return nil, false
		}
	case *ast.BinaryExpr:
		if e == nil {
			return nil, false
		}
		switch e.Op {
		case ast.BinaryMul:
			var factors []ast.Expr
			collectMulFactorsSimple(e, &factors)
			coeffFactors := make([]ast.Expr, 0, len(factors))
			seenVariable := false
			for _, factor := range factors {
				if isSymbolNamed(factor, variable) {
					if seenVariable {
						return nil, false
					}
					seenVariable = true
					continue
				}
				if exprDependsOnVariable(factor, variable) {
					nestedCoeff, ok := linearVariableTermCoeffExpr(factor, variable)
					if !ok || nestedCoeff == nil || seenVariable {
						return nil, false
					}
					seenVariable = true
					coeffFactors = append(coeffFactors, nestedCoeff)
					continue
				}
				coeffFactors = append(coeffFactors, cloneExprAST(factor))
			}
			if !seenVariable {
				return nil, false
			}
			return rewriteNeutralElements(buildMulFromFactors(coeffFactors)), true
		case ast.BinaryDiv:
			if e.Right == nil || exprDependsOnVariable(e.Right, variable) {
				return nil, false
			}
			numCoeff, ok := linearVariableTermCoeffExpr(e.Left, variable)
			if !ok || numCoeff == nil {
				return nil, false
			}
			return rewriteNeutralElements(ast.NewDiv(numCoeff, cloneExprAST(e.Right))), true
		}
	}
	return nil, false
}

func isNumericRationalExpr(expr ast.Expr, want *big.Rat) bool {
	if want == nil {
		return false
	}
	got, ok := evalNumericRationalConstant(expr)
	return ok && got != nil && got.Cmp(want) == 0
}

func rootOfRationalLinearPoly(poly *PolyOverField) (ast.Expr, bool) {
	if poly == nil || poly.Degree() != 1 {
		return nil, false
	}
	a, ok := rationalFuncAsBigRat(poly.LeadingCoeff())
	if !ok || a == nil || a.Sign() == 0 {
		return nil, false
	}
	b, ok := rationalFuncAsBigRat(poly.Const)
	if !ok || b == nil {
		return nil, false
	}
	root := new(big.Rat).Quo(new(big.Rat).Neg(b), a)
	return ast.NewNumberLiteral(root), true
}

func rationalFuncAsBigRat(r *RationalFunc) (*big.Rat, bool) {
	if r == nil || r.IsZero() {
		return big.NewRat(0, 1), true
	}
	if !r.IsConstant() || r.Num == nil || r.Den == nil || r.Den.IsZero() {
		return nil, false
	}
	num := big.NewRat(0, 1)
	if r.Num.Const != nil {
		num = new(big.Rat).Set(r.Num.Const)
	}
	den := big.NewRat(1, 1)
	if r.Den.Const != nil {
		den = new(big.Rat).Set(r.Den.Const)
	}
	if den.Sign() == 0 {
		return nil, false
	}
	return new(big.Rat).Quo(num, den), true
}

func formatSimplePoleResidue(numAtRoot, denDerivAtRoot ast.Expr) (string, bool) {
	if denDerivAtRoot == nil {
		return "", false
	}
	if denRat, ok := evalNumericRationalConstant(denDerivAtRoot); ok && denRat != nil {
		if denRat.Sign() == 0 {
			return "", false
		}
		if numRat, ok := evalNumericRationalConstant(numAtRoot); ok && numRat != nil {
			return formatRational(new(big.Rat).Quo(numRat, denRat)), true
		}
		denStr := formatRational(denRat)
		numStr := strings.TrimSpace(formatExpr(numAtRoot))
		if numStr == "" {
			return "", false
		}
		if denStr == "1" {
			return numStr, true
		}
		if denStr == "-1" {
			return coeffNeg(numStr), true
		}
		return "(" + numStr + ")/(" + denStr + ")", true
	}

	numStr := strings.TrimSpace(formatExpr(numAtRoot))
	denStr := strings.TrimSpace(formatExpr(denDerivAtRoot))
	if numStr == "" || denStr == "" || denStr == "0" {
		return "", false
	}
	if numStr == "0" {
		return "0", true
	}
	if denStr == "1" {
		return numStr, true
	}
	return "(" + numStr + ")/(" + denStr + ")", true
}

func formatSimplifiedSpecialArg(expr ast.Expr) string {
	expr = rewriteNeutralElements(expr)
	if rat, ok := evalNumericRationalConstant(expr); ok && rat != nil {
		return formatRational(rat)
	}
	return cleanSymbolicTerm(formatExpr(expr))
}
