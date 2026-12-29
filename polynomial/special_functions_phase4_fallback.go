package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

func tryErfPhase4FallbackFromHyperexpResidual(integrand, variable string, builder *FieldBuilder, result *IntegrationResult, fNum, fDen *PolyOverField, trigRational string) (string, bool) {
	if result == nil || result.IsElementary {
		return "", false
	}
	if builder == nil || builder.Field == nil || builder.Field.DerivOp == nil {
		return "", false
	}
	if fNum == nil || fDen == nil || fDen.IsZero() {
		return "", false
	}

	field := builder.Field
	topExt := field.GetTopExtension()
	if topExt == nil || topExt.Type != ExtensionExp || topExt.Var == "" || topExt.Operand == nil {
		return "", false
	}
	subField := field.GetSubField()
	if subField == nil || subField.DerivOp == nil {
		return "", false
	}

	a, b, c, ok := extractNegativeQuadraticOperandCoeffs(topExt.Operand, variable, subField)
	if !ok {
		return "", false
	}
	uExpr, sqrtAExpr, constShift, ok := completeSquareForErf(a, b, c, variable)
	if !ok {
		return "", false
	}

	integrandRF, err := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen)
	if err != nil || integrandRF == nil {
		return "", false
	}

	baseRF := NewRationalZero()
	if result.RationalPartNum != nil && !result.RationalPartNum.IsZero() {
		if result.RationalPartDen == nil || result.RationalPartDen.IsZero() {
			return "", false
		}
		baseRF, err = polyOverFieldFracToRationalFuncMultivariate(result.RationalPartNum, result.RationalPartDen)
		if err != nil || baseRF == nil {
			return "", false
		}
	}

	baseDeriv := field.DerivOp.DerivRationalFunc(baseRF)
	if baseDeriv == nil {
		return "", false
	}
	residual := integrandRF.Sub(baseDeriv).Simplify()
	if IsZeroInField(residual, field) {
		return "", false
	}

	expVarRF := NewRationalFunc(NewPolyVar(topExt.Var), polyOne)
	residualCoeff := residual.Div(expVarRF).Simplify()
	if rationalFuncDependsOnVar(residualCoeff, topExt.Var) {
		return "", false
	}
	if !IsZeroInField(residual.Sub(residualCoeff.Mul(expVarRF)).Simplify(), field) {
		return "", false
	}

	coeffs, ok := extractPolynomialCoeffRatsInVar(residualCoeff, variable, subField)
	if !ok || len(coeffs) == 0 {
		return "", false
	}

	alpha := new(big.Rat).Mul(big.NewRat(-2, 1), a) // w' = alpha*x + beta
	beta := new(big.Rat).Set(b)
	qCoeffs, kCoeff, ok := solveGaussianResidualDecomposition(coeffs, alpha, beta)
	if !ok {
		return "", false
	}

	qRF := buildPolynomialRationalFuncFromRats(variable, qCoeffs)
	derivedCoeff := subField.DerivOp.DerivRationalFunc(qRF).Add(topExt.Operand.Differentiate().Mul(qRF)).Simplify()
	kCoeffRF := NewRationalConst(kCoeff)
	if !IsZeroInField(residualCoeff.Sub(derivedCoeff).Sub(kCoeffRF).Simplify(), subField) {
		return "", false
	}

	if kCoeff.Sign() == 0 {
		return "", false
	}

	qContribution := qRF.Mul(expVarRF).Simplify()
	augmentedBase := baseRF.Add(qContribution).Simplify()
	residualAfterAugmented := integrandRF.Sub(field.DerivOp.DerivRationalFunc(augmentedBase)).Simplify()
	if !IsZeroInField(residualAfterAugmented.Sub(kCoeffRF.Mul(expVarRF)).Simplify(), field) {
		return "", false
	}
	if !verifyErfSquareCompletionIdentity(topExt.Operand, variable, a, b, c, subField) {
		return "", false
	}

	erfTerm := formatErfFamilyTerm(kCoeff, constShift, sqrtAExpr, uExpr)
	if strings.TrimSpace(erfTerm) == "" {
		return "", false
	}

	baseResult := *result
	baseResult.IsElementary = true
	baseResult.RationalPartNum = convertPolyMVToPolyOverField(augmentedBase.Num, topExt.Var)
	baseResult.RationalPartDen = convertPolyMVToPolyOverField(augmentedBase.Den, topExt.Var)
	baseRaw := strings.TrimSpace(FormatIntegrationResult(&baseResult, variable))
	if baseRaw == "Non-elementary integral" {
		return "", false
	}

	terms := make([]string, 0, 2)
	if baseRaw != "" && baseRaw != "0" {
		terms = append(terms, baseRaw)
	}
	terms = append(terms, erfTerm)

	candidateRaw := joinSignedTerms(terms)
	candidate := FinalizeOutput(candidateRaw, OutputFinalizeOptions{
		Variable:                      variable,
		Builder:                       builder,
		VarSubstitutions:              result.VarSubstitutions,
		TrigArg:                       result.TrigArg,
		TrigRational:                  trigRational,
		ApplyLegacyTrigSimplification: true,
	})
	if candidate == "" || candidate == "0" || candidate == "Non-elementary integral" {
		return "", false
	}
	if containsExposedInternalVar(candidate, variable) {
		return "", false
	}

	// Best-effort parser/differentiation check. For some affine-Gaussian cases with
	// algebraic constants in the erf argument (e.g. sqrt(3)), string verification
	// can fail even when the in-field construction checks above are exact. So an inconclusive or
	// skipped record keeps the candidate (the in-field construction above is the certificate), but a
	// DECISIVE refutation does not: this used to test `ver == nil`, which never fails, and so ignored
	// the verdict entirely (Ferratica-m3xp8). The candidate is not labelled verified here.
	if advisoryCandidateRefuted(integrand, candidate, variable) {
		return "", false
	}

	return candidate, true
}

func extractPolynomialCoeffRatsInVar(r *RationalFunc, variable string, subField *DifferentialField) ([]*big.Rat, bool) {
	if r == nil {
		return nil, false
	}
	r = r.Simplify()
	if r.IsZero() {
		return []*big.Rat{big.NewRat(0, 1)}, true
	}
	if r.Den == nil || r.Num == nil {
		return nil, false
	}

	numPoly, err := polyMVToPolyOverFieldByVar(r.Num, variable)
	if err != nil || numPoly == nil {
		return nil, false
	}
	denPoly, err := polyMVToPolyOverFieldByVar(r.Den, variable)
	if err != nil || denPoly == nil {
		return nil, false
	}
	if denPoly.Degree() != 0 || denPoly.Const == nil || denPoly.Const.IsZero() {
		return nil, false
	}
	if !subField.IsInConstantField(denPoly.Const) {
		return nil, false
	}
	denConst, ok := constBigRat(denPoly.Const)
	if !ok || denConst == nil || denConst.Sign() == 0 {
		return nil, false
	}

	degree := numPoly.Degree()
	coeffs := make([]*big.Rat, degree+1)
	for i := 0; i <= degree; i++ {
		coeffRF := coeffAtPolyOverField(numPoly, i)
		if coeffRF == nil {
			coeffRF = NewRationalZero()
		}
		if !subField.IsInConstantField(coeffRF) {
			return nil, false
		}
		coeffRat, ok := constBigRat(coeffRF)
		if !ok || coeffRat == nil {
			return nil, false
		}
		coeffs[i] = new(big.Rat).Quo(coeffRat, denConst)
	}
	return coeffs, true
}

func solveGaussianResidualDecomposition(p []*big.Rat, alpha, beta *big.Rat) ([]*big.Rat, *big.Rat, bool) {
	if len(p) == 0 || alpha == nil || beta == nil || alpha.Sign() == 0 {
		return nil, nil, false
	}

	n := len(p) - 1
	for n > 0 && p[n] != nil && p[n].Sign() == 0 {
		n--
	}
	if n == 0 {
		return []*big.Rat{big.NewRat(0, 1)}, new(big.Rat).Set(p[0]), true
	}

	q := make([]*big.Rat, n)
	for i := range q {
		q[i] = big.NewRat(0, 1)
	}

	q[n-1] = new(big.Rat).Quo(new(big.Rat).Set(p[n]), alpha)
	for k := n - 1; k >= 1; k-- {
		rhs := new(big.Rat).Set(p[k])
		rhs.Sub(rhs, new(big.Rat).Mul(beta, q[k]))
		if k+1 <= n-1 {
			rhs.Sub(rhs, new(big.Rat).Mul(big.NewRat(int64(k+1), 1), q[k+1]))
		}
		q[k-1] = new(big.Rat).Quo(rhs, alpha)
	}

	kCoeff := new(big.Rat).Set(p[0])
	kCoeff.Sub(kCoeff, new(big.Rat).Mul(beta, q[0]))
	if n-1 >= 1 {
		kCoeff.Sub(kCoeff, q[1])
	}
	return q, kCoeff, true
}

func buildPolynomialRationalFuncFromRats(variable string, coeffs []*big.Rat) *RationalFunc {
	poly := NewPolyZero()
	x := NewPolyVar(variable)
	for exp, coeff := range coeffs {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		term := NewPolyConst(coeff)
		if exp > 0 {
			pow := NewPolyConst(big.NewRat(1, 1))
			for i := 0; i < exp; i++ {
				pow = pow.Mul(x)
			}
			term = term.Mul(pow)
		}
		poly = poly.Add(term)
	}
	return NewRationalFunc(poly, polyOne).Simplify()
}

func extractNegativeQuadraticOperandCoeffs(operand *RationalFunc, variable string, subField *DifferentialField) (a, b, c *big.Rat, ok bool) {
	if operand == nil || subField == nil {
		return nil, nil, nil, false
	}
	operand = operand.Simplify()
	if operand.IsZero() || operand.Den == nil || !operand.Den.IsOne() || operand.Num == nil {
		return nil, nil, nil, false
	}

	poly, err := polyMVToPolyOverFieldByVar(operand.Num, variable)
	if err != nil || poly == nil {
		return nil, nil, nil, false
	}
	if poly.Degree() != 2 {
		return nil, nil, nil, false
	}

	q2 := coeffAtPolyOverField(poly, 2)
	q1 := coeffAtPolyOverField(poly, 1)
	q0 := coeffAtPolyOverField(poly, 0)
	if q2 == nil {
		return nil, nil, nil, false
	}
	if q1 == nil {
		q1 = NewRationalZero()
	}
	if q0 == nil {
		q0 = NewRationalZero()
	}

	if !subField.IsInConstantField(q2) || !subField.IsInConstantField(q1) || !subField.IsInConstantField(q0) {
		return nil, nil, nil, false
	}

	q2Rat, ok := constBigRat(q2)
	if !ok || q2Rat == nil {
		return nil, nil, nil, false
	}
	q1Rat, ok := constBigRat(q1)
	if !ok || q1Rat == nil {
		return nil, nil, nil, false
	}
	q0Rat, ok := constBigRat(q0)
	if !ok || q0Rat == nil {
		return nil, nil, nil, false
	}

	if q2Rat.Sign() >= 0 {
		return nil, nil, nil, false
	}

	a = new(big.Rat).Neg(q2Rat)
	b = q1Rat
	c = q0Rat
	return a, b, c, a.Sign() > 0
}

func completeSquareForErf(a, b, c *big.Rat, variable string) (uExpr, sqrtAExpr string, constShift *big.Rat, ok bool) {
	if a == nil || b == nil || c == nil || a.Sign() <= 0 || variable == "" {
		return "", "", nil, false
	}

	sqrtARat, sqrtExact := sqrtRational(a)
	sqrtAExpr = ""
	if sqrtExact && sqrtARat != nil {
		sqrtAExpr = formatRatSafe(sqrtARat)
	} else {
		sqrtAExpr = fmt.Sprintf("sqrt(%s)", formatRatSafe(a))
	}

	if sqrtExact && sqrtARat != nil {
		// (2*a*x - b)/(2*sqrt(a)) = sqrt(a)*x - b/(2*sqrt(a)) has rational coefficients.
		shift := new(big.Rat).Quo(b, new(big.Rat).Mul(big.NewRat(-2, 1), sqrtARat))
		uExpr = formatRationalLinear(sqrtARat, shift, variable)
	} else {
		twoA := new(big.Rat).Mul(big.NewRat(2, 1), a)
		num := fmt.Sprintf("(%s)*%s", formatRatSafe(twoA), variable)
		if b.Sign() != 0 {
			if b.Sign() < 0 {
				num += fmt.Sprintf(" + (%s)", formatRatSafe(new(big.Rat).Neg(b)))
			} else {
				num += fmt.Sprintf(" - (%s)", formatRatSafe(b))
			}
		}
		uExpr = fmt.Sprintf("(%s)/(2*%s)", num, sqrtAExpr)
	}

	fourA := new(big.Rat).Mul(big.NewRat(4, 1), a)
	bSqOver4A := new(big.Rat).Quo(new(big.Rat).Mul(b, b), fourA)
	constShift = new(big.Rat).Add(c, bSqOver4A)
	return uExpr, sqrtAExpr, constShift, true
}

// formatRationalLinear writes slope*variable + shift, slope > 0, over the least common denominator
// d of its coefficients: x, 2*x - 1, x/2, (2*x - 1)/2. Both coefficients are in lowest terms, so the
// numerator's coefficients and d have no common factor and nothing is left to cancel.
func formatRationalLinear(slope, shift *big.Rat, variable string) string {
	gcd := new(big.Int).GCD(nil, nil, slope.Denom(), shift.Denom())
	d := new(big.Int).Mul(slope.Denom(), new(big.Int).Quo(shift.Denom(), gcd))
	scale := new(big.Rat).SetInt(d)

	num := variable
	if m := new(big.Rat).Mul(slope, scale); m.Cmp(big.NewRat(1, 1)) != 0 {
		num = m.RatString() + "*" + variable
	}
	switch n := new(big.Rat).Mul(shift, scale); n.Sign() {
	case 1:
		num += " + " + n.RatString()
	case -1:
		num += " - " + new(big.Rat).Neg(n).RatString()
	}
	if d.Cmp(big.NewInt(1)) == 0 {
		return num
	}
	if shift.Sign() != 0 {
		num = "(" + num + ")"
	}
	return num + "/" + d.String()
}

func formatErfScaleFactor(scaleRF *RationalFunc, constShift *big.Rat, sqrtAExpr string) string {
	parts := make([]string, 0, 4)
	// Standard erf convention introduces sqrt(pi)/2 in antiderivatives of exp(-u^2).
	parts = append(parts, "sqrt(pi)/2")
	if scaleRF != nil && !scaleRF.IsZero() && !scaleRF.IsOne() {
		parts = append(parts, scaleRF.String())
	}
	if constShift != nil && constShift.Sign() != 0 {
		parts = append(parts, "exp("+formatRatSafe(constShift)+")")
	}

	base := "1"
	if len(parts) > 0 {
		base = strings.Join(parts, "*")
	}
	if sqrtAExpr == "" || sqrtAExpr == "1" || sqrtAExpr == "(1)/(1)" {
		return base
	}
	return fmt.Sprintf("(%s)/(%s)", base, sqrtAExpr)
}

func formatErfFamilyTerm(kCoeff *big.Rat, constShift *big.Rat, sqrtAExpr, uExpr string) string {
	if kCoeff == nil || kCoeff.Sign() == 0 || strings.TrimSpace(uExpr) == "" {
		return ""
	}
	useErfc := kCoeff.Sign() < 0
	scaleRat := new(big.Rat).Set(kCoeff)
	if useErfc {
		scaleRat = new(big.Rat).Neg(scaleRat)
	}

	scaleRF := NewRationalConst(scaleRat)
	scale := formatErfScaleFactor(scaleRF, constShift, sqrtAExpr)
	funcName := "erf"
	if useErfc {
		funcName = "erfc"
	}
	return formatSpecialTermWithScale(funcName+"("+uExpr+")", scale)
}

func formatSpecialTermWithScale(term, scale string) string {
	term = strings.TrimSpace(term)
	scale = strings.TrimSpace(scale)
	if term == "" {
		return ""
	}
	switch scale {
	case "", "1", "(1)/(1)":
		return term
	case "-1", "(-1)/(1)":
		return "-" + term
	default:
		return fmt.Sprintf("(%s)*%s", scale, term)
	}
}

func verifyErfSquareCompletionIdentity(operand *RationalFunc, variable string, a, b, c *big.Rat, subField *DifferentialField) bool {
	if operand == nil || subField == nil || a == nil || b == nil || c == nil || a.Sign() <= 0 || variable == "" {
		return false
	}

	x := NewRationalFunc(NewPolyVar(variable), polyOne)
	minusA := NewRationalConst(new(big.Rat).Neg(new(big.Rat).Set(a)))
	bRF := NewRationalConst(new(big.Rat).Set(b))
	cRF := NewRationalConst(new(big.Rat).Set(c))

	termX2 := minusA.Mul(x).Mul(x)
	termX := bRF.Mul(x)
	reconstructed := termX2.Add(termX).Add(cRF).Simplify()
	if !IsZeroInField(operand.Sub(reconstructed).Simplify(), subField) {
		return false
	}

	twoA := new(big.Rat).Mul(big.NewRat(2, 1), a)
	fourA := new(big.Rat).Mul(big.NewRat(4, 1), a)
	num := NewRationalConst(twoA).Mul(x).Sub(NewRationalConst(new(big.Rat).Set(b))).Simplify()
	uSquared := num.Mul(num).Div(NewRationalConst(fourA)).Simplify()
	constShift := new(big.Rat).Add(new(big.Rat).Set(c), new(big.Rat).Quo(new(big.Rat).Mul(new(big.Rat).Set(b), new(big.Rat).Set(b)), fourA))
	rhs := NewRationalConst(constShift).Sub(uSquared).Simplify()

	return IsZeroInField(operand.Sub(rhs).Simplify(), subField)
}
