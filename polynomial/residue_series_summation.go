package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// ResidueSumString evaluates supported meromorphic sums
//
//	sum_{n>=1} phi(n)
//
// by the classical pi*cot(pi*z) contour kernel. Current scope is even rational
// phi(z) with rational coefficients, O(z^-2) decay at infinity, no nonzero
// integer poles, and only simple nonzero poles.
func ResidueSumString(expr, variable string) (string, error) {
	return residueSeriesSummationString(expr, variable, "cot")
}

// ResidueSumAltString evaluates supported alternating meromorphic sums
//
//	sum_{n>=1} (-1)^n phi(n)
//
// by the classical pi*csc(pi*z) contour kernel. Current scope matches
// ResidueSumString.
func ResidueSumAltString(expr, variable string) (string, error) {
	return residueSeriesSummationString(expr, variable, "csc")
}

func residueSeriesSummationString(expr, variable, kernel string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	data, err := buildResidueIntegralRationalData(expr, variable)
	if err != nil {
		return "", fmt.Errorf("residue_sum currently supports even rational functions with rational coefficients")
	}
	if !rationalIntegralDecaysAtInfinity(data.numPoly, data.denPoly, 2) {
		return "", fmt.Errorf("residue_sum requires even rational phi(z) with denominator degree at least numerator degree + 2")
	}
	if !residueSeriesRationalIsEven(data.numPoly, data.denPoly) {
		return "", fmt.Errorf("residue_sum currently supports even rational phi(z)")
	}

	poles, err := residueSeriesNonintegerPoleExprs(data.denPoly, variable)
	if err != nil {
		return "", err
	}

	total := complexFromReal(zeroExprAST())

	zeroResidue, err := residueSeriesZeroResidueText(data.numPoly, data.denPoly, kernel, variable)
	if err != nil {
		return "", err
	}
	zeroCC, _, err := parseStandaloneComplexSymbolic(zeroResidue)
	if err != nil {
		return "", err
	}
	total = simplifyComplexConstExprForResidueSeries(complexAdd(total, zeroCC), variable)

	denDeriv, err := DifferentiateString(data.denPoly.String(), variable)
	if err != nil {
		return "", err
	}
	for _, pole := range poles {
		if specialTerm, handled, err := residueSeriesSpecialRealPoleTerm(kernel, data.numPoly.String(), denDeriv, variable, pole); err != nil {
			return "", err
		} else if handled {
			termCC, _, err := parseStandaloneComplexSymbolic(specialTerm)
			if err != nil {
				return "", err
			}
			total = simplifyComplexConstExprForResidueSeries(complexAdd(total, termCC), variable)
			continue
		}
		kernelCC, err := residueSeriesKernelValueAtPole(kernel, variable, pole)
		if err != nil {
			return "", err
		}
		numCC, err := evaluateComplexSubstitutionConstExpr(data.numPoly.String(), variable, pole)
		if err != nil {
			return "", err
		}
		denCC, err := evaluateComplexSubstitutionConstExpr(denDeriv, variable, pole)
		if err != nil {
			return "", err
		}
		phiResidue, err := complexDiv(numCC, denCC)
		if err != nil {
			return "", err
		}
		total = simplifyComplexConstExprForResidueSeries(complexAdd(total, complexMul(kernelCC, phiResidue)), variable)
	}

	total = simplifyComplexConstExprForResidueSeries(complexMul(total, complexFromReal(ast.NewNumberLiteral(big.NewRat(-1, 2)))), variable)
	total.Re = simplifyStandaloneRealASTForResidueSeries(total.Re, variable)
	total.Im = simplifyStandaloneRealASTForResidueSeries(total.Im, variable)
	if !isZeroStandaloneRealExpr(total.Im) {
		return "", fmt.Errorf("residue_sum produced a non-real value outside the supported even rational family")
	}
	out := ast.Format(total.Re)
	out = strings.ReplaceAll(out, "+-", "-")
	out = strings.ReplaceAll(out, "--", "+")
	out = normalizeSeriesSigns(out)
	if simplified, err := SimplifyString(out, variable); err == nil && strings.TrimSpace(simplified) != "" {
		return simplified, nil
	}
	return out, nil
}

func residueSeriesSpecialRealPoleTerm(kernel, numExpr, denDerivExpr, variable, poleExpr string) (string, bool, error) {
	rat, ok, err := residueSeriesRealRationalRoot(poleExpr)
	if err != nil || !ok {
		return "", false, err
	}
	kernelScale, handled := residueSeriesSpecialRealKernelScale(kernel, rat)
	if !handled {
		return "", false, nil
	}
	if kernelScale.Sign() == 0 {
		return "0", true, nil
	}
	numCC, err := evaluateComplexSubstitutionConstExpr(numExpr, variable, poleExpr)
	if err != nil {
		return "", false, err
	}
	denCC, err := evaluateComplexSubstitutionConstExpr(denDerivExpr, variable, poleExpr)
	if err != nil {
		return "", false, err
	}
	numRat, ok, err := residueSeriesRealRationalValue(numCC)
	if err != nil || !ok {
		return "", false, err
	}
	denRat, ok, err := residueSeriesRealRationalValue(denCC)
	if err != nil || !ok {
		return "", false, err
	}
	if denRat.Sign() == 0 {
		return "", false, fmt.Errorf("division by zero in residue_sum special real pole term")
	}
	coeff := new(big.Rat).Quo(numRat, denRat)
	coeff.Mul(coeff, kernelScale)
	return scaleStandaloneFactor("pi", coeff), true, nil
}

func residueSeriesRationalIsEven(num, den *PolyOverField) bool {
	num = normalizePolyOverFieldInput(num)
	den = normalizePolyOverFieldInput(den)
	if num == nil || den == nil {
		return false
	}
	numRef := reflectPolyOverFieldAtNegVar(num)
	denRef := reflectPolyOverFieldAtNegVar(den)
	return normalizePolyOverFieldInput(numRef.Mul(den).Sub(num.Mul(denRef))).IsZero()
}

func reflectPolyOverFieldAtNegVar(p *PolyOverField) *PolyOverField {
	p = normalizePolyOverFieldInput(p)
	if p == nil {
		return NewPolyOverFieldZero()
	}
	out := NewPolyOverFieldZero()
	if p.Const != nil && !p.Const.IsZero() {
		out = out.Add(NewPolyOverFieldConst(p.Const))
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		coeff := t.Coeff
		if t.Exp%2 != 0 {
			coeff = coeff.Neg()
		}
		out = out.Add(NewPolyOverFieldMonomial(p.Var, coeff, t.Exp))
	}
	return normalizePolyOverFieldInput(out)
}

func residueSeriesNonintegerPoleExprs(denPoly *PolyOverField, variable string) ([]string, error) {
	denPoly = normalizePolyOverFieldInput(denPoly)
	if denPoly == nil || denPoly.IsZero() || polyOverFieldIsConstant(denPoly) {
		return nil, nil
	}
	factors, err := FactorUnivariateQ(denPoly)
	if err != nil {
		return nil, err
	}
	multiplicity := make(map[string]int)
	poles := make([]string, 0)
	for _, factor := range factors {
		factor = normalizePolyOverFieldInput(factor)
		if factor == nil || factor.IsZero() || polyOverFieldIsConstant(factor) {
			continue
		}
		rootData := BuildExactRootExpressions(factor)
		if !rootData.Supported {
			return nil, fmt.Errorf("residue_sum requires explicit denominator roots; unsupported factor %s (%s)", factor.String(), rootData.Reason)
		}
		for _, root := range rootData.Roots {
			key := simplifyLaurentCoefficientText(root.Expr, variable)
			multiplicity[key]++
		}
	}
	for rootExpr, count := range multiplicity {
		class, err := classifyResidueSeriesRoot(rootExpr)
		if err != nil {
			return nil, err
		}
		if class.isInteger && !class.isZero {
			return nil, fmt.Errorf("residue_sum does not handle nonzero integer poles; found pole at %s", rootExpr)
		}
		if class.isZero {
			continue
		}
		if count > 1 {
			return nil, fmt.Errorf("residue_sum currently supports simple nonzero poles only; repeated pole detected at %s", rootExpr)
		}
		poles = append(poles, rootExpr)
	}
	sort.Strings(poles)
	return poles, nil
}

type residueSeriesRootClass struct {
	isInteger bool
	isZero    bool
}

func classifyResidueSeriesRoot(rootExpr string) (*residueSeriesRootClass, error) {
	imText, err := simplifiedComplexComponentText(rootExpr, true, "z")
	if err != nil {
		return nil, err
	}
	if strings.TrimSpace(imText) != "0" {
		return &residueSeriesRootClass{}, nil
	}
	reText, err := simplifiedComplexComponentText(rootExpr, false, "z")
	if err != nil {
		return nil, err
	}
	reAST, err := parseStandaloneExpr(reText)
	if err != nil {
		return nil, err
	}
	reRat, ok := evalNumericRat(reAST)
	if !ok || reRat == nil || !reRat.IsInt() {
		return &residueSeriesRootClass{}, nil
	}
	return &residueSeriesRootClass{
		isInteger: true,
		isZero:    reRat.Sign() == 0,
	}, nil
}

func residueSeriesZeroResidueText(num, den *PolyOverField, kernel, variable string) (string, error) {
	coeffs, err := seriesLaurentCoefficients(num, den, 0)
	if err != nil {
		return "", err
	}
	total := "0"
	for exp, coeff := range coeffs {
		if coeff == nil || coeff.IsZero() || exp > 0 {
			continue
		}
		if exp%2 != 0 {
			return "", fmt.Errorf("residue_sum requires an even Laurent expansion at 0")
		}
		order := (-exp) / 2
		kernelCoeff, err := residueSeriesKernelCoefficientText(kernel, order)
		if err != nil {
			return "", err
		}
		term := coeff.String()
		if order > 0 {
			term = multiplyText(term, kernelCoeff)
		}
		total = simplifyLaurentCoefficientText("(("+total+")+("+term+"))", variable)
	}
	return total, nil
}

func residueSeriesKernelCoefficientText(kernel string, order int) (string, error) {
	if order == 0 {
		return "1", nil
	}
	coeff, err := residueSeriesKernelCoefficientRat(kernel, order)
	if err != nil {
		return "", err
	}
	return scaleStandaloneFactor(powerExpr("pi", 2*order), coeff), nil
}

func residueSeriesKernelCoefficientRat(kernel string, order int) (*big.Rat, error) {
	if order <= 0 {
		return big.NewRat(1, 1), nil
	}
	bn, err := BernoulliNumber(2 * order)
	if err != nil {
		return nil, err
	}
	coeff := new(big.Rat).Set(bn)
	switch kernel {
	case "cot":
		scale := new(big.Int).Lsh(big.NewInt(1), uint(2*order))
		coeff.Mul(coeff, new(big.Rat).SetInt(scale))
		if order%2 != 0 {
			coeff.Neg(coeff)
		}
	case "csc":
		scaleInt := new(big.Int).Lsh(big.NewInt(1), uint(2*order-1))
		scaleInt.Sub(scaleInt, big.NewInt(1))
		scaleInt.Mul(scaleInt, big.NewInt(2))
		coeff.Mul(coeff, new(big.Rat).SetInt(scaleInt))
		if order%2 == 0 {
			coeff.Neg(coeff)
		}
	default:
		return nil, fmt.Errorf("unsupported residue-sum kernel %q", kernel)
	}
	fact := new(big.Int).MulRange(1, int64(2*order))
	coeff.Quo(coeff, new(big.Rat).SetInt(fact))
	return coeff, nil
}

func residueSeriesKernelValueAtPole(kernel, variable, poleExpr string) (*complexConstExpr, error) {
	if rat, ok, err := residueSeriesRealRationalRoot(poleExpr); err != nil {
		return nil, err
	} else if ok {
		if special, handled := residueSeriesSpecialRealKernelValue(kernel, rat); handled {
			return special, nil
		}
	}
	if imagAbs, imagSign, ok, err := residueSeriesPureImaginaryRoot(poleExpr); err != nil {
		return nil, err
	} else if ok {
		return residueSeriesPureImaginaryKernelValue(kernel, imagAbs, imagSign)
	}
	var kernelExpr string
	switch kernel {
	case "cot":
		kernelExpr = "pi*cos(pi*(" + variable + "))/sin(pi*(" + variable + "))"
	case "csc":
		kernelExpr = "pi/sin(pi*(" + variable + "))"
	default:
		return nil, fmt.Errorf("unsupported residue-sum kernel %q", kernel)
	}
	return evaluateComplexSubstitutionConstExpr(kernelExpr, variable, poleExpr)
}

func residueSeriesRealRationalRoot(rootExpr string) (*big.Rat, bool, error) {
	imText, err := simplifiedComplexComponentText(rootExpr, true, "z")
	if err != nil {
		return nil, false, err
	}
	if strings.TrimSpace(imText) != "0" {
		return nil, false, nil
	}
	reText, err := simplifiedComplexComponentText(rootExpr, false, "z")
	if err != nil {
		return nil, false, err
	}
	reAST, err := parseStandaloneExpr(reText)
	if err != nil {
		return nil, false, err
	}
	reRat, ok := evalNumericRat(reAST)
	if !ok || reRat == nil {
		return nil, false, nil
	}
	return new(big.Rat).Set(reRat), true, nil
}

func residueSeriesPureImaginaryRoot(rootExpr string) (ast.Expr, int, bool, error) {
	reText, err := simplifiedComplexComponentText(rootExpr, false, "z")
	if err != nil {
		return nil, 0, false, err
	}
	if strings.TrimSpace(reText) != "0" {
		return nil, 0, false, nil
	}
	imText, err := simplifiedComplexComponentText(rootExpr, true, "z")
	if err != nil {
		return nil, 0, false, err
	}
	if strings.TrimSpace(imText) == "0" {
		return nil, 0, false, nil
	}
	imAST, err := parseStandaloneExpr(imText)
	if err != nil {
		return nil, 0, false, err
	}
	imAST = normalizeStandaloneExpr(imAST, "z")
	sign := 1
	if stripped, neg := stripStandaloneSyntacticMinus(imAST); neg {
		sign = -1
		imAST = normalizeStandaloneExpr(stripped, "z")
	}
	return imAST, sign, true, nil
}

func residueSeriesPureImaginaryKernelValue(kernel string, imagAbs ast.Expr, imagSign int) (*complexConstExpr, error) {
	if imagAbs == nil {
		return nil, fmt.Errorf("nil pure-imaginary pole magnitude")
	}
	kernelName := ""
	switch kernel {
	case "cot":
		kernelName = "coth"
	case "csc":
		kernelName = "csch"
	default:
		return nil, fmt.Errorf("unsupported residue-sum kernel %q", kernel)
	}
	arg := ast.NewMul(ast.NewVariable("pi"), cloneExprAST(imagAbs))
	var imagPart ast.Expr = ast.NewMul(ast.NewVariable("pi"), ast.NewCall(kernelName, arg))
	if imagSign > 0 {
		imagPart = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: imagPart}
	}
	return &complexConstExpr{
		Re: zeroExprAST(),
		Im: simplifyStandaloneRealASTForResidueSeries(imagPart, "z"),
	}, nil
}

func residueSeriesSpecialRealKernelValue(kernel string, value *big.Rat) (*complexConstExpr, bool) {
	scale, ok := residueSeriesSpecialRealKernelScale(kernel, value)
	if !ok {
		return nil, false
	}
	if scale.Sign() == 0 {
		return complexFromReal(zeroExprAST()), true
	}
	return complexFromReal(scaleStandaloneRealAST(ast.NewVariable("pi"), scale.Num().Int64())), true
}

func residueSeriesSpecialRealKernelScale(kernel string, value *big.Rat) (*big.Rat, bool) {
	if value == nil {
		return nil, false
	}
	value = new(big.Rat).Set(value)
	if value.Denom().Cmp(big.NewInt(2)) != 0 {
		return nil, false
	}
	num := new(big.Int).Set(value.Num())
	if num.Bit(0) == 0 {
		return nil, false
	}
	switch kernel {
	case "cot":
		return big.NewRat(0, 1), true
	case "csc":
		mod := new(big.Int).Mod(num, big.NewInt(4)).Int64()
		sign := int64(-1)
		if mod == 1 {
			sign = 1
		}
		return big.NewRat(sign, 1), true
	default:
		return nil, false
	}
}

func scaleStandaloneRealAST(expr ast.Expr, sign int64) ast.Expr {
	if sign >= 0 {
		return cloneExprAST(expr)
	}
	return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(expr)}
}

func residueSeriesRealRationalValue(cc *complexConstExpr) (*big.Rat, bool, error) {
	cc = simplifyComplexConstExprForResidueSeries(cc, "z")
	if cc == nil {
		return big.NewRat(0, 1), true, nil
	}
	if !isZeroStandaloneRealExpr(cc.Im) {
		return nil, false, nil
	}
	reAST := simplifyStandaloneRealASTForResidueSeries(cc.Re, "z")
	reRat, ok := evalNumericRat(reAST)
	if !ok || reRat == nil {
		return nil, false, nil
	}
	return new(big.Rat).Set(reRat), true, nil
}

func evaluateComplexSubstitutionConstExpr(expr, variable, pointExpr string) (*complexConstExpr, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, err
	}
	pointAST, err := parseStandaloneExpr(pointExpr)
	if err != nil {
		return nil, err
	}
	substituted := substituteSymbolAST(parsed, variable, pointAST)
	cc, _, err := parseStandaloneComplexSymbolic(ast.Format(substituted))
	if err != nil {
		return nil, err
	}
	return simplifyComplexConstExprForResidueSeries(cc, variable), nil
}

func simplifyComplexConstExprForResidueSeries(cc *complexConstExpr, variable string) *complexConstExpr {
	if cc == nil {
		return complexFromReal(zeroExprAST())
	}
	return &complexConstExpr{
		Re: simplifyStandaloneRealASTForResidueSeries(cc.Re, variable),
		Im: simplifyStandaloneRealASTForResidueSeries(cc.Im, variable),
	}
}

func simplifyStandaloneRealASTForResidueSeries(expr ast.Expr, variable string) ast.Expr {
	if expr == nil {
		return zeroExprAST()
	}
	cleaned := cloneExprAST(expr)
	cleaned = rewriteNeutralElements(cleaned)
	cleaned = rewriteExactMulDivCancellation(cleaned)
	cleaned = normalizeStandaloneExpr(cleaned, variable)
	cleaned = simplifyKnownConstantCallsAST(cleaned)
	cleaned = rewriteNeutralElements(cleaned)
	cleaned = rewriteExactMulDivCancellation(cleaned)
	cleaned = normalizeStandaloneExpr(cleaned, variable)
	cleaned = simplifyKnownConstantCallsAST(cleaned)
	return collapseStandaloneRealConstantAST(rewriteNeutralElements(cleaned))
}
