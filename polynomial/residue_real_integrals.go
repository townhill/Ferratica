package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"sort"
	"strings"
)

type rationalResidueIntegralData struct {
	rf       *RationalFunc
	numPoly  *PolyOverField
	denPoly  *PolyOverField
	builder  *FieldBuilder
	variable string
}

type oscillatoryResidueCarrier struct {
	kind         string
	frequencyRat *big.Rat
	rationalExpr string
}

// ResidueIntegralString evaluates supported full-line improper integrals by the
// residue theorem. Current scope:
//   - proper rational integrals over (-inf, inf) with no real-axis poles
//   - cos(a*x)R(x) and sin(a*x)R(x) with a > 0 rational and rational R(x),
//     where Jordan's lemma applies through strict properness.
func ResidueIntegralString(expr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, variable)

	if carrier, ok := detectOscillatoryResidueCarrier(parsed, variable); ok {
		return oscillatoryResidueIntegralString(carrier, variable)
	}
	return rationalResidueIntegralString(ast.Format(parsed), variable)
}

func rationalResidueIntegralString(expr, variable string) (string, error) {
	data, err := buildResidueIntegralRationalData(expr, variable)
	if err != nil {
		return "", err
	}
	if !rationalIntegralDecaysAtInfinity(data.numPoly, data.denPoly, 2) {
		return "", fmt.Errorf("residue_integral rational mode requires denominator degree at least numerator degree + 2")
	}
	poles, err := upperHalfPlanePoleExprs(data.denPoly)
	if err != nil {
		return "", err
	}
	if len(poles) == 0 {
		return "0", nil
	}
	sumResidues, err := sumSimplePoleResidues(data.numPoly.String(), data.denPoly.String(), variable, poles)
	if err != nil {
		return "", err
	}
	value := simplifyLaurentCoefficientText("(2*pi*i)*(("+sumResidues+"))", variable)
	realValue, err := simplifiedComplexComponentText(value, false, variable)
	if err != nil {
		return "", err
	}
	return simplifyLaurentCoefficientText(realValue, variable), nil
}

func oscillatoryResidueIntegralString(carrier *oscillatoryResidueCarrier, variable string) (string, error) {
	if carrier == nil || carrier.frequencyRat == nil || carrier.frequencyRat.Sign() <= 0 {
		return "", fmt.Errorf("oscillatory residue mode requires a positive rational frequency")
	}
	data, err := buildResidueIntegralRationalData(carrier.rationalExpr, variable)
	if err != nil {
		return "", err
	}
	if !rationalIntegralDecaysAtInfinity(data.numPoly, data.denPoly, 1) {
		return "", fmt.Errorf("oscillatory residue mode requires denominator degree at least numerator degree + 1")
	}
	poles, err := upperHalfPlanePoleExprs(data.denPoly)
	if err != nil {
		return "", err
	}
	if len(poles) == 0 {
		return "0", nil
	}
	freqText := carrier.frequencyRat.RatString()
	expCarrierNum := "exp(i*(" + freqText + ")*" + variable + ")*(" + data.numPoly.String() + ")"
	sumResidues, err := sumSimplePoleResidues(expCarrierNum, data.denPoly.String(), variable, poles)
	if err != nil {
		return "", err
	}
	fourierValue := simplifyLaurentCoefficientText("(2*pi*i)*(("+sumResidues+"))", variable)
	switch carrier.kind {
	case "cos":
		re, err := simplifiedComplexComponentText(fourierValue, false, variable)
		if err != nil {
			return "", err
		}
		return simplifyLaurentCoefficientText(re, variable), nil
	case "sin":
		im, err := simplifiedComplexComponentText(fourierValue, true, variable)
		if err != nil {
			return "", err
		}
		return simplifyLaurentCoefficientText(im, variable), nil
	default:
		return "", fmt.Errorf("unsupported oscillatory carrier %q", carrier.kind)
	}
}

func buildResidueIntegralRationalData(expr, variable string) (*rationalResidueIntegralData, error) {
	rf, builder, err := parseStandaloneRational(expr, variable)
	if err != nil {
		return nil, fmt.Errorf("residue_integral currently supports rational functions and supported sin/cos carriers times rational functions")
	}
	if rf == nil {
		return &rationalResidueIntegralData{
			rf:       NewRationalZero(),
			numPoly:  NewPolyOverFieldZero(),
			denPoly:  NewPolyOverFieldConst(NewRationalOne()),
			builder:  builder,
			variable: variable,
		}, nil
	}
	if !seriesBuilderHasConstantDerivation(builder) {
		return nil, fmt.Errorf("residue_integral rational mode requires constant-coefficient rational functions")
	}
	numPoly, err := PolyMVToPolyOverFieldSafe(rf.Num, variable)
	if err != nil {
		return nil, err
	}
	denPoly, err := PolyMVToPolyOverFieldSafe(rf.Den, variable)
	if err != nil {
		return nil, err
	}
	if _, err := polynomialRationalCoeffMap(numPoly); err != nil {
		return nil, fmt.Errorf("residue_integral currently requires rational coefficients")
	}
	if _, err := polynomialRationalCoeffMap(denPoly); err != nil {
		return nil, fmt.Errorf("residue_integral currently requires rational coefficients")
	}
	return &rationalResidueIntegralData{
		rf:       rf,
		numPoly:  numPoly,
		denPoly:  denPoly,
		builder:  builder,
		variable: variable,
	}, nil
}

func rationalIntegralDecaysAtInfinity(numPoly, denPoly *PolyOverField, extraGap int) bool {
	if numPoly == nil || denPoly == nil {
		return false
	}
	return denPoly.Degree() >= numPoly.Degree()+extraGap
}

func upperHalfPlanePoleExprs(denPoly *PolyOverField) ([]string, error) {
	denPoly = normalizePolyOverFieldInput(denPoly)
	if denPoly == nil || denPoly.IsZero() || polyOverFieldIsConstant(denPoly) {
		return nil, nil
	}
	factors, err := FactorUnivariateQ(denPoly)
	if err != nil {
		return nil, err
	}
	seen := make(map[string]struct{})
	multiplicity := make(map[string]int)
	poles := make([]string, 0)
	for _, factor := range factors {
		factor = normalizePolyOverFieldInput(factor)
		if factor == nil || factor.IsZero() || polyOverFieldIsConstant(factor) {
			continue
		}
		rootData := BuildExactRootExpressions(factor)
		if !rootData.Supported {
			return nil, fmt.Errorf("pole extraction requires explicit roots; unsupported factor %s (%s)", factor.String(), rootData.Reason)
		}
		for _, root := range rootData.Roots {
			rootAST, err := parseStandaloneExpr(root.Expr)
			if err != nil {
				return nil, err
			}
			value, err := evalSignRootComplex128(rootAST)
			if err != nil {
				return nil, err
			}
			if math.Abs(imag(value)) <= 1e-9*(1+cmplx.Abs(value)) {
				return nil, fmt.Errorf("residue_integral does not handle real-axis poles yet; found pole at %s", root.Expr)
			}
			if imag(value) <= 0 {
				continue
			}
			key := simplifyLaurentCoefficientText(root.Expr, "x")
			multiplicity[key]++
			if _, ok := seen[key]; ok {
				continue
			}
			seen[key] = struct{}{}
			poles = append(poles, key)
		}
	}
	for key, count := range multiplicity {
		if count > 1 {
			return nil, fmt.Errorf("residue_integral currently supports simple poles only; repeated pole detected at %s", key)
		}
	}
	sort.Strings(poles)
	return poles, nil
}

func sumSimplePoleResidues(numExpr, denExpr, variable string, poleExprs []string) (string, error) {
	denDeriv, err := DifferentiateString(denExpr, variable)
	if err != nil {
		return "", err
	}
	total := "0"
	for _, pole := range poleExprs {
		numValue, err := evaluateComplexSubstitutionText(numExpr, variable, pole)
		if err != nil {
			return "", err
		}
		denValue, err := evaluateComplexSubstitutionText(denDeriv, variable, pole)
		if err != nil {
			return "", err
		}
		residue, err := divideComplexTexts(numValue, denValue)
		if err != nil {
			return "", err
		}
		total = simplifyLaurentCoefficientText("(("+total+")+("+residue+"))", variable)
	}
	return total, nil
}

func detectOscillatoryResidueCarrier(expr ast.Expr, variable string) (*oscillatoryResidueCarrier, bool) {
	nums, dens, ok := collectMulDivFactorsForCancellation(expr, false)
	if !ok || len(nums) == 0 {
		return nil, false
	}
	for idx, factor := range nums {
		call, ok := factor.(*ast.CallExpr)
		if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
			continue
		}
		name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
		if name != "sin" && name != "cos" {
			continue
		}
		a, b, ok := affineCoeff(call.Args[0], variable)
		if !ok || a == nil || a.Sign() == 0 || b == nil || b.Sign() != 0 {
			continue
		}
		sign := 1
		freq := new(big.Rat).Set(a)
		if freq.Sign() < 0 {
			freq.Neg(freq)
			if name == "sin" {
				sign = -1
			}
		}
		rest := append([]ast.Expr{}, nums[:idx]...)
		rest = append(rest, nums[idx+1:]...)
		restExpr := buildRemainingExpr(rest, dens)
		if restExpr == nil {
			restExpr = ast.NewNumberLiteral(big.NewRat(1, 1))
		}
		rationalText := ast.Format(restExpr)
		if sign < 0 {
			rationalText = simplifyLaurentCoefficientText("-("+rationalText+")", variable)
		}
		if _, err := buildResidueIntegralRationalData(rationalText, variable); err != nil {
			continue
		}
		return &oscillatoryResidueCarrier{
			kind:         name,
			frequencyRat: freq,
			rationalExpr: rationalText,
		}, true
	}
	return nil, false
}

func evaluateComplexSubstitutionText(expr, variable, pointExpr string) (string, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	pointAST, err := parseStandaloneExpr(pointExpr)
	if err != nil {
		return "", err
	}
	substituted := substituteSymbolAST(parsed, variable, pointAST)
	cc, _, err := parseStandaloneComplexSymbolic(ast.Format(substituted))
	if err != nil {
		return "", err
	}
	return formatComplexConstExprText(cc), nil
}

func divideComplexTexts(numText, denText string) (string, error) {
	numCC, _, err := parseStandaloneComplexSymbolic(numText)
	if err != nil {
		return "", err
	}
	denCC, _, err := parseStandaloneComplexSymbolic(denText)
	if err != nil {
		return "", err
	}
	quotient, err := complexDiv(numCC, denCC)
	if err != nil {
		return "", err
	}
	return formatComplexConstExprText(quotient), nil
}

func formatComplexConstExprText(cc *complexConstExpr) string {
	if cc == nil {
		return "0"
	}
	reText := formatStandaloneComplexPart(cc.Re)
	imText := formatStandaloneComplexPart(cc.Im)
	if strings.TrimSpace(imText) == "0" {
		return reText
	}
	if strings.TrimSpace(reText) == "0" {
		switch strings.TrimSpace(imText) {
		case "1":
			return "i"
		case "-1":
			return "-i"
		default:
			return "((" + imText + ")*i)"
		}
	}
	return "((" + reText + ")+((" + imText + ")*i))"
}

func simplifiedComplexComponentText(expr string, imagPart bool, variable string) (string, error) {
	cc, _, err := parseStandaloneComplexSymbolic(expr)
	if err != nil {
		return "", err
	}
	if cc == nil {
		return "0", nil
	}
	part := cc.Re
	if imagPart {
		part = cc.Im
	}
	cleaned := collapseStandaloneRealConstantAST(simplifyKnownConstantCallsAST(rewriteNeutralElements(cloneExprAST(part))))
	cleaned = normalizeStandaloneExpr(cleaned, variable)
	return ast.Format(cleaned), nil
}
