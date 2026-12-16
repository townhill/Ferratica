package polynomial

import (
	"math/big"
	"strings"
)

func tryEiPhase3FallbackFromExpLogObstruction(integrand, variable string, builder *FieldBuilder, result *IntegrationResult, trigRational string) (string, bool) {
	if result == nil || result.IsElementary || len(result.ExpLogParts) == 0 {
		return "", false
	}
	if builder == nil || builder.Field == nil || builder.Field.DerivOp == nil {
		return "", false
	}

	terms := make([]string, 0, len(result.ExpLogParts))
	for _, elp := range result.ExpLogParts {
		term, ok := convertExpLogPartToEiTerm(elp, builder.Field)
		if !ok {
			return "", false
		}
		if strings.TrimSpace(term) != "" && term != "0" {
			terms = append(terms, term)
		}
	}
	if len(terms) == 0 {
		return "", false
	}

	baseResult := *result
	baseResult.IsElementary = true
	baseResult.ExpLogParts = nil
	baseRaw := strings.TrimSpace(FormatIntegrationResult(&baseResult, variable))
	if baseRaw == "Non-elementary integral" {
		return "", false
	}

	allTerms := make([]string, 0, len(terms)+1)
	if baseRaw != "" && baseRaw != "0" {
		allTerms = append(allTerms, baseRaw)
	}
	allTerms = append(allTerms, terms...)

	candidateRaw := joinSignedTerms(allTerms)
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

	ver := VerifyByDifferentiation(integrand, candidate, variable)
	// Advisory gate (Ferratica-m3xp8): a skipped verification still accepts; not labelled verified.
	if !ver.AcceptsUncertified() {
		return "", false
	}

	return candidate, true
}

func convertExpLogPartToEiTerm(elp ExpLogPart, field *DifferentialField) (string, bool) {
	if field == nil || field.DerivOp == nil || elp.ExpVar == "" || elp.ExpPower == 0 || elp.LogPart.IsArctan {
		return "", false
	}

	expExt := field.GetExtension(elp.ExpVar)
	if expExt == nil || expExt.Type != ExtensionExp || expExt.Operand == nil {
		return "", false
	}

	subField := field.GetSubField()
	if subField == nil || subField.DerivOp == nil {
		return "", false
	}

	coeff, arg, ok := tryExtractExplicitLogTerm(elp.LogPart)
	if !ok || coeff == nil || arg == nil || arg.IsZero() {
		return "", false
	}
	coeff = coeff.Simplify()
	arg = arg.Simplify()
	if coeff.IsZero() {
		return "", true
	}
	if rationalFuncDependsOnVar(arg, elp.ExpVar) {
		return "", false
	}

	eta, err := LambdaT(field.DerivOp, elp.ExpVar)
	if err != nil || eta == nil || eta.IsZero() {
		return "", false
	}
	nEta := NewRationalFuncFromInt(elp.ExpPower).Mul(eta).Simplify()

	dArg := subField.DerivOp.DerivRationalFunc(arg)
	if dArg == nil {
		return "", false
	}
	dArg = dArg.Simplify()
	if IsZeroInField(dArg, subField) {
		return "", false
	}

	scale := nEta.Div(dArg).Simplify()
	if !subField.IsInConstantField(scale) {
		return "", false
	}

	u := scale.Mul(arg).Simplify()
	du := subField.DerivOp.DerivRationalFunc(u)
	if du == nil {
		return "", false
	}
	du = du.Simplify()
	if !IsZeroInField(du.Sub(nEta).Simplify(), subField) {
		return "", false
	}
	if rationalFuncDependsOnVar(u, elp.ExpVar) {
		return "", false
	}

	nv := NewRationalFuncFromInt(elp.ExpPower).Mul(expExt.Operand).Simplify()
	constExp := nv.Sub(u).Simplify()
	dConst := subField.DerivOp.DerivRationalFunc(constExp)
	if dConst == nil {
		return "", false
	}
	dConst = dConst.Simplify()
	if !IsZeroInField(dConst, subField) {
		return "", false
	}

	scaleStr := formatEiScaleFactor(coeff, constExp, subField)
	uStr := strings.TrimSpace(u.String())
	if uStr == "" {
		return "", false
	}
	return formatEiTerm(scaleStr, uStr), true
}

func formatEiTerm(scale, argument string) string {
	argument = strings.TrimSpace(argument)
	if argument == "" {
		return ""
	}
	ei := "Ei(" + argument + ")"
	switch strings.TrimSpace(scale) {
	case "", "1", "(1)/(1)":
		return ei
	case "-1", "(-1)/(1)":
		return "-" + ei
	default:
		return "(" + scale + ")*" + ei
	}
}

func formatEiScaleFactor(coeff, constExp *RationalFunc, field *DifferentialField) string {
	coeff = coeff.Simplify()
	one := NewRationalOne()
	minusOne := NewRationalConst(big.NewRat(-1, 1))

	coeffIsOne := IsZeroInField(coeff.Sub(one).Simplify(), field)
	coeffIsMinusOne := IsZeroInField(coeff.Sub(minusOne).Simplify(), field)
	constIsZero := constExp == nil || IsZeroInField(constExp, field)

	if constIsZero {
		switch {
		case coeffIsOne:
			return "1"
		case coeffIsMinusOne:
			return "-1"
		default:
			return coeff.String()
		}
	}

	expFactor := "exp(" + constExp.String() + ")"
	switch {
	case coeffIsOne:
		return expFactor
	case coeffIsMinusOne:
		return "-" + expFactor
	default:
		coeffStr := coeff.String()
		if needsParens(coeffStr) {
			coeffStr = "(" + coeffStr + ")"
		}
		return coeffStr + "*" + expFactor
	}
}
