package polynomial

import (
	"ferratica/ast"
	"errors"
	"fmt"
	"math/big"
	"strings"
)

const (
	dsolveConst    = "C1"
	dsolveConstTwo = "C2"
	dsolveAuxVar   = "_v"
	dsolveConvVar  = "_tau"
)

// DSolveString classifies and solves supported symbolic ODE families.
func DSolveString(odeExpr, depVarRaw, variable string, extras ...string) (string, error) {
	if len(extras) > 0 {
		return "", fmt.Errorf("usage: dsolve(ode, y, x)")
	}
	classification, solution, err := dsolveInternal(odeExpr, depVarRaw, variable, false)
	if err != nil {
		return "", err
	}
	if class := dsolveReportFields(classification)["type"]; class == "unsupported" || class == "first_order_nonlinear_unclassified" {
		if residual, depName, err := dsolveResidual(odeExpr, depVarRaw, normalizeStandaloneVariable(variable, "x")); err == nil {
			if report := dsolveNonlinearReport(residual, depName, normalizeStandaloneVariable(variable, "x")); report != "" {
				return report, nil
			}
		}
	}
	if solution != "" {
		return solution, nil
	}
	return classification, nil
}

// ODEClassifyString returns classification data without suppressing unsupported
// families. It intentionally does not invent a solution for unrecognized ODEs.
func ODEClassifyString(odeExpr, depVarRaw, variable string) (string, error) {
	out, _, err := dsolveInternal(odeExpr, depVarRaw, variable, true)
	return out, err
}

// dsolveReservedConstantIn reports the first symbol of expr whose name is one the solver gives
// to an arbitrary constant (C1, C2, ...).
func dsolveReservedConstantIn(expr ast.Expr) (string, bool) {
	symbols, _, err := ExprSymbolsString(ast.Format(expr))
	if err != nil {
		return "", false
	}
	for _, s := range symbols {
		if dsolveConstantName.MatchString(s) {
			return s, true
		}
	}
	return "", false
}

type dsolveContext struct {
	DepName  string
	Variable string
	Residual ast.Expr
}

func dsolveInternal(odeExpr, depVarRaw, variable string, classifyOnly bool) (string, string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	depName, err := parseDependentFunctionName(depVarRaw, variable)
	if err != nil {
		return "", "", err
	}
	residual, err := dsolveReadEquation(odeExpr, []string{depName}, variable)
	var elsewhere dsolveElsewhereError
	if errors.As(err, &elsewhere) {
		return dsolveUnsupportedReport(elsewhere.Error()), "", nil
	}
	if err != nil {
		return "", "", err
	}
	// A general solution names its arbitrary constants C1, C2, ... . An equation that already
	// uses such a name would have its own symbol merged with the constant (y' = C1 came out as
	// y = (x + 1)*C1), so it is declined here, for every caller that solves.
	if !classifyOnly {
		if name, ok := dsolveReservedConstantIn(residual); ok {
			return "", "", fmt.Errorf("the equation uses the name %s, which the solution needs for an arbitrary constant", name)
		}
	}
	ctx := dsolveContext{
		DepName:  depName,
		Variable: variable,
		Residual: residual,
	}

	if out, ok := dsolveTryLinear(ctx, classifyOnly); ok {
		return out, out, nil
	}
	if out, ok := dsolveTryFirstOrderNonlinear(ctx, classifyOnly); ok {
		return out, out, nil
	}

	return dsolveUnsupportedReport("no implemented symbolic ODE family matched this equation"), "", nil
}

func dsolveUnsupportedReport(reason string) string {
	return formatBlumFields(
		"type = unsupported",
		"order = unknown",
		"linear = unknown",
		"solution = unsupported",
		"reason = "+reason,
	)
}

func dsolveTryLinear(ctx dsolveContext, classifyOnly bool) (string, bool) {
	part, err := dsolveDecomposeLinearODEExpr(ctx.Residual, ctx.DepName, ctx.Variable)
	if err != nil {
		return "", false
	}
	order := dsolveLinearOrder(part)
	if order == 0 {
		return formatBlumFields(
			"type = algebraic_or_zero_order",
			"order = 0",
			"linear = true",
			"solution = unsupported",
			"reason = no derivative of "+ctx.DepName+" appears",
		), true
	}

	if order == 1 {
		if out, ok := dsolveSolveFirstOrderLinear(ctx, part, classifyOnly); ok {
			return out, true
		}
	}

	if dsolveLinearCoefficientsAreConstant(part, ctx.Variable) {
		if out, ok := dsolveSolveConstantCoefficientLinear(ctx, part, order, classifyOnly); ok {
			return out, true
		}
	}

	if order >= 2 {
		if out, ok := dsolveSolveEulerCauchy(ctx, part, order, classifyOnly); ok {
			return out, true
		}
	}

	if order == 2 {
		if out, ok := dsolveTrySpecialSecondOrder(ctx, part, classifyOnly); ok {
			return out, true
		}
		if out, ok := dsolveSolveBessel(ctx, part, classifyOnly); ok {
			return out, true
		}
		out, known, reason, ok := dsolveSolvePolynomial(ctx, part, classifyOnly)
		if ok {
			return out, true
		}
		if out, ok := dsolveSolveGaussAtLowC(ctx, part, classifyOnly); ok {
			return out, true
		}
		out, found, why, ok := dsolveSolveLiouvillian(ctx, part, classifyOnly)
		if ok {
			return out, true
		}
		if known == "" {
			known, reason = found, why
		}
		if out, ok := dsolveSolveConfluent(ctx, part, classifyOnly); ok {
			return out, true
		}
		a2 := dsolveComponentCoeffText(part, 2, ctx.Variable)
		a1 := dsolveComponentCoeffText(part, 1, ctx.Variable)
		a0 := dsolveComponentCoeffText(part, 0, ctx.Variable)
		free := dsolveFreeText(part, ctx.Variable)
		seriesCommand := dsolveSeriesCommand(part, ctx.DepName, ctx.Variable)
		homogeneousSeriesCommand := dsolveHomogeneousSeriesCommand(part, ctx.DepName, ctx.Variable)
		fields := []string{
			"type = second_order_linear_variable_coefficients",
			"order = 2",
			"linear = true",
			"a2 = " + a2,
			"a1 = " + a1,
			"a0 = " + a0,
			"forcing = " + dsolveNegText(free, ctx.Variable),
			"solution = unsupported_by_dsolve",
			"fallback = ode_series can compute local series for supported second-order linear equations; inhomogeneous ordinary-point forcing is supported",
			"suggested_series_command = " + seriesCommand,
			"suggested_homogeneous_series_command = " + homogeneousSeriesCommand,
		}
		if known != "" {
			fields = append(fields, "known_solution = "+known, "reason = "+reason)
		}
		return formatBlumFields(fields...), true
	}

	return formatBlumFields(
		"type = linear_variable_coefficients",
		"order = "+fmt.Sprint(order),
		"linear = true",
		"solution = unsupported",
		"reason = variable-coefficient symbolic closed-form solver is not implemented for this order",
	), true
}

func dsolveSolveFirstOrderLinear(ctx dsolveContext, part dsolveLinearComponent, classifyOnly bool) (string, bool) {
	a1 := dsolveComponentCoeffText(part, 1, ctx.Variable)
	if symbolicIsZero(a1) {
		return "", false
	}
	a0 := dsolveComponentCoeffText(part, 0, ctx.Variable)
	free := dsolveFreeText(part, ctx.Variable)
	P, err := symbolicDiv(a0, a1)
	if err != nil {
		return "", false
	}
	Q, err := symbolicDiv(dsolveNegText(free, ctx.Variable), a1)
	if err != nil {
		return "", false
	}
	P = dsolveClean(P, ctx.Variable)
	Q = dsolveClean(Q, ctx.Variable)
	fields := []string{
		"type = first_order_linear",
		"order = 1",
		"linear = true",
		"normal_form = " + ctx.DepName + "' + (" + P + ")*" + ctx.DepName + " = " + Q,
	}
	if classifyOnly {
		fields = append(fields, "solution = not_requested")
		return formatBlumFields(fields...), true
	}
	intP, err := dsolveIntegrate(P, ctx.Variable)
	if err != nil {
		fields = append(fields, "solution = unsupported", "reason = integrating factor integral failed: "+err.Error())
		return formatBlumFields(fields...), true
	}
	intP = dsolveStripConstant(intP, ctx.Variable)
	mu := "1"
	if !symbolicIsZero(intP) {
		mu = "exp(" + intP + ")"
	}
	muQ, err := symbolicMul(mu, Q)
	if err != nil {
		return "", false
	}
	particularIntegral, err := dsolveIntegrate(muQ, ctx.Variable)
	if err != nil {
		fields = append(fields,
			"integrating_factor = "+mu,
			"solution = ("+dsolveConst+" + int(("+mu+")*("+Q+"), "+ctx.Variable+"))/("+mu+")",
			"status = formal_integral_particular_solution",
		)
		return formatBlumFields(fields...), true
	}
	particularIntegral = dsolveStripConstant(particularIntegral, ctx.Variable)
	solutionExpr := "(" + particularIntegral + " + " + dsolveConst + ")/(" + mu + ")"
	solution := dsolveClean(solutionExpr, ctx.Variable)
	fields = append(fields,
		"integrating_factor = "+mu,
		"general_solution = "+ctx.DepName+" = "+solution,
		"certificate = integrating factor mu = exp(int(P dx))",
	)
	return formatBlumFields(fields...), true
}

func dsolveTryFirstOrderNonlinear(ctx dsolveContext, classifyOnly bool) (string, bool) {
	first, err := dsolveDecomposeFirstDerivative(ctx.Residual, ctx.DepName, ctx.Variable)
	if err != nil {
		return "", false
	}
	if symbolicIsZero(first.Coeff) {
		return "", false
	}
	if dsolveHigherDerivative(ctx.Residual, ctx.DepName, ctx.Variable) {
		return "", false
	}
	M := dsolveReplaceDependentCallString(first.Free, ctx.DepName, ctx.Variable)
	N := dsolveReplaceDependentCallString(first.Coeff, ctx.DepName, ctx.Variable)

	if out, ok := dsolveTryExact(ctx, M, N, classifyOnly); ok {
		return out, true
	}
	if out, ok := dsolveTryBernoulli(ctx, M, N, classifyOnly); ok {
		return out, true
	}
	if out, ok := dsolveTrySeparable(ctx, M, N, classifyOnly); ok {
		return out, true
	}
	if out, ok := dsolveTryHomogeneousFirstOrder(ctx, M, N, classifyOnly); ok {
		return out, true
	}
	return formatBlumFields(
		"type = first_order_nonlinear_unclassified",
		"order = 1",
		"linear = false",
		"M = "+M,
		"N = "+N,
		"normal_form = "+ctx.DepName+"' = "+dsolveDerivativeRatio(M, N, ctx.Variable),
		"solution = unsupported",
	), true
}

// dsolveHigherDerivative reports a derivative of the second order or more.
func dsolveHigherDerivative(e ast.Expr, depName, variable string) bool {
	found := false
	mapExprAST(e, func(n ast.Expr) ast.Expr {
		if base, order, ok := matchDiffCall(n, variable); ok && order >= 2 && isDependentAtom(base, depName, variable) {
			found = true
		}
		return n
	})
	return found
}

func dsolveTryExact(ctx dsolveContext, M, N string, classifyOnly bool) (string, bool) {
	dMdy, err := plainDerivativeString(M, ctx.DepName)
	if err != nil {
		return "", false
	}
	dNdx, err := plainDerivativeString(N, ctx.Variable)
	if err != nil {
		return "", false
	}
	diff, err := symbolicSub(dMdy, dNdx)
	if err != nil || !symbolicIsZero(diff) {
		return "", false
	}
	fields := []string{
		"type = exact_first_order",
		"order = 1",
		"linear = false",
		"M = " + M,
		"N = " + N,
		"exactness = dM/d" + ctx.DepName + " - dN/d" + ctx.Variable + " = 0",
	}
	if classifyOnly {
		fields = append(fields, "solution = not_requested")
		return formatBlumFields(fields...), true
	}
	F0, err := dsolveIntegrate(M, ctx.Variable)
	if err != nil {
		fields = append(fields, "implicit_solution = unsupported", "reason = failed to integrate M with respect to "+ctx.Variable+": "+err.Error())
		return formatBlumFields(fields...), true
	}
	F0 = dsolveStripConstant(F0, ctx.Variable)
	dF0dy, err := plainDerivativeString(F0, ctx.DepName)
	if err != nil {
		return "", false
	}
	gyPrime, err := symbolicSub(N, dF0dy)
	if err != nil {
		return "", false
	}
	gyPrime = dsolveClean(gyPrime, ctx.Variable)
	gy := "0"
	if !symbolicIsZero(gyPrime) {
		gy, err = dsolveIntegrate(gyPrime, ctx.DepName)
		if err != nil {
			fields = append(fields, "implicit_solution = "+F0+" + int("+gyPrime+", "+ctx.DepName+") = "+dsolveConst)
			return formatBlumFields(fields...), true
		}
		gy = dsolveStripConstant(gy, ctx.DepName)
	}
	potential, err := symbolicAdd(F0, gy)
	if err != nil {
		return "", false
	}
	fields = append(fields,
		"potential = "+potential,
		"implicit_solution = "+potential+" = "+dsolveConst,
		"certificate = dF = M d"+ctx.Variable+" + N d"+ctx.DepName,
	)
	return formatBlumFields(fields...), true
}

func dsolveTrySeparable(ctx dsolveContext, M, N string, classifyOnly bool) (string, bool) {
	rhs := dsolveDerivativeRatio(M, N, ctx.Variable)
	parsed, err := parseStandaloneExpr(rhs)
	if err != nil {
		return "", false
	}
	parsed = normalizeStandaloneExpr(parsed, ctx.Variable)
	gx, hy, ok := dsolveSplitSeparable(parsed, ctx.Variable, ctx.DepName)
	if !ok {
		return "", false
	}
	fields := []string{
		"type = separable_first_order",
		"order = 1",
		"linear = false",
		"normal_form = " + ctx.DepName + "' = (" + gx + ")*(" + hy + ")",
	}
	if classifyOnly {
		fields = append(fields, "solution = not_requested")
		return formatBlumFields(fields...), true
	}
	leftIntegrand, err := symbolicDiv("1", hy)
	if err != nil {
		return "", false
	}
	left, leftErr := dsolveIntegrate(leftIntegrand, ctx.DepName)
	right, rightErr := dsolveIntegrate(gx, ctx.Variable)
	if leftErr != nil || rightErr != nil {
		fields = append(fields, "implicit_solution = int(1/("+hy+"), "+ctx.DepName+") = int("+gx+", "+ctx.Variable+") + "+dsolveConst)
		return formatBlumFields(fields...), true
	}
	left = dsolveStripConstant(left, ctx.DepName)
	right = dsolveStripConstant(right, ctx.Variable)
	fields = append(fields,
		"implicit_solution = "+left+" = "+right+" + "+dsolveConst,
		"certificate = variables separated as d"+ctx.DepName+"/("+hy+") = ("+gx+") d"+ctx.Variable,
	)
	return formatBlumFields(fields...), true
}

func dsolveTryBernoulli(ctx dsolveContext, M, N string, classifyOnly bool) (string, bool) {
	// The equation is M + N*y' = 0. Kreyszig Sec. 1.5 (9) is y' + p*y = g*y^a, so M is divided
	// by N, which must not involve y; the solution then holds where N != 0.
	if !symbolicIsOne(N) {
		parsedN, err := parseStandaloneExpr(N)
		if err != nil || containsSymbolName(parsedN, ctx.DepName) {
			return "", false
		}
	}
	parsedM, err := parseStandaloneExpr(M)
	if err != nil {
		return "", false
	}
	terms := dsolveDistributedTerms(parsedM, ctx.DepName)
	var linearCoeff string
	var nonlinearCoeff string
	var nText string
	for _, term := range terms {
		coeff, ok := dsolveMatchCoeffTimesYPower(term, ctx.DepName, ctx.Variable)
		if !ok {
			return "", false
		}
		switch coeff.Power {
		case "1":
			if linearCoeff != "" {
				return "", false
			}
			linearCoeff = coeff.Coeff
		default:
			if nonlinearCoeff != "" {
				return "", false
			}
			nonlinearCoeff = coeff.Coeff
			nText = coeff.Power
		}
	}
	if linearCoeff == "" || nonlinearCoeff == "" {
		return "", false
	}
	if !symbolicIsOne(N) {
		linearCoeff = "(" + linearCoeff + ")/(" + N + ")"
		nonlinearCoeff = "(" + nonlinearCoeff + ")/(" + N + ")"
	}
	nRat, ok := dsolveParseRat(nText)
	if !ok || nRat.Cmp(big.NewRat(0, 1)) == 0 || nRat.Cmp(big.NewRat(1, 1)) == 0 {
		return "", false
	}
	P := dsolveClean(linearCoeff, ctx.Variable)
	Q := dsolveNegText(nonlinearCoeff, ctx.Variable)
	oneMinusN := new(big.Rat).Sub(big.NewRat(1, 1), nRat)
	factorText := formatRat(oneMinusN)
	vP, err := symbolicMul(factorText, P)
	if err != nil {
		return "", false
	}
	vQ, err := symbolicMul(factorText, Q)
	if err != nil {
		return "", false
	}
	fields := []string{
		"type = bernoulli_first_order",
		"order = 1",
		"linear = false",
		"n = " + nText,
		"substitution = v = " + ctx.DepName + "^(1-n)",
		"linearized = v' + (" + vP + ")*v = " + vQ,
	}
	if !symbolicIsOne(N) {
		fields = append(fields, "valid_where = "+N+" != 0")
	}
	if nRat.Sign() > 0 {
		// Dividing by y^n loses y = 0, which solves the equation when n > 0 and belongs to
		// the family for no value of the constant.
		fields = append(fields, "singular_solution = "+ctx.DepName+" = 0")
	}
	if classifyOnly {
		fields = append(fields, "solution = not_requested")
		return formatBlumFields(fields...), true
	}
	vSol, err := dsolveSolveLinearNormalFormForUnknown(vP, vQ, ctx.Variable, "v")
	if err != nil {
		fields = append(fields, "solution = unsupported", "reason = linearized Bernoulli solve failed: "+err.Error())
		return formatBlumFields(fields...), true
	}
	expRat := new(big.Rat).Inv(oneMinusN)
	fields = append(fields,
		"v_solution = "+vSol,
		"general_solution = "+ctx.DepName+" = ("+vSol+")^("+formatRat(expRat)+")",
	)
	return formatBlumFields(fields...), true
}

func dsolveTryHomogeneousFirstOrder(ctx dsolveContext, M, N string, classifyOnly bool) (string, bool) {
	rhs := dsolveDerivativeRatio(M, N, ctx.Variable)
	v := dsolveFreshSymbol(rhs, dsolveAuxVar)
	repl := ctx.Variable + "*" + v
	rhsV, err := dsolveSubstituteSymbolString(rhs, ctx.DepName, repl, ctx.Variable)
	if err != nil {
		return "", false
	}
	if strings.Contains(rhsV, ctx.Variable) {
		parsed, perr := parseStandaloneExpr(rhsV)
		if perr != nil || containsVariable(parsed, ctx.Variable) {
			return "", false
		}
	}
	denom, err := symbolicSub(rhsV, v)
	if err != nil || symbolicIsZero(denom) {
		return "", false
	}
	fields := []string{
		"type = homogeneous_first_order",
		"order = 1",
		"linear = false",
		"substitution = " + ctx.DepName + " = " + ctx.Variable + "*" + v,
		"separated = d" + v + "/(" + denom + ") = d" + ctx.Variable + "/" + ctx.Variable,
	}
	if classifyOnly {
		fields = append(fields, "solution = not_requested")
		return formatBlumFields(fields...), true
	}
	leftIntegrand, err := symbolicDiv("1", denom)
	if err != nil {
		return "", false
	}
	left, leftErr := dsolveIntegrate(leftIntegrand, v)
	right, rightErr := dsolveIntegrate("1/"+ctx.Variable, ctx.Variable)
	if leftErr != nil || rightErr != nil {
		fields = append(fields, "implicit_solution = int(1/("+denom+"), "+v+") = log("+ctx.Variable+") + "+dsolveConst+" with "+v+" = "+ctx.DepName+"/"+ctx.Variable)
		return formatBlumFields(fields...), true
	}
	left = dsolveStripConstant(left, v)
	right = dsolveStripConstant(right, ctx.Variable)
	if strings.TrimSpace(left) == v {
		explicit, err := symbolicMul(ctx.Variable, "("+right+" + "+dsolveConst+")")
		if err == nil {
			fields = append(fields, "general_solution = "+ctx.DepName+" = "+explicit)
			return formatBlumFields(fields...), true
		}
	}
	leftY, err := dsolveSubstituteSymbolString(left, v, "("+ctx.DepName+"/"+ctx.Variable+")", ctx.Variable)
	if err != nil {
		leftY = strings.ReplaceAll(left, v, "("+ctx.DepName+"/"+ctx.Variable+")")
	}
	fields = append(fields, "implicit_solution = "+leftY+" = "+right+" + "+dsolveConst)
	return formatBlumFields(fields...), true
}

// dsolveSolveConstantCoefficientLinear solves a linear equation with constant coefficients of any
// order. dsolve_linear_cc.go has the mathematics and its sources.
//
// Orders 1 and 2 with rational coefficients keep the basis texts they always had. A coefficient
// with a parameter is accepted from order 3 on, and only when the roots are a common shift of
// constant roots; order 2 with parameters is left to the second-order routes that follow.
func dsolveSolveConstantCoefficientLinear(ctx dsolveContext, part dsolveLinearComponent, order int, classifyOnly bool) (string, bool) {
	head := []string{
		"type = constant_coefficient_linear",
		"order = " + fmt.Sprint(order),
		"linear = true",
	}
	coeffs := make([]*big.Rat, order+1)
	rational := true
	for i := 0; i <= order; i++ {
		r, ok := dsolveCoeffRat(part, i, ctx.Variable)
		if !ok {
			rational = false
			break
		}
		coeffs[i] = r
	}
	shift := ""
	if !rational {
		if order <= 2 {
			return "", false
		}
		lead, ok := dsolveCoeffRat(part, order, ctx.Variable)
		if !ok || lead.Sign() == 0 {
			return formatBlumFields(append(head, "solution = unsupported",
				"reason = the leading coefficient "+dsolveComponentCoeffText(part, order, ctx.Variable)+
					" contains a parameter: where it vanishes the order of the equation drops, so no single solution formula holds")...), true
		}
		texts := make([]string, order+1)
		for i := range texts {
			texts[i] = dsolveComponentCoeffText(part, i, ctx.Variable)
		}
		var reason string
		if coeffs, shift, reason = dsolveCCShiftedCoefficients(texts, ctx.Variable); coeffs == nil {
			return formatBlumFields(append(head, "solution = unsupported", "reason = "+reason)...), true
		}
	}
	forcing := dsolveNegText(dsolveFreeText(part, ctx.Variable), ctx.Variable)
	// The forcing function as it was written. The text above went through the simplifier, which
	// turns cos(t) into a quotient in tan(t/2): correct, but no longer recognisable as a sum of
	// exponentials, sines and cosines.
	written := ast.Format(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: odeExprOrZero(part.free)})
	characteristic := dsolveCharacteristicText(coeffs, ctx.Variable)
	if shift != "" {
		characteristic = "Q(r - (" + shift + ")) with Q(" + ctx.Variable + ") = " + characteristic
	}
	fields := append(head, "characteristic = "+characteristic, "forcing = "+forcing)
	if classifyOnly {
		fields = append(fields, "solution = not_requested")
		return formatBlumFields(fields...), true
	}
	var basis []string
	var roots []dsCCRoot
	var err error
	legacy := order <= 2 && shift == ""
	if legacy {
		basis, err = dsolveConstantCoeffBasis(coeffs, ctx.Variable)
	} else if roots, err = dsolveCCRoots(coeffs); err == nil {
		basis = dsolveCCBasisTexts(roots, shift, ctx.Variable)
	}
	if err != nil {
		fields = append(fields, "solution = unsupported", "reason = "+err.Error())
		return formatBlumFields(fields...), true
	}
	hom := dsolveCCLinearCombination(basis)
	if legacy {
		hom = dsolveLinearCombinationBasis(basis)
	}
	fields = append(fields, "homogeneous_basis = "+formatStringList(basis), "homogeneous_solution = "+hom)
	if symbolicIsZero(forcing) {
		fields = append(fields, "general_solution = "+ctx.DepName+" = "+hom)
		return formatBlumFields(fields...), true
	}
	if shift != "" {
		fields = append(fields,
			"particular_solution = unsupported",
			"general_solution = "+ctx.DepName+" = "+hom+" + y_p",
			"reason = a particular solution is not computed when the coefficients contain parameters",
		)
		return formatBlumFields(fields...), true
	}
	// Orders one and two had a closed-form rule for a few forcing functions before the general
	// method existed (a polynomial, one exponential off resonance). Its answers are kept as they
	// were, so that those results do not change.
	settled := legacy && dsolveExponentialForcingParticular(coeffs, forcing, ctx.Variable) != ""
	// Otherwise undetermined coefficients first: exact, certified in the exponential-polynomial
	// ring, and printed term by term.
	if particular, ok := dsolveUCParticular(coeffs, written, ctx.Variable); ok && !settled {
		fields = append(fields,
			"particular_solution = "+particular,
			"particular_method = undetermined_coefficients",
			"general_solution = "+ctx.DepName+" = "+dsolveJoinSum(dsolveCCLinearCombination(basis), particular),
		)
		return formatBlumFields(fields...), true
	}
	if !legacy {
		particular, ok := dsolveVoPParticular(coeffs, roots, written, ctx.Variable)
		if !ok {
			fields = append(fields,
				"particular_solution = unsupported",
				"general_solution = "+ctx.DepName+" = "+hom+" + y_p",
				"reason = the forcing function is not a sum of polynomials times exponentials, sines and cosines, and variation of parameters did not produce a verified closed form",
			)
			return formatBlumFields(fields...), true
		}
		fields = append(fields,
			"particular_solution = "+particular,
			"particular_method = variation_of_parameters",
			"general_solution = "+ctx.DepName+" = "+dsolveJoinSum(hom, particular),
		)
		return formatBlumFields(fields...), true
	}
	// Order two, forcing outside the exponential polynomials: the Green's function of the
	// printed basis, on the forcing as written, then as the simplifier wrote it. When neither
	// gives a closed form, variation of parameters on the roots themselves is tried.
	closed := func(particular string) bool { return particular != "" && !strings.Contains(particular, "int(") }
	particular, viaGreen := dsolveParticularConstantCoefficient(order, coeffs, basis, written, ctx.Variable)
	if settled {
		particular, viaGreen = dsolveParticularConstantCoefficient(order, coeffs, basis, forcing, ctx.Variable)
	}
	if !closed(particular) {
		if again, green := dsolveParticularConstantCoefficient(order, coeffs, basis, forcing, ctx.Variable); closed(again) || particular == "" {
			particular, viaGreen = again, green
		}
	}
	// When neither is closed, or the closed form is the difference F(x) - F(0) of an
	// antiderivative that is not real at 0 (it then carries log(-1)), variation of parameters on
	// the roots themselves is used: its integrands are put in a normal form first
	// (dsolveNormalizeProduct), which gives logarithms that are real on the real line.
	if (!closed(particular) || strings.Contains(particular, "log(-1)")) && order == 2 && !settled {
		if roots, err := dsolveCCRoots(coeffs); err == nil {
			if byVoP, ok := dsolveVoPParticular(coeffs, roots, written, ctx.Variable); ok {
				fields = append(fields,
					"particular_solution = "+byVoP,
					"particular_method = variation_of_parameters",
					"general_solution = "+ctx.DepName+" = "+dsolveJoinSum(dsolveCCLinearCombination(basis), byVoP),
				)
				return formatBlumFields(fields...), true
			}
		}
	}
	if particular == "" {
		fields = append(fields,
			"particular_solution = unsupported",
			"general_solution = "+ctx.DepName+" = "+hom+" + y_p",
			"variation_of_parameters = supported basis found, but forcing integral was not evaluated by the current exact integrator",
		)
		return formatBlumFields(fields...), true
	}
	general := dsolveClean("("+hom+")+("+particular+")", ctx.Variable)
	if viaGreen && dsolveMentionsTrig(hom, particular) {
		// The package simplifier canonicalizes sin/cos into tan(x/2)-type towers, which
		// would bury C1*cos(x) + C2*sin(x) in a rational function of tan. The sum of
		// the two printed parts is already exact, so print it as is.
		general = "(" + hom + ")+(" + particular + ")"
	}
	fields = append(fields,
		"particular_solution = "+particular,
		"general_solution = "+ctx.DepName+" = "+general,
	)
	return formatBlumFields(fields...), true
}

// dsolveJoinSum is a + b for two sums printed with " + " and " - ", without "+ -".
func dsolveJoinSum(a, b string) string {
	if strings.HasPrefix(b, "-") {
		return a + " - " + strings.TrimPrefix(b, "-")
	}
	return a + " + " + b
}

// dsolveMentionsTrig reports whether any text names a circular function call.
func dsolveMentionsTrig(texts ...string) bool {
	for _, text := range texts {
		for _, name := range []string{"sin(", "cos(", "tan("} {
			if strings.Contains(text, name) {
				return true
			}
		}
	}
	return false
}

// dsolveParticularConstantCoefficient returns a particular solution of the
// constant-coefficient equation a2*D^2(y) + a1*D(y) + a0*y = forcing, or "" when none
// is available.
//
// Non-resonant exponential forcing has a closed form. Everything else goes
// through the causal Green's function
//
//	g(s) = (y1(0)*y2(s) - y2(0)*y1(s)) / (a2*W(0)),    W(0) = y1(0)*D(y2)(0) - D(y1)(0)*y2(0),
//
// of the fundamental pair {y1, y2}: g(0) = 0 and D(g)(0) = 1/a2, so
// y_p(x) = int_0^x g(x - tau) f(tau) dtau solves L[y_p] = f with
// y_p(0) = D(y_p)(0) = 0. The result is the evaluated y_p when exact
// variation of parameters yields a closed form that survives an exact
// L[y_p] - f = 0 check, otherwise the formal convolution with the correct
// kernel. It never guesses a kernel: any failure to establish one declines.
func dsolveParticularConstantCoefficient(order int, coeffs []*big.Rat, basis []string, forcing, variable string) (particular string, viaGreen bool) {
	if particular := dsolveExponentialForcingParticular(coeffs, forcing, variable); particular != "" {
		return particular, false
	}
	if order != 2 || len(basis) != 2 || len(coeffs) != 3 || coeffs[2] == nil || coeffs[2].Sign() == 0 {
		return "", false
	}
	pair, ok := dsolveFundamentalPairAtOrigin(basis, variable)
	if !ok {
		return "", false
	}
	kernel, ok := dsolveGreenKernel(coeffs[2], pair, variable)
	if !ok {
		return "", false
	}
	if particular, ok := dsolveEvaluateConvolution(coeffs, pair, forcing, variable); ok {
		return particular, true
	}
	kernelShifted, err := dsolveSubstituteSymbolRawString(kernel, variable, "("+variable+"-"+dsolveConvVar+")")
	if err != nil {
		return "", false
	}
	forcingTau, err := dsolveSubstituteSymbolRawString(forcing, variable, dsolveConvVar)
	if err != nil {
		return "", false
	}
	integrand := "(" + kernelShifted + ")*(" + forcingTau + ")"
	return "int((" + integrand + "), " + dsolveConvVar + ", 0, " + variable + ")", true
}

// dsolveFundamentalPair is a fundamental pair {y1, y2} of the homogeneous
// equation together with its exact initial data at the origin.
type dsolveFundamentalPair struct {
	y1, y2 string
	v1, v2 string // y_i(0)
	d1, d2 string // y_i'(0)
	w0     string // W(0) = v1*d2 - d1*v2, simplified and nonzero
}

// dsolveFundamentalPairAtOrigin evaluates the values and first derivatives of
// the two basis elements at 0 exactly (differentiate, substitute, simplify).
// Every basis element is exp/sin/cos times polynomials, so each value is an
// exact constant. It declines when a value is not free of the variable or the
// Wronskian at 0 is not provably nonzero.
func dsolveFundamentalPairAtOrigin(basis []string, variable string) (dsolveFundamentalPair, bool) {
	var pair dsolveFundamentalPair
	if len(basis) != 2 {
		return pair, false
	}
	pair.y1, pair.y2 = basis[0], basis[1]
	var ok bool
	if pair.v1, pair.d1, ok = dsolveInitialData(pair.y1, variable); !ok {
		return pair, false
	}
	if pair.v2, pair.d2, ok = dsolveInitialData(pair.y2, variable); !ok {
		return pair, false
	}
	pair.w0 = dsolveClean("("+pair.v1+")*("+pair.d2+") - ("+pair.d1+")*("+pair.v2+")", variable)
	if strings.TrimSpace(pair.w0) == "" || symbolicIsZero(pair.w0) || !dsolveIsVariableFreeConstant(pair.w0, variable) {
		return pair, false
	}
	return pair, true
}

// dsolveInitialData returns y(0) and y'(0) as exact variable-free constants.
func dsolveInitialData(y, variable string) (string, string, bool) {
	value, ok := dsolveValueAtOrigin(y, variable)
	if !ok {
		return "", "", false
	}
	dy, err := DifferentiateString(y, variable)
	if err != nil {
		return "", "", false
	}
	slope, ok := dsolveValueAtOrigin(dy, variable)
	if !ok {
		return "", "", false
	}
	return value, slope, true
}

// dsolveValueAtOrigin substitutes variable = 0 and simplifies; it succeeds only
// when the result is a variable-free expression.
func dsolveValueAtOrigin(expr, variable string) (string, bool) {
	out, err := dsolveSubstituteSymbolString(expr, variable, "0", variable)
	if err != nil || strings.TrimSpace(out) == "" || !dsolveIsVariableFreeConstant(out, variable) {
		return "", false
	}
	return out, true
}

func dsolveIsVariableFreeConstant(expr, variable string) bool {
	parsed, err := parseStandaloneExpr(expr)
	return err == nil && !containsVariable(parsed, variable)
}

// dsolveGreenKernel builds the causal Green's function
// g(s) = (y1(0)*y2(s) - y2(0)*y1(s)) / (a2*W(0)) of a2*D^2(y) + a1*D(y) + a0*y in
// the variable s = variable, dividing by a2*W(0) once and exactly. It checks the
// defining initial conditions g(0) = 0 and D(g)(0) = 1/a2 and declines unless both
// are proved, so a mis-normalized kernel is never returned.
//
// When the basis involves circular functions the package simplifier would print
// sin(3*s)/3 as a rational function of tan(3*s/2), so the structural form (neutral
// elements removed, constant divisor folded exactly) is tried first; both forms are
// held to the same two conditions.
func dsolveGreenKernel(a2 *big.Rat, pair dsolveFundamentalPair, variable string) (string, bool) {
	numerator := "(" + pair.v1 + ")*(" + pair.y2 + ") - (" + pair.v2 + ")*(" + pair.y1 + ")"
	denominator := "(" + formatRat(a2) + ")*(" + pair.w0 + ")"
	var candidates []string
	if dsolveMentionsTrig(pair.y1, pair.y2) {
		if scale, err := symbolicMul(formatRat(a2), pair.w0); err == nil && strings.TrimSpace(scale) != "" {
			if parsed, err := parseStandaloneExpr("(" + numerator + ")/(" + scale + ")"); err == nil {
				candidates = append(candidates, ast.Format(rewriteNeutralElements(parsed)))
			}
		}
	}
	if kernel, err := symbolicDiv(numerator, denominator); err == nil && strings.TrimSpace(kernel) != "" {
		candidates = append(candidates, dsolveClean(kernel, variable))
	}
	for _, kernel := range candidates {
		if dsolveKernelIsCausalGreen(kernel, a2, variable) {
			return kernel, true
		}
	}
	return "", false
}

// dsolveKernelIsCausalGreen proves g(0) = 0 and D(g)(0) = 1/a2 exactly.
func dsolveKernelIsCausalGreen(kernel string, a2 *big.Rat, variable string) bool {
	atOrigin, ok := dsolveValueAtOrigin(kernel, variable)
	if !ok || !symbolicIsZero(atOrigin) {
		return false
	}
	dKernel, err := DifferentiateString(kernel, variable)
	if err != nil {
		return false
	}
	slope, ok := dsolveValueAtOrigin(dKernel, variable)
	if !ok {
		return false
	}
	defect := "(" + slope + ")-1/(" + formatRat(a2) + ")"
	return dsolveExprIsZero(defect, variable)
}

// dsolveEvaluateConvolution evaluates y_p(x) = int_0^x g(x - tau) f(tau) dtau
// in closed form. By variation of parameters (Abel: W(t) = W(0)*exp(-(a1/a2)*t)),
//
//	g(x - t) = (y2(x)*y1(t) - y1(x)*y2(t)) / (a2*W(t)),
//
// since both sides solve the homogeneous equation in x with value 0 and slope
// 1/a2 at x = t. Hence y_p = y2(x)*(F1(x) - F1(0)) - y1(x)*(F2(x) - F2(0)) with
// Fi' = yi*f*exp((a1/a2)*x)/(a2*W(0)). This needs only two indefinite
// integrals in x, never a symbolic upper bound. The result is returned only if
// L[y_p] - f simplifies exactly to 0.
func dsolveEvaluateConvolution(coeffs []*big.Rat, pair dsolveFundamentalPair, forcing, variable string) (string, bool) {
	a2, a1 := coeffs[2], coeffs[1]
	damping := new(big.Rat).Quo(a1, a2)
	weight := dsolveExpRoot(damping, variable)
	denominator := "(" + formatRat(a2) + ")*(" + pair.w0 + ")"
	antiderivative := func(y string) (atX, atOrigin string, ok bool) {
		// The products are put into normal form first (sin*sec -> tan, cos*sec -> 1): the
		// integrator answers sin(3*t)*sec(3*t) in half-angle logarithms whose value at the
		// origin is log(-1).
		integrand := "(" + y + ")*(" + forcing + ")*(" + weight + ")/(" + denominator + ")"
		if forcingAST, err := parseStandaloneExpr(forcing); err == nil {
			integrand = dsolveForcingIntegrand("("+y+")*("+weight+")/("+denominator+")", forcingAST, variable)
		}
		outcome, err := IntegrateExpr(integrand, variable, &IntegrateOptions{
			AllowSplit:      true,
			AllowHeuristics: true,
			Verify:          true,
			DisplayMode:     AlgebraicLogDisplayExplicit,
		})
		if err != nil || outcome == nil || outcome.Status != IntegrationStatusSuccess {
			return "", "", false
		}
		formatted := normalizeRedundantSymbolParens(normalizeKeptPatternResult(outcome.Formatted))
		formatted = dsolveStripConstant(formatted, variable)
		if strings.TrimSpace(formatted) == "" {
			return "", "", false
		}
		zero, ok := dsolveValueAtOrigin(formatted, variable)
		if !ok {
			return "", "", false
		}
		return formatted, zero, true
	}
	f1, f1At0, ok := antiderivative(pair.y1)
	if !ok {
		return "", false
	}
	f2, f2At0, ok := antiderivative(pair.y2)
	if !ok {
		return "", false
	}
	// y_p = y2*(F1 - F1(0)) - y1*(F2 - F2(0)).
	subtractOrigin := func(f, atOrigin string) string {
		if strings.TrimSpace(atOrigin) == "0" {
			return "(" + f + ")"
		}
		if parsed, err := parseStandaloneExpr(atOrigin); err == nil {
			if r, ok := evalNumericRat(parsed); ok && r != nil && r.Sign() < 0 {
				return "((" + f + ")+" + formatRat(new(big.Rat).Neg(r)) + ")"
			}
		}
		return "((" + f + ")-(" + atOrigin + "))"
	}
	raw := "(" + pair.y2 + ")*" + subtractOrigin(f1, f1At0) + " - (" + pair.y1 + ")*" + subtractOrigin(f2, f2At0)
	candidates := []string{dsolveClean(raw, variable)}
	if dsolveMentionsTrig(pair.y1, pair.y2, forcing) {
		// The package simplifier rewrites sin/cos into tan(x)-type rational functions,
		// which is exact but unreadable. Prefer the assembled form in the integrator's
		// own antiderivatives, with neutral elements removed, when it is certified.
		readable := raw
		if parsed, err := parseStandaloneExpr(raw); err == nil {
			readable = ast.Format(rewriteNeutralElements(parsed))
		}
		candidates = []string{readable, candidates[0]}
	}
	// Whichever form is printed has been certified: L[y_p] - f must reduce to exactly 0.
	for _, particular := range candidates {
		if strings.TrimSpace(particular) != "" && dsolveParticularSatisfiesODE(coeffs, particular, forcing, variable) {
			return particular, true
		}
	}
	return "", false
}

// dsolveParticularSatisfiesODE checks a_n*D^n(y) + ... + a_0*y - f == 0 exactly by
// differentiation and simplification. A residual the simplifier cannot reduce to 0
// is NOT accepted: this is a certificate, not a heuristic.
func dsolveParticularSatisfiesODE(coeffs []*big.Rat, particular, forcing, variable string) bool {
	terms := make([]string, 0, len(coeffs)+1)
	derivative := particular
	for k, c := range coeffs {
		if k > 0 {
			next, err := DifferentiateString(derivative, variable)
			if err != nil {
				return false
			}
			derivative = next
		}
		if c != nil && c.Sign() != 0 {
			terms = append(terms, "("+formatRat(c)+")*("+derivative+")")
		}
	}
	// Highest derivative first, as the check has always been written.
	for i, j := 0, len(terms)-1; i < j; i, j = i+1, j-1 {
		terms[i], terms[j] = terms[j], terms[i]
	}
	return dsolveExprIsZero(strings.Join(terms, " + ")+" - ("+forcing+")", variable)
}

// dsolveExprIsZero reports whether the package simplifier reduces expr to 0.
func dsolveExprIsZero(expr, variable string) bool {
	if symbolicIsZero(expr) {
		return true
	}
	out, err := SimplifyString(expr, variable)
	return err == nil && strings.TrimSpace(out) == "0"
}

func dsolveExponentialForcingParticular(coeffs []*big.Rat, forcing, variable string) string {
	parsed, err := parseStandaloneExpr(forcing)
	if err != nil {
		return ""
	}
	scale, rate, ok := dsolveMatchRationalTimesExpLinear(parsed, variable)
	if !ok || rate == nil {
		return ""
	}
	charValue := dsolveEvaluateCharacteristic(coeffs, rate)
	if charValue == nil || charValue.Sign() == 0 {
		return ""
	}
	particularScale := new(big.Rat).Quo(scale, charValue)
	return dsolveClean(dsolveFormatRatTimesExpr(particularScale, dsolveExpRoot(rate, variable)), variable)
}

func dsolveMatchRationalTimesExpLinear(expr ast.Expr, variable string) (*big.Rat, *big.Rat, bool) {
	if unary, ok := expr.(*ast.UnaryExpr); ok && unary != nil && unary.Op == ast.UnaryMinus {
		scale, rate, ok := dsolveMatchRationalTimesExpLinear(unary.Expr, variable)
		if !ok || scale == nil {
			return nil, nil, false
		}
		return new(big.Rat).Neg(scale), rate, true
	}
	if bin, ok := expr.(*ast.BinaryExpr); ok && bin != nil && bin.Op == ast.BinaryDiv {
		denom, ok := evalNumericRat(bin.Right)
		if !ok || denom == nil || denom.Sign() == 0 {
			return nil, nil, false
		}
		scale, rate, ok := dsolveMatchRationalTimesExpLinear(bin.Left, variable)
		if !ok || scale == nil {
			return nil, nil, false
		}
		return new(big.Rat).Quo(scale, denom), rate, true
	}
	factors := dsolveMulFactors(expr)
	scale := big.NewRat(1, 1)
	var rate *big.Rat
	for _, factor := range factors {
		if a, b, ok := matchExpLinear(factor, variable); ok {
			if b == nil || b.Sign() != 0 || rate != nil {
				return nil, nil, false
			}
			rate = new(big.Rat).Set(a)
			continue
		}
		c, ok := evalNumericRat(factor)
		if !ok || c == nil {
			return nil, nil, false
		}
		scale.Mul(scale, c)
	}
	if rate == nil {
		return nil, nil, false
	}
	return scale, rate, true
}

func dsolveEvaluateCharacteristic(coeffs []*big.Rat, value *big.Rat) *big.Rat {
	if value == nil {
		return nil
	}
	sum := big.NewRat(0, 1)
	power := big.NewRat(1, 1)
	for _, coeff := range coeffs {
		if coeff != nil && coeff.Sign() != 0 {
			sum.Add(sum, new(big.Rat).Mul(coeff, power))
		}
		power.Mul(power, value)
	}
	return sum
}

func dsolveFormatRatTimesExpr(scale *big.Rat, expr string) string {
	if scale == nil {
		return expr
	}
	if scale.Sign() == 0 {
		return "0"
	}
	if scale.Cmp(big.NewRat(1, 1)) == 0 {
		return expr
	}
	if scale.Cmp(big.NewRat(-1, 1)) == 0 {
		return "-(" + expr + ")"
	}
	return "(" + formatRat(scale) + ")*(" + expr + ")"
}

type dsolveLinearComponent struct {
	coeffs map[int]ast.Expr
	free   ast.Expr
}

func dsolveDecomposeLinearODEExpr(expr ast.Expr, depName, variable string) (dsolveLinearComponent, error) {
	switch n := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol:
		if isDependentAtom(expr, depName, variable) {
			return dsolveLinearComponent{coeffs: map[int]ast.Expr{0: oneExprAST()}}, nil
		}
		return dsolveLinearComponent{free: cloneExprAST(expr)}, nil
	case *ast.CallExpr:
		if isDependentAtom(n, depName, variable) {
			return dsolveLinearComponent{coeffs: map[int]ast.Expr{0: oneExprAST()}}, nil
		}
		if base, order, ok := matchDiffCall(n, variable); ok && isDependentAtom(base, depName, variable) {
			if order < 0 || order > dsolveMaxLinOrder {
				return dsolveLinearComponent{}, fmt.Errorf("dsolve currently supports derivatives only up to order %d", dsolveMaxLinOrder)
			}
			return dsolveLinearComponent{coeffs: map[int]ast.Expr{order: oneExprAST()}}, nil
		}
		if containsDependentReference(n, depName, variable) {
			return dsolveLinearComponent{}, fmt.Errorf("equation is nonlinear in %s or its derivatives", depName)
		}
		return dsolveLinearComponent{free: cloneExprAST(n)}, nil
	case *ast.UnaryExpr:
		part, err := dsolveDecomposeLinearODEExpr(n.Expr, depName, variable)
		if err != nil {
			return dsolveLinearComponent{}, err
		}
		if n.Op == ast.UnaryMinus {
			return dsolveScaleLinearComponent(part, ast.NewNumberLiteral(big.NewRat(-1, 1))), nil
		}
		return part, nil
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd:
			left, err := dsolveDecomposeLinearODEExpr(n.Left, depName, variable)
			if err != nil {
				return dsolveLinearComponent{}, err
			}
			right, err := dsolveDecomposeLinearODEExpr(n.Right, depName, variable)
			if err != nil {
				return dsolveLinearComponent{}, err
			}
			return dsolveCombineLinearComponents(left, right), nil
		case ast.BinarySub:
			left, err := dsolveDecomposeLinearODEExpr(n.Left, depName, variable)
			if err != nil {
				return dsolveLinearComponent{}, err
			}
			right, err := dsolveDecomposeLinearODEExpr(n.Right, depName, variable)
			if err != nil {
				return dsolveLinearComponent{}, err
			}
			return dsolveCombineLinearComponents(left, dsolveScaleLinearComponent(right, ast.NewNumberLiteral(big.NewRat(-1, 1)))), nil
		case ast.BinaryMul:
			left, err := dsolveDecomposeLinearODEExpr(n.Left, depName, variable)
			if err != nil {
				return dsolveLinearComponent{}, err
			}
			right, err := dsolveDecomposeLinearODEExpr(n.Right, depName, variable)
			if err != nil {
				return dsolveLinearComponent{}, err
			}
			leftHasDep := dsolveComponentHasDependentTerms(left)
			rightHasDep := dsolveComponentHasDependentTerms(right)
			switch {
			case leftHasDep && rightHasDep:
				return dsolveLinearComponent{}, fmt.Errorf("equation is nonlinear in %s or its derivatives", depName)
			case leftHasDep:
				if right.free == nil {
					return dsolveLinearComponent{}, fmt.Errorf("invalid coefficient in linear ODE")
				}
				return dsolveScaleLinearComponent(left, right.free), nil
			case rightHasDep:
				if left.free == nil {
					return dsolveLinearComponent{}, fmt.Errorf("invalid coefficient in linear ODE")
				}
				return dsolveScaleLinearComponent(right, left.free), nil
			default:
				return dsolveLinearComponent{free: ast.NewMul(odeExprOrZero(left.free), odeExprOrZero(right.free))}, nil
			}
		case ast.BinaryDiv:
			left, err := dsolveDecomposeLinearODEExpr(n.Left, depName, variable)
			if err != nil {
				return dsolveLinearComponent{}, err
			}
			right, err := dsolveDecomposeLinearODEExpr(n.Right, depName, variable)
			if err != nil {
				return dsolveLinearComponent{}, err
			}
			if dsolveComponentHasDependentTerms(right) {
				return dsolveLinearComponent{}, fmt.Errorf("equation is nonlinear in %s or its derivatives", depName)
			}
			if right.free == nil {
				return dsolveLinearComponent{}, fmt.Errorf("invalid denominator in ODE decomposition")
			}
			return dsolveDivideLinearComponent(left, right.free), nil
		case ast.BinaryPow:
			if containsDependentReference(n, depName, variable) {
				return dsolveLinearComponent{}, fmt.Errorf("equation is nonlinear in %s or its derivatives", depName)
			}
			return dsolveLinearComponent{free: cloneExprAST(n)}, nil
		default:
			if containsDependentReference(n, depName, variable) {
				return dsolveLinearComponent{}, fmt.Errorf("unsupported ODE form")
			}
			return dsolveLinearComponent{free: cloneExprAST(n)}, nil
		}
	default:
		if containsDependentReference(expr, depName, variable) {
			return dsolveLinearComponent{}, fmt.Errorf("unsupported ODE form")
		}
		return dsolveLinearComponent{free: cloneExprAST(expr)}, nil
	}
}

func dsolveCombineLinearComponents(a, b dsolveLinearComponent) dsolveLinearComponent {
	out := dsolveLinearComponent{coeffs: make(map[int]ast.Expr), free: odeAddExpr(a.free, b.free)}
	for order, coeff := range a.coeffs {
		out.coeffs[order] = cloneExprAST(coeff)
	}
	for order, coeff := range b.coeffs {
		out.coeffs[order] = odeAddExpr(out.coeffs[order], coeff)
	}
	return out
}

func dsolveScaleLinearComponent(part dsolveLinearComponent, factor ast.Expr) dsolveLinearComponent {
	out := dsolveLinearComponent{coeffs: make(map[int]ast.Expr, len(part.coeffs))}
	for order, coeff := range part.coeffs {
		out.coeffs[order] = odeMulExpr(coeff, factor)
	}
	out.free = odeMulExpr(part.free, factor)
	return out
}

func dsolveDivideLinearComponent(part dsolveLinearComponent, denom ast.Expr) dsolveLinearComponent {
	out := dsolveLinearComponent{coeffs: make(map[int]ast.Expr, len(part.coeffs))}
	for order, coeff := range part.coeffs {
		out.coeffs[order] = odeDivExpr(coeff, denom)
	}
	out.free = odeDivExpr(part.free, denom)
	return out
}

func dsolveComponentHasDependentTerms(part dsolveLinearComponent) bool {
	return len(part.coeffs) > 0
}

func dsolveLinearOrder(part dsolveLinearComponent) int {
	maxOrder := 0
	for order, coeff := range part.coeffs {
		if coeff != nil && !odeExprIsZero(coeff) && order > maxOrder {
			maxOrder = order
		}
	}
	return maxOrder
}

func dsolveComponentCoeffText(part dsolveLinearComponent, order int, variable string) string {
	return simplifyPlainExpr(odeExprOrZero(part.coeffs[order]), variable)
}

func dsolveFreeText(part dsolveLinearComponent, variable string) string {
	// The simplifier writes sin(60*t)*cos(59*t) in tan(t/2), with a degree above 100. The ring of
	// exponential polynomials has it as 1/2*sin(119*t) + 1/2*sin(t).
	if free := odeExprOrZero(part.free); circularMultiple(free, variable) >= halfAngleRingMultiple {
		if p, ok := dsExpPolyFromAST(free, variable); ok {
			if text, ok := p.realString(variable); ok {
				return text
			}
		}
	}
	return simplifyPlainExpr(odeExprOrZero(part.free), variable)
}

func dsolveLinearCoefficientsAreConstant(part dsolveLinearComponent, variable string) bool {
	for _, coeff := range part.coeffs {
		if coeff != nil && containsVariable(coeff, variable) {
			return false
		}
	}
	return true
}

func dsolveCoeffRat(part dsolveLinearComponent, order int, variable string) (*big.Rat, bool) {
	expr := normalizeStandaloneExpr(odeExprOrZero(part.coeffs[order]), variable)
	r, ok := evalNumericRat(dsolveFoldPowers(expr))
	if !ok || r == nil {
		return nil, false
	}
	return new(big.Rat).Set(r), true
}

// dsolveFoldPowers writes a power of numbers with a small whole exponent as its value: 6000^2 is
// 36000000, which evalNumericRat does not read.
func dsolveFoldPowers(e ast.Expr) ast.Expr {
	return mapExprAST(e, func(n ast.Expr) ast.Expr {
		power, ok := n.(*ast.BinaryExpr)
		if !ok || power.Op != ast.BinaryPow {
			return n
		}
		base, okBase := evalNumericRat(power.Left)
		exponent, okExponent := evalNumericRat(power.Right)
		if !okBase || !okExponent || !exponent.IsInt() || !exponent.Num().IsInt64() || base.Sign() == 0 {
			return n
		}
		k := exponent.Num().Int64()
		if k > 64 || k < -64 {
			return n
		}
		value := big.NewRat(1, 1)
		if k < 0 {
			base.Inv(base)
			k = -k
		}
		for ; k > 0; k-- {
			value.Mul(value, base)
		}
		return ast.NewNumberLiteral(value)
	})
}

func dsolveHomogeneousSeriesCommand(part dsolveLinearComponent, depName, variable string) string {
	homogeneous := dsolveHomogeneousLinearODEText(part, depName, variable)
	return "ode_series(" + homogeneous + ", " + depName + ", " + variable + ", 0, 8)"
}

func dsolveSeriesCommand(part dsolveLinearComponent, depName, variable string) string {
	equation := dsolveLinearODEText(part, depName, variable, true)
	return "ode_series(" + equation + ", " + depName + ", " + variable + ", 0, 8)"
}

func dsolveHomogeneousLinearODEText(part dsolveLinearComponent, depName, variable string) string {
	return dsolveLinearODEText(part, depName, variable, false)
}

func dsolveLinearODEText(part dsolveLinearComponent, depName, variable string, includeFree bool) string {
	terms := make([]dsolveSignedTerm, 0, 3)
	for order := 2; order >= 0; order-- {
		coeff := dsolveComponentCoeffText(part, order, variable)
		if strings.TrimSpace(coeff) == "" || symbolicIsZero(coeff) {
			continue
		}
		sign, body := dsolveFormatCoeffTimesODEAtom(coeff, dsolveODEAtomText(order, depName, variable))
		if body != "" {
			terms = append(terms, dsolveSignedTerm{sign: sign, body: body})
		}
	}
	if includeFree {
		free := dsolveFreeText(part, variable)
		if strings.TrimSpace(free) != "" && !symbolicIsZero(free) {
			sign, body := dsolveFormatSignedRawTerm(free)
			if body != "" {
				terms = append(terms, dsolveSignedTerm{sign: sign, body: body})
			}
		}
	}
	if len(terms) == 0 {
		return "0"
	}
	var b strings.Builder
	for i, term := range terms {
		if i == 0 {
			if term.sign < 0 {
				b.WriteString("-")
			}
			b.WriteString(term.body)
			continue
		}
		if term.sign < 0 {
			b.WriteString(" - ")
		} else {
			b.WriteString(" + ")
		}
		b.WriteString(term.body)
	}
	return b.String()
}

type dsolveSignedTerm struct {
	sign int
	body string
}

func dsolveFormatCoeffTimesODEAtom(coeff, atom string) (int, string) {
	coeff = strings.TrimSpace(coeff)
	switch coeff {
	case "", "0":
		return 1, ""
	case "1":
		return 1, atom
	case "-1":
		return -1, atom
	}
	sign := 1
	if strings.HasPrefix(coeff, "-") {
		sign = -1
		coeff = strings.TrimSpace(strings.TrimPrefix(coeff, "-"))
	}
	return sign, dsolveWrapProductFactor(coeff) + "*" + atom
}

func dsolveFormatSignedRawTerm(term string) (int, string) {
	term = strings.TrimSpace(term)
	if term == "" || term == "0" {
		return 1, ""
	}
	sign := 1
	if strings.HasPrefix(term, "-") {
		sign = -1
		term = strings.TrimSpace(strings.TrimPrefix(term, "-"))
	}
	return sign, term
}

func dsolveWrapProductFactor(text string) string {
	text = strings.TrimSpace(text)
	if text == "" {
		return text
	}
	if strings.Contains(text, " + ") || strings.Contains(text, " - ") || strings.Contains(text, "/") {
		return "(" + text + ")"
	}
	return text
}

func dsolveODEAtomText(order int, depName, variable string) string {
	yCall := depName + "(" + variable + ")"
	switch order {
	case 0:
		return yCall
	case 1:
		return "diff(" + yCall + "," + variable + ")"
	default:
		return "diff(" + yCall + "," + variable + "," + fmt.Sprint(order) + ")"
	}
}

type dsolveFirstDerivativeParts struct {
	Coeff string
	Free  string
}

func dsolveDecomposeFirstDerivative(expr ast.Expr, depName, variable string) (dsolveFirstDerivativeParts, error) {
	part, err := dsolveDecomposeDerivativeAtom(expr, depName, variable)
	if err != nil {
		return dsolveFirstDerivativeParts{}, err
	}
	return dsolveFirstDerivativeParts{
		Coeff: dsolveClean(simplifyPlainExpr(odeExprOrZero(part.coeff), variable), variable),
		Free:  dsolveClean(simplifyPlainExpr(odeExprOrZero(part.free), variable), variable),
	}, nil
}

type dsolveDerivativeAtomComponent struct {
	coeff ast.Expr
	free  ast.Expr
}

func dsolveDecomposeDerivativeAtom(expr ast.Expr, depName, variable string) (dsolveDerivativeAtomComponent, error) {
	if base, order, ok := matchDiffCall(expr, variable); ok && isDependentAtom(base, depName, variable) && order == 1 {
		return dsolveDerivativeAtomComponent{coeff: oneExprAST()}, nil
	}
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		part, err := dsolveDecomposeDerivativeAtom(n.Expr, depName, variable)
		if err != nil {
			return dsolveDerivativeAtomComponent{}, err
		}
		if n.Op == ast.UnaryMinus {
			return dsolveScaleDerivativeAtomComponent(part, ast.NewNumberLiteral(big.NewRat(-1, 1))), nil
		}
		return part, nil
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd:
			left, err := dsolveDecomposeDerivativeAtom(n.Left, depName, variable)
			if err != nil {
				return dsolveDerivativeAtomComponent{}, err
			}
			right, err := dsolveDecomposeDerivativeAtom(n.Right, depName, variable)
			if err != nil {
				return dsolveDerivativeAtomComponent{}, err
			}
			return dsolveCombineDerivativeAtomComponents(left, right), nil
		case ast.BinarySub:
			left, err := dsolveDecomposeDerivativeAtom(n.Left, depName, variable)
			if err != nil {
				return dsolveDerivativeAtomComponent{}, err
			}
			right, err := dsolveDecomposeDerivativeAtom(n.Right, depName, variable)
			if err != nil {
				return dsolveDerivativeAtomComponent{}, err
			}
			return dsolveCombineDerivativeAtomComponents(left, dsolveScaleDerivativeAtomComponent(right, ast.NewNumberLiteral(big.NewRat(-1, 1)))), nil
		case ast.BinaryMul:
			left, err := dsolveDecomposeDerivativeAtom(n.Left, depName, variable)
			if err != nil {
				return dsolveDerivativeAtomComponent{}, err
			}
			right, err := dsolveDecomposeDerivativeAtom(n.Right, depName, variable)
			if err != nil {
				return dsolveDerivativeAtomComponent{}, err
			}
			leftHas := left.coeff != nil && !odeExprIsZero(left.coeff)
			rightHas := right.coeff != nil && !odeExprIsZero(right.coeff)
			if leftHas && rightHas {
				return dsolveDerivativeAtomComponent{}, fmt.Errorf("ODE is nonlinear in first derivative")
			}
			if leftHas {
				return dsolveScaleDerivativeAtomComponent(left, odeExprOrZero(right.free)), nil
			}
			if rightHas {
				return dsolveScaleDerivativeAtomComponent(right, odeExprOrZero(left.free)), nil
			}
			return dsolveDerivativeAtomComponent{free: ast.NewMul(odeExprOrZero(left.free), odeExprOrZero(right.free))}, nil
		case ast.BinaryDiv:
			left, err := dsolveDecomposeDerivativeAtom(n.Left, depName, variable)
			if err != nil {
				return dsolveDerivativeAtomComponent{}, err
			}
			right, err := dsolveDecomposeDerivativeAtom(n.Right, depName, variable)
			if err != nil {
				return dsolveDerivativeAtomComponent{}, err
			}
			if right.coeff != nil && !odeExprIsZero(right.coeff) {
				return dsolveDerivativeAtomComponent{}, fmt.Errorf("first derivative appears in denominator")
			}
			return dsolveDivideDerivativeAtomComponent(left, odeExprOrZero(right.free)), nil
		}
	}
	if dsolveContainsFirstDerivative(expr, depName, variable) {
		return dsolveDerivativeAtomComponent{}, fmt.Errorf("unsupported nonlinear first-derivative expression")
	}
	return dsolveDerivativeAtomComponent{free: cloneExprAST(expr)}, nil
}

func dsolveScaleDerivativeAtomComponent(part dsolveDerivativeAtomComponent, factor ast.Expr) dsolveDerivativeAtomComponent {
	return dsolveDerivativeAtomComponent{
		coeff: odeMulExpr(part.coeff, factor),
		free:  odeMulExpr(part.free, factor),
	}
}

func dsolveDivideDerivativeAtomComponent(part dsolveDerivativeAtomComponent, denom ast.Expr) dsolveDerivativeAtomComponent {
	return dsolveDerivativeAtomComponent{
		coeff: odeDivExpr(part.coeff, denom),
		free:  odeDivExpr(part.free, denom),
	}
}

func dsolveCombineDerivativeAtomComponents(a, b dsolveDerivativeAtomComponent) dsolveDerivativeAtomComponent {
	return dsolveDerivativeAtomComponent{
		coeff: odeAddExpr(a.coeff, b.coeff),
		free:  odeAddExpr(a.free, b.free),
	}
}

func dsolveContainsFirstDerivative(expr ast.Expr, depName, variable string) bool {
	if expr == nil {
		return false
	}
	if base, order, ok := matchDiffCall(expr, variable); ok && order == 1 && isDependentAtom(base, depName, variable) {
		return true
	}
	switch n := expr.(type) {
	case *ast.CallExpr:
		for _, arg := range n.Args {
			if dsolveContainsFirstDerivative(arg, depName, variable) {
				return true
			}
		}
	case *ast.BinaryExpr:
		return dsolveContainsFirstDerivative(n.Left, depName, variable) || dsolveContainsFirstDerivative(n.Right, depName, variable)
	case *ast.UnaryExpr:
		return dsolveContainsFirstDerivative(n.Expr, depName, variable)
	}
	return false
}

type dsolveCoeffPower struct {
	Coeff string
	Power string
}

func dsolveMatchCoeffTimesYPower(term ast.Expr, depName, variable string) (dsolveCoeffPower, bool) {
	// The term is a product of factors, some of them in a denominator and some carrying a sign:
	// -(y^2)*t^2 parses as (-(y^2))*t^2, and y/t as a quotient. Exactly one factor is a power of
	// y, and it is in the numerator.
	var numerator, denominator []string
	power := ""
	var walk func(e ast.Expr, inverted bool) bool
	walk = func(e ast.Expr, inverted bool) bool {
		switch n := e.(type) {
		case *ast.UnaryExpr:
			if n.Op == ast.UnaryMinus {
				numerator = append(numerator, "(-1)")
			}
			return walk(n.Expr, inverted)
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryMul:
				return walk(n.Left, inverted) && walk(n.Right, inverted)
			case ast.BinaryDiv:
				return walk(n.Left, inverted) && walk(n.Right, !inverted)
			}
		}
		if p, ok := dsolveYPower(e, depName); ok {
			if power != "" || inverted {
				return false
			}
			power = p
			return true
		}
		if containsSymbolName(e, depName) {
			return false // y inside the coefficient: not a*y^n
		}
		if inverted {
			denominator = append(denominator, "("+ast.Format(e)+")")
		} else {
			numerator = append(numerator, "("+ast.Format(e)+")")
		}
		return true
	}
	if !walk(term, false) || power == "" {
		return dsolveCoeffPower{}, false
	}
	coeff := "1"
	if len(numerator) > 0 {
		coeff = strings.Join(numerator, "*")
	}
	if len(denominator) > 0 {
		coeff = "(" + coeff + ")/(" + strings.Join(denominator, "*") + ")"
	}
	coeff = dsolveClean(coeff, variable)
	return dsolveCoeffPower{Coeff: coeff, Power: power}, true
}

// dsolveDistributedTerms lists the terms of a sum, multiplying out a factor or a divisor that is
// free of y: (y - t^2*y^3)/t has the terms y/t and -(t^2*y^3)/t.
func dsolveDistributedTerms(e ast.Expr, depName string) []ast.Expr {
	mapTerms := func(terms []ast.Expr, f func(ast.Expr) ast.Expr) []ast.Expr {
		out := make([]ast.Expr, len(terms))
		for i, term := range terms {
			out[i] = f(term)
		}
		return out
	}
	negate := func(term ast.Expr) ast.Expr { return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: term} }
	switch n := e.(type) {
	case *ast.UnaryExpr:
		inner := dsolveDistributedTerms(n.Expr, depName)
		if n.Op == ast.UnaryMinus {
			return mapTerms(inner, negate)
		}
		return inner
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd:
			return append(dsolveDistributedTerms(n.Left, depName), dsolveDistributedTerms(n.Right, depName)...)
		case ast.BinarySub:
			return append(dsolveDistributedTerms(n.Left, depName), mapTerms(dsolveDistributedTerms(n.Right, depName), negate)...)
		case ast.BinaryDiv:
			if !containsSymbolName(n.Right, depName) {
				return mapTerms(dsolveDistributedTerms(n.Left, depName), func(term ast.Expr) ast.Expr { return ast.NewDiv(term, n.Right) })
			}
		case ast.BinaryMul:
			if !containsSymbolName(n.Right, depName) {
				return mapTerms(dsolveDistributedTerms(n.Left, depName), func(term ast.Expr) ast.Expr { return ast.NewMul(term, n.Right) })
			}
			if !containsSymbolName(n.Left, depName) {
				return mapTerms(dsolveDistributedTerms(n.Right, depName), func(term ast.Expr) ast.Expr { return ast.NewMul(n.Left, term) })
			}
		}
	}
	return []ast.Expr{e}
}

func dsolveYPower(expr ast.Expr, depName string) (string, bool) {
	if sym, ok := expr.(*ast.Symbol); ok && sym != nil && sym.Name == depName {
		return "1", true
	}
	if bin, ok := expr.(*ast.BinaryExpr); ok && bin != nil && bin.Op == ast.BinaryPow {
		if sym, ok := bin.Left.(*ast.Symbol); ok && sym != nil && sym.Name == depName {
			r, ok := evalNumericRat(bin.Right)
			if !ok || r == nil {
				return "", false
			}
			return formatRat(r), true
		}
	}
	return "", false
}

func dsolveAdditiveTerms(exprText string) []ast.Expr {
	parsed, err := parseStandaloneExpr(exprText)
	if err != nil {
		return nil
	}
	var terms []ast.Expr
	var walk func(ast.Expr, int)
	walk = func(e ast.Expr, sign int) {
		switch n := e.(type) {
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryAdd:
				walk(n.Left, sign)
				walk(n.Right, sign)
				return
			case ast.BinarySub:
				walk(n.Left, sign)
				walk(n.Right, -sign)
				return
			}
		case *ast.UnaryExpr:
			if n.Op == ast.UnaryMinus {
				walk(n.Expr, -sign)
				return
			}
		}
		if sign < 0 {
			terms = append(terms, ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), e))
		} else {
			terms = append(terms, e)
		}
	}
	walk(parsed, 1)
	return terms
}

func dsolveMulFactors(expr ast.Expr) []ast.Expr {
	if bin, ok := expr.(*ast.BinaryExpr); ok && bin != nil && bin.Op == ast.BinaryMul {
		out := dsolveMulFactors(bin.Left)
		out = append(out, dsolveMulFactors(bin.Right)...)
		return out
	}
	return []ast.Expr{expr}
}

func dsolveSplitSeparable(expr ast.Expr, variable, depName string) (string, string, bool) {
	if expr == nil {
		return "", "", false
	}
	if dsolveDependsOnBoth(expr, variable, depName) {
		if bin, ok := expr.(*ast.BinaryExpr); ok && bin != nil {
			switch bin.Op {
			case ast.BinaryMul:
				g1, h1, ok1 := dsolveSplitSeparable(bin.Left, variable, depName)
				g2, h2, ok2 := dsolveSplitSeparable(bin.Right, variable, depName)
				if ok1 && ok2 {
					g, err := symbolicMul(g1, g2)
					if err != nil {
						return "", "", false
					}
					h, err := symbolicMul(h1, h2)
					if err != nil {
						return "", "", false
					}
					return g, h, true
				}
			case ast.BinaryDiv:
				g1, h1, ok1 := dsolveSplitSeparable(bin.Left, variable, depName)
				g2, h2, ok2 := dsolveSplitSeparable(bin.Right, variable, depName)
				if ok1 && ok2 {
					g, err := symbolicDiv(g1, g2)
					if err != nil {
						return "", "", false
					}
					h, err := symbolicDiv(h1, h2)
					if err != nil {
						return "", "", false
					}
					return g, h, true
				}
			}
		}
		return "", "", false
	}
	text := dsolveClean(ast.Format(expr), variable)
	switch {
	case containsVariable(expr, variable):
		return text, "1", true
	case containsSymbolName(expr, depName):
		return "1", text, true
	default:
		return text, "1", true
	}
}

func dsolveDependsOnBoth(expr ast.Expr, variable, depName string) bool {
	return containsVariable(expr, variable) && containsSymbolName(expr, depName)
}

func dsolveConstantCoeffBasis(coeffs []*big.Rat, variable string) ([]string, error) {
	order := len(coeffs) - 1
	switch order {
	case 1:
		a1, a0 := coeffs[1], coeffs[0]
		if a1.Sign() == 0 {
			return nil, fmt.Errorf("leading coefficient is zero")
		}
		r := new(big.Rat).Neg(a0)
		r.Quo(r, a1)
		return []string{dsolveExpRoot(r, variable)}, nil
	case 2:
		a2, a1, a0 := coeffs[2], coeffs[1], coeffs[0]
		if a2.Sign() == 0 {
			return nil, fmt.Errorf("leading coefficient is zero")
		}
		discriminant := new(big.Rat).Mul(a1, a1)
		discriminant.Sub(discriminant, new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(a2, a0)))
		denom := new(big.Rat).Mul(big.NewRat(2, 1), a2)
		negA1 := new(big.Rat).Neg(a1)
		if discriminant.Sign() >= 0 {
			root, ok := perfectSquareRat(discriminant)
			if !ok {
				return []string{
					dsolveExpRootExpr(dsolveQuadraticRootExpr(negA1, 1, discriminant, denom), variable),
					dsolveExpRootExpr(dsolveQuadraticRootExpr(negA1, -1, discriminant, denom), variable),
				}, nil
			}
			r1 := new(big.Rat).Add(negA1, root)
			r1.Quo(r1, denom)
			r2 := new(big.Rat).Sub(negA1, root)
			r2.Quo(r2, denom)
			if r1.Cmp(r2) == 0 {
				e := dsolveExpRoot(r1, variable)
				return []string{e, variable + "*(" + e + ")"}, nil
			}
			return []string{dsolveExpRoot(r1, variable), dsolveExpRoot(r2, variable)}, nil
		}
		root, ok := perfectSquareRat(new(big.Rat).Neg(discriminant))
		if !ok {
			alpha := new(big.Rat).Quo(negA1, denom)
			beta := dsolveQuadraticFrequencyExpr(new(big.Rat).Neg(discriminant), denom)
			carrier := dsolveExpRoot(alpha, variable)
			cosTerm := "cos(" + dsolveExprTimesVar(beta, variable) + ")"
			sinTerm := "sin(" + dsolveExprTimesVar(beta, variable) + ")"
			if carrier == "1" {
				return []string{cosTerm, sinTerm}, nil
			}
			return []string{carrier + "*" + cosTerm, carrier + "*" + sinTerm}, nil
		}
		alpha := new(big.Rat).Quo(negA1, denom)
		beta := new(big.Rat).Quo(root, denom)
		carrier := dsolveExpRoot(alpha, variable)
		cosTerm := "cos(" + dsolveCoeffTimesVar(beta, variable) + ")"
		sinTerm := "sin(" + dsolveCoeffTimesVar(beta, variable) + ")"
		if carrier == "1" {
			return []string{cosTerm, sinTerm}, nil
		}
		return []string{carrier + "*" + cosTerm, carrier + "*" + sinTerm}, nil
	default:
		return nil, fmt.Errorf("unsupported order")
	}
}

func dsolveExpRootExpr(rootExpr, variable string) string {
	rootExpr = strings.TrimSpace(rootExpr)
	if rootExpr == "" || rootExpr == "0" {
		return "1"
	}
	return "exp((" + rootExpr + ")*" + variable + ")"
}

func dsolveQuadraticRootExpr(rationalPart *big.Rat, radicalSign int, discriminant, denom *big.Rat) string {
	num := new(big.Rat).Set(rationalPart)
	den := new(big.Rat).Set(denom)
	sign := radicalSign
	if den.Sign() < 0 {
		den.Neg(den)
		num.Neg(num)
		sign = -sign
	}
	radical := "sqrt(" + formatRat(discriminant) + ")"
	numerator := ""
	if num.Sign() != 0 {
		numerator = formatRat(num)
		if sign >= 0 {
			numerator += " + " + radical
		} else {
			numerator += " - " + radical
		}
	} else if sign >= 0 {
		numerator = radical
	} else {
		numerator = "-" + radical
	}
	if den.Cmp(big.NewRat(1, 1)) == 0 {
		return numerator
	}
	return "(" + numerator + ")/" + formatRat(den)
}

func dsolveQuadraticFrequencyExpr(positiveDiscriminant, denom *big.Rat) string {
	den := new(big.Rat).Set(denom)
	if den.Sign() < 0 {
		den.Neg(den)
	}
	// sqrt(14396)/2 is sqrt(3599), and sqrt(48)/2 is 2*sqrt(3).
	if square := new(big.Rat).Quo(positiveDiscriminant, new(big.Rat).Mul(den, den)); square.IsInt() {
		if s, primes, ok := squarefreeSplit(square.Num()); ok && s.Cmp(big.NewInt(1)) != 0 {
			m := big.NewInt(1)
			for _, p := range primes {
				m.Mul(m, p)
			}
			return s.String() + "*sqrt(" + m.String() + ")"
		}
		return "sqrt(" + formatRat(square) + ")"
	}
	radical := "sqrt(" + formatRat(positiveDiscriminant) + ")"
	if den.Cmp(big.NewRat(1, 1)) == 0 {
		return radical
	}
	return "(" + radical + ")/" + formatRat(den)
}

func dsolveExprTimesVar(expr, variable string) string {
	expr = strings.TrimSpace(expr)
	if expr == "" || expr == "1" {
		return variable
	}
	if expr == "-1" {
		return "-" + variable
	}
	if strings.ContainsAny(expr, " +-/*") {
		return "(" + expr + ")*" + variable
	}
	return expr + "*" + variable
}

func dsolveLinearCombinationBasis(basis []string) string {
	terms := make([]string, len(basis))
	for i, b := range basis {
		name := dsolveConst
		if i == 1 {
			name = dsolveConstTwo
		} else if i > 1 {
			name = fmt.Sprintf("C%d", i+1)
		}
		terms[i] = name + "*(" + b + ")"
	}
	return strings.Join(terms, " + ")
}

func dsolveExpRoot(r *big.Rat, variable string) string {
	if r.Sign() == 0 {
		return "1"
	}
	return "exp(" + dsolveCoeffTimesVar(r, variable) + ")"
}

func dsolveCoeffTimesVar(r *big.Rat, variable string) string {
	if r == nil {
		return variable
	}
	if r.Cmp(big.NewRat(1, 1)) == 0 {
		return variable
	}
	if r.Cmp(big.NewRat(-1, 1)) == 0 {
		return "-" + variable
	}
	return formatRat(r) + "*" + variable
}

func dsolveCharacteristicText(coeffs []*big.Rat, variable string) string {
	terms := make([]string, 0, len(coeffs))
	for order := len(coeffs) - 1; order >= 0; order-- {
		c := coeffs[order]
		if c == nil || c.Sign() == 0 {
			continue
		}
		base := "1"
		if order == 1 {
			base = "r"
		} else if order > 1 {
			base = fmt.Sprintf("r^%d", order)
		}
		term := formatRat(c)
		if base != "1" {
			if term == "1" {
				term = base
			} else if term == "-1" {
				term = "-" + base
			} else {
				term += "*" + base
			}
		}
		terms = append(terms, term)
	}
	if len(terms) == 0 {
		return "0"
	}
	return dsolveClean(strings.Join(terms, " + "), variable)
}

func dsolveSolveLinearNormalFormForUnknown(P, Q, variable, unknown string) (string, error) {
	intP, err := dsolveIntegrate(P, variable)
	if err != nil {
		return "", err
	}
	intP = dsolveStripConstant(intP, variable)
	mu := "1"
	if !symbolicIsZero(intP) {
		mu = "exp(" + intP + ")"
	}
	muQ, err := symbolicMul(mu, Q)
	if err != nil {
		return "", err
	}
	part, err := dsolveIntegrate(muQ, variable)
	if err != nil {
		return "", err
	}
	part = dsolveStripConstant(part, variable)
	return dsolveClean("("+part+" + "+dsolveConst+")/("+mu+")", variable), nil
}

func dsolveDerivativeRatio(M, N, variable string) string {
	negM := dsolveNegText(M, variable)
	out, err := symbolicDiv(negM, N)
	if err != nil {
		return "(-(" + M + "))/(" + N + ")"
	}
	return dsolveClean(out, variable)
}

func dsolveNegText(expr, variable string) string {
	out, err := symbolicNeg(expr)
	if err != nil {
		return "-(" + expr + ")"
	}
	return dsolveClean(out, variable)
}

func dsolveClean(expr, variable string) string {
	out, err := simplifyMultivariateExpr(expr)
	if err == nil && strings.TrimSpace(out) != "" {
		return strings.TrimSpace(out)
	}
	out, err = SimplifyString(expr, variable)
	if err == nil && strings.TrimSpace(out) != "" {
		return strings.TrimSpace(out)
	}
	return strings.TrimSpace(expr)
}

func dsolveStripConstant(expr, variable string) string {
	expr = strings.TrimSpace(expr)
	if parsed, err := parseStandaloneExpr(expr); err == nil {
		if stripped, changed := dsolveRemoveAdditiveIntegrationConstant(parsed); changed {
			return dsolveClean(ast.Format(stripped), variable)
		}
	}
	for _, suffix := range []string{" + C", "+ C", "+C"} {
		expr = strings.TrimSuffix(expr, suffix)
	}
	return strings.TrimSpace(expr)
}

func dsolveRemoveAdditiveIntegrationConstant(expr ast.Expr) (ast.Expr, bool) {
	switch n := expr.(type) {
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd:
			if dsolveIsIntegrationConstant(n.Left) {
				return cloneExprAST(n.Right), true
			}
			if dsolveIsIntegrationConstant(n.Right) {
				return cloneExprAST(n.Left), true
			}
			if left, changed := dsolveRemoveAdditiveIntegrationConstant(n.Left); changed {
				return ast.NewAdd(left, cloneExprAST(n.Right)), true
			}
			if right, changed := dsolveRemoveAdditiveIntegrationConstant(n.Right); changed {
				return ast.NewAdd(cloneExprAST(n.Left), right), true
			}
		case ast.BinarySub:
			if dsolveIsIntegrationConstant(n.Right) {
				return cloneExprAST(n.Left), true
			}
			if dsolveIsIntegrationConstant(n.Left) {
				return odeNegExpr(n.Right), true
			}
			if left, changed := dsolveRemoveAdditiveIntegrationConstant(n.Left); changed {
				return ast.NewSub(left, cloneExprAST(n.Right)), true
			}
			if right, changed := dsolveRemoveAdditiveIntegrationConstant(n.Right); changed {
				return ast.NewSub(cloneExprAST(n.Left), right), true
			}
		}
	}
	return expr, false
}

func dsolveIsIntegrationConstant(expr ast.Expr) bool {
	sym, ok := expr.(*ast.Symbol)
	return ok && sym != nil && sym.Name == "C"
}

func dsolveReplaceDependentCallString(expr, depName, variable string) string {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return expr
	}
	replaced := dsolveReplaceDependentCallAST(parsed, depName, variable)
	return dsolveClean(ast.Format(replaced), variable)
}

func dsolveReplaceDependentCallAST(expr ast.Expr, depName, variable string) ast.Expr {
	if call, ok := expr.(*ast.CallExpr); ok && isDependentAtom(call, depName, variable) {
		return ast.NewVariable(depName)
	}
	switch n := expr.(type) {
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, arg := range n.Args {
			args[i] = dsolveReplaceDependentCallAST(arg, depName, variable)
		}
		return ast.NewCall(n.Callee.Name, args...)
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: dsolveReplaceDependentCallAST(n.Left, depName, variable), Right: dsolveReplaceDependentCallAST(n.Right, depName, variable)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: dsolveReplaceDependentCallAST(n.Expr, depName, variable)}
	default:
		return cloneExprAST(expr)
	}
}

func dsolveSubstituteSymbolString(expr, symbol, replacement, variable string) (string, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	repl, err := parseStandaloneExpr(replacement)
	if err != nil {
		return "", err
	}
	out := substituteSymbolAST(parsed, symbol, repl)
	return dsolveClean(ast.Format(out), variable), nil
}

func dsolveSubstituteSymbolRawString(expr, symbol, replacement string) (string, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	repl, err := parseStandaloneExpr(replacement)
	if err != nil {
		return "", err
	}
	return ast.Format(substituteSymbolAST(parsed, symbol, repl)), nil
}

func dsolveFreshSymbol(expr, base string) string {
	name := base
	for strings.Contains(expr, name) {
		name += "_"
	}
	return name
}

func dsolveParseRat(raw string) (*big.Rat, bool) {
	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return nil, false
	}
	return evalNumericRat(parsed)
}

// dsolveReadEquation reads an equation in the unknown functions names of the variable t, as its
// residual, left side minus right side. y, y(t), y', y'(t), diff(y, t) and diff(y(t), t) are the
// notations; every caller that solves reads its equations here.
//
// A function that is still evaluated at anything other than t, as y(0) or y(t - 1) is, gives a
// dsolveElsewhereError. The solvers look for y and its derivatives at t only, so such a term
// would pass for a known coefficient or forcing term.
func dsolveReadEquation(equation string, names []string, variable string) (ast.Expr, error) {
	for _, name := range names {
		equation = dsolvePreprocessPrimeNotation(equation, name, variable)
	}
	residual, err := parseODEEquationToResidualAST(equation, variable)
	if err != nil {
		return nil, err
	}
	for _, name := range names {
		var found *ast.CallExpr
		holdsCall(residual, func(c *ast.CallExpr) bool {
			if c.Callee == nil || strings.TrimSpace(c.Callee.Name) != name || isDependentAtom(c, name, variable) {
				return false
			}
			found = c
			return true
		})
		if found != nil {
			return nil, dsolveElsewhereError{name: name, variable: variable, args: found.Args}
		}
	}
	return residual, nil
}

// dsolveElsewhereError declines an equation with the unknown function at another argument than its
// variable. The equation was read, so this is not an input error.
type dsolveElsewhereError struct {
	name, variable string
	args           []ast.Expr
}

func (e dsolveElsewhereError) Error() string {
	out := fmt.Sprintf("%s is evaluated at something other than %s", e.name, e.variable)
	if len(e.args) == 0 {
		return out
	}
	args := make([]string, len(e.args))
	for i, a := range e.args {
		args[i] = ast.Format(a)
	}
	return out + ": at " + strings.Join(args, ", ") + " (for a product, write the *)"
}

// dsolvePreprocessPrimeNotation writes y' and y'(t) as diff(y(t), t), and higher derivatives with
// their order. The argument belongs to the derivative: left behind, "(t)" would be read as a factor
// t. Any other argument is kept, y'(0) as diff(y(0), t), for dsolveReadEquation to decline.
func dsolvePreprocessPrimeNotation(raw, depName, variable string) string {
	var out strings.Builder
	for i := 0; i < len(raw); {
		if strings.HasPrefix(raw[i:], depName) && dsolveBoundaryBefore(raw, i) && dsolveIsFollowedByPrime(raw, i+len(depName)) {
			j := i + len(depName)
			count := 0
			for j < len(raw) && raw[j] == '\'' {
				count++
				j++
			}
			at := variable
			if inner, end, ok := dsolveArgumentAt(raw, j); ok {
				j = end
				if strings.TrimSpace(inner) != variable {
					at = dsolvePreprocessPrimeNotation(inner, depName, variable)
				}
			}
			if count == 1 {
				out.WriteString("diff(" + depName + "(" + at + "), " + variable + ")")
			} else {
				out.WriteString(fmt.Sprintf("diff(%s(%s), %s, %d)", depName, at, variable, count))
			}
			i = j
			continue
		}
		out.WriteByte(raw[i])
		i++
	}
	return out.String()
}

// dsolveArgumentAt is the text inside the parentheses that open at s[i], after white space, and the
// index after them. A space before them changes nothing, as in y (t), which the parser reads as a call.
func dsolveArgumentAt(s string, i int) (inner string, end int, ok bool) {
	for i < len(s) && strings.IndexByte(" \t\r\n", s[i]) >= 0 {
		i++
	}
	if i == len(s) || s[i] != '(' {
		return "", 0, false
	}
	depth := 0
	for j := i; j < len(s); j++ {
		switch s[j] {
		case '(':
			depth++
		case ')':
			if depth--; depth == 0 {
				return s[i+1 : j], j + 1, true
			}
		}
	}
	return "", 0, false
}

func dsolveBoundaryBefore(s string, i int) bool {
	if i == 0 {
		return true
	}
	ch := s[i-1]
	return !(ch == '_' || ch >= '0' && ch <= '9' || ch >= 'A' && ch <= 'Z' || ch >= 'a' && ch <= 'z')
}

func dsolveIsFollowedByPrime(s string, i int) bool {
	if i >= len(s) {
		return false
	}
	ch := s[i]
	return ch == '\''
}
