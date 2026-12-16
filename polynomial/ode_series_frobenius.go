package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// FrobeniusSolveString analyzes a second-order linear ODE at an ordinary or
// regular singular point and returns the local power-series/Frobenius data.
func FrobeniusSolveString(odeExpr, depVarRaw, variable, pointExpr, orderExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")

	depName, err := parseDependentFunctionName(depVarRaw, variable)
	if err != nil {
		return "", err
	}

	order, err := parseNonNegativeIntExpr(orderExpr, "series order")
	if err != nil {
		return "", err
	}

	pointAST, err := parseStandaloneExpr(pointExpr)
	if err != nil {
		return "", err
	}
	pointAST = normalizeStandaloneExpr(pointAST, variable)
	if containsVariable(pointAST, variable) {
		return "", fmt.Errorf("expansion point must be constant with respect to %s", variable)
	}

	odeAST, err := parseODEEquationToResidualAST(odeExpr, variable)
	if err != nil {
		return "", err
	}

	a2AST, a1AST, a0AST, freeAST, err := extractSecondOrderLinearODE(odeAST, depName, variable)
	if err != nil {
		return "", err
	}
	hasForcing := !odeExprIsZero(freeAST)
	forcingAST := zeroExprAST()
	if hasForcing {
		forcingAST = odeDivExpr(odeNegExpr(freeAST), a2AST)
	}

	a2RF, a2Builder, err := standaloneCoeffASTToRational(a2AST, variable)
	if err != nil {
		return "", fmt.Errorf("failed to parse y'' coefficient: %w", err)
	}
	if a2RF == nil || a2RF.IsZero() {
		return "", fmt.Errorf("equation is not genuinely second-order: y'' coefficient vanishes")
	}
	a1RF, a1Builder, err := standaloneCoeffASTToRational(a1AST, variable)
	if err != nil {
		return "", fmt.Errorf("failed to parse y' coefficient: %w", err)
	}
	a0RF, a0Builder, err := standaloneCoeffASTToRational(a0AST, variable)
	if err != nil {
		return "", fmt.Errorf("failed to parse y coefficient: %w", err)
	}
	if a1RF == nil {
		a1RF = NewRationalZero()
	}
	if a0RF == nil {
		a0RF = NewRationalZero()
	}

	pRF, err := a1RF.DivSafe(a2RF)
	if err != nil {
		return "", err
	}
	qRF, err := a0RF.DivSafe(a2RF)
	if err != nil {
		return "", err
	}
	pRF = pRF.Simplify()
	qRF = qRF.Simplify()

	outputBuilder := a2Builder
	if outputBuilder == nil {
		outputBuilder = a1Builder
	}
	if outputBuilder == nil {
		outputBuilder = a0Builder
	}

	combined := ast.NewAdd(odeAST, pointAST)
	shiftVar := chooseFreshAuxVar(combined, "t")
	shiftAST := ast.NewAdd(ast.NewVariable(shiftVar), pointAST)

	pShift, pShiftBuilder, err := parseStandaloneRational(ast.Format(substituteSymbolAST(rationalFuncToStandaloneAST(pRF, outputBuilder, variable), variable, shiftAST)), shiftVar)
	if err != nil {
		return "", fmt.Errorf("failed to shift normalized p coefficient: %w", err)
	}
	qShift, qShiftBuilder, err := parseStandaloneRational(ast.Format(substituteSymbolAST(rationalFuncToStandaloneAST(qRF, outputBuilder, variable), variable, shiftAST)), shiftVar)
	if err != nil {
		return "", fmt.Errorf("failed to shift normalized q coefficient: %w", err)
	}
	if pShift == nil {
		pShift = NewRationalZero()
	}
	if qShift == nil {
		qShift = NewRationalZero()
	}
	if !seriesBuilderHasConstantDerivation(pShiftBuilder) || !seriesBuilderHasConstantDerivation(qShiftBuilder) {
		return "", fmt.Errorf("frobenius_solve currently requires rational-function coefficients in %s", variable)
	}

	pCoeffs, err := shiftedRationalLaurentCoefficients(pShift, shiftVar, order)
	if err != nil {
		return "", fmt.Errorf("failed to expand normalized p coefficient: %w", err)
	}
	qCoeffs, err := shiftedRationalLaurentCoefficients(qShift, shiftVar, order)
	if err != nil {
		return "", fmt.Errorf("failed to expand normalized q coefficient: %w", err)
	}
	pMin := minLaurentExponent(pCoeffs)
	qMin := minLaurentExponent(qCoeffs)
	classification := classifySeriesODEPoint(pMin, qMin)

	var forcingCoeffs map[int]*RationalFunc
	var forcingBuilder *FieldBuilder
	if hasForcing {
		switch classification {
		case "ordinary point":
			forcingCoeffs, forcingBuilder, err = shiftedAnalyticTaylorCoefficients(forcingAST, variable, pointAST, shiftVar, order)
			if err != nil {
				return "", fmt.Errorf("failed to expand normalized forcing: %w", err)
			}
			if !seriesBuilderHasConstantDerivation(forcingBuilder) {
				return "", fmt.Errorf("frobenius_solve forcing series currently requires analytic coefficients at %s", pointExpr)
			}
		case "regular singular point":
			forcingCoeffs, forcingBuilder, err = shiftedRegularSingularForcingCoefficients(forcingAST, variable, pointAST, shiftVar, order)
			if err != nil {
				return "", fmt.Errorf("failed to expand normalized forcing: %w", err)
			}
			if minLaurentExponent(forcingCoeffs) < -2 {
				return "", fmt.Errorf("regular-singular forcing must have pole order at most 2 at %s", pointExpr)
			}
			if !seriesBuilderHasConstantDerivation(forcingBuilder) {
				return "", fmt.Errorf("frobenius_solve forcing series currently requires constant coefficients at %s", pointExpr)
			}
		default:
			forcingCoeffs, forcingBuilder, err = shiftedRegularSingularForcingCoefficients(forcingAST, variable, pointAST, shiftVar, order)
			if err != nil {
				return "", fmt.Errorf("failed to expand normalized forcing: %w", err)
			}
		}
	}

	lines := []string{
		"classification = " + classification,
		"normalized_p = " + formatRationalForODEOutput(pRF, outputBuilder, variable),
		"normalized_q = " + formatRationalForODEOutput(qRF, outputBuilder, variable),
	}
	if hasForcing {
		lines = append(lines, "normalized_forcing = "+simplifyStandaloneFormattedExpr(forcingAST, variable))
	}

	radiusText, knownRadius, err := odeRadiusLowerBound(pShift, qShift, shiftVar, pointAST)
	if err != nil {
		return "", err
	}
	if knownRadius {
		lines = append(lines, "radius_lower_bound = "+radiusText)
	} else {
		lines = append(lines, "radius_lower_bound = unknown")
	}

	base := formatSeriesBase(variable, pointAST)

	switch classification {
	case "ordinary point":
		pSeries := formatSeriesFromCoefficients(pCoeffs, base, pShiftBuilder, variable)
		qSeries := formatSeriesFromCoefficients(qCoeffs, base, qShiftBuilder, variable)
		lines = append(lines,
			"p_series = "+pSeries,
			"q_series = "+qSeries,
		)
		if hasForcing {
			lines = append(lines,
				"forcing_series = "+formatCanonicalSeriesFromCoefficients(forcingCoeffs, base, forcingBuilder, variable),
				"recurrence = (n+2)(n+1)a_(n+2) + sum_{k=0}^n p_(n-k)*(k+1)*a_(k+1) + sum_{k=0}^n q_(n-k)*a_k = r_n",
			)
		} else {
			lines = append(lines, "recurrence = (n+2)(n+1)a_(n+2) + sum_{k=0}^n p_(n-k)*(k+1)*a_(k+1) + sum_{k=0}^n q_(n-k)*a_k = 0")
		}

		basis1, err := ordinaryPointBasisSeries(pCoeffs, qCoeffs, outputBuilder, variable, base, order, NewRationalOne(), NewRationalZero())
		if err != nil {
			return "", err
		}
		basis2, err := ordinaryPointBasisSeries(pCoeffs, qCoeffs, outputBuilder, variable, base, order, NewRationalZero(), NewRationalOne())
		if err != nil {
			return "", err
		}
		lines = append(lines,
			"basis_1 = "+basis1,
			"basis_2 = "+basis2,
		)
		if hasForcing {
			particularBuilder := outputBuilder
			if particularBuilder == nil {
				particularBuilder = forcingBuilder
			}
			particular, err := ordinaryPointParticularSeries(pCoeffs, qCoeffs, forcingCoeffs, particularBuilder, variable, base, order)
			if err != nil {
				return "", err
			}
			lines = append(lines,
				"particular_series = "+particular,
				"general_local_solution = C1*("+basis1+") + C2*("+basis2+") + ("+particular+")",
			)
		}
		return strings.Join(lines, "\n"), nil

	case "regular singular point":
		shiftRF := NewRationalFunc(NewPolyVar(shiftVar), polyOne)
		bShift := shiftRF.Mul(pShift).Simplify()
		cShift := shiftRF.Mul(shiftRF).Mul(qShift).Simplify()
		bCoeffs, err := shiftedRationalLaurentCoefficients(bShift, shiftVar, order)
		if err != nil {
			return "", fmt.Errorf("failed to expand regular-singular b series: %w", err)
		}
		cCoeffs, err := shiftedRationalLaurentCoefficients(cShift, shiftVar, order)
		if err != nil {
			return "", fmt.Errorf("failed to expand regular-singular c series: %w", err)
		}

		bSeries := formatSeriesFromCoefficients(bCoeffs, base, pShiftBuilder, variable)
		cSeries := formatSeriesFromCoefficients(cCoeffs, base, qShiftBuilder, variable)
		lines = append(lines,
			"b_series = "+bSeries,
			"c_series = "+cSeries,
		)
		if hasForcing {
			lines = append(lines,
				"forcing_series = "+formatCanonicalSeriesFromCoefficients(forcingCoeffs, base, forcingBuilder, variable),
				"regular_singular_rhs_series = "+formatCanonicalSeriesFromCoefficients(regularSingularRHSCoefficients(forcingCoeffs, order), base, forcingBuilder, variable),
			)
		}

		b0RF := seriesCoeffAt(bCoeffs, 0)
		c0RF := seriesCoeffAt(cCoeffs, 0)
		b0AST := rationalFuncToStandaloneAST(b0RF, pShiftBuilder, variable)
		c0AST := rationalFuncToStandaloneAST(c0RF, qShiftBuilder, variable)

		rootData, err := solveIndicialRoots(b0RF, c0RF, b0AST, c0AST, variable)
		if err != nil {
			return "", err
		}

		lines = append(lines,
			"indicial = "+rootData.indicialText,
			"roots = ["+rootData.roots[0].text+", "+rootData.roots[1].text+"]",
			"recurrence = a_n(root) = -sum_{k=0}^{n-1}(((k+root)*b_(n-k) + c_(n-k))*a_k)/(((n+root)*(n+root-1)) + b_0*(n+root) + c_0), n>=1",
		)

		primary := choosePrimaryFrobeniusRoot(rootData)
		primaryBranch := computeFrobeniusBranch(primary.ast, bCoeffs, cCoeffs, pShiftBuilder, variable, order)
		lines = append(lines, "basis_1 = "+formatFrobeniusBranch(base, primary.text, primaryBranch.series, variable))

		logStatus := rootData.logStatus
		var secondaryText string

		if rootData.logStatus == "forced" || rootData.logStatus == "possible" {
			second, ok := buildReductionOfOrderSecondSolution(primary.ast, primary.text, primaryBranch.series, pCoeffs, outputBuilder, variable, base, order)
			if ok {
				secondaryText = second
				if rootData.logStatus == "possible" && !strings.Contains(second, "log(") {
					logStatus = "not indicated"
				} else if strings.Contains(second, "log(") {
					logStatus = "forced"
				}
			}
		}

		secondaryRoot := otherFrobeniusRoot(rootData, primary)
		if secondaryText == "" {
			secondaryBranch := computeFrobeniusBranch(secondaryRoot.ast, bCoeffs, cCoeffs, pShiftBuilder, variable, order)
			switch {
			case secondaryBranch.obstructed:
				secondaryText = "logarithmic branch required (scalar Frobenius recurrence obstructed at n=" + fmt.Sprintf("%d", secondaryBranch.obstructedAt) + ")"
				logStatus = "forced"
			default:
				secondaryText = formatFrobeniusBranch(base, secondaryRoot.text, secondaryBranch.series, variable)
			}
		}
		lines = append(lines,
			"log_term = "+logStatus,
			"basis_2 = "+secondaryText,
		)
		if hasForcing {
			particularBuilder := outputBuilder
			if particularBuilder == nil {
				particularBuilder = forcingBuilder
			}
			particular, resonant, err := regularSingularParticularSeries(bCoeffs, cCoeffs, forcingCoeffs, particularBuilder, variable, base, order)
			if err != nil {
				return "", err
			}
			if resonant != "" {
				lines = append(lines, "particular_series = unavailable ("+resonant+")")
			} else {
				lines = append(lines,
					"particular_recurrence = (n*(n-1)+b_0*n+c_0)*a_n + sum_{k=0}^{n-1}(k*b_(n-k)+c_(n-k))*a_k = R_n, where R_n=[(x-a)^2*r]_n",
					"particular_series = "+particular,
					"general_local_solution = C1*("+formatFrobeniusBranch(base, primary.text, primaryBranch.series, variable)+") + C2*("+secondaryText+") + ("+particular+")",
				)
			}
		}
		return strings.Join(lines, "\n"), nil

	default:
		lines = append(lines, "frobenius = unavailable (point is irregular singular)")
		return strings.Join(lines, "\n"), nil
	}
}

// ODESeriesString is a user-facing alias for FrobeniusSolveString.
func ODESeriesString(odeExpr, depVarRaw, variable, pointExpr, orderExpr string) (string, error) {
	return FrobeniusSolveString(odeExpr, depVarRaw, variable, pointExpr, orderExpr)
}

type odeLinearComponent struct {
	coeffs map[int]ast.Expr
	free   ast.Expr
}

type frobeniusRoot struct {
	text string
	ast  ast.Expr
	rat  *big.Rat
}

type frobeniusIndicialData struct {
	indicialText string
	roots        [2]frobeniusRoot
	logStatus    string
}

type frobeniusBranch struct {
	series       []ast.Expr
	obstructed   bool
	obstructedAt int
}

func parseDependentFunctionName(depVarRaw, variable string) (string, error) {
	parsed, err := parseStandaloneExpr(depVarRaw)
	if err != nil {
		return "", err
	}
	switch n := parsed.(type) {
	case *ast.Symbol:
		if n == nil || strings.TrimSpace(n.Name) == "" {
			return "", fmt.Errorf("dependent variable must be a symbol like y")
		}
		return n.Name, nil
	case *ast.CallExpr:
		if n == nil || n.Callee == nil || len(n.Args) != 1 {
			break
		}
		sym, ok := n.Args[0].(*ast.Symbol)
		if !ok || sym == nil || sym.Name != variable {
			return "", fmt.Errorf("dependent function call must be of the form y(%s)", variable)
		}
		if strings.TrimSpace(n.Callee.Name) == "" {
			return "", fmt.Errorf("dependent function name cannot be empty")
		}
		return n.Callee.Name, nil
	}
	return "", fmt.Errorf("dependent variable must be a symbol like y or a call like y(%s)", variable)
}

func parseODEEquationToResidualAST(raw, variable string) (ast.Expr, error) {
	raw = strings.TrimSpace(raw)
	if lhs, rhs, ok := splitTopLevelEquality(raw); ok {
		leftAST, err := parseStandaloneExpr(lhs)
		if err != nil {
			return nil, err
		}
		rightAST, err := parseStandaloneExpr(rhs)
		if err != nil {
			return nil, err
		}
		return normalizeStandaloneExpr(ast.NewSub(leftAST, rightAST), variable), nil
	}
	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return nil, err
	}
	return normalizeStandaloneExpr(parsed, variable), nil
}

func extractSecondOrderLinearODE(expr ast.Expr, depName, variable string) (ast.Expr, ast.Expr, ast.Expr, ast.Expr, error) {
	part, err := decomposeLinearODEExpr(expr, depName, variable)
	if err != nil {
		return nil, nil, nil, nil, err
	}
	if part.coeffs[2] == nil || odeExprIsZero(part.coeffs[2]) {
		return nil, nil, nil, nil, fmt.Errorf("frobenius_solve requires a second-order linear ODE in %s", depName)
	}
	return odeExprOrZero(part.coeffs[2]), odeExprOrZero(part.coeffs[1]), odeExprOrZero(part.coeffs[0]), odeExprOrZero(part.free), nil
}

func decomposeLinearODEExpr(expr ast.Expr, depName, variable string) (odeLinearComponent, error) {
	switch n := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol:
		if isDependentAtom(expr, depName, variable) {
			return odeLinearComponent{coeffs: map[int]ast.Expr{0: oneExprAST()}}, nil
		}
		return odeLinearComponent{free: cloneExprAST(expr)}, nil
	case *ast.CallExpr:
		if isDependentAtom(n, depName, variable) {
			return odeLinearComponent{coeffs: map[int]ast.Expr{0: oneExprAST()}}, nil
		}
		if base, order, ok := matchDiffCall(n, variable); ok && isDependentAtom(base, depName, variable) {
			if order < 0 || order > 2 {
				return odeLinearComponent{}, fmt.Errorf("frobenius_solve currently supports derivatives only up to order 2")
			}
			return odeLinearComponent{coeffs: map[int]ast.Expr{order: oneExprAST()}}, nil
		}
		if containsDependentReference(n, depName, variable) {
			return odeLinearComponent{}, fmt.Errorf("equation must be linear in %s and its derivatives", depName)
		}
		return odeLinearComponent{free: cloneExprAST(n)}, nil
	case *ast.UnaryExpr:
		part, err := decomposeLinearODEExpr(n.Expr, depName, variable)
		if err != nil {
			return odeLinearComponent{}, err
		}
		if n.Op == ast.UnaryMinus {
			return scaleLinearODEComponent(part, ast.NewNumberLiteral(big.NewRat(-1, 1))), nil
		}
		return part, nil
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd:
			left, err := decomposeLinearODEExpr(n.Left, depName, variable)
			if err != nil {
				return odeLinearComponent{}, err
			}
			right, err := decomposeLinearODEExpr(n.Right, depName, variable)
			if err != nil {
				return odeLinearComponent{}, err
			}
			return combineLinearODEComponents(left, right), nil
		case ast.BinarySub:
			left, err := decomposeLinearODEExpr(n.Left, depName, variable)
			if err != nil {
				return odeLinearComponent{}, err
			}
			right, err := decomposeLinearODEExpr(n.Right, depName, variable)
			if err != nil {
				return odeLinearComponent{}, err
			}
			return combineLinearODEComponents(left, scaleLinearODEComponent(right, ast.NewNumberLiteral(big.NewRat(-1, 1)))), nil
		case ast.BinaryMul:
			left, err := decomposeLinearODEExpr(n.Left, depName, variable)
			if err != nil {
				return odeLinearComponent{}, err
			}
			right, err := decomposeLinearODEExpr(n.Right, depName, variable)
			if err != nil {
				return odeLinearComponent{}, err
			}
			leftHasDep := linearComponentHasDependentTerms(left)
			rightHasDep := linearComponentHasDependentTerms(right)
			switch {
			case leftHasDep && rightHasDep:
				return odeLinearComponent{}, fmt.Errorf("equation must be linear in %s and its derivatives", depName)
			case leftHasDep:
				if right.free == nil {
					return odeLinearComponent{}, fmt.Errorf("equation must be linear in %s and its derivatives", depName)
				}
				return scaleLinearODEComponent(left, right.free), nil
			case rightHasDep:
				if left.free == nil {
					return odeLinearComponent{}, fmt.Errorf("equation must be linear in %s and its derivatives", depName)
				}
				return scaleLinearODEComponent(right, left.free), nil
			default:
				return odeLinearComponent{free: ast.NewMul(odeExprOrZero(left.free), odeExprOrZero(right.free))}, nil
			}
		case ast.BinaryDiv:
			left, err := decomposeLinearODEExpr(n.Left, depName, variable)
			if err != nil {
				return odeLinearComponent{}, err
			}
			right, err := decomposeLinearODEExpr(n.Right, depName, variable)
			if err != nil {
				return odeLinearComponent{}, err
			}
			if linearComponentHasDependentTerms(right) {
				return odeLinearComponent{}, fmt.Errorf("equation must be linear in %s and its derivatives", depName)
			}
			if right.free == nil {
				return odeLinearComponent{}, fmt.Errorf("invalid denominator in ODE decomposition")
			}
			return divideLinearODEComponent(left, right.free), nil
		case ast.BinaryPow:
			if containsDependentReference(n, depName, variable) {
				return odeLinearComponent{}, fmt.Errorf("equation must be linear in %s and its derivatives", depName)
			}
			return odeLinearComponent{free: cloneExprAST(n)}, nil
		default:
			if containsDependentReference(n, depName, variable) {
				return odeLinearComponent{}, fmt.Errorf("unsupported ODE form")
			}
			return odeLinearComponent{free: cloneExprAST(n)}, nil
		}
	default:
		if containsDependentReference(expr, depName, variable) {
			return odeLinearComponent{}, fmt.Errorf("unsupported ODE form")
		}
		return odeLinearComponent{free: cloneExprAST(expr)}, nil
	}
}

func isDependentAtom(expr ast.Expr, depName, variable string) bool {
	switch n := expr.(type) {
	case *ast.Symbol:
		return n != nil && n.Name == depName
	case *ast.CallExpr:
		if n == nil || n.Callee == nil || strings.TrimSpace(n.Callee.Name) != depName || len(n.Args) != 1 {
			return false
		}
		sym, ok := n.Args[0].(*ast.Symbol)
		return ok && sym != nil && sym.Name == variable
	default:
		return false
	}
}

func containsDependentReference(expr ast.Expr, depName, variable string) bool {
	if expr == nil {
		return false
	}
	if isDependentAtom(expr, depName, variable) {
		return true
	}
	if base, _, ok := matchDiffCall(expr, variable); ok && isDependentAtom(base, depName, variable) {
		return true
	}
	switch n := expr.(type) {
	case *ast.CallExpr:
		for _, arg := range n.Args {
			if containsDependentReference(arg, depName, variable) {
				return true
			}
		}
		return false
	case *ast.BinaryExpr:
		return containsDependentReference(n.Left, depName, variable) || containsDependentReference(n.Right, depName, variable)
	case *ast.UnaryExpr:
		return containsDependentReference(n.Expr, depName, variable)
	default:
		return false
	}
}

func linearComponentHasDependentTerms(part odeLinearComponent) bool {
	return len(part.coeffs) > 0
}

func combineLinearODEComponents(a, b odeLinearComponent) odeLinearComponent {
	out := odeLinearComponent{
		coeffs: make(map[int]ast.Expr),
		free:   odeAddExpr(a.free, b.free),
	}
	for order, coeff := range a.coeffs {
		out.coeffs[order] = cloneExprAST(coeff)
	}
	for order, coeff := range b.coeffs {
		out.coeffs[order] = odeAddExpr(out.coeffs[order], coeff)
	}
	return out
}

func scaleLinearODEComponent(part odeLinearComponent, factor ast.Expr) odeLinearComponent {
	out := odeLinearComponent{
		coeffs: make(map[int]ast.Expr, len(part.coeffs)),
	}
	for order, coeff := range part.coeffs {
		out.coeffs[order] = odeMulExpr(coeff, factor)
	}
	out.free = odeMulExpr(part.free, factor)
	return out
}

func divideLinearODEComponent(part odeLinearComponent, denom ast.Expr) odeLinearComponent {
	out := odeLinearComponent{
		coeffs: make(map[int]ast.Expr, len(part.coeffs)),
	}
	for order, coeff := range part.coeffs {
		out.coeffs[order] = odeDivExpr(coeff, denom)
	}
	out.free = odeDivExpr(part.free, denom)
	return out
}

func standaloneCoeffASTToRational(expr ast.Expr, variable string) (*RationalFunc, *FieldBuilder, error) {
	if expr == nil || odeExprIsZero(expr) {
		return NewRationalZero(), nil, nil
	}
	text := simplifyStandaloneFormattedExpr(expr, variable)
	return parseStandaloneRational(text, variable)
}

func shiftedRationalLaurentCoefficients(rf *RationalFunc, shiftVar string, order int) (map[int]*RationalFunc, error) {
	if rf == nil {
		return map[int]*RationalFunc{}, nil
	}
	numPoly, err := PolyMVToPolyOverFieldSafe(rf.Num, shiftVar)
	if err != nil {
		return nil, err
	}
	denPoly, err := PolyMVToPolyOverFieldSafe(rf.Den, shiftVar)
	if err != nil {
		return nil, err
	}
	return seriesLaurentCoefficients(numPoly, denPoly, order)
}

func shiftedAnalyticTaylorCoefficients(expr ast.Expr, variable string, point ast.Expr, shiftVar string, order int) (map[int]*RationalFunc, *FieldBuilder, error) {
	shifted := substituteSymbolAST(cloneExprAST(expr), variable, ast.NewAdd(ast.NewVariable(shiftVar), cloneExprAST(point)))
	shifted = normalizeStandaloneExpr(rewriteNeutralElements(shifted), shiftVar)

	if coeffs, ok := odeSeriesAffineExponentialTaylorCoefficients(shifted, shiftVar, order); ok {
		return coeffs, nil, nil
	}

	rf, builder, err := parseStandaloneRational(ast.Format(shifted), shiftVar)
	if err == nil && rf != nil && seriesBuilderHasConstantDerivation(builder) {
		coeffs, err := shiftedRationalLaurentCoefficients(rf, shiftVar, order)
		if err != nil {
			return nil, nil, err
		}
		if minLaurentExponent(coeffs) < 0 {
			return nil, nil, fmt.Errorf("forcing is not analytic at the expansion point")
		}
		return coeffs, builder, nil
	}

	series, ok, err := analyticTaylorSeriesAST(shifted, shiftVar, order)
	if err != nil {
		return nil, nil, err
	}
	if ok {
		return analyticSeriesASTToRationalCoefficients(series, shiftVar)
	}

	return nil, nil, fmt.Errorf("forcing series currently supports analytic rational terms, integer-power compositions, and exp/sin/cos/log analytic compositions in %s", variable)
}

func shiftedRegularSingularForcingCoefficients(expr ast.Expr, variable string, point ast.Expr, shiftVar string, order int) (map[int]*RationalFunc, *FieldBuilder, error) {
	if coeffs, builder, err := shiftedAnalyticTaylorCoefficients(expr, variable, point, shiftVar, order); err == nil {
		return coeffs, builder, nil
	}

	shifted := substituteSymbolAST(cloneExprAST(expr), variable, ast.NewAdd(ast.NewVariable(shiftVar), cloneExprAST(point)))
	shifted = normalizeStandaloneExpr(rewriteNeutralElements(shifted), shiftVar)
	rf, builder, err := parseStandaloneRational(ast.Format(shifted), shiftVar)
	if err != nil || rf == nil {
		if err != nil {
			return nil, nil, err
		}
		return nil, nil, fmt.Errorf("forcing is not a supported Laurent-rational expression")
	}
	if !seriesBuilderHasConstantDerivation(builder) {
		return nil, nil, fmt.Errorf("forcing coefficients are not constant in the shifted local variable")
	}
	coeffs, err := shiftedRationalLaurentCoefficients(rf, shiftVar, order)
	if err != nil {
		return nil, nil, err
	}
	return coeffs, builder, nil
}

func odeSeriesAffineExponentialTaylorCoefficients(expr ast.Expr, variable string, order int) (map[int]*RationalFunc, bool) {
	scale, rate, ok := dsolveMatchRationalTimesExpLinear(expr, variable)
	if !ok || scale == nil || rate == nil {
		return nil, false
	}

	coeffs := make(map[int]*RationalFunc)
	power := big.NewRat(1, 1)
	factorial := big.NewInt(1)
	for n := 0; n <= order; n++ {
		if n > 0 {
			power.Mul(power, rate)
			factorial.Mul(factorial, big.NewInt(int64(n)))
		}
		coeff := new(big.Rat).Mul(new(big.Rat).Set(scale), power)
		coeff.Quo(coeff, new(big.Rat).SetInt(factorial))
		if coeff.Sign() != 0 {
			coeffs[n] = NewRationalConst(coeff)
		}
	}
	return coeffs, true
}

func analyticSeriesASTToRationalCoefficients(series []ast.Expr, variable string) (map[int]*RationalFunc, *FieldBuilder, error) {
	builder := NewFieldBuilder(variable)
	coeffs := make(map[int]*RationalFunc)
	for n, coeffAST := range series {
		if coeffAST == nil || odeExprIsZero(coeffAST) {
			continue
		}
		coeffAST = normalizeStandaloneExpr(rewriteNeutralElements(coeffAST), variable)
		if odeExprIsZero(coeffAST) {
			continue
		}
		coeff, err := builder.BuildNormalized(coeffAST)
		if err != nil {
			return nil, nil, fmt.Errorf("forcing coefficient at order %d is undefined: %w", n, err)
		}
		if coeff == nil {
			continue
		}
		coeff = coeff.Simplify()
		if containsVarInRationalFunc(coeff, variable) {
			return nil, nil, fmt.Errorf("forcing coefficient at order %d still depends on %s", n, variable)
		}
		if !coeff.IsZero() {
			coeffs[n] = coeff
		}
	}
	return coeffs, builder, nil
}

func analyticTaylorSeriesAST(expr ast.Expr, variable string, order int) ([]ast.Expr, bool, error) {
	if order < 0 {
		return nil, false, fmt.Errorf("series order must be nonnegative")
	}
	switch e := expr.(type) {
	case *ast.NumberLiteral:
		return odeSeriesASTConst(cloneExprAST(e), order), true, nil
	case *ast.Symbol:
		if e == nil {
			return nil, false, nil
		}
		if e.Name == variable {
			out := odeSeriesASTZero(order)
			if order >= 1 {
				out[1] = oneExprAST()
			}
			return out, true, nil
		}
		return odeSeriesASTConst(cloneExprAST(e), order), true, nil
	case *ast.UnaryExpr:
		if e == nil {
			return nil, false, nil
		}
		inner, ok, err := analyticTaylorSeriesAST(e.Expr, variable, order)
		if err != nil || !ok {
			return nil, ok, err
		}
		switch e.Op {
		case ast.UnaryPlus:
			return inner, true, nil
		case ast.UnaryMinus:
			return odeSeriesASTNeg(inner), true, nil
		default:
			return nil, false, nil
		}
	case *ast.BinaryExpr:
		return analyticTaylorBinarySeriesAST(e, variable, order)
	case *ast.CallExpr:
		return analyticTaylorCallSeriesAST(e, variable, order)
	default:
		return nil, false, nil
	}
}

func analyticTaylorBinarySeriesAST(e *ast.BinaryExpr, variable string, order int) ([]ast.Expr, bool, error) {
	if e == nil {
		return nil, false, nil
	}
	left, okL, err := analyticTaylorSeriesAST(e.Left, variable, order)
	if err != nil || !okL {
		return nil, okL, err
	}
	right, okR, err := analyticTaylorSeriesAST(e.Right, variable, order)
	if err != nil || !okR {
		return nil, okR, err
	}
	switch e.Op {
	case ast.BinaryAdd:
		return odeSeriesASTAdd(left, right, order), true, nil
	case ast.BinarySub:
		return odeSeriesASTSub(left, right, order), true, nil
	case ast.BinaryMul:
		return multiplySeriesAST(left, right, order), true, nil
	case ast.BinaryDiv:
		inv, ok := invertAnalyticSeriesASTAnyConstant(right, order, variable)
		if !ok {
			return nil, false, nil
		}
		return multiplySeriesAST(left, inv, order), true, nil
	case ast.BinaryPow:
		expRat, ok := evalNumericRat(e.Right)
		if !ok || expRat == nil || !expRat.IsInt() {
			return nil, false, nil
		}
		if !expRat.Num().IsInt64() {
			return nil, false, nil
		}
		power := int(expRat.Num().Int64())
		powered, ok := powAnalyticSeriesAST(left, power, order, variable)
		if !ok {
			return nil, false, nil
		}
		return powered, true, nil
	default:
		return nil, false, nil
	}
}

func analyticTaylorCallSeriesAST(call *ast.CallExpr, variable string, order int) ([]ast.Expr, bool, error) {
	if call == nil || len(call.Args) != 1 || call.Callee == nil {
		return nil, false, nil
	}
	arg, ok, err := analyticTaylorSeriesAST(call.Args[0], variable, order)
	if err != nil || !ok {
		return nil, ok, err
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	switch name {
	case "exp":
		return expAnalyticSeriesASTAnyConstant(arg, order, variable)
	case "sin":
		return sinAnalyticSeriesAST(arg, order, variable)
	case "cos":
		return cosAnalyticSeriesAST(arg, order, variable)
	case "log", "ln":
		return logAnalyticSeriesASTAnyConstant(arg, order, variable)
	default:
		return nil, false, nil
	}
}

func odeSeriesASTZero(order int) []ast.Expr {
	out := make([]ast.Expr, order+1)
	for i := range out {
		out[i] = zeroExprAST()
	}
	return out
}

func odeSeriesASTConst(expr ast.Expr, order int) []ast.Expr {
	out := odeSeriesASTZero(order)
	out[0] = cloneExprAST(expr)
	return out
}

func odeSeriesASTNeg(a []ast.Expr) []ast.Expr {
	out := make([]ast.Expr, len(a))
	for i := range a {
		out[i] = odeNegExpr(a[i])
	}
	return out
}

func odeSeriesASTAdd(a, b []ast.Expr, order int) []ast.Expr {
	out := odeSeriesASTZero(order)
	for i := 0; i <= order; i++ {
		out[i] = odeAddExpr(odeSeriesASTAt(a, i), odeSeriesASTAt(b, i))
	}
	return out
}

func odeSeriesASTSub(a, b []ast.Expr, order int) []ast.Expr {
	out := odeSeriesASTZero(order)
	for i := 0; i <= order; i++ {
		out[i] = odeSubExpr(odeSeriesASTAt(a, i), odeSeriesASTAt(b, i))
	}
	return out
}

func odeSeriesASTAt(series []ast.Expr, n int) ast.Expr {
	if n < 0 || n >= len(series) || series[n] == nil {
		return zeroExprAST()
	}
	return series[n]
}

func invertAnalyticSeriesASTAnyConstant(series []ast.Expr, order int, variable string) ([]ast.Expr, bool) {
	series = normalizeSeriesAST(series, order)
	c0 := series[0]
	if odeExprIsZero(c0) {
		return nil, false
	}
	out := odeSeriesASTZero(order)
	out[0] = odeDivExpr(oneExprAST(), c0)
	for n := 1; n <= order; n++ {
		sum := zeroExprAST()
		for k := 1; k <= n; k++ {
			if odeExprIsZero(series[k]) || odeExprIsZero(out[n-k]) {
				continue
			}
			sum = odeAddExpr(sum, odeMulExpr(series[k], out[n-k]))
		}
		out[n] = odeDivExpr(odeNegExpr(sum), c0)
		out[n] = normalizeStandaloneExpr(rewriteNeutralElements(out[n]), variable)
	}
	return out, true
}

func powAnalyticSeriesAST(series []ast.Expr, power, order int, variable string) ([]ast.Expr, bool) {
	if power == 0 {
		return odeSeriesASTConst(oneExprAST(), order), true
	}
	if power < 0 {
		inv, ok := invertAnalyticSeriesASTAnyConstant(series, order, variable)
		if !ok {
			return nil, false
		}
		series = inv
		power = -power
	}
	out := odeSeriesASTConst(oneExprAST(), order)
	base := normalizeSeriesAST(series, order)
	for power > 0 {
		if power%2 == 1 {
			out = multiplySeriesAST(out, base, order)
		}
		power /= 2
		if power > 0 {
			base = multiplySeriesAST(base, base, order)
		}
	}
	return out, true
}

func expAnalyticSeriesASTAnyConstant(series []ast.Expr, order int, variable string) ([]ast.Expr, bool, error) {
	series = normalizeSeriesAST(series, order)
	c0 := cloneExprAST(series[0])
	zeroConstantSeries := normalizeSeriesAST(series, order)
	zeroConstantSeries[0] = zeroExprAST()
	expZero, ok := expSeriesAST(zeroConstantSeries, order, variable)
	if !ok {
		return nil, false, nil
	}
	if odeExprIsZero(c0) {
		return expZero, true, nil
	}
	return scaleSeriesAST(expZero, ast.NewCall("exp", c0)), true, nil
}

func sinAnalyticSeriesAST(series []ast.Expr, order int, variable string) ([]ast.Expr, bool, error) {
	series = normalizeSeriesAST(series, order)
	c0 := cloneExprAST(series[0])
	zeroConstantSeries := normalizeSeriesAST(series, order)
	zeroConstantSeries[0] = zeroExprAST()
	sinZero, cosZero := sinCosZeroConstantSeriesAST(zeroConstantSeries, order)
	if odeExprIsZero(c0) {
		return sinZero, true, nil
	}
	left := scaleSeriesAST(cosZero, ast.NewCall("sin", c0))
	right := scaleSeriesAST(sinZero, ast.NewCall("cos", c0))
	return odeSeriesASTAdd(left, right, order), true, nil
}

func cosAnalyticSeriesAST(series []ast.Expr, order int, variable string) ([]ast.Expr, bool, error) {
	series = normalizeSeriesAST(series, order)
	c0 := cloneExprAST(series[0])
	zeroConstantSeries := normalizeSeriesAST(series, order)
	zeroConstantSeries[0] = zeroExprAST()
	sinZero, cosZero := sinCosZeroConstantSeriesAST(zeroConstantSeries, order)
	if odeExprIsZero(c0) {
		return cosZero, true, nil
	}
	left := scaleSeriesAST(cosZero, ast.NewCall("cos", c0))
	right := scaleSeriesAST(sinZero, ast.NewCall("sin", c0))
	return odeSeriesASTSub(left, right, order), true, nil
}

func sinCosZeroConstantSeriesAST(series []ast.Expr, order int) ([]ast.Expr, []ast.Expr) {
	series = normalizeSeriesAST(series, order)
	sinSeries := odeSeriesASTZero(order)
	cosSeries := odeSeriesASTZero(order)
	sinSeries[0] = zeroExprAST()
	cosSeries[0] = oneExprAST()
	for n := 1; n <= order; n++ {
		sinSum := zeroExprAST()
		cosSum := zeroExprAST()
		for k := 1; k <= n; k++ {
			if !odeExprIsZero(series[k]) {
				weightedArg := odeMulExpr(ast.NewNumberLiteral(big.NewRat(int64(k), 1)), series[k])
				if !odeExprIsZero(cosSeries[n-k]) {
					sinSum = odeAddExpr(sinSum, odeMulExpr(weightedArg, cosSeries[n-k]))
				}
				if !odeExprIsZero(sinSeries[n-k]) {
					cosSum = odeAddExpr(cosSum, odeMulExpr(weightedArg, sinSeries[n-k]))
				}
			}
		}
		sinSeries[n] = odeDivExpr(sinSum, ast.NewNumberLiteral(big.NewRat(int64(n), 1)))
		cosSeries[n] = odeDivExpr(odeNegExpr(cosSum), ast.NewNumberLiteral(big.NewRat(int64(n), 1)))
	}
	return sinSeries, cosSeries
}

func logAnalyticSeriesASTAnyConstant(series []ast.Expr, order int, variable string) ([]ast.Expr, bool, error) {
	series = normalizeSeriesAST(series, order)
	c0 := cloneExprAST(series[0])
	if odeExprIsZero(c0) {
		return nil, false, nil
	}
	u := odeSeriesASTZero(order)
	for n := 1; n <= order; n++ {
		u[n] = odeDivExpr(series[n], c0)
	}
	out := odeSeriesASTZero(order)
	if !symbolicIsOne(simplifyStandaloneFormattedExpr(c0, variable)) {
		out[0] = ast.NewCall("log", c0)
	}
	power := odeSeriesASTConst(oneExprAST(), order)
	for m := 1; m <= order; m++ {
		power = multiplySeriesAST(power, u, order)
		coeff := big.NewRat(1, int64(m))
		if m%2 == 0 {
			coeff.Neg(coeff)
		}
		scaled := scaleSeriesAST(power, ast.NewNumberLiteral(coeff))
		out = odeSeriesASTAdd(out, scaled, order)
	}
	return out, true, nil
}

func minLaurentExponent(coeffs map[int]*RationalFunc) int {
	if len(coeffs) == 0 {
		return 0
	}
	minExp := 0
	found := false
	for exp, coeff := range coeffs {
		if coeff == nil || coeff.IsZero() {
			continue
		}
		if !found || exp < minExp {
			minExp = exp
			found = true
		}
	}
	if !found {
		return 0
	}
	return minExp
}

func classifySeriesODEPoint(pMin, qMin int) string {
	switch {
	case pMin >= 0 && qMin >= 0:
		return "ordinary point"
	case pMin >= -1 && qMin >= -2:
		return "regular singular point"
	default:
		return "irregular singular point"
	}
}

func ordinaryPointBasisSeries(pCoeffs, qCoeffs map[int]*RationalFunc, builder *FieldBuilder, variable, base string, order int, a0, a1 *RationalFunc) (string, error) {
	coeffMap, err := ordinaryPointSeriesCoefficients(pCoeffs, qCoeffs, nil, order, a0, a1)
	if err != nil {
		return "", err
	}
	return formatCanonicalSeriesFromCoefficients(coeffMap, base, builder, variable), nil
}

func ordinaryPointParticularSeries(pCoeffs, qCoeffs, forcingCoeffs map[int]*RationalFunc, builder *FieldBuilder, variable, base string, order int) (string, error) {
	coeffMap, err := ordinaryPointSeriesCoefficients(pCoeffs, qCoeffs, forcingCoeffs, order, NewRationalZero(), NewRationalZero())
	if err != nil {
		return "", err
	}
	return formatCanonicalSeriesFromCoefficients(coeffMap, base, builder, variable), nil
}

func ordinaryPointSeriesCoefficients(pCoeffs, qCoeffs, forcingCoeffs map[int]*RationalFunc, order int, a0, a1 *RationalFunc) (map[int]*RationalFunc, error) {
	coeffs := make([]*RationalFunc, order+1)
	for i := range coeffs {
		coeffs[i] = NewRationalZero()
	}
	if order >= 0 {
		coeffs[0] = a0.Simplify()
	}
	if order >= 1 {
		coeffs[1] = a1.Simplify()
	}
	for n := 0; n+2 <= order; n++ {
		sum := NewRationalZero()
		for k := 0; k <= n; k++ {
			pTerm := seriesCoeffAt(pCoeffs, n-k)
			if pTerm != nil && !pTerm.IsZero() {
				sum = sum.Add(pTerm.Mul(NewRationalConst(big.NewRat(int64(k+1), 1))).Mul(coeffs[k+1])).Simplify()
			}
			qTerm := seriesCoeffAt(qCoeffs, n-k)
			if qTerm != nil && !qTerm.IsZero() {
				sum = sum.Add(qTerm.Mul(coeffs[k])).Simplify()
			}
		}
		denom := NewRationalConst(big.NewRat(int64((n+2)*(n+1)), 1))
		rhs := seriesCoeffAt(forcingCoeffs, n)
		next, err := rhs.Sub(sum).DivSafe(denom)
		if err != nil {
			return nil, err
		}
		coeffs[n+2] = next.Simplify()
	}
	coeffMap := make(map[int]*RationalFunc)
	for n, coeff := range coeffs {
		if coeff == nil || coeff.IsZero() {
			continue
		}
		coeffMap[n] = coeff
	}
	return coeffMap, nil
}

func regularSingularRHSCoefficients(forcingCoeffs map[int]*RationalFunc, order int) map[int]*RationalFunc {
	rhs := make(map[int]*RationalFunc)
	for exp, coeff := range forcingCoeffs {
		if coeff == nil || coeff.IsZero() {
			continue
		}
		shiftedExp := exp + 2
		if shiftedExp < 0 || shiftedExp > order {
			continue
		}
		rhs[shiftedExp] = coeff
	}
	return rhs
}

func regularSingularParticularSeries(bCoeffs, cCoeffs, forcingCoeffs map[int]*RationalFunc, builder *FieldBuilder, variable, base string, order int) (string, string, error) {
	coeffs := make([]*RationalFunc, order+1)
	for i := range coeffs {
		coeffs[i] = NewRationalZero()
	}
	rhsCoeffs := regularSingularRHSCoefficients(forcingCoeffs, order)
	b0 := seriesCoeffAt(bCoeffs, 0)
	c0 := seriesCoeffAt(cCoeffs, 0)

	for n := 0; n <= order; n++ {
		sum := NewRationalZero()
		for k := 0; k <= n-1; k++ {
			if coeffs[k] == nil || coeffs[k].IsZero() {
				continue
			}
			bTerm := seriesCoeffAt(bCoeffs, n-k)
			cTerm := seriesCoeffAt(cCoeffs, n-k)
			inner := cTerm
			if bTerm != nil && !bTerm.IsZero() && k != 0 {
				inner = inner.Add(bTerm.Mul(NewRationalConst(big.NewRat(int64(k), 1)))).Simplify()
			}
			if inner != nil && !inner.IsZero() {
				sum = sum.Add(inner.Mul(coeffs[k])).Simplify()
			}
		}

		rhs := seriesCoeffAt(rhsCoeffs, n)
		nRat := NewRationalConst(big.NewRat(int64(n), 1))
		denom := NewRationalConst(big.NewRat(int64(n*(n-1)), 1)).
			Add(b0.Mul(nRat)).
			Add(c0).
			Simplify()
		numer := rhs.Sub(sum).Simplify()
		if denom.IsZero() {
			if numer.IsZero() {
				coeffs[n] = NewRationalZero()
				continue
			}
			return "", fmt.Sprintf("resonance at n=%d requires logarithmic/compatibility handling", n), nil
		}
		next, err := numer.DivSafe(denom)
		if err != nil {
			return "", "", err
		}
		coeffs[n] = next.Simplify()
	}

	coeffMap := make(map[int]*RationalFunc)
	for n, coeff := range coeffs {
		if coeff == nil || coeff.IsZero() {
			continue
		}
		coeffMap[n] = coeff
	}
	return formatCanonicalSeriesFromCoefficients(coeffMap, base, builder, variable), "", nil
}

func solveIndicialRoots(b0RF, c0RF *RationalFunc, b0AST, c0AST ast.Expr, variable string) (*frobeniusIndicialData, error) {
	rSym := &ast.Symbol{Name: "r"}
	bMinusOne := odeSubExpr(b0AST, oneExprAST())
	indicialAST := odeAddExpr(odeAddExpr(ast.NewPower(cloneExprAST(rSym), ast.NewNumberLiteral(big.NewRat(2, 1))), odeMulExpr(cloneExprAST(bMinusOne), cloneExprAST(rSym))), c0AST)
	indicialText := simplifyStandaloneFormattedExpr(indicialAST, variable)

	data := &frobeniusIndicialData{indicialText: indicialText}

	b0Rat := rationalFuncToConstRat(b0RF)
	c0Rat := rationalFuncToConstRat(c0RF)
	if b0Rat != nil && c0Rat != nil {
		B := new(big.Rat).Sub(new(big.Rat).Set(b0Rat), big.NewRat(1, 1))
		D := new(big.Rat).Sub(new(big.Rat).Mul(new(big.Rat).Set(B), new(big.Rat).Set(B)), new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Set(c0Rat)))
		if D.Sign() == 0 {
			root := new(big.Rat).Quo(new(big.Rat).Neg(B), big.NewRat(2, 1))
			rootText := root.RatString()
			rootAST, err := parseStandaloneExpr(rootText)
			if err != nil {
				return nil, err
			}
			data.roots[0] = frobeniusRoot{text: rootText, ast: rootAST, rat: root}
			data.roots[1] = frobeniusRoot{text: rootText, ast: cloneExprAST(rootAST), rat: new(big.Rat).Set(root)}
			data.logStatus = "forced"
			return data, nil
		}
		if dRoot, ok := perfectSquareRat(D); ok {
			root1 := new(big.Rat).Quo(new(big.Rat).Add(new(big.Rat).Neg(B), dRoot), big.NewRat(2, 1))
			root2 := new(big.Rat).Quo(new(big.Rat).Sub(new(big.Rat).Neg(B), dRoot), big.NewRat(2, 1))
			if root2.Cmp(root1) > 0 {
				root1, root2 = root2, root1
			}
			root1AST, err := parseStandaloneExpr(root1.RatString())
			if err != nil {
				return nil, err
			}
			root2AST, err := parseStandaloneExpr(root2.RatString())
			if err != nil {
				return nil, err
			}
			data.roots[0] = frobeniusRoot{text: root1.RatString(), ast: root1AST, rat: root1}
			data.roots[1] = frobeniusRoot{text: root2.RatString(), ast: root2AST, rat: root2}
			diff := new(big.Rat).Sub(new(big.Rat).Set(root1), new(big.Rat).Set(root2))
			switch {
			case diff.Sign() == 0:
				data.logStatus = "forced"
			case diff.IsInt():
				if diff.Num().Cmp(big.NewInt(0)) > 0 {
					data.logStatus = "possible"
				} else {
					data.logStatus = "not indicated"
				}
			default:
				data.logStatus = "not indicated"
			}
			return data, nil
		}
		BText := B.RatString()
		DText := D.RatString()
		root1Text := "((-" + BText + ") + sqrt(" + DText + "))/2"
		root2Text := "((-" + BText + ") - sqrt(" + DText + "))/2"
		root1AST, err := parseStandaloneExpr(root1Text)
		if err != nil {
			return nil, err
		}
		root2AST, err := parseStandaloneExpr(root2Text)
		if err != nil {
			return nil, err
		}
		data.roots[0] = frobeniusRoot{text: simplifyStandaloneFormattedExpr(root1AST, variable), ast: root1AST}
		data.roots[1] = frobeniusRoot{text: simplifyStandaloneFormattedExpr(root2AST, variable), ast: root2AST}
		data.logStatus = "not indicated"
		return data, nil
	}

	discriminantAST := odeSubExpr(odeMulExpr(cloneExprAST(bMinusOne), cloneExprAST(bMinusOne)), odeMulExpr(ast.NewNumberLiteral(big.NewRat(4, 1)), c0AST))
	discriminantText := simplifyStandaloneFormattedExpr(discriminantAST, variable)
	root1AST := odeDivExpr(odeAddExpr(odeNegExpr(cloneExprAST(bMinusOne)), ast.NewCall("sqrt", cloneExprAST(discriminantAST))), ast.NewNumberLiteral(big.NewRat(2, 1)))
	root2AST := odeDivExpr(odeSubExpr(odeNegExpr(cloneExprAST(bMinusOne)), ast.NewCall("sqrt", cloneExprAST(discriminantAST))), ast.NewNumberLiteral(big.NewRat(2, 1)))
	data.roots[0] = frobeniusRoot{text: simplifyStandaloneFormattedExpr(root1AST, variable), ast: root1AST}
	data.roots[1] = frobeniusRoot{text: simplifyStandaloneFormattedExpr(root2AST, variable), ast: root2AST}
	if discriminantText == "0" {
		data.logStatus = "forced"
	} else {
		data.logStatus = "parameter-dependent"
	}
	return data, nil
}

func choosePrimaryFrobeniusRoot(data *frobeniusIndicialData) frobeniusRoot {
	if data == nil {
		return frobeniusRoot{text: "0", ast: zeroExprAST(), rat: big.NewRat(0, 1)}
	}
	if data.roots[0].rat != nil && data.roots[1].rat != nil && data.roots[1].rat.Cmp(data.roots[0].rat) > 0 {
		return data.roots[1]
	}
	return data.roots[0]
}

func otherFrobeniusRoot(data *frobeniusIndicialData, chosen frobeniusRoot) frobeniusRoot {
	if data == nil {
		return chosen
	}
	if data.roots[0].text == chosen.text && ((data.roots[0].rat == nil && chosen.rat == nil) || (data.roots[0].rat != nil && chosen.rat != nil && data.roots[0].rat.Cmp(chosen.rat) == 0)) {
		return data.roots[1]
	}
	return data.roots[0]
}

func computeFrobeniusBranch(root ast.Expr, bCoeffs, cCoeffs map[int]*RationalFunc, builder *FieldBuilder, variable string, order int) frobeniusBranch {
	series := make([]ast.Expr, order+1)
	series[0] = oneExprAST()
	for n := 1; n <= order; n++ {
		sum := zeroExprAST()
		for k := 0; k <= n-1; k++ {
			aK := odeExprOrZero(series[k])
			bTerm := rationalFuncToStandaloneAST(seriesCoeffAt(bCoeffs, n-k), builder, variable)
			cTerm := rationalFuncToStandaloneAST(seriesCoeffAt(cCoeffs, n-k), builder, variable)
			kPlusRoot := odeAddExpr(ast.NewNumberLiteral(big.NewRat(int64(k), 1)), root)
			inner := odeAddExpr(odeMulExpr(kPlusRoot, bTerm), cTerm)
			sum = odeAddExpr(sum, odeMulExpr(inner, aK))
		}
		nPlusRoot := odeAddExpr(ast.NewNumberLiteral(big.NewRat(int64(n), 1)), root)
		denom := odeAddExpr(
			odeAddExpr(
				odeMulExpr(nPlusRoot, odeSubExpr(cloneExprAST(nPlusRoot), oneExprAST())),
				odeMulExpr(rationalFuncToStandaloneAST(seriesCoeffAt(bCoeffs, 0), builder, variable), cloneExprAST(nPlusRoot)),
			),
			rationalFuncToStandaloneAST(seriesCoeffAt(cCoeffs, 0), builder, variable),
		)
		if odeExprIsZero(denom) {
			if odeExprIsZero(sum) {
				series[n] = zeroExprAST()
				continue
			}
			return frobeniusBranch{
				series:       series,
				obstructed:   true,
				obstructedAt: n,
			}
		}
		series[n] = odeDivExpr(odeNegExpr(sum), denom)
	}
	return frobeniusBranch{series: series}
}

func buildReductionOfOrderSecondSolution(root ast.Expr, rootText string, primarySeries []ast.Expr, pCoeffs map[int]*RationalFunc, builder *FieldBuilder, variable, base string, order int) (string, bool) {
	pResidue := rationalFuncToStandaloneAST(seriesCoeffAt(pCoeffs, -1), builder, variable)
	alpha := odeSubExpr(oneExprAST(), odeAddExpr(pResidue, odeMulExpr(ast.NewNumberLiteral(big.NewRat(2, 1)), root)))

	sSeries := normalizeSeriesAST(primarySeries, order)
	if len(sSeries) == 0 || odeExprIsZero(sSeries[0]) {
		return "", false
	}

	invS, ok := invertAnalyticSeriesAST(sSeries, order, variable)
	if !ok {
		return "", false
	}
	invS2 := multiplySeriesAST(invS, invS, order)

	fSeries := make([]ast.Expr, order+1)
	fSeries[0] = zeroExprAST()
	for j := 0; j < order; j++ {
		pj := rationalFuncToStandaloneAST(seriesCoeffAt(pCoeffs, j), builder, variable)
		if odeExprIsZero(pj) {
			continue
		}
		fSeries[j+1] = odeDivExpr(odeNegExpr(pj), ast.NewNumberLiteral(big.NewRat(int64(j+1), 1)))
	}
	expSeries, ok := expSeriesAST(fSeries, order, variable)
	if !ok {
		return "", false
	}
	uSeries := multiplySeriesAST(expSeries, invS2, order)

	vSeries := make([]ast.Expr, order+1)
	logCoeff := zeroExprAST()
	logFound := false
	for n := 0; n <= order; n++ {
		if odeExprIsZero(uSeries[n]) {
			continue
		}
		denom := odeAddExpr(alpha, ast.NewNumberLiteral(big.NewRat(int64(n), 1)))
		if odeExprIsZero(denom) {
			logCoeff = odeAddExpr(logCoeff, uSeries[n])
			logFound = true
			continue
		}
		vSeries[n] = odeDivExpr(uSeries[n], denom)
	}

	regularSeries := multiplySeriesAST(sSeries, vSeries, order)
	secondRoot := odeAddExpr(root, alpha)
	secondRootText := simplifyStandaloneFormattedExpr(secondRoot, variable)
	regularText := formatFrobeniusBranch(base, secondRootText, regularSeries, variable)
	if !logFound || odeExprIsZero(logCoeff) {
		return regularText, true
	}
	logSeries := scaleSeriesAST(sSeries, logCoeff)
	logPart := formatFrobeniusLogBranch(base, rootText, logSeries, variable)
	if regularText == "0" {
		return logPart, true
	}
	return logPart + " + " + regularText, true
}

func normalizeSeriesAST(series []ast.Expr, order int) []ast.Expr {
	out := make([]ast.Expr, order+1)
	for i := 0; i <= order; i++ {
		if i < len(series) && series[i] != nil {
			out[i] = cloneExprAST(series[i])
		} else {
			out[i] = zeroExprAST()
		}
	}
	return out
}

func invertAnalyticSeriesAST(series []ast.Expr, order int, variable string) ([]ast.Expr, bool) {
	if len(series) == 0 || odeExprIsZero(series[0]) {
		return nil, false
	}
	if simplifyStandaloneFormattedExpr(series[0], variable) != "1" {
		return nil, false
	}
	out := make([]ast.Expr, order+1)
	out[0] = oneExprAST()
	for n := 1; n <= order; n++ {
		sum := zeroExprAST()
		for k := 1; k <= n; k++ {
			if odeExprIsZero(series[k]) || odeExprIsZero(out[n-k]) {
				continue
			}
			sum = odeAddExpr(sum, odeMulExpr(series[k], out[n-k]))
		}
		out[n] = odeNegExpr(sum)
	}
	return out, true
}

func expSeriesAST(series []ast.Expr, order int, variable string) ([]ast.Expr, bool) {
	if len(series) == 0 {
		return nil, false
	}
	if !odeExprIsZero(series[0]) {
		return nil, false
	}
	out := make([]ast.Expr, order+1)
	out[0] = oneExprAST()
	for n := 1; n <= order; n++ {
		sum := zeroExprAST()
		for k := 1; k <= n; k++ {
			if odeExprIsZero(series[k]) || odeExprIsZero(out[n-k]) {
				continue
			}
			term := odeMulExpr(ast.NewNumberLiteral(big.NewRat(int64(k), 1)), odeMulExpr(series[k], out[n-k]))
			sum = odeAddExpr(sum, term)
		}
		out[n] = odeDivExpr(sum, ast.NewNumberLiteral(big.NewRat(int64(n), 1)))
	}
	return out, true
}

func multiplySeriesAST(a, b []ast.Expr, order int) []ast.Expr {
	out := make([]ast.Expr, order+1)
	for n := 0; n <= order; n++ {
		sum := zeroExprAST()
		for k := 0; k <= n; k++ {
			if k >= len(a) || n-k >= len(b) || odeExprIsZero(a[k]) || odeExprIsZero(b[n-k]) {
				continue
			}
			sum = odeAddExpr(sum, odeMulExpr(a[k], b[n-k]))
		}
		out[n] = sum
	}
	return out
}

func scaleSeriesAST(a []ast.Expr, factor ast.Expr) []ast.Expr {
	out := make([]ast.Expr, len(a))
	for i := range a {
		out[i] = odeMulExpr(a[i], factor)
	}
	return out
}

func formatFrobeniusBranch(base, rootText string, coeffs []ast.Expr, variable string) string {
	rootText = strings.TrimSpace(rootText)
	seriesText := formatAnalyticSeriesAST(coeffs, base, variable)
	if rootText == "" || rootText == "0" {
		return seriesText
	}
	prefactor := formatBasePower(base, rootText)
	if len(nonZeroSeriesExponents(coeffs, variable)) == 1 && !odeExprIsZero(coeffs[0]) && seriesText != "1" {
		return joinSeriesCoefficientAndPrefactor(seriesText, prefactor)
	}
	if seriesText == "1" {
		return prefactor
	}
	if prefactor == "1" {
		return seriesText
	}
	return prefactor + "*(" + seriesText + ")"
}

func formatFrobeniusLogBranch(base, rootText string, coeffs []ast.Expr, variable string) string {
	powerText := formatBasePower(base, rootText)
	seriesText := formatAnalyticSeriesAST(coeffs, base, variable)
	if seriesText == "1" {
		return powerText + "*log(" + base + ")"
	}
	return powerText + "*(" + seriesText + ")*log(" + base + ")"
}

func formatAnalyticSeriesAST(coeffs []ast.Expr, base, variable string) string {
	parts := make([]string, 0, len(coeffs))
	for n, coeff := range coeffs {
		if coeff == nil || odeExprIsZero(coeff) {
			continue
		}
		coeffText := simplifyStandaloneFormattedExpr(coeff, variable)
		if coeffText == "0" {
			continue
		}
		parts = appendSignedSeriesTerm(parts, coeffText, base, n)
	}
	if len(parts) == 0 {
		return "0"
	}
	return strings.Join(parts, " ")
}

func formatBasePower(base, exponent string) string {
	exponent = strings.TrimSpace(exponent)
	switch exponent {
	case "", "0":
		return "1"
	case "1":
		return base
	case "-1":
		return "1/(" + base + ")"
	}
	if expAST, err := parseStandaloneExpr(exponent); err == nil {
		if rat, ok := evalNumericRat(expAST); ok && rat != nil && rat.IsInt() {
			n := rat.Num().Int64()
			switch {
			case n == 0:
				return "1"
			case n == 1:
				return base
			case n > 1:
				return addPowerStandalone(base, int(n))
			case n == -1:
				return "1/(" + base + ")"
			case n < -1:
				return "1/(" + addPowerStandalone(base, int(-n)) + ")"
			}
		}
	}
	return addPowerStandalone(base, 1) + "^(" + exponent + ")"
}

func formatCanonicalSeriesFromCoefficients(coeffs map[int]*RationalFunc, base string, builder *FieldBuilder, variable string) string {
	if len(coeffs) == 0 {
		return "0"
	}
	exponents := make([]int, 0, len(coeffs))
	for exp := range coeffs {
		exponents = append(exponents, exp)
	}
	sort.Ints(exponents)

	parts := make([]string, 0, len(exponents))
	for _, exp := range exponents {
		coeff := coeffs[exp]
		if coeff == nil || coeff.IsZero() {
			continue
		}
		coeffText := FinalizeOutput(coeff.String(), OutputFinalizeOptions{
			Variable:                      variable,
			Builder:                       builder,
			ApplyLegacyTrigSimplification: true,
			PreserveAdditiveConstants:     true,
		})
		parts = appendSignedSeriesTerm(parts, coeffText, base, exp)
	}
	if len(parts) == 0 {
		return "0"
	}
	return strings.Join(parts, " ")
}

func appendSignedSeriesTerm(parts []string, coeffText, base string, exp int) []string {
	negative, magnitude := stripLeadingMinusStandalone(coeffText)
	term := formatCanonicalSeriesTerm(magnitude, base, exp)
	if len(parts) == 0 {
		if negative {
			return append(parts, "-"+term)
		}
		return append(parts, term)
	}
	if negative {
		return append(parts, "- "+term)
	}
	return append(parts, "+ "+term)
}

func formatCanonicalSeriesTerm(coeff, base string, exp int) string {
	coeff = strings.TrimSpace(coeff)
	if coeff == "" {
		coeff = "0"
	}
	if exp == 0 {
		return coeff
	}
	if coeff == "1" {
		switch {
		case exp == 1:
			return base
		case exp > 1:
			return addPowerStandalone(base, exp)
		case exp == -1:
			return "1/(" + base + ")"
		default:
			return "1/(" + addPowerStandalone(base, -exp) + ")"
		}
	}
	return formatSeriesTerm(coeff, base, exp)
}

func stripLeadingMinusStandalone(s string) (bool, string) {
	s = strings.TrimSpace(s)
	if strings.HasPrefix(s, "-") {
		return true, strings.TrimSpace(s[1:])
	}
	return false, s
}

func nonZeroSeriesExponents(coeffs []ast.Expr, variable string) []int {
	exponents := make([]int, 0, len(coeffs))
	for n, coeff := range coeffs {
		if coeff == nil {
			continue
		}
		if simplifyStandaloneFormattedExpr(coeff, variable) != "0" {
			exponents = append(exponents, n)
		}
	}
	return exponents
}

func joinSeriesCoefficientAndPrefactor(coeffText, prefactor string) string {
	coeffText = strings.TrimSpace(coeffText)
	if coeffText == "1" {
		return prefactor
	}
	return "(" + coeffText + ")*(" + prefactor + ")"
}

func parseNonNegativeIntExpr(expr, what string) (int, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return 0, err
	}
	nRat, ok := evalNumericRat(parsed)
	if !ok || nRat == nil {
		return 0, fmt.Errorf("%s must be an exact integer expression", what)
	}
	if !nRat.IsInt() {
		return 0, fmt.Errorf("%s must be an integer", what)
	}
	if nRat.Sign() < 0 {
		return 0, fmt.Errorf("%s must be nonnegative", what)
	}
	if !nRat.Num().IsInt64() {
		return 0, fmt.Errorf("%s is too large", what)
	}
	return int(nRat.Num().Int64()), nil
}

func rationalFuncToStandaloneAST(r *RationalFunc, builder *FieldBuilder, variable string) ast.Expr {
	if r == nil || r.IsZero() {
		return zeroExprAST()
	}
	text := FinalizeOutput(r.Simplify().String(), OutputFinalizeOptions{
		Variable:                      variable,
		Builder:                       builder,
		ApplyLegacyTrigSimplification: true,
		PreserveAdditiveConstants:     true,
	})
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return zeroExprAST()
	}
	return normalizeStandaloneExpr(parsed, variable)
}

func formatRationalForODEOutput(r *RationalFunc, builder *FieldBuilder, variable string) string {
	if r == nil || r.IsZero() {
		return "0"
	}
	return FinalizeOutput(r.Simplify().String(), OutputFinalizeOptions{
		Variable:                      variable,
		Builder:                       builder,
		ApplyLegacyTrigSimplification: true,
		PreserveAdditiveConstants:     true,
	})
}

func odeRadiusLowerBound(pShift, qShift *RationalFunc, shiftVar string, centerAST ast.Expr) (string, bool, error) {
	pR2, pKnown, err := exactRadiusSquareFromShiftedRational(pShift, shiftVar, centerAST)
	if err != nil {
		return "", false, err
	}
	qR2, qKnown, err := exactRadiusSquareFromShiftedRational(qShift, shiftVar, centerAST)
	if err != nil {
		return "", false, err
	}
	switch {
	case !pKnown || !qKnown:
		return "", false, nil
	case pR2 == nil && qR2 == nil:
		return "infinity", true, nil
	case pR2 == nil:
		return formatExactRadiusFromSquare(qR2), true, nil
	case qR2 == nil:
		return formatExactRadiusFromSquare(pR2), true, nil
	default:
		if qR2.Cmp(pR2) < 0 {
			return formatExactRadiusFromSquare(qR2), true, nil
		}
		return formatExactRadiusFromSquare(pR2), true, nil
	}
}

func exactRadiusSquareFromShiftedRational(shiftedRF *RationalFunc, shiftVar string, center ast.Expr) (*big.Rat, bool, error) {
	if shiftedRF == nil || shiftedRF.IsZero() || shiftedRF.Den == nil || shiftedRF.Den.IsOne() {
		return nil, true, nil
	}
	denPoly, err := PolyMVToPolyOverFieldSafe(shiftedRF.Den, shiftVar)
	if err != nil {
		return nil, false, err
	}
	factors, err := FactorUnivariateQ(denPoly)
	if err != nil {
		return nil, false, err
	}
	var radii []*big.Rat
	for _, factor := range factors {
		factor = normalizePolyOverFieldInput(factor)
		if factor == nil || factor.IsZero() || factor.Degree() == 0 {
			continue
		}
		switch factor.Degree() {
		case 1:
			_, r2, ok := linearFactorRootData(factor, shiftVar, center)
			if !ok {
				return nil, false, nil
			}
			radii = append(radii, r2)
		case 2:
			_, r2, ok := quadraticFactorRootData(factor, shiftVar, center)
			if !ok {
				return nil, false, nil
			}
			radii = append(radii, r2)
		default:
			return nil, false, nil
		}
	}
	if len(radii) == 0 {
		return nil, true, nil
	}
	minR2 := new(big.Rat).Set(radii[0])
	for _, r2 := range radii[1:] {
		if r2.Cmp(minR2) < 0 {
			minR2 = new(big.Rat).Set(r2)
		}
	}
	return minR2, true, nil
}

func perfectSquareRat(r *big.Rat) (*big.Rat, bool) {
	if r == nil || r.Sign() < 0 {
		return nil, false
	}
	numRoot, ok := perfectSquareBigInt(r.Num())
	if !ok {
		return nil, false
	}
	denRoot, ok := perfectSquareBigInt(r.Denom())
	if !ok {
		return nil, false
	}
	return new(big.Rat).SetFrac(numRoot, denRoot), true
}

func odeExprIsZero(expr ast.Expr) bool {
	if expr == nil {
		return true
	}
	return simplifyStandaloneFormattedExpr(expr, "x") == "0"
}

func odeExprOrZero(expr ast.Expr) ast.Expr {
	if expr == nil {
		return zeroExprAST()
	}
	return cloneExprAST(expr)
}

func odeAddExpr(a, b ast.Expr) ast.Expr {
	switch {
	case a == nil || odeExprIsZero(a):
		return odeExprOrZero(b)
	case b == nil || odeExprIsZero(b):
		return odeExprOrZero(a)
	default:
		return ast.NewAdd(cloneExprAST(a), cloneExprAST(b))
	}
}

func odeSubExpr(a, b ast.Expr) ast.Expr {
	if b == nil || odeExprIsZero(b) {
		return odeExprOrZero(a)
	}
	if a == nil || odeExprIsZero(a) {
		return odeNegExpr(b)
	}
	return ast.NewSub(cloneExprAST(a), cloneExprAST(b))
}

func odeMulExpr(a, b ast.Expr) ast.Expr {
	switch {
	case a == nil || b == nil:
		return zeroExprAST()
	case odeExprIsZero(a) || odeExprIsZero(b):
		return zeroExprAST()
	case simplifyStandaloneFormattedExpr(a, "x") == "1":
		return odeExprOrZero(b)
	case simplifyStandaloneFormattedExpr(b, "x") == "1":
		return odeExprOrZero(a)
	default:
		return ast.NewMul(cloneExprAST(a), cloneExprAST(b))
	}
}

func odeDivExpr(a, b ast.Expr) ast.Expr {
	if a == nil || odeExprIsZero(a) {
		return zeroExprAST()
	}
	if b == nil {
		return zeroExprAST()
	}
	if simplifyStandaloneFormattedExpr(b, "x") == "1" {
		return odeExprOrZero(a)
	}
	return ast.NewDiv(cloneExprAST(a), cloneExprAST(b))
}

func odeNegExpr(a ast.Expr) ast.Expr {
	if a == nil || odeExprIsZero(a) {
		return zeroExprAST()
	}
	return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(a)}
}
