package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strings"
)

type greenBoundarySpec struct {
	kind      string
	paramText string
}

// GreensFunctionString constructs the Green's kernel for a supported regular
// second-order boundary-value problem in divergence form. Constant-coefficient
// operators are made explicit; general divergence-form operators return the
// exact formal Sturm-Liouville phi/psi construction.
func GreensFunctionString(operatorExpr, bcRaw, variable, lowerExpr, upperExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")

	lowerAST, err := parseStandaloneConstantAST(lowerExpr, variable, "left endpoint")
	if err != nil {
		return "", err
	}
	upperAST, err := parseStandaloneConstantAST(upperExpr, variable, "right endpoint")
	if err != nil {
		return "", err
	}
	leftBC, rightBC, err := parseGreenBoundaryConditions(bcRaw, variable)
	if err != nil {
		return "", err
	}

	operatorAST, err := parseODEEquationToResidualAST(operatorExpr, variable)
	if err != nil {
		return "", err
	}
	operatorAST, err = expandSturmLiouvilleOperatorAST(operatorAST, "y", variable)
	if err != nil {
		return "", err
	}

	a2AST, a1AST, a0AST, freeAST, err := extractSecondOrderLinearODE(operatorAST, "y", variable)
	if err != nil {
		return "", err
	}
	if !odeExprIsZero(freeAST) {
		return "", fmt.Errorf("greens_function expects a homogeneous operator linear in y and its derivatives only")
	}

	a2RF, operatorBuilder, err := standaloneCoeffASTToRational(a2AST, variable)
	if err != nil {
		return "", fmt.Errorf("failed to parse y'' coefficient: %w", err)
	}
	if a2RF == nil || a2RF.IsZero() {
		return "", fmt.Errorf("greens_function requires a genuine second-order operator")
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
	if operatorBuilder == nil {
		operatorBuilder = a1Builder
	}
	if operatorBuilder == nil {
		operatorBuilder = a0Builder
	}

	if !rationalFuncEqual(a1RF.Simplify(), a2RF.Differentiate().Simplify()) {
		return "", fmt.Errorf("greens_function currently requires the operator to be written in divergence form (p(x)*y')' + r(x)*y")
	}

	pText := formatRationalForODEOutput(a2RF.Simplify(), operatorBuilder, variable)
	qText, err := greensSimplifyString("-("+formatRationalForODEOutput(a0RF.Simplify(), operatorBuilder, variable)+")", variable)
	if err != nil {
		return "", err
	}

	combined := ast.NewAdd(operatorAST, ast.NewAdd(lowerAST, upperAST))
	paramVar := chooseFreshAuxVar(combined, "t")
	pAtParam := ast.Format(substituteSymbolAST(rationalFuncToStandaloneAST(a2RF.Simplify(), operatorBuilder, variable), variable, ast.NewVariable(paramVar)))

	lines := []string{
		"operator = " + simplifyStandaloneFormattedExpr(operatorAST, variable),
		"p(" + variable + ") = " + pText,
		"q(" + variable + ") = " + qText,
		"interval = [" + ast.Format(lowerAST) + ", " + ast.Format(upperAST) + "]",
		"boundary_conditions = [" + formatGreenBoundarySpec(leftBC) + ", " + formatGreenBoundarySpec(rightBC) + "]",
		"jump_condition = G_" + paramVar + "(" + variable + ", " + variable + "^+) - G_" + paramVar + "(" + variable + ", " + variable + "^-) = -1/(" + pText + ")",
	}

	if a2RF.IsConstant() && a1RF.IsZero() && a0RF.IsConstant() {
		return greensConstantCoefficientOutput(lines, a2RF, a0RF, operatorBuilder, variable, lowerAST, upperAST, leftBC, rightBC, paramVar)
	}

	leftNorm, rightNorm := greenBoundaryNormalizationTexts(leftBC, rightBC, lowerAST, upperAST)
	lines = append(lines,
		"left_solution = phi("+paramVar+"), where phi solves L[phi] = 0 with "+leftNorm,
		"right_solution = psi("+paramVar+"), where psi solves L[psi] = 0 with "+rightNorm,
		"wronskian_constant = k = ("+pAtParam+")*(phi("+paramVar+")*psi'("+paramVar+") - psi("+paramVar+")*phi'("+paramVar+"))",
		"existence_condition = k != 0",
		"green_left = -(psi("+variable+")*phi("+paramVar+"))/k for "+ast.Format(lowerAST)+" <= "+paramVar+" <= "+variable,
		"green_right = -(phi("+variable+")*psi("+paramVar+"))/k for "+variable+" <= "+paramVar+" <= "+ast.Format(upperAST),
		"solution_template = y("+variable+") = int(G("+variable+", "+paramVar+")*f("+paramVar+"), "+paramVar+", "+ast.Format(lowerAST)+", "+ast.Format(upperAST)+")",
	)
	return strings.Join(lines, "\n"), nil
}

func greensConstantCoefficientOutput(prefix []string, a2RF, a0RF *RationalFunc, operatorBuilder *FieldBuilder, variable string, lowerAST, upperAST ast.Expr, leftBC, rightBC *greenBoundarySpec, paramVar string) (string, error) {
	cRF, err := a0RF.DivSafe(a2RF)
	if err != nil {
		return "", err
	}
	cText := formatRationalForODEOutput(cRF.Simplify(), operatorBuilder, variable)

	leftText := ast.Format(lowerAST)
	rightText := ast.Format(upperAST)

	phiX, err := greenConstantCoeffEndpointSolution(variable, leftText, cText, leftBC, "left")
	if err != nil {
		return "", err
	}
	psiX, err := greenConstantCoeffEndpointSolution(variable, rightText, cText, rightBC, "right")
	if err != nil {
		return "", err
	}
	phiT, err := greenConstantCoeffEndpointSolution(paramVar, leftText, cText, leftBC, "left")
	if err != nil {
		return "", err
	}
	psiT, err := greenConstantCoeffEndpointSolution(paramVar, rightText, cText, rightBC, "right")
	if err != nil {
		return "", err
	}

	pText := formatRationalForODEOutput(a2RF.Simplify(), operatorBuilder, variable)
	kText := greenConstantCoefficientKText(pText, cText, leftText, rightText, leftBC, rightBC)
	if strings.TrimSpace(kText) == "0" {
		return "", fmt.Errorf("greens_function does not exist: endpoint-normalized homogeneous solutions are linearly dependent, so the boundary problem is singular")
	}

	leftExpr := greenKernelBranchText(psiX, phiT, kText)
	rightExpr := greenKernelBranchText(phiX, psiT, kText)

	lines := append([]string{}, prefix...)
	lines = append(lines,
		"family = constant coefficient",
		"normalized_equation = y'' + ("+cText+")*y = 0",
		"phi("+variable+") = "+phiX,
		"psi("+variable+") = "+psiX,
		"wronskian_constant = "+kText,
		"existence_condition = "+kText+" != 0",
		"green_left = "+leftExpr+" for "+leftText+" <= "+paramVar+" <= "+variable,
		"green_right = "+rightExpr+" for "+variable+" <= "+paramVar+" <= "+rightText,
		"solution_template = y("+variable+") = int(G("+variable+", "+paramVar+")*f("+paramVar+"), "+paramVar+", "+leftText+", "+rightText+")",
	)
	return strings.Join(lines, "\n"), nil
}

func parseGreenBoundaryConditions(raw, variable string) (*greenBoundarySpec, *greenBoundarySpec, error) {
	trimmed := strings.TrimSpace(raw)
	if trimmed == "" {
		return nil, nil, fmt.Errorf("boundary conditions must be supplied")
	}
	var items []string
	if strings.HasPrefix(trimmed, "[") || strings.HasPrefix(trimmed, "{") || strings.HasPrefix(trimmed, "(") {
		parsed, err := parseBracketCSVList(trimmed)
		if err != nil {
			return nil, nil, err
		}
		items = parsed
	} else {
		parsed, err := splitTopLevelCSVStandalone(trimmed)
		if err != nil {
			return nil, nil, err
		}
		items = parsed
	}
	if len(items) != 2 {
		return nil, nil, fmt.Errorf("boundary conditions must contain exactly two entries")
	}
	left, err := parseGreenBoundarySpec(items[0], variable)
	if err != nil {
		return nil, nil, err
	}
	right, err := parseGreenBoundarySpec(items[1], variable)
	if err != nil {
		return nil, nil, err
	}
	return left, right, nil
}

func parseGreenBoundarySpec(raw, variable string) (*greenBoundarySpec, error) {
	token := normalizeBoundaryToken(raw)
	switch token {
	case "dirichlet", "zero":
		return &greenBoundarySpec{kind: "dirichlet"}, nil
	case "neumann":
		return &greenBoundarySpec{kind: "neumann"}, nil
	}

	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return nil, fmt.Errorf("unsupported boundary condition %q", raw)
	}
	call, ok := parsed.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || normalizeBoundaryToken(call.Callee.Name) != "robin" {
		return nil, fmt.Errorf("greens_function currently supports boundary conditions dirichlet, neumann, or robin(c)")
	}
	if len(call.Args) != 1 {
		return nil, fmt.Errorf("robin(c) expects exactly one parameter")
	}
	if containsVariable(call.Args[0], variable) {
		return nil, fmt.Errorf("Robin parameter must be constant with respect to %s", variable)
	}
	return &greenBoundarySpec{
		kind:      "robin",
		paramText: simplifyStandaloneFormattedExpr(call.Args[0], variable),
	}, nil
}

func formatGreenBoundarySpec(spec *greenBoundarySpec) string {
	if spec.kind != "robin" {
		return spec.kind
	}
	return "robin(" + spec.paramText + ")"
}

func greenBoundaryNormalizationTexts(leftBC, rightBC *greenBoundarySpec, lowerAST, upperAST ast.Expr) (string, string) {
	leftPoint := ast.Format(lowerAST)
	rightPoint := ast.Format(upperAST)

	left := ""
	switch leftBC.kind {
	case "dirichlet":
		left = "phi(" + leftPoint + ") = 0, phi'(" + leftPoint + ") = 1"
	case "neumann":
		left = "phi(" + leftPoint + ") = 1, phi'(" + leftPoint + ") = 0"
	case "robin":
		left = "phi(" + leftPoint + ") = 1, phi'(" + leftPoint + ") = -(" + leftBC.paramText + ")"
	}

	right := ""
	switch rightBC.kind {
	case "dirichlet":
		right = "psi(" + rightPoint + ") = 0, psi'(" + rightPoint + ") = -1"
	case "neumann":
		right = "psi(" + rightPoint + ") = 1, psi'(" + rightPoint + ") = 0"
	case "robin":
		right = "psi(" + rightPoint + ") = 1, psi'(" + rightPoint + ") = -(" + rightBC.paramText + ")"
	}
	return left, right
}

func greenConstantCoeffEndpointSolution(coordVar, anchorText, cText string, spec *greenBoundarySpec, side string) (string, error) {
	delta := greenShiftText(coordVar, anchorText, side)
	f0, f1 := greenConstantCoeffFundamentalPair(cText, delta)

	switch spec.kind {
	case "dirichlet":
		return f1, nil
	case "neumann":
		return f0, nil
	case "robin":
		sign := "-"
		if side == "right" {
			sign = "+"
		}
		return "(" + f0 + ") " + sign + " (" + spec.paramText + ")*(" + f1 + ")", nil
	default:
		return "", fmt.Errorf("unsupported boundary kind %q", spec.kind)
	}
}

func greenConstantCoefficientKText(pText, cText, leftText, rightText string, leftBC, rightBC *greenBoundarySpec) string {
	span := greenIntervalWidthText(leftText, rightText)
	f0, f1 := greenConstantCoeffFundamentalPair(cText, span)

	psiAtLeft := ""
	psiPrimeAtLeft := ""
	switch rightBC.kind {
	case "dirichlet":
		psiAtLeft = f1
		psiPrimeAtLeft = "-(" + f0 + ")"
	case "neumann":
		psiAtLeft = f0
		psiPrimeAtLeft = greenRawMul(cText, f1)
	case "robin":
		psiAtLeft = greenRawAdd(f0, greenRawMul(rightBC.paramText, f1))
		psiPrimeAtLeft = greenRawSub(greenRawMul(cText, f1), greenRawMul(rightBC.paramText, f0))
	}

	kBody := ""
	switch leftBC.kind {
	case "dirichlet":
		kBody = "-(" + psiAtLeft + ")"
	case "neumann":
		kBody = psiPrimeAtLeft
	case "robin":
		kBody = greenRawAdd(psiPrimeAtLeft, greenRawMul(leftBC.paramText, psiAtLeft))
	}
	return greenRawMul(pText, kBody)
}

func greenConstantCoeffFundamentalPair(cText, delta string) (string, string) {
	if zero, ok := evalNumericRatMust(cText); ok && zero.Sign() == 0 || strings.TrimSpace(cText) == "0" {
		return "1", delta
	}
	kappa := greenRootText(cText)
	return "cos((" + kappa + ")*(" + delta + "))", "sin((" + kappa + ")*(" + delta + "))/(" + kappa + ")"
}

func greenRootText(cText string) string {
	if rat, ok := evalNumericRatMust(cText); ok && rat != nil {
		if root, exact := perfectSquareRat(rat); exact {
			return root.RatString()
		}
	}
	return "sqrt(" + cText + ")"
}

func greenShiftText(coordVar, anchorText, side string) string {
	switch side {
	case "left":
		if strings.TrimSpace(anchorText) == "0" {
			return coordVar
		}
		return coordVar + " - " + anchorText
	case "right":
		if strings.TrimSpace(anchorText) == "0" {
			return "-" + coordVar
		}
		return anchorText + " - " + coordVar
	default:
		return coordVar
	}
}

func greenIntervalWidthText(leftText, rightText string) string {
	if strings.TrimSpace(leftText) == "0" {
		return rightText
	}
	if strings.TrimSpace(rightText) == "0" {
		return "-(" + leftText + ")"
	}
	return rightText + " - " + leftText
}

func greenKernelBranchText(fixedFactor, movingFactor, kText string) string {
	numerator := "(" + fixedFactor + ")*(" + movingFactor + ")"
	switch greenNormalizeTinyText(kText) {
	case "-1":
		return numerator
	case "1":
		return "-(" + numerator + ")"
	default:
		return "-(" + numerator + ")/(" + greenNormalizeTinyText(kText) + ")"
	}
}

func greenRawMul(left, right string) string {
	l := strings.TrimSpace(left)
	r := strings.TrimSpace(right)
	switch {
	case l == "0" || r == "0":
		return "0"
	case l == "1":
		return greenNormalizeTinyText(r)
	case r == "1":
		return greenNormalizeTinyText(l)
	case l == "-1":
		return "-(" + r + ")"
	case r == "-1":
		return "-(" + l + ")"
	default:
		return greenNormalizeTinyText("(" + l + ")*(" + r + ")")
	}
}

func greenRawAdd(left, right string) string {
	l := strings.TrimSpace(left)
	r := strings.TrimSpace(right)
	switch {
	case l == "0":
		return r
	case r == "0":
		return l
	default:
		return greenNormalizeTinyText("(" + l + ") + (" + r + ")")
	}
}

func greenRawSub(left, right string) string {
	l := strings.TrimSpace(left)
	r := strings.TrimSpace(right)
	switch {
	case r == "0":
		return l
	case l == "0":
		return "-(" + r + ")"
	default:
		return greenNormalizeTinyText("(" + l + ") - (" + r + ")")
	}
}

func greenNormalizeTinyText(raw string) string {
	switch strings.TrimSpace(raw) {
	case "(1)", "+(1)", "1":
		return "1"
	case "-(1)", "-1":
		return "-1"
	default:
		return raw
	}
}

func greensSimplifyString(raw, variable string) (string, error) {
	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return "", err
	}
	return simplifyStandaloneFormattedExpr(parsed, variable), nil
}

func evalNumericRatMust(raw string) (*big.Rat, bool) {
	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return nil, false
	}
	return evalNumericRat(parsed)
}
