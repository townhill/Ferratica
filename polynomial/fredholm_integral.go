package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strings"
)

// FredholmResolventString builds the reciprocal-kernel / resolvent data for
// the Fredholm equation u(x) = F(x) + lambda*int_a^b K(x,t)u(t)dt.
//
// Usage:
//
//	fredholm_resolvent(kernel, x, t, a, b, lambda[, N[, u]])
//
// If the kernel is multiplicatively separable, K(x,t)=A(x)B(t), the command
// returns the exact reciprocal kernel A(x)B(t)/(1-lambda*c) where
// c = int_a^b A(s)B(s)ds, together with the pole condition. Otherwise the
// caller must provide a truncation order N, and the output returns the finite
// Neumann-series kernel K + lambda K^2 + ... + lambda^(N-1)K^N.
func FredholmResolventString(kernelExpr, xVar, tVar, lowerExpr, upperExpr, lambdaExpr string, extras ...string) (string, error) {
	spec, err := parseFredholmKernelSpec(kernelExpr, xVar, tVar, lowerExpr, upperExpr, lambdaExpr)
	if err != nil {
		return "", err
	}
	opts, err := parseFredholmResolventExtras(extras...)
	if err != nil {
		return "", err
	}
	return buildFredholmResolventOutput(spec, opts)
}

// FredholmSolveString builds the solution data for the Fredholm equation
// u(x) = F(x) + lambda*int_a^b K(x,t)u(t)dt.
//
// Usage:
//
//	fredholm_solve(kernel, forcing, x, a, b, lambda[, N[, t]])
//
// For separable kernels the returned solution is exact. For general kernels
// the caller must request a finite Neumann truncation order N.
func FredholmSolveString(kernelExpr, forcingExpr, xVar, lowerExpr, upperExpr, lambdaExpr string, extras ...string) (string, error) {
	xVar = normalizeStandaloneVariable(xVar, "x")
	forcingAST, err := parseStandaloneExpr(forcingExpr)
	if err != nil {
		return "", err
	}
	forcingAST = normalizeStandaloneExpr(forcingAST, xVar)

	opts, tVar, err := parseFredholmSolveExtras(extras...)
	if err != nil {
		return "", err
	}
	spec, err := parseFredholmKernelSpec(kernelExpr, xVar, tVar, lowerExpr, upperExpr, lambdaExpr)
	if err != nil {
		return "", err
	}

	lines := []string{
		"kernel = " + fredholmFormatExpr(spec.kernelAST, xVar),
		"forcing = " + fredholmFormatExpr(forcingAST, xVar),
		"interval = [" + spec.lowerText + ", " + spec.upperText + "]",
		"spectral_parameter = " + spec.lambdaText,
	}

	if left, right, ok := fredholmSplitSeparable(spec.kernelAST, spec.xVar, spec.tVar); ok {
		lines = append(lines, "kernel_type = separable")
		leftText := fredholmFormatExpr(left, spec.xVar)
		rightText := fredholmFormatExpr(right, spec.tVar)
		lines = append(lines,
			"left_factor = "+leftText,
			"right_factor = "+rightText,
		)

		scalarData, err := fredholmSeparableScalarData(left, right, spec)
		if err != nil {
			return "", err
		}
		lines = append(lines, scalarData.lines...)

		resolventText := fredholmResolventText(left, right, spec.lambdaAST, scalarData.scalarAST, spec.xVar)
		lines = append(lines, "reciprocal_kernel = "+resolventText)

		forcingProjection, err := fredholmForcingProjectionData(right, forcingAST, spec)
		if err != nil {
			return "", err
		}
		lines = append(lines, forcingProjection.lines...)

		solutionText := fredholmSeparableSolutionText(forcingAST, left, spec.lambdaAST, scalarData.scalarAST, forcingProjection.projectionAST, spec)
		lines = append(lines, "solution = "+solutionText)
		if scalarData.poleCondition != "" {
			lines = append(lines, "pole_condition = "+scalarData.poleCondition)
		}
		if scalarData.polesText != "" {
			lines = append(lines, "poles = ["+scalarData.polesText+"]")
		}
		return strings.Join(lines, "\n"), nil
	}

	if !opts.hasOrder {
		return "", fmt.Errorf("fredholm_solve requires a truncation order for nonseparable kernels")
	}
	lines = append(lines,
		"kernel_type = general",
		fmt.Sprintf("truncation_order = %d", opts.order),
	)
	kernelPowers, err := fredholmKernelPowers(spec, opts.order, opts.auxBase)
	if err != nil {
		return "", err
	}
	for i, powerAST := range kernelPowers {
		lines = append(lines, fmt.Sprintf("K_%d(%s, %s) = %s", i+1, spec.xVar, spec.tVar, fredholmFormatExpr(powerAST, spec.xVar)))
	}
	resolventAST := fredholmTruncatedResolventAST(kernelPowers, spec.lambdaAST)
	lines = append(lines, "reciprocal_kernel_truncation = "+fredholmFormatExpr(resolventAST, spec.xVar))

	forcingAtT := substituteSymbolAST(cloneExprAST(forcingAST), spec.xVar, ast.NewVariable(spec.tVar))
	solutionAST := ast.NewAdd(
		cloneExprAST(forcingAST),
		ast.NewMul(
			cloneExprAST(spec.lambdaAST),
			ast.NewCall("int",
				ast.NewMul(cloneExprAST(resolventAST), forcingAtT),
				ast.NewVariable(spec.tVar),
				cloneExprAST(spec.lowerAST),
				cloneExprAST(spec.upperAST),
			),
		),
	)
	lines = append(lines, "solution_truncation = "+fredholmFormatExpr(solutionAST, spec.xVar))
	return strings.Join(lines, "\n"), nil
}

type fredholmKernelSpec struct {
	kernelAST  ast.Expr
	xVar       string
	tVar       string
	lowerAST   ast.Expr
	upperAST   ast.Expr
	lambdaAST  ast.Expr
	lowerText  string
	upperText  string
	lambdaText string
}

type fredholmOptions struct {
	hasOrder bool
	order    int
	auxBase  string
}

type fredholmScalarData struct {
	scalarAST     ast.Expr
	lines         []string
	poleCondition string
	polesText     string
}

type fredholmProjectionData struct {
	projectionAST ast.Expr
	lines         []string
}

func parseFredholmKernelSpec(kernelExpr, xVar, tVar, lowerExpr, upperExpr, lambdaExpr string) (*fredholmKernelSpec, error) {
	xVar = normalizeStandaloneVariable(xVar, "x")
	tVar = normalizeStandaloneVariable(tVar, "t")
	if xVar == tVar {
		return nil, fmt.Errorf("kernel variables x and t must be distinct")
	}
	if isInfiniteBound(lowerExpr) || isInfiniteBound(upperExpr) {
		return nil, fmt.Errorf("fredholm layer currently requires finite interval endpoints")
	}

	kernelAST, err := parseStandaloneExpr(kernelExpr)
	if err != nil {
		return nil, err
	}
	kernelAST = normalizeStandaloneExpr(kernelAST, xVar)

	lowerAST, err := parseStandaloneConstantAST(lowerExpr, xVar, "left endpoint")
	if err != nil {
		return nil, err
	}
	if containsVariable(lowerAST, tVar) {
		return nil, fmt.Errorf("left endpoint must be constant with respect to %s", tVar)
	}
	upperAST, err := parseStandaloneConstantAST(upperExpr, xVar, "right endpoint")
	if err != nil {
		return nil, err
	}
	if containsVariable(upperAST, tVar) {
		return nil, fmt.Errorf("right endpoint must be constant with respect to %s", tVar)
	}

	lambdaAST, err := parseStandaloneExpr(lambdaExpr)
	if err != nil {
		return nil, err
	}
	lambdaAST = normalizeStandaloneExpr(lambdaAST, xVar)
	if containsVariable(lambdaAST, xVar) || containsVariable(lambdaAST, tVar) {
		return nil, fmt.Errorf("spectral parameter must be constant with respect to %s and %s", xVar, tVar)
	}

	return &fredholmKernelSpec{
		kernelAST:  kernelAST,
		xVar:       xVar,
		tVar:       tVar,
		lowerAST:   lowerAST,
		upperAST:   upperAST,
		lambdaAST:  lambdaAST,
		lowerText:  fredholmFormatExpr(lowerAST, xVar),
		upperText:  fredholmFormatExpr(upperAST, xVar),
		lambdaText: fredholmFormatExpr(lambdaAST, xVar),
	}, nil
}

func parseFredholmResolventExtras(extras ...string) (*fredholmOptions, error) {
	opts := &fredholmOptions{auxBase: "u"}
	switch len(extras) {
	case 0:
		return opts, nil
	case 1:
		if order, ok, err := fredholmTryParseOrder(extras[0]); err != nil {
			return nil, err
		} else if ok {
			opts.hasOrder = true
			opts.order = order
		} else {
			opts.auxBase = normalizeStandaloneVariable(extras[0], "u")
		}
		return opts, nil
	case 2:
		order, ok, err := fredholmTryParseOrder(extras[0])
		if err != nil {
			return nil, err
		}
		if !ok {
			return nil, fmt.Errorf("fredholm_resolvent usage: fredholm_resolvent(kernel, x, t, a, b, lambda[, N[, u]])")
		}
		opts.hasOrder = true
		opts.order = order
		opts.auxBase = normalizeStandaloneVariable(extras[1], "u")
		return opts, nil
	default:
		return nil, fmt.Errorf("fredholm_resolvent usage: fredholm_resolvent(kernel, x, t, a, b, lambda[, N[, u]])")
	}
}

func parseFredholmSolveExtras(extras ...string) (*fredholmOptions, string, error) {
	opts := &fredholmOptions{auxBase: "u"}
	tVar := "t"
	switch len(extras) {
	case 0:
		return opts, tVar, nil
	case 1:
		if order, ok, err := fredholmTryParseOrder(extras[0]); err != nil {
			return nil, "", err
		} else if ok {
			opts.hasOrder = true
			opts.order = order
		} else {
			tVar = normalizeStandaloneVariable(extras[0], "t")
		}
		return opts, tVar, nil
	case 2:
		order, ok, err := fredholmTryParseOrder(extras[0])
		if err != nil {
			return nil, "", err
		}
		if !ok {
			return nil, "", fmt.Errorf("fredholm_solve usage: fredholm_solve(kernel, forcing, x, a, b, lambda[, N[, t]])")
		}
		opts.hasOrder = true
		opts.order = order
		tVar = normalizeStandaloneVariable(extras[1], "t")
		return opts, tVar, nil
	default:
		return nil, "", fmt.Errorf("fredholm_solve usage: fredholm_solve(kernel, forcing, x, a, b, lambda[, N[, t]])")
	}
}

func fredholmTryParseOrder(raw string) (int, bool, error) {
	order, err := parseSeriesOrderExpr(raw)
	if err != nil {
		msg := err.Error()
		if strings.Contains(msg, "series order") || strings.Contains(msg, "parse error") {
			return 0, false, nil
		}
		return 0, false, err
	}
	if order <= 0 {
		return 0, false, fmt.Errorf("truncation order must be positive")
	}
	return order, true, nil
}

func buildFredholmResolventOutput(spec *fredholmKernelSpec, opts *fredholmOptions) (string, error) {
	lines := []string{
		"kernel = " + fredholmFormatExpr(spec.kernelAST, spec.xVar),
		"interval = [" + spec.lowerText + ", " + spec.upperText + "]",
		"spectral_parameter = " + spec.lambdaText,
	}
	if left, right, ok := fredholmSplitSeparable(spec.kernelAST, spec.xVar, spec.tVar); ok {
		lines = append(lines, "kernel_type = separable")
		lines = append(lines,
			"left_factor = "+fredholmFormatExpr(left, spec.xVar),
			"right_factor = "+fredholmFormatExpr(right, spec.tVar),
		)
		scalarData, err := fredholmSeparableScalarData(left, right, spec)
		if err != nil {
			return "", err
		}
		lines = append(lines, scalarData.lines...)
		if opts.hasOrder {
			lines = append(lines, fmt.Sprintf("truncation_order = %d", opts.order))
			for n := 1; n <= opts.order; n++ {
				termAST := fredholmExactSeparablePowerAST(left, right, scalarData.scalarAST, n)
				lines = append(lines, fmt.Sprintf("K_%d(%s, %s) = %s", n, spec.xVar, spec.tVar, fredholmFormatExpr(termAST, spec.xVar)))
			}
			truncAST := fredholmExactSeparableTruncationAST(left, right, scalarData.scalarAST, spec.lambdaAST, opts.order)
			lines = append(lines, "reciprocal_kernel_truncation = "+fredholmFormatExpr(truncAST, spec.xVar))
		} else {
			resolventText := fredholmResolventText(left, right, spec.lambdaAST, scalarData.scalarAST, spec.xVar)
			lines = append(lines, "reciprocal_kernel = "+resolventText)
			if scalarData.poleCondition != "" {
				lines = append(lines, "pole_condition = "+scalarData.poleCondition)
			}
			if scalarData.polesText != "" {
				lines = append(lines, "poles = ["+scalarData.polesText+"]")
			}
		}
		return strings.Join(lines, "\n"), nil
	}

	if !opts.hasOrder {
		return "", fmt.Errorf("fredholm_resolvent requires a truncation order for nonseparable kernels")
	}
	lines = append(lines,
		"kernel_type = general",
		fmt.Sprintf("truncation_order = %d", opts.order),
	)
	kernelPowers, err := fredholmKernelPowers(spec, opts.order, opts.auxBase)
	if err != nil {
		return "", err
	}
	for i, powerAST := range kernelPowers {
		lines = append(lines, fmt.Sprintf("K_%d(%s, %s) = %s", i+1, spec.xVar, spec.tVar, fredholmFormatExpr(powerAST, spec.xVar)))
	}
	resolventAST := fredholmTruncatedResolventAST(kernelPowers, spec.lambdaAST)
	lines = append(lines, "reciprocal_kernel_truncation = "+fredholmFormatExpr(resolventAST, spec.xVar))
	return strings.Join(lines, "\n"), nil
}

func fredholmSplitSeparable(expr ast.Expr, xVar, tVar string) (ast.Expr, ast.Expr, bool) {
	if expr == nil {
		return oneExprAST(), oneExprAST(), true
	}
	hasX := containsVariable(expr, xVar)
	hasT := containsVariable(expr, tVar)
	if !hasX && !hasT {
		return oneExprAST(), cloneExprAST(expr), true
	}
	if hasX && !hasT {
		return cloneExprAST(expr), oneExprAST(), true
	}
	if !hasX && hasT {
		return oneExprAST(), cloneExprAST(expr), true
	}

	switch n := expr.(type) {
	case *ast.UnaryExpr:
		if n == nil || n.Op != ast.UnaryMinus {
			return nil, nil, false
		}
		left, right, ok := fredholmSplitSeparable(n.Expr, xVar, tVar)
		if !ok {
			return nil, nil, false
		}
		return left, rewriteNeutralElements(ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), right)), true
	case *ast.BinaryExpr:
		if n == nil {
			return nil, nil, false
		}
		switch n.Op {
		case ast.BinaryMul:
			leftL, leftR, ok := fredholmSplitSeparable(n.Left, xVar, tVar)
			if !ok {
				return nil, nil, false
			}
			rightL, rightR, ok := fredholmSplitSeparable(n.Right, xVar, tVar)
			if !ok {
				return nil, nil, false
			}
			return rewriteNeutralElements(ast.NewMul(leftL, rightL)), rewriteNeutralElements(ast.NewMul(leftR, rightR)), true
		case ast.BinaryDiv:
			numL, numR, ok := fredholmSplitSeparable(n.Left, xVar, tVar)
			if !ok {
				return nil, nil, false
			}
			denL, denR, ok := fredholmSplitSeparable(n.Right, xVar, tVar)
			if !ok {
				return nil, nil, false
			}
			return rewriteNeutralElements(ast.NewDiv(numL, denL)), rewriteNeutralElements(ast.NewDiv(numR, denR)), true
		default:
			return nil, nil, false
		}
	default:
		return nil, nil, false
	}
}

func fredholmSeparableScalarData(left, right ast.Expr, spec *fredholmKernelSpec) (*fredholmScalarData, error) {
	sVar := fredholmChooseAuxVar(ast.NewAdd(cloneExprAST(left), cloneExprAST(right)), "s", spec.xVar, spec.tVar)
	leftAtS := substituteSymbolAST(cloneExprAST(left), spec.xVar, ast.NewVariable(sVar))
	rightAtS := substituteSymbolAST(cloneExprAST(right), spec.tVar, ast.NewVariable(sVar))
	integrandAST := rewriteNeutralElements(ast.NewMul(leftAtS, rightAtS))
	integrandText := fredholmFormatExpr(integrandAST, sVar)

	scalarText, err := DefiniteIntegrateAliasString(integrandText, sVar, spec.lowerText, spec.upperText)
	if err != nil {
		scalarText = fmt.Sprintf("int(%s, %s, %s, %s)", integrandText, sVar, spec.lowerText, spec.upperText)
	}
	scalarAST, parseErr := parseStandaloneExpr(scalarText)
	if parseErr != nil {
		return nil, parseErr
	}
	scalarAST = normalizeStandaloneExpr(scalarAST, spec.xVar)

	lines := []string{"coupling_scalar = " + scalarText}

	denomAST := rewriteNeutralElements(ast.NewSub(oneExprAST(), ast.NewMul(cloneExprAST(spec.lambdaAST), cloneExprAST(scalarAST))))
	poleCondition := fredholmFormatExpr(denomAST, spec.xVar) + " = 0"
	polesText := ""
	if scalarRat, ok := evalNumericRat(scalarAST); ok && scalarRat != nil && scalarRat.Sign() != 0 {
		pole := new(big.Rat).Inv(new(big.Rat).Set(scalarRat))
		polesText = pole.RatString()
	}
	return &fredholmScalarData{
		scalarAST:     scalarAST,
		lines:         lines,
		poleCondition: poleCondition,
		polesText:     polesText,
	}, nil
}

func fredholmForcingProjectionData(right, forcingAST ast.Expr, spec *fredholmKernelSpec) (*fredholmProjectionData, error) {
	auxVar := fredholmChooseAuxVar(ast.NewAdd(cloneExprAST(right), cloneExprAST(forcingAST)), "s", spec.xVar, spec.tVar)
	rightAtAux := substituteSymbolAST(cloneExprAST(right), spec.tVar, ast.NewVariable(auxVar))
	forcingAtAux := substituteSymbolAST(cloneExprAST(forcingAST), spec.xVar, ast.NewVariable(auxVar))
	integrandAST := rewriteNeutralElements(ast.NewMul(rightAtAux, forcingAtAux))
	integrandText := fredholmFormatExpr(integrandAST, auxVar)
	projText, err := DefiniteIntegrateAliasString(integrandText, auxVar, spec.lowerText, spec.upperText)
	if err != nil {
		projText = fmt.Sprintf("int(%s, %s, %s, %s)", integrandText, auxVar, spec.lowerText, spec.upperText)
	}
	projAST, parseErr := parseStandaloneExpr(projText)
	if parseErr != nil {
		return nil, parseErr
	}
	projAST = normalizeStandaloneExpr(projAST, spec.xVar)
	return &fredholmProjectionData{
		projectionAST: projAST,
		lines:         []string{"forcing_projection = " + projText},
	}, nil
}

func fredholmResolventText(left, right, lambdaAST, scalarAST ast.Expr, variable string) string {
	resolventAST := ast.NewDiv(
		rewriteNeutralElements(ast.NewMul(cloneExprAST(left), cloneExprAST(right))),
		rewriteNeutralElements(ast.NewSub(oneExprAST(), ast.NewMul(cloneExprAST(lambdaAST), cloneExprAST(scalarAST)))),
	)
	return fredholmFormatExpr(resolventAST, variable)
}

func fredholmSeparableSolutionText(forcingAST, left, lambdaAST, scalarAST, projectionAST ast.Expr, spec *fredholmKernelSpec) string {
	correction := ast.NewDiv(
		rewriteNeutralElements(ast.NewMul(cloneExprAST(lambdaAST), ast.NewMul(cloneExprAST(left), cloneExprAST(projectionAST)))),
		rewriteNeutralElements(ast.NewSub(oneExprAST(), ast.NewMul(cloneExprAST(lambdaAST), cloneExprAST(scalarAST)))),
	)
	solutionAST := rewriteNeutralElements(ast.NewAdd(cloneExprAST(forcingAST), correction))
	return fredholmFormatExpr(solutionAST, spec.xVar)
}

func fredholmExactSeparablePowerAST(left, right, scalarAST ast.Expr, n int) ast.Expr {
	out := rewriteNeutralElements(ast.NewMul(cloneExprAST(left), cloneExprAST(right)))
	if n <= 1 {
		return out
	}
	return rewriteNeutralElements(ast.NewMul(fredholmPowerAST(scalarAST, n-1), out))
}

func fredholmExactSeparableTruncationAST(left, right, scalarAST, lambdaAST ast.Expr, order int) ast.Expr {
	base := rewriteNeutralElements(ast.NewMul(cloneExprAST(left), cloneExprAST(right)))
	if order <= 1 {
		return base
	}
	sum := oneExprAST()
	product := rewriteNeutralElements(ast.NewMul(cloneExprAST(lambdaAST), cloneExprAST(scalarAST)))
	term := oneExprAST()
	for i := 1; i < order; i++ {
		term = rewriteNeutralElements(ast.NewMul(term, product))
		sum = rewriteNeutralElements(ast.NewAdd(sum, term))
	}
	return rewriteNeutralElements(ast.NewMul(base, sum))
}

func fredholmKernelPowers(spec *fredholmKernelSpec, order int, auxBase string) ([]ast.Expr, error) {
	if order <= 0 {
		return nil, fmt.Errorf("truncation order must be positive")
	}
	auxVars := fredholmChooseAuxVars(spec.kernelAST, auxBase, order-1, spec.xVar, spec.tVar)
	out := make([]ast.Expr, order)
	out[0] = cloneExprAST(spec.kernelAST)
	for n := 2; n <= order; n++ {
		out[n-1] = fredholmKernelPowerAST(cloneExprAST(spec.kernelAST), spec, auxVars[:n-1], n)
	}
	return out, nil
}

func fredholmKernelPowerAST(kernel ast.Expr, spec *fredholmKernelSpec, auxVars []string, n int) ast.Expr {
	if n <= 1 {
		return cloneExprAST(kernel)
	}
	aux := auxVars[0]
	prev := fredholmKernelPowerAST(kernel, spec, auxVars[1:], n-1)
	prevShifted := substituteSymbolAST(prev, spec.tVar, ast.NewVariable(aux))
	right := substituteSymbolAST(cloneExprAST(kernel), spec.xVar, ast.NewVariable(aux))
	integrand := rewriteNeutralElements(ast.NewMul(prevShifted, right))
	return ast.NewCall("int", integrand, ast.NewVariable(aux), cloneExprAST(spec.lowerAST), cloneExprAST(spec.upperAST))
}

func fredholmTruncatedResolventAST(kernelPowers []ast.Expr, lambdaAST ast.Expr) ast.Expr {
	if len(kernelPowers) == 0 {
		return zeroExprAST()
	}
	sum := zeroExprAST()
	for i, powerAST := range kernelPowers {
		term := cloneExprAST(powerAST)
		if i > 0 {
			term = rewriteNeutralElements(ast.NewMul(fredholmPowerAST(lambdaAST, i), term))
		}
		sum = rewriteNeutralElements(ast.NewAdd(sum, term))
	}
	return sum
}

func fredholmPowerAST(base ast.Expr, exponent int) ast.Expr {
	switch exponent {
	case 0:
		return oneExprAST()
	case 1:
		return cloneExprAST(base)
	default:
		return ast.NewPower(cloneExprAST(base), ast.NewNumberLiteral(big.NewRat(int64(exponent), 1)))
	}
}

func fredholmChooseAuxVars(expr ast.Expr, base string, count int, forbidden ...string) []string {
	out := make([]string, 0, count)
	used := map[string]struct{}{}
	for _, name := range forbidden {
		used[name] = struct{}{}
	}
	for i := 1; len(out) < count; i++ {
		candidate := fmt.Sprintf("%s%d", normalizeStandaloneVariable(base, "u"), i)
		if _, blocked := used[candidate]; blocked || containsVariable(expr, candidate) {
			continue
		}
		used[candidate] = struct{}{}
		out = append(out, candidate)
	}
	return out
}

func fredholmChooseAuxVar(expr ast.Expr, base string, forbidden ...string) string {
	names := fredholmChooseAuxVars(expr, base, 1, forbidden...)
	if len(names) == 0 {
		return normalizeStandaloneVariable(base, "u")
	}
	return names[0]
}

func fredholmFormatExpr(expr ast.Expr, variable string) string {
	raw := ast.Format(rewriteNeutralElements(cloneExprAST(expr)))
	if containsVariable(expr, "t") {
		return raw
	}
	if simplified, err := SimplifyString(raw, variable); err == nil && strings.TrimSpace(simplified) != "" {
		return simplified
	}
	return raw
}
