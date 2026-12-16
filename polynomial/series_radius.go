package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math"
	"math/big"
	"sort"
	"strings"
)

type seriesRadiusReport struct {
	radiusText string
	radiusEval float64
	nearest    []string
	exact      bool
}

// SeriesRadiusString reports the radius of convergence about variable=center.
func SeriesRadiusString(expr, variable, centerExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	parsedExpr, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsedExpr = normalizeStandaloneExpr(parsedExpr, variable)
	centerAST, err := parseStandaloneExpr(centerExpr)
	if err != nil {
		return "", err
	}
	centerAST = normalizeStandaloneExpr(centerAST, variable)
	if containsVariable(centerAST, variable) {
		return "", fmt.Errorf("series radius center must be constant with respect to %s", variable)
	}

	if report, ok, err := exactRationalSeriesRadiusReport(parsedExpr, variable, centerAST); err != nil {
		return "", err
	} else if ok {
		return formatSeriesRadiusReport(report, variable, centerAST), nil
	}

	if report, ok := elementarySeriesRadiusReport(parsedExpr, variable, centerAST); ok {
		return formatSeriesRadiusReport(report, variable, centerAST), nil
	}

	return "", fmt.Errorf("series_radius currently supports exact rational, entire, affine log/sqrt branch-point, and centered tan/sec families; use series_radius_coeffs for explicit coefficient data")
}

func exactRationalSeriesRadiusReport(parsedExpr ast.Expr, variable string, centerAST ast.Expr) (*seriesRadiusReport, bool, error) {
	isRational, err := isSeriesRationalCandidate(parsedExpr, variable)
	if err != nil {
		return nil, false, err
	}
	if !isRational {
		return nil, false, nil
	}

	combined := ast.NewAdd(parsedExpr, centerAST)
	shiftVar := chooseFreshAuxVar(combined, "s")
	shifted := substituteSymbolAST(parsedExpr, variable, ast.NewAdd(ast.NewVariable(shiftVar), centerAST))
	shiftedRF, builder, err := parseStandaloneRational(ast.Format(shifted), shiftVar)
	if err != nil {
		return nil, false, err
	}
	if !seriesBuilderHasConstantDerivation(builder) {
		return nil, false, fmt.Errorf("series_radius rational mode requires a rational expression in %s", variable)
	}
	denPoly, err := PolyMVToPolyOverFieldSafe(shiftedRF.Den, shiftVar)
	if err != nil {
		return nil, false, err
	}
	factors, err := FactorUnivariateQ(denPoly)
	if err != nil {
		return nil, false, err
	}

	type singularity struct {
		text string
		r2   *big.Rat
	}
	var singularities []singularity
	for _, factor := range factors {
		factor = normalizePolyOverFieldInput(factor)
		if factor == nil || factor.IsZero() || factor.Degree() == 0 {
			continue
		}
		switch factor.Degree() {
		case 1:
			root, r2, ok := linearFactorRootData(factor, shiftVar, centerAST)
			if ok {
				singularities = append(singularities, singularity{text: root, r2: r2})
			}
		case 2:
			roots, r2, ok := quadraticFactorRootData(factor, shiftVar, centerAST)
			if ok {
				for _, root := range roots {
					singularities = append(singularities, singularity{text: root, r2: r2})
				}
			}
		default:
			return nil, false, fmt.Errorf("series_radius exact rational mode currently supports denominator factors of degree at most 2")
		}
	}

	if len(singularities) == 0 {
		return &seriesRadiusReport{
			radiusText: "infinity",
			radiusEval: math.Inf(1),
			nearest:    nil,
			exact:      true,
		}, true, nil
	}
	minR2 := new(big.Rat).Set(singularities[0].r2)
	for _, s := range singularities[1:] {
		if s.r2.Cmp(minR2) < 0 {
			minR2 = new(big.Rat).Set(s.r2)
		}
	}
	var nearest []string
	for _, s := range singularities {
		if s.r2.Cmp(minR2) == 0 {
			nearest = append(nearest, s.text)
		}
	}
	sort.Strings(nearest)
	radius := formatExactRadiusFromSquare(minR2)
	return &seriesRadiusReport{
		radiusText: radius,
		radiusEval: radiusSquareToFloat(minR2),
		nearest:    nearest,
		exact:      true,
	}, true, nil
}

// SeriesRadiusCoefficientsString reports root/ratio diagnostics from explicit coefficients.
func SeriesRadiusCoefficientsString(coeffsRaw string) (string, error) {
	parts, err := parseBracketCSVList(coeffsRaw)
	if err != nil {
		return "", err
	}
	if len(parts) < 2 {
		return "", fmt.Errorf("series_radius_coeffs requires at least two coefficients")
	}
	coeffs := make([]*big.Rat, 0, len(parts))
	for _, part := range parts {
		parsed, err := parseStandaloneExpr(part)
		if err != nil {
			return "", err
		}
		rat, ok := evalNumericRat(parsed)
		if !ok || rat == nil {
			return "", fmt.Errorf("series_radius_coeffs currently requires exact rational coefficients")
		}
		coeffs = append(coeffs, new(big.Rat).Set(rat))
	}

	if ratio, ok := constantCoefficientRatio(coeffs); ok {
		radius := reciprocalAbsRat(ratio)
		return "radius = " + radius + "\nmethod = exact ratio test from supplied coefficients\ntermwise differentiation/integration valid for |z| < " + radius, nil
	}

	estimate := cauchyHadamardEstimate(coeffs)
	return fmt.Sprintf("radius ≈ %.12g\nmethod = finite Cauchy-Hadamard estimate from supplied coefficients\ntermwise differentiation/integration expected for |z| < radius", estimate), nil
}

func linearFactorRootData(f *PolyOverField, variable string, center ast.Expr) (string, *big.Rat, bool) {
	a := polyCoefficientRat(f, 1)
	b := polyCoefficientRat(f, 0)
	if a == nil || b == nil || a.Sign() == 0 {
		return "", nil, false
	}
	rootShift := new(big.Rat).Neg(new(big.Rat).Quo(new(big.Rat).Set(b), new(big.Rat).Set(a)))
	rootShiftText := rootShift.RatString()
	root := rootShiftText
	if ast.Format(center) != "0" {
		if combined, err := addStandaloneStrings(ast.Format(center), rootShiftText, variable); err == nil {
			root = combined
		} else {
			root = ast.Format(center) + " + (" + rootShiftText + ")"
		}
	}
	r2 := new(big.Rat).Mul(rootShift, rootShift)
	return root, r2, true
}

func quadraticFactorRootData(f *PolyOverField, variable string, center ast.Expr) ([]string, *big.Rat, bool) {
	a := polyCoefficientRat(f, 2)
	b := polyCoefficientRat(f, 1)
	c := polyCoefficientRat(f, 0)
	if a == nil || c == nil || a.Sign() == 0 {
		return nil, nil, false
	}
	r2 := new(big.Rat).Quo(new(big.Rat).Set(c), new(big.Rat).Set(a))
	if r2.Sign() <= 0 {
		return nil, nil, false
	}
	disc := new(big.Rat).Sub(new(big.Rat).Mul(new(big.Rat).Set(b), new(big.Rat).Set(b)), new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(new(big.Rat).Set(a), new(big.Rat).Set(c))))
	den := new(big.Rat).Mul(big.NewRat(2, 1), new(big.Rat).Set(a))
	discText := disc.RatString()
	root1Shift := "((-" + b.RatString() + ") + sqrt(" + discText + "))/(" + den.RatString() + ")"
	root2Shift := "((-" + b.RatString() + ") - sqrt(" + discText + "))/(" + den.RatString() + ")"
	root1 := root1Shift
	root2 := root2Shift
	if ast.Format(center) != "0" {
		root1 = ast.Format(center) + " + (" + root1Shift + ")"
		root2 = ast.Format(center) + " + (" + root2Shift + ")"
	}
	return []string{root1, root2}, r2, true
}

func polyCoefficientRat(p *PolyOverField, exp int) *big.Rat {
	p = normalizePolyOverFieldInput(p)
	if exp == 0 {
		return rationalFuncToConstRat(p.Const)
	}
	for term := p.Head; term != nil; term = term.Next {
		if term.Exp == exp {
			return rationalFuncToConstRat(term.Coeff)
		}
	}
	return big.NewRat(0, 1)
}

func rationalFuncToConstRat(r *RationalFunc) *big.Rat {
	if r == nil || !r.IsConstant() || r.Num == nil || r.Num.Const == nil || r.Den == nil || r.Den.Const == nil || r.Den.Const.Sign() == 0 {
		return nil
	}
	return new(big.Rat).Quo(new(big.Rat).Set(r.Num.Const), new(big.Rat).Set(r.Den.Const))
}

func formatExactRadiusFromSquare(r2 *big.Rat) string {
	if r2 == nil {
		return "unknown"
	}
	if r2.Sign() == 0 {
		return "0"
	}
	if n, ok := perfectSquareBigInt(r2.Num()); ok {
		if d, ok := perfectSquareBigInt(r2.Denom()); ok {
			return new(big.Rat).SetFrac(n, d).RatString()
		}
	}
	return "sqrt(" + r2.RatString() + ")"
}

func perfectSquareBigInt(n *big.Int) (*big.Int, bool) {
	if n == nil || n.Sign() < 0 {
		return nil, false
	}
	root := new(big.Int).Sqrt(n)
	if new(big.Int).Mul(root, root).Cmp(n) == 0 {
		return root, true
	}
	return nil, false
}

func constantCoefficientRatio(coeffs []*big.Rat) (*big.Rat, bool) {
	var ratio *big.Rat
	for i := 0; i+1 < len(coeffs); i++ {
		if coeffs[i] == nil || coeffs[i].Sign() == 0 {
			return nil, false
		}
		current := new(big.Rat).Quo(new(big.Rat).Set(coeffs[i+1]), new(big.Rat).Set(coeffs[i]))
		if ratio == nil {
			ratio = current
			continue
		}
		if current.Cmp(ratio) != 0 {
			return nil, false
		}
	}
	if ratio == nil {
		return nil, false
	}
	return ratio, true
}

func reciprocalAbsRat(r *big.Rat) string {
	if r == nil || r.Sign() == 0 {
		return "infinity"
	}
	abs := new(big.Rat).Abs(r)
	return new(big.Rat).Inv(abs).RatString()
}

func cauchyHadamardEstimate(coeffs []*big.Rat) float64 {
	maxRoot := 0.0
	for n := 1; n < len(coeffs); n++ {
		if coeffs[n] == nil || coeffs[n].Sign() == 0 {
			continue
		}
		f, _ := new(big.Float).SetRat(new(big.Rat).Abs(coeffs[n])).Float64()
		root := math.Pow(f, 1.0/float64(n))
		if root > maxRoot {
			maxRoot = root
		}
	}
	if maxRoot == 0 {
		return math.Inf(1)
	}
	return 1 / maxRoot
}

func formatSeriesRadiusReport(report *seriesRadiusReport, variable string, centerAST ast.Expr) string {
	if report == nil {
		return "radius = unknown"
	}
	lines := []string{"radius = " + report.radiusText}
	if report.exact {
		lines = append(lines, "mode = exact nearest-singularity report")
	} else {
		lines = append(lines, "mode = certified lower bound from supported singularity data")
	}
	if len(report.nearest) == 0 {
		lines = append(lines, "nearest singularities = []")
	} else {
		lines = append(lines, "nearest singularities = ["+strings.Join(report.nearest, ", ")+"]")
	}
	if report.radiusText == "infinity" {
		lines = append(lines, "termwise differentiation/integration valid on the whole plane")
	} else {
		lines = append(lines, "termwise differentiation/integration valid for |"+variable+"-("+ast.Format(centerAST)+")| < "+report.radiusText)
	}
	return strings.Join(lines, "\n")
}

func elementarySeriesRadiusReport(parsedExpr ast.Expr, variable string, centerAST ast.Expr) (*seriesRadiusReport, bool) {
	combined := ast.NewAdd(parsedExpr, centerAST)
	shiftVar := chooseFreshAuxVar(combined, "s")
	shifted := substituteSymbolAST(parsedExpr, variable, ast.NewAdd(ast.NewVariable(shiftVar), centerAST))
	return elementarySeriesRadiusReportShifted(shifted, shiftVar, centerAST)
}

func elementarySeriesRadiusReportShifted(expr ast.Expr, shiftVar string, centerAST ast.Expr) (*seriesRadiusReport, bool) {
	if expr == nil {
		return &seriesRadiusReport{radiusText: "infinity", radiusEval: math.Inf(1), exact: true}, true
	}
	if isEntireSeriesExpr(expr, shiftVar) {
		return &seriesRadiusReport{radiusText: "infinity", radiusEval: math.Inf(1), exact: true}, true
	}
	switch n := expr.(type) {
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul:
			left, okLeft := elementarySeriesRadiusReportShifted(n.Left, shiftVar, centerAST)
			right, okRight := elementarySeriesRadiusReportShifted(n.Right, shiftVar, centerAST)
			if !okLeft || !okRight {
				return nil, false
			}
			return combineSeriesRadiusReports(left, right), true
		}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil || len(n.Args) != 1 {
			return nil, false
		}
		name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
		switch name {
		case "log", "sqrt":
			if rootText, radiusText, radiusEval, ok := affineBranchPointData(n.Args[0], shiftVar, centerAST); ok {
				return &seriesRadiusReport{
					radiusText: radiusText,
					radiusEval: radiusEval,
					nearest:    []string{rootText},
					exact:      true,
				}, true
			}
		case "tan", "sec":
			if radiusText, radiusEval, nearest, ok := centeredTrigPoleData(n.Args[0], shiftVar, centerAST); ok {
				return &seriesRadiusReport{
					radiusText: radiusText,
					radiusEval: radiusEval,
					nearest:    nearest,
					exact:      true,
				}, true
			}
		case "exp", "sin", "cos", "sinh", "cosh":
			if isEntireSeriesExpr(n.Args[0], shiftVar) {
				return &seriesRadiusReport{radiusText: "infinity", radiusEval: math.Inf(1), exact: true}, true
			}
		}
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryPlus || n.Op == ast.UnaryMinus {
			return elementarySeriesRadiusReportShifted(n.Expr, shiftVar, centerAST)
		}
	}
	return nil, false
}

func combineSeriesRadiusReports(left, right *seriesRadiusReport) *seriesRadiusReport {
	if left == nil {
		return right
	}
	if right == nil {
		return left
	}
	if math.IsInf(left.radiusEval, 1) {
		return cloneSeriesRadiusReport(right)
	}
	if math.IsInf(right.radiusEval, 1) {
		return cloneSeriesRadiusReport(left)
	}
	if left.radiusEval < right.radiusEval {
		return cloneSeriesRadiusReport(left)
	}
	if right.radiusEval < left.radiusEval {
		return cloneSeriesRadiusReport(right)
	}
	merged := cloneSeriesRadiusReport(left)
	merged.exact = false
	for _, item := range right.nearest {
		if !containsString(merged.nearest, item) {
			merged.nearest = append(merged.nearest, item)
		}
	}
	sort.Strings(merged.nearest)
	return merged
}

func cloneSeriesRadiusReport(in *seriesRadiusReport) *seriesRadiusReport {
	if in == nil {
		return nil
	}
	out := *in
	if len(in.nearest) > 0 {
		out.nearest = append([]string(nil), in.nearest...)
	}
	return &out
}

func containsString(items []string, want string) bool {
	for _, item := range items {
		if item == want {
			return true
		}
	}
	return false
}

func radiusSquareToFloat(r2 *big.Rat) float64 {
	if r2 == nil || r2.Sign() < 0 {
		return math.NaN()
	}
	f, _ := new(big.Float).SetRat(r2).Float64()
	return math.Sqrt(f)
}

func isEntireSeriesExpr(expr ast.Expr, variable string) bool {
	if expr == nil {
		return true
	}
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		return true
	case *ast.Symbol:
		return n.Name == variable
	case *ast.UnaryExpr:
		return (n.Op == ast.UnaryPlus || n.Op == ast.UnaryMinus) && isEntireSeriesExpr(n.Expr, variable)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul:
			return isEntireSeriesExpr(n.Left, variable) && isEntireSeriesExpr(n.Right, variable)
		case ast.BinaryDiv:
			return isEntireSeriesExpr(n.Left, variable) && isConstantSeriesExpr(n.Right, variable)
		case ast.BinaryPow:
			exp, ok := evalNumericRat(n.Right)
			return ok && exp != nil && exp.IsInt() && exp.Sign() >= 0 && isEntireSeriesExpr(n.Left, variable)
		}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil || len(n.Args) != 1 {
			return false
		}
		switch strings.ToLower(strings.TrimSpace(n.Callee.Name)) {
		case "exp", "sin", "cos", "sinh", "cosh":
			return isEntireSeriesExpr(n.Args[0], variable)
		}
	}
	return false
}

func isConstantSeriesExpr(expr ast.Expr, variable string) bool {
	return expr != nil && !containsVariable(expr, variable)
}

func affineBranchPointData(arg ast.Expr, shiftVar string, centerAST ast.Expr) (string, string, float64, bool) {
	a, b, ok := extractShiftedAffineRat(arg, shiftVar)
	if !ok || a.Sign() == 0 {
		return "", "", 0, false
	}
	rootShift := new(big.Rat).Neg(new(big.Rat).Quo(new(big.Rat).Set(b), new(big.Rat).Set(a)))
	radiusText := new(big.Rat).Abs(new(big.Rat).Set(rootShift)).RatString()
	if radiusText == "0" {
		return formatCenteredShiftPoint(centerAST, "0"), "0", 0, true
	}
	rootText := formatCenteredShiftPoint(centerAST, rootShift.RatString())
	radiusEval, _ := new(big.Float).SetRat(new(big.Rat).Abs(rootShift)).Float64()
	return rootText, radiusText, radiusEval, true
}

func centeredTrigPoleData(arg ast.Expr, shiftVar string, centerAST ast.Expr) (string, float64, []string, bool) {
	a, b, ok := extractShiftedAffineRat(arg, shiftVar)
	if !ok || a.Sign() == 0 || b.Sign() != 0 {
		return "", 0, nil, false
	}
	absA := new(big.Rat).Abs(new(big.Rat).Set(a))
	den := new(big.Rat).Mul(big.NewRat(2, 1), absA)
	radiusText := formatPiOverRat(den)
	aFloat, _ := new(big.Float).SetRat(absA).Float64()
	radiusEval := math.Pi / (2 * aFloat)
	nearest := []string{
		formatCenteredShiftPoint(centerAST, radiusText),
		formatCenteredShiftPoint(centerAST, "-("+radiusText+")"),
	}
	sort.Strings(nearest)
	return radiusText, radiusEval, nearest, true
}

func formatPiOverRat(den *big.Rat) string {
	if den == nil || den.Sign() == 0 {
		return "infinity"
	}
	if den.Cmp(big.NewRat(1, 1)) == 0 {
		return "pi"
	}
	return "pi/(" + den.RatString() + ")"
}

func formatCenteredShiftPoint(centerAST ast.Expr, shiftText string) string {
	centerText := ast.Format(centerAST)
	switch {
	case centerText == "0":
		if parsed, err := parseStandaloneExpr(shiftText); err == nil {
			return simplifyStandaloneFormattedExpr(parsed, "x")
		}
		return shiftText
	case shiftText == "0":
		return centerText
	default:
		return centerText + " + (" + shiftText + ")"
	}
}

func extractShiftedAffineRat(expr ast.Expr, variable string) (*big.Rat, *big.Rat, bool) {
	if expr == nil {
		return nil, nil, false
	}
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return nil, nil, false
		}
		return big.NewRat(0, 1), new(big.Rat).Set(n.Value), true
	case *ast.Symbol:
		if n == nil {
			return nil, nil, false
		}
		if n.Name == variable {
			return big.NewRat(1, 1), big.NewRat(0, 1), true
		}
		return nil, nil, false
	case *ast.UnaryExpr:
		if n == nil {
			return nil, nil, false
		}
		a, b, ok := extractShiftedAffineRat(n.Expr, variable)
		if !ok {
			return nil, nil, false
		}
		switch n.Op {
		case ast.UnaryPlus:
			return a, b, true
		case ast.UnaryMinus:
			return new(big.Rat).Neg(a), new(big.Rat).Neg(b), true
		default:
			return nil, nil, false
		}
	case *ast.BinaryExpr:
		if n == nil {
			return nil, nil, false
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			a1, b1, ok1 := extractShiftedAffineRat(n.Left, variable)
			a2, b2, ok2 := extractShiftedAffineRat(n.Right, variable)
			if !ok1 || !ok2 {
				return nil, nil, false
			}
			if n.Op == ast.BinaryAdd {
				return new(big.Rat).Add(a1, a2), new(big.Rat).Add(b1, b2), true
			}
			return new(big.Rat).Sub(a1, a2), new(big.Rat).Sub(b1, b2), true
		case ast.BinaryMul:
			if c, ok := evalNumericRat(n.Left); ok && c != nil {
				a, b, okAffine := extractShiftedAffineRat(n.Right, variable)
				if !okAffine {
					return nil, nil, false
				}
				return new(big.Rat).Mul(c, a), new(big.Rat).Mul(c, b), true
			}
			if c, ok := evalNumericRat(n.Right); ok && c != nil {
				a, b, okAffine := extractShiftedAffineRat(n.Left, variable)
				if !okAffine {
					return nil, nil, false
				}
				return new(big.Rat).Mul(c, a), new(big.Rat).Mul(c, b), true
			}
			return nil, nil, false
		case ast.BinaryDiv:
			c, ok := evalNumericRat(n.Right)
			if !ok || c == nil || c.Sign() == 0 {
				return nil, nil, false
			}
			a, b, okAffine := extractShiftedAffineRat(n.Left, variable)
			if !okAffine {
				return nil, nil, false
			}
			return new(big.Rat).Quo(a, c), new(big.Rat).Quo(b, c), true
		}
	}
	return nil, nil, false
}
