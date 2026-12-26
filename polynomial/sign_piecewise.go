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

type signRootSpec struct {
	factorKey   string
	factor      *PolyOverField
	breakpoints []signOrderedBreakpoint
}

type signOrderedBreakpoint struct {
	rootAST      ast.Expr
	rationalRoot *big.Rat
}

type signChartBreakpointTerm struct {
	breakpoint signOrderedBreakpoint
	coeff      *big.Rat
}

func matchNumericScaledUnaryCall(expr ast.Expr, predicate func(ast.Expr) bool) (*big.Rat, *ast.CallExpr, bool) {
	if expr == nil {
		return nil, nil, false
	}
	scale := big.NewRat(1, 1)
	factors := make([]ast.Expr, 0, 4)
	if !collectScaledUnaryFactors(expr, scale, &factors) {
		return nil, nil, false
	}
	var target *ast.CallExpr
	for _, factor := range factors {
		if target == nil && predicate(factor) {
			target = factor.(*ast.CallExpr)
			continue
		}
		return nil, nil, false
	}
	if target == nil {
		return nil, nil, false
	}
	return scale, target, true
}

func matchNumericScaledSignCall(expr ast.Expr) (*big.Rat, *ast.CallExpr, bool) {
	return matchNumericScaledUnaryCall(expr, isSignLikeCall)
}

func matchNumericScaledAbsCall(expr ast.Expr) (*big.Rat, *ast.CallExpr, bool) {
	return matchNumericScaledUnaryCall(expr, isAbsLikeCall)
}

func collectScaledUnaryFactors(expr ast.Expr, scale *big.Rat, out *[]ast.Expr) bool {
	if expr == nil || scale == nil {
		return false
	}
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e == nil {
			return false
		}
		switch e.Op {
		case ast.UnaryPlus:
			return collectScaledUnaryFactors(e.Expr, scale, out)
		case ast.UnaryMinus:
			scale.Neg(scale)
			return collectScaledUnaryFactors(e.Expr, scale, out)
		default:
			return false
		}
	case *ast.BinaryExpr:
		if e == nil {
			return false
		}
		switch e.Op {
		case ast.BinaryMul:
			return collectScaledUnaryFactors(e.Left, scale, out) && collectScaledUnaryFactors(e.Right, scale, out)
		case ast.BinaryDiv:
			if rat, ok := extractNumericConstant(e.Right); ok && rat != nil && rat.Sign() != 0 {
				scale.Quo(scale, rat)
				return collectScaledUnaryFactors(e.Left, scale, out)
			}
		}
	}
	if rat, ok := extractNumericConstant(expr); ok && rat != nil {
		scale.Mul(scale, rat)
		return true
	}
	*out = append(*out, expr)
	return true
}

func tryIntegratePiecewiseRationalSign(expr ast.Expr, variable string) (string, bool) {
	scale, target, ok := matchNumericScaledSignCall(expr)
	if !ok || target == nil || len(target.Args) != 1 {
		return "", false
	}
	primitive, ok := buildPiecewiseSignPrimitiveAST(scale, target.Args[0], variable)
	if !ok || primitive == nil {
		return "", false
	}
	return formatPiecewiseSignExpr(primitive, variable), true
}

func tryIntegratePiecewiseRationalAbs(expr ast.Expr, variable string) (string, bool) {
	scale, target, ok := matchNumericScaledAbsCall(expr)
	if !ok || target == nil || len(target.Args) != 1 {
		return "", false
	}
	primitive, ok := buildPiecewiseAbsPrimitiveAST(scale, target.Args[0], variable)
	if !ok || primitive == nil {
		return "", false
	}
	return formatPiecewiseSignExpr(primitive, variable), true
}

func formatPiecewiseSignExpr(expr ast.Expr, variable string) string {
	if expr == nil {
		return "0"
	}
	raw := ast.Format(rewriteNeutralElements(cloneExprAST(expr)))
	if strings.TrimSpace(raw) == "" {
		return "0"
	}
	out, err := SimplifyString(raw, variable)
	if err == nil && strings.TrimSpace(out) != "" {
		return out
	}
	return raw
}

func distributionalSignDerivativeAST(arg, argDeriv ast.Expr, variable string) (ast.Expr, error) {
	if arg == nil {
		return nil, fmt.Errorf("derivative of sgn requires an argument")
	}
	if containsExplicitImaginaryUnitAST(arg) {
		return nil, fmt.Errorf("derivative of sgn is only supported under real distribution semantics")
	}
	cc, err := evalStandaloneComplexSymbolicExpr(arg)
	if err != nil || cc == nil {
		return nil, fmt.Errorf("derivative of sgn is only supported under real distribution semantics")
	}
	cc = collapseStandaloneComplexConstExpr(cc)
	if !isZeroStandaloneComplexExpr(cc.Im) {
		return nil, fmt.Errorf("derivative of sgn is only supported under real distribution semantics")
	}
	realArgText := simplifyStandaloneFormattedExpr(cc.Re, variable)
	realArg, err := parseStandaloneExpr(realArgText)
	if err != nil {
		return nil, err
	}
	if argDeriv == nil || isZeroExprAST(argDeriv) {
		return zeroExprAST(), nil
	}
	argDerivText := simplifyStandaloneFormattedExpr(argDeriv, variable)
	argDerivAST, err := parseStandaloneExpr(argDerivText)
	if err != nil {
		return nil, err
	}
	return rewriteNeutralElements(ast.NewMul(
		ast.NewNumberLiteral(big.NewRat(2, 1)),
		ast.NewMul(ast.NewCall(impulseHead, realArg), argDerivAST),
	)), nil
}

// halfOfDistribution is half of what distributionalSignDerivativeAST returns, 0 or 2*dirac(u)*u'.
func halfOfDistribution(twice ast.Expr) ast.Expr {
	if product, ok := twice.(*ast.BinaryExpr); ok && product.Op == ast.BinaryMul {
		if q, ok := evalNumericRat(product.Left); ok && q.Cmp(big.NewRat(2, 1)) == 0 {
			return product.Right
		}
	}
	return rewriteNeutralElements(ast.NewMul(ast.NewNumberLiteral(big.NewRat(1, 2)), twice))
}

func isZeroExprAST(expr ast.Expr) bool {
	rat, ok := evalNumericRat(expr)
	return ok && rat != nil && rat.Sign() == 0
}

func containsExplicitImaginaryUnitAST(expr ast.Expr) bool {
	if expr == nil {
		return false
	}
	switch e := expr.(type) {
	case *ast.Symbol:
		if e == nil {
			return false
		}
		return normalizeStandaloneVariable(e.Name, "") == "i"
	case *ast.ComplexLiteral:
		if e == nil || e.Imag == nil {
			return false
		}
		if im, _ := e.Imag.Rat(nil); im != nil {
			return im.Sign() != 0
		}
		return true
	case *ast.UnaryExpr:
		if e == nil {
			return false
		}
		return containsExplicitImaginaryUnitAST(e.Expr)
	case *ast.BinaryExpr:
		if e == nil {
			return false
		}
		return containsExplicitImaginaryUnitAST(e.Left) || containsExplicitImaginaryUnitAST(e.Right)
	case *ast.CallExpr:
		if e == nil {
			return false
		}
		for _, arg := range e.Args {
			if containsExplicitImaginaryUnitAST(arg) {
				return true
			}
		}
		return false
	default:
		return false
	}
}

func signAbsArgumentAST(variable string, bp signOrderedBreakpoint) ast.Expr {
	if bp.rationalRoot != nil {
		switch bp.rationalRoot.Sign() {
		case -1:
			return ast.NewAdd(&ast.Symbol{Name: variable}, ast.NewNumberLiteral(new(big.Rat).Abs(new(big.Rat).Set(bp.rationalRoot))))
		case 0:
			return &ast.Symbol{Name: variable}
		default:
			return ast.NewSub(&ast.Symbol{Name: variable}, ast.NewNumberLiteral(new(big.Rat).Set(bp.rationalRoot)))
		}
	}
	return ast.NewSub(&ast.Symbol{Name: variable}, cloneExprAST(bp.rootAST))
}

func buildPiecewiseSignPrimitiveAST(scale *big.Rat, arg ast.Expr, variable string) (ast.Expr, bool) {
	if scale == nil || arg == nil || variable == "" {
		return nil, false
	}
	argText := simplifyStandaloneFormattedExpr(arg, variable)
	rf, _, err := parseStandaloneRational(argText, variable)
	if err != nil || rf == nil {
		return nil, false
	}
	rf = rf.Simplify()
	if rf.IsZero() {
		return zeroExprAST(), true
	}
	numPoly, err := PolyMVToPolyOverFieldSafe(rf.Num, variable)
	if err != nil {
		return nil, false
	}
	denPoly, err := PolyMVToPolyOverFieldSafe(rf.Den, variable)
	if err != nil {
		return nil, false
	}
	leftSign, err := signOfRationalAtMinusInfinity(numPoly, denPoly)
	if err != nil {
		return nil, false
	}
	breakpoints, err := orderedPiecewiseSignBreakpoints(numPoly, denPoly, variable)
	if err != nil {
		return nil, false
	}
	if leftSign == 0 && len(breakpoints) == 0 {
		return zeroExprAST(), true
	}
	baseCoeff, terms := piecewiseSignChartTerms(scale, leftSign, breakpoints)
	result := scaledStandaloneExprAST(baseCoeff, &ast.Symbol{Name: variable})
	for _, term := range terms {
		if term.breakpoint.rootAST == nil {
			return nil, false
		}
		absArg := signAbsArgumentAST(variable, term.breakpoint)
		result = ast.NewAdd(result, scaledStandaloneExprAST(term.coeff, ast.NewCall("abs", absArg)))
	}
	return rewriteNeutralElements(result), true
}

func buildPiecewiseAbsPrimitiveAST(scale *big.Rat, arg ast.Expr, variable string) (ast.Expr, bool) {
	if scale == nil || arg == nil || variable == "" {
		return nil, false
	}
	argText := simplifyStandaloneFormattedExpr(arg, variable)
	rf, _, err := parseStandaloneRational(argText, variable)
	if err != nil || rf == nil {
		return nil, false
	}
	rf = rf.Simplify()
	if rf.IsZero() {
		return zeroExprAST(), true
	}
	numPoly, err := PolyMVToPolyOverFieldSafe(rf.Num, variable)
	if err != nil {
		return nil, false
	}
	denPoly, err := PolyMVToPolyOverFieldSafe(rf.Den, variable)
	if err != nil {
		return nil, false
	}
	_, oddDenRoots, err := realOddMultiplicitySignRoots(denPoly, variable)
	if err != nil || len(oddDenRoots) > 0 {
		return nil, false
	}
	leftSign, err := signOfRationalAtMinusInfinity(numPoly, denPoly)
	if err != nil {
		return nil, false
	}
	breakpoints, err := orderedPiecewiseSignBreakpoints(numPoly, NewPolyOverFieldConst(rationalOne), variable)
	if err != nil {
		return nil, false
	}
	primitiveText, err := integrateStringSentinel(argText, variable)
	if err != nil || primitiveText == "" || primitiveText == "Non-elementary integral" {
		return nil, false
	}
	primitiveAST, err := parseStandaloneExpr(primitiveText)
	if err != nil {
		return nil, false
	}
	primitiveAST = normalizeStandaloneExpr(primitiveAST, variable)
	baseCoeff, terms := piecewiseSignChartTerms(scale, leftSign, breakpoints)
	result := scaledStandaloneExprAST(baseCoeff, primitiveAST)
	for _, term := range terms {
		if term.breakpoint.rootAST == nil {
			return nil, false
		}
		rootValueText, err := substituteSingleVarIntoString(primitiveText, variable, cloneExprAST(term.breakpoint.rootAST))
		if err != nil {
			return nil, false
		}
		rootValueAST, err := parseStandaloneExpr(rootValueText)
		if err != nil {
			return nil, false
		}
		rootValueAST = normalizeStandaloneExpr(rootValueAST, variable)
		signedJump := ast.NewMul(
			ast.NewCall("sgn", signAbsArgumentAST(variable, term.breakpoint)),
			ast.NewSub(cloneExprAST(primitiveAST), rootValueAST),
		)
		result = ast.NewAdd(result, scaledStandaloneExprAST(term.coeff, signedJump))
	}
	return rewriteNeutralElements(result), true
}

func piecewiseSignChartTerms(scale *big.Rat, leftSign int, breakpoints []signOrderedBreakpoint) (*big.Rat, []signChartBreakpointTerm) {
	if scale == nil || leftSign == 0 {
		return big.NewRat(0, 1), nil
	}
	rightSign := leftSign
	if len(breakpoints)%2 == 1 {
		rightSign = -rightSign
	}
	baseCoeff := new(big.Rat).Mul(new(big.Rat).Set(scale), big.NewRat(int64(leftSign+rightSign), 2))
	terms := make([]signChartBreakpointTerm, 0, len(breakpoints))
	currentSign := leftSign
	for _, bp := range breakpoints {
		terms = append(terms, signChartBreakpointTerm{
			breakpoint: bp,
			coeff:      new(big.Rat).Mul(new(big.Rat).Set(scale), big.NewRat(int64(-currentSign), 1)),
		})
		currentSign = -currentSign
	}
	return baseCoeff, terms
}

func orderedPiecewiseSignBreakpoints(numPoly, denPoly *PolyOverField, variable string) ([]signOrderedBreakpoint, error) {
	numSpecs, numFactors, err := realOddMultiplicitySignRoots(numPoly, variable)
	if err != nil {
		return nil, err
	}
	denSpecs, denFactors, err := realOddMultiplicitySignRoots(denPoly, variable)
	if err != nil {
		return nil, err
	}
	rootPoly := NewPolyOverFieldConst(rationalOne)
	for _, factor := range numFactors {
		rootPoly = rootPoly.Mul(factor)
	}
	for _, factor := range denFactors {
		rootPoly = rootPoly.Mul(factor)
	}
	rootPoly = normalizePolyOverFieldInput(rootPoly)
	if rootPoly == nil || rootPoly.IsZero() || rootPoly.Degree() <= 0 {
		return nil, nil
	}

	intervals, err := isolateRealRootIntervals(rootPoly)
	if err != nil {
		return nil, err
	}
	if len(intervals) == 0 {
		return nil, nil
	}

	specs := append(append([]signRootSpec(nil), numSpecs...), denSpecs...)
	if len(specs) == 0 {
		return nil, nil
	}
	ordered := make([]signOrderedBreakpoint, len(intervals))
	used := make([]bool, len(intervals))

	for _, spec := range specs {
		if spec.factor == nil || len(spec.breakpoints) == 0 {
			return nil, fmt.Errorf("missing sign breakpoint data for %s", spec.factorKey)
		}
		matches, err := matchSignFactorIntervals(spec.factor, intervals)
		if err != nil {
			return nil, err
		}
		if len(matches) != len(spec.breakpoints) {
			return nil, fmt.Errorf("expected %d sign breakpoints for %s, got %d", len(spec.breakpoints), spec.factorKey, len(matches))
		}
		sort.Ints(matches)
		for i, index := range matches {
			if used[index] {
				return nil, fmt.Errorf("duplicate sign breakpoint assignment for %s", spec.factorKey)
			}
			ordered[index] = cloneSignOrderedBreakpoint(spec.breakpoints[i])
			used[index] = true
		}
	}

	for i := range ordered {
		if ordered[i].rootAST == nil {
			return nil, fmt.Errorf("unassigned sign breakpoint interval %d", i)
		}
	}
	return ordered, nil
}

func realOddMultiplicitySignRoots(poly *PolyOverField, variable string) ([]signRootSpec, []*PolyOverField, error) {
	poly = normalizePolyOverFieldInput(poly)
	if poly == nil || poly.IsZero() || poly.Degree() <= 0 {
		return nil, nil, nil
	}
	factors, err := FactorUnivariateQ(poly)
	if err != nil {
		return nil, nil, err
	}
	counts := make(map[string]int)
	byKey := make(map[string]*PolyOverField)
	for _, factor := range factors {
		factor = normalizePolyOverFieldInput(factor)
		if factor == nil || factor.IsZero() || factor.Degree() <= 0 {
			continue
		}
		key := factor.String()
		counts[key]++
		byKey[key] = factor
	}

	keys := make([]string, 0, len(counts))
	for key, count := range counts {
		if count%2 == 1 {
			keys = append(keys, key)
		}
	}
	sort.Strings(keys)

	specs := make([]signRootSpec, 0, len(keys))
	rootFactors := make([]*PolyOverField, 0, len(keys))
	for _, key := range keys {
		factor := byKey[key]
		if factor == nil || factor.Degree() <= 0 {
			continue
		}
		switch factor.Degree() {
		case 1:
			root, err := signLinearRootRat(factor)
			if err != nil {
				return nil, nil, err
			}
			rootAST, err := parseStandaloneExpr(root.RatString())
			if err != nil {
				return nil, nil, err
			}
			specs = append(specs, signRootSpec{
				factorKey: key,
				factor:    factor,
				breakpoints: []signOrderedBreakpoint{{
					rootAST:      rootAST,
					rationalRoot: new(big.Rat).Set(root),
				}},
			})
			rootFactors = append(rootFactors, factor)
		case 2:
			small, large, hasRealRoots, err := signQuadraticOrderedRootsAST(factor, variable)
			if err != nil {
				return nil, nil, err
			}
			if !hasRealRoots {
				continue
			}
			specs = append(specs, signRootSpec{
				factorKey: key,
				factor:    factor,
				breakpoints: []signOrderedBreakpoint{
					{rootAST: cloneExprAST(small)},
					{rootAST: cloneExprAST(large)},
				},
			})
			rootFactors = append(rootFactors, factor)
		default:
			intervals, err := isolateRealRootIntervals(factor)
			if err != nil {
				return nil, nil, err
			}
			if len(intervals) == 0 {
				continue
			}
			breakpoints, err := signHigherDegreeOrderedRootsAST(factor, variable)
			if err != nil {
				return nil, nil, fmt.Errorf("sign chart requires unsupported exact real roots for factor %s: %w", key, err)
			}
			if len(breakpoints) != len(intervals) {
				return nil, nil, fmt.Errorf("failed to assign exact real roots for factor %s", key)
			}
			specs = append(specs, signRootSpec{
				factorKey:   key,
				factor:      factor,
				breakpoints: breakpoints,
			})
			rootFactors = append(rootFactors, factor)
		}
	}
	return specs, rootFactors, nil
}

func cloneSignOrderedBreakpoint(bp signOrderedBreakpoint) signOrderedBreakpoint {
	cloned := signOrderedBreakpoint{
		rootAST: cloneExprAST(bp.rootAST),
	}
	if bp.rationalRoot != nil {
		cloned.rationalRoot = new(big.Rat).Set(bp.rationalRoot)
	}
	return cloned
}

func matchSignFactorIntervals(factor *PolyOverField, intervals []rationalInterval) ([]int, error) {
	if factor == nil {
		return nil, fmt.Errorf("nil sign factor")
	}
	matches := make([]int, 0, len(intervals))
	for i, interval := range intervals {
		loSign, err := evalPolyOverFieldAtRatSign(factor, interval.Lo)
		if err != nil {
			return nil, err
		}
		hiSign, err := evalPolyOverFieldAtRatSign(factor, interval.Hi)
		if err != nil {
			return nil, err
		}
		if loSign == 0 || hiSign == 0 || loSign == -hiSign {
			matches = append(matches, i)
		}
	}
	return matches, nil
}

func signHigherDegreeOrderedRootsAST(factor *PolyOverField, variable string) ([]signOrderedBreakpoint, error) {
	factor = normalizePolyOverFieldInput(factor)
	if factor == nil || factor.IsZero() || factor.Degree() <= 0 {
		return nil, nil
	}
	intervals, err := isolateRealRootIntervals(factor)
	if err != nil {
		return nil, err
	}
	if len(intervals) == 0 {
		return nil, nil
	}
	if roots, ok, err := signBinomialRealRootsAST(factor, variable); ok || err != nil {
		if err != nil {
			return nil, err
		}
		if len(roots) != len(intervals) {
			return nil, fmt.Errorf("expected %d real binomial roots, got %d", len(intervals), len(roots))
		}
		return roots, nil
	}
	rootResult := BuildExactRootExpressions(factor)
	if !rootResult.Supported {
		return nil, fmt.Errorf("%s", rootResult.Reason)
	}
	ordered := make([]signOrderedBreakpoint, len(intervals))
	used := make([]bool, len(intervals))
	for _, root := range rootResult.Roots {
		rootExpr := strings.TrimSpace(root.Expr)
		if rootExpr == "" {
			continue
		}
		rootAST, err := parseStandaloneExpr(rootExpr)
		if err != nil {
			return nil, err
		}
		index, isReal, err := matchApproxRealRootASTToUnusedInterval(rootAST, intervals, used)
		if err != nil {
			return nil, err
		}
		if !isReal || index < 0 {
			continue
		}
		ordered[index] = signOrderedBreakpoint{rootAST: rootAST}
		used[index] = true
	}
	for i := range ordered {
		if ordered[i].rootAST == nil {
			return nil, fmt.Errorf("could not match exact real root for interval %d", i)
		}
	}
	return ordered, nil
}

func signBinomialRealRootsAST(factor *PolyOverField, variable string) ([]signOrderedBreakpoint, bool, error) {
	coeffs, deg, ok, _ := monicConstantCoefficients(factor)
	if !ok || deg < 1 || !isMonicBinomial(coeffs, deg) {
		return nil, false, nil
	}
	minusC := new(big.Rat).Neg(coeffOrZero(coeffs, 0))
	if minusC.Sign() == 0 {
		return nil, false, nil
	}
	rootMagnitudeText := signPositiveNthRootText(new(big.Rat).Abs(new(big.Rat).Set(minusC)), deg)
	parseRoot := func(text string) (ast.Expr, error) {
		rootAST, err := parseStandaloneExpr(text)
		if err != nil {
			return nil, err
		}
		return rootAST, nil
	}
	if deg%2 == 1 {
		rootText := rootMagnitudeText
		if minusC.Sign() < 0 {
			rootText = "-(" + rootMagnitudeText + ")"
		}
		rootAST, err := parseRoot(rootText)
		if err != nil {
			return nil, true, err
		}
		return []signOrderedBreakpoint{{rootAST: rootAST}}, true, nil
	}
	if minusC.Sign() < 0 {
		return nil, true, nil
	}
	negRootAST, err := parseRoot("-(" + rootMagnitudeText + ")")
	if err != nil {
		return nil, true, err
	}
	posRootAST, err := parseRoot(rootMagnitudeText)
	if err != nil {
		return nil, true, err
	}
	return []signOrderedBreakpoint{{rootAST: negRootAST}, {rootAST: posRootAST}}, true, nil
}

func signPositiveNthRootText(value *big.Rat, deg int) string {
	if value == nil || value.Sign() <= 0 {
		return "0"
	}
	switch deg {
	case 1:
		return value.RatString()
	case 2:
		return "sqrt(" + value.RatString() + ")"
	case 3:
		return "cbrt(" + value.RatString() + ")"
	default:
		return "(" + value.RatString() + ")^(1/" + fmt.Sprintf("%d", deg) + ")"
	}
}

func matchApproxRealRootASTToUnusedInterval(rootAST ast.Expr, intervals []rationalInterval, used []bool) (int, bool, error) {
	value, err := evalSignRootComplex128(rootAST)
	if err != nil {
		return -1, false, err
	}
	if math.IsNaN(real(value)) || math.IsNaN(imag(value)) || math.IsInf(real(value), 0) || math.IsInf(imag(value), 0) {
		return -1, false, fmt.Errorf("non-finite exact root approximation")
	}
	if math.Abs(imag(value)) > 1e-7 {
		return -1, false, nil
	}
	index := -1
	for i, interval := range intervals {
		if used[i] || !signIntervalContainsApprox(interval, real(value)) {
			continue
		}
		if index >= 0 {
			return -1, false, fmt.Errorf("ambiguous exact real root interval assignment")
		}
		index = i
	}
	if index < 0 {
		return -1, false, nil
	}
	return index, true, nil
}

func signIntervalContainsApprox(interval rationalInterval, value float64) bool {
	lo, _ := new(big.Float).SetRat(interval.Lo).Float64()
	hi, _ := new(big.Float).SetRat(interval.Hi).Float64()
	scale := math.Max(1, math.Max(math.Abs(lo), math.Abs(hi)))
	tol := 1e-7 * scale
	if interval.Lo.Cmp(interval.Hi) == 0 {
		return math.Abs(value-lo) <= tol
	}
	return value >= lo-tol && value <= hi+tol
}

func evalSignRootComplex128(expr ast.Expr) (complex128, error) {
	if expr == nil {
		return 0, fmt.Errorf("nil exact root expression")
	}
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return 0, nil
		}
		f, _ := n.Value.Float64()
		return canonicalizeExactRootComplex128(complex(f, 0)), nil
	case *ast.ComplexLiteral:
		if n == nil {
			return 0, fmt.Errorf("invalid complex literal")
		}
		re, _ := n.Real.Float64()
		im, _ := n.Imag.Float64()
		return canonicalizeExactRootComplex128(complex(re, im)), nil
	case *ast.Symbol:
		if n == nil {
			return 0, fmt.Errorf("invalid symbol")
		}
		switch strings.ToLower(strings.TrimSpace(n.Name)) {
		case "i":
			return canonicalizeExactRootComplex128(complex(0, 1)), nil
		case "pi":
			return canonicalizeExactRootComplex128(complex(math.Pi, 0)), nil
		case "e":
			return canonicalizeExactRootComplex128(complex(math.E, 0)), nil
		default:
			return 0, fmt.Errorf("non-constant symbol %q in exact root expression", n.Name)
		}
	case *ast.UnaryExpr:
		value, err := evalSignRootComplex128(n.Expr)
		if err != nil {
			return 0, err
		}
		switch n.Op {
		case ast.UnaryPlus:
			return canonicalizeExactRootComplex128(value), nil
		case ast.UnaryMinus:
			return canonicalizeExactRootComplex128(-value), nil
		default:
			return 0, fmt.Errorf("unsupported unary operator")
		}
	case *ast.BinaryExpr:
		left, err := evalSignRootComplex128(n.Left)
		if err != nil {
			return 0, err
		}
		right, err := evalSignRootComplex128(n.Right)
		if err != nil {
			return 0, err
		}
		switch n.Op {
		case ast.BinaryAdd:
			return canonicalizeExactRootComplex128(left + right), nil
		case ast.BinarySub:
			return canonicalizeExactRootComplex128(left - right), nil
		case ast.BinaryMul:
			return canonicalizeExactRootComplex128(left * right), nil
		case ast.BinaryDiv:
			if cmplx.Abs(right) == 0 {
				return 0, fmt.Errorf("division by zero in exact root expression")
			}
			return canonicalizeExactRootComplex128(left / right), nil
		case ast.BinaryPow:
			if rat, ok := evalNumericRat(n.Right); ok && rat != nil {
				num, _ := new(big.Float).SetRat(rat).Float64()
				return canonicalizeExactRootComplex128(cmplx.Pow(canonicalizeExactRootComplex128(left), complex(num, 0))), nil
			}
			return 0, fmt.Errorf("unsupported non-rational power in exact root expression")
		default:
			return 0, fmt.Errorf("unsupported binary operator")
		}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return 0, fmt.Errorf("invalid exact root call")
		}
		name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
		switch name {
		case "sqrt", "cbrt":
			if len(n.Args) != 1 {
				return 0, fmt.Errorf("%s requires exactly 1 argument", name)
			}
			arg, err := evalSignRootComplex128(n.Args[0])
			if err != nil {
				return 0, err
			}
			if name == "sqrt" {
				return canonicalizeExactRootComplex128(cmplx.Sqrt(canonicalizeExactRootComplex128(arg))), nil
			}
			return canonicalizeExactRootComplex128(cmplx.Pow(canonicalizeExactRootComplex128(arg), complex(1.0/3.0, 0))), nil
		case "omega":
			if len(n.Args) != 2 {
				return 0, fmt.Errorf("omega requires exactly 2 arguments")
			}
			nRat, ok := evalNumericRat(n.Args[0])
			if !ok || nRat == nil || !nRat.IsInt() {
				return 0, fmt.Errorf("omega order must be an integer")
			}
			kRat, ok := evalNumericRat(n.Args[1])
			if !ok || kRat == nil || !kRat.IsInt() {
				return 0, fmt.Errorf("omega branch must be an integer")
			}
			order := nRat.Num().Int64()
			branch := kRat.Num().Int64()
			if order <= 0 {
				return 0, fmt.Errorf("omega order must be positive")
			}
			angle := 2 * math.Pi * float64(branch) / float64(order)
			return canonicalizeExactRootComplex128(cmplx.Exp(complex(0, angle))), nil
		default:
			return 0, fmt.Errorf("unsupported exact root function %s", name)
		}
	default:
		return 0, fmt.Errorf("unsupported exact root expression type %T", expr)
	}
}

func canonicalizeExactRootComplex128(z complex128) complex128 {
	re := real(z)
	im := imag(z)
	if re == 0 {
		re = 0
	}
	if im == 0 {
		im = 0
	}
	return complex(re, im)
}

func signLinearRootRat(factor *PolyOverField) (*big.Rat, error) {
	factor = normalizePolyOverFieldInput(factor)
	if factor == nil || factor.IsZero() || factor.Degree() != 1 {
		return nil, fmt.Errorf("linear sign root requires a degree-1 factor")
	}
	aRat, ok := rationalFuncAsRat(factor.LeadingCoeff())
	if !ok || aRat == nil || aRat.Sign() == 0 {
		return nil, fmt.Errorf("linear sign root requires a constant nonzero leading coefficient")
	}
	bRat, ok := rationalFuncAsRat(coeffAtPolyOverField(factor, 0).Simplify())
	if !ok || bRat == nil {
		return nil, fmt.Errorf("linear sign root requires a constant term")
	}
	return new(big.Rat).Neg(new(big.Rat).Quo(new(big.Rat).Set(bRat), new(big.Rat).Set(aRat))), nil
}

func signQuadraticOrderedRootsAST(factor *PolyOverField, variable string) (ast.Expr, ast.Expr, bool, error) {
	factor = normalizePolyOverFieldInput(factor)
	if factor == nil || factor.IsZero() || factor.Degree() != 2 {
		return nil, nil, false, fmt.Errorf("quadratic sign roots require a degree-2 factor")
	}
	aRat, ok := rationalFuncAsRat(factor.LeadingCoeff())
	if !ok || aRat == nil || aRat.Sign() == 0 {
		return nil, nil, false, fmt.Errorf("quadratic sign roots require a constant nonzero leading coefficient")
	}
	bRat, ok := rationalFuncAsRat(coeffAtPolyOverField(factor, 1).Simplify())
	if !ok || bRat == nil {
		return nil, nil, false, fmt.Errorf("quadratic sign roots require a constant x coefficient")
	}
	cRat, ok := rationalFuncAsRat(coeffAtPolyOverField(factor, 0).Simplify())
	if !ok || cRat == nil {
		return nil, nil, false, fmt.Errorf("quadratic sign roots require a constant term")
	}
	disc := new(big.Rat).Sub(
		new(big.Rat).Mul(new(big.Rat).Set(bRat), new(big.Rat).Set(bRat)),
		new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(new(big.Rat).Set(aRat), new(big.Rat).Set(cRat))),
	)
	switch disc.Sign() {
	case -1:
		return nil, nil, false, nil
	case 0:
		return nil, nil, false, nil
	}
	minusB := new(big.Rat).Neg(new(big.Rat).Set(bRat))
	den := new(big.Rat).Mul(big.NewRat(2, 1), new(big.Rat).Set(aRat))
	rootMinusText := "((" + formatRational(minusB) + ") - sqrt(" + formatRational(disc) + "))/(" + formatRational(den) + ")"
	rootPlusText := "((" + formatRational(minusB) + ") + sqrt(" + formatRational(disc) + "))/(" + formatRational(den) + ")"
	rootMinusAST, err := parseStandaloneExpr(rootMinusText)
	if err != nil {
		return nil, nil, false, err
	}
	rootPlusAST, err := parseStandaloneExpr(rootPlusText)
	if err != nil {
		return nil, nil, false, err
	}
	if aRat.Sign() > 0 {
		return rootMinusAST, rootPlusAST, true, nil
	}
	return rootPlusAST, rootMinusAST, true, nil
}

func scaledStandaloneExprAST(scale *big.Rat, expr ast.Expr) ast.Expr {
	if scale == nil || scale.Sign() == 0 || expr == nil {
		return zeroExprAST()
	}
	scale = new(big.Rat).Set(scale)
	switch scale.Cmp(big.NewRat(1, 1)) {
	case 0:
		return cloneExprAST(expr)
	case -1:
		if scale.Cmp(big.NewRat(-1, 1)) == 0 {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(expr)}
		}
	}
	if scale.Cmp(big.NewRat(-1, 1)) == 0 {
		return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(expr)}
	}
	return ast.NewMul(ast.NewNumberLiteral(scale), cloneExprAST(expr))
}

func signOfRationalAtMinusInfinity(numPoly, denPoly *PolyOverField) (int, error) {
	numPoly = normalizePolyOverFieldInput(numPoly)
	denPoly = normalizePolyOverFieldInput(denPoly)
	if numPoly == nil || numPoly.IsZero() {
		return 0, nil
	}
	if denPoly == nil || denPoly.IsZero() {
		return 0, fmt.Errorf("sign analysis requires a nonzero denominator")
	}
	numLC, ok := rationalFuncAsRat(numPoly.LeadingCoeff())
	if !ok || numLC == nil || numLC.Sign() == 0 {
		return 0, fmt.Errorf("sign analysis requires a constant nonzero numerator leading coefficient")
	}
	denLC, ok := rationalFuncAsRat(denPoly.LeadingCoeff())
	if !ok || denLC == nil || denLC.Sign() == 0 {
		return 0, fmt.Errorf("sign analysis requires a constant nonzero denominator leading coefficient")
	}
	numSign := numLC.Sign()
	if numPoly.Degree()%2 != 0 {
		numSign = -numSign
	}
	denSign := denLC.Sign()
	if denPoly.Degree()%2 != 0 {
		denSign = -denSign
	}
	return numSign * denSign, nil
}

func isolateRealRootIntervals(p *PolyOverField) ([]rationalInterval, error) {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() || polyOverFieldIsConstant(p) {
		return nil, nil
	}
	_, squarefree, err := buildSturmSequenceSquarefree(p)
	if err != nil {
		return nil, err
	}
	rationalRoots, irrationalPart, err := extractSquarefreeRationalRoots(squarefree)
	if err != nil {
		return nil, err
	}
	intervals := make([]rationalInterval, 0, len(rationalRoots))
	for _, root := range rationalRoots {
		intervals = append(intervals, rationalInterval{Lo: new(big.Rat).Set(root), Hi: new(big.Rat).Set(root)})
	}
	if !polyOverFieldIsConstant(irrationalPart) {
		seq, _, err := buildSturmSequenceSquarefree(irrationalPart)
		if err != nil {
			return nil, err
		}
		bound, err := cauchyBoundRational(squarefree)
		if err != nil {
			return nil, err
		}
		lo := new(big.Rat).Neg(new(big.Rat).Set(bound))
		hi := new(big.Rat).Set(bound)
		for {
			sign, err := evalPolyOverFieldAtRatSign(irrationalPart, lo)
			if err != nil {
				return nil, err
			}
			if sign != 0 {
				break
			}
			lo.Sub(lo, big.NewRat(1, 1))
		}
		for {
			sign, err := evalPolyOverFieldAtRatSign(irrationalPart, hi)
			if err != nil {
				return nil, err
			}
			if sign != 0 {
				break
			}
			hi.Add(hi, big.NewRat(1, 1))
		}
		cur := new(big.Rat).Set(lo)
		for cur.Cmp(hi) < 0 {
			next := nextUnitCut(cur, hi)
			count, err := sturmCountOnInterval(seq, cur, next)
			if err != nil {
				return nil, err
			}
			if count > 0 {
				subIntervals, err := isolateDistinctRealRootsSturm(seq, cur, next, count)
				if err != nil {
					return nil, err
				}
				intervals = append(intervals, subIntervals...)
			}
			cur = next
		}
	}
	sort.Slice(intervals, func(i, j int) bool {
		if cmp := intervals[i].Lo.Cmp(intervals[j].Lo); cmp != 0 {
			return cmp < 0
		}
		return intervals[i].Hi.Cmp(intervals[j].Hi) < 0
	})
	return intervals, nil
}
