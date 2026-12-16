package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"sort"
	"strings"
)

type complexRat struct {
	re *big.Rat
	im *big.Rat
}

type expPoly map[int]*complexRat

type trigPolyProduct struct {
	polyExpr ast.Expr
	trigExp  expPoly
	scale    *big.Rat
}

// tryIntegrateTrigPolyComplex handles polynomial * trig polynomials using the complex exponential path.
func tryIntegrateTrigPolyComplex(expr ast.Expr, variable string, tracer Tracer) (string, bool) {
	match, ok := splitPolyTrigProduct(expr, variable)
	if !ok || match == nil || match.scale == nil || match.scale.Sign() == 0 {
		return "", false
	}

	pCoeffs, ok := polyExprToCoeffs(match.polyExpr, variable)
	if !ok {
		return "", false
	}

	expansion := match.trigExp
	scale := match.scale
	expansion, scale = compressExpPoly(expansion, scale)

	constCoeff, cosCoeffs, sinCoeffs, ok := expPolyToTrigCoeffs(expansion)
	if !ok {
		return "", false
	}

	parts := make([]string, 0, 4)
	if !ratIsZero(constCoeff) {
		pScaled := ratSliceScale(pCoeffs, constCoeff)
		intCoeffs := integrateRatSlice(pScaled)
		rf, err := ratSliceToRationalFunc(intCoeffs, variable)
		if err != nil {
			return "", false
		}
		polyStr := rf.String()
		if polyStr != "" && polyStr != "0" {
			parts = append(parts, polyStr)
		}
	}

	harmonicKeys := sortedHarmonicKeys(cosCoeffs, sinCoeffs)
	for _, k := range harmonicKeys {
		cosCoeff := cosCoeffs[k]
		sinCoeff := sinCoeffs[k]
		if ratIsZero(cosCoeff) && ratIsZero(sinCoeff) {
			continue
		}

		scaleK := new(big.Rat).Mul(scale, big.NewRat(int64(k), 1))
		var aCoeffs, bCoeffs []*big.Rat

		if !ratIsZero(sinCoeff) {
			pScaled := ratSliceScale(pCoeffs, sinCoeff)
			aS, bS, ok := solveTrigPolySinCoeffs(pScaled, scaleK)
			if !ok {
				return "", false
			}
			aCoeffs = aS
			bCoeffs = bS
		}

		if !ratIsZero(cosCoeff) {
			pScaled := ratSliceScale(pCoeffs, cosCoeff)
			aC, bC, ok := solveTrigPolyCosCoeffs(pScaled, scaleK)
			if !ok {
				return "", false
			}
			if aCoeffs == nil {
				aCoeffs = aC
				bCoeffs = bC
			} else {
				aCoeffs = ratSliceAdd(aCoeffs, aC)
				bCoeffs = ratSliceAdd(bCoeffs, bC)
			}
		}

		aRF, err := ratSliceToRationalFunc(aCoeffs, variable)
		if err != nil {
			return "", false
		}
		bRF, err := ratSliceToRationalFunc(bCoeffs, variable)
		if err != nil {
			return "", false
		}

		argStr := formatScaleTimesVar(scaleK, variable)
		sinTerm := formatTrigTerm(aRF, "sin("+argStr+")", 0)
		cosTerm := formatTrigTerm(bRF, "cos("+argStr+")", 0)

		term := joinWithPlus(filterEmptyStrings([]string{sinTerm, cosTerm}))
		if term != "" {
			parts = append(parts, term)
		}
	}

	result := joinWithPlus(filterEmptyStrings(parts))
	if result == "" {
		result = "0"
	}

	addComplexTrigPolyTrace(tracer, variable, scale, pCoeffs, expansion, harmonicKeys, result)
	return result, true
}

func splitPolyTrigProduct(expr ast.Expr, baseVar string) (*trigPolyProduct, bool) {
	if !containsTrigCall(expr) {
		return nil, false
	}

	numFactors, denFactors, sign := collectMulFactors(expr)
	denScale := big.NewRat(1, 1)
	for _, f := range denFactors {
		lit, ok := f.(*ast.NumberLiteral)
		if !ok || lit.Value == nil || lit.Value.Sign() == 0 {
			return nil, false
		}
		denScale.Mul(denScale, lit.Value)
	}

	numScale := big.NewRat(int64(sign), 1)
	numScale.Quo(numScale, denScale)

	polyFactors := make([]ast.Expr, 0, len(numFactors)+1)
	if numScale.Cmp(big.NewRat(1, 1)) != 0 {
		polyFactors = append(polyFactors, ast.NewNumberLiteral(numScale))
	}

	trigExp := expPolyFromComplex(newComplexRat(big.NewRat(1, 1), big.NewRat(0, 1)))
	var scale *big.Rat
	trigSeen := false

	for _, f := range numFactors {
		if containsTrigCall(f) {
			exp, nextScale, ok := trigExprToExpPoly(f, baseVar)
			if !ok {
				return nil, false
			}
			if !trigSeen {
				trigExp = exp
				scale = nextScale
				trigSeen = true
				continue
			}
			var okScale bool
			trigExp, exp, scale, okScale = unifyExpPolyScales(trigExp, scale, exp, nextScale)
			if !okScale {
				return nil, false
			}
			trigExp = expPolyMul(trigExp, exp)
			trigSeen = true
		} else {
			polyFactors = append(polyFactors, f)
		}
	}

	if !trigSeen || scale == nil || scale.Sign() == 0 {
		return nil, false
	}

	polyExpr := multiplyExprs(polyFactors)
	return &trigPolyProduct{
		polyExpr: polyExpr,
		trigExp:  trigExp,
		scale:    scale,
	}, true
}

func trigExprToExpPoly(expr ast.Expr, baseVar string) (expPoly, *big.Rat, bool) {
	switch e := expr.(type) {
	case *ast.NumberLiteral:
		return expPolyFromRat(e.Value), nil, true
	case *ast.UnaryExpr:
		p, nextScale, ok := trigExprToExpPoly(e.Expr, baseVar)
		if !ok {
			return nil, nil, false
		}
		if e.Op == ast.UnaryMinus {
			return expPolyScale(p, newComplexRat(big.NewRat(-1, 1), big.NewRat(0, 1))), nextScale, true
		}
		return p, nextScale, true
	case *ast.BinaryExpr:
		switch e.Op {
		case ast.BinaryAdd, ast.BinarySub:
			l, scaleL, ok := trigExprToExpPoly(e.Left, baseVar)
			if !ok {
				return nil, nil, false
			}
			r, scaleR, ok := trigExprToExpPoly(e.Right, baseVar)
			if !ok {
				return nil, nil, false
			}
			l, r, merged, ok := unifyExpPolyScales(l, scaleL, r, scaleR)
			if !ok {
				return nil, nil, false
			}
			if e.Op == ast.BinarySub {
				r = expPolyScale(r, newComplexRat(big.NewRat(-1, 1), big.NewRat(0, 1)))
			}
			return expPolyAdd(l, r), merged, true
		case ast.BinaryMul:
			l, scaleL, ok := trigExprToExpPoly(e.Left, baseVar)
			if !ok {
				return nil, nil, false
			}
			r, scaleR, ok := trigExprToExpPoly(e.Right, baseVar)
			if !ok {
				return nil, nil, false
			}
			l, r, merged, ok := unifyExpPolyScales(l, scaleL, r, scaleR)
			if !ok {
				return nil, nil, false
			}
			return expPolyMul(l, r), merged, true
		case ast.BinaryDiv:
			l, scaleL, ok := trigExprToExpPoly(e.Left, baseVar)
			if !ok {
				return nil, nil, false
			}
			lit, ok := e.Right.(*ast.NumberLiteral)
			if !ok || lit.Value == nil || lit.Value.Sign() == 0 {
				return nil, nil, false
			}
			inv := new(big.Rat).Inv(lit.Value)
			scaled := expPolyScale(l, newComplexRat(inv, big.NewRat(0, 1)))
			return scaled, scaleL, true
		case ast.BinaryPow:
			base, scaleB, ok := trigExprToExpPoly(e.Left, baseVar)
			if !ok {
				return nil, nil, false
			}
			pow, ok := intFromExpr(e.Right)
			if !ok || pow < 0 {
				return nil, nil, false
			}
			return expPolyPow(base, pow), scaleB, true
		default:
			return nil, nil, false
		}
	case *ast.CallExpr:
		if e.Callee == nil {
			return nil, nil, false
		}
		name := strings.ToLower(strings.TrimSpace(e.Callee.Name))
		if name != "sin" && name != "cos" {
			return nil, nil, false
		}
		if len(e.Args) != 1 {
			return nil, nil, false
		}
		argScale, ok := argScaleFromExpr(e.Args[0], baseVar)
		if !ok || argScale == nil || argScale.Sign() == 0 {
			return nil, nil, false
		}
		absScale := absRat(argScale)
		poly := expPolyForTrig(name)
		if argScale.Sign() < 0 && name == "sin" {
			poly = expPolyScale(poly, newComplexRat(big.NewRat(-1, 1), big.NewRat(0, 1)))
		}
		return poly, absScale, true
	default:
		return nil, nil, false
	}
}

func expPolyForTrig(name string) expPoly {
	if name == "sin" {
		negHalf := new(big.Rat).SetFrac(big.NewInt(-1), big.NewInt(2))
		posHalf := new(big.Rat).SetFrac(big.NewInt(1), big.NewInt(2))
		return expPoly{
			1:  newComplexRat(big.NewRat(0, 1), negHalf),
			-1: newComplexRat(big.NewRat(0, 1), posHalf),
		}
	}
	half := new(big.Rat).SetFrac(big.NewInt(1), big.NewInt(2))
	return expPoly{
		1:  newComplexRat(half, big.NewRat(0, 1)),
		-1: newComplexRat(half, big.NewRat(0, 1)),
	}
}

func expPolyToTrigCoeffs(p expPoly) (*big.Rat, map[int]*big.Rat, map[int]*big.Rat, bool) {
	constCoeff := big.NewRat(0, 1)
	cosCoeffs := map[int]*big.Rat{}
	sinCoeffs := map[int]*big.Rat{}

	for exp, coeff := range p {
		if exp >= 0 {
			continue
		}
		if _, ok := p[-exp]; !ok {
			return nil, nil, nil, false
		}
		if coeff == nil {
			continue
		}
	}

	for exp, coeff := range p {
		if exp == 0 {
			if coeff == nil {
				continue
			}
			if !ratIsZero(coeff.im) {
				return nil, nil, nil, false
			}
			constCoeff = new(big.Rat).Add(constCoeff, coeff.re)
		}
	}

	seen := map[int]bool{}
	for exp := range p {
		if exp <= 0 || seen[exp] {
			continue
		}
		seen[exp] = true
		cPos := p[exp]
		cNeg := p[-exp]

		a := complexReal(cPos)
		b := complexImag(cPos)
		c := complexReal(cNeg)
		d := complexImag(cNeg)

		if !ratIsZero(ratSub(a, c)) || !ratIsZero(ratAdd(b, d)) {
			return nil, nil, nil, false
		}

		cosCoeff := ratAdd(a, c)
		sinCoeff := ratSub(d, b)

		if !ratIsZero(cosCoeff) {
			cosCoeffs[exp] = cosCoeff
		}
		if !ratIsZero(sinCoeff) {
			sinCoeffs[exp] = sinCoeff
		}
	}

	return constCoeff, cosCoeffs, sinCoeffs, true
}

func compressExpPoly(p expPoly, scale *big.Rat) (expPoly, *big.Rat) {
	g := 0
	for exp, coeff := range p {
		if exp == 0 || complexRatIsZero(coeff) {
			continue
		}
		absExp := exp
		if absExp < 0 {
			absExp = -absExp
		}
		if g == 0 {
			g = absExp
		} else {
			g = gcdIntLocal(g, absExp)
		}
	}
	if g <= 1 {
		return p, scale
	}

	compressed := make(expPoly)
	for exp, coeff := range p {
		if coeff == nil {
			continue
		}
		compressed[exp/g] = coeff
	}

	newScale := new(big.Rat).Mul(scale, big.NewRat(int64(g), 1))
	return compressed, newScale
}

func expPolyAdd(a, b expPoly) expPoly {
	out := make(expPoly)
	for exp, coeff := range a {
		out[exp] = cloneComplex(coeff)
	}
	for exp, coeff := range b {
		if existing, ok := out[exp]; ok {
			out[exp] = complexRatAdd(existing, coeff)
		} else {
			out[exp] = cloneComplex(coeff)
		}
	}
	return expPolyTrim(out)
}

func expPolyMul(a, b expPoly) expPoly {
	out := make(expPoly)
	for expA, coeffA := range a {
		if complexRatIsZero(coeffA) {
			continue
		}
		for expB, coeffB := range b {
			if complexRatIsZero(coeffB) {
				continue
			}
			exp := expA + expB
			prod := complexRatMul(coeffA, coeffB)
			if existing, ok := out[exp]; ok {
				out[exp] = complexRatAdd(existing, prod)
			} else {
				out[exp] = prod
			}
		}
	}
	return expPolyTrim(out)
}

func expPolyScale(p expPoly, c *complexRat) expPoly {
	if complexRatIsZero(c) {
		return expPoly{}
	}
	out := make(expPoly)
	for exp, coeff := range p {
		if complexRatIsZero(coeff) {
			continue
		}
		out[exp] = complexRatMul(coeff, c)
	}
	return expPolyTrim(out)
}

func expPolyPow(p expPoly, n int) expPoly {
	if n == 0 {
		return expPolyFromComplex(newComplexRat(big.NewRat(1, 1), big.NewRat(0, 1)))
	}
	if n == 1 {
		return expPolyCopy(p)
	}
	result := expPolyFromComplex(newComplexRat(big.NewRat(1, 1), big.NewRat(0, 1)))
	base := expPolyCopy(p)
	for n > 0 {
		if n%2 == 1 {
			result = expPolyMul(result, base)
		}
		n /= 2
		if n > 0 {
			base = expPolyMul(base, base)
		}
	}
	return result
}

func expPolyCopy(p expPoly) expPoly {
	out := make(expPoly, len(p))
	for exp, coeff := range p {
		out[exp] = cloneComplex(coeff)
	}
	return out
}

func expPolyFromRat(r *big.Rat) expPoly {
	return expPolyFromComplex(newComplexRat(r, big.NewRat(0, 1)))
}

func expPolyFromComplex(c *complexRat) expPoly {
	if complexRatIsZero(c) {
		return expPoly{}
	}
	return expPoly{0: cloneComplex(c)}
}

func expPolyTrim(p expPoly) expPoly {
	for exp, coeff := range p {
		if complexRatIsZero(coeff) {
			delete(p, exp)
		}
	}
	return p
}

func newComplexRat(re, im *big.Rat) *complexRat {
	if re == nil {
		re = big.NewRat(0, 1)
	}
	if im == nil {
		im = big.NewRat(0, 1)
	}
	return &complexRat{re: new(big.Rat).Set(re), im: new(big.Rat).Set(im)}
}

func cloneComplex(c *complexRat) *complexRat {
	if c == nil {
		return newComplexRat(big.NewRat(0, 1), big.NewRat(0, 1))
	}
	return newComplexRat(c.re, c.im)
}

func complexRatAdd(a, b *complexRat) *complexRat {
	if a == nil {
		return cloneComplex(b)
	}
	if b == nil {
		return cloneComplex(a)
	}
	re := new(big.Rat).Add(a.re, b.re)
	im := new(big.Rat).Add(a.im, b.im)
	return &complexRat{re: re, im: im}
}

func complexRatMul(a, b *complexRat) *complexRat {
	if a == nil || b == nil {
		return newComplexRat(big.NewRat(0, 1), big.NewRat(0, 1))
	}
	ac := new(big.Rat).Mul(a.re, b.re)
	bd := new(big.Rat).Mul(a.im, b.im)
	ad := new(big.Rat).Mul(a.re, b.im)
	bc := new(big.Rat).Mul(a.im, b.re)
	re := new(big.Rat).Sub(ac, bd)
	im := new(big.Rat).Add(ad, bc)
	return &complexRat{re: re, im: im}
}

func complexRatIsZero(c *complexRat) bool {
	if c == nil {
		return true
	}
	return ratIsZero(c.re) && ratIsZero(c.im)
}

func complexReal(c *complexRat) *big.Rat {
	if c == nil || c.re == nil {
		return big.NewRat(0, 1)
	}
	return new(big.Rat).Set(c.re)
}

func complexImag(c *complexRat) *big.Rat {
	if c == nil || c.im == nil {
		return big.NewRat(0, 1)
	}
	return new(big.Rat).Set(c.im)
}

func collectMulFactors(expr ast.Expr) ([]ast.Expr, []ast.Expr, int) {
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e.Op == ast.UnaryMinus {
			num, den, sign := collectMulFactors(e.Expr)
			return num, den, -sign
		}
		return collectMulFactors(e.Expr)
	case *ast.BinaryExpr:
		switch e.Op {
		case ast.BinaryMul:
			lNum, lDen, lSign := collectMulFactors(e.Left)
			rNum, rDen, rSign := collectMulFactors(e.Right)
			return append(lNum, rNum...), append(lDen, rDen...), lSign * rSign
		case ast.BinaryDiv:
			lNum, lDen, lSign := collectMulFactors(e.Left)
			rNum, rDen, rSign := collectMulFactors(e.Right)
			return append(lNum, rDen...), append(lDen, rNum...), lSign * rSign
		default:
			return []ast.Expr{expr}, nil, 1
		}
	default:
		return []ast.Expr{expr}, nil, 1
	}
}

func multiplyExprs(exprs []ast.Expr) ast.Expr {
	if len(exprs) == 0 {
		return ast.NewNumberLiteral(big.NewRat(1, 1))
	}
	res := exprs[0]
	for i := 1; i < len(exprs); i++ {
		res = ast.NewMul(res, exprs[i])
	}
	return res
}

func containsTrigCall(expr ast.Expr) bool {
	switch e := expr.(type) {
	case *ast.CallExpr:
		if e.Callee != nil {
			switch e.Callee.Name {
			case "sin", "cos", "tan", "cot", "sec", "csc", "sinh", "cosh", "tanh", "coth", "sech", "csch":
				// sech and csch belong with the other hyperbolic functions: without them the
				// parametric trig block of integration_special_candidates.go never saw
				// e^(c*(a+b*x))*sqrt(sech(a*c+b*c*x)^2) and the constant-ratio square-radicand
				// route that carries its sign sqrt(sech^2)/sech was skipped (RUBI batch 16).
				return true
			}
		}
		for _, arg := range e.Args {
			if containsTrigCall(arg) {
				return true
			}
		}
	case *ast.UnaryExpr:
		return containsTrigCall(e.Expr)
	case *ast.BinaryExpr:
		return containsTrigCall(e.Left) || containsTrigCall(e.Right)
	}
	return false
}

func polyExprToCoeffs(expr ast.Expr, baseVar string) ([]*big.Rat, bool) {
	fb := NewFieldBuilder(baseVar)
	rf, err := fb.Build(expr)
	if err != nil {
		return nil, false
	}
	if len(fb.Field.Extensions) > 0 {
		return nil, false
	}
	return ratFuncToPolyCoeffs(rf, baseVar)
}

func argScaleFromExpr(expr ast.Expr, baseVar string) (*big.Rat, bool) {
	fb := NewFieldBuilder(baseVar)
	rf, err := fb.Build(expr)
	if err != nil {
		return nil, false
	}
	if len(fb.Field.Extensions) > 0 {
		return nil, false
	}
	return operandIsConstantMultipleOfBaseVar(rf, baseVar)
}

func formatScaleTimesVar(scale *big.Rat, baseVar string) string {
	if scale == nil {
		return baseVar
	}
	if scale.Cmp(big.NewRat(1, 1)) == 0 {
		return baseVar
	}
	if scale.Cmp(big.NewRat(-1, 1)) == 0 {
		return "-" + baseVar
	}
	scaleStr := scale.RatString()
	if scale.Denom().Cmp(big.NewInt(1)) == 0 {
		return scaleStr + "*" + baseVar
	}
	return "(" + scaleStr + ")*" + baseVar
}

func filterEmptyStrings(parts []string) []string {
	out := make([]string, 0, len(parts))
	for _, p := range parts {
		if p != "" && p != "0" {
			out = append(out, p)
		}
	}
	return out
}

func addComplexTrigPolyTrace(tracer Tracer, baseVar string, scale *big.Rat, pCoeffs []*big.Rat, exp expPoly, harmonics []int, result string) {
	if tracer == nil {
		return
	}

	pRF, _ := ratSliceToRationalFunc(pCoeffs, baseVar)
	pStr := "P(" + baseVar + ")"
	if pRF != nil {
		pStr = pRF.String()
	}

	scaleStr := "1"
	if scale != nil {
		scaleStr = scale.RatString()
	}
	argStr := formatScaleTimesVar(scale, baseVar)

	trigStr := expPolyString(exp)
	if trigStr == "" {
		trigStr = "0"
	}

	tracer.PushSection("Choose Differential Field Representation")
	tracer.AddStep("Base field", fmt.Sprintf("K0 = Q(%s) with D(%s) = 1", baseVar, baseVar), "")
	tracer.AddStep("Constant field", "Adjoin i with i^2 = -1 (Const(K) = Q(i))", "")
	tracer.AddStep("Extension",
		fmt.Sprintf("theta = exp(i*%s)", argStr),
		fmt.Sprintf("D(theta) = i*%s*theta", scaleStr))
	tracer.AddStep("Rewrite Integrand",
		"Use Euler's formulas to express trig terms in theta",
		fmt.Sprintf("f = (%s)*(%s)", pStr, trigStr))
	tracer.PopSection()

	tracer.PushSection("Solve Risch Differential Equation (RDE)")
	if len(harmonics) == 0 {
		tracer.AddStep("Harmonics", "Only the constant term remains; integrate in Q(x)", "")
	} else {
		tracer.AddStep("Harmonics",
			fmt.Sprintf("Solve each k in %s", formatHarmonicList(harmonics)),
			"For k != 0: A' + i*k*scale*A = P_k(x)")
	}
	tracer.PopSection()

	tracer.PushSection("Construct Result")
	tracer.AddStep("Back-substitute",
		"Combine conjugate terms to return to real trig form",
		fmt.Sprintf("g = %s", result))
	tracer.PopSection()
}

func expPolyString(exp expPoly) string {
	if len(exp) == 0 {
		return ""
	}

	exps := make([]int, 0, len(exp))
	for k := range exp {
		exps = append(exps, k)
	}
	sort.Slice(exps, func(i, j int) bool {
		return exps[i] > exps[j]
	})

	parts := make([]string, 0, len(exps))
	for _, k := range exps {
		coeff := exp[k]
		if complexRatIsZero(coeff) {
			continue
		}
		coeffStr := formatComplexCoeff(coeff)
		term := formatThetaTerm(coeffStr, k)
		if term != "" {
			parts = append(parts, term)
		}
	}
	return joinWithPlus(filterEmptyStrings(parts))
}

func formatThetaTerm(coeffStr string, exp int) string {
	if coeffStr == "" {
		return ""
	}
	if exp == 0 {
		return coeffStr
	}
	base := "theta"
	if exp != 1 {
		base += "^" + intToString(exp)
	}
	if coeffStr == "1" {
		return base
	}
	if coeffStr == "-1" {
		return "-" + base
	}
	if strings.HasPrefix(coeffStr, "-") || strings.Contains(coeffStr, " + ") || strings.Contains(coeffStr, " - ") {
		return "(" + coeffStr + ")*" + base
	}
	return coeffStr + "*" + base
}

func formatComplexCoeff(c *complexRat) string {
	if complexRatIsZero(c) {
		return "0"
	}
	reZero := ratIsZero(c.re)
	imZero := ratIsZero(c.im)
	if imZero {
		return ratString(c.re)
	}
	if reZero {
		return formatImagCoeff(c.im)
	}

	reStr := ratString(c.re)
	imAbs := absRat(c.im)
	imStr := formatImagCoeff(imAbs)
	if c.im.Sign() < 0 {
		return reStr + " - " + imStr
	}
	return reStr + " + " + imStr
}

func formatImagCoeff(im *big.Rat) string {
	if im == nil || im.Sign() == 0 {
		return "0"
	}
	if im.Cmp(big.NewRat(1, 1)) == 0 {
		return "i"
	}
	if im.Cmp(big.NewRat(-1, 1)) == 0 {
		return "-i"
	}
	if im.Sign() < 0 {
		return "-" + formatImagCoeff(absRat(im))
	}
	if im.Denom().Cmp(big.NewInt(1)) == 0 {
		return im.RatString() + "*i"
	}
	return "(" + im.RatString() + ")*i"
}

func formatHarmonicList(harmonics []int) string {
	if len(harmonics) == 0 {
		return "{}"
	}
	parts := make([]string, 0, len(harmonics))
	for _, k := range harmonics {
		parts = append(parts, intToString(k))
	}
	return "{" + strings.Join(parts, ", ") + "}"
}

func sortedHarmonicKeys(cosCoeffs, sinCoeffs map[int]*big.Rat) []int {
	keys := map[int]bool{}
	for k, v := range cosCoeffs {
		if !ratIsZero(v) {
			keys[k] = true
		}
	}
	for k, v := range sinCoeffs {
		if !ratIsZero(v) {
			keys[k] = true
		}
	}

	out := make([]int, 0, len(keys))
	for k := range keys {
		out = append(out, k)
	}
	sort.Ints(out)
	return out
}

func integrateRatSlice(coeffs []*big.Rat) []*big.Rat {
	coeffs = trimRatSlice(coeffs)
	if len(coeffs) == 0 {
		return []*big.Rat{big.NewRat(0, 1)}
	}
	out := make([]*big.Rat, len(coeffs)+1)
	out[0] = big.NewRat(0, 1)
	for i, c := range coeffs {
		if c == nil || c.Sign() == 0 {
			out[i+1] = big.NewRat(0, 1)
			continue
		}
		out[i+1] = new(big.Rat).Quo(new(big.Rat).Set(c), big.NewRat(int64(i+1), 1))
	}
	return trimRatSlice(out)
}

func ratSliceAdd(a, b []*big.Rat) []*big.Rat {
	n := maxInt(len(a), len(b))
	out := make([]*big.Rat, n)
	for i := 0; i < n; i++ {
		out[i] = new(big.Rat).Add(ratSliceAt(a, i), ratSliceAt(b, i))
	}
	return trimRatSlice(out)
}

func ratIsZero(r *big.Rat) bool {
	return r == nil || r.Sign() == 0
}

func ratString(r *big.Rat) string {
	if r == nil {
		return "0"
	}
	return r.RatString()
}

func absRat(r *big.Rat) *big.Rat {
	if r == nil {
		return nil
	}
	if r.Sign() < 0 {
		return new(big.Rat).Neg(r)
	}
	return new(big.Rat).Set(r)
}

func unifyExpPolyScales(left expPoly, scaleL *big.Rat, right expPoly, scaleR *big.Rat) (expPoly, expPoly, *big.Rat, bool) {
	if scaleL == nil && scaleR == nil {
		return left, right, nil, true
	}
	if scaleL == nil {
		scaleL = scaleR
	}
	if scaleR == nil {
		scaleR = scaleL
	}
	base := gcdRat(scaleL, scaleR)
	if base == nil || base.Sign() == 0 {
		return nil, nil, nil, false
	}
	factorL, ok := scaleRatioInt(scaleL, base)
	if !ok {
		return nil, nil, nil, false
	}
	factorR, ok := scaleRatioInt(scaleR, base)
	if !ok {
		return nil, nil, nil, false
	}
	if factorL != 1 {
		left = rescaleExpPoly(left, factorL)
	}
	if factorR != 1 {
		right = rescaleExpPoly(right, factorR)
	}
	return left, right, base, true
}

func rescaleExpPoly(p expPoly, factor int) expPoly {
	if factor == 1 {
		return p
	}
	out := make(expPoly)
	for exp, coeff := range p {
		if complexRatIsZero(coeff) {
			continue
		}
		newExp := exp * factor
		if existing, ok := out[newExp]; ok {
			out[newExp] = complexRatAdd(existing, coeff)
		} else {
			out[newExp] = coeff
		}
	}
	return expPolyTrim(out)
}

func scaleRatioInt(scale, base *big.Rat) (int, bool) {
	if scale == nil || base == nil {
		return 1, true
	}
	ratio := new(big.Rat).Quo(scale, base)
	if ratio.Denom().Cmp(big.NewInt(1)) != 0 {
		return 0, false
	}
	num := ratio.Num()
	if !num.IsInt64() {
		return 0, false
	}
	return int(num.Int64()), true
}

func intFromExpr(expr ast.Expr) (int, bool) {
	lit, ok := expr.(*ast.NumberLiteral)
	if !ok || lit.Value == nil {
		return 0, false
	}
	if lit.Value.Denom().Cmp(big.NewInt(1)) != 0 {
		return 0, false
	}
	n := lit.Value.Num()
	if !n.IsInt64() {
		return 0, false
	}
	val := n.Int64()
	if val < 0 {
		return 0, false
	}
	return int(val), true
}

func ratAdd(a, b *big.Rat) *big.Rat {
	return new(big.Rat).Add(a, b)
}

func ratSub(a, b *big.Rat) *big.Rat {
	return new(big.Rat).Sub(a, b)
}

func gcdIntLocal(a, b int) int {
	if a < 0 {
		a = -a
	}
	if b < 0 {
		b = -b
	}
	for b != 0 {
		a, b = b, a%b
	}
	if a == 0 {
		return 1
	}
	return a
}
