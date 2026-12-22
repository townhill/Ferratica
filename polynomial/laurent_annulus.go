package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"sort"
	"strings"
)

type shiftedSeriesRational struct {
	shiftVar string
	rf       *RationalFunc
	builder  *FieldBuilder
	numPoly  *PolyOverField
	denPoly  *PolyOverField
}

type rationalLaurentBoundaryGroup struct {
	r2            *big.Rat
	radiusText    string
	singularities []string
}

type rationalLaurentAnnulus struct {
	innerText string
	outerText string
	innerR2   *big.Rat
	outerR2   *big.Rat
}

type rationalLaurentProfile struct {
	variable string
	pointAST ast.Expr
	shifted  *shiftedSeriesRational
	groups   []rationalLaurentBoundaryGroup
	annuli   []rationalLaurentAnnulus
}

// LaurentAnnuliString reports the maximal candidate annuli determined by the
// exact rational singularity radii around z0.
func LaurentAnnuliString(expr, variable, pointExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	parsed, pointAST, err := parseLaurentAnnulusInputs(expr, variable, pointExpr)
	if err != nil {
		return "", err
	}
	profile, err := buildRationalLaurentProfile(parsed, variable, pointAST)
	if err != nil {
		return "", err
	}
	lines := []string{
		"singularities = [" + strings.Join(allLaurentSingularities(profile.groups), ", ") + "]",
		"annuli = [",
	}
	for _, annulus := range profile.annuli {
		lines = append(lines, "  "+formatLaurentAnnulusShell(variable, pointAST, annulus.innerText, annulus.outerText))
	}
	lines = append(lines, "]")
	return strings.Join(lines, "\n"), nil
}

// LaurentSeriesOnString returns a Laurent expansion certified on the selected
// annulus. The current exact annulus-selection path supports rational
// expressions with denominator factors of degree at most 2; middle annuli use
// exact partial fractions and therefore currently require linear factors.
func LaurentSeriesOnString(expr, variable, pointExpr, innerExpr, outerExpr, leftOrderExpr, rightOrderExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	_, _, leftOrder, rightOrder, err := parseLaurentSeriesInputs(expr, variable, pointExpr, leftOrderExpr, rightOrderExpr)
	if err != nil {
		return "", err
	}
	parsed, pointAST, err := parseLaurentAnnulusInputs(expr, variable, pointExpr)
	if err != nil {
		return "", err
	}
	profile, err := buildRationalLaurentProfile(parsed, variable, pointAST)
	if err != nil {
		return "", err
	}
	innerText, err := parseLaurentBoundaryText(innerExpr, variable, "inner annulus boundary")
	if err != nil {
		return "", err
	}
	outerText, err := parseLaurentBoundaryText(outerExpr, variable, "outer annulus boundary")
	if err != nil {
		return "", err
	}
	annulus, ok := matchLaurentAnnulus(profile.annuli, innerText, outerText)
	if !ok {
		return "", fmt.Errorf("laurent_series_on requires one of the certified annuli %s", formatLaurentAnnulusList(variable, pointAST, profile.annuli))
	}

	var series string
	switch {
	case annulus.innerText == "0":
		series, err = LaurentSeriesString(expr, variable, pointExpr, leftOrderExpr, rightOrderExpr)
	case annulus.outerText == "infinity":
		series, err = laurentSeriesOutsideRational(profile.shifted, variable, pointAST, leftOrder, rightOrder)
	default:
		series, err = laurentSeriesMiddleAnnulusLinear(profile, annulus, leftOrder, rightOrder)
	}
	if err != nil {
		return "", err
	}
	return "annulus = " + formatLaurentAnnulusShell(variable, pointAST, annulus.innerText, annulus.outerText) + "\nseries = " + series, nil
}

// SeriesCoeffString returns the coefficient of (z-a)^n in the local analytic
// series. It rejects finite poles and unsupported singular points.
func SeriesCoeffString(expr, variable, pointExpr, orderExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	order, err := parseSignedIntExpr(orderExpr, "series coefficient order")
	if err != nil {
		return "", err
	}
	if order < 0 {
		return "", fmt.Errorf("series_coeff requires a nonnegative order")
	}
	parsed, pointAST, err := parseLaurentPointInputs(expr, variable, pointExpr)
	if err != nil {
		return "", err
	}
	data, err := realLineSeriesData(expr, parsed, variable, pointAST, order)
	if err != nil {
		return "", err
	}
	if data.poleOrder > 0 {
		return "", fmt.Errorf("series_coeff requires an analytic/removable point; use laurent_coeff for principal-part data")
	}
	if coeff, ok := data.coeffs[order]; ok && strings.TrimSpace(coeff) != "" {
		return coeff, nil
	}
	return "0", nil
}

// LaurentCoeffString returns the coefficient of (z-z0)^n in the supported local
// Laurent expansion.
func LaurentCoeffString(expr, variable, pointExpr, orderExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	order, err := parseSignedIntExpr(orderExpr, "Laurent coefficient order")
	if err != nil {
		return "", err
	}
	parsed, pointAST, err := parseComplexLaurentInputs(expr, variable, pointExpr)
	if err != nil {
		return "", err
	}
	leftOrder, rightOrder := 0, 0
	if order < 0 {
		leftOrder = -order
	} else {
		rightOrder = order
	}
	data, err := complexLaurentSeriesData(expr, parsed, variable, pointAST, leftOrder, rightOrder)
	if err != nil {
		return "", err
	}
	if coeff, ok := data.coeffs[order]; ok && strings.TrimSpace(coeff) != "" {
		return coeff, nil
	}
	return "0", nil
}

// AnalyticPartString returns the nonnegative-power block through order N.
func AnalyticPartString(expr, variable, pointExpr, orderExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	order, err := parseNonNegativeIntExpr(orderExpr, "analytic-part order")
	if err != nil {
		return "", err
	}
	parsed, pointAST, err := parseComplexLaurentInputs(expr, variable, pointExpr)
	if err != nil {
		return "", err
	}
	data, err := complexLaurentSeriesData(expr, parsed, variable, pointAST, 0, order)
	if err != nil {
		return "", err
	}
	filtered := make(map[int]string)
	for exp, coeff := range data.coeffs {
		if exp >= 0 {
			filtered[exp] = coeff
		}
	}
	return formatLaurentSeriesText(filtered, formatSeriesBase(variable, pointAST)), nil
}

// SingularPartString is the user-facing alias for the negative-power Laurent
// block through order N.
func SingularPartString(expr, variable, pointExpr, orderExpr string) (string, error) {
	return PrincipalPartString(expr, variable, pointExpr, orderExpr)
}

func buildRationalLaurentProfile(parsed ast.Expr, variable string, pointAST ast.Expr) (*rationalLaurentProfile, error) {
	if hasBranchCutCall(parsed, variable) {
		// log(exp(z)) is rational in the differential field, and takes several sheets on an annulus.
		return nil, fmt.Errorf("annulus-aware Laurent diagnostics currently support rational expressions in %s", variable)
	}
	if isRational, err := isSeriesRationalCandidate(parsed, variable); err != nil {
		return nil, err
	} else if !isRational {
		return nil, fmt.Errorf("annulus-aware Laurent diagnostics currently support rational expressions in %s", variable)
	}
	shifted, err := buildShiftedSeriesRational(parsed, variable, pointAST)
	if err != nil {
		return nil, err
	}
	groups, err := buildLaurentBoundaryGroups(shifted.denPoly, shifted.shiftVar, pointAST)
	if err != nil {
		return nil, err
	}
	return &rationalLaurentProfile{
		variable: variable,
		pointAST: pointAST,
		shifted:  shifted,
		groups:   groups,
		annuli:   buildLaurentAnnuli(groups),
	}, nil
}

func buildShiftedSeriesRational(parsed ast.Expr, variable string, pointAST ast.Expr) (*shiftedSeriesRational, error) {
	combined := ast.NewAdd(parsed, pointAST)
	shiftVar := chooseFreshAuxVar(combined, "s")
	shifted := substituteSymbolAST(parsed, variable, ast.NewAdd(ast.NewVariable(shiftVar), pointAST))

	shiftedRF, shiftedBuilder, err := parseStandaloneRational(ast.Format(shifted), shiftVar)
	if err != nil {
		return nil, fmt.Errorf("Laurent conversion error: %w", err)
	}
	if shiftedRF == nil {
		return &shiftedSeriesRational{
			shiftVar: shiftVar,
			rf:       NewRationalZero(),
			builder:  shiftedBuilder,
			numPoly:  NewPolyOverFieldZero(),
			denPoly:  NewPolyOverFieldConst(NewRationalOne()),
		}, nil
	}
	if !seriesBuilderHasConstantDerivation(shiftedBuilder) {
		return nil, fmt.Errorf("annulus-aware Laurent mode requires a rational expression in %s", variable)
	}
	numPoly, err := PolyMVToPolyOverFieldSafe(shiftedRF.Num, shiftVar)
	if err != nil {
		return nil, fmt.Errorf("Laurent numerator conversion failed: %w", err)
	}
	denPoly, err := PolyMVToPolyOverFieldSafe(shiftedRF.Den, shiftVar)
	if err != nil {
		return nil, fmt.Errorf("Laurent denominator conversion failed: %w", err)
	}
	return &shiftedSeriesRational{
		shiftVar: shiftVar,
		rf:       shiftedRF,
		builder:  shiftedBuilder,
		numPoly:  numPoly,
		denPoly:  denPoly,
	}, nil
}

func buildLaurentBoundaryGroups(denPoly *PolyOverField, shiftVar string, pointAST ast.Expr) ([]rationalLaurentBoundaryGroup, error) {
	factors, err := FactorUnivariateQ(denPoly)
	if err != nil {
		return nil, err
	}
	groupMap := map[string]*rationalLaurentBoundaryGroup{}
	for _, factor := range factors {
		factor = normalizePolyOverFieldInput(factor)
		if factor == nil || factor.IsZero() || factor.Degree() == 0 {
			continue
		}
		switch factor.Degree() {
		case 1:
			root, r2, ok := linearFactorRootData(factor, shiftVar, pointAST)
			if !ok {
				return nil, fmt.Errorf("laurent_annuli exact mode requires denominator factors with explicit constant roots")
			}
			key := r2.RatString()
			if _, ok := groupMap[key]; !ok {
				groupMap[key] = &rationalLaurentBoundaryGroup{
					r2:         new(big.Rat).Set(r2),
					radiusText: formatExactRadiusFromSquare(r2),
				}
			}
			groupMap[key].singularities = append(groupMap[key].singularities, root)
		case 2:
			roots, r2, ok := quadraticFactorRootData(factor, shiftVar, pointAST)
			if !ok {
				return nil, fmt.Errorf("laurent_annuli exact mode currently supports quadratic factors only when both roots have the same explicit modulus")
			}
			key := r2.RatString()
			if _, ok := groupMap[key]; !ok {
				groupMap[key] = &rationalLaurentBoundaryGroup{
					r2:         new(big.Rat).Set(r2),
					radiusText: formatExactRadiusFromSquare(r2),
				}
			}
			groupMap[key].singularities = append(groupMap[key].singularities, roots...)
		default:
			return nil, fmt.Errorf("laurent_annuli exact rational mode currently supports denominator factors of degree at most 2")
		}
	}
	if len(groupMap) == 0 {
		return nil, nil
	}
	keys := make([]string, 0, len(groupMap))
	for key := range groupMap {
		keys = append(keys, key)
	}
	sort.Slice(keys, func(i, j int) bool {
		return groupMap[keys[i]].r2.Cmp(groupMap[keys[j]].r2) < 0
	})
	groups := make([]rationalLaurentBoundaryGroup, 0, len(keys))
	for _, key := range keys {
		group := groupMap[key]
		sort.Strings(group.singularities)
		groups = append(groups, *group)
	}
	return groups, nil
}

func buildLaurentAnnuli(groups []rationalLaurentBoundaryGroup) []rationalLaurentAnnulus {
	positive := make([]rationalLaurentBoundaryGroup, 0, len(groups))
	for _, group := range groups {
		if group.r2 != nil && group.r2.Sign() > 0 {
			positive = append(positive, group)
		}
	}
	if len(positive) == 0 {
		return []rationalLaurentAnnulus{{innerText: "0", outerText: "infinity"}}
	}
	annuli := make([]rationalLaurentAnnulus, 0, len(positive)+1)
	annuli = append(annuli, rationalLaurentAnnulus{
		innerText: "0",
		outerText: positive[0].radiusText,
		outerR2:   new(big.Rat).Set(positive[0].r2),
	})
	for i := 0; i+1 < len(positive); i++ {
		annuli = append(annuli, rationalLaurentAnnulus{
			innerText: positive[i].radiusText,
			outerText: positive[i+1].radiusText,
			innerR2:   new(big.Rat).Set(positive[i].r2),
			outerR2:   new(big.Rat).Set(positive[i+1].r2),
		})
	}
	last := positive[len(positive)-1]
	annuli = append(annuli, rationalLaurentAnnulus{
		innerText: last.radiusText,
		outerText: "infinity",
		innerR2:   new(big.Rat).Set(last.r2),
	})
	return annuli
}

func allLaurentSingularities(groups []rationalLaurentBoundaryGroup) []string {
	if len(groups) == 0 {
		return []string{}
	}
	out := make([]string, 0)
	for _, group := range groups {
		out = append(out, group.singularities...)
	}
	sort.Strings(out)
	return out
}

func parseLaurentBoundaryText(raw, variable, context string) (string, error) {
	trimmed := strings.TrimSpace(strings.ToLower(raw))
	if trimmed == "inf" || trimmed == "infinity" {
		return "infinity", nil
	}
	parsed, err := parseStandaloneConstantAST(raw, variable, context)
	if err != nil {
		return "", err
	}
	return simplifyStandaloneFormattedExpr(parsed, variable), nil
}

func matchLaurentAnnulus(annuli []rationalLaurentAnnulus, innerText, outerText string) (rationalLaurentAnnulus, bool) {
	for _, annulus := range annuli {
		if annulus.innerText == innerText && annulus.outerText == outerText {
			return annulus, true
		}
	}
	return rationalLaurentAnnulus{}, false
}

func formatLaurentAnnulusList(variable string, pointAST ast.Expr, annuli []rationalLaurentAnnulus) string {
	items := make([]string, 0, len(annuli))
	for _, annulus := range annuli {
		items = append(items, formatLaurentAnnulusShell(variable, pointAST, annulus.innerText, annulus.outerText))
	}
	return "[" + strings.Join(items, ", ") + "]"
}

func formatLaurentAnnulusShell(variable string, pointAST ast.Expr, innerText, outerText string) string {
	base := "|" + formatSeriesBase(variable, pointAST) + "|"
	if ast.Format(pointAST) == "0" {
		base = "|" + variable + "|"
	}
	return innerText + " < " + base + " < " + outerText
}

func laurentSeriesOutsideRational(shifted *shiftedSeriesRational, variable string, pointAST ast.Expr, leftOrder, rightOrder int) (string, error) {
	if shifted == nil {
		return "0", nil
	}
	numPoly := normalizePolyOverFieldInput(shifted.numPoly)
	denPoly := normalizePolyOverFieldInput(shifted.denPoly)
	degNum := 0
	if numPoly != nil && !numPoly.IsZero() {
		degNum = numPoly.Degree()
	}
	degDen := 0
	if denPoly != nil && !denPoly.IsZero() {
		degDen = denPoly.Degree()
	}
	degDiff := degNum - degDen
	maxK := degDiff + leftOrder
	if maxK < 0 {
		return "0", nil
	}
	numRev := reversePolyOverField(numPoly, degNum, shifted.shiftVar)
	denRev := reversePolyOverField(denPoly, degDen, shifted.shiftVar)
	rawCoeffs, err := seriesLaurentCoefficients(numRev, denRev, maxK)
	if err != nil {
		return "", err
	}
	coeffs := make(map[int]string)
	for k, coeff := range rawCoeffs {
		exp := degDiff - k
		if exp < -leftOrder || exp > rightOrder || coeff == nil || coeff.IsZero() {
			continue
		}
		coeffs[exp] = FinalizeOutput(coeff.String(), OutputFinalizeOptions{
			Variable:                      variable,
			Builder:                       shifted.builder,
			ApplyLegacyTrigSimplification: true,
			PreserveAdditiveConstants:     true,
		})
	}
	return formatLaurentSeriesText(coeffs, formatSeriesBase(variable, pointAST)), nil
}

func laurentSeriesMiddleAnnulusLinear(profile *rationalLaurentProfile, annulus rationalLaurentAnnulus, leftOrder, rightOrder int) (string, error) {
	pf, err := FullPartialFraction(profile.shifted.rf, profile.shifted.shiftVar)
	if err != nil {
		return "", err
	}
	if pf == nil {
		return "0", nil
	}
	denominators := make([]*PolyOverField, 0, len(pf.Terms))
	exponents := make([]int, 0, len(pf.Terms))
	for _, term := range pf.Terms {
		denominators = append(denominators, term.Denominator)
		exponents = append(exponents, len(term.Numerators))
	}
	infos, ok := extractLinearFactorInfo(denominators, exponents)
	if !ok {
		return "", fmt.Errorf("middle-annulus Laurent expansion currently requires exact linear denominator factors")
	}

	coeffs := make(map[int]*RationalFunc)
	if pf.PolynomialPart != nil && !pf.PolynomialPart.IsZero() {
		polyCoeffs, _ := seriesPolyCoeffMap(pf.PolynomialPart)
		for exp, coeff := range polyCoeffs {
			if exp < 0 || exp > rightOrder || coeff == nil || coeff.IsZero() {
				continue
			}
			addLaurentCoeff(coeffs, exp, coeff)
		}
	}

	for i, term := range pf.Terms {
		info := infos[i]
		rootRat := rationalFuncToConstRat(info.root)
		if rootRat == nil {
			return "", fmt.Errorf("middle-annulus Laurent expansion requires exact rational linear roots")
		}
		rootR2 := new(big.Rat).Mul(rootRat, rootRat)
		switch {
		case annulus.innerR2 != nil && rootR2.Cmp(annulus.innerR2) <= 0:
			for power := 1; power <= len(term.Numerators); power++ {
				monicCoeff, err := partialFractionMonicCoeff(term, info, power)
				if err != nil {
					return "", err
				}
				addNegativeLinearPoleSeries(coeffs, monicCoeff, rootRat, power, leftOrder)
			}
		case annulus.outerR2 != nil && rootR2.Cmp(annulus.outerR2) >= 0:
			for power := 1; power <= len(term.Numerators); power++ {
				monicCoeff, err := partialFractionMonicCoeff(term, info, power)
				if err != nil {
					return "", err
				}
				if err := addPositiveLinearPoleSeries(coeffs, monicCoeff, rootRat, power, rightOrder); err != nil {
					return "", err
				}
			}
		default:
			return "", fmt.Errorf("selected annulus is not separated from pole %s", simplifyStandaloneFormattedExpr(rationalFuncToStandaloneAST(info.root, nil, profile.shifted.shiftVar), profile.shifted.shiftVar))
		}
	}

	return formatSeriesFromCoefficients(coeffs, formatSeriesBase(profile.variable, profile.pointAST), profile.shifted.builder, profile.variable), nil
}

func partialFractionMonicCoeff(term PartialFractionTerm, info linearFactorInfo, power int) (*RationalFunc, error) {
	if power <= 0 || power > len(term.Numerators) {
		return nil, fmt.Errorf("invalid partial-fraction power %d", power)
	}
	numerator := term.Numerators[power-1]
	if numerator == nil || numerator.IsZero() {
		return rationalZero, nil
	}
	if numerator.Degree() > 0 {
		return nil, fmt.Errorf("middle-annulus Laurent expansion currently requires constant partial-fraction numerators")
	}
	scale := powRationalFunc(info.scale, power)
	if scale == nil || scale.IsZero() {
		return nil, fmt.Errorf("invalid linear-factor scaling")
	}
	return getCoeffAtDegree(numerator, 0).Div(scale).Simplify(), nil
}

func addLaurentCoeff(coeffs map[int]*RationalFunc, exp int, coeff *RationalFunc) {
	if coeff == nil || coeff.IsZero() {
		return
	}
	if existing, ok := coeffs[exp]; ok && existing != nil && !existing.IsZero() {
		coeffs[exp] = existing.Add(coeff).Simplify()
		return
	}
	coeffs[exp] = coeff.Simplify()
}

func addNegativeLinearPoleSeries(coeffs map[int]*RationalFunc, monicCoeff *RationalFunc, root *big.Rat, power, leftOrder int) {
	for n := 0; n+power <= leftOrder; n++ {
		exp := -(power + n)
		binom := new(big.Int).Binomial(int64(n+power-1), int64(power-1))
		termCoeff := monicCoeff.Mul(NewRationalConst(new(big.Rat).SetInt(binom))).Simplify()
		if n > 0 && root.Sign() != 0 {
			termCoeff = termCoeff.Mul(NewRationalConst(laurentRatPowInt(root, n))).Simplify()
		}
		addLaurentCoeff(coeffs, exp, termCoeff)
	}
}

func addPositiveLinearPoleSeries(coeffs map[int]*RationalFunc, monicCoeff *RationalFunc, root *big.Rat, power, rightOrder int) error {
	if root == nil || root.Sign() == 0 {
		return fmt.Errorf("positive-power annulus expansion requires nonzero outer poles")
	}
	rootInv := new(big.Rat).Inv(new(big.Rat).Set(root))
	sign := 1
	if power%2 == 1 {
		sign = -1
	}
	baseCoeff := monicCoeff
	if sign < 0 {
		baseCoeff = baseCoeff.Mul(NewRationalConst(big.NewRat(-1, 1))).Simplify()
	}
	for n := 0; n <= rightOrder; n++ {
		binom := new(big.Int).Binomial(int64(n+power-1), int64(power-1))
		pow := laurentRatPowInt(rootInv, n+power)
		termCoeff := baseCoeff.
			Mul(NewRationalConst(new(big.Rat).SetInt(binom))).
			Mul(NewRationalConst(pow)).
			Simplify()
		addLaurentCoeff(coeffs, n, termCoeff)
	}
	return nil
}

func laurentRatPowInt(base *big.Rat, exp int) *big.Rat {
	if exp < 0 {
		return new(big.Rat).Inv(laurentRatPowInt(base, -exp))
	}
	result := big.NewRat(1, 1)
	if exp == 0 {
		return result
	}
	pow := new(big.Rat).Set(base)
	for exp > 0 {
		if exp&1 == 1 {
			result.Mul(result, pow)
		}
		exp >>= 1
		if exp > 0 {
			pow.Mul(pow, pow)
		}
	}
	return result
}

func parseSignedIntExpr(expr, what string) (int, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return 0, err
	}
	nRat, ok := evalNumericRat(parsed)
	if !ok || nRat == nil {
		return 0, fmt.Errorf("%s must be an exact integer", what)
	}
	if !nRat.IsInt() {
		return 0, fmt.Errorf("%s must be an integer", what)
	}
	if !nRat.Num().IsInt64() {
		return 0, fmt.Errorf("%s is too large", what)
	}
	return int(nRat.Num().Int64()), nil
}
