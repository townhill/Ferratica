package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strconv"
)

type roucheShiftedPoly struct {
	poly      *PolyOverField
	centerAST ast.Expr
	radiusAST ast.Expr
	centerRat *big.Rat
	radiusRat *big.Rat
	shiftVar  string
}

type monomialDominanceData struct {
	exponent       int
	coeff          *big.Rat
	dominantBound  *big.Rat
	remainderBound *big.Rat
	lowerBound     *big.Rat
}

// CountZerosAnnulusString returns the number of zeros in inner < |z-center| < outer
// for the analytic disk-count family already supported by CountZerosDiskString.
func CountZerosAnnulusString(expr, variable, centerExpr, innerExpr, outerExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	inner, err := parsePositiveRationalConstant(innerExpr, variable, "inner radius")
	if err != nil {
		return "", err
	}
	outer, err := parsePositiveRationalConstant(outerExpr, variable, "outer radius")
	if err != nil {
		return "", err
	}
	if inner.Cmp(outer) >= 0 {
		return "", fmt.Errorf("count_zeros_annulus requires inner radius < outer radius")
	}
	outerCount, err := CountZerosDiskString(expr, variable, centerExpr, outerExpr)
	if err != nil {
		return "", err
	}
	innerCount, err := CountZerosDiskString(expr, variable, centerExpr, innerExpr)
	if err != nil {
		return "", err
	}
	outerInt, err := strconv.Atoi(outerCount)
	if err != nil {
		return "", err
	}
	innerInt, err := strconv.Atoi(innerCount)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("%d", outerInt-innerInt), nil
}

// RoucheCountString certifies a zero count for f using a reference polynomial g
// whenever |f-g| < |g| can be proved on a rational circle by a dominant-term
// bound on g and a triangle-inequality upper bound on f-g.
func RoucheCountString(fExpr, gExpr, variable, centerExpr, radiusExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	reference, err := buildRoucheShiftedPolynomial(gExpr, variable, centerExpr, radiusExpr)
	if err != nil {
		return "", err
	}
	dominance, ok, err := certifyDominantMonomial(reference.poly, reference.radiusRat)
	if err != nil {
		return "", err
	}
	if !ok {
		return "", fmt.Errorf("rouche_count could not certify a strict dominant-term lower bound for g on the requested circle")
	}

	diffPoly, err := buildRoucheShiftedPolynomial("(("+fExpr+")-(("+gExpr+")))", variable, centerExpr, radiusExpr)
	if err != nil {
		return "", err
	}
	upper, err := polynomialCircleUpperBound(diffPoly.poly, diffPoly.radiusRat)
	if err != nil {
		return "", err
	}
	if upper.Cmp(dominance.lowerBound) >= 0 {
		return "", fmt.Errorf("rouche_count could not certify |f-g| < |g| on the circle")
	}

	zeros, err := CountZerosDiskString(gExpr, variable, centerExpr, radiusExpr)
	if err != nil {
		return "", err
	}
	dominantText := formatDominantShiftedTerm(variable, reference.centerAST, dominance.exponent, dominance.coeff)
	return fmt.Sprintf("{zeros = %s, dominant_term = %s, remainder_bound = %s, lower_bound = %s}", zeros, dominantText, upper.RatString(), dominance.lowerBound.RatString()), nil
}

// DominantTermZerosString chooses a dominant shifted monomial automatically and
// returns the inherited zero count from that reference term.
func DominantTermZerosString(expr, variable, centerExpr, radiusExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	shifted, err := buildRoucheShiftedPolynomial(expr, variable, centerExpr, radiusExpr)
	if err != nil {
		return "", err
	}
	dominance, ok, err := certifyDominantMonomial(shifted.poly, shifted.radiusRat)
	if err != nil {
		return "", err
	}
	if !ok {
		return "", fmt.Errorf("dominant_term_zeros could not certify a strict dominant term on the requested circle")
	}
	zeros := 0
	if dominance.exponent > 0 {
		zeros = dominance.exponent
	}
	dominantText := formatDominantShiftedTerm(variable, shifted.centerAST, dominance.exponent, dominance.coeff)
	return fmt.Sprintf("{zeros = %d, dominant_term = %s, remainder_bound = %s, lower_bound = %s}", zeros, dominantText, dominance.remainderBound.RatString(), dominance.lowerBound.RatString()), nil
}

func buildRoucheShiftedPolynomial(expr, variable, centerExpr, radiusExpr string) (*roucheShiftedPoly, error) {
	centerAST, centerRat, err := parseRationalCenterConstant(centerExpr, variable)
	if err != nil {
		return nil, err
	}
	radiusAST, radiusRat, err := parseRationalRadiusConstant(radiusExpr, variable)
	if err != nil {
		return nil, err
	}
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, err
	}
	parsed = normalizeStandaloneExpr(parsed, variable)
	shiftVar := chooseFreshAuxVar(ast.NewAdd(parsed, centerAST), "s")
	shifted := substituteSymbolAST(parsed, variable, ast.NewAdd(ast.NewVariable(shiftVar), centerAST))
	poly, err := parseStandalonePoly(ast.Format(shifted), shiftVar)
	if err != nil {
		return nil, fmt.Errorf("current Rouché support requires a polynomial in %s with rational centre/radius", variable)
	}
	return &roucheShiftedPoly{
		poly:      poly,
		centerAST: centerAST,
		radiusAST: radiusAST,
		centerRat: centerRat,
		radiusRat: radiusRat,
		shiftVar:  shiftVar,
	}, nil
}

func parseRationalCenterConstant(raw, variable string) (ast.Expr, *big.Rat, error) {
	parsed, err := parseStandaloneConstantAST(raw, variable, "Rouché centre")
	if err != nil {
		return nil, nil, err
	}
	rat, ok := evalNumericRat(parsed)
	if !ok || rat == nil {
		return nil, nil, fmt.Errorf("current Rouché support requires a rational real centre")
	}
	return parsed, new(big.Rat).Set(rat), nil
}

func parseRationalRadiusConstant(raw, variable string) (ast.Expr, *big.Rat, error) {
	parsed, err := parseStandaloneConstantAST(raw, variable, "Rouché radius")
	if err != nil {
		return nil, nil, err
	}
	rat, ok := evalNumericRat(parsed)
	if !ok || rat == nil || rat.Sign() <= 0 {
		return nil, nil, fmt.Errorf("current Rouché support requires a positive rational radius")
	}
	return parsed, new(big.Rat).Set(rat), nil
}

func parsePositiveRationalConstant(raw, variable, context string) (*big.Rat, error) {
	parsed, err := parseStandaloneConstantAST(raw, variable, context)
	if err != nil {
		return nil, err
	}
	rat, ok := evalNumericRat(parsed)
	if !ok || rat == nil || rat.Sign() <= 0 {
		return nil, fmt.Errorf("%s must be a positive rational constant", context)
	}
	return new(big.Rat).Set(rat), nil
}

func certifyDominantMonomial(poly *PolyOverField, radius *big.Rat) (*monomialDominanceData, bool, error) {
	coeffs, err := polynomialRationalCoeffMap(poly)
	if err != nil {
		return nil, false, err
	}
	if len(coeffs) == 0 {
		return nil, false, fmt.Errorf("zero polynomial is not supported")
	}

	var dominantExp int
	var dominantWeight *big.Rat
	tie := false
	for exp, coeff := range coeffs {
		weight := new(big.Rat).Mul(absRatRouche(coeff), ratPowRouche(radius, exp))
		if dominantWeight == nil || weight.Cmp(dominantWeight) > 0 {
			dominantExp = exp
			dominantWeight = weight
			tie = false
			continue
		}
		if weight.Cmp(dominantWeight) == 0 {
			tie = true
		}
	}
	if dominantWeight == nil || dominantWeight.Sign() <= 0 || tie {
		return nil, false, nil
	}

	remainder := new(big.Rat)
	for exp, coeff := range coeffs {
		if exp == dominantExp {
			continue
		}
		remainder.Add(remainder, new(big.Rat).Mul(absRatRouche(coeff), ratPowRouche(radius, exp)))
	}
	lower := new(big.Rat).Sub(dominantWeight, remainder)
	if lower.Sign() <= 0 {
		return nil, false, nil
	}
	return &monomialDominanceData{
		exponent:       dominantExp,
		coeff:          new(big.Rat).Set(coeffs[dominantExp]),
		dominantBound:  new(big.Rat).Set(dominantWeight),
		remainderBound: new(big.Rat).Set(remainder),
		lowerBound:     lower,
	}, true, nil
}

func polynomialCircleUpperBound(poly *PolyOverField, radius *big.Rat) (*big.Rat, error) {
	coeffs, err := polynomialRationalCoeffMap(poly)
	if err != nil {
		return nil, err
	}
	total := new(big.Rat)
	for exp, coeff := range coeffs {
		total.Add(total, new(big.Rat).Mul(absRatRouche(coeff), ratPowRouche(radius, exp)))
	}
	return total, nil
}

func polynomialRationalCoeffMap(poly *PolyOverField) (map[int]*big.Rat, error) {
	poly = normalizePolyOverFieldInput(poly)
	out := make(map[int]*big.Rat)
	if poly == nil || poly.IsZero() {
		return out, nil
	}
	if poly.Const != nil && !poly.Const.IsZero() {
		rat, ok := rationalFuncAsRat(poly.Const.Simplify())
		if !ok {
			return nil, fmt.Errorf("current Rouché support requires rational coefficients")
		}
		out[0] = new(big.Rat).Set(rat)
	}
	for term := poly.Head; term != nil; term = term.Next {
		if term.Coeff == nil || term.Coeff.IsZero() {
			continue
		}
		rat, ok := rationalFuncAsRat(term.Coeff.Simplify())
		if !ok {
			return nil, fmt.Errorf("current Rouché support requires rational coefficients")
		}
		out[term.Exp] = new(big.Rat).Set(rat)
	}
	return out, nil
}

func ratPowRouche(base *big.Rat, exp int) *big.Rat {
	if exp <= 0 {
		return big.NewRat(1, 1)
	}
	out := big.NewRat(1, 1)
	for i := 0; i < exp; i++ {
		out.Mul(out, base)
	}
	return out
}

func absRatRouche(r *big.Rat) *big.Rat {
	if r == nil {
		return big.NewRat(0, 1)
	}
	if r.Sign() >= 0 {
		return new(big.Rat).Set(r)
	}
	return new(big.Rat).Neg(r)
}

func formatDominantShiftedTerm(variable string, center ast.Expr, exp int, coeff *big.Rat) string {
	coeffText := coeff.RatString()
	base := formatSeriesBase(variable, center)
	return formatSeriesTerm(coeffText, base, exp)
}
