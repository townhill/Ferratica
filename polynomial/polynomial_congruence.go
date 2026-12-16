package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
)

const maxPolynomialCongruenceLocalScan = 1 << 16

type polynomialCongruenceLocalResult struct {
	modulus  *big.Int
	residues []*big.Int
	count    *big.Int
}

// SolvePolyCongruenceString solves P(x) ≡ 0 (mod n) by exact residue testing.
func SolvePolyCongruenceString(polyExpr, variableExpr, modulusExpr string) (string, error) {
	poly, variable, modulus, err := parseIntegralPolynomialCongruence(polyExpr, variableExpr, modulusExpr)
	if err != nil {
		return "", err
	}
	solutions, count, err := solvePolynomialCongruenceBig(poly, modulus)
	if err != nil {
		return "", err
	}
	return formatPolynomialCongruenceSolutions(variable, modulus, solutions, count), nil
}

// CountPolyCongruenceString returns the number of residue classes solving
// P(x) ≡ 0 (mod n).
func CountPolyCongruenceString(polyExpr, variableExpr, modulusExpr string) (string, error) {
	poly, _, modulus, err := parseIntegralPolynomialCongruence(polyExpr, variableExpr, modulusExpr)
	if err != nil {
		return "", err
	}
	_, count, err := solvePolynomialCongruenceBig(poly, modulus)
	if err != nil {
		return "", err
	}
	return count.String(), nil
}

func parseIntegralPolynomialCongruence(polyExpr, variableExpr, modulusExpr string) (*PolyOverField, string, *big.Int, error) {
	variableAST, err := parseStandaloneExpr(variableExpr)
	if err != nil {
		return nil, "", nil, err
	}
	symbol, ok := variableAST.(*ast.Symbol)
	if !ok || symbol == nil || strings.TrimSpace(symbol.Name) == "" {
		return nil, "", nil, fmt.Errorf("polynomial congruence variable must be a symbol")
	}
	variable := strings.TrimSpace(symbol.Name)

	modulus, err := parsePositiveIntBigExpr(modulusExpr, "polynomial congruence modulus")
	if err != nil {
		return nil, "", nil, err
	}
	parsedPoly, err := parseStandaloneExpr(polyExpr)
	if err != nil {
		return nil, "", nil, err
	}
	poly, err := BuildPolyOverField(parsedPoly, variable)
	if err != nil {
		return nil, "", nil, fmt.Errorf("polynomial congruence must be an integral polynomial in %s: %w", variable, err)
	}
	if _, _, err := integralPolynomialCoefficientMap(poly); err != nil {
		return nil, "", nil, fmt.Errorf("polynomial congruence must have integer coefficients: %w", err)
	}
	return poly, variable, modulus, nil
}

func solvePolynomialCongruenceBig(poly *PolyOverField, modulus *big.Int) ([]*big.Int, *big.Int, error) {
	coeffs, degree, err := integralPolynomialCoefficientMap(poly)
	if err != nil {
		return nil, nil, err
	}
	reducedCoeffs := make(map[int]*big.Int, len(coeffs))
	for exp, coeff := range coeffs {
		reducedCoeffs[exp] = normalizeModBig(coeff, modulus)
	}
	if modulus.Cmp(big.NewInt(1)) == 0 {
		return []*big.Int{big.NewInt(0)}, big.NewInt(1), nil
	}
	factors, err := FactorIntMCA(modulus)
	if err != nil {
		return nil, nil, fmt.Errorf("failed to factor polynomial congruence modulus %s: %w", modulus.String(), err)
	}
	localResults := make([]polynomialCongruenceLocalResult, 0, len(factors))
	totalCount := big.NewInt(1)
	for _, factor := range factors {
		if factor.Prime == nil || factor.Exp <= 0 || factor.Prime.Sign() <= 0 {
			continue
		}
		primePower := new(big.Int).Exp(factor.Prime, big.NewInt(int64(factor.Exp)), nil)
		residues, count, err := solvePolynomialCongruenceLocalScan(reducedCoeffs, degree, primePower)
		if err != nil {
			return nil, nil, err
		}
		if count.Sign() == 0 {
			return nil, big.NewInt(0), nil
		}
		localResults = append(localResults, polynomialCongruenceLocalResult{
			modulus:  primePower,
			residues: residues,
			count:    count,
		})
		totalCount.Mul(totalCount, count)
	}
	if len(localResults) == 0 {
		return []*big.Int{big.NewInt(0)}, big.NewInt(1), nil
	}
	if !shouldEnumerateResidueList(totalCount) {
		return nil, totalCount, nil
	}
	solutions, err := combinePolynomialCongruenceLocalResults(localResults)
	if err != nil {
		return nil, nil, err
	}
	return solutions, totalCount, nil
}

func solvePolynomialCongruenceLocalScan(coeffs map[int]*big.Int, degree int, modulus *big.Int) ([]*big.Int, *big.Int, error) {
	if modulus == nil || modulus.Sign() <= 0 {
		return nil, nil, fmt.Errorf("polynomial congruence modulus must be positive")
	}
	if modulus.Cmp(big.NewInt(maxPolynomialCongruenceLocalScan)) > 0 {
		return nil, nil, fmt.Errorf("polynomial congruence local modulus %s is too large for exact residue scanning (max supported prime-power modulus is %d)", modulus.String(), maxPolynomialCongruenceLocalScan)
	}
	solutions := make([]*big.Int, 0)
	count := big.NewInt(0)
	one := big.NewInt(1)
	for residue := big.NewInt(0); residue.Cmp(modulus) < 0; residue.Add(residue, one) {
		if evalIntegralPolynomialMod(coeffs, degree, residue, modulus).Sign() == 0 {
			count.Add(count, one)
			if len(solutions) < maxEnumeratedResidues {
				solutions = append(solutions, new(big.Int).Set(residue))
			}
		}
	}
	return solutions, count, nil
}

func combinePolynomialCongruenceLocalResults(localResults []polynomialCongruenceLocalResult) ([]*big.Int, error) {
	if len(localResults) == 0 {
		return nil, nil
	}
	combinedModulus := new(big.Int).Set(localResults[0].modulus)
	combinedResidues := make([]*big.Int, 0, len(localResults[0].residues))
	for _, residue := range localResults[0].residues {
		combinedResidues = append(combinedResidues, new(big.Int).Set(residue))
	}
	for i := 1; i < len(localResults); i++ {
		next := localResults[i]
		nextResidues := make([]*big.Int, 0, len(combinedResidues)*len(next.residues))
		for _, left := range combinedResidues {
			for _, right := range next.residues {
				mergedResidue, _, ok := crtCombineBig(left, combinedModulus, right, next.modulus)
				if !ok {
					return nil, fmt.Errorf("failed to combine local polynomial congruence residues modulo %s and %s", combinedModulus.String(), next.modulus.String())
				}
				nextResidues = append(nextResidues, mergedResidue)
			}
		}
		sort.Slice(nextResidues, func(i, j int) bool {
			return nextResidues[i].Cmp(nextResidues[j]) < 0
		})
		combinedResidues = nextResidues
		combinedModulus = new(big.Int).Mul(combinedModulus, next.modulus)
	}
	return combinedResidues, nil
}

func integralPolynomialCoefficientMap(poly *PolyOverField) (map[int]*big.Int, int, error) {
	if poly == nil {
		return nil, 0, fmt.Errorf("polynomial is nil")
	}
	coeffs := make(map[int]*big.Int)
	maxExp := 0
	if poly.Const != nil && !poly.Const.IsZero() {
		c, err := rationalFuncAsInteger(poly.Const)
		if err != nil {
			return nil, 0, err
		}
		coeffs[0] = c
	}
	for term := poly.Head; term != nil; term = term.Next {
		c, err := rationalFuncAsInteger(term.Coeff)
		if err != nil {
			return nil, 0, err
		}
		coeffs[term.Exp] = c
		if term.Exp > maxExp {
			maxExp = term.Exp
		}
	}
	if len(coeffs) == 0 {
		coeffs[0] = big.NewInt(0)
	}
	return coeffs, maxExp, nil
}

func rationalFuncAsInteger(r *RationalFunc) (*big.Int, error) {
	if r == nil || r.IsZero() {
		return big.NewInt(0), nil
	}
	if !r.IsConstant() {
		return nil, fmt.Errorf("coefficient %s depends on symbols", r.String())
	}
	if r.Num == nil || r.Den == nil || r.Num.Const == nil || r.Den.Const == nil {
		return nil, fmt.Errorf("coefficient %s is not a scalar constant", r.String())
	}
	value := new(big.Rat).Quo(new(big.Rat).Set(r.Num.Const), new(big.Rat).Set(r.Den.Const))
	if !value.IsInt() {
		return nil, fmt.Errorf("coefficient %s is not an integer", r.String())
	}
	return new(big.Int).Set(value.Num()), nil
}

func evalIntegralPolynomialMod(coeffs map[int]*big.Int, degree int, x, modulus *big.Int) *big.Int {
	result := big.NewInt(0)
	for exp := degree; exp >= 0; exp-- {
		result.Mul(result, x)
		if coeff, ok := coeffs[exp]; ok {
			result.Add(result, coeff)
		}
		result.Mod(result, modulus)
	}
	return normalizeModBig(result, modulus)
}

func formatPolynomialCongruenceSolutions(variable string, modulus *big.Int, residues []*big.Int, count *big.Int) string {
	if count == nil || count.Sign() == 0 {
		return "no solution"
	}
	if count.Cmp(modulus) == 0 {
		return "all residue classes modulo " + modulus.String()
	}
	if count.Cmp(big.NewInt(1)) == 0 && len(residues) == 1 {
		return formatCongruenceFamily(variable, residues[0], modulus)
	}
	if !shouldEnumerateResidueList(count) {
		return fmt.Sprintf("solution list omitted (count=%s exceeds %d; use count_poly_congruence(...) for the exact count)", count.String(), maxEnumeratedResidues)
	}
	parts := make([]string, 0, len(residues))
	for _, residue := range residues {
		parts = append(parts, residue.String())
	}
	return variable + " ≡ " + strings.Join(parts, ", ") + " (mod " + modulus.String() + ")"
}
