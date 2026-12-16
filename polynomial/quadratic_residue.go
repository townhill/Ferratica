package polynomial

import (
	"fmt"
	"math/big"
	"sort"
)

// EulerCriterionString returns a^((p-1)/2) modulo an odd prime p, expressed as
// 0, 1, or -1.
func EulerCriterionString(aExpr, pExpr string) (string, error) {
	a, p, err := parseLegendreInputs(aExpr, pExpr, "euler_criterion")
	if err != nil {
		return "", err
	}
	value, err := eulerCriterionBig(a, p)
	if err != nil {
		return "", err
	}
	return signedEulerCriterionValueString(value, p), nil
}

// LegendreSymbolString returns the Legendre symbol (a/p) for an odd prime p.
func LegendreSymbolString(aExpr, pExpr string) (string, error) {
	a, p, err := parseLegendreInputs(aExpr, pExpr, "legendre_symbol")
	if err != nil {
		return "", err
	}
	symbol, err := legendreSymbolBig(a, p)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("%d", symbol), nil
}

// JacobiSymbolString returns the Jacobi symbol (a/n) for a positive odd n.
func JacobiSymbolString(aExpr, nExpr string) (string, error) {
	a, n, err := parseJacobiInputs(aExpr, nExpr, "jacobi_symbol")
	if err != nil {
		return "", err
	}
	symbol, err := jacobiSymbolBig(a, n)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("%d", symbol), nil
}

// QuadraticResidueString tests whether a is a quadratic residue modulo the
// prime p.
func QuadraticResidueString(aExpr, pExpr string) (string, error) {
	a, p, err := parseQuadraticResidueInputs(aExpr, pExpr, "quadratic_residue")
	if err != nil {
		return "", err
	}
	ok, reason, err := quadraticResidueBig(a, p)
	if err != nil {
		return "", err
	}
	if ok {
		return "true (" + reason + ")", nil
	}
	return "false (" + reason + ")", nil
}

// IsQuadraticResidueString is an alias for QuadraticResidueString.
func IsQuadraticResidueString(aExpr, pExpr string) (string, error) {
	return QuadraticResidueString(aExpr, pExpr)
}

// QuadraticResiduesString enumerates the quadratic residues modulo a prime p.
func QuadraticResiduesString(pExpr string) (string, error) {
	p, err := parsePositiveIntBigExpr(pExpr, "quadratic_residues modulus")
	if err != nil {
		return "", err
	}
	if p.Cmp(big.NewInt(2)) == 0 {
		return "[0, 1]", nil
	}
	if err := requireOddPrimeBig(p, "quadratic_residues modulus"); err != nil {
		return "", err
	}
	count := new(big.Int).Add(new(big.Int).Set(p), big.NewInt(1))
	count.Rsh(count, 1)
	if !shouldEnumerateResidueList(count) {
		return fmt.Sprintf("quadratic residue list omitted (count=%s exceeds %d; use quadratic_residue(a, %s) or legendre_symbol(a, %s) for specific classes)", count.String(), maxEnumeratedResidues, p.String(), p.String()), nil
	}
	residues := quadraticResiduesBig(p)
	return formatBigIntSlice(residues), nil
}

func parseLegendreInputs(aExpr, pExpr, name string) (*big.Int, *big.Int, error) {
	a, err := parseIntBigExpr(aExpr, name+" value")
	if err != nil {
		return nil, nil, err
	}
	p, err := parsePositiveIntBigExpr(pExpr, name+" modulus")
	if err != nil {
		return nil, nil, err
	}
	if err := requireOddPrimeBig(p, name+" modulus"); err != nil {
		return nil, nil, err
	}
	return a, p, nil
}

func parseJacobiInputs(aExpr, nExpr, name string) (*big.Int, *big.Int, error) {
	a, err := parseIntBigExpr(aExpr, name+" value")
	if err != nil {
		return nil, nil, err
	}
	n, err := parsePositiveIntBigExpr(nExpr, name+" modulus")
	if err != nil {
		return nil, nil, err
	}
	if n.Bit(0) == 0 {
		return nil, nil, fmt.Errorf("%s modulus must be odd", name)
	}
	return a, n, nil
}

func parseQuadraticResidueInputs(aExpr, pExpr, name string) (*big.Int, *big.Int, error) {
	a, err := parseIntBigExpr(aExpr, name+" value")
	if err != nil {
		return nil, nil, err
	}
	p, err := parsePositiveIntBigExpr(pExpr, name+" modulus")
	if err != nil {
		return nil, nil, err
	}
	if err := requirePrimeBig(p, name+" modulus"); err != nil {
		return nil, nil, err
	}
	return a, p, nil
}

func requirePrimeBig(n *big.Int, what string) error {
	if n == nil || n.Sign() <= 0 {
		return fmt.Errorf("%s must be positive", what)
	}
	prime, _, _ := IsPrimeMCAWithMethod(n)
	if !prime {
		return fmt.Errorf("%s must be prime", what)
	}
	return nil
}

func requireOddPrimeBig(n *big.Int, what string) error {
	if err := requirePrimeBig(n, what); err != nil {
		return err
	}
	if n.Cmp(big.NewInt(2)) == 0 {
		return fmt.Errorf("%s must be an odd prime", what)
	}
	if n.Bit(0) == 0 {
		return fmt.Errorf("%s must be odd", what)
	}
	return nil
}

func eulerCriterionBig(a, p *big.Int) (*big.Int, error) {
	if err := requireOddPrimeBig(p, "Euler criterion modulus"); err != nil {
		return nil, err
	}
	aNorm := normalizeModBig(a, p)
	if aNorm.Sign() == 0 {
		return big.NewInt(0), nil
	}
	exp := new(big.Int).Sub(new(big.Int).Set(p), big.NewInt(1))
	exp.Rsh(exp, 1)
	return new(big.Int).Exp(aNorm, exp, p), nil
}

func legendreSymbolBig(a, p *big.Int) (int, error) {
	value, err := eulerCriterionBig(a, p)
	if err != nil {
		return 0, err
	}
	switch {
	case value.Sign() == 0:
		return 0, nil
	case value.Cmp(big.NewInt(1)) == 0:
		return 1, nil
	case value.Cmp(new(big.Int).Sub(new(big.Int).Set(p), big.NewInt(1))) == 0:
		return -1, nil
	default:
		return 0, fmt.Errorf("unexpected Euler criterion value %s modulo %s", value.String(), p.String())
	}
}

func jacobiSymbolBig(a, n *big.Int) (int, error) {
	if n == nil || n.Sign() <= 0 {
		return 0, fmt.Errorf("jacobi symbol modulus must be positive")
	}
	if n.Bit(0) == 0 {
		return 0, fmt.Errorf("jacobi symbol modulus must be odd")
	}
	if n.Cmp(big.NewInt(1)) == 0 {
		return 1, nil
	}
	aNorm := normalizeModBig(a, n)
	if new(big.Int).GCD(nil, nil, aNorm, n).Cmp(big.NewInt(1)) != 0 {
		return 0, nil
	}
	factors, err := FactorIntMCA(n)
	if err != nil {
		return 0, err
	}
	symbol := 1
	for _, factor := range factors {
		if factor.Prime == nil || factor.Exp <= 0 {
			continue
		}
		legendre, err := legendreSymbolBig(aNorm, factor.Prime)
		if err != nil {
			return 0, err
		}
		if legendre == 0 {
			return 0, nil
		}
		if factor.Exp%2 == 1 {
			symbol *= legendre
		}
	}
	return symbol, nil
}

func quadraticResidueBig(a, p *big.Int) (bool, string, error) {
	if err := requirePrimeBig(p, "quadratic_residue modulus"); err != nil {
		return false, "", err
	}
	aNorm := normalizeModBig(a, p)
	if p.Cmp(big.NewInt(2)) == 0 {
		return true, "every residue class modulo 2 is a square", nil
	}
	if aNorm.Sign() == 0 {
		return true, "a ≡ 0 (mod p), so x = 0 is a square root", nil
	}
	symbol, err := legendreSymbolBig(aNorm, p)
	if err != nil {
		return false, "", err
	}
	if symbol == 1 {
		return true, "Legendre symbol = 1", nil
	}
	return false, "Legendre symbol = -1", nil
}

func quadraticResiduesBig(p *big.Int) []*big.Int {
	half := new(big.Int).Sub(new(big.Int).Set(p), big.NewInt(1))
	half.Rsh(half, 1)
	seen := make(map[string]*big.Int)
	for x := big.NewInt(0); x.Cmp(half) <= 0; x.Add(x, big.NewInt(1)) {
		square := new(big.Int).Mul(new(big.Int).Set(x), x)
		square.Mod(square, p)
		seen[square.String()] = square
	}
	residues := make([]*big.Int, 0, len(seen))
	for _, value := range seen {
		residues = append(residues, value)
	}
	sort.Slice(residues, func(i, j int) bool {
		return residues[i].Cmp(residues[j]) < 0
	})
	return residues
}

func signedEulerCriterionValueString(value, p *big.Int) string {
	if value == nil || value.Sign() == 0 {
		return "0"
	}
	if value.Cmp(big.NewInt(1)) == 0 {
		return "1"
	}
	if p != nil {
		negOne := new(big.Int).Sub(new(big.Int).Set(p), big.NewInt(1))
		if value.Cmp(negOne) == 0 {
			return "-1"
		}
	}
	return value.String()
}
