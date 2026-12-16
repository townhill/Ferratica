package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

// Keep REPL-facing residue lists bounded while preserving exact group counts.
const maxEnumeratedResidues = 512

// EulerPhiString computes Euler's totient φ(n) for a positive integer n.
func EulerPhiString(nExpr string) (string, error) {
	n, err := parsePositiveIntBigExpr(nExpr, "euler_phi argument")
	if err != nil {
		return "", err
	}
	phi, err := eulerPhiBig(n)
	if err != nil {
		return "", err
	}
	return phi.String(), nil
}

// UnitsModString enumerates the canonical units in Z/nZ.
func UnitsModString(nExpr string) (string, error) {
	n, err := parsePositiveIntBigExpr(nExpr, "units_mod modulus")
	if err != nil {
		return "", err
	}
	count, err := unitsModCountBig(n)
	if err != nil {
		return "", err
	}
	if !shouldEnumerateResidueList(count) {
		return fmt.Sprintf("unit list omitted (count=%s exceeds %d; use euler_phi(%s) for the exact count)", count.String(), maxEnumeratedResidues, n.String()), nil
	}
	units, err := unitsModBig(n)
	if err != nil {
		return "", err
	}
	return formatBigIntSlice(units), nil
}

// OrderModString computes the multiplicative order of a modulo n.
func OrderModString(aExpr, nExpr string) (string, error) {
	a, err := parseIntBigExpr(aExpr, "order_mod residue")
	if err != nil {
		return "", err
	}
	n, err := parsePositiveIntBigExpr(nExpr, "order_mod modulus")
	if err != nil {
		return "", err
	}
	order, ok, err := multiplicativeOrderBig(a, n)
	if err != nil {
		return "", err
	}
	if !ok {
		return "undefined (not a unit modulo " + n.String() + ")", nil
	}
	return order.String(), nil
}

// IsCyclicUnitGroupString reports whether U(n) is cyclic, together with a
// short certificate based on the classical criterion.
func IsCyclicUnitGroupString(nExpr string) (string, error) {
	n, err := parsePositiveIntBigExpr(nExpr, "is_cyclic_unit_group argument")
	if err != nil {
		return "", err
	}
	ok, reason, err := isCyclicUnitGroupBig(n)
	if err != nil {
		return "", err
	}
	if ok {
		return "true (" + reason + ")", nil
	}
	return "false (" + reason + ")", nil
}

// PrimitiveRootsString lists the primitive roots modulo n when U(n) is cyclic.
func PrimitiveRootsString(nExpr string) (string, error) {
	n, err := parsePositiveIntBigExpr(nExpr, "primitive_roots modulus")
	if err != nil {
		return "", err
	}
	ok, _, err := isCyclicUnitGroupBig(n)
	if err != nil {
		return "", err
	}
	if !ok {
		return "no primitive roots", nil
	}
	count, err := primitiveRootCountBig(n)
	if err != nil {
		return "", err
	}
	if !shouldEnumerateResidueList(count) {
		return fmt.Sprintf("primitive root list omitted (count=%s exceeds %d; use order_mod(a, %s) to test candidate generators)", count.String(), maxEnumeratedResidues, n.String()), nil
	}
	roots, _, err := primitiveRootsBig(n)
	if err != nil {
		return "", err
	}
	return formatBigIntSlice(roots), nil
}

func eulerPhiBig(n *big.Int) (*big.Int, error) {
	if n == nil || n.Sign() <= 0 {
		return nil, fmt.Errorf("euler_phi requires a positive integer")
	}
	if n.Cmp(big.NewInt(1)) == 0 {
		return big.NewInt(1), nil
	}
	factors, err := FactorIntMCA(n)
	if err != nil {
		return nil, err
	}
	phi := new(big.Int).Set(n)
	for _, f := range factors {
		if f.Prime == nil || f.Exp <= 0 || f.Prime.Sign() <= 0 {
			continue
		}
		phi.Div(phi, f.Prime)
		phi.Mul(phi, new(big.Int).Sub(f.Prime, big.NewInt(1)))
	}
	return phi, nil
}

func unitsModBig(n *big.Int) ([]*big.Int, error) {
	if n == nil || n.Sign() <= 0 {
		return nil, fmt.Errorf("units_mod requires a positive modulus")
	}
	if n.Cmp(big.NewInt(1)) == 0 {
		return []*big.Int{big.NewInt(0)}, nil
	}
	units := make([]*big.Int, 0)
	g := new(big.Int)
	one := big.NewInt(1)
	for k := big.NewInt(1); k.Cmp(n) < 0; k.Add(k, one) {
		g.GCD(nil, nil, k, n)
		if g.Cmp(one) == 0 {
			units = append(units, new(big.Int).Set(k))
		}
	}
	return units, nil
}

func unitsModCountBig(n *big.Int) (*big.Int, error) {
	if n == nil || n.Sign() <= 0 {
		return nil, fmt.Errorf("units_mod requires a positive modulus")
	}
	if n.Cmp(big.NewInt(1)) == 0 {
		return big.NewInt(1), nil
	}
	return eulerPhiBig(n)
}

func multiplicativeOrderBig(a, n *big.Int) (*big.Int, bool, error) {
	if n == nil || n.Sign() <= 0 {
		return nil, false, fmt.Errorf("order_mod requires a positive modulus")
	}
	if n.Cmp(big.NewInt(1)) == 0 {
		return big.NewInt(1), true, nil
	}
	aNorm := normalizeModBig(a, n)
	if new(big.Int).GCD(nil, nil, aNorm, n).Cmp(big.NewInt(1)) != 0 {
		return nil, false, nil
	}
	phi, err := eulerPhiBig(n)
	if err != nil {
		return nil, false, err
	}
	order := new(big.Int).Set(phi)
	phiFactors, err := FactorIntMCA(phi)
	if err != nil {
		return nil, false, err
	}
	for _, factor := range phiFactors {
		if factor.Prime == nil || factor.Exp <= 0 {
			continue
		}
		for i := 0; i < factor.Exp; i++ {
			candidate := new(big.Int).Quo(order, factor.Prime)
			if new(big.Int).Exp(aNorm, candidate, n).Cmp(big.NewInt(1)) == 0 {
				order = candidate
				continue
			}
			break
		}
	}
	return order, true, nil
}

func primitiveRootsBig(n *big.Int) ([]*big.Int, bool, error) {
	cyclic, _, err := isCyclicUnitGroupBig(n)
	if err != nil {
		return nil, false, err
	}
	if !cyclic {
		return nil, false, nil
	}
	units, err := unitsModBig(n)
	if err != nil {
		return nil, false, err
	}
	phi, err := eulerPhiBig(n)
	if err != nil {
		return nil, false, err
	}
	phiFactors, err := FactorIntMCA(phi)
	if err != nil {
		return nil, false, err
	}
	primeDivisors := distinctPositivePrimes(phiFactors)
	roots := make([]*big.Int, 0)
	for _, unit := range units {
		if isPrimitiveRootCandidate(unit, n, phi, primeDivisors) {
			roots = append(roots, unit)
		}
	}
	return roots, true, nil
}

func primitiveRootCountBig(n *big.Int) (*big.Int, error) {
	if n == nil || n.Sign() <= 0 {
		return nil, fmt.Errorf("primitive_roots requires a positive modulus")
	}
	if n.Cmp(big.NewInt(1)) == 0 {
		return big.NewInt(1), nil
	}
	phi, err := eulerPhiBig(n)
	if err != nil {
		return nil, err
	}
	return eulerPhiBig(phi)
}

func isPrimitiveRootCandidate(a, n, phi *big.Int, primeDivisors []*big.Int) bool {
	if n.Cmp(big.NewInt(1)) == 0 {
		return a.Cmp(big.NewInt(0)) == 0
	}
	if new(big.Int).GCD(nil, nil, a, n).Cmp(big.NewInt(1)) != 0 {
		return false
	}
	if new(big.Int).Exp(a, phi, n).Cmp(big.NewInt(1)) != 0 {
		return false
	}
	for _, prime := range primeDivisors {
		if prime == nil || prime.Sign() <= 0 {
			continue
		}
		testExp := new(big.Int).Quo(phi, prime)
		if new(big.Int).Exp(a, testExp, n).Cmp(big.NewInt(1)) == 0 {
			return false
		}
	}
	return true
}

func isCyclicUnitGroupBig(n *big.Int) (bool, string, error) {
	if n == nil || n.Sign() <= 0 {
		return false, "", fmt.Errorf("is_cyclic_unit_group requires a positive integer")
	}
	if n.Cmp(big.NewInt(1)) == 0 {
		return true, "U(1) is the trivial group of order 1", nil
	}
	if n.Cmp(big.NewInt(2)) == 0 || n.Cmp(big.NewInt(4)) == 0 {
		return true, "n is one of 2 or 4, which are cyclic-unit-group exceptions", nil
	}

	factors, err := FactorIntMCA(n)
	if err != nil {
		return false, "", err
	}
	if oddPrime, exp, ok := oddPrimePowerShape(factors); ok {
		return true, fmt.Sprintf("n = %s^%d with odd prime %s", oddPrime.String(), exp, oddPrime.String()), nil
	}
	if oddPrime, exp, ok := twiceOddPrimePowerShape(factors); ok {
		return true, fmt.Sprintf("n = 2*%s^%d with odd prime %s", oddPrime.String(), exp, oddPrime.String()), nil
	}
	return false, "U(n) is cyclic iff n = 1, 2, 4, p^k, or 2*p^k for an odd prime p", nil
}

func oddPrimePowerShape(factors []IntFactor) (*big.Int, int, bool) {
	if len(factors) != 1 {
		return nil, 0, false
	}
	if factors[0].Prime == nil || factors[0].Prime.Cmp(big.NewInt(2)) <= 0 || factors[0].Exp <= 0 {
		return nil, 0, false
	}
	return factors[0].Prime, factors[0].Exp, true
}

func twiceOddPrimePowerShape(factors []IntFactor) (*big.Int, int, bool) {
	if len(factors) != 2 {
		return nil, 0, false
	}
	var twoFactor *IntFactor
	var oddFactor *IntFactor
	for i := range factors {
		switch {
		case factors[i].Prime == nil:
			return nil, 0, false
		case factors[i].Prime.Cmp(big.NewInt(2)) == 0:
			twoFactor = &factors[i]
		case factors[i].Prime.Cmp(big.NewInt(2)) > 0:
			oddFactor = &factors[i]
		}
	}
	if twoFactor == nil || oddFactor == nil || twoFactor.Exp != 1 || oddFactor.Exp <= 0 {
		return nil, 0, false
	}
	return oddFactor.Prime, oddFactor.Exp, true
}

func distinctPositivePrimes(factors []IntFactor) []*big.Int {
	out := make([]*big.Int, 0, len(factors))
	for _, factor := range factors {
		if factor.Prime == nil || factor.Exp <= 0 || factor.Prime.Sign() <= 0 {
			continue
		}
		out = append(out, new(big.Int).Set(factor.Prime))
	}
	return out
}

func formatBigIntSlice(values []*big.Int) string {
	if len(values) == 0 {
		return "[]"
	}
	parts := make([]string, 0, len(values))
	for _, value := range values {
		if value == nil {
			continue
		}
		parts = append(parts, value.String())
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func shouldEnumerateResidueList(count *big.Int) bool {
	return count.Cmp(big.NewInt(maxEnumeratedResidues)) <= 0
}
