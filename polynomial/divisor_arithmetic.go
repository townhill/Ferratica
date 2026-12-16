package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// TauString returns the exact number of positive divisors of n.
func TauString(nExpr string) (string, error) {
	n, err := parsePositiveIntBigExpr(nExpr, "tau argument")
	if err != nil {
		return "", err
	}
	count, err := divisorCountBig(n)
	if err != nil {
		return "", err
	}
	return count.String(), nil
}

// DivisorCountString is an alias for TauString.
func DivisorCountString(nExpr string) (string, error) {
	return TauString(nExpr)
}

// DivisorsString enumerates the positive divisors of n in ascending order.
func DivisorsString(nExpr string) (string, error) {
	n, err := parsePositiveIntBigExpr(nExpr, "divisors argument")
	if err != nil {
		return "", err
	}
	factors, err := positiveIntFactorizationBig(n)
	if err != nil {
		return "", err
	}
	count := divisorCountFromFactorsBig(factors)
	if !shouldEnumerateResidueList(count) {
		return fmt.Sprintf("divisor list omitted (count=%s exceeds %d; use tau(%s) for the exact count)", count.String(), maxEnumeratedResidues, n.String()), nil
	}
	divisors := enumeratePositiveDivisorsFromFactors(factors)
	return formatBigIntSlice(divisors), nil
}

// DivisorStructureString returns the prime-power shape and divisor count of n.
func DivisorStructureString(nExpr string) (string, error) {
	n, err := parsePositiveIntBigExpr(nExpr, "divisor_structure argument")
	if err != nil {
		return "", err
	}
	factors, err := positiveIntFactorizationBig(n)
	if err != nil {
		return "", err
	}
	count := divisorCountFromFactorsBig(factors)
	exponents := make([]string, 0, len(factors))
	for _, factor := range factors {
		if factor.Prime == nil || factor.Exp <= 0 || factor.Prime.Sign() <= 0 {
			continue
		}
		exponents = append(exponents, fmt.Sprintf("%d", factor.Exp))
	}
	return fmt.Sprintf("factorization=%s; exponents=[%s]; tau(n)=%s", formatIntFactorization(factors), strings.Join(exponents, ", "), count.String()), nil
}

func positiveIntFactorizationBig(n *big.Int) ([]IntFactor, error) {
	if n == nil || n.Sign() <= 0 {
		return nil, fmt.Errorf("divisor arithmetic requires a positive integer")
	}
	if n.Cmp(big.NewInt(1)) == 0 {
		return nil, nil
	}
	factors, err := FactorIntMCA(n)
	if err != nil {
		return nil, err
	}
	out := make([]IntFactor, 0, len(factors))
	for _, factor := range factors {
		if factor.Prime == nil || factor.Exp <= 0 || factor.Prime.Sign() <= 0 {
			continue
		}
		if factor.Prime.Cmp(big.NewInt(-1)) == 0 {
			continue
		}
		out = append(out, IntFactor{Prime: new(big.Int).Set(factor.Prime), Exp: factor.Exp})
	}
	return out, nil
}

func divisorCountBig(n *big.Int) (*big.Int, error) {
	factors, err := positiveIntFactorizationBig(n)
	if err != nil {
		return nil, err
	}
	return divisorCountFromFactorsBig(factors), nil
}

func divisorCountFromFactorsBig(factors []IntFactor) *big.Int {
	count := big.NewInt(1)
	for _, factor := range factors {
		if factor.Prime == nil || factor.Exp <= 0 {
			continue
		}
		count.Mul(count, big.NewInt(int64(factor.Exp+1)))
	}
	return count
}

func enumeratePositiveDivisorsFromFactors(factors []IntFactor) []*big.Int {
	if len(factors) == 0 {
		return []*big.Int{big.NewInt(1)}
	}
	divisors := []*big.Int{big.NewInt(1)}
	for _, factor := range factors {
		if factor.Prime == nil || factor.Exp <= 0 || factor.Prime.Sign() <= 0 {
			continue
		}
		primePowers := make([]*big.Int, factor.Exp+1)
		primePowers[0] = big.NewInt(1)
		for i := 1; i <= factor.Exp; i++ {
			primePowers[i] = new(big.Int).Mul(primePowers[i-1], factor.Prime)
		}
		next := make([]*big.Int, 0, len(divisors)*(factor.Exp+1))
		for _, d := range divisors {
			for _, pPow := range primePowers {
				next = append(next, new(big.Int).Mul(d, pPow))
			}
		}
		divisors = next
	}
	sort.Slice(divisors, func(i, j int) bool {
		return divisors[i].Cmp(divisors[j]) < 0
	})
	return divisors
}
