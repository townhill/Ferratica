package polynomial

import (
	"fmt"
	"math/big"
)

// SigmaString returns the sum of positive divisors sigma(n).
func SigmaString(nExpr string) (string, error) {
	n, err := parsePositiveIntBigExpr(nExpr, "sigma argument")
	if err != nil {
		return "", err
	}
	sum, err := sigmaBig(n)
	if err != nil {
		return "", err
	}
	return sum.String(), nil
}

// DivisorSumString is an alias for SigmaString.
func DivisorSumString(nExpr string) (string, error) {
	return SigmaString(nExpr)
}

// IsPerfectString classifies n by comparing sigma(n) with 2n.
func IsPerfectString(nExpr string) (string, error) {
	n, err := parsePositiveIntBigExpr(nExpr, "is_perfect argument")
	if err != nil {
		return "", err
	}
	classification, sigmaValue, twiceN, err := perfectClassificationBig(n)
	if err != nil {
		return "", err
	}
	switch classification {
	case "perfect":
		return "true (sigma(n)=2*n=" + sigmaValue.String() + ")", nil
	case "abundant":
		return "false (abundant; sigma(n)=" + sigmaValue.String() + " > 2*n=" + twiceN.String() + ")", nil
	default:
		return "false (deficient; sigma(n)=" + sigmaValue.String() + " < 2*n=" + twiceN.String() + ")", nil
	}
}

// PerfectNumberString returns the even perfect number attached to an exponent k
// when 2^k-1 is prime, or "no even perfect number" otherwise.
func PerfectNumberString(kExpr string) (string, error) {
	k, err := parsePositiveIntBigExpr(kExpr, "perfect_number exponent")
	if err != nil {
		return "", err
	}
	value, ok, err := evenPerfectNumberFromExponentBig(k)
	if err != nil {
		return "", err
	}
	if !ok {
		return fmt.Sprintf("no even perfect number (2^%s - 1 is composite)", k.String()), nil
	}
	return value.String(), nil
}

// MersenneString returns 2^n-1 exactly.
func MersenneString(nExpr string) (string, error) {
	n, err := parseNonNegativeIntBigExpr(nExpr, "mersenne index")
	if err != nil {
		return "", err
	}
	return mersenneNumberBig(n).String(), nil
}

// FermatNumberString returns 2^(2^n)+1 exactly.
func FermatNumberString(nExpr string) (string, error) {
	n, err := parseNonNegativeIntBigExpr(nExpr, "fermat_number index")
	if err != nil {
		return "", err
	}
	return fermatNumberBig(n).String(), nil
}

// PerfectNumberDataString summarizes the divisor data and perfect-number
// classification of n.
func PerfectNumberDataString(nExpr string) (string, error) {
	n, err := parsePositiveIntBigExpr(nExpr, "perfect_number_data argument")
	if err != nil {
		return "", err
	}
	factors, err := positiveIntFactorizationBig(n)
	if err != nil {
		return "", err
	}
	tau := divisorCountFromFactorsBig(factors)
	sigmaValue := sigmaFromFactorsBig(factors)
	classification, _, _, err := perfectClassificationBig(n)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("classification=%s; factorization=%s; tau(n)=%s; sigma(n)=%s", classification, formatIntFactorization(factors), tau.String(), sigmaValue.String()), nil
}

func sigmaBig(n *big.Int) (*big.Int, error) {
	factors, err := positiveIntFactorizationBig(n)
	if err != nil {
		return nil, err
	}
	return sigmaFromFactorsBig(factors), nil
}

func sigmaFromFactorsBig(factors []IntFactor) *big.Int {
	sum := big.NewInt(1)
	for _, factor := range factors {
		if factor.Prime == nil || factor.Exp <= 0 || factor.Prime.Sign() <= 0 {
			continue
		}
		exp := big.NewInt(int64(factor.Exp + 1))
		numerator := new(big.Int).Exp(factor.Prime, exp, nil)
		numerator.Sub(numerator, big.NewInt(1))
		denominator := new(big.Int).Sub(factor.Prime, big.NewInt(1))
		term := new(big.Int).Quo(numerator, denominator)
		sum.Mul(sum, term)
	}
	return sum
}

func perfectClassificationBig(n *big.Int) (string, *big.Int, *big.Int, error) {
	sigmaValue, err := sigmaBig(n)
	if err != nil {
		return "", nil, nil, err
	}
	twiceN := new(big.Int).Lsh(new(big.Int).Set(n), 1)
	switch sigmaValue.Cmp(twiceN) {
	case 0:
		return "perfect", sigmaValue, twiceN, nil
	case 1:
		return "abundant", sigmaValue, twiceN, nil
	default:
		return "deficient", sigmaValue, twiceN, nil
	}
}

func evenPerfectNumberFromExponentBig(k *big.Int) (*big.Int, bool, error) {
	if k == nil || k.Sign() <= 0 {
		return nil, false, fmt.Errorf("perfect_number exponent must be positive")
	}
	mersenne := mersenneNumberBig(k)
	prime, _, _ := IsPrimeMCAWithMethod(mersenne)
	if !prime {
		return nil, false, nil
	}
	power := new(big.Int).Sub(new(big.Int).Set(k), big.NewInt(1))
	twoPower := new(big.Int).Exp(big.NewInt(2), power, nil)
	return new(big.Int).Mul(twoPower, mersenne), true, nil
}

func mersenneNumberBig(n *big.Int) *big.Int {
	return new(big.Int).Sub(new(big.Int).Exp(big.NewInt(2), n, nil), big.NewInt(1))
}

func fermatNumberBig(n *big.Int) *big.Int {
	exp := new(big.Int).Exp(big.NewInt(2), n, nil)
	return new(big.Int).Add(new(big.Int).Exp(big.NewInt(2), exp, nil), big.NewInt(1))
}
