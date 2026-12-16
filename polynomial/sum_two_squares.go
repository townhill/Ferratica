package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

func canonicalTwoSquares(a, b *big.Int) (*big.Int, *big.Int) {
	if a == nil {
		a = big.NewInt(0)
	}
	if b == nil {
		b = big.NewInt(0)
	}
	aAbs := new(big.Int).Abs(new(big.Int).Set(a))
	bAbs := new(big.Int).Abs(new(big.Int).Set(b))
	if aAbs.Cmp(bAbs) > 0 {
		aAbs, bAbs = bAbs, aAbs
	}
	return aAbs, bAbs
}

func multiplyTwoSquares(a, b, c, d *big.Int) (*big.Int, *big.Int) {
	ac := new(big.Int).Mul(new(big.Int).Set(a), c)
	bd := new(big.Int).Mul(new(big.Int).Set(b), d)
	ad := new(big.Int).Mul(new(big.Int).Set(a), d)
	bc := new(big.Int).Mul(new(big.Int).Set(b), c)
	x1, y1 := canonicalTwoSquares(new(big.Int).Sub(new(big.Int).Set(ac), bd), new(big.Int).Add(new(big.Int).Set(ad), bc))
	x2, y2 := canonicalTwoSquares(new(big.Int).Add(new(big.Int).Set(ac), bd), new(big.Int).Sub(new(big.Int).Set(ad), bc))
	if x1.Cmp(x2) < 0 || (x1.Cmp(x2) == 0 && y1.Cmp(y2) <= 0) {
		return x1, y1
	}
	return x2, y2
}

func sumTwoSquaresObstruction(factors []IntFactor) string {
	for _, f := range factors {
		if f.Prime == nil || f.Exp <= 0 || f.Prime.Sign() <= 0 {
			continue
		}
		if new(big.Int).Mod(new(big.Int).Set(f.Prime), big.NewInt(4)).Cmp(big.NewInt(3)) == 0 && f.Exp%2 == 1 {
			return fmt.Sprintf("%s^%d with prime ≡ 3 (mod 4)", f.Prime.String(), f.Exp)
		}
	}
	return "none"
}

func isSumTwoSquaresByFactors(factors []IntFactor) (bool, string) {
	obstruction := sumTwoSquaresObstruction(factors)
	return obstruction == "none", obstruction
}

func sumTwoSquaresPrimeRep(p *big.Int) (*big.Int, *big.Int, error) {
	if p == nil || p.Sign() <= 0 {
		return nil, nil, fmt.Errorf("sum_two_squares_prime requires a positive prime")
	}
	if p.Cmp(big.NewInt(2)) == 0 {
		return big.NewInt(1), big.NewInt(1), nil
	}
	prime, _, _ := IsPrimeMCAWithMethod(p)
	if !prime {
		return nil, nil, fmt.Errorf("%s is not prime", p.String())
	}
	if new(big.Int).Mod(new(big.Int).Set(p), big.NewInt(4)).Cmp(big.NewInt(1)) != 0 {
		return nil, nil, fmt.Errorf("prime %s is not of the form 4k+1", p.String())
	}
	limit := new(big.Int).Sqrt(p)
	for a := big.NewInt(0); a.Cmp(limit) <= 0; a.Add(a, big.NewInt(1)) {
		a2 := new(big.Int).Mul(new(big.Int).Set(a), a)
		rem := new(big.Int).Sub(new(big.Int).Set(p), a2)
		b := tryIntSqrt(rem)
		if b == nil {
			continue
		}
		a, b = canonicalTwoSquares(a, b)
		return a, b, nil
	}
	return nil, nil, fmt.Errorf("failed to construct a^2+b^2 representation for prime %s", p.String())
}

func sumTwoSquaresRepresentation(n *big.Int) (*big.Int, *big.Int, []IntFactor, error) {
	if n == nil || n.Sign() < 0 {
		return nil, nil, nil, fmt.Errorf("sum_two_squares requires a non-negative integer")
	}
	if n.Sign() == 0 {
		return big.NewInt(0), big.NewInt(0), nil, nil
	}
	factors, err := FactorIntMCA(n)
	if err != nil {
		return nil, nil, nil, err
	}
	ok, obstruction := isSumTwoSquaresByFactors(factors)
	if !ok {
		return nil, nil, factors, fmt.Errorf("no representation: %s", obstruction)
	}
	a := big.NewInt(1)
	b := big.NewInt(0)
	for _, f := range factors {
		if f.Prime == nil || f.Exp <= 0 || f.Prime.Sign() <= 0 {
			continue
		}
		p := new(big.Int).Set(f.Prime)
		mod4 := new(big.Int).Mod(new(big.Int).Set(p), big.NewInt(4))
		switch {
		case p.Cmp(big.NewInt(2)) == 0:
			for i := 0; i < f.Exp; i++ {
				a, b = multiplyTwoSquares(a, b, big.NewInt(1), big.NewInt(1))
			}
		case mod4.Cmp(big.NewInt(1)) == 0:
			pa, pb, err := sumTwoSquaresPrimeRep(p)
			if err != nil {
				return nil, nil, factors, err
			}
			for i := 0; i < f.Exp; i++ {
				a, b = multiplyTwoSquares(a, b, pa, pb)
			}
		default:
			scale := new(big.Int).Exp(p, big.NewInt(int64(f.Exp/2)), nil)
			a, b = multiplyTwoSquares(a, b, scale, big.NewInt(0))
		}
	}
	a, b = canonicalTwoSquares(a, b)
	return a, b, factors, nil
}

func formatTwoSquaresPair(a, b *big.Int) string {
	return fmt.Sprintf("(%s, %s)", a.String(), b.String())
}

// IsSumTwoSquaresString certifies whether n is representable as a^2+b^2.
func IsSumTwoSquaresString(nExpr string) (string, error) {
	n, err := parseNonNegativeIntBigExpr(nExpr, "is_sum_two_squares argument")
	if err != nil {
		return "", err
	}
	if n.Sign() == 0 {
		return "true (0 = 0^2 + 0^2)", nil
	}
	factors, err := FactorIntMCA(n)
	if err != nil {
		return "", err
	}
	ok, obstruction := isSumTwoSquaresByFactors(factors)
	if !ok {
		return fmt.Sprintf("false (%s)", obstruction), nil
	}
	a, b, _, err := sumTwoSquaresRepresentation(n)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("true (%s = %s^2 + %s^2)", n.String(), a.String(), b.String()), nil
}

// SumTwoSquaresString returns one exact representation n = a^2+b^2 when it exists.
func SumTwoSquaresString(nExpr string) (string, error) {
	n, err := parseNonNegativeIntBigExpr(nExpr, "sum_two_squares argument")
	if err != nil {
		return "", err
	}
	a, b, _, err := sumTwoSquaresRepresentation(n)
	if err != nil {
		if n.Sign() >= 0 && strings.Contains(err.Error(), "no representation:") {
			return "no representation", nil
		}
		return "", err
	}
	return formatTwoSquaresPair(a, b), nil
}

// SumTwoSquaresPrimeString returns one exact representation p = a^2+b^2 for primes p.
func SumTwoSquaresPrimeString(pExpr string) (string, error) {
	p, err := parsePositiveIntBigExpr(pExpr, "sum_two_squares_prime argument")
	if err != nil {
		return "", err
	}
	a, b, err := sumTwoSquaresPrimeRep(p)
	if err != nil {
		if strings.Contains(err.Error(), "is not of the form 4k+1") {
			return "no representation", nil
		}
		return "", err
	}
	return formatTwoSquaresPair(a, b), nil
}

// SumTwoSquaresDataString summarizes the chapter-12 criterion and one exact representation.
func SumTwoSquaresDataString(nExpr string) (string, error) {
	n, err := parseNonNegativeIntBigExpr(nExpr, "sum_two_squares_data argument")
	if err != nil {
		return "", err
	}
	if n.Sign() == 0 {
		return "representable=true; factorization=0; representation=0^2 + 0^2; obstruction=none", nil
	}
	factors, err := FactorIntMCA(n)
	if err != nil {
		return "", err
	}
	ok, obstruction := isSumTwoSquaresByFactors(factors)
	if !ok {
		return fmt.Sprintf("representable=false; factorization=%s; obstruction=%s", formatIntFactorization(factors), obstruction), nil
	}
	a, b, _, err := sumTwoSquaresRepresentation(n)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf(
		"representable=true; factorization=%s; representation=%s^2 + %s^2; obstruction=none",
		formatIntFactorization(factors), a.String(), b.String(),
	), nil
}
