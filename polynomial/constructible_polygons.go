package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

// ConstructibleNgonString reports whether the regular n-gon is constructible
// by the Gauss-Wantzel criterion.
func ConstructibleNgonString(nExpr string) (string, error) {
	report, err := constructiblePolygonReportFromExpr(nExpr, "constructible_ngon")
	if err != nil {
		return "", err
	}
	if report.constructible {
		return "true (" + report.certificate + ")", nil
	}
	return "false (" + report.certificate + ")", nil
}

// IsConstructiblePolygonString is an alias for ConstructibleNgonString.
func IsConstructiblePolygonString(nExpr string) (string, error) {
	return ConstructibleNgonString(nExpr)
}

// ConstructiblePolygonDataString returns a richer constructibility report.
func ConstructiblePolygonDataString(nExpr string) (string, error) {
	report, err := constructiblePolygonReportFromExpr(nExpr, "constructible_polygon_data")
	if err != nil {
		return "", err
	}
	fermatText := "[]"
	if len(report.fermatPrimes) > 0 {
		fermatText = formatBigIntSlice(report.fermatPrimes)
	}
	return fmt.Sprintf("constructible=%t; factorization=%s; fermat_primes=%s; phi(n)=%s; phi_power_of_two=%t; certificate=%s",
		report.constructible, report.factorization, fermatText, report.phi.String(), report.phiPowerOfTwo, report.certificate), nil
}

type constructiblePolygonReport struct {
	n               *big.Int
	factorization   string
	constructible   bool
	fermatPrimes    []*big.Int
	phi             *big.Int
	phiPowerOfTwo   bool
	certificate     string
	twoExponent     int
	oddPrimeFactors []IntFactor
}

func constructiblePolygonReportFromExpr(nExpr, name string) (constructiblePolygonReport, error) {
	n, err := parsePositiveIntBigExpr(nExpr, name+" argument")
	if err != nil {
		return constructiblePolygonReport{}, err
	}
	if n.Cmp(big.NewInt(3)) < 0 {
		return constructiblePolygonReport{}, fmt.Errorf("%s requires n >= 3", name)
	}
	return constructiblePolygonReportBig(n)
}

func constructiblePolygonReportBig(n *big.Int) (constructiblePolygonReport, error) {
	factors, err := FactorIntMCA(n)
	if err != nil {
		return constructiblePolygonReport{}, err
	}
	report := constructiblePolygonReport{
		n:             new(big.Int).Set(n),
		factorization: formatIntFactorization(factors),
	}
	report.twoExponent, report.oddPrimeFactors = splitTwoAndOddPrimeFactors(factors)
	report.phi, err = eulerPhiBig(n)
	if err != nil {
		return constructiblePolygonReport{}, err
	}
	report.phiPowerOfTwo = isPowerOfTwoBig(report.phi)

	constructible := true
	certificate := ""
	for _, factor := range report.oddPrimeFactors {
		if factor.Exp != 1 {
			constructible = false
			certificate = fmt.Sprintf("odd prime factor %s appears with exponent %d, so n is not 2^k times a product of distinct Fermat primes", factor.Prime.String(), factor.Exp)
			break
		}
		if !isOddFermatPrime(factor.Prime) {
			constructible = false
			certificate = fmt.Sprintf("odd prime factor %s is not a Fermat prime", factor.Prime.String())
			break
		}
		report.fermatPrimes = append(report.fermatPrimes, new(big.Int).Set(factor.Prime))
	}
	if constructible {
		certificate = fmt.Sprintf("n = %s and phi(n) = %s is a power of two", constructibleShapeText(report.twoExponent, report.fermatPrimes), report.phi.String())
	}
	if constructible != report.phiPowerOfTwo {
		return constructiblePolygonReport{}, fmt.Errorf("constructibility criterion and phi(n) power-of-two check disagree for n=%s", n.String())
	}
	report.constructible = constructible
	report.certificate = certificate
	return report, nil
}

func splitTwoAndOddPrimeFactors(factors []IntFactor) (int, []IntFactor) {
	twoExp := 0
	odd := make([]IntFactor, 0, len(factors))
	for _, factor := range factors {
		if factor.Prime == nil || factor.Exp <= 0 {
			continue
		}
		if factor.Prime.Cmp(big.NewInt(2)) == 0 {
			twoExp = factor.Exp
			continue
		}
		odd = append(odd, factor)
	}
	return twoExp, odd
}

func isPowerOfTwoBig(n *big.Int) bool {
	return n != nil && n.Sign() > 0 && n.BitLen() == int(n.TrailingZeroBits())+1
}

func isOddFermatPrime(p *big.Int) bool {
	if p == nil || p.Cmp(big.NewInt(2)) <= 0 {
		return false
	}
	m := new(big.Int).Sub(p, big.NewInt(1))
	if !isPowerOfTwoBig(m) {
		return false
	}
	exponent := m.BitLen() - 1
	return exponent > 0 && exponent&(exponent-1) == 0
}

func constructibleShapeText(twoExp int, fermatPrimes []*big.Int) string {
	parts := make([]string, 0, len(fermatPrimes)+1)
	parts = append(parts, fmt.Sprintf("2^%d", twoExp))
	for _, prime := range fermatPrimes {
		parts = append(parts, prime.String())
	}
	return strings.Join(parts, " * ")
}
