package polynomial

import (
	"fmt"
	"math/big"
)

// CyclotomicPolynomial computes the nth cyclotomic polynomial Φ_n in Z[varName].
//
// Source: Modern Computer Algebra, Algorithm 14.48 (pdf/done/Modern Computer Algebra.md L11538-L11543).
func CyclotomicPolynomial(n int, varName string) (*PolyOverField, error) {
	if stringsTrimSpaceASCII(varName) == "" {
		varName = "x"
	}
	intPoly, err := cyclotomicPolyInt(n)
	if err != nil {
		return nil, err
	}
	return intPolyToRational(intPoly, varName), nil
}

func cyclotomicPolyInt(n int) (*PolyInt, error) {
	if n <= 0 {
		return nil, fmt.Errorf("cyclotomic index must be positive")
	}

	primes := distinctPrimeDivisors(n)

	// f0 = x - 1
	f := &PolyInt{Coeffs: []*big.Int{big.NewInt(-1), big.NewInt(1)}}

	m := 1
	for _, p := range primes {
		m *= p
		fPow := substituteVarPowPolyInt(f, p)
		next, ok := polyIntDivide(fPow, f)
		if !ok {
			return nil, fmt.Errorf("cyclotomic: non-exact division in step p=%d", p)
		}
		f = trimPolyInt(next)
	}

	k := n / m
	if k > 1 {
		f = trimPolyInt(substituteVarPowPolyInt(f, k))
	}

	// Normalize sign so leading coefficient is positive.
	if f.LeadingCoeff().Sign() < 0 {
		for i := range f.Coeffs {
			f.Coeffs[i] = new(big.Int).Neg(f.Coeffs[i])
		}
	}
	return trimPolyInt(f), nil
}

func substituteVarPowPolyInt(f *PolyInt, k int) *PolyInt {
	if f == nil {
		return &PolyInt{Coeffs: []*big.Int{big.NewInt(0)}}
	}
	if k <= 0 {
		return &PolyInt{Coeffs: []*big.Int{big.NewInt(0)}}
	}
	if len(f.Coeffs) == 0 {
		return &PolyInt{Coeffs: []*big.Int{big.NewInt(0)}}
	}
	if k == 1 {
		coeffs := make([]*big.Int, len(f.Coeffs))
		for i, c := range f.Coeffs {
			coeffs[i] = new(big.Int).Set(c)
		}
		return &PolyInt{Coeffs: coeffs}
	}

	deg := f.Degree()
	out := make([]*big.Int, deg*k+1)
	for i := range out {
		out[i] = big.NewInt(0)
	}
	for exp, c := range f.Coeffs {
		if c == nil || c.Sign() == 0 {
			continue
		}
		out[exp*k] = new(big.Int).Set(c)
	}
	return &PolyInt{Coeffs: out}
}

func distinctPrimeDivisors(n int) []int {
	if n <= 1 {
		return nil
	}
	x := n
	var out []int
	for p := 2; p*p <= x; p++ {
		if x%p != 0 {
			continue
		}
		out = append(out, p)
		for x%p == 0 {
			x /= p
		}
	}
	if x > 1 {
		out = append(out, x)
	}
	return out
}

func trimPolyInt(p *PolyInt) *PolyInt {
	if p == nil || len(p.Coeffs) == 0 {
		return &PolyInt{Coeffs: []*big.Int{big.NewInt(0)}}
	}
	coeffs := make([]*big.Int, len(p.Coeffs))
	for i, c := range p.Coeffs {
		if c == nil {
			coeffs[i] = big.NewInt(0)
		} else {
			coeffs[i] = new(big.Int).Set(c)
		}
	}
	for len(coeffs) > 1 && coeffs[len(coeffs)-1].Sign() == 0 {
		coeffs = coeffs[:len(coeffs)-1]
	}
	return &PolyInt{Coeffs: coeffs}
}

// stringsTrimSpaceASCII avoids pulling in strings in core math code; this mirrors strings.TrimSpace
// for the limited ASCII identifiers we accept for variables.
func stringsTrimSpaceASCII(s string) string {
	start := 0
	for start < len(s) {
		b := s[start]
		if b != ' ' && b != '\n' && b != '\t' && b != '\r' && b != '\f' && b != '\v' {
			break
		}
		start++
	}
	end := len(s)
	for end > start {
		b := s[end-1]
		if b != ' ' && b != '\n' && b != '\t' && b != '\r' && b != '\f' && b != '\v' {
			break
		}
		end--
	}
	return s[start:end]
}
