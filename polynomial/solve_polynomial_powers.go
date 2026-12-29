package polynomial

import (
	"fmt"
	"math/big"
)

// Roots of a polynomial with symbols in its coefficients, without factoring it where that is not needed
// (eqSolver.polyRoots). r^4*(c^2+s^2)^2 - a^2*r^2*(c^2-s^2) is r^2 times a quadratic, and the factorizer is slow on
// polynomials in many symbols.

// spWithoutPowerOf divides p by the highest power of the generator gi that divides it; divided is false when that is 1.
func spWithoutPowerOf(p *spPoly, gi int) (rest *spPoly, divided bool) {
	coeffs, deg := spCoefficientsIn(p, gi)
	low := deg
	for d := range coeffs {
		low = min(low, d)
	}
	if low == 0 {
		return p, false
	}
	return spMapExponent(p, gi, func(e int) int { return e - low }), true
}

// spMapExponent applies f, which is injective, to the exponent of the generator gi in every term.
func spMapExponent(p *spPoly, gi int, f func(int) int) *spPoly {
	out := &spPoly{terms: make(map[string]*big.Int, len(p.terms)), den: new(big.Int).Set(p.den)}
	for k, c := range p.terms {
		idx, exp := spKeyPairs(k)
		for j := range idx {
			if idx[j] == gi {
				exp[j] = f(exp[j])
			}
		}
		out.terms[spKey(idx, exp)] = new(big.Int).Set(c)
	}
	return out
}

// provedIrreducibleQuadratic returns p, of degree 2 in the generator gi, without the common factor of its coefficients, when that
// is proved irreducible (irreducibleQuadratic in exact_eigen.go).
func provedIrreducibleQuadratic(p *spPoly, gi int, g *spGens) (*spPoly, bool) {
	if !irreducibleQuadratic(p, gi) {
		return nil, false
	}
	coeffs, _ := spCoefficientsIn(p, gi)
	content := spPlaceholderPolyMV(coeffs[2])
	for _, d := range []int{1, 0} {
		if c := coeffs[d]; c != nil && !content.IsConstant() {
			if content = PolyMVGCD(content, spPlaceholderPolyMV(c)); content == nil || content.IsZero() {
				return nil, false
			}
		}
	}
	if !content.IsConstant() {
		quotient, err := PolyMVExactDiv(spPlaceholderPolyMV(p), content)
		if err != nil {
			return nil, false
		}
		var ok bool
		if p, ok = spFromPlaceholders(quotient, g); !ok {
			return nil, false
		}
	}
	p = p.clone()
	p.scaleBy(new(big.Rat).Inv(spPrimitiveScale(p, g)))
	return p, true
}

// rootsByPower finds the roots of p, a polynomial in the power r^k of the generator r = gi for some k > 1 and not divisible by r: the
// roots u in r^k, and for each the k roots of r^k = u. ok is false when there is no such k, the roots in r^k are not found, or
// s.byPower is not set.
func (s *eqSolver) rootsByPower(p *spPoly, gi int, g *spGens) (roots []string, ok bool) {
	if !s.byPower {
		return nil, false
	}
	coeffs, _ := spCoefficientsIn(p, gi)
	k := 0
	for d := range coeffs {
		for a, b := d, k; ; a, b = b, a%b {
			if b == 0 {
				k = a
				break
			}
		}
	}
	if k < 2 || coeffs[0] == nil {
		return nil, false
	}
	powers, err := s.polyRoots(spMapExponent(p, gi, func(e int) int { return e / k }), gi, g)
	if err != nil {
		return nil, false
	}
	for _, u := range powers {
		roots = append(roots, rootsOfPower(u, k)...)
	}
	return roots, true
}

// rootsOfPower writes the k solutions of r^k = u for u that is not 0, in the forms of buildBinomialRoots.
func rootsOfPower(u string, k int) []string {
	switch k {
	case 2:
		return []string{"sqrt(" + u + ")", "-sqrt(" + u + ")"}
	case 3:
		root := "cbrt(" + u + ")"
		return []string{root, "((-1 + sqrt(-3))/2)*" + root, "((-1 - sqrt(-3))/2)*" + root}
	case 4:
		root := "(" + u + ")^(1/4)"
		return []string{root, "-" + root, "i*" + root, "-i*" + root}
	}
	out := make([]string, k)
	for j := range out {
		out[j] = fmt.Sprintf("((%s)^(1/%d))*omega(%d,%d)", u, k, k, j)
	}
	return out
}
