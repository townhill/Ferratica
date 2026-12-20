package polynomial

import (
	"fmt"
	"math/big"
)

// Normalised least common multiples (Ferratica-3cyz1).
//
// lcm(x^2-1, x^2+2*x+1) was printed as (-1/2)*x^3 + ...: p*q/gcd with whatever unit the Euclidean
// gcd happened to carry (-2*x - 2). A least common multiple over a field is defined up to a unit,
// so it is normalised here the way GCDExprString normalises a gcd: primitive over the integers
// with a positive leading term, and primitive in the variable when one is given. Two nonzero
// rational constants are the exception, since they have a least common multiple as numbers:
// lcm(a/b, c/d) = lcm(a, c)/gcd(b, d) for fractions in lowest terms, so lcm(4, 6) = 12.

// rationalLCM is the least positive rational that is an integer multiple of both a and b
// (nonzero).
func rationalLCM(a, b *big.Rat) *big.Rat {
	an, cn := new(big.Int).Abs(a.Num()), new(big.Int).Abs(b.Num())
	num := new(big.Int).Div(new(big.Int).Mul(an, cn), new(big.Int).GCD(nil, nil, an, cn))
	den := new(big.Int).GCD(nil, nil, a.Denom(), b.Denom())
	return new(big.Rat).SetFrac(num, den)
}

// spRationalConstant returns the value of a constant polynomial.
func spRationalConstant(p *spPoly) (*big.Rat, bool) {
	if p.isZero() {
		return new(big.Rat), true
	}
	if c := p.terms[""]; len(p.terms) == 1 && c != nil {
		return new(big.Rat).SetFrac(c, p.den), true
	}
	return nil, false
}

// LCMExprString returns the least common multiple of two polynomials in any number of symbols over
// Q, normalised as described above. With a variable the result is primitive in it (the content in
// the other symbols is a unit of the coefficient field). lcm(p, 0) = 0.
func LCMExprString(pExpr, qExpr, variable string) (string, error) {
	g := newSpGens()
	var sps [2]*spPoly
	for i, expr := range []string{pExpr, qExpr} {
		parsed, err := parseStandaloneExpr(expr)
		if err != nil {
			return "", err
		}
		if sps[i], err = spFromAST(parsed, g, false); err != nil {
			return "", err
		}
	}
	if sps[0].isZero() || sps[1].isZero() {
		return "0", nil
	}
	if a, okA := spRationalConstant(sps[0]); okA {
		if b, okB := spRationalConstant(sps[1]); okB {
			return rationalLCM(a, b).RatString(), nil
		}
	}
	p, q := spToPolyMV(sps[0], g), spToPolyMV(sps[1], g)
	gcd := PolyMVGCD(p, q)
	if gcd == nil || gcd.IsZero() {
		return "", fmt.Errorf("lcm: no gcd")
	}
	// The gcd is a candidate until it divides both inputs (Brown 1971, Sec 4.3).
	cofactor, err := PolyMVExactDiv(p, gcd)
	if err != nil {
		return "", fmt.Errorf("lcm: the gcd candidate does not divide the input: %w", err)
	}
	if _, err := PolyMVExactDiv(q, gcd); err != nil {
		return "", fmt.Errorf("lcm: the gcd candidate does not divide the input: %w", err)
	}
	lcm := cofactor.Mul(q)
	if variable != "" {
		if content := polyMVContentInVar(lcm, variable); content != nil && !content.IsConstant() {
			if lcm, err = PolyMVExactDiv(lcm, content); err != nil {
				return "", err
			}
		}
	}
	sp, err := spFromPolyMV(lcm, g)
	if err != nil {
		return "", err
	}
	sp.scaleBy(new(big.Rat).Inv(spPrimitiveScale(sp, g)))
	text, _ := sp.format(g)
	return text, nil
}

// monicPolyOverField divides p by its leading coefficient.
func monicPolyOverField(p *PolyOverField) *PolyOverField {
	if p == nil || p.IsZero() {
		return p
	}
	inv, err := p.LeadingCoeff().InvSafe()
	if err != nil {
		return p
	}
	return p.Mul(NewPolyOverFieldConst(inv))
}
