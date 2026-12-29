package polynomial

import (
	"math/big"
	"strings"
)

// The equations that become Kummer's equation z*w'' + (b-z)*w' - a*w = 0 (NIST Handbook 13.2.1):
//
//	t*y'' + (B + k*t)*y' + (g + d*t)*y = 0,    t = x - x0.
//
// With y = exp(s*t)*w and s^2 + k*s + d = 0 the term d*t disappears, K = k + 2*s takes the place of k, and z = -K*t gives
// b = B and a = (g + s*B)/K. The solutions are M(a, b, z) and z^(1-b)*M(a-b+1, 2-b, z) (13.2.2, 13.2.27), which are independent
// when b is not an integer; U(a, b, z) takes the place of the one that does not exist, or of the second for b = 1 (13.2.6). For K = 0 the
// equation is one of Bessel's. The coefficients may have parameters.

func dsolveSolveConfluent(ctx dsolveContext, part dsolveLinearComponent, classifyOnly bool) (string, bool) {
	x := ctx.Variable
	if part.coeffs[2] == nil || part.coeffs[1] == nil || part.free != nil && !symbolicIsZero(dsolveFreeText(part, x)) {
		return "", false
	}
	al := specialODEAlg{variable: x}
	read := func(k int) (map[int]string, bool) {
		if part.coeffs[k] == nil {
			return map[int]string{}, true
		}
		p, ok := specialODEPolyFromAST(part.coeffs[k], x)
		if !ok {
			return nil, false
		}
		texts := specialODEPolyTexts(al, p)
		return texts, specialODEDegreesWithin(texts, 0, 1)
	}
	lead, ok2 := read(2)
	first, ok1 := read(1)
	last, ok0 := read(0)
	if !ok0 || !ok1 || !ok2 || lead[1] == "" {
		return "", false
	}
	over := func(texts map[int]string, d int) string {
		return al.S("(" + specialODETextOrZero(texts, d) + ")/(" + lead[1] + ")")
	}
	x0 := al.S("-(" + over(lead, 0) + ")")
	k, d := over(first, 1), over(last, 1)
	B := al.S("(" + over(first, 0) + ")+(" + k + ")*(" + x0 + ")")
	g := al.S("(" + over(last, 0) + ")+(" + d + ")*(" + x0 + ")")
	b, rationalB := specialODERat(B)
	wholeB := rationalB && b.IsInt()

	// The roots s, the one with K < 0 first when b is an integer: U(a, b, z) is real for z > 0.
	var roots []string
	if d == "0" {
		roots = []string{"0", al.S("-(" + k + ")")}
	} else {
		rk, okK := specialODERat(k)
		rd, okD := specialODERat(d)
		if !okK || !okD {
			return "", false
		}
		disc := new(big.Rat).Sub(new(big.Rat).Mul(rk, rk), new(big.Rat).Mul(big.NewRat(4, 1), rd))
		if disc.Sign() <= 0 {
			return "", false
		}
		root, exact := ratSqrtIfPerfectSquare(disc)
		if !exact {
			return "", false
		}
		for _, sign := range []int64{-1, 1} {
			s := new(big.Rat).Mul(root, big.NewRat(sign, 1))
			s.Sub(s, rk).Mul(s, halfRat)
			roots = append(roots, formatRat(s))
		}
	}
	s := roots[0]
	if rk, ok := specialODERat(k); ok && wholeB && d == "0" && rk.Sign() > 0 {
		s = roots[1]
	}
	K := al.S("(" + k + ")+2*(" + s + ")")
	if al.Zero(K) {
		return "", false
	}
	a := al.S("((" + g + ")+(" + s + ")*(" + B + "))/(" + K + ")")
	t := x
	if x0 != "0" {
		t = specialODEAddText(x, al.S("-("+x0+")"))
	}
	z := al.S("-(" + K + ")*(" + t + ")")
	fields := []string{"type = confluent_hypergeometric", "order = 2", "linear = true",
		"parameters = a = " + a + ", b = " + B + ", z = " + z,
		"source = NIST Handbook 13.2.1, 13.2.2, 13.2.6, 13.2.27"}
	if classifyOnly {
		return formatBlumFields(append(fields, "solution = not_requested")...), true
	}
	kummer := func(a, b string) string { return "Hypergeometric1F1(" + a + "," + b + "," + z + ")" }
	regular := kummer(a, B)
	singular := kummer(al.S("("+a+")-("+B+")+1"), al.S("2-("+B+")"))
	power := al.S("1-(" + B + ")")
	base := t
	if specialODEHasTopLevelSign(t) {
		base = "(" + t + ")"
	}
	if power != "0" {
		if p, ok := specialODERat(power); ok && p.Cmp(big.NewRat(1, 1)) == 0 {
			singular = base + "*" + singular
		} else if ok && p.Cmp(halfRat) == 0 {
			singular = "sqrt(" + t + ")*" + singular
		} else if ok && p.IsInt() && p.Sign() > 0 {
			singular = base + "^" + power + "*" + singular
		} else {
			singular = base + "^(" + power + ")*" + singular
		}
	}
	var where []string
	basis := []string{regular, singular}
	if wholeB {
		tricomi := "HypergeometricU(" + a + "," + B + "," + z + ")"
		excluded := a
		if b.Sign() <= 0 {
			basis[0], excluded = singular, al.S("("+a+")-("+B+")+1")
		}
		basis[1] = tricomi
		if _, number := specialODERat(excluded); !number {
			where = append(where, excluded+" is not 0, -1, -2, ...")
		}
		if strings.HasPrefix(z, "-") {
			where = append(where, t+" < 0")
		} else {
			where = append(where, t+" > 0")
		}
	} else if !rationalB {
		where = append(where, B+" is not an integer")
	} else {
		where = append(where, t+" > 0")
	}
	if s != "0" {
		factor := "exp(" + al.S("("+s+")*("+t+")") + ")"
		basis[0], basis[1] = factor+"*"+basis[0], factor+"*"+basis[1]
	}
	if !dsolveVerifiedBasis(ctx, basis) {
		return "", false
	}
	fields = append(fields, "valid_where = "+strings.Join(where, " and "))
	return formatBlumFields(append(fields, "general_solution = "+ctx.DepName+" = "+dsolveCCLinearCombination(basis))...), true
}
