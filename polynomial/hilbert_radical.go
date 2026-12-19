package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"strings"
)

// Square roots for the Hilbert transform (hilbert_transform.go): of a rational function of the
// parameters, and the radical delta of a quadratic block with one root in each half-plane.

// hilbertRFSquareRoot returns s with s^2 = r in Q(parameters) when r is a square there.
func hilbertRFSquareRoot(r *RationalFunc) (*RationalFunc, bool) {
	if r == nil || r.IsZero() {
		return nil, false
	}
	nt, err := hilbertTerms(hpConst(hqReal(NewRationalFunc(r.Num, NewPolyConst(big.NewRat(1, 1))))))
	if err != nil {
		return nil, false
	}
	dt, err := hilbertTerms(hpConst(hqReal(NewRationalFunc(r.Den, NewPolyConst(big.NewRat(1, 1))))))
	if err != nil {
		return nil, false
	}
	fr, err := FactorExprString("(" + hilbertTermsString(nt, "_") + ")/(" + hilbertTermsString(dt, "_") + ")")
	if err != nil {
		return nil, false
	}
	unit, err := parseStandaloneExpr(fr.Unit)
	if err != nil {
		return nil, false
	}
	reader := &hilbertReader{t: "_", params: map[string]bool{}}
	uv, err := reader.read(unit)
	if err != nil || uv.num.deg() != 0 || uv.den.deg() != 0 {
		return nil, false
	}
	// A fractional unit such as 4/9 reads as the fraction 4 over 9: divide before testing it.
	uq, err := uv.num[0].div(uv.den[0])
	if err != nil || !uq.im.IsZero() {
		return nil, false
	}
	u, ok := hilbertRFRat(uq.re)
	if !ok || u.Sign() <= 0 {
		return nil, false
	}
	un, ud := new(big.Int).Sqrt(u.Num()), new(big.Int).Sqrt(u.Denom())
	if new(big.Int).Mul(un, un).Cmp(u.Num()) != 0 || new(big.Int).Mul(ud, ud).Cmp(u.Denom()) != 0 {
		return nil, false
	}
	parts := []string{new(big.Rat).SetFrac(un, ud).RatString()}
	for _, ft := range fr.Factors {
		if ft.Multiplicity%2 != 0 {
			return nil, false
		}
		parts = append(parts, fmt.Sprintf("(%s)^(%d)", ft.Factor, ft.Multiplicity/2))
	}
	parsed, err := parseStandaloneExpr(strings.Join(parts, "*"))
	if err != nil {
		return nil, false
	}
	v, err := reader.read(parsed)
	if err != nil {
		return nil, false
	}
	v, err = hfReduce(v)
	if err != nil || v.num.deg() != 0 || v.den.deg() != 0 {
		return nil, false
	}
	s, err := v.num[0].div(v.den[0])
	if err != nil || !s.im.IsZero() || !s.re.Mul(s.re).Sub(r).IsZero() {
		return nil, false
	}
	return s.re, true
}

// hilbertRadical is delta = gamma*omega for the square root delta of a quadratic block, omega
// printed as key ("" for 1).
type hilbertRadical struct {
	key   string
	gamma hq
}

// hilbertDeltaRadical returns delta = i*sqrt(-Delta), Delta = beta^2 - 4*gamma the discriminant
// of the monic quadratic h, with sqrt the principal branch. Its imaginary part Re sqrt(-Delta)
// is positive because Delta is not in [0, inf) (checked), so delta is the root that
// hilbertDeltaBlock needs. Three printed forms, all of the same number:
//   - -Delta = c^2 d > 0 rational, d squarefree: delta = i*c*sqrt(d);
//   - -Delta = u + v*i, v != 0, with |Delta| = m rational: sqrt(-Delta) = sqrt(A)*(1 + i*v/(2A)),
//     A = (m + u)/2 > 0 (square it: A - v^2/(4A) = u because m^2 = u^2 + v^2);
//   - otherwise sqrt(-Delta) = (s/q)*sqrt(w) with w a Gaussian integer, s, q > 0 integers.
func hilbertDeltaRadical(h hpoly) (hilbertRadical, error) {
	beta, gamma := h[1], h[0]
	disc := beta.mul(beta).sub(gamma.mul(hqInt(4)))
	u, v, ok := disc.neg().rats()
	if !ok {
		return hilbertRadical{}, errors.New("internal error: a quadratic block has parameters")
	}
	if v.Sign() == 0 && u.Sign() <= 0 {
		return hilbertRadical{}, errors.New("internal error: a quadratic block with a real discriminant has both roots in one half-plane")
	}
	if v.Sign() == 0 {
		c, d := hilbertSquarefreeRat(u)
		return hilbertRadicalOf(hq{NewRationalZero(), NewRationalConst(c)}, d), nil
	}
	m2 := new(big.Rat).Add(new(big.Rat).Mul(u, u), new(big.Rat).Mul(v, v))
	if m, ok := hilbertRatSqrt(m2); ok {
		halfSum := new(big.Rat).Quo(new(big.Rat).Add(m, u), big.NewRat(2, 1)) // A in the comment
		c, d := hilbertSquarefreeRat(halfSum)
		// delta = i*sqrt(A)*(1 + i v/(2A)) = sqrt(A)*(-v/(2A) + i).
		re := new(big.Rat).Neg(new(big.Rat).Quo(v, new(big.Rat).Mul(big.NewRat(2, 1), halfSum)))
		return hilbertRadicalOf(hqGauss(new(big.Rat).Mul(c, re), c), d), nil
	}
	q := new(big.Int).Set(u.Denom())
	q.Mul(q, new(big.Int).Quo(v.Denom(), new(big.Int).GCD(nil, nil, q, v.Denom())))
	q2 := new(big.Rat).SetInt(new(big.Int).Mul(q, q))
	uInt := new(big.Rat).Mul(u, q2).Num()
	vInt := new(big.Rat).Mul(v, q2).Num()
	s := hilbertSquarePart(new(big.Int).GCD(nil, nil, new(big.Int).Abs(uInt), new(big.Int).Abs(vInt)))
	s2 := new(big.Int).Mul(s, s)
	w := hqGauss(new(big.Rat).SetFrac(uInt, s2), new(big.Rat).SetFrac(vInt, s2))
	// u != 0 here (u = 0 makes |Delta| = |v| rational) and v != 0, so w has both parts.
	wr, wi, ok := w.rats()
	if !ok || wr.Sign() == 0 || wi.Sign() == 0 {
		return hilbertRadical{}, errors.New("internal error: the radicand of a quadratic block is not a Gaussian number with both parts")
	}
	key := "sqrt(" + wr.RatString() + hilbertSignedImag(wi) + ")"
	return hilbertRadical{key: key, gamma: hq{NewRationalZero(), NewRationalConst(new(big.Rat).SetFrac(s, q))}}, nil
}

func hilbertSignedImag(im *big.Rat) string {
	a := new(big.Rat).Abs(im)
	text := a.RatString() + "*i"
	if a.Cmp(big.NewRat(1, 1)) == 0 {
		text = "i"
	}
	if im.Sign() < 0 {
		return " - " + text
	}
	return " + " + text
}

func hilbertRadicalOf(gamma hq, d *big.Int) hilbertRadical {
	if d.Cmp(big.NewInt(1)) == 0 {
		return hilbertRadical{gamma: gamma}
	}
	return hilbertRadical{key: "sqrt(" + d.String() + ")", gamma: gamma}
}

// hilbertSquarefreeRat writes a positive rational r = c^2 * d with c > 0 rational and d a
// positive integer free of the squares found by trial division (d need not be squarefree when
// it has a large repeated prime factor; the identity holds either way).
func hilbertSquarefreeRat(r *big.Rat) (*big.Rat, *big.Int) {
	// r = (n*q)/q^2.
	nq := new(big.Int).Mul(r.Num(), r.Denom())
	s := hilbertSquarePart(nq)
	d := new(big.Int).Quo(nq, new(big.Int).Mul(s, s))
	return new(big.Rat).SetFrac(s, r.Denom()), d
}

// hilbertSquarePart returns the largest s with s^2 | n found by trial division up to a bound,
// times the square root of the cofactor when that is a perfect square.
func hilbertSquarePart(n *big.Int) *big.Int {
	n = new(big.Int).Abs(n)
	s := big.NewInt(1)
	if n.Sign() == 0 {
		return s
	}
	const bound = 100000
	p := big.NewInt(2)
	pp := new(big.Int)
	for p.Int64() <= bound {
		pp.Mul(p, p)
		if pp.Cmp(n) > 0 {
			break
		}
		for new(big.Int).Rem(n, pp).Sign() == 0 {
			n.Quo(n, pp)
			s.Mul(s, p)
		}
		for new(big.Int).Rem(n, p).Sign() == 0 {
			n.Quo(n, p)
		}
		p.Add(p, big.NewInt(1))
	}
	if r := new(big.Int).Sqrt(n); new(big.Int).Mul(r, r).Cmp(n) == 0 {
		s.Mul(s, r)
	}
	return s
}

// hilbertRatSqrt returns the square root of a nonnegative rational when it is rational.
func hilbertRatSqrt(r *big.Rat) (*big.Rat, bool) {
	if r.Sign() < 0 {
		return nil, false
	}
	n, d := new(big.Int).Sqrt(r.Num()), new(big.Int).Sqrt(r.Denom())
	if new(big.Int).Mul(n, n).Cmp(r.Num()) != 0 || new(big.Int).Mul(d, d).Cmp(r.Denom()) != 0 {
		return nil, false
	}
	return new(big.Rat).SetFrac(n, d), true
}
