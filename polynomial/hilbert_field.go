package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"sort"

	"ferratica/ast"
)

// Exact arithmetic for the Hilbert transform (hilbert_transform.go): the field
// K = Q(params)(i), dense polynomials over K, and the reader that turns an expression into a
// quotient of two such polynomials. Everything here is exact; nothing is evaluated in floating
// point.

// hq is the element re + im*i of K. re and im are its FORMAL coordinates in the basis {1, i}
// over Q(params). They are the real and imaginary parts of its value only when every parameter
// is real, so the half-plane code reads them as such only for parameter-free elements.
type hq struct{ re, im *RationalFunc }

func hqRat(r *big.Rat) hq        { return hq{NewRationalConst(r), NewRationalZero()} }
func hqInt(n int64) hq           { return hqRat(big.NewRat(n, 1)) }
func hqZero() hq                 { return hq{NewRationalZero(), NewRationalZero()} }
func hqOne() hq                  { return hqInt(1) }
func hqI() hq                    { return hq{NewRationalZero(), NewRationalOne()} }
func hqReal(r *RationalFunc) hq  { return hq{r, NewRationalZero()} }
func hqGauss(re, im *big.Rat) hq { return hq{NewRationalConst(re), NewRationalConst(im)} }

func hqParam(name string) hq {
	return hqReal(NewRationalFunc(NewPolyVar(name), NewPolyConst(big.NewRat(1, 1))))
}

func (a hq) isZero() bool    { return a.re.IsZero() && a.im.IsZero() }
func (a hq) add(b hq) hq     { return hq{a.re.Add(b.re), a.im.Add(b.im)} }
func (a hq) sub(b hq) hq     { return hq{a.re.Sub(b.re), a.im.Sub(b.im)} }
func (a hq) neg() hq         { return hq{a.re.Neg(), a.im.Neg()} }
func (a hq) mulI() hq        { return hq{a.im.Neg(), a.re} }
func (a hq) equal(b hq) bool { return a.sub(b).isZero() }
func (a hq) isConst() bool   { return a.re.IsConstant() && a.im.IsConstant() }

func (a hq) div(b hq) (hq, error) {
	bi, err := b.inv()
	if err != nil {
		return hq{}, err
	}
	return a.mul(bi), nil
}

func (a hq) mul(b hq) hq {
	return hq{a.re.Mul(b.re).Sub(a.im.Mul(b.im)), a.re.Mul(b.im).Add(a.im.Mul(b.re))}
}

// inv returns 1/a = (re - i im)/(re^2 + im^2). Q(params) is formally real, so re^2 + im^2 is
// zero only when re = im = 0.
func (a hq) inv() (hq, error) {
	n := a.re.Mul(a.re).Add(a.im.Mul(a.im))
	if n.IsZero() {
		return hq{}, errors.New("division by zero")
	}
	return hq{a.re.Div(n), a.im.Neg().Div(n)}, nil
}

// rats returns the rational coordinates of a parameter-free element.
func (a hq) rats() (re, im *big.Rat, ok bool) {
	re, ok1 := hilbertRFRat(a.re)
	im, ok2 := hilbertRFRat(a.im)
	return re, im, ok1 && ok2
}

func hilbertRFRat(r *RationalFunc) (*big.Rat, bool) {
	if r == nil || r.IsZero() {
		return new(big.Rat), true
	}
	if !r.IsConstant() || r.Num == nil || r.Den == nil || r.Num.Const == nil || r.Den.Const == nil {
		return nil, false
	}
	return new(big.Rat).Quo(r.Num.Const, r.Den.Const), true
}

// hpoly is a dense polynomial over K in one variable: index k holds the coefficient of t^k. It
// is kept trimmed (no zero leading coefficient); the zero polynomial is empty.
type hpoly []hq

func hpTrim(p hpoly) hpoly {
	n := len(p)
	for n > 0 && p[n-1].isZero() {
		n--
	}
	return p[:n]
}

func (p hpoly) deg() int { return len(p) - 1 }

func (p hpoly) lc() hq {
	if len(p) == 0 {
		return hqZero()
	}
	return p[len(p)-1]
}

func (p hpoly) coeff(k int) hq {
	if k < 0 || k >= len(p) {
		return hqZero()
	}
	return p[k]
}

func hpConst(c hq) hpoly { return hpTrim(hpoly{c}) }
func hpOne() hpoly       { return hpoly{hqOne()} }
func hpX() hpoly         { return hpoly{hqZero(), hqOne()} }

// hpLinear returns t - root.
func hpLinear(root hq) hpoly { return hpoly{root.neg(), hqOne()} }

func hpAdd(a, b hpoly) hpoly {
	out := make(hpoly, max(len(a), len(b)))
	for k := range out {
		out[k] = a.coeff(k).add(b.coeff(k))
	}
	return hpTrim(out)
}

func hpNeg(a hpoly) hpoly {
	out := make(hpoly, len(a))
	for k, c := range a {
		out[k] = c.neg()
	}
	return out
}

func hpSub(a, b hpoly) hpoly { return hpAdd(a, hpNeg(b)) }

func hpScale(a hpoly, c hq) hpoly {
	out := make(hpoly, len(a))
	for k, x := range a {
		out[k] = x.mul(c)
	}
	return hpTrim(out)
}

func hpMul(a, b hpoly) hpoly {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	out := make(hpoly, len(a)+len(b)-1)
	for k := range out {
		out[k] = hqZero()
	}
	for i, x := range a {
		if x.isZero() {
			continue
		}
		for j, y := range b {
			out[i+j] = out[i+j].add(x.mul(y))
		}
	}
	return hpTrim(out)
}

func hpPow(a hpoly, n int) hpoly {
	out := hpOne()
	for range n {
		out = hpMul(out, a)
	}
	return out
}

func hpEqual(a, b hpoly) bool { return len(hpSub(a, b)) == 0 }

// hpDivMod divides a by b: a = q*b + r with deg r < deg b.
func hpDivMod(a, b hpoly) (q, r hpoly, err error) {
	b = hpTrim(b)
	if len(b) == 0 {
		return nil, nil, errors.New("polynomial division by zero")
	}
	lcInv, err := b.lc().inv()
	if err != nil {
		return nil, nil, err
	}
	r = append(hpoly(nil), hpTrim(a)...)
	if len(r) < len(b) {
		return nil, r, nil
	}
	q = make(hpoly, len(r)-len(b)+1)
	for k := range q {
		q[k] = hqZero()
	}
	for len(r) >= len(b) {
		shift := len(r) - len(b)
		c := r[len(r)-1].mul(lcInv)
		q[shift] = c
		for k, y := range b {
			r[shift+k] = r[shift+k].sub(c.mul(y))
		}
		// The leading coefficient cancels exactly by construction.
		r = hpTrim(r[:len(r)-1])
	}
	return hpTrim(q), r, nil
}

// hpExactDiv returns a/b and fails unless b divides a.
func hpExactDiv(a, b hpoly) (hpoly, error) {
	q, r, err := hpDivMod(a, b)
	if err != nil {
		return nil, err
	}
	if len(r) != 0 {
		return nil, errors.New("internal error: inexact polynomial division")
	}
	return q, nil
}

func hpMonic(a hpoly) (hpoly, error) {
	if len(a) == 0 {
		return nil, nil
	}
	inv, err := a.lc().inv()
	if err != nil {
		return nil, err
	}
	return hpScale(a, inv), nil
}

// hpGCD returns the monic gcd of a and b (zero when both are zero).
func hpGCD(a, b hpoly) (hpoly, error) {
	a, b = hpTrim(a), hpTrim(b)
	for len(b) != 0 {
		_, r, err := hpDivMod(a, b)
		if err != nil {
			return nil, err
		}
		a, b = b, r
	}
	return hpMonic(a)
}

// hpInvMod returns s with s*a = 1 modulo m and deg s < deg m (extended Euclid). It fails when
// a and m are not coprime.
func hpInvMod(a, m hpoly) (hpoly, error) {
	_, r1, err := hpDivMod(a, m)
	if err != nil {
		return nil, err
	}
	r0 := hpTrim(m)
	s0, s1 := hpoly(nil), hpOne()
	for len(r1) > 1 {
		q, r, err := hpDivMod(r0, r1)
		if err != nil {
			return nil, err
		}
		r0, r1 = r1, r
		s0, s1 = s1, hpSub(s0, hpMul(q, s1))
	}
	if len(r1) == 0 {
		return nil, errors.New("internal error: the partial-fraction blocks are not coprime")
	}
	inv, err := r1[0].inv()
	if err != nil {
		return nil, err
	}
	_, s, err := hpDivMod(hpScale(s1, inv), m)
	return s, err
}

// hpIsConst reports whether every coefficient of a is free of parameters.
func hpIsConst(a hpoly) bool {
	for _, c := range a {
		if !c.isConst() {
			return false
		}
	}
	return true
}

// hpRealImag splits a parameter-free polynomial over Q(i) into its real and imaginary parts,
// A + i*B, with rational coefficients.
func hpRealImag(a hpoly) (re, im hrPoly, ok bool) {
	re, im = make(hrPoly, len(a)), make(hrPoly, len(a))
	for k, c := range a {
		r, i, cOK := c.rats()
		if !cOK {
			return nil, nil, false
		}
		re[k], im[k] = r, i
	}
	return re.trim(), im.trim(), true
}

// hfrac is num/den with num, den in K[t] and den nonzero.
type hfrac struct{ num, den hpoly }

func hfConst(c hq) hfrac { return hfrac{hpConst(c), hpOne()} }

func hfAdd(a, b hfrac) hfrac {
	return hfrac{hpAdd(hpMul(a.num, b.den), hpMul(b.num, a.den)), hpMul(a.den, b.den)}
}

func hfNeg(a hfrac) hfrac { return hfrac{hpNeg(a.num), a.den} }

func hfMul(a, b hfrac) hfrac { return hfrac{hpMul(a.num, b.num), hpMul(a.den, b.den)} }

func hfDiv(a, b hfrac) (hfrac, error) {
	if len(b.num) == 0 {
		return hfrac{}, errors.New("division by zero")
	}
	return hfrac{hpMul(a.num, b.den), hpMul(a.den, b.num)}, nil
}

// hfReduce cancels the gcd and makes the denominator monic.
func hfReduce(a hfrac) (hfrac, error) {
	if len(a.num) == 0 {
		return hfrac{nil, hpOne()}, nil
	}
	g, err := hpGCD(a.num, a.den)
	if err != nil {
		return hfrac{}, err
	}
	num, err := hpExactDiv(a.num, g)
	if err != nil {
		return hfrac{}, err
	}
	den, err := hpExactDiv(a.den, g)
	if err != nil {
		return hfrac{}, err
	}
	inv, err := den.lc().inv()
	if err != nil {
		return hfrac{}, err
	}
	return hfrac{hpScale(num, inv), hpScale(den, inv)}, nil
}

// hilbertMaxExponent bounds an integer power in the input, so that t^(10^9) is declined instead
// of expanded, and hilbertMaxDegree bounds the degree of every power, so that nested powers
// such as ((t^2+1)^256)^256 are declined too.
const (
	hilbertMaxExponent = 256
	hilbertMaxDegree   = 512
)

// errHilbertNotRational marks an input that is not a rational function of t over K.
var errHilbertNotRational = errors.New("not a rational function")

// hilbertReader turns an expression into an hfrac in the variable t. Every symbol other than t
// is a parameter, except the reserved constants pi and e, which are declined.
type hilbertReader struct {
	t      string
	params map[string]bool
}

func (r *hilbertReader) read(e ast.Expr) (hfrac, error) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return hfConst(hqRat(n.Value)), nil
	case *ast.ComplexLiteral:
		re, okRe := hilbertExactFloat(n.Real)
		im, okIm := hilbertExactFloat(n.Imag)
		if !okRe || !okIm {
			return hfrac{}, fmt.Errorf("%w: write the complex constant %s with integer or fractional parts, as in 3/2*i", errHilbertNotRational, ast.Format(n))
		}
		return hfConst(hqGauss(re, im)), nil
	case *ast.Symbol:
		switch {
		case n.Name == r.t:
			return hfrac{hpX(), hpOne()}, nil
		case isReservedConstantSymbol(n.Name):
			return hfrac{}, fmt.Errorf("%w: the constant %s is not supported (the transform is computed over Q(i) and the parameters)", errHilbertNotRational, n.Name)
		}
		r.params[n.Name] = true
		return hfConst(hqParam(n.Name)), nil
	case *ast.UnaryExpr:
		v, err := r.read(n.Expr)
		if err != nil {
			return hfrac{}, err
		}
		if n.Op == ast.UnaryMinus {
			return hfNeg(v), nil
		}
		return v, nil
	case *ast.BinaryExpr:
		return r.readBinary(n)
	}
	return hfrac{}, fmt.Errorf("%w of %s: %s", errHilbertNotRational, r.t, ast.Format(e))
}

func (r *hilbertReader) readBinary(n *ast.BinaryExpr) (hfrac, error) {
	if n.Op == ast.BinaryPow {
		k, ok := hilbertIntegerExponent(n.Right)
		if !ok {
			return hfrac{}, fmt.Errorf("%w of %s: the exponent in %s is not an integer of size at most %d", errHilbertNotRational, r.t, ast.Format(n), hilbertMaxExponent)
		}
		base, err := r.read(n.Left)
		if err != nil {
			return hfrac{}, err
		}
		if k < 0 {
			if len(base.num) == 0 {
				return hfrac{}, errors.New("division by zero")
			}
			base, k = hfrac{base.den, base.num}, -k
		}
		if max(base.num.deg(), base.den.deg())*k > hilbertMaxDegree {
			return hfrac{}, fmt.Errorf("the power %s has degree above %d in %s, which is not supported", ast.Format(n), hilbertMaxDegree, r.t)
		}
		return hfrac{hpPow(base.num, k), hpPow(base.den, k)}, nil
	}
	left, err := r.read(n.Left)
	if err != nil {
		return hfrac{}, err
	}
	right, err := r.read(n.Right)
	if err != nil {
		return hfrac{}, err
	}
	switch n.Op {
	case ast.BinaryAdd:
		return hfAdd(left, right), nil
	case ast.BinarySub:
		return hfAdd(left, hfNeg(right)), nil
	case ast.BinaryMul:
		return hfMul(left, right), nil
	case ast.BinaryDiv:
		return hfDiv(left, right)
	}
	return hfrac{}, fmt.Errorf("%w of %s: %s", errHilbertNotRational, r.t, ast.Format(n))
}

// hilbertIntegerExponent reads an integer literal, possibly negated, of size at most
// hilbertMaxExponent.
func hilbertIntegerExponent(e ast.Expr) (int, bool) {
	sign := 1
	for {
		u, ok := e.(*ast.UnaryExpr)
		if !ok {
			break
		}
		if u.Op == ast.UnaryMinus {
			sign = -sign
		}
		e = u.Expr
	}
	lit, ok := e.(*ast.NumberLiteral)
	if !ok || !lit.Value.IsInt() || !lit.Value.Num().IsInt64() {
		return 0, false
	}
	v := lit.Value.Num().Int64()
	if v > hilbertMaxExponent {
		return 0, false
	}
	return sign * int(v), true
}

// hilbertExactFloat converts a component of a complex literal. The parser stores it as a binary
// float, so only integers are accepted: a decimal such as 0.1i is not exact.
func hilbertExactFloat(f *big.Float) (*big.Rat, bool) {
	if f == nil {
		return new(big.Rat), true
	}
	if !f.IsInt() {
		return nil, false
	}
	r, _ := f.Rat(nil)
	return r, r != nil
}

// hilbertSortedKeys returns the keys of a set, sorted.
func hilbertSortedKeys(set map[string]bool) []string {
	out := make([]string, 0, len(set))
	for k := range set {
		out = append(out, k)
	}
	sort.Strings(out)
	return out
}
