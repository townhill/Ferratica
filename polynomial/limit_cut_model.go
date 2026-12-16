package polynomial

// The Q(i)[t] model behind the cut analysis of the finite-point limit engine
// (limit_cut_classify.go, limit_cut_root_real_point.go; Ferratica-rzjxy, -skroc).
//
// An expression built from numbers, i, a formal real parameter per free symbol, + - * / and integer
// powers is read as R(p + t) = N(t)/D(t) with N, D polynomials in the shift t = x - p whose
// coefficients are Gaussian numbers over Q[parameters] (cutC over cutQ). R is kept as an unreduced
// quotient, so no division of coefficients is ever needed. For REAL t the quotient is
// N*conj(D)/|D|^2, which separates the real and the imaginary part exactly: Im R = Im(N*conj(D))
// /|D|^2 with |D|^2 > 0 on a punctured neighbourhood of t = 0.
//
// Parameters stand for real numbers (project semantics), so a decision about a parameter
// polynomial is made only when it holds for EVERY real value (cutQSignOf), never at a sample.

import (
	"ferratica/ast"
	"math/big"
	"sort"
	"strconv"
	"strings"
)

const (
	// cutMaxDegree bounds the degree in t of any intermediate polynomial; a larger model is not
	// built and the radicand is classified by the constant fallback.
	cutMaxDegree = 96
	// cutMaxTerms bounds the number of parameter monomials in one coefficient.
	cutMaxTerms = 512
	// cutMaxPower bounds an integer exponent of the model.
	cutMaxPower = 24
)

// cutQTerm is one monomial of a cutQ: a rational coefficient and the exponents of the formal
// real parameters.
type cutQTerm struct {
	coef *big.Rat
	exps map[string]int
}

// cutQ is a polynomial over Q in formal real parameters. The key is the canonical monomial
// ("" is the constant 1).
type cutQ map[string]cutQTerm

func cutQMonoKey(exps map[string]int) string {
	names := make([]string, 0, len(exps))
	for name, e := range exps {
		if e > 0 {
			names = append(names, name)
		}
	}
	sort.Strings(names)
	var b strings.Builder
	for i, name := range names {
		if i > 0 {
			b.WriteByte('*')
		}
		b.WriteString(name)
		b.WriteByte('^')
		b.WriteString(strconv.Itoa(exps[name]))
	}
	return b.String()
}

func cutQConst(r *big.Rat) cutQ {
	if r == nil || r.Sign() == 0 {
		return cutQ{}
	}
	return cutQ{"": {coef: new(big.Rat).Set(r), exps: map[string]int{}}}
}

func cutQVar(name string) cutQ {
	exps := map[string]int{name: 1}
	return cutQ{cutQMonoKey(exps): {coef: big.NewRat(1, 1), exps: exps}}
}

func (a cutQ) add(b cutQ) cutQ {
	out := make(cutQ, len(a)+len(b))
	for k, t := range a {
		out[k] = t
	}
	for k, t := range b {
		o, ok := out[k]
		if !ok {
			out[k] = t
			continue
		}
		sum := new(big.Rat).Add(o.coef, t.coef)
		if sum.Sign() == 0 {
			delete(out, k)
			continue
		}
		out[k] = cutQTerm{coef: sum, exps: o.exps}
	}
	return out
}

func (a cutQ) neg() cutQ {
	out := make(cutQ, len(a))
	for k, t := range a {
		out[k] = cutQTerm{coef: new(big.Rat).Neg(t.coef), exps: t.exps}
	}
	return out
}

func (a cutQ) mul(b cutQ) cutQ {
	out := cutQ{}
	for _, ta := range a {
		for _, tb := range b {
			exps := make(map[string]int, len(ta.exps)+len(tb.exps))
			for n, e := range ta.exps {
				exps[n] += e
			}
			for n, e := range tb.exps {
				exps[n] += e
			}
			key := cutQMonoKey(exps)
			coef := new(big.Rat).Mul(ta.coef, tb.coef)
			if o, ok := out[key]; ok {
				coef.Add(coef, o.coef)
			}
			if coef.Sign() == 0 {
				delete(out, key)
				continue
			}
			out[key] = cutQTerm{coef: coef, exps: exps}
		}
	}
	return out
}

// constant is the value of a when it involves no parameter.
func (a cutQ) constant() (*big.Rat, bool) {
	switch len(a) {
	case 0:
		return new(big.Rat), true
	case 1:
		if t, ok := a[""]; ok {
			return t.coef, true
		}
	}
	return nil, false
}

// cutC is a Gaussian number with coefficients in cutQ: re + im*i.
type cutC struct{ re, im cutQ }

func cutCReal(q cutQ) cutC { return cutC{re: q, im: cutQ{}} }

func (a cutC) add(b cutC) cutC { return cutC{re: a.re.add(b.re), im: a.im.add(b.im)} }
func (a cutC) neg() cutC       { return cutC{re: a.re.neg(), im: a.im.neg()} }
func (a cutC) conj() cutC      { return cutC{re: a.re, im: a.im.neg()} }
func (a cutC) isZero() bool    { return len(a.re) == 0 && len(a.im) == 0 }
func (a cutC) mul(b cutC) cutC {
	return cutC{
		re: a.re.mul(b.re).add(a.im.mul(b.im).neg()),
		im: a.re.mul(b.im).add(a.im.mul(b.re)),
	}
}

func (a cutC) terms() int { return len(a.re) + len(a.im) }

// cutP is a polynomial in the shift t with cutC coefficients, index = power of t, no trailing zero.
type cutP []cutC

func cutPTrim(p cutP) cutP {
	for len(p) > 0 && p[len(p)-1].isZero() {
		p = p[:len(p)-1]
	}
	return p
}

func cutPConst(c cutC) cutP { return cutPTrim(cutP{c}) }

func cutPAdd(a, b cutP) cutP {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make(cutP, n)
	for i := range out {
		x, y := cutC{re: cutQ{}, im: cutQ{}}, cutC{re: cutQ{}, im: cutQ{}}
		if i < len(a) {
			x = a[i]
		}
		if i < len(b) {
			y = b[i]
		}
		out[i] = x.add(y)
	}
	return cutPTrim(out)
}

func cutPNeg(a cutP) cutP {
	out := make(cutP, len(a))
	for i, c := range a {
		out[i] = c.neg()
	}
	return out
}

func cutPConj(a cutP) cutP {
	out := make(cutP, len(a))
	for i, c := range a {
		out[i] = c.conj()
	}
	return out
}

func cutPMul(a, b cutP) cutP {
	if len(a) == 0 || len(b) == 0 {
		return cutP{}
	}
	out := make(cutP, len(a)+len(b)-1)
	for i := range out {
		out[i] = cutC{re: cutQ{}, im: cutQ{}}
	}
	for i, x := range a {
		for j, y := range b {
			out[i+j] = out[i+j].add(x.mul(y))
		}
	}
	return cutPTrim(out)
}

// lowest is the lowest power of t with a nonzero coefficient.
func (a cutP) lowest() (int, cutC, bool) {
	for i, c := range a {
		if !c.isZero() {
			return i, c, true
		}
	}
	return 0, cutC{}, false
}

func (a cutP) tooBig() bool {
	if len(a) > cutMaxDegree {
		return true
	}
	for _, c := range a {
		if c.terms() > cutMaxTerms {
			return true
		}
	}
	return false
}

// cutRat is N/D with N, D in Q(i)[t] (not reduced).
type cutRat struct{ n, d cutP }

// cutConv converts an AST into a cutRat in the shift t = variable - shift.
type cutConv struct {
	variable string
	shift    cutC
	failed   bool
}

func (c *cutConv) fail() cutRat {
	c.failed = true
	return cutRat{}
}

func (c *cutConv) constRat(g cutC) cutRat {
	return cutRat{n: cutPConst(g), d: cutPConst(cutCReal(cutQConst(big.NewRat(1, 1))))}
}

func (c *cutConv) check(r cutRat) cutRat {
	if r.n.tooBig() || r.d.tooBig() {
		return c.fail()
	}
	return r
}

func (c *cutConv) conv(e ast.Expr) cutRat {
	if c.failed {
		return cutRat{}
	}
	one := cutCReal(cutQConst(big.NewRat(1, 1)))
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return c.fail()
		}
		return c.constRat(cutCReal(cutQConst(n.Value)))
	case *ast.ComplexLiteral:
		if n == nil || n.Real == nil || n.Imag == nil || n.Real.IsInf() || n.Imag.IsInf() {
			return c.fail()
		}
		re, _ := n.Real.Rat(nil)
		im, _ := n.Imag.Rat(nil)
		if re == nil || im == nil {
			return c.fail()
		}
		return c.constRat(cutC{re: cutQConst(re), im: cutQConst(im)})
	case *ast.Symbol:
		if n == nil {
			return c.fail()
		}
		switch {
		case c.variable != "" && n.Name == c.variable:
			// x = p + t
			return cutRat{n: cutPAdd(cutPConst(c.shift), cutPConst(one).shiftUp()), d: cutPConst(one)}
		case isImaginaryUnitSymbolName(n.Name):
			return c.constRat(cutC{re: cutQ{}, im: cutQConst(big.NewRat(1, 1))})
		}
		return c.constRat(cutCReal(cutQVar(n.Name)))
	case *ast.UnaryExpr:
		if n == nil {
			return c.fail()
		}
		inner := c.conv(n.Expr)
		switch n.Op {
		case ast.UnaryPlus:
			return inner
		case ast.UnaryMinus:
			return cutRat{n: cutPNeg(inner.n), d: inner.d}
		}
		return c.fail()
	case *ast.BinaryExpr:
		if n == nil {
			return c.fail()
		}
		return c.convBinary(n)
	}
	return c.fail()
}

// shiftUp multiplies the polynomial by t.
func (a cutP) shiftUp() cutP {
	if len(a) == 0 {
		return a
	}
	out := make(cutP, len(a)+1)
	out[0] = cutC{re: cutQ{}, im: cutQ{}}
	copy(out[1:], a)
	return out
}

func (c *cutConv) convBinary(n *ast.BinaryExpr) cutRat {
	if n.Op == ast.BinaryPow {
		k, ok := evalNumericRationalConstant(n.Right)
		if !ok || k == nil || !k.IsInt() || !k.Num().IsInt64() {
			return c.fail()
		}
		kk := k.Num().Int64()
		if kk > cutMaxPower || kk < -cutMaxPower {
			return c.fail()
		}
		base := c.conv(n.Left)
		if c.failed {
			return cutRat{}
		}
		if kk < 0 {
			base = cutRat{n: base.d, d: base.n}
			kk = -kk
			if len(base.d) == 0 {
				return c.fail()
			}
		}
		out := cutRat{n: cutPConst(cutCReal(cutQConst(big.NewRat(1, 1)))), d: cutPConst(cutCReal(cutQConst(big.NewRat(1, 1))))}
		for i := int64(0); i < kk; i++ {
			out = cutRat{n: cutPMul(out.n, base.n), d: cutPMul(out.d, base.d)}
			if out.n.tooBig() || out.d.tooBig() {
				return c.fail()
			}
		}
		return out
	}
	left := c.conv(n.Left)
	right := c.conv(n.Right)
	if c.failed {
		return cutRat{}
	}
	switch n.Op {
	case ast.BinaryAdd:
		return c.check(cutRat{n: cutPAdd(cutPMul(left.n, right.d), cutPMul(right.n, left.d)), d: cutPMul(left.d, right.d)})
	case ast.BinarySub:
		return c.check(cutRat{n: cutPAdd(cutPMul(left.n, right.d), cutPNeg(cutPMul(right.n, left.d))), d: cutPMul(left.d, right.d)})
	case ast.BinaryMul:
		return c.check(cutRat{n: cutPMul(left.n, right.n), d: cutPMul(left.d, right.d)})
	case ast.BinaryDiv:
		if len(right.n) == 0 {
			return c.fail()
		}
		return c.check(cutRat{n: cutPMul(left.n, right.d), d: cutPMul(left.d, right.n)})
	}
	return c.fail()
}

// cutPointGaussian is the constant value of the limit point as a cutC: a Gaussian rational, or an
// expression in formal real parameters (a symbolic real point k, pi), whose denominator is a nonzero
// Gaussian rational. A real point has an empty imaginary part.
func cutPointGaussian(point ast.Expr) (cutC, bool) {
	conv := &cutConv{}
	r := conv.conv(point)
	if conv.failed || len(r.d) != 1 || len(r.n) > 1 {
		return cutC{}, false
	}
	dRe, okRe := r.d[0].re.constant()
	dIm, okIm := r.d[0].im.constant()
	if !okRe || !okIm || (dRe.Sign() == 0 && dIm.Sign() == 0) {
		return cutC{}, false
	}
	if len(r.n) == 0 {
		return cutC{re: cutQ{}, im: cutQ{}}, true
	}
	// n/d = n*conj(d)/|d|^2
	norm := new(big.Rat).Add(new(big.Rat).Mul(dRe, dRe), new(big.Rat).Mul(dIm, dIm))
	inv := cutQConst(new(big.Rat).Inv(norm))
	scaled := r.n[0].mul(cutC{re: cutQConst(dRe), im: cutQConst(new(big.Rat).Neg(dIm))})
	return cutC{re: scaled.re.mul(inv), im: scaled.im.mul(inv)}, true
}

// cutQSignOf proves the sign of a polynomial in real parameters, soundly and only in the simple
// case: every monomial has even exponents (so it is >= 0 for real parameters) and all coefficients
// share one sign. strict is true when a constant term is present, which makes the polynomial
// nonzero for every real value of the parameters. The zero polynomial is (0, false, true). Anything
// else is not proved (ok false): a - 1, a^2 - 1 and a*b + 1 change sign.
func cutQSignOf(q cutQ) (sign int, strict, ok bool) {
	if len(q) == 0 {
		return 0, false, true
	}
	for key, t := range q {
		for _, e := range t.exps {
			if e%2 != 0 {
				return 0, false, false
			}
		}
		s := t.coef.Sign()
		if sign == 0 {
			sign = s
		} else if s != sign {
			return 0, false, false
		}
		if key == "" {
			strict = true
		}
	}
	return sign, strict, true
}

// leads are the lowest-order terms of N and D: R(p) = nLead/dLead when the valuations are equal.
// found is false when N or D is identically zero.
func (r cutRat) leads() (vN int, nLead cutC, vD int, dLead cutC, found bool) {
	vN, nLead, okN := r.n.lowest()
	vD, dLead, okD := r.d.lowest()
	return vN, nLead, vD, dLead, okN && okD
}

// limitModelValueNonzero proves, for a constant expression in formal real parameters, that its
// value is nonzero for every real value of the parameters: its real or its imaginary part is a
// polynomial of proved strict sign (cutQSignOf).
func limitModelValueNonzero(e ast.Expr) bool {
	conv := &cutConv{}
	r := conv.conv(e)
	if conv.failed || len(r.n) != 1 || len(r.d) != 1 {
		return false
	}
	prod := r.n[0].mul(r.d[0].conj())
	for _, part := range []cutQ{prod.re, prod.im} {
		if sign, strict, ok := cutQSignOf(part); ok && strict && sign != 0 {
			return true
		}
	}
	return false
}
