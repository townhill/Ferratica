package polynomial

// The locally constant units of the exponential power substitution (integrate_hyperbolic_exp_power_substitution.go).
//
// THE ERROR (Ferratica-2j83o). With s = exp(u) the route reads cosh(u)^n as ((s^2+1)/(2 s))^n and writes it
// (s^2+1)^n*s^(-n)/2^n, which the binomial engine integrates. For principal powers the two differ by a unit off the real
// axis (Corless-Jeffrey, The Unwinding Number, SIGSAM Bulletin 1996, Theorem 5 p.31), so the answer for
// F^(c*(a+b*x))*cosh(d+e*x)^n was right on the real line and wrong at x = -1.2-3*i. The certificate has no sample there;
// the final check found it as soon as it could evaluate 2F1 at 256 bits.
//
// MATHEMATICS. Let P = B^p be a power in the integrand with p free of x and not an integer, and M the product that its
// image is split into. DP/P = p*DB/B = DM/M wherever B and the factors of M are off their cuts, so kappa = P/M is LOCALLY
// CONSTANT. The image therefore carries kappa*M with kappa an undetermined constant. If G(s, kappa) is an antiderivative
// of the image, then G(exp(u), P/M) is one of the integrand in its own principal powers (as in
// integrate_power_unit_transport.go, for powers of powers). The factors of M are cancelled against the same powers in G,
// which is exact: B^q*B^r = B^(q+r) for principal powers of one base.

import (
	"fmt"
	"math/big"

	"ferratica/ast"
)

// hepUnit is one power P of the integrand: name stands for P/M in the image, marker for P in the answer until s is
// written back, and merged is M as a function of s.
type hepUnit struct {
	name, marker  string
	power, merged ast.Expr
}

// hepFamily says which of the calls of hyperbolicExpPowerSubstitution an integrand belongs to.
type hepFamily int

const (
	hepOtherExponentials hepFamily = iota // another exponential beside the hyperbolic calls, or no unit
	hepOtherPowers                        // units only, no half-integer power
	hepHalfIntegerPowers                  // units only, a half-integer power among them
)

func (h *hepSub) family() hepFamily {
	if len(h.units) == 0 || len(h.mus) > 0 {
		return hepOtherExponentials
	}
	for _, u := range h.units {
		if power, ok := u.power.(*ast.BinaryExpr); ok {
			if r, ok := ratOfExpr(power.Right); ok && r.Denom().Cmp(big.NewInt(2)) == 0 {
				return hepHalfIntegerPowers
			}
		}
	}
	return hepOtherPowers
}

// unitPower is the image of P = B^p, where image is B as a function of s: name*M when the split changes the principal
// value, image^p itself otherwise.
func (h *hepSub) unitPower(power *ast.BinaryExpr, image ast.Expr) ast.Expr {
	plain := ast.NewPower(image, cloneExprAST(power.Right))
	if r, ok := ratOfExpr(power.Right); ok && r.IsInt() {
		return plain
	}
	for _, u := range h.units {
		if sfbpKey(u.power) == sfbpKey(power) {
			return ast.NewMul(ast.NewVar(u.name), cloneExprAST(u.merged))
		}
	}
	split := newHepProduct(nil)
	split.add(hepNormalize(plain, h.sVar), 1)
	var moving []hepPower
	for _, f := range split.factors {
		if containsVariable(f.base, h.sVar) {
			moving = append(moving, f)
		}
	}
	if len(moving) == 1 && sfbpKey(moving[0].base) == sfbpKey(image) {
		return plain // B^p as it stands
	}
	merged := (&hepProduct{coef: big.NewRat(1, 1), factors: moving}).ast()
	n := len(h.units) + 1
	u := hepUnit{
		name:   freshVariableName(fmt.Sprintf("hepkappa%d", n), power),
		marker: freshVariableName(fmt.Sprintf("heppower%d", n), power),
		power:  cloneExprAST(power), merged: merged,
	}
	h.units = append(h.units, u)
	return ast.NewMul(ast.NewVar(u.name), cloneExprAST(merged))
}

// withUnits puts marker/M for every name in the answer of the image and cancels the factors of M.
func (h *hepSub) withUnits(answer ast.Expr) ast.Expr {
	if len(h.units) == 0 {
		return answer
	}
	for _, u := range h.units {
		answer = substituteSymbolAST(answer, u.name, ast.NewDiv(ast.NewVar(u.marker), cloneExprAST(u.merged)))
	}
	return hepCombineTerms(answer, newEgCtx(h.sVar, answer))
}

// writePowers puts P for every marker, once s is written back.
func (h *hepSub) writePowers(answer ast.Expr) ast.Expr {
	for _, u := range h.units {
		answer = substituteSymbolAST(answer, u.marker, cloneExprAST(u.power))
	}
	return answer
}

// hepCombineTerms collects the powers of equal bases in every product of a sum.
func hepCombineTerms(e ast.Expr, eg *egCtx) ast.Expr {
	if n, ok := e.(*ast.BinaryExpr); ok && (n.Op == ast.BinaryAdd || n.Op == ast.BinarySub) {
		return &ast.BinaryExpr{Op: n.Op, Left: hepCombineTerms(n.Left, eg), Right: hepCombineTerms(n.Right, eg)}
	}
	p := newHepProduct(eg)
	p.add(e, 1)
	return p.ast()
}

// hepPower is base^(sum of exponents).
type hepPower struct {
	base      ast.Expr
	exponents []ast.Expr
}

// hepProduct is a rational number times a product with one entry for each base, in the order of first occurrence. With eg,
// bases and exponents are compared and written in normal form: s + a/((2*i*a)/2) and s + a/(2*(i*a)/2) are one base, and
// a factor with the exponent n - n is dropped.
type hepProduct struct {
	coef    *big.Rat
	factors []hepPower
	at      map[string]int
	eg      *egCtx
}

func newHepProduct(eg *egCtx) *hepProduct {
	return &hepProduct{coef: big.NewRat(1, 1), at: map[string]int{}, eg: eg}
}

// hepMaxFoldedPower bounds the powers of numbers that are multiplied out; a larger one is kept as a power.
const hepMaxFoldedPower = 64

// add multiplies the product by e^k, k an integer: products, quotients, signs and integer powers are read through.
func (p *hepProduct) add(e ast.Expr, k int64) {
	if r, ok := ratOfExpr(e); ok && r.Sign() != 0 && k >= -hepMaxFoldedPower && k <= hepMaxFoldedPower {
		p.coef.Mul(p.coef, ratPowIntSigned(r, int(k)))
		return
	}
	base, exponent := e, ast.Expr(itsNum(1))
	switch n := e.(type) {
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			p.add(itsNum(-1), k)
		}
		p.add(n.Expr, k)
		return
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			p.add(n.Left, k)
			p.add(n.Right, k)
			return
		case ast.BinaryDiv:
			p.add(n.Left, k)
			p.add(n.Right, -k)
			return
		case ast.BinaryPow:
			if r, ok := ratOfExpr(n.Right); ok && r.IsInt() && r.Num().IsInt64() {
				if m := r.Num().Int64(); m > -(1<<20) && m < 1<<20 && k > -(1<<20) && k < 1<<20 {
					p.add(n.Left, k*m)
					return
				}
			}
			base, exponent = n.Left, n.Right
		}
	}
	key := p.key(base)
	i, seen := p.at[key]
	if !seen {
		i = len(p.factors)
		p.at[key] = i
		p.factors = append(p.factors, hepPower{base: base})
	}
	p.factors[i].exponents = append(p.factors[i].exponents, ast.NewMul(itsNum(k), cloneExprAST(exponent)))
}

// key identifies a base.
func (p *hepProduct) key(base ast.Expr) string {
	if p.eg != nil {
		if num, den, ok := p.eg.norm(base); ok {
			return sfbpKey(num) + "|" + sfbpKey(den)
		}
	}
	return sfbpKey(base)
}

// ast writes the product as a quotient.
func (p *hepProduct) ast() ast.Expr {
	var num, den ast.Expr
	times := func(product, f ast.Expr) ast.Expr {
		if product == nil {
			return f
		}
		return ast.NewMul(product, f)
	}
	one := big.NewRat(1, 1)
	if c := new(big.Rat).SetInt(p.coef.Num()); c.Cmp(one) != 0 {
		num = ast.NewNumberLiteral(c)
	}
	if c := new(big.Rat).SetInt(p.coef.Denom()); c.Cmp(one) != 0 {
		den = ast.NewNumberLiteral(c)
	}
	for _, f := range p.factors {
		exponent := p.exponent(f.exponents)
		r, rational := ratOfExpr(exponent)
		switch {
		case !rational:
			num = times(num, ast.NewPower(cloneExprAST(f.base), exponent))
		case r.Sign() == 0:
		case r.Cmp(one) == 0:
			num = times(num, cloneExprAST(f.base))
		case r.Sign() > 0:
			num = times(num, ast.NewPower(cloneExprAST(f.base), exponent))
		case new(big.Rat).Neg(r).Cmp(one) == 0:
			den = times(den, cloneExprAST(f.base))
		default:
			den = times(den, ast.NewPower(cloneExprAST(f.base), ast.NewNumberLiteral(new(big.Rat).Neg(r))))
		}
	}
	if num == nil {
		num = itsNum(1)
	}
	if den == nil {
		return num
	}
	return ast.NewDiv(num, den)
}

// exponent is the sum of the exponents of one base.
func (p *hepProduct) exponent(terms []ast.Expr) ast.Expr {
	sum := big.NewRat(0, 1)
	var symbolic ast.Expr
	for _, t := range terms {
		if r, ok := itsConstantRational(t); ok {
			sum.Add(sum, r)
		} else if symbolic == nil {
			symbolic = t
		} else {
			symbolic = ast.NewAdd(symbolic, t)
		}
	}
	if symbolic == nil {
		return ast.NewNumberLiteral(sum)
	}
	if sum.Sign() != 0 {
		symbolic = ast.NewAdd(symbolic, ast.NewNumberLiteral(sum))
	}
	if p.eg == nil {
		return symbolic
	}
	num, den, ok := p.eg.norm(symbolic)
	if !ok {
		return symbolic
	}
	num, den = p.eg.restore(num), p.eg.restore(den)
	if r, ok := itsConstantRational(ast.NewDiv(cloneExprAST(num), cloneExprAST(den))); ok {
		return ast.NewNumberLiteral(r)
	}
	if r, ok := ratOfExpr(den); ok && r.Cmp(big.NewRat(1, 1)) == 0 {
		return num
	}
	return ast.NewDiv(num, den)
}
