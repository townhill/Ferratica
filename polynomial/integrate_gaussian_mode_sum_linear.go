package polynomial

// Gaussian modes with a linear term (Ferratica-3y4a2): int t^n*E dt, E = exp(A*t^2 + B*t + C), A != 0,
// for B != 0 with n != 0, and for an odd n < 0 with B = 0. See the file comment of integrate_gaussian_mode_sum.go
// for the two recurrences and the I_(-1) cancellation rule.
//
// Every I_n is written as  sum_j p_j*t^j*E + alpha_n*I_0 + beta_n*I_(-1), the p_j, alpha_n, beta_n being Laurent
// polynomials in u = 1/(2A) and B with rational coefficients (gmsPoly, keyed by (power of u, power of B)).

import (
	"math/big"
	"sort"

	"ferratica/ast"
)

// gmsPoly is a sparse Laurent polynomial in u = 1/(2A) and B, keyed by [power of u, power of B].
type gmsPoly map[[2]int]*big.Rat

// plus returns p + r*u^du*B^db*o without changing p or o.
func (p gmsPoly) plus(o gmsPoly, r *big.Rat, du, db int) gmsPoly {
	out := gmsPoly{}
	for k, v := range p {
		out[k] = new(big.Rat).Set(v)
	}
	for k, v := range o {
		key := [2]int{k[0] + du, k[1] + db}
		sum := new(big.Rat).Mul(v, r)
		if have, ok := out[key]; ok {
			sum.Add(sum, have)
		}
		if sum.Sign() == 0 {
			delete(out, key)
		} else {
			out[key] = sum
		}
	}
	return out
}

var gmsOne = gmsPoly{{0, 0}: big.NewRat(1, 1)}

// gmsCombo is sum_j el[j]*t^j*E + i0*I_0 + im1*I_(-1).
type gmsCombo struct {
	el      map[int]gmsPoly
	i0, im1 gmsPoly
}

func (c gmsCombo) plus(o gmsCombo, r *big.Rat, du, db int) gmsCombo {
	out := gmsCombo{el: map[int]gmsPoly{}, i0: c.i0.plus(o.i0, r, du, db), im1: c.im1.plus(o.im1, r, du, db)}
	for j, p := range c.el {
		out.el[j] = p
	}
	for j, p := range o.el {
		out.el[j] = out.el[j].plus(p, r, du, db)
	}
	return out
}

// plusElem adds r*u^du*B^db*t^j*E.
func (c gmsCombo) plusElem(j int, r *big.Rat, du, db int) gmsCombo {
	return c.plus(gmsCombo{el: map[int]gmsPoly{j: gmsOne}}, r, du, db)
}

// gmsLinearReduce is I_n for n != 0 by the two recurrences of the file comment of integrate_gaussian_mode_sum.go.
func gmsLinearReduce(n int) gmsCombo {
	one, minus := big.NewRat(1, 1), big.NewRat(-1, 1)
	I := map[int]gmsCombo{0: {i0: gmsOne}, -1: {im1: gmsOne}}
	for j := 0; j < n; j++ { // I_(j+1) = u*(t^j*E - j*I_(j-1) - B*I_j)
		next := gmsCombo{}.plusElem(j, one, 1, 0)
		if j >= 1 {
			next = next.plus(I[j-1], big.NewRat(int64(-j), 1), 1, 0)
		}
		I[j+1] = next.plus(I[j], minus, 1, 1)
	}
	for j := -1; j > n; j-- { // I_(j-1) = (t^j*E - 2A*I_(j+1) - B*I_j)/j
		inv := big.NewRat(1, int64(j))
		next := gmsCombo{}.plusElem(j, inv, 0, 0)
		next = next.plus(I[j+1], new(big.Rat).Neg(inv), -1, 0)
		I[j-1] = next.plus(I[j], new(big.Rat).Neg(inv), 0, 1)
	}
	return I[n]
}

func gmsRatPow(r *big.Rat, k int) *big.Rat {
	base := new(big.Rat).Set(r)
	if k < 0 {
		base.Inv(base)
		k = -k
	}
	out := big.NewRat(1, 1)
	for ; k > 0; k-- {
		out.Mul(out, base)
	}
	return out
}

// gmsPolyExpr writes p(u = 1/(2A), B) as an expression (nil for the zero polynomial); numeric A, B fold into the
// rational coefficients.
func gmsPolyExpr(p gmsPoly, A, B gtScalar) ast.Expr {
	keys := make([][2]int, 0, len(p))
	for k := range p {
		keys = append(keys, k)
	}
	sort.Slice(keys, func(i, j int) bool {
		if keys[i][0] != keys[j][0] {
			return keys[i][0] < keys[j][0]
		}
		return keys[i][1] < keys[j][1]
	})
	constant := new(big.Rat)
	var rest ast.Expr
	for _, k := range keys {
		coef := new(big.Rat).Set(p[k])
		var factors []ast.Expr
		if up := -k[0]; up != 0 {
			if A.expr == nil {
				coef.Mul(coef, gmsRatPow(new(big.Rat).Mul(big.NewRat(2, 1), A.rat), up))
			} else {
				factors = append(factors, gmsPow(ast.NewMul(sfbpRat(big.NewRat(2, 1)), A.ast()), up))
			}
		}
		if q := k[1]; q != 0 {
			if B.expr == nil {
				coef.Mul(coef, gmsRatPow(B.rat, q))
			} else {
				factors = append(factors, gmsPow(B.ast(), q))
			}
		}
		if len(factors) == 0 {
			constant.Add(constant, coef)
			continue
		}
		term := factors[0]
		for _, f := range factors[1:] {
			term = ast.NewMul(term, f)
		}
		if coef.Cmp(big.NewRat(1, 1)) != 0 {
			term = ast.NewMul(sfbpRat(coef), term)
		}
		if rest == nil {
			rest = term
		} else {
			rest = ast.NewAdd(rest, term)
		}
	}
	switch {
	case rest == nil && constant.Sign() == 0:
		return nil
	case rest == nil:
		return sfbpRat(constant)
	case constant.Sign() == 0:
		return rest
	}
	return ast.NewAdd(sfbpRat(constant), rest)
}

// gmsExponentialOf is exp(A*t^2 + B*t + C) of the mode.
func gmsExponentialOf(m gtMode) ast.Expr {
	arg := ast.Expr(ast.NewMul(m.q[2].ast(), gmsPow(gmsVar(), 2)))
	if !m.q[1].zero() {
		arg = ast.NewAdd(arg, ast.NewMul(m.q[1].ast(), gmsVar()))
	}
	if !m.q[0].zero() {
		arg = ast.NewAdd(arg, m.q[0].ast())
	}
	return ast.NewCall("exp", arg)
}

// gmsLinearGroup collects, for one exponential, the modes with a linear term and their I_0 and I_(-1) multiples.
type gmsLinearGroup struct {
	first    gtMode
	i0, im1  ast.Expr
	elemTerm []ast.Expr
}

func gmsAddTo(sum *ast.Expr, e ast.Expr) {
	if *sum == nil {
		*sum = e
		return
	}
	*sum = ast.NewAdd(*sum, e)
}

// gmsLinear accumulates the modes of gaussianModeSumAnswer that need the linear-term reduction.
type gmsLinear struct {
	groups map[string]*gmsLinearGroup
	order  []string
}

func (l *gmsLinear) add(m gtMode) {
	if l.groups == nil {
		l.groups = map[string]*gmsLinearGroup{}
	}
	key := m.q[0].key() + "|" + m.q[1].key() + "|" + m.q[2].key()
	g, ok := l.groups[key]
	if !ok {
		g = &gmsLinearGroup{first: m}
		l.groups[key] = g
		l.order = append(l.order, key)
	}
	A, B := m.q[2], m.q[1]
	combo := gmsLinearReduce(m.n)
	js := make([]int, 0, len(combo.el))
	for j := range combo.el {
		js = append(js, j)
	}
	sort.Ints(js)
	for _, j := range js {
		pe := gmsPolyExpr(combo.el[j], A, B)
		if pe == nil {
			continue
		}
		body := pe
		if j != 0 {
			body = ast.NewMul(body, gmsPow(gmsVar(), j))
		}
		body = ast.NewMul(body, gmsExponentialOf(m))
		g.elemTerm = append(g.elemTerm, gmsScaled(m, big.NewRat(1, 1), body))
	}
	if pe := gmsPolyExpr(combo.i0, A, B); pe != nil {
		gmsAddTo(&g.i0, gmsScaled(m, big.NewRat(1, 1), pe))
	}
	if pe := gmsPolyExpr(combo.im1, A, B); pe != nil {
		gmsAddTo(&g.im1, gmsScaled(m, big.NewRat(1, 1), pe))
	}
}

// finish appends the elementary terms to terms and the I_0 multiples to gauss. It reports false when, for some
// exponential, the total I_(-1) coefficient is not provably zero (a decline, not a proof of non-elementarity).
func (l *gmsLinear) finish(terms *[]ast.Expr, gauss *gtSum) bool {
	for _, key := range l.order {
		g := l.groups[key]
		if g.im1 != nil && !radicalStringIsZero(formatExpr(g.im1)) {
			return false
		}
		*terms = append(*terms, g.elemTerm...)
		if g.i0 == nil || radicalStringIsZero(formatExpr(g.i0)) {
			continue
		}
		base := g.first
		base.n = 0
		base.c = gtCInt(1, 0)
		base.K = gtScalar{rat: big.NewRat(1, 1), expr: g.i0}
		gauss.add(base)
	}
	return true
}
