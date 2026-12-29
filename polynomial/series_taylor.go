package polynomial

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"strings"

	"ferratica/ast"
)

// Truncated power series by power-series arithmetic, for the command-line 'series'.
//
// SeriesString expands through the differential field of the expression, which rewrites every
// constant such as sin(cos(1)) into the field's generators and takes a minute for
// sin(cos(1+x)) to order 15. Here the expression is evaluated bottom-up on truncated series in
// h = x - point whose coefficients are polynomials (spPoly) in the symbols and in constant
// kernels such as sin(cos(1)):
//
//	+, -, *            termwise and Cauchy product;
//	1/b                the recurrence t_k = -t_0 * sum_{j>=1} u_j t_{k-j}, after shifting out the
//	                   valuation of b;
//	exp, sin/cos, sinh/cosh, log, g^r   the recurrences from E' = g'E, S' = g'C and C' = -g'S,
//	                   L' = g'/g, P' = r g' P/g;
//	any other f        f(g)' = f'(g) g', with f' from the differentiator, when f' does not
//	                   contain f again.
//
// Dividing by a coefficient, and log and powers, need to know that a constant is not zero. A
// coefficient that is the zero polynomial is zero; one whose 256-bit value (symbols at fixed
// generic points) exceeds 1e-20 is not zero, since a polynomial identity that vanished would
// vanish there too. Anything in between is undecided and the engine declines (errSeriesDeclined),
// as it does for an expansion at infinity, a branch point, or a result with negative powers; the
// caller then falls back to SeriesString.

var errSeriesDeclined = errors.New("series: not a regular expansion for the power-series engine")

// errSeriesWiden: the working order was too low to see the leading term of a divisor. The driver
// retries with a higher one, up to its bound.
var errSeriesWiden = errors.New("series: more terms are needed")

const tsUnbounded = 1 << 30

// tsSeries is sum c[k]*h^(val+k), known through h^prec inclusive.
type tsSeries struct {
	val  int
	c    []*spPoly
	prec int
}

type tsEngine struct {
	g        *spGens
	variable string
	point    *spPoly
	work     int // working order: nothing above h^work is computed
	depth    int
	// logarithm is the text of the logarithm of the variable, which bessel_limit.go has among the constants for a limit
	// from one side, and "" elsewhere.
	logarithm string
	// ramification is q for a series in u = (x - point)^(1/q) (series_fractional.go), and 0 elsewhere.
	ramification int
	nearCut      bool // set by series_fractional.go
}

func (t *tsEngine) constant(p *spPoly) *tsSeries {
	if p.isZero() {
		return &tsSeries{prec: tsUnbounded}
	}
	return &tsSeries{c: []*spPoly{p}, prec: tsUnbounded}
}

// at returns the coefficient of h^k (nil for zero).
func (s *tsSeries) at(k int) *spPoly {
	if k < s.val || k-s.val >= len(s.c) {
		return nil
	}
	return s.c[k-s.val]
}

// trim drops leading coefficients that are the zero polynomial, and trailing ones past prec.
func (t *tsEngine) trim(s *tsSeries) *tsSeries {
	// Nothing above h^work is ever computed, so no series but the exact zero is known beyond
	// it. Keeping tsUnbounded on a truncated series (exp of a polynomial, a long product) would
	// hide the truncation from a later division, which then never asks for more terms.
	if s.prec > t.work && (len(s.c) > 0 || s.prec != tsUnbounded) {
		s.prec = t.work
	}
	limit := s.prec
	if limit > t.work {
		limit = t.work
	}
	if n := limit - s.val + 1; n < len(s.c) {
		if n < 0 {
			n = 0
		}
		s.c = s.c[:n]
	}
	for len(s.c) > 0 && (s.c[0] == nil || s.c[0].isZero()) {
		s.c = s.c[1:]
		s.val++
	}
	if len(s.c) == 0 {
		s.val = 0
	}
	return s
}

func (t *tsEngine) reduce(p *spPoly) *spPoly {
	if gi, ok := t.g.index["i"]; ok {
		return p.reduceImaginaryUnit(gi)
	}
	return p
}

func (t *tsEngine) add(a, b *tsSeries, sign int) *tsSeries {
	out := &tsSeries{prec: a.prec}
	if b.prec < out.prec {
		out.prec = b.prec
	}
	lo, hi := a.val, a.val+len(a.c)
	if len(a.c) == 0 || (len(b.c) > 0 && b.val < lo) {
		lo = b.val
	}
	if len(b.c) > 0 && b.val+len(b.c) > hi || len(a.c) == 0 {
		hi = b.val + len(b.c)
	}
	out.val = lo
	for k := lo; k < hi; k++ {
		ca, cb := a.at(k), b.at(k)
		switch {
		case ca == nil && cb == nil:
			out.c = append(out.c, spZero())
		case cb == nil:
			out.c = append(out.c, ca)
		case ca == nil && sign > 0:
			out.c = append(out.c, cb)
		case ca == nil:
			out.c = append(out.c, cb.neg())
		default:
			out.c = append(out.c, ca.add(cb, sign))
		}
	}
	return t.trim(out)
}

func (t *tsEngine) mul(a, b *tsSeries) (*tsSeries, error) {
	out := &tsSeries{val: a.val + b.val, prec: tsUnbounded}
	if len(a.c) == 0 || len(b.c) == 0 {
		// An exact zero annihilates; a truncated zero O(h^(prec+1)) only bounds the precision.
		if (len(a.c) == 0 && a.prec == tsUnbounded) || (len(b.c) == 0 && b.prec == tsUnbounded) {
			return &tsSeries{prec: tsUnbounded}, nil
		}
		// A truncated zero O(h^(p+1)) times a series of valuation v is O(h^(p+v+1)); two
		// truncated zeros O(h^(p+1)), O(h^(q+1)) give O(h^(p+q+2)).
		switch {
		case len(a.c) == 0 && len(b.c) == 0:
			out.prec = a.prec + b.prec + 1
		case len(a.c) == 0:
			out.prec = a.prec + b.val
		default:
			out.prec = b.prec + a.val
		}
		out.val = 0
		return t.trim(out), nil
	}
	if a.prec != tsUnbounded {
		out.prec = a.prec + b.val
	}
	if b.prec != tsUnbounded && b.prec+a.val < out.prec {
		out.prec = b.prec + a.val
	}
	top := out.prec
	if top > t.work {
		top = t.work
	}
	n := top - out.val + 1
	if n > len(a.c)+len(b.c)-1 {
		n = len(a.c) + len(b.c) - 1
	}
	for k := 0; k < n; k++ {
		sum := spZero()
		for i := 0; i <= k && i < len(a.c); i++ {
			if k-i >= len(b.c) {
				continue
			}
			p, err := a.c[i].mul(b.c[k-i])
			if err != nil {
				return nil, err
			}
			sum = sum.add(p, 1)
		}
		out.c = append(out.c, t.reduce(sum))
	}
	return t.trim(out), nil
}

// nonzero certifies that a coefficient is not zero, or declines.
func (t *tsEngine) nonzero(p *spPoly) error {
	p = t.reduce(p)
	if p.isZero() {
		return errSeriesDeclined
	}
	text, _ := p.format(t.g)
	ev, err := NewAnswerEvaluator(text, "")
	if err != nil {
		return errSeriesDeclined
	}
	point := map[string]complex128{}
	for i, name := range t.g.names {
		if isStandaloneIdentifier(name) && name != "e" && name != "pi" && name != "i" {
			point[name] = complex(0.7391+0.1173*float64(i), 0.0311*float64(i+1))
		}
	}
	if t.logarithm != "" {
		point[t.variable] = 0.2937
	}
	v := ev.Eval(point)
	if v.Err != "" {
		return errSeriesDeclined
	}
	re, _ := v.Re.Float64()
	im, _ := v.Im.Float64()
	if size := math.Hypot(re, im); size > 1e-20 && !math.IsInf(size, 0) && !math.IsNaN(size) {
		return nil
	}
	return errSeriesDeclined
}

func (t *tsEngine) inverse(b *tsSeries) (*tsSeries, error) {
	if len(b.c) == 0 {
		if b.prec != tsUnbounded {
			return nil, errSeriesWiden // zero only as far as it was computed
		}
		return nil, errSeriesDeclined
	}
	if err := t.nonzero(b.c[0]); err != nil {
		return nil, err
	}
	t0, err := spReciprocal(t.reduce(b.c[0]), t.g, true)
	if err != nil {
		return nil, errSeriesDeclined
	}
	out := &tsSeries{val: -b.val, prec: tsUnbounded}
	if b.prec != tsUnbounded {
		out.prec = b.prec - 2*b.val
	}
	top := out.prec
	if top > t.work {
		top = t.work
	}
	n := top - out.val + 1
	if n < 1 {
		return nil, errSeriesWiden
	}
	out.c = []*spPoly{t0}
	for k := 1; k < n; k++ {
		sum := spZero()
		for j := 1; j <= k && j < len(b.c); j++ {
			p, err := b.c[j].mul(out.c[k-j])
			if err != nil {
				return nil, err
			}
			sum = sum.add(p, 1)
		}
		p, err := sum.mul(t0)
		if err != nil {
			return nil, err
		}
		out.c = append(out.c, t.reduce(p.neg()))
	}
	return t.trim(out), nil
}

// regular returns the coefficients g_0..g_top of a series without negative powers.
func (t *tsEngine) regular(s *tsSeries) ([]*spPoly, error) {
	if len(s.c) > 0 && s.val < 0 {
		return nil, errSeriesDeclined
	}
	top := s.prec
	if top > t.work {
		top = t.work
	}
	out := make([]*spPoly, top+1)
	for k := range out {
		if c := s.at(k); c != nil {
			out[k] = c
		} else {
			out[k] = spZero()
		}
	}
	return out, nil
}

func (t *tsEngine) kernel(name string, args ...*spPoly) (*spPoly, error) {
	texts := make([]string, len(args))
	for i, a := range args {
		texts[i], _ = t.reduce(a).format(t.g)
	}
	if (name == "log" || name == "ln") && len(texts) == 1 && texts[0] == "e" && t.variable != "e" {
		return spConst(big.NewRat(1, 1)), nil
	}
	gi, err := t.g.intern(name+"("+strings.Join(texts, ", ")+")", false, true)
	if err != nil {
		return nil, err
	}
	return spGen(gi), nil
}

func spScaled(p *spPoly, r *big.Rat) *spPoly {
	q := p.clone()
	if r.Sign() == 0 {
		return spZero()
	}
	q.scaleBy(r)
	return q
}

// linked solves the pair A' = g'*(a1*B), B' = g'*(b1*A) from A_0, B_0: exp is A = B with
// a1 = b1 = 1; (sin, cos) has (1, -1); (sinh, cosh) has (1, 1).
func (t *tsEngine) linked(g []*spPoly, a0, b0 *spPoly, a1, b1 int64, prec int) (*tsSeries, *tsSeries, error) {
	a, b := []*spPoly{a0}, []*spPoly{b0}
	for k := 1; k < len(g); k++ {
		sa, sb := spZero(), spZero()
		for j := 1; j <= k; j++ {
			if g[j].isZero() {
				continue
			}
			w := spScaled(g[j], big.NewRat(int64(j), int64(k)))
			pa, err := w.mul(b[k-j])
			if err != nil {
				return nil, nil, err
			}
			pb, err := w.mul(a[k-j])
			if err != nil {
				return nil, nil, err
			}
			sa, sb = sa.add(pa, int(a1)), sb.add(pb, int(b1))
		}
		a, b = append(a, t.reduce(sa)), append(b, t.reduce(sb))
	}
	return t.trim(&tsSeries{c: a, prec: prec}), t.trim(&tsSeries{c: b, prec: prec}), nil
}

// integrate returns c0 + integral of d, d given by its regular coefficients.
func (t *tsEngine) integrate(c0 *spPoly, d *tsSeries, prec int) (*tsSeries, error) {
	if len(d.c) > 0 && d.val < 0 {
		return nil, errSeriesDeclined
	}
	if d.prec != tsUnbounded && d.prec+1 < prec {
		prec = d.prec + 1
	}
	top := prec
	if top > t.work {
		top = t.work
	}
	out := &tsSeries{c: []*spPoly{c0}, prec: prec}
	for k := 1; k <= top; k++ {
		c := d.at(k - 1)
		if c == nil {
			out.c = append(out.c, spZero())
			continue
		}
		out.c = append(out.c, spScaled(c, big.NewRat(1, int64(k))))
	}
	return t.trim(out), nil
}

func (t *tsEngine) derivative(s *tsSeries) *tsSeries {
	out := &tsSeries{val: s.val - 1, prec: s.prec}
	if s.prec != tsUnbounded {
		out.prec = s.prec - 1
	}
	for k, c := range s.c {
		out.c = append(out.c, spScaled(c, big.NewRat(int64(s.val+k), 1)))
	}
	return t.trim(out)
}

// eval expands an expression; env binds symbols to series (the variable, and the placeholder of
// the generic chain rule).
func (t *tsEngine) eval(e ast.Expr, env map[string]*tsSeries) (*tsSeries, error) {
	free := true
	for name := range env {
		if containsVariable(e, name) {
			free = false
		}
	}
	if free {
		p, err := spFromAST(e, t.g, true)
		if err != nil {
			return nil, errSeriesDeclined
		}
		return t.constant(t.reduce(p)), nil
	}
	switch n := e.(type) {
	case *ast.Symbol:
		return env[n.Name], nil
	case *ast.UnaryExpr:
		inner, err := t.eval(n.Expr, env)
		if err != nil {
			return nil, err
		}
		if n.Op == ast.UnaryMinus {
			return t.add(&tsSeries{prec: tsUnbounded}, inner, -1), nil
		}
		return inner, nil
	case *ast.BinaryExpr:
		return t.evalBinary(n, env)
	case *ast.CallExpr:
		return t.evalCall(n, env)
	}
	return nil, errSeriesDeclined
}

func (t *tsEngine) evalBinary(n *ast.BinaryExpr, env map[string]*tsSeries) (*tsSeries, error) {
	if n.Op == ast.BinaryPow {
		return t.evalPower(n, env)
	}
	l, err := t.eval(n.Left, env)
	if err != nil {
		return nil, err
	}
	r, err := t.eval(n.Right, env)
	if err != nil {
		return nil, err
	}
	switch n.Op {
	case ast.BinaryAdd:
		return t.add(l, r, 1), nil
	case ast.BinarySub:
		return t.add(l, r, -1), nil
	case ast.BinaryMul:
		return t.mul(l, r)
	case ast.BinaryDiv:
		inv, err := t.inverse(r)
		if err != nil {
			return nil, err
		}
		return t.mul(l, inv)
	}
	return nil, errSeriesDeclined
}

func (t *tsEngine) evalPower(n *ast.BinaryExpr, env map[string]*tsSeries) (*tsSeries, error) {
	if exp, ok := spSmallInteger(n.Right); ok {
		base, err := t.eval(n.Left, env)
		if err != nil {
			return nil, err
		}
		if exp < 0 {
			if base, err = t.inverse(base); err != nil {
				return nil, err
			}
			exp = -exp
		}
		out := t.constant(spConst(big.NewRat(1, 1)))
		for ; exp > 0; exp >>= 1 {
			if exp&1 == 1 {
				if out, err = t.mul(out, base); err != nil {
					return nil, err
				}
			}
			if exp > 1 {
				if base, err = t.mul(base, base); err != nil {
					return nil, err
				}
			}
		}
		return out, nil
	}
	exponentFree := true
	for name := range env {
		if containsVariable(n.Right, name) {
			exponentFree = false
		}
	}
	if !exponentFree {
		// u^v = exp(v*log(u)), and e^v = exp(v).
		if base, ok := n.Left.(*ast.Symbol); ok && base.Name == "e" && env["e"] == nil {
			return t.eval(ast.NewCall("exp", n.Right), env)
		}
		return t.eval(ast.NewCall("exp", ast.NewMul(n.Right, ast.NewCall("log", n.Left))), env)
	}
	r, err := spFromAST(n.Right, t.g, true)
	if err != nil {
		return nil, errSeriesDeclined
	}
	base, err := t.eval(n.Left, env)
	if err != nil {
		return nil, err
	}
	if t.logarithmIn(base) {
		return nil, errSeriesDeclined
	}
	if t.ramification > 0 {
		if value, rational := rationalConstant(n.Right); rational {
			return t.rationalPower(base, value)
		}
	}
	return t.powerOfUnit(base, r)
}

// powerOfUnit is base^r for a series with a constant term that is not 0.
func (t *tsEngine) powerOfUnit(base *tsSeries, r *spPoly) (*tsSeries, error) {
	g, err := t.regular(base)
	if err != nil {
		return nil, err
	}
	if err := t.nonzero(g[0]); err != nil {
		return nil, err // a zero or a branch point of the base
	}
	// P' = r * (g'/g) * P, P_0 = g_0^r.
	q, err := t.logDerivative(base)
	if err != nil {
		return nil, err
	}
	var p0 *spPoly
	if t.ramification > 0 && len(r.terms) == 1 && r.terms[""] != nil {
		if p0, _, err = t.powerOfNumber(t.reduce(g[0]), new(big.Rat).SetFrac(r.terms[""], r.den)); err != nil {
			return nil, err
		}
	}
	if p0 != nil {
		// a number: the other series write 4^(1/2)
	} else if one := spConst(big.NewRat(1, 1)); spEqual(t.reduce(g[0]), one) {
		p0 = one
	} else {
		baseText, _ := t.reduce(g[0]).format(t.g)
		expText, _ := t.reduce(r).format(t.g)
		gi, err := t.g.intern(spParen(baseText)+"^"+spParen(expText), false, false)
		if err != nil {
			return nil, err
		}
		p0 = spGen(gi)
	}
	p := []*spPoly{p0}
	for k := 1; k < len(g); k++ {
		sum := spZero()
		for j := 0; j < k; j++ {
			c := q.at(j)
			if c == nil {
				continue
			}
			term, err := c.mul(p[k-1-j])
			if err != nil {
				return nil, err
			}
			sum = sum.add(term, 1)
		}
		term, err := sum.mul(r)
		if err != nil {
			return nil, err
		}
		p = append(p, t.reduce(spScaled(term, big.NewRat(1, int64(k)))))
	}
	return t.trim(&tsSeries{c: p, prec: base.prec}), nil
}

// logDerivative returns g'/g for a series with a certified nonzero constant term.
func (t *tsEngine) logDerivative(s *tsSeries) (*tsSeries, error) {
	inv, err := t.inverse(s)
	if err != nil {
		return nil, err
	}
	return t.mul(t.derivative(s), inv)
}

func (t *tsEngine) evalCall(n *ast.CallExpr, env map[string]*tsSeries) (*tsSeries, error) {
	if call, kind := besselCall(n); call != nil {
		return t.bessel(call, kind, env)
	}
	if len(n.Args) != 1 {
		return nil, errSeriesDeclined
	}
	u := n.Args[0]
	call := func(name string) ast.Expr { return ast.NewCall(name, u) }
	one := ast.NewNumberLiteral(big.NewRat(1, 1))
	switch n.Callee.Name {
	case "tan":
		return t.eval(ast.NewDiv(call("sin"), call("cos")), env)
	case "cot":
		return t.eval(ast.NewDiv(call("cos"), call("sin")), env)
	case "sec":
		return t.eval(ast.NewDiv(one, call("cos")), env)
	case "csc":
		return t.eval(ast.NewDiv(one, call("sin")), env)
	case "tanh":
		return t.eval(ast.NewDiv(call("sinh"), call("cosh")), env)
	case "coth":
		return t.eval(ast.NewDiv(call("cosh"), call("sinh")), env)
	case "sech":
		return t.eval(ast.NewDiv(one, call("cosh")), env)
	case "csch":
		return t.eval(ast.NewDiv(one, call("sinh")), env)
	case "sqrt":
		return t.eval(ast.NewPower(u, ast.NewNumberLiteral(big.NewRat(1, 2))), env)
	case "cbrt":
		if t.ramification > 0 {
			return t.eval(ast.NewPower(u, ast.NewNumberLiteral(big.NewRat(1, 3))), env)
		}
	}
	arg, err := t.eval(u, env)
	if err != nil {
		return nil, err
	}
	if t.logarithm != "" {
		if t.logarithmIn(arg) {
			return nil, errSeriesDeclined
		}
		if (n.Callee.Name == "log" || n.Callee.Name == "ln") && (len(arg.c) == 0 || arg.val != 0) {
			return t.logarithmOf(arg)
		}
	}
	g, err := t.regular(arg)
	if err != nil {
		return nil, err
	}
	g0 := t.reduce(g[0])
	unit := spConst(big.NewRat(1, 1))
	// value returns f(g_0): the exact value at 0 where there is one, the constant kernel otherwise.
	value := func(name string, atZero *spPoly) (*spPoly, error) {
		if g0.isZero() && atZero != nil {
			return atZero, nil
		}
		return t.kernel(name, g0)
	}
	switch name := n.Callee.Name; name {
	case "exp":
		e0, err := value("exp", unit)
		if err != nil {
			return nil, err
		}
		a, _, err := t.linked(g, e0, e0, 1, 1, arg.prec)
		return a, err
	case "sin", "cos", "sinh", "cosh":
		odd, even, sign := "sin", "cos", int64(-1)
		if name == "sinh" || name == "cosh" {
			odd, even, sign = "sinh", "cosh", 1
		}
		s0, err := value(odd, spZero())
		if err != nil {
			return nil, err
		}
		c0, err := value(even, unit)
		if err != nil {
			return nil, err
		}
		a, b, err := t.linked(g, s0, c0, 1, sign, arg.prec)
		if name == even {
			return b, err
		}
		return a, err
	case "log", "ln":
		if err := t.nonzero(g0); err != nil {
			return nil, err
		}
		if t.ramification > 0 && !t.principalPower(arg, big.NewRat(1, 2)) { // on the cut, and not known to be real
			return nil, errSeriesDeclined
		}
		q, err := t.logDerivative(arg)
		if err != nil {
			return nil, err
		}
		l0 := spZero()
		if !spEqual(g0, unit) {
			if l0, err = t.kernel("log", g0); err != nil {
				return nil, err
			}
		}
		return t.integrate(l0, q, arg.prec)
	}
	if t.ramification > 0 && !t.awayFromCut(n.Callee.Name, g0) {
		t.nearCut = true
	}
	// f(g)' = f'(g) * g', with f' taken from the differentiator on a placeholder.
	if t.depth++; t.depth > 12 {
		return nil, errSeriesDeclined
	}
	defer func() { t.depth-- }()
	placeholder := fmt.Sprintf("seriesArgument%d", t.depth)
	d, err := differentiateStandaloneRealAST(ast.NewCall(n.Callee.Name, ast.NewVariable(placeholder)), placeholder)
	if err != nil {
		return nil, errSeriesDeclined
	}
	selfReferential := false
	mapExprAST(d, func(x ast.Expr) ast.Expr {
		if c, ok := x.(*ast.CallExpr); ok && c.Callee.Name == n.Callee.Name {
			selfReferential = true
		}
		return x
	})
	if selfReferential {
		return nil, errSeriesDeclined
	}
	fPrime, err := t.eval(rewriteNeutralElements(d), map[string]*tsSeries{placeholder: arg})
	if err != nil {
		return nil, err
	}
	integrand, err := t.mul(fPrime, t.derivative(arg))
	if err != nil {
		return nil, err
	}
	f0, err := t.kernel(n.Callee.Name, g0)
	if err != nil {
		return nil, err
	}
	if len(g0.terms) == 0 || (len(g0.terms) == 1 && g0.terms[""] != nil) {
		// A rational argument: use the exact value when the simplifier knows one (arctan(0) = 0).
		g0Text, _ := g0.format(t.g)
		if simp, err := SimplifyString(n.Callee.Name+"("+g0Text+")", "x"); err == nil {
			if r, ok := new(big.Rat).SetString(strings.TrimSpace(simp)); ok {
				f0 = spConst(r)
			}
		}
		if t.ramification > 0 {
			call, err := parseStandaloneExpr(n.Callee.Name + "(" + g0Text + ")")
			if err == nil {
				if exact, ok := exactInverseTrigValue(call); ok { // asin(1) = pi/2
					if value, err := spFromAST(exact, t.g, true); err == nil {
						f0 = value
					}
				}
			}
		}
	}
	return t.integrate(f0, integrand, arg.prec)
}

// SeriesExprString returns the series of expr about variable = point through
// (variable - point)^order, without an order term. A regular expansion is computed by
// power-series arithmetic; everything else (poles, an expansion at infinity, a coefficient whose
// vanishing is undecided) goes to SeriesString, and at a branch point of roots to fractionalSeries.
//
// Of a function by cases it is the series of the case that applies around the point.
func SeriesExprString(expr, variable, pointExpr, orderExpr string) (string, error) {
	text, _, err := SeriesFractionalString(expr, variable, pointExpr, orderExpr)
	return text, err
}

// SeriesFractionalString is SeriesExprString with the q of the exponents n/q, which is 1 when all are integers.
func SeriesFractionalString(expr, variable, pointExpr, orderExpr string) (text string, ramification int, err error) {
	if e, ok := readCases(expr); ok {
		return seriesByCases(e, variable, pointExpr, orderExpr)
	}
	out, err := seriesExprString(expr, variable, pointExpr, orderExpr)
	if err != nil {
		if parsed, parseErr := parseStandaloneExpr(expr); parseErr == nil {
			if e, ok := stepsAsCases(parsed, "abs", "sign", "max", "min", "heaviside"); ok {
				if byCases, q, casesErr := seriesByCases(e, variable, pointExpr, orderExpr); casesErr == nil {
					return byCases, q, nil
				}
			}
		}
		if text, q, fractionalErr := fractionalSeries(expr, variable, pointExpr, orderExpr); fractionalErr == nil {
			return text, q, nil
		}
	}
	return out, 1, err
}

func seriesExprString(expr, variable, pointExpr, orderExpr string) (string, error) {
	out, err := seriesPowerEngineString(expr, variable, pointExpr, orderExpr)
	if errors.Is(err, errSeriesDeclined) {
		if parsed, parseErr := parseStandaloneExpr(expr); parseErr == nil && containsBesselCall(parsed) {
			return "", errBesselSeries
		}
		return SeriesString(expr, variable, pointExpr, orderExpr)
	}
	return out, err
}

func seriesPowerEngineString(expr, variable, pointExpr, orderExpr string) (string, error) {
	order, err := parseNonNegativeIntExpr(orderExpr, "series order")
	if err != nil {
		return "", err
	}
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	pointAST, err := parseStandaloneExpr(pointExpr)
	if err != nil || containsVariable(pointAST, variable) {
		return "", errSeriesDeclined
	}
	for _, inf := range []string{"oo", "inf", "infinity", "Infinity"} {
		if containsVariable(pointAST, inf) {
			return "", errSeriesDeclined
		}
	}
	for extra := 0; extra <= 3*order+8; {
		t := &tsEngine{g: newSpGens(), variable: variable, work: order + extra}
		point, err := spFromAST(pointAST, t.g, true)
		if err != nil {
			return "", errSeriesDeclined
		}
		t.point = t.reduce(point)
		x := &tsSeries{c: []*spPoly{t.point, spConst(big.NewRat(1, 1))}, prec: tsUnbounded}
		s, err := t.eval(parsed, map[string]*tsSeries{variable: t.trim(x)})
		if errors.Is(err, errSeriesWiden) {
			extra += order + 2
			continue
		}
		if err != nil {
			return "", err
		}
		if len(s.c) > 0 && s.val < 0 && !containsBesselCall(parsed) { // SeriesString has the Laurent series of the others
			return "", errSeriesDeclined
		}
		if s.prec < order {
			extra += order - s.prec // precision lost to cancelled valuations: widen and redo
			continue
		}
		return t.format(s, order), nil
	}
	return "", errSeriesDeclined
}

func (t *tsEngine) format(s *tsSeries, order int) string {
	h := t.variable
	if !t.point.isZero() {
		text, _ := t.point.format(t.g)
		if strings.HasPrefix(text, "-") && len(t.point.terms) == 1 {
			h = "(" + t.variable + " + " + text[1:] + ")"
		} else {
			h = "(" + t.variable + " - " + spParen(text) + ")"
		}
	}
	var b strings.Builder
	for k := min(0, s.val); k <= order; k++ {
		c := s.at(k)
		if c == nil || c.isZero() {
			continue
		}
		c = t.reduce(c)
		text, terms := c.format(t.g)
		if terms == 0 {
			continue
		}
		power := ""
		exponent := big.NewRat(int64(k), int64(max(t.ramification, 1)))
		if t.ramification > 1 {
			if exponent.IsInt() {
				power = seriesPower(h, exponent.Num().Int64())
			} else {
				power = fmt.Sprintf("%s^(%s)", h, exponent.RatString())
			}
		}
		switch {
		case t.ramification > 1:
		case k == 1:
			power = h
		case k > 1:
			power = fmt.Sprintf("%s^%d", h, k)
		case k == -1:
			power = h
		case k < -1:
			power = fmt.Sprintf("%s^%d", h, -k)
		}
		negative := false
		if terms == 1 {
			if strings.HasPrefix(text, "-") {
				negative, text = true, text[1:]
			}
		} else if power != "" {
			text = "(" + text + ")"
		}
		switch {
		case b.Len() == 0 && negative:
			b.WriteString("-")
		case b.Len() > 0 && negative:
			b.WriteString(" - ")
		case b.Len() > 0:
			b.WriteString(" + ")
		}
		switch {
		case power == "":
			b.WriteString(text)
		case k < 0 && exponent.IsInt():
			b.WriteString(text + "/" + power)
		case text == "1":
			b.WriteString(power)
		default:
			b.WriteString(text + "*" + power)
		}
	}
	if b.Len() == 0 {
		return "0"
	}
	return b.String()
}

// seriesPower writes h^abs(n), and nothing for n = 0.
func seriesPower(h string, n int64) string {
	switch n = absInt64(n); n {
	case 0:
		return ""
	case 1:
		return h
	}
	return fmt.Sprintf("%s^%d", h, n)
}
