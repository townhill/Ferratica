package polynomial

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"sort"
	"strings"

	"ferratica/ast"
)

// Display of the inverse Z-transform (z_transform_inverse.go). The verified result is a sum of
// Kronecker deltas and, for each factor q of the denominator, sum over q(rho) = 0 of P(n, rho) rho^n.
// It prints as:
//   - deg q = 1, root a: P(n) * a^n;
//   - deg q = 2: c^n (A(n) cos(w n) + B(n) sin(w n)) (or cosh and sinh) when an exact angle w is
//     at hand, otherwise in the two roots (-p +- sqrt(disc))/2;
//   - deg q >= 3: Σ_{r: q(r) = 0} P(n, r)*r^n, the integrator's root-sum notation.
// Every formula below is an identity, not an approximation; the angle forms are a choice of
// spelling for the same two roots.

// ztiZeroTolerance is the size, relative to the scale of its rounding error, below which a value
// of a denominator, evaluated at the actual constants, is taken as possibly zero; the answer is
// then declined, never accepted. The scale sums the magnitudes of the terms, with each constant
// counted at its constantErrorScale (the magnitudes of all its sub-expressions), so that
// sin(pi), which evaluates to 1.2e-16, is measured against pi and not against itself.
const ztiZeroTolerance = 1e-9

type ztiPrinter struct {
	in     *ztiInput
	consts *ztiConstants
	guard  []*PolyMV // must not vanish at the actual values of the constants
	terms  []string  // parseable summands, over the abstracted constants
	sums   []string  // root sums, already restored
	// exact: every part is a delta, a power a^n or an angle form taken from a constant cos(w) of
	// the input, which the forward transform reads back into the same constants.
	exact bool
}

func ztiParen(s string) string { return "(" + s + ")" }

func ztiSymbolK(name string) *RationalFunc { return NewRationalFunc(NewPolyMVTerm(name, 1), polyOne) }

// ztiRationalOf returns c as a rational number when it is one.
func ztiRationalOf(c *RationalFunc) (*big.Rat, bool) {
	if c == nil || c.IsZero() {
		return new(big.Rat), true
	}
	if !c.Num.IsConstant() || !c.Den.IsConstant() || c.Num.Const == nil || c.Den.Const == nil {
		return nil, false
	}
	return new(big.Rat).Quo(c.Num.Const, c.Den.Const), true
}

func (pr *ztiPrinter) needNonzero(p *PolyMV) {
	if p != nil && !p.IsZero() && !p.IsConstant() {
		pr.guard = append(pr.guard, p)
	}
}

// needValue records that c must not vanish; needDen that c must be defined.
func (pr *ztiPrinter) needValue(c *RationalFunc) {
	if c != nil {
		pr.needNonzero(c.Num)
		pr.needNonzero(c.Den)
	}
}

func (pr *ztiPrinter) needDen(c *RationalFunc) {
	if c != nil {
		pr.needNonzero(c.Den)
	}
}

// inN returns sum_i coeffs[i] n^i.
func (pr *ztiPrinter) inN(coeffs []*RationalFunc) *RationalFunc {
	acc := rationalZero
	for i, c := range coeffs {
		if ztiIsZero(c) {
			continue
		}
		pr.needDen(c)
		term := c
		if i > 0 {
			term = c.Mul(NewRationalFunc(NewPolyMVTerm(pr.in.n, i), polyOne))
		}
		acc = acc.Add(term)
	}
	return acc
}

// render prints the verified result, checks that it is defined at the actual constants and, when
// it lies in the class the forward transform reads, transforms it back as a second check.
func (res *ztiResult) render(in *ztiInput, consts *ztiConstants) (string, error) {
	pr := &ztiPrinter{in: in, consts: consts, exact: true}
	pr.needValue(in.den[len(in.den)-1])
	for _, part := range res.roots {
		pr.needValue(part.factor[len(part.factor)-1])
		switch part.ring.degree() {
		case 1:
			pr.linear(part)
		case 2:
			pr.quadratic(part)
		default:
			pr.exact = false
			if err := pr.rootSum(part); err != nil {
				return "", err
			}
		}
	}
	pr.deltaTerms(res.deltas)
	out, err := pr.assemble()
	if err != nil {
		return "", err
	}
	if err := pr.checkGuard(); err != nil {
		return "", err
	}
	if pr.exact {
		if err := pr.roundTrip(out); err != nil {
			return "", fmt.Errorf("internal error: %w", err)
		}
	}
	return out, nil
}

// linear prints P(n) a^n for the root a of t + q0 (C(n, k-1) a^(n-k+1) summed, see ztiInvert).
func (pr *ztiPrinter) linear(part ztiRootPart) {
	root := part.ring.q[0].Neg()
	coeffs := make([]*RationalFunc, len(part.p))
	for i, pi := range part.p {
		coeffs[i] = ztiCoeff(pi, 0)
	}
	poly := pr.inN(coeffs)
	if poly.IsZero() {
		return
	}
	text := ztiParen(poly.String())
	if !root.IsOne() {
		pr.needDen(root)
		text += "*" + ztiParen(root.String()) + "^" + pr.in.n
	}
	pr.terms = append(pr.terms, text)
}

// quadratic prints the roots alpha, beta of t^2 + p1 t + q0. With P(n, t) = c0(n) + c1(n) t and
// s = alpha - beta (s^2 = disc = p1^2 - 4 q0), P(n, alpha) = g + h s and P(n, beta) = g - h s for
// g = c0 - c1 p1/2 and h = c1/2, so the part is g (alpha^n + beta^n) + h s (alpha^n - beta^n).
func (pr *ztiPrinter) quadratic(part ztiRootPart) {
	p1, q0 := part.ring.q[1], part.ring.q[0]
	disc := p1.Mul(p1).Sub(q0.Mul(ztiInt(4)))
	half := ztiRat(big.NewRat(1, 2))
	g := make([]*RationalFunc, len(part.p))
	h := make([]*RationalFunc, len(part.p))
	for i, pi := range part.p {
		c0, c1 := ztiCoeff(pi, 0), ztiCoeff(pi, 1)
		g[i] = c0.Sub(c1.Mul(p1).Mul(half))
		h[i] = c1.Mul(half)
	}
	if ang, ok := pr.opaqueAngle(p1, q0, disc, h); ok {
		pr.emitAngle(ang, g)
		return
	}
	pr.exact = false
	if ang, ok := pr.rationalAngle(p1, q0, disc, h); ok {
		pr.emitAngle(ang, g)
		return
	}
	if ang, ok := pr.numericAngle(p1, q0, disc, h); ok {
		pr.emitAngle(ang, g)
		return
	}
	pr.radicalForm(p1, disc, g, h)
}

// ztiAngle spells the roots as c e^(+-i w) (c e^(+-w) when hyper): exact whenever c^2 = q0 and
// c cos(w) = -p1/2 (c cosh(w) = -p1/2), since then their sum is -p1 and their product q0. Then
// alpha^n + beta^n = 2 c^n cos(w n), alpha^n - beta^n = 2 i c^n sin(w n) and s = 2 i c sin(w), so
// h s (alpha^n - beta^n) = h s^2/(c sin(w)) c^n sin(w n) = (h disc/(c sin w)) c^n sin(w n); the
// hyperbolic case is the same with s = 2 c sinh(w). So A = 2 g and B = h disc/(c sin w), where
// b holds B up to the factor radical (outside K, "" if none).
type ztiAngle struct {
	c       string // c as printed, "" for 1
	w       string
	hyper   bool
	b       []*RationalFunc
	radical string
}

// opaqueAngle uses a constant cos(w) or cosh(w) of the input as cos(w): c = -p1/(2 cos w) must
// satisfy c^2 = q0 exactly. This is how the forward transform prints c^n cos(w n) and c^n sin(w n)
// (Table B-12 entries 7-8, 13-16, 27-28), so those transforms come back in the same spelling.
func (pr *ztiPrinter) opaqueAngle(p1, q0, disc *RationalFunc, h []*RationalFunc) (ztiAngle, bool) {
	for _, name := range append([]string(nil), pr.consts.order...) {
		call, ok := pr.consts.byName[name].(*ast.CallExpr)
		if !ok || call.Callee == nil || len(call.Args) != 1 {
			continue
		}
		var hyper bool
		var partner string
		switch call.Callee.Name {
		case "cos":
			partner = "sin"
		case "cosh":
			hyper, partner = true, "sinh"
		default:
			continue
		}
		c := p1.Neg().Div(ztiSymbolK(name).Mul(ztiInt(2)))
		if !ztiEqual(c.Mul(c), q0) {
			continue
		}
		sinW := &ast.CallExpr{Callee: &ast.Symbol{Name: partner}, Args: []ast.Expr{cloneExprAST(call.Args[0])}}
		den := c.Mul(ztiSymbolK(pr.consts.symbolFor(sinW)))
		b := make([]*RationalFunc, len(h))
		for i := range h {
			b[i] = h[i].Mul(disc).Div(den)
		}
		return ztiAngle{c: pr.baseText(c), w: ast.Format(call.Args[0]), hyper: hyper, b: b}, true
	}
	return ztiAngle{}, false
}

// rationalAngle takes c in K with c^2 = q0 and needs x = -p1/(2c) rational with x^2 < 1: then
// w = acos(x) lies in (0, pi) and sin(w) = sqrt(1 - x^2).
func (pr *ztiPrinter) rationalAngle(p1, q0, disc *RationalFunc, h []*RationalFunc) (ztiAngle, bool) {
	c := symbolicPerfectSquareSqrt(q0)
	if c == nil || c.IsZero() || !ztiEqual(c.Mul(c), q0) {
		return ztiAngle{}, false
	}
	x, ok := ztiRationalOf(p1.Neg().Div(c.Mul(ztiInt(2))))
	if !ok {
		return ztiAngle{}, false
	}
	x2 := new(big.Rat).Mul(x, x)
	r := new(big.Rat).Sub(big.NewRat(1, 1), x2)
	if r.Sign() <= 0 {
		return ztiAngle{}, false
	}
	// sqrt(r) = k sqrt(m), so B = h disc/(c k sqrt(m)) = (h disc/(c k m)) sqrt(m).
	k, m := ztiSqrtRat(r)
	den := c.Mul(ztiRat(k)).Mul(ztiRat(new(big.Rat).SetInt(m)))
	b := make([]*RationalFunc, len(h))
	for i := range h {
		b[i] = h[i].Mul(disc).Div(den)
	}
	return ztiAngle{c: pr.baseText(c), w: ztiAngleText(x2, x.Sign()), b: b, radical: ztiRadicalText(m)}, true
}

// numericAngle handles t^2 + p1 t + q0 over Q with disc < 0 (so q0 > 0): c = sqrt(q0) > 0,
// x = -p1/(2 sqrt(q0)) with x^2 = p1^2/(4 q0) < 1, and c sin(w) = sqrt(q0 - p1^2/4) = sqrt(-disc)/2,
// so B = h disc/(sqrt(-disc)/2) = -2 h sqrt(-disc) = -2 h k sqrt(m) for sqrt(-disc) = k sqrt(m).
func (pr *ztiPrinter) numericAngle(p1, q0, disc *RationalFunc, h []*RationalFunc) (ztiAngle, bool) {
	p, okP := ztiRationalOf(p1)
	q, okQ := ztiRationalOf(q0)
	d, okD := ztiRationalOf(disc)
	if !okP || !okQ || !okD || d.Sign() >= 0 {
		return ztiAngle{}, false
	}
	x2 := new(big.Rat).Quo(new(big.Rat).Mul(p, p), new(big.Rat).Mul(big.NewRat(4, 1), q))
	k, m := ztiSqrtRat(new(big.Rat).Neg(d))
	b := make([]*RationalFunc, len(h))
	for i := range h {
		b[i] = h[i].Mul(ztiRat(new(big.Rat).Mul(k, big.NewRat(-2, 1))))
	}
	c := ztiSqrtRatText(q)
	if c == "1" {
		c = ""
	}
	return ztiAngle{c: c, w: ztiAngleText(x2, -p.Sign()), b: b, radical: ztiRadicalText(m)}, true
}

// ztiAngleText returns acos(x) for x^2 = x2 < 1 and sign(x) = sign. The values with x^2 in
// {0, 1/4, 1/2, 3/4} are cos(pi/2), cos(pi/3), cos(pi/4), cos(pi/6) and, for x < 0, cos(pi - w).
func ztiAngleText(x2 *big.Rat, sign int) string {
	special := map[string][2]string{
		"0":   {"pi/2", "pi/2"},
		"1/4": {"pi/3", "2*pi/3"},
		"1/2": {"pi/4", "3*pi/4"},
		"3/4": {"pi/6", "5*pi/6"},
	}
	if v, ok := special[x2.RatString()]; ok {
		if sign >= 0 {
			return v[0]
		}
		return v[1]
	}
	k, m := ztiSqrtRat(x2)
	if sign < 0 {
		k.Neg(k)
	}
	arg := k.RatString()
	if radical := ztiRadicalText(m); radical != "" {
		arg += "*" + radical
	}
	return "acos(" + arg + ")"
}

// ztiSqrtTrialBound bounds the trial division that takes squares out of a radicand.
const ztiSqrtTrialBound = 10000

// ztiSqrtRat writes the positive square root of a positive rational r as k sqrt(m), k rational
// and m a positive integer (m = 1 when r is a square): sqrt(a/b) = sqrt(a b)/b, and a b = j^2 m
// gives k = j/b. Squares are taken out of m by trial division up to ztiSqrtTrialBound; the
// identity holds whatever is left in m, so the bound only affects how the root looks.
func ztiSqrtRat(r *big.Rat) (*big.Rat, *big.Int) {
	m := new(big.Int).Mul(r.Num(), r.Denom())
	j := big.NewInt(1)
	if s := new(big.Int).Sqrt(m); new(big.Int).Mul(s, s).Cmp(m) == 0 {
		j, m = s, big.NewInt(1)
	} else {
		for f := int64(2); f <= ztiSqrtTrialBound; f++ {
			ff := big.NewInt(f * f)
			if ff.Cmp(m) > 0 {
				break
			}
			for new(big.Int).Mod(m, ff).Sign() == 0 {
				m.Quo(m, ff)
				j.Mul(j, big.NewInt(f))
			}
		}
	}
	return new(big.Rat).SetFrac(j, r.Denom()), m
}

// ztiRadicalText prints sqrt(m), "" for m = 1.
func ztiRadicalText(m *big.Int) string {
	if m.Cmp(big.NewInt(1)) == 0 {
		return ""
	}
	return "sqrt(" + m.String() + ")"
}

// ztiSqrtRatText prints the positive square root of a positive rational number.
func ztiSqrtRatText(r *big.Rat) string {
	k, m := ztiSqrtRat(r)
	radical := ztiRadicalText(m)
	switch {
	case radical == "":
		return k.RatString()
	case k.Cmp(big.NewRat(1, 1)) == 0:
		return radical
	}
	return k.RatString() + "*" + radical
}

// ztiSurdText prints a + b sqrt(m) over the common denominator of a and b: (1 + sqrt(5))/2.
func ztiSurdText(a, b *big.Rat, m *big.Int) string {
	radical := ztiRadicalText(m)
	if radical == "" {
		return new(big.Rat).Add(a, new(big.Rat).Mul(b, new(big.Rat).SetInt(m))).RatString()
	}
	l := new(big.Int).Mul(a.Denom(), b.Denom())
	l.Quo(l, new(big.Int).GCD(nil, nil, a.Denom(), b.Denom()))
	lr := new(big.Rat).SetInt(l)
	numA := new(big.Rat).Mul(a, lr).Num()
	numB := new(big.Rat).Mul(b, lr).Num()
	surd := radical
	if absB := new(big.Int).Abs(numB); absB.Cmp(big.NewInt(1)) != 0 {
		surd = absB.String() + "*" + radical
	}
	var text string
	switch {
	case numA.Sign() == 0 && numB.Sign() < 0:
		text = "-" + surd
	case numA.Sign() == 0:
		text = surd
	case numB.Sign() < 0:
		text = numA.String() + " - " + surd
	default:
		text = numA.String() + " + " + surd
	}
	if l.Cmp(big.NewInt(1)) == 0 {
		return text
	}
	return "(" + text + ")/" + l.String()
}

// baseText prints c as the base of c^n, "" for 1.
func (pr *ztiPrinter) baseText(c *RationalFunc) string {
	if c.IsOne() {
		return ""
	}
	pr.needDen(c)
	return c.String()
}

func (pr *ztiPrinter) emitAngle(ang ztiAngle, g []*RationalFunc) {
	cosName, sinName := "cos", "sin"
	if ang.hyper {
		cosName, sinName = "cosh", "sinh"
	}
	prefix := ""
	if ang.c != "" {
		prefix = ztiParen(ang.c) + "^" + pr.in.n + "*"
	}
	arg := ztiParen(ang.w) + "*" + pr.in.n
	a := make([]*RationalFunc, len(g))
	for i := range g {
		a[i] = g[i].Mul(ztiInt(2))
	}
	if poly := pr.inN(a); !poly.IsZero() {
		pr.terms = append(pr.terms, prefix+ztiParen(poly.String())+"*"+cosName+ztiParen(arg))
	}
	if poly := pr.inN(ang.b); !poly.IsZero() {
		text := prefix + ztiParen(poly.String())
		if ang.radical != "" {
			text += "*" + ztiParen(ang.radical)
		}
		pr.terms = append(pr.terms, text+"*"+sinName+ztiParen(arg))
	}
}

// radicalForm prints g (alpha^n + beta^n) + h s (alpha^n - beta^n) with alpha, beta = -p1/2 +- d
// and d^2 = D = disc/4, so that s = alpha - beta = 2 d and h s = 2 h d. Any d with d^2 = D will
// do, provided the same d is printed throughout: over Q, d = k sqrt(m) (ztiSqrtRat); otherwise
// d = sqrt(D) or sqrt(disc)/2, whichever prints shorter.
func (pr *ztiPrinter) radicalForm(p1, disc *RationalFunc, g, h []*RationalFunc) {
	pr.needValue(disc)
	bigD := disc.Mul(ztiRat(big.NewRat(1, 4)))
	minusHalfP := p1.Neg().Mul(ztiRat(big.NewRat(1, 2)))
	k := make([]*RationalFunc, len(h))
	for i := range h {
		k[i] = h[i].Mul(ztiInt(2))
	}
	var alpha, beta, times string // h s (alpha^n - beta^n) prints as inN(k) times
	a, okA := ztiRationalOf(minusHalfP)
	dr, okD := ztiRationalOf(bigD)
	if okA && okD && dr.Sign() > 0 {
		root, m := ztiSqrtRat(dr)
		alpha = ztiSurdText(a, root, m)
		beta = ztiSurdText(a, new(big.Rat).Neg(root), m)
		for i := range k {
			k[i] = k[i].Mul(ztiRat(root))
		}
		if radical := ztiRadicalText(m); radical != "" {
			times = "*" + radical
		}
	} else {
		// d = scale * root
		root, scale, d := ztiParen(symbolicSqrtDisplay(bigD)), big.NewRat(1, 1), ""
		if full := ztiParen(symbolicSqrtDisplay(disc)); len(full) <= len(root) {
			root, scale, d = full, big.NewRat(1, 2), "1/2*"
		}
		d += root
		for i := range k {
			k[i] = k[i].Mul(ztiRat(scale))
		}
		times = "*" + root
		if minusHalfP.IsZero() {
			alpha, beta = d, "-"+d
		} else {
			shift := ztiParen(minusHalfP.String())
			alpha, beta = shift+" + "+d, shift+" - "+d
		}
	}
	alpha, beta = ztiParen(alpha), ztiParen(beta)
	n := pr.in.n
	if poly := pr.inN(g); !poly.IsZero() {
		pr.terms = append(pr.terms, ztiParen(poly.String())+"*("+alpha+"^"+n+" + "+beta+"^"+n+")")
	}
	if poly := pr.inN(k); !poly.IsZero() {
		pr.terms = append(pr.terms, ztiParen(poly.String())+times+"*("+alpha+"^"+n+" - "+beta+"^"+n+")")
	}
}

// rootSum prints Σ_{r: q(r) = 0} P(n, r)*r^n.
func (pr *ztiPrinter) rootSum(part ztiRootPart) error {
	r := "r"
	if pr.consts.taken[r] {
		r = pr.consts.fresh("r")
	}
	pr.consts.taken[r] = true
	var q, p *RationalFunc = rationalZero, rationalZero
	for i, c := range part.factor {
		q = q.Add(c.Mul(NewRationalFunc(NewPolyMVTerm(r, i), polyOne)))
	}
	for i, pi := range part.p {
		for j, c := range pi {
			if ztiIsZero(c) {
				continue
			}
			pr.needDen(c)
			mono := NewPolyMVTerm(r, j).Mul(NewPolyMVTerm(pr.in.n, i))
			p = p.Add(c.Mul(NewRationalFunc(mono, polyOne)))
		}
	}
	if p.IsZero() {
		return nil
	}
	qText, err := pr.restoreText(q.String())
	if err != nil {
		return err
	}
	pText, err := pr.restoreText(p.String())
	if err != nil {
		return err
	}
	pr.sums = append(pr.sums, fmt.Sprintf("Σ_{%s: %s = 0} %s*%s^%s", r, qText, ztiParen(pText), r, pr.in.n))
	return nil
}

// deltaTerms prints c_j kroneckerdelta(n - j).
func (pr *ztiPrinter) deltaTerms(deltas []*RationalFunc) {
	for j, c := range deltas {
		if ztiIsZero(c) {
			continue
		}
		pr.needDen(c)
		arg := pr.in.n
		if j > 0 {
			arg = fmt.Sprintf("%s - %d", pr.in.n, j)
		}
		pr.terms = append(pr.terms, ztiParen(c.String())+"*"+ztiDeltaName+ztiParen(arg))
	}
}

// restoreText reads text, puts the constants back and prints it.
func (pr *ztiPrinter) restoreText(text string) (string, error) {
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return "", fmt.Errorf("internal error: cannot read %q: %w", text, err)
	}
	return ast.Format(ztiTidySigns(rewriteNeutralElements(pr.consts.restore(parsed)))), nil
}

// ztiNegated returns -e when e reads as negative (-x, a negative number, or a product or quotient
// whose first factor reads as negative).
func ztiNegated(e ast.Expr) (ast.Expr, bool) {
	switch v := e.(type) {
	case *ast.UnaryExpr:
		if v.Op == ast.UnaryMinus {
			return v.Expr, true
		}
	case *ast.NumberLiteral:
		if v.Value.Sign() < 0 {
			return ast.NewNumberLiteral(new(big.Rat).Neg(v.Value)), true
		}
	case *ast.BinaryExpr:
		if v.Op != ast.BinaryMul && v.Op != ast.BinaryDiv {
			return nil, false
		}
		inner, ok := ztiNegated(v.Left)
		if !ok {
			return nil, false
		}
		if lit, isLit := inner.(*ast.NumberLiteral); isLit && v.Op == ast.BinaryMul && lit.Value.Cmp(big.NewRat(1, 1)) == 0 {
			return v.Right, true
		}
		return &ast.BinaryExpr{Op: v.Op, Left: inner, Right: v.Right}, true
	}
	return nil, false
}

// ztiTidySigns turns a + (-b) into a - b and a - (-b) into a + b, so that sums do not read "+-".
func ztiTidySigns(e ast.Expr) ast.Expr {
	switch v := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: v.Op, Expr: ztiTidySigns(v.Expr)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(v.Args))
		for i, a := range v.Args {
			args[i] = ztiTidySigns(a)
		}
		return &ast.CallExpr{Callee: v.Callee, Args: args}
	case *ast.BinaryExpr:
		left, right := ztiTidySigns(v.Left), ztiTidySigns(v.Right)
		if c, ok := ztRationalLiteral(left); ok && v.Op == ast.BinaryMul && c.Cmp(big.NewRat(-1, 1)) == 0 {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: right}
		}
		if v.Op == ast.BinaryAdd || v.Op == ast.BinarySub {
			if neg, ok := ztiNegated(right); ok {
				op := ast.BinarySub
				if v.Op == ast.BinarySub {
					op = ast.BinaryAdd
				}
				return &ast.BinaryExpr{Op: op, Left: left, Right: neg}
			}
		}
		return &ast.BinaryExpr{Op: v.Op, Left: left, Right: right}
	}
	return e
}

func (pr *ztiPrinter) assemble() (string, error) {
	out := "0"
	if len(pr.terms) > 0 {
		var err error
		if out, err = pr.restoreText(strings.Join(pr.terms, " + ")); err != nil {
			return "", err
		}
	}
	for _, s := range pr.sums {
		if out == "0" {
			out = s
			continue
		}
		out += " + " + s
	}
	return out, nil
}

// roundTrip transforms the printed answer forward and compares it with the input exactly, over
// the same abstracted constants. A forward transform that brings in a constant the input does
// not have (cosh(w) n becomes exp(w)^n) cannot be compared in K and is not checked here; the
// exact series check has already proved the result.
func (pr *ztiPrinter) roundTrip(out string) error {
	forward, err := ZTransformString(out, pr.in.n, pr.in.z)
	if err != nil {
		return fmt.Errorf("the forward transform cannot read %s back: %w", out, err)
	}
	parsed, err := parseStandaloneExpr(forward)
	if err != nil {
		return fmt.Errorf("cannot read the forward transform %s: %w", forward, err)
	}
	known := len(pr.consts.order)
	abstracted := pr.consts.abstract(parsed, pr.in.z)
	if len(pr.consts.order) > known {
		return nil
	}
	back, _, err := parseStandaloneRational(ast.Format(abstracted), pr.in.z)
	if err != nil {
		return fmt.Errorf("cannot read the forward transform %s: %w", forward, err)
	}
	if !pr.in.rf.Sub(back).IsZero() {
		return fmt.Errorf("the forward transform of %s is %s, not the input", out, forward)
	}
	return nil
}

// ztiSamplePoint is the value given to the i-th parameter when the guard evaluates the constants.
func ztiSamplePoint(i int) complex128 {
	return complex(0.6180339887+0.1414213562*float64(i), 0.3183098862+0.0577350269*float64(i))
}

// checkGuard checks that no recorded denominator (or leading coefficient) of the answer vanishes
// at the actual values of the abstracted constants. Over K the constants are independent
// symbols, so a denominator free of them is a nonzero polynomial in free parameters and needs no
// check. One that involves them is evaluated with the parameters at a generic point: a value
// clearly away from 0 proves it is not identically 0 there; anything else declines.
func (pr *ztiPrinter) checkGuard() error {
	if len(pr.consts.byName) == 0 || len(pr.guard) == 0 {
		return nil
	}
	params := append([]string(nil), pr.in.params...)
	sort.Strings(params)
	bind := map[string]complex128{}
	for i, p := range params {
		bind[p] = ztiSamplePoint(i)
	}
	env := map[string]complex128{}
	mags := map[string]float64{}
	for k, v := range bind {
		env[k], mags[k] = v, cmplx.Abs(v)
	}
	failed := map[string]bool{}
	for name, orig := range pr.consts.byName {
		v, okV := constantNumericValue(orig, bind)
		scale, okS := constantErrorScale(orig, bind)
		if !okV || !okS {
			failed[name] = true
			continue
		}
		env[name], mags[name] = v, scale
	}
	for _, p := range pr.guard {
		if err := pr.checkNonzero(p, env, mags, failed); err != nil {
			return err
		}
	}
	return nil
}

func (pr *ztiPrinter) checkNonzero(p *PolyMV, env map[string]complex128, mags map[string]float64, failed map[string]bool) error {
	involved := false
	for _, v := range collectPolyVariables(p) {
		if _, isConst := pr.consts.byName[v]; isConst {
			involved = true
			if failed[v] {
				text, _ := pr.restoreText(v)
				return fmt.Errorf("cannot evaluate the constant %s to check that the answer is defined", text)
			}
		}
	}
	if !involved {
		return nil
	}
	if scale, ok := ztiMagnitude(p, mags); ok {
		val := evalPolyMVComplexBindings(p, env)
		if !cmplx.IsNaN(val) && !cmplx.IsInf(val) && cmplx.Abs(val) > ztiZeroTolerance*scale {
			return nil
		}
	}
	text, _ := pr.restoreText(NewRationalFunc(p, polyOne).String())
	return fmt.Errorf("the answer divides by %s, which may vanish at the values of the constants", text)
}

// ztiMagnitude is the sum of the magnitudes of the terms of p, each variable counted at mags: the
// scale of the rounding error of its float64 value.
func ztiMagnitude(p *PolyMV, mags map[string]float64) (float64, bool) {
	if p == nil || p.IsZero() {
		return 0, true
	}
	if p.Var == "" {
		if p.Const == nil {
			return 0, true
		}
		f, _ := p.Const.Float64()
		return math.Abs(f), true
	}
	x, ok := mags[p.Var]
	if !ok {
		return 0, false
	}
	sum := 0.0
	for t := p.Head; t != nil; t = t.Next {
		c, ok := ztiMagnitude(t.Coeff, mags)
		if !ok {
			return 0, false
		}
		sum += c * math.Pow(x, float64(t.Exp))
	}
	return sum, true
}
