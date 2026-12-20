package polynomial

// Weierstrass quotients, read off the parsed expression (Ferratica-oxmgk).
//
// With t = tan(u) and the full angle 2u, four rational functions of t are circular functions:
//
//	sin(2u) = 2t/(1+t^2)      cos(2u) = (1-t^2)/(1+t^2)
//	tan(2u) = 2t/(1-t^2)      sec(2u) = (1+t^2)/(1-t^2)
//
// The former text rewrite replaced the SPELLINGS "2*tan(x/2)/(1+tan(x/2)^2)" wherever they occurred
// as a substring, so the 2 of "22*tan(x/2)/(...)" or the divisor of "(...)^2" was swallowed
// (22*tan(x/2)/(1+tan(x/2)^2) printed 2sin(x), and 2*tan(x/2)/(1+tan(x/2)^2)^2 printed sin(x)^2).
//
// Here a quotient num/den is rewritten only when the PARSED num and den are, up to T-free factors
// and rational constants, polynomials in the generator t whose ratio is a rational multiple c of
// one of the four rational functions above (a polynomial identity: num*D == c*N*den). The result
// is c*fn(2u), times the T-free factors. The grouping is the parser's, so there is no glue and no
// boundary to guess.

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tanGenerator is t = tan(u) (a tan call, or a plain symbol standing for it) with the full angle 2u.
type tanGenerator struct {
	match func(ast.Expr) bool
	angle ast.Expr
}

// weierstrassMaxDegree bounds the degree of the polynomials read off a quotient (a resource guard:
// anything larger is simply not rewritten).
const weierstrassMaxDegree = 16

type wsPoly []*big.Rat // coefficient i is the coefficient of t^i

func wsPolyTrim(p wsPoly) wsPoly {
	for len(p) > 0 && p[len(p)-1].Sign() == 0 {
		p = p[:len(p)-1]
	}
	return p
}

func wsPolyConst(r *big.Rat) wsPoly {
	return wsPolyTrim(wsPoly{new(big.Rat).Set(r)})
}

func wsPolyAdd(a, b wsPoly, sign int) wsPoly {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make(wsPoly, n)
	for i := range out {
		out[i] = new(big.Rat)
		if i < len(a) {
			out[i].Add(out[i], a[i])
		}
		if i < len(b) {
			if sign >= 0 {
				out[i].Add(out[i], b[i])
			} else {
				out[i].Sub(out[i], b[i])
			}
		}
	}
	return wsPolyTrim(out)
}

func wsPolyMul(a, b wsPoly) wsPoly {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	out := make(wsPoly, len(a)+len(b)-1)
	for i := range out {
		out[i] = new(big.Rat)
	}
	for i, x := range a {
		for j, y := range b {
			out[i+j].Add(out[i+j], new(big.Rat).Mul(x, y))
		}
	}
	return wsPolyTrim(out)
}

// wsPolyIsMultiple reports whether l == c*r for some rational c != 0, and returns c. r must not
// be the zero polynomial.
func wsPolyIsMultiple(l, r wsPoly) (*big.Rat, bool) {
	if len(l) == 0 || len(r) == 0 || len(l) != len(r) {
		return nil, false
	}
	c := new(big.Rat).Quo(l[len(l)-1], r[len(r)-1])
	if c.Sign() == 0 {
		return nil, false
	}
	for i := range r {
		if new(big.Rat).Mul(c, r[i]).Cmp(l[i]) != 0 {
			return nil, false
		}
	}
	return c, true
}

func wsTanCall(e ast.Expr) (*ast.CallExpr, bool) {
	call, ok := e.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, false
	}
	if strings.ToLower(call.Callee.Name) != "tan" {
		return nil, false
	}
	return call, true
}

// formatExprRoundTrip prints e in the output style (formatExpr) when that text parses back to the
// SAME tree, and with ast.Format otherwise. formatExpr prints c*(a/b) as c*a/b, which reads back as
// (c*a)/b: harmless for the value, but the later passes of the output pipeline work on the parsed
// tree, so a rewrite must hand them the tree it made. A rational literal and the quotient of its
// numerator by its denominator are the same tree here.
func formatExprRoundTrip(e ast.Expr) string {
	text := formatExpr(e)
	if back, errs := parser.Parse(text); len(errs) == 0 && back != nil &&
		ast.FormatS(foldLiteralQuotients(back)) == ast.FormatS(foldLiteralQuotients(e)) {
		return text
	}
	return ast.Format(e)
}

// foldLiteralQuotients folds p/q of two literals, and the sign of a negated literal, into one
// NumberLiteral.
func foldLiteralQuotients(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		inner := foldLiteralQuotients(n.Expr)
		if lit, ok := inner.(*ast.NumberLiteral); ok && lit.Value != nil && n.Op == ast.UnaryMinus {
			return ast.NewNumberLiteral(new(big.Rat).Neg(lit.Value))
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}
	case *ast.BinaryExpr:
		l, r := foldLiteralQuotients(n.Left), foldLiteralQuotients(n.Right)
		if n.Op == ast.BinaryDiv {
			ll, ok1 := l.(*ast.NumberLiteral)
			rl, ok2 := r.(*ast.NumberLiteral)
			if ok1 && ok2 && ll.Value != nil && rl.Value != nil && rl.Value.Sign() != 0 {
				return ast.NewNumberLiteral(new(big.Rat).Quo(ll.Value, rl.Value))
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = foldLiteralQuotients(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	default:
		return e
	}
}

// constRat evaluates e when it is built from rational literals with + - * / and unary minus alone.
func constRat(e ast.Expr) (*big.Rat, bool) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n.Value == nil {
			return nil, false
		}
		return new(big.Rat).Set(n.Value), true
	case *ast.UnaryExpr:
		v, ok := constRat(n.Expr)
		if !ok {
			return nil, false
		}
		switch n.Op {
		case ast.UnaryMinus:
			return v.Neg(v), true
		case ast.UnaryPlus:
			return v, true
		}
	case *ast.BinaryExpr:
		l, ok1 := constRat(n.Left)
		r, ok2 := constRat(n.Right)
		if !ok1 || !ok2 {
			return nil, false
		}
		switch n.Op {
		case ast.BinaryAdd:
			return l.Add(l, r), true
		case ast.BinarySub:
			return l.Sub(l, r), true
		case ast.BinaryMul:
			return l.Mul(l, r), true
		case ast.BinaryDiv:
			if r.Sign() == 0 {
				return nil, false
			}
			return l.Quo(l, r), true
		}
	}
	return nil, false
}

// linearForm is c0 + sum_i c_i*atom_i with rational coefficients: an expression read as a rational
// linear combination of atoms (the maximal subexpressions that are not sums, rational multiples or
// quotients by a rational constant), in order of first appearance.
type linearForm struct {
	constant *big.Rat
	atoms    []ast.Expr
	coeffs   []*big.Rat
	index    map[string]int
}

func newLinearForm() *linearForm {
	return &linearForm{constant: new(big.Rat), index: make(map[string]int)}
}

// add accumulates k*e into the form.
func (f *linearForm) add(e ast.Expr, k *big.Rat) {
	if k.Sign() == 0 {
		return
	}
	if c, ok := constRat(e); ok {
		f.constant.Add(f.constant, new(big.Rat).Mul(k, c))
		return
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		switch n.Op {
		case ast.UnaryMinus:
			f.add(n.Expr, new(big.Rat).Neg(k))
			return
		case ast.UnaryPlus:
			f.add(n.Expr, k)
			return
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd:
			f.add(n.Left, k)
			f.add(n.Right, k)
			return
		case ast.BinarySub:
			f.add(n.Left, k)
			f.add(n.Right, new(big.Rat).Neg(k))
			return
		case ast.BinaryDiv:
			if d, ok := constRat(n.Right); ok && d.Sign() != 0 {
				f.add(n.Left, new(big.Rat).Quo(k, d))
				return
			}
		case ast.BinaryMul:
			// Pull every rational factor of the product out as a coefficient; what remains is the atom.
			var factors []ast.Expr
			wsFlattenMul(n, &factors)
			coeff := new(big.Rat).Set(k)
			var rest []ast.Expr
			for _, fct := range factors {
				if c, ok := constRat(fct); ok {
					coeff.Mul(coeff, c)
				} else {
					rest = append(rest, fct)
				}
			}
			if len(rest) == 1 {
				f.add(rest[0], coeff)
				return
			}
			if len(rest) > 1 {
				atom := rest[0]
				for _, r := range rest[1:] {
					atom = ast.NewMul(atom, r)
				}
				f.addAtom(atom, coeff)
				return
			}
		}
	}
	f.addAtom(e, k)
}

func (f *linearForm) addAtom(atom ast.Expr, k *big.Rat) {
	key := ast.FormatS(atom)
	if i, ok := f.index[key]; ok {
		f.coeffs[i].Add(f.coeffs[i], k)
		return
	}
	f.index[key] = len(f.atoms)
	f.atoms = append(f.atoms, atom)
	f.coeffs = append(f.coeffs, new(big.Rat).Set(k))
}

// expr rebuilds the form as an expression: the atoms in order, then the constant.
func (f *linearForm) expr() ast.Expr {
	var out ast.Expr
	appendTerm := func(term ast.Expr, negative bool) {
		switch {
		case out == nil && negative:
			out = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: term}
		case out == nil:
			out = term
		case negative:
			out = ast.NewSub(out, term)
		default:
			out = ast.NewAdd(out, term)
		}
	}
	for i, atom := range f.atoms {
		c := f.coeffs[i]
		if c.Sign() == 0 {
			continue
		}
		mag := new(big.Rat).Abs(c)
		term := atom
		if mag.Cmp(big.NewRat(1, 1)) != 0 {
			term = ast.NewMul(ast.NewNumberLiteral(mag), atom)
		}
		appendTerm(term, c.Sign() < 0)
	}
	if f.constant.Sign() != 0 {
		appendTerm(ast.NewNumberLiteral(new(big.Rat).Abs(f.constant)), f.constant.Sign() < 0)
	}
	if out == nil {
		return ast.NewNumberLiteral(new(big.Rat))
	}
	return out
}

// integral reports whether every coefficient (and the constant) is an integer.
func (f *linearForm) integral() bool {
	if !f.constant.IsInt() {
		return false
	}
	for _, c := range f.coeffs {
		if !c.IsInt() {
			return false
		}
	}
	return true
}

// tanFullAngle reads tan(inner) as t = tan(u) and returns the full angle 2u, simplified EXACTLY:
// inner is read as a rational linear combination of its non-numeric parts, doubled, and rebuilt
// (x/2 -> x, (1/2)*x - 1/2 -> x - 1, (1/2)*x + 3 -> x + 6, x/3 - 1 -> (2/3)*x - 2). The angle is
// computed from the parsed expression and never by trimming text: the old text reading took
// "(1/2)*x-1/2" to end in "/2" and so returned "(1/2)*x-1" for the angle x-1.
//
// halfLike says inner is a half angle, which only decides whether the cosmetic spelling
// sin(a)/(1+cos(a)) is used; the angle itself is exact either way. It holds when the doubling made
// the angle nicer (inner has a non-integral coefficient and 2*inner has only integral ones:
// (1/2)*x - 1/2, x+y/2, (3/2)*x), or when the PARSED inner is written as a half: a quotient by the
// literal 2, or a product with a literal factor whose denominator is even ((1/2)*..., x*(1/2)).
// x/4 is neither (its double (1/2)*x is no nicer), and x is not.
func tanFullAngle(inner ast.Expr) (angle ast.Expr, halfLike bool) {
	form := newLinearForm()
	form.add(inner, big.NewRat(1, 1))
	doubled := newLinearForm()
	doubled.constant = new(big.Rat).Mul(form.constant, big.NewRat(2, 1))
	for i, atom := range form.atoms {
		doubled.addAtom(atom, new(big.Rat).Mul(form.coeffs[i], big.NewRat(2, 1)))
	}
	nicer := !form.integral() && doubled.integral()
	return doubled.expr(), nicer || writtenAsHalf(inner)
}

// writtenAsHalf reports whether the parsed expression is V/2, or a product with a rational literal
// factor of even denominator (1/2, 3/2, 1/4).
func writtenAsHalf(e ast.Expr) bool {
	b, ok := e.(*ast.BinaryExpr)
	if !ok {
		return false
	}
	switch b.Op {
	case ast.BinaryDiv:
		d, ok := constRat(b.Right)
		return ok && d.Cmp(big.NewRat(2, 1)) == 0
	case ast.BinaryMul:
		var factors []ast.Expr
		wsFlattenMul(b, &factors)
		for _, f := range factors {
			if c, ok := constRat(f); ok && c.Sign() != 0 && c.Denom().Bit(0) == 0 {
				return true
			}
		}
	}
	return false
}

// collectTanCallGenerators returns one generator per distinct tan(u) call in the expressions, with
// the full angle 2u as tanFullAngle reads it off the call's argument.
func collectTanCallGenerators(exprs ...ast.Expr) []tanGenerator {
	var gens []tanGenerator
	seen := make(map[string]bool)
	var walk func(e ast.Expr)
	walk = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.CallExpr:
			if call, ok := wsTanCall(n); ok {
				key := ast.FormatS(call)
				if !seen[key] {
					seen[key] = true
					angle, _ := tanFullAngle(call.Args[0])
					gens = append(gens, tanGenerator{
						match: func(x ast.Expr) bool {
							c, ok := wsTanCall(x)
							return ok && ast.FormatS(c) == key
						},
						angle: angle,
					})
				}
			}
			for _, arg := range n.Args {
				walk(arg)
			}
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		}
	}
	for _, e := range exprs {
		walk(e)
	}
	return gens
}

func wsContainsGenerator(e ast.Expr, gen tanGenerator) bool {
	if e == nil {
		return false
	}
	if gen.match(e) {
		return true
	}
	switch n := e.(type) {
	case *ast.CallExpr:
		for _, arg := range n.Args {
			if wsContainsGenerator(arg, gen) {
				return true
			}
		}
	case *ast.BinaryExpr:
		return wsContainsGenerator(n.Left, gen) || wsContainsGenerator(n.Right, gen)
	case *ast.UnaryExpr:
		return wsContainsGenerator(n.Expr, gen)
	}
	return false
}

// wsPolyInGenerator reads e as a polynomial in the generator with rational coefficients. Numbers, the
// generator, + - * unary minus, division by a nonzero constant and small integer powers are
// understood; any other symbol or call makes it not a polynomial in t.
func wsPolyInGenerator(e ast.Expr, gen tanGenerator) (wsPoly, bool) {
	if e == nil {
		return nil, false
	}
	if gen.match(e) {
		return wsPoly{new(big.Rat), big.NewRat(1, 1)}, true
	}
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n.Value == nil {
			return nil, false
		}
		return wsPolyConst(n.Value), true
	case *ast.UnaryExpr:
		p, ok := wsPolyInGenerator(n.Expr, gen)
		if !ok {
			return nil, false
		}
		switch n.Op {
		case ast.UnaryMinus:
			return wsPolyAdd(nil, p, -1), true
		case ast.UnaryPlus:
			return p, true
		}
		return nil, false
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			l, ok1 := wsPolyInGenerator(n.Left, gen)
			r, ok2 := wsPolyInGenerator(n.Right, gen)
			if !ok1 || !ok2 {
				return nil, false
			}
			if n.Op == ast.BinarySub {
				return wsPolyAdd(l, r, -1), true
			}
			return wsPolyAdd(l, r, 1), true
		case ast.BinaryMul:
			l, ok1 := wsPolyInGenerator(n.Left, gen)
			r, ok2 := wsPolyInGenerator(n.Right, gen)
			if !ok1 || !ok2 {
				return nil, false
			}
			return wsPolyMul(l, r), true
		case ast.BinaryDiv:
			l, ok1 := wsPolyInGenerator(n.Left, gen)
			d, ok2 := asRat(n.Right)
			if !ok1 || !ok2 || d.Sign() == 0 {
				return nil, false
			}
			return wsPolyMul(l, wsPolyConst(new(big.Rat).Inv(d))), true
		case ast.BinaryPow:
			base, ok1 := wsPolyInGenerator(n.Left, gen)
			k, ok2 := asRat(n.Right)
			if !ok1 || !ok2 || !k.IsInt() || k.Sign() < 0 || k.Num().Cmp(big.NewInt(weierstrassMaxDegree)) > 0 {
				return nil, false
			}
			out := wsPolyConst(big.NewRat(1, 1))
			for i := int64(0); i < k.Num().Int64(); i++ {
				out = wsPolyMul(out, base)
				if len(out) > weierstrassMaxDegree+1 {
					return nil, false
				}
			}
			return out, true
		}
	}
	return nil, false
}

func wsFlattenMul(e ast.Expr, out *[]ast.Expr) {
	if b, ok := e.(*ast.BinaryExpr); ok && b.Op == ast.BinaryMul {
		wsFlattenMul(b.Left, out)
		wsFlattenMul(b.Right, out)
		return
	}
	if u, ok := e.(*ast.UnaryExpr); ok && u.Op == ast.UnaryMinus {
		*out = append(*out, ast.NewNumberLiteral(big.NewRat(-1, 1)))
		wsFlattenMul(u.Expr, out)
		return
	}
	*out = append(*out, e)
}

// wsSplitGeneratorFactors reads e as (product of T-free factors) times (a polynomial in the
// generator, rational constants folded in). The free factors keep their order.
func wsSplitGeneratorFactors(e ast.Expr, gen tanGenerator) (free []ast.Expr, poly wsPoly, ok bool) {
	var factors []ast.Expr
	wsFlattenMul(e, &factors)
	poly = wsPolyConst(big.NewRat(1, 1))
	for _, f := range factors {
		if !wsContainsGenerator(f, gen) {
			if r, isNum := asRat(f); isNum {
				poly = wsPolyMul(poly, wsPolyConst(r))
			} else {
				free = append(free, f)
			}
			continue
		}
		p, pok := wsPolyInGenerator(f, gen)
		if !pok {
			return nil, nil, false
		}
		poly = wsPolyMul(poly, p)
	}
	return free, poly, true
}

// weierstrassTarget is fn(2u) = num(t)/den(t).
type weierstrassTarget struct {
	fn       string
	num, den wsPoly
}

func wsIntPoly(coeffs ...int64) wsPoly {
	p := make(wsPoly, len(coeffs))
	for i, c := range coeffs {
		p[i] = big.NewRat(c, 1)
	}
	return wsPolyTrim(p)
}

var weierstrassTargets = []weierstrassTarget{
	{"sin", wsIntPoly(0, 2), wsIntPoly(1, 0, 1)},
	{"cos", wsIntPoly(1, 0, -1), wsIntPoly(1, 0, 1)},
	{"tan", wsIntPoly(0, 2), wsIntPoly(1, 0, -1)},
	{"sec", wsIntPoly(1, 0, 1), wsIntPoly(1, 0, -1)},
}

// matchWeierstrassQuotient rewrites num/den as c*fn(2u) (times its T-free factors) when the parsed
// quotient is, for some candidate generator, that exact rational function of t.
func matchWeierstrassQuotient(num, den ast.Expr, gens []tanGenerator) (ast.Expr, bool) {
	for _, gen := range gens {
		if !wsContainsGenerator(num, gen) && !wsContainsGenerator(den, gen) {
			continue
		}
		freeNum, pn, ok := wsSplitGeneratorFactors(num, gen)
		if !ok {
			continue
		}
		freeDen, pd, ok := wsSplitGeneratorFactors(den, gen)
		if !ok || len(pd) == 0 || len(pn) == 0 {
			continue
		}
		for _, target := range weierstrassTargets {
			c, ok := wsPolyIsMultiple(wsPolyMul(pn, target.den), wsPolyMul(target.num, pd))
			if !ok {
				continue
			}
			var prod ast.Expr = ast.NewCall(target.fn, gen.angle)
			negate := c.Cmp(big.NewRat(-1, 1)) == 0
			if !negate && c.Cmp(big.NewRat(1, 1)) != 0 {
				prod = ast.NewMul(ast.NewNumberLiteral(c), prod)
			}
			for i := len(freeNum) - 1; i >= 0; i-- {
				prod = ast.NewMul(freeNum[i], prod)
			}
			if negate {
				prod = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: prod}
			}
			if len(freeDen) > 0 {
				divisor := freeDen[0]
				for _, f := range freeDen[1:] {
					divisor = ast.NewMul(divisor, f)
				}
				prod = ast.NewDiv(prod, divisor)
			}
			return prod, true
		}
	}
	return nil, false
}

// rewriteWeierstrassQuotients rewrites every whole quotient of expr that is a Weierstrass image.
// gensFor gives the candidate generators for a quotient's numerator and denominator.
func rewriteWeierstrassQuotients(expr ast.Expr, gensFor func(num, den ast.Expr) []tanGenerator) (ast.Expr, bool) {
	switch n := expr.(type) {
	case *ast.BinaryExpr:
		left, lc := rewriteWeierstrassQuotients(n.Left, gensFor)
		right, rc := rewriteWeierstrassQuotients(n.Right, gensFor)
		node := n
		changed := lc || rc
		if changed {
			node = &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}
		}
		if node.Op == ast.BinaryDiv {
			if gens := gensFor(node.Left, node.Right); len(gens) > 0 {
				if rewritten, ok := matchWeierstrassQuotient(node.Left, node.Right, gens); ok {
					return rewritten, true
				}
			}
		}
		return node, changed
	case *ast.UnaryExpr:
		inner, changed := rewriteWeierstrassQuotients(n.Expr, gensFor)
		if !changed {
			return expr, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, true
	case *ast.CallExpr:
		changed := false
		args := make([]ast.Expr, len(n.Args))
		for i, arg := range n.Args {
			rewritten, c := rewriteWeierstrassQuotients(arg, gensFor)
			args[i] = rewritten
			changed = changed || c
		}
		if !changed {
			return expr, false
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}, true
	default:
		return expr, false
	}
}

// replaceHalfAngleTanCallsText spells every tan(u/2) call of s, whose argument is written as a half
// angle u/2 of something other than baseVar, as ((sin(u))/(1+cos(u))). The call is found in the text
// (at an identifier boundary, with its matching parenthesis) and its argument is read from the
// parsed argument (tanFullAngle); only the call is replaced, so every other character of s,
// whitespace and grouping included, is untouched. The replacement is a single parenthesized atom,
// like the call it replaces, so it is valid wherever the call was.
func replaceHalfAngleTanCallsText(s, baseVar string) string {
	if !strings.Contains(s, "tan(") {
		return s
	}
	var b strings.Builder
	last := 0
	for i := 0; i+4 <= len(s); i++ {
		if s[i] != 't' || !strings.HasPrefix(s[i:], "tan(") || !hypTokenBoundaryBefore(s, i) {
			continue
		}
		closeIdx, ok := findMatchingParenEndForward(s, i+3)
		if !ok {
			continue
		}
		inner, errs := parser.Parse(s[i+4 : closeIdx])
		if len(errs) > 0 || inner == nil {
			continue
		}
		angle, halfLike := tanFullAngle(inner)
		if !halfLike || sameExprAST(angle, ast.NewVariable(baseVar)) {
			continue
		}
		// At an odd multiple of pi the divisor 1 + cos(angle) is exactly zero: tan(angle/2) is
		// at a pole, and the call stays as written (Ferratica-3cyz1).
		if trigPoleAtPiMultiple("tan", inner) {
			continue
		}
		angleText := formatExprRoundTrip(angle)
		b.WriteString(s[last:i])
		b.WriteString("((sin(" + angleText + "))/(1+cos(" + angleText + ")))")
		last = closeIdx + 1
		i = closeIdx
	}
	if last == 0 {
		return s
	}
	b.WriteString(s[last:])
	return b.String()
}
