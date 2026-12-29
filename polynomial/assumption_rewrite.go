package polynomial

import (
	"math/big"
	"strconv"
	"strings"

	"ferratica/ast"
)

// Simplification under assumptions (assume, --assume).
//
// The simplifier works in a differential field, where sqrt(x^2) and x are the same element, so its
// answer needs a certificate that it is the same function as the input (simplify_certificate.go).
// That certificate knows no assumption. Under x > 0 the answer x for sqrt(x^2) is right all the
// same, so the assumptions are used first, by the rules of assumptionRewriter, and what follows is
// certified against the rewritten input as it is without assumptions.
//
// Each rule is an identity of the principal values (Corless and Jeffrey, The Unwinding Number, pp.
// 28-31: the branch is -pi < arg <= pi) at every point that satisfies the assumptions, wherever the
// left side is defined:
//
//   - (P*R)^r = P^r*R^r for P >= 0 and any complex R (Theorem 3: arg(P*R) = arg(R));
//   - (u^m)^r = abs(u)^(m*r) for a real u and an even integer m, and abs(u) is u or -u where the
//     sign of u is known;
//   - u^(1/q) = s for a real s >= 0, and abs(s) for a real s and an even q, where s^q = u is
//     certified (assumptionRewriter.rootOf);
//   - log(exp(u)) = u for a real u, and log(P^s) = s*log(P) for P >= 0 and a real s;
//   - log(P*R) = log(P) + log(R) for P > 0 and any complex R, where that makes the answer shorter;
//   - (P^s)^t = P^(s*t) for P > 0 and a real s, and (u^s)^t = u^(s*t) for an integer t; exp(u) is a
//     power of e here;
//   - abs(P*R) = P*abs(R) for P >= 0, abs(P*R) = -P*abs(R) for P <= 0, and abs(u)^m = u^m for a
//     real u and an even integer m;
//   - sin(w + n*pi) = (-1)^n*sin(w) for an integer n, and so on (definite_integers.go).
//
// Whether a subexpression is real and which signs it can have is decided by the sign rules of the
// definite integrals (definite_facts.go). There every symbol is real; here a symbol is complex until
// an assumption says that it is real (dfEnv.complexSymbols), as it is without assumptions.

// assumptionRewriter applies the rules to parsed expressions under the assumptions that were in
// force when it was made. It does not read the registry afterwards.
type assumptionRewriter struct {
	v     *dfEnv
	known map[string]assumptionSign
	roots map[string]ast.Expr // the results of rootOf, nil for none
	// splitLogs writes the logarithm of a product as a sum.
	splitLogs bool
}

// assumptionSign is what is known of a value: whether it is real, and then its possible signs.
type assumptionSign struct {
	real  bool
	signs int
}

// atLeastZero reports whether the value is known to be real and not negative.
func (s assumptionSign) atLeastZero() bool { return s.real && s.signs&dfNeg == 0 }

// atMostZero reports whether the value is known to be real and not positive.
func (s assumptionSign) atMostZero() bool { return s.real && s.signs&dfPos == 0 }

// assumptionQueryWork bounds the work of one question to the sign rules. A question that needs more
// is not answered, and the rule that asked it is not used.
const assumptionQueryWork = 400000

func newAssumptionRewriter() *assumptionRewriter {
	v := newAssumptionEnv()
	dfTry(v.knowAssumptions)
	return &assumptionRewriter{v: v, known: map[string]assumptionSign{}, roots: map[string]ast.Expr{}}
}

// ask runs f on the sign rules. It reports false when they cannot analyse the expression.
func (w *assumptionRewriter) ask(f func()) bool {
	w.v.work, w.v.depth, w.v.chain = dfWorkLimit-assumptionQueryWork, 0, 0
	_, ok := dfTry(f)
	return ok
}

// sign is what the assumptions say about the value of e.
func (w *assumptionRewriter) sign(e ast.Expr) assumptionSign {
	key := ast.Format(e)
	if s, ok := w.known[key]; ok {
		return s
	}
	out := assumptionSign{signs: dfSome}
	w.ask(func() {
		u := w.v.fromAST(e)
		if w.v.isReal(u) {
			out = assumptionSign{true, dfSome}
			out.signs = w.v.signSet(u)
		}
	})
	w.known[key] = out
	return out
}

// rewrite applies the rules bottom-up.
func (w *assumptionRewriter) rewrite(e ast.Expr) ast.Expr {
	return mapExprAST(e, w.node)
}

// node applies the rules to one node whose children are rewritten.
func (w *assumptionRewriter) node(e ast.Expr) ast.Expr {
	if base, r, ok := assumptionRoot(e); ok {
		return w.power(e, base, r)
	}
	if n, ok := e.(*ast.BinaryExpr); ok {
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			return w.reciprocalArctan(n)
		case ast.BinaryPow:
			return w.powerOfPower(n)
		case ast.BinaryMul, ast.BinaryDiv:
			return w.joinSigns(n)
		}
	}
	if n, ok := e.(*ast.CallExpr); ok && n.Callee != nil && len(n.Args) == 1 {
		u := n.Args[0]
		switch strings.ToLower(n.Callee.Name) {
		case "abs":
			return w.abs(u)
		case "sign", "sgn":
			return w.signum(e, u)
		case "log", "ln":
			if arg, ok := assumptionExpArg(u); ok && w.sign(arg).real {
				return arg
			}
			return w.log(e, u)
		case "sin", "cos", "tan", "cot", "sec", "csc", "exp":
			return w.wholeTurns(e)
		case "floor", "ceil", "ceiling", "round", "trunc":
			if w.isInteger(u) {
				return u
			}
		}
	}
	return e
}

// reciprocalArctan joins arctan(u) + arctan(1/u) = pi/2 for u > 0 and -pi/2 for u < 0, for the two terms of a sum with the same sign.
// Both sides have the derivative 0 on each half line, and at u = ±1 the value is ±pi/2.
func (w *assumptionRewriter) reciprocalArctan(e *ast.BinaryExpr) ast.Expr {
	argument := func(t ast.Expr) ast.Expr {
		if c, ok := t.(*ast.CallExpr); ok && len(c.Args) == 1 && certificateName(c) == "arctan" {
			return c.Args[0]
		}
		return nil
	}
	rest, last := ast.Expr(nil), e.Left // e = rest + last ± right
	if sum, ok := e.Left.(*ast.BinaryExpr); ok && sum.Op == e.Op {
		rest, last = sum.Left, sum.Right
	} else if e.Op == ast.BinarySub {
		return e
	}
	u, v := argument(last), argument(e.Right)
	if u == nil || v == nil || !simplifyCertified(ast.NewMul(u, v), ast.NewInteger(big.NewInt(1))) {
		return e
	}
	s := w.sign(u)
	if !s.real || s.signs != dfPos && s.signs != dfNeg {
		return e
	}
	quarter := ast.Expr(ast.NewDiv(&ast.Symbol{Name: "pi"}, ast.NewInteger(big.NewInt(2))))
	if s.signs == dfNeg {
		quarter = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: quarter}
	}
	if rest == nil {
		return quarter
	}
	return &ast.BinaryExpr{Op: e.Op, Left: rest, Right: quarter}
}

// isInteger reports whether e is a polynomial in symbols that stand for an integer.
func (w *assumptionRewriter) isInteger(e ast.Expr) bool {
	integer := false
	if len(w.v.integerNames) > 0 {
		w.ask(func() { integer = w.v.isIntegerForm(w.v.fromAST(e)) })
	}
	return integer
}

// wholeTurns is the trigonometric function or the exponential e without the integer multiples of its
// half period in the argument. An argument without a symbol that stands for an integer is left alone.
func (w *assumptionRewriter) wholeTurns(e ast.Expr) ast.Expr {
	name, unit, turn := "exp", dfOneForm, int64(2)
	arg, isExp := assumptionExpArg(e)
	if !isExp {
		n := e.(*ast.CallExpr)
		name, arg = strings.ToLower(n.Callee.Name), n.Args[0]
	}
	switch name {
	case "tan", "cot":
		turn = 1
	case "exp":
		unit = dfImagUnit
	}
	out := e
	w.ask(func() {
		if rest, parity, ok := w.v.takeWholeTurns(w.v.fromAST(arg), unit, turn); ok {
			out = w.v.toAST(w.v.mul2(parity, w.v.call(name, []*dfForm{rest})))
		}
	})
	return out
}

// powerOfPower is e = base^t: a power of a power, a power of abs(u), or a sign (-1)^t.
func (w *assumptionRewriter) powerOfPower(e *ast.BinaryExpr) ast.Expr {
	if _, ok := assumptionExpArg(e); ok {
		return w.wholeTurns(e)
	}
	r, rational := asRatDefinite(e.Right)
	if rational && r.IsInt() && r.Num().Bit(0) == 0 {
		if base, ok := w.withoutSigns(e.Left); ok {
			return ast.NewPower(base, e.Right)
		}
	}
	if assumptionIsMinusOne(e.Left) && !rational {
		return w.minusOnePower(e)
	}
	whole := rational && r.IsInt()
	if u, ok := assumptionExpArg(e.Left); ok && !whole && (w.isInteger(e.Right) || w.sign(u).real) {
		return w.wholeTurns(ast.NewCall("exp", tidyMulAll([]ast.Expr{u, e.Right})))
	}
	base, inner := e.Left, ast.Expr(nil)
	if b, q, ok := assumptionRoot(base); ok {
		base, inner = b, ast.NewNumberLiteral(q)
	} else if p, ok := base.(*ast.BinaryExpr); ok && p.Op == ast.BinaryPow {
		base, inner = p.Left, p.Right
	}
	if inner == nil {
		return e
	}
	if _, number := asRatDefinite(inner); number && rational {
		return e // (x^2)^3 is the simplifier's
	}
	if s := w.sign(base); !(s.atLeastZero() && s.signs&dfNil == 0 && w.sign(inner).real) && !whole && !w.isInteger(e.Right) {
		return e
	}
	out := ast.NewPower(base, tidyMulAll([]ast.Expr{inner, e.Right}))
	if assumptionIsMinusOne(base) {
		return w.minusOnePower(out)
	}
	return out
}

// withoutSigns is a product without the factor -1 and with u for abs(u), u real: it has the same even
// powers. ok is false when there is nothing to change.
func (w *assumptionRewriter) withoutSigns(e ast.Expr) (out ast.Expr, ok bool) {
	var fs []assumptionFactor
	for _, f := range assumptionFactors(e) {
		if f.e.IsInt() {
			if assumptionIsMinusOne(f.base) {
				ok = true
				continue
			}
			if u, isAbs := assumptionAbsArg(f.base); isAbs && w.sign(u).real {
				ok = true
				f.base = u
			}
		}
		fs = append(fs, f)
	}
	if !ok {
		return e, false
	}
	return assumptionProduct(fs), true
}

func assumptionIsMinusOne(e ast.Expr) bool {
	r, ok := asRatDefinite(e)
	return ok && r.Cmp(big.NewRat(-1, 1)) == 0
}

// minusOnePower is e = (-1)^t for an integer t in its normal form, and e for any other t.
func (w *assumptionRewriter) minusOnePower(e ast.Expr) ast.Expr {
	t := e.(*ast.BinaryExpr).Right
	if !w.isInteger(t) {
		return e
	}
	out := e
	w.ask(func() { out = w.v.toAST(w.v.parity(w.v.fromAST(t))) })
	return out
}

// assumptionSignExponent is t for (-1)^t with an integer t that is not a number.
func (w *assumptionRewriter) assumptionSignExponent(e ast.Expr) (ast.Expr, bool) {
	n, ok := e.(*ast.BinaryExpr)
	if !ok || n.Op != ast.BinaryPow || !assumptionIsMinusOne(n.Left) || !w.isInteger(n.Right) {
		return nil, false
	}
	return n.Right, true
}

// joinSigns multiplies the factors (-1)^s*(-1)^t of a product to one, also those below the fraction
// bar.
func (w *assumptionRewriter) joinSigns(e *ast.BinaryExpr) ast.Expr {
	if len(w.v.integerNames) == 0 {
		return e
	}
	var signs, others []assumptionFactor
	changed := false
	for _, f := range assumptionFactors(e) {
		if _, ok := w.assumptionSignExponent(f.base); ok && f.e.IsInt() {
			changed = changed || len(signs) > 0 || f.e.Cmp(dfOneRat) != 0
			signs = append(signs, f)
			continue
		}
		others = append(others, f)
	}
	if !changed {
		return e
	}
	var sign ast.Expr
	if !w.ask(func() {
		u := dfOneForm
		for _, f := range signs {
			if f.e.Num().Bit(0) == 1 {
				u = w.v.mul2(u, w.v.fromAST(f.base))
			}
		}
		sign = w.v.toAST(u)
	}) {
		return e
	}
	return assumptionProduct(append([]assumptionFactor{{sign, dfOneRat}}, others...))
}

// log is the call e = log(u): the exponent of a power is taken out, and with splitLogs the logarithm of
// a product is a sum.
func (w *assumptionRewriter) log(e, u ast.Expr) ast.Expr {
	if n, ok := u.(*ast.BinaryExpr); ok && n.Op == ast.BinaryPow {
		if _, rational := asRatDefinite(n.Right); !rational {
			if w.sign(n.Left).atLeastZero() && w.sign(n.Right).real {
				return ast.NewMul(n.Right, ast.NewCall("log", n.Left))
			}
			return e
		}
	}
	factors := assumptionFactors(u)
	var terms []ast.Expr
	var kept []assumptionFactor
	flipped := false
	for _, f := range factors {
		size, flips, known := w.size(f)
		if !known || !assumptionHasSymbol(f.base) {
			kept = append(kept, f)
			continue
		}
		if _, isAbs := assumptionAbsArg(size); isAbs && !sameExprAST(size, f.base) {
			kept = append(kept, f)
			continue
		}
		flipped = flipped != flips
		log := ast.Expr(ast.NewCall("log", size))
		if n, ok := size.(*ast.BinaryExpr); ok && n.Op == ast.BinaryPow {
			log = w.log(log, size)
		} else if arg, ok := assumptionExpArg(size); ok && w.sign(arg).real {
			log = arg
		}
		if f.e.Cmp(dfOneRat) != 0 {
			log = ast.NewMul(ast.NewNumberLiteral(f.e), log)
		}
		terms = append(terms, log)
	}
	if len(terms) == 0 || flipped {
		return e
	}
	if len(factors) == 1 {
		if factors[0].e.Cmp(dfOneRat) == 0 {
			return e
		}
		return terms[0]
	}
	if !w.splitLogs {
		return e
	}
	if len(kept) > 0 {
		terms = append(terms, ast.NewCall("log", assumptionProduct(kept)))
	}
	sum := terms[0]
	for _, t := range terms[1:] {
		sum = ast.NewAdd(sum, t)
	}
	return sum
}

// abs is abs(u). The factors of u whose sign is known are taken out.
func (w *assumptionRewriter) abs(u ast.Expr) ast.Expr {
	switch s := w.sign(u); {
	case s.atLeastZero():
		return u
	case s.atMostZero():
		return assumptionNegate(u)
	}
	var pulled, kept, numbers []assumptionFactor
	for _, f := range assumptionFactors(u) {
		if _, ok := w.assumptionSignExponent(f.base); ok {
			pulled = append(pulled, assumptionFactor{ratLiteral(1), dfOneRat})
			continue
		}
		if q, number := asRatDefinite(f.base); number {
			numbers = append(numbers, assumptionFactor{ast.NewNumberLiteral(new(big.Rat).Abs(q)), f.e})
			continue
		}
		size, _, known := w.size(f)
		if _, isAbs := assumptionAbsArg(size); !known || isAbs && !f.e.IsInt() {
			kept = append(kept, f)
			continue
		}
		pulled = append(pulled, w.sizePower(size, f.e)...)
	}
	if len(pulled) == 0 {
		return ast.NewCall("abs", u)
	}
	out := assumptionProduct(append(numbers, pulled...))
	if len(kept) == 0 {
		return out
	}
	return tidyMulAll([]ast.Expr{out, ast.NewCall("abs", assumptionProduct(kept))})
}

// signum is the call e = sign(u).
func (w *assumptionRewriter) signum(e, u ast.Expr) ast.Expr {
	if s := w.sign(u); s.real {
		switch s.signs {
		case dfPos:
			return ratLiteral(1)
		case dfNil:
			return ratLiteral(0)
		case dfNeg:
			return ratLiteral(-1)
		}
	}
	return e
}

// assumptionFactor is a factor base^e of a product, with a rational exponent.
type assumptionFactor struct {
	base ast.Expr
	e    *big.Rat
}

// assumptionFactors writes e as a product of powers. Only integer exponents are taken into a product,
// where (a*b)^n = a^n*b^n and (a^r)^n = a^(r*n) hold for all complex values.
func assumptionFactors(e ast.Expr) []assumptionFactor {
	var out []assumptionFactor
	at := map[string]int{}
	add := func(base ast.Expr, x *big.Rat) {
		key := ast.Format(base)
		if i, ok := at[key]; ok {
			out[i].e = new(big.Rat).Add(out[i].e, x)
			return
		}
		at[key] = len(out)
		out = append(out, assumptionFactor{base, x})
	}
	var walk func(e ast.Expr, x *big.Rat)
	walk = func(e ast.Expr, x *big.Rat) {
		switch n := e.(type) {
		case *ast.UnaryExpr:
			if n.Op == ast.UnaryMinus && x.IsInt() {
				if x.Num().Bit(0) == 1 {
					add(ratLiteral(-1), dfOneRat)
				}
				walk(n.Expr, x)
				return
			}
		case *ast.BinaryExpr:
			if !x.IsInt() {
				break
			}
			switch n.Op {
			case ast.BinaryMul:
				walk(n.Left, x)
				walk(n.Right, x)
				return
			case ast.BinaryDiv:
				walk(n.Left, x)
				walk(n.Right, new(big.Rat).Neg(x))
				return
			case ast.BinaryPow:
				if r, ok := asRatDefinite(n.Right); ok {
					walk(n.Left, new(big.Rat).Mul(r, x))
					return
				}
			}
		case *ast.CallExpr:
			if n.Callee != nil && len(n.Args) == 1 && x.IsInt() {
				switch strings.ToLower(n.Callee.Name) {
				case "sqrt":
					walk(n.Args[0], new(big.Rat).Mul(dfHalfRat, x))
					return
				case "cbrt":
					walk(n.Args[0], new(big.Rat).Mul(big.NewRat(1, 3), x))
					return
				}
			}
		}
		add(e, x)
	}
	walk(e, dfOneRat)
	kept := out[:0]
	for _, f := range out {
		if f.e.Sign() != 0 {
			kept = append(kept, f)
		}
	}
	return kept
}

// assumptionPower is base^e, written with sqrt and without a power 1.
func assumptionPower(base ast.Expr, e *big.Rat) ast.Expr { return dfPowerAST(base, e) }

// assumptionProduct multiplies factors, those with a negative exponent below one fraction bar.
func assumptionProduct(fs []assumptionFactor) ast.Expr {
	var num, den []ast.Expr
	for _, f := range fs {
		if f.e.Sign() < 0 {
			den = append(den, assumptionPower(f.base, new(big.Rat).Neg(f.e)))
		} else {
			num = append(num, assumptionPower(f.base, f.e))
		}
	}
	if len(num) == 0 {
		num = append(num, ratLiteral(1))
	}
	if len(den) == 0 {
		return tidyMulAll(num)
	}
	return ast.NewDiv(tidyMulAll(num), tidyMulAll(den))
}

// assumptionNegate is -e, with a difference turned round.
func assumptionNegate(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n.Value != nil {
			return ast.NewNumberLiteral(new(big.Rat).Neg(n.Value))
		}
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			return n.Expr
		}
	case *ast.BinaryExpr:
		if n.Op == ast.BinarySub {
			return ast.NewSub(n.Right, n.Left)
		}
	}
	return negateExpr(e)
}

// power is e = base^r for a rational r that is not an integer. The factors of the base whose sign is
// known, and the even powers of real factors, are taken out of the power where they leave it with an
// integer exponent; one factor alone also where that gives a root of lower index.
func (w *assumptionRewriter) power(e, base ast.Expr, r *big.Rat) ast.Expr {
	if n, ok := base.(*ast.BinaryExpr); ok && n.Op == ast.BinaryPow {
		if out := w.powerOfPower(&ast.BinaryExpr{Op: ast.BinaryPow, Left: base, Right: ast.NewNumberLiteral(r)}); !sameExprAST(out, ast.NewPower(base, ast.NewNumberLiteral(r))) {
			return out
		}
	}
	factors := assumptionFactors(base)
	var pulled, kept []assumptionFactor
	negative := false
	for _, f := range factors {
		if _, number := asRatDefinite(f.base); number {
			kept = append(kept, f)
			continue
		}
		size, flips, known := w.size(f)
		if !known {
			kept = append(kept, f)
			continue
		}
		total := new(big.Rat).Mul(f.e, r) // (size^e)^r = size^(e*r) for size >= 0
		_, isAbs := assumptionAbsArg(size)
		if !total.IsInt() && (len(factors) > 1 || isAbs || total.Denom().Cmp(r.Denom()) >= 0) {
			kept = append(kept, f)
			continue
		}
		pulled = append(pulled, w.sizePower(size, total)...)
		negative = negative != flips
	}
	if len(pulled) == 0 {
		if s := w.rootOf(base, r); s != nil {
			return s
		}
		return e
	}
	if negative {
		kept = append([]assumptionFactor{{ratLiteral(-1), dfOneRat}}, kept...)
	}
	out := assumptionProduct(pulled)
	if len(kept) == 0 {
		return out
	}
	rest := assumptionProduct(kept)
	root := w.rootOf(rest, r)
	if root == nil {
		root = assumptionPower(rest, r)
	}
	return ast.NewMul(out, root)
}

// size writes a factor b^e that is real as size^e or, with flips, -size^e, where size >= 0.
func (w *assumptionRewriter) size(f assumptionFactor) (size ast.Expr, flips, ok bool) {
	s := w.sign(f.base)
	even := f.e.IsInt() && f.e.Num().Bit(0) == 0
	switch {
	case s.atLeastZero():
		return f.base, false, true
	case s.atMostZero() && f.e.IsInt():
		return assumptionNegate(f.base), !even, true
	case s.real && even:
		return ast.NewCall("abs", f.base), false, true
	}
	return nil, false, false
}

// sizePower is size^e. An even power of abs(u) is one of u for a real u.
func (w *assumptionRewriter) sizePower(size ast.Expr, e *big.Rat) []assumptionFactor {
	if e.Sign() == 0 {
		return nil
	}
	if u, ok := assumptionAbsArg(size); ok && e.IsInt() && e.Num().Bit(0) == 0 && w.sign(u).real {
		size = u
	}
	return []assumptionFactor{{size, e}}
}

// assumptionAbsArg is u for abs(u).
func assumptionAbsArg(e ast.Expr) (ast.Expr, bool) {
	c, ok := e.(*ast.CallExpr)
	if !ok || c.Callee == nil || len(c.Args) != 1 || !strings.EqualFold(c.Callee.Name, "abs") {
		return nil, false
	}
	return c.Args[0], true
}

// assumptionExpArg is u for exp(u) and e^u.
func assumptionExpArg(e ast.Expr) (ast.Expr, bool) {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 && strings.EqualFold(n.Callee.Name, "exp") {
			return n.Args[0], true
		}
	case *ast.BinaryExpr:
		if s, ok := n.Left.(*ast.Symbol); ok && n.Op == ast.BinaryPow && s.Name == "e" {
			return n.Right, true
		}
	}
	return nil, false
}

// rootOf is u^r for r = p/q without the radical, or nil. The simplifier proposes a value s of
// u^(1/q); s^q = u is certified without assumptions. For a real s >= 0 the principal root is then s,
// and for a real s and an even q it is abs(s).
func (w *assumptionRewriter) rootOf(u ast.Expr, r *big.Rat) ast.Expr {
	if !r.Denom().IsInt64() || r.Denom().Int64() > 64 || !assumptionIsSum(u) {
		return nil
	}
	q := r.Denom().Int64()
	key := r.RatString() + ":" + ast.Format(u)
	if s, ok := w.roots[key]; ok {
		return s
	}
	w.roots[key] = nil
	radical := assumptionPower(u, big.NewRat(1, q))
	var text string
	var err error
	withoutAnyAssumption(func() { text, err = SimplifyString(ast.Format(radical), simplifyVariable(radical)) })
	if err != nil {
		return nil
	}
	s, err := parseStandaloneExpr(text)
	if err != nil || !simplifyCertified(ast.NewPower(s, ratLiteral(q)), u) || simplifyCertified(s, radical) {
		return nil
	}
	size := s
	switch known := w.sign(s); {
	case known.atLeastZero():
	case known.real && q%2 == 0:
		size = w.abs(s)
	default:
		return nil
	}
	w.roots[key] = assumptionPower(size, new(big.Rat).SetInt(r.Num()))
	return w.roots[key]
}

// assumptionIsSum reports whether a sum stands among the factors of e: a radicand without one is a
// product, which assumptionRewriter.power has taken apart.
func assumptionIsSum(e ast.Expr) bool {
	for _, f := range assumptionFactors(e) {
		if n, ok := f.base.(*ast.BinaryExpr); ok && (n.Op == ast.BinaryAdd || n.Op == ast.BinarySub) {
			return true
		}
	}
	return false
}

// simplifyVariable is the variable an expression is simplified in: x or the first symbol under a
// function or radical, then x or the first of all symbols.
func simplifyVariable(e ast.Expr) string {
	all, inside, err := ExprSymbolsString(ast.Format(e))
	if err != nil {
		return "x"
	}
	return simplifyVariableOf(all, inside)
}

func simplifyVariableOf(all, inside []string) string {
	for _, list := range [][]string{inside, all} {
		if len(list) == 0 {
			continue
		}
		for _, s := range list {
			if s == "x" {
				return s
			}
		}
		return list[0]
	}
	return "x"
}

// split is e with its roots written apart, for a comparison: the radicand is factored over Q, each
// factor with a known sign becomes a root of its own, and only what is left stays under one root.
func (w *assumptionRewriter) split(e ast.Expr) ast.Expr {
	return mapExprAST(e, func(e ast.Expr) ast.Expr {
		base, r, ok := assumptionRoot(e)
		if !ok {
			return e
		}
		var pulled, kept []assumptionFactor
		negative := false
		for _, f := range assumptionFactors(assumptionFactorize(base)) {
			if q, number := asRatDefinite(f.base); number && (q.Sign() > 0 || q.Sign() < 0 && f.e.IsInt()) {
				if q.Sign() < 0 && f.e.Num().Bit(0) == 1 {
					negative = !negative
				}
				pulled = append(pulled, assumptionFactor{ast.NewNumberLiteral(new(big.Rat).Abs(q)), new(big.Rat).Mul(f.e, r)})
				continue
			}
			size, flips, known := w.size(f)
			if !known {
				kept = append(kept, f)
				continue
			}
			pulled = append(pulled, w.sizePower(size, new(big.Rat).Mul(f.e, r))...)
			negative = negative != flips
		}
		if len(pulled) == 0 {
			return e
		}
		if negative {
			kept = append([]assumptionFactor{{ratLiteral(-1), dfOneRat}}, kept...)
		}
		if len(kept) == 0 {
			return assumptionProduct(pulled)
		}
		return ast.NewMul(assumptionProduct(pulled), assumptionPower(assumptionProduct(kept), r))
	})
}

// assumptionRoot reads e as base^r with a rational r that is not an integer.
func assumptionRoot(e ast.Expr) (base ast.Expr, r *big.Rat, ok bool) {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if r, rational := asRatDefinite(n.Right); rational && !r.IsInt() {
				return n.Left, r, true
			}
		}
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 {
			switch strings.ToLower(n.Callee.Name) {
			case "sqrt":
				return n.Args[0], dfHalfRat, true
			case "cbrt":
				return n.Args[0], big.NewRat(1, 3), true
			}
		}
	}
	return nil, nil, false
}

// assumptionFactorSize bounds the polynomials that are factored: the degree of the univariate image that
// the factorizer works on (spKroneckerImage), M^n for n symbols and degrees below M.
const assumptionFactorSize = 100

func assumptionFactorable(e ast.Expr) bool {
	f, err := spFractionFromAST(e, spPolynomialLeaf(newSpGens()))
	if err != nil {
		return false
	}
	for _, p := range []*spPoly{f.num, f.den} {
		_, degrees := spVarDegrees(p)
		m, size := 2, 1
		for _, d := range degrees {
			m = max(m, d+1)
		}
		for range degrees {
			if size *= m; size > assumptionFactorSize {
				return false
			}
		}
	}
	return true
}

// assumptionFactorize factors e over Q as a rational function of its symbols, function values and
// roots, or returns e.
func assumptionFactorize(e ast.Expr) ast.Expr {
	kernels := map[string]string{}
	values := map[string]ast.Expr{}
	var abstract func(e ast.Expr) ast.Expr
	abstract = func(e ast.Expr) ast.Expr {
		switch n := e.(type) {
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: abstract(n.Expr)}
		case *ast.BinaryExpr:
			if n.Op != ast.BinaryPow {
				return &ast.BinaryExpr{Op: n.Op, Left: abstract(n.Left), Right: abstract(n.Right)}
			}
			if r, ok := asRatDefinite(n.Right); ok && r.IsInt() {
				return ast.NewPower(abstract(n.Left), ast.NewNumberLiteral(r))
			}
		case *ast.NumberLiteral, *ast.Symbol:
			return e
		}
		key := ast.Format(e)
		name, ok := kernels[key]
		if !ok {
			name = "assumptionKernel" + strconv.Itoa(len(kernels))
			kernels[key], values[name] = name, e
		}
		return ast.NewVariable(name)
	}
	polynomial := abstract(e)
	if !assumptionFactorable(polynomial) {
		return e
	}
	res, err := FactorExprString(ast.Format(polynomial))
	if err != nil {
		return e
	}
	out, err := parseStandaloneExpr(res.Text)
	if err != nil {
		return e
	}
	return mapExprAST(out, func(e ast.Expr) ast.Expr {
		if s, ok := e.(*ast.Symbol); ok && values[s.Name] != nil {
			return values[s.Name]
		}
		return e
	})
}

// same reports whether the two expressions are known to be equal at every point that satisfies the
// assumptions: by the certificate, by their normal forms (definite_form.go), or by the certificate
// after the roots of both are split.
func (w *assumptionRewriter) same(a, b ast.Expr) bool {
	equal := simplifyCertified(a, b)
	if !equal {
		w.ask(func() { equal = w.v.sub(w.v.fromAST(a), w.v.fromAST(b)).isZero() })
	}
	if equal || len(ast.Format(a))+len(ast.Format(b)) > assumptionSplitLength {
		return equal
	}
	return simplifyCertified(w.split(a), w.split(b))
}

// assumptionSplitLength bounds the text of the two expressions whose roots are split.
const assumptionSplitLength = 1200

// simplifyWithAssumptions simplifies parsed under the assumptions in force. fieldAnswer is the answer
// of the differential field, or "" for none. It is returned when it is shown to be the same function
// at every point that satisfies the assumptions and the rules have nothing to add to it. Otherwise the
// shortest of the simplifications found by the rules and with a certificate is.
func simplifyWithAssumptions(parsed ast.Expr, fieldAnswer string) string {
	w := newAssumptionRewriter()
	var out string
	withoutAnyAssumption(func() { out = w.simplify(parsed, fieldAnswer) })
	return out
}

// assumptionRounds bounds how often the rules are applied to what the simplifier returns.
const assumptionRounds = 3

func (w *assumptionRewriter) simplify(parsed ast.Expr, fieldAnswer string) string {
	input := w.rewrite(parsed)
	ruled := !sameExprAST(input, parsed) // whether a rule was used
	best := ""
	offer := func(text string) { // the first of the shortest is kept
		if ruled {
			text = TidyDisplayString(assumptionFoldPowers(text))
		}
		if best == "" || len(text) < len(best) {
			best = text
		}
	}
	field, err := parseStandaloneExpr(fieldAnswer)
	split := w.logarithmsSplit(input)
	if fieldAnswer != "" && err == nil && w.unbroken(field, input) && w.same(input, field) {
		settled := w.rewrite(field)
		if sameExprAST(settled, field) {
			if !ruled && (split == "" || len(split) >= len(fieldAnswer)) {
				return fieldAnswer
			}
			best = fieldAnswer
		} else {
			ruled = true
			offer(ast.Format(settled))
		}
	}
	for i, at := 0, input; i < assumptionRounds; i++ {
		text, err := simplifyCertifiedText(ast.Format(at), at)
		if err != nil {
			break
		}
		out, err := parseStandaloneExpr(text)
		if err != nil || !w.unbroken(out, input) {
			break
		}
		offer(text)
		next := w.rewrite(out)
		if sameExprAST(next, out) || sameExprAST(next, at) {
			break
		}
		ruled = true
		offer(ast.Format(next))
		at = next
	}
	if split != "" && len(split) < len(best) {
		ruled = true
		offer(split)
	}
	if ruled || best == "" {
		offer(ast.Format(input))
		if flat, _, err := ExpandFlatString(best); err == nil {
			offer(flat)
		}
	}
	return best
}

// logarithmsSplit simplifies e with the logarithms of products written as sums. It returns "" when
// there are none.
func (w *assumptionRewriter) logarithmsSplit(e ast.Expr) string {
	w.splitLogs = true
	apart := w.rewrite(e)
	w.splitLogs = false
	if sameExprAST(apart, e) {
		return ""
	}
	text, err := simplifyCertifiedText(ast.Format(apart), apart)
	if err != nil {
		return ""
	}
	return text
}

// unbroken reports that e holds no quotient that the integers spoil, beside those of the input: the
// simplifier writes sin(u) and cos(u) with sin(u)/(1 + cos(u)), which is 0/0 at u = pi. For a real u
// that is one point among many, but for u = n*pi/2 it is every fourth integer.
func (w *assumptionRewriter) unbroken(e, input ast.Expr) bool {
	if len(w.v.integerNames) == 0 {
		return true
	}
	have := w.integerDivisors(input)
	for d := range w.integerDivisors(e) {
		if !have[d] {
			return false
		}
	}
	return true
}

// integerDivisors is the set of the divisors in e with a trigonometric function of a symbol that stands
// for an integer. A tangent counts as one.
func (w *assumptionRewriter) integerDivisors(e ast.Expr) map[string]bool {
	out := map[string]bool{}
	check := func(den ast.Expr) {
		mapExprAST(den, func(e ast.Expr) ast.Expr {
			if n, call := e.(*ast.CallExpr); call && n.Callee != nil {
				switch strings.ToLower(n.Callee.Name) {
				case "sin", "cos", "tan", "cot", "sec", "csc":
					for name := range w.v.integerNames {
						if exprContainsSymbol(n, name) {
							out[ast.Format(den)] = true
						}
					}
				}
			}
			return e
		})
	}
	mapExprAST(e, func(e ast.Expr) ast.Expr {
		switch n := e.(type) {
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryDiv {
				check(n.Right)
			} else if r, rational := asRatDefinite(n.Right); n.Op == ast.BinaryPow && rational && r.Sign() < 0 {
				check(n.Left)
			}
		case *ast.CallExpr:
			if n.Callee != nil && (strings.EqualFold(n.Callee.Name, "tan") || strings.EqualFold(n.Callee.Name, "cot")) {
				check(n)
			}
		}
		return e
	})
	return out
}

// assumptionFoldPowers evaluates the integer powers of numbers in the text of an expression.
func assumptionFoldPowers(text string) string {
	e, err := parseStandaloneExpr(text)
	if err != nil {
		return text
	}
	folded := mapExprAST(e, func(e ast.Expr) ast.Expr {
		n, ok := e.(*ast.BinaryExpr)
		if !ok || n.Op != ast.BinaryPow {
			return e
		}
		base, number := n.Left.(*ast.NumberLiteral)
		r, rational := asRatDefinite(n.Right)
		if !number || base.Value == nil || !rational || !r.IsInt() || r.Sign() < 0 || r.Cmp(big.NewRat(16, 1)) > 0 {
			return e
		}
		out := big.NewRat(1, 1)
		for i := int64(0); i < r.Num().Int64(); i++ {
			out.Mul(out, base.Value)
		}
		return ast.NewNumberLiteral(out)
	})
	if sameExprAST(folded, e) {
		return text
	}
	return ast.Format(folded)
}

// assumptionHasSymbol reports whether a symbol other than a constant such as pi stands in e.
func assumptionHasSymbol(e ast.Expr) bool {
	names := map[string]bool{}
	collectSymbolNames(e, names)
	for name := range names {
		if _, constant := IsBuiltinConstantName(name); !constant {
			return true
		}
	}
	return false
}
