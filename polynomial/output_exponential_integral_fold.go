package polynomial

// Shi/Chi display of exponential-integral pairs (Ferratica-3i86i).
//
// The exp-carrier routes integrate sinh(u)*u'/u and cosh(u)*u'/u through e^(+-u), so their answers
// carry Ei(u) and Ei(-u) side by side: sinh(x)/x printed (1/2)*Ei(x) - (1/2)*Ei(-x) where RUBI, and
// most references, write Shi(x). This file folds every such pair of an antiderivative into Shi/Chi.
//
// Source: NIST Handbook of Mathematical Functions, Chapter 6 (in the repo as "CAS New Math Sources/
// Advanced special-function universe/NIST/NIST handbook of mathematical functions.md"):
//
//	6.2.15  Shi(z) = integral_0^z sinh t / t dt                      (entire and odd)
//	6.2.16  Chi(z) = gamma + ln z + integral_0^z (cosh t - 1)/t dt  (principal ln, cut on (-inf,0])
//	6.5.3   (Ei(x) + E1(x))/2 = Shi(x),   6.5.4  (Ei(x) - E1(x))/2 = Chi(x),   x > 0
//	6.2.6   Ei(-x) = -E1(x),  x > 0
//
// so Shi(x) = (Ei(x) - Ei(-x))/2 and Chi(x) = (Ei(x) + Ei(-x))/2 on the positive real axis. Off it
// they hold only up to a locally constant term. Continuing 6.6.1 to complex z with the principal log
// (as cmplxEi does), Ei(z) = gamma + ln z + sum z^n/(n!*n), and summing the even and odd parts,
//
//	Ei(z) - Ei(-z) = 2*Shi(z) + (ln z - ln(-z)),   Ei(z) + Ei(-z) = 2*Chi(z) - (ln z - ln(-z)),
//
// where ln z - ln(-z) is +i*pi above the real axis and -i*pi below it (6.4.5 is the same jump for
// Chi). Both sides have the same derivative wherever both are analytic,
//
//	D[c*(Ei(u) -+ Ei(-u))] = c*(e^u -+ e^(-u))*D(u)/u = D[2*c*Shi(u)] resp. D[2*c*Chi(u)],
//
// so for a coefficient c that does not depend on the variable the difference c*(+-i*pi) is locally
// constant and the fold is exact AS AN ANTIDERIVATIVE (Corless-Jeffrey 1996, p.28: a locally
// constant correction is invisible to D). It is not an identity of functions, so it is applied only
// to the public text of an integration outcome (publicIntegrationText), never to simplify/diff output
// and never to the strings routes exchange internally: those keep Ei, which the field builder adjoins
// and the routes re-parse. A coefficient that depends on the variable keeps its Ei pair.
//
// The general pair. With c1, c2 free of the variable,
//
//	c1*Ei(u) + c2*Ei(-u) = (c1 - c2)*Shi(u) + (c1 + c2)*Chi(u)   (up to the same constant),
//
// so (3/2)*Ei(x) - (1/2)*Ei(-x) prints as 2*Shi(x) + Chi(x). The shifted family sinh(a+b*x)/(c+d*x)
// gives c1 = r*E*e^k and c2 = s*E*e^(-k) with k = a - b*c/d. When s = -r, c1 - c2 = 2*r*E*cosh(k) and
// c1 + c2 = 2*r*E*sinh(k); when s = r the two swap (cosh z = (e^z + e^-z)/2, sinh z = (e^z - e^-z)/2,
// NIST 4.28.1-4.28.2). Any other s keeps the pair as it is. The sign of u is chosen so that its
// leading coefficient is positive (Shi(x), not -Shi(-x)); k keeps the sign it has in the cofactor of
// Ei(u) (a - b*c/d, as RUBI writes it) unless all its coefficients are negative (cosh(5), not
// cosh(-5); sinh is odd, so its term changes sign).

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// foldExponentialIntegralPairs rewrites the antiderivative text answer (in variable) with every pair
// c1*Ei(u) + c2*Ei(-u) whose coefficients are free of the variable replaced by its Shi/Chi form
// (see the file comment). Text without such a pair is returned unchanged.
func foldExponentialIntegralPairs(answer, variable string) string {
	trimmed := strings.TrimSpace(answer)
	if strings.TrimSpace(variable) == "" || !strings.Contains(strings.ToLower(trimmed), "ei(") {
		return answer
	}
	if isNonElementaryOutputString(trimmed) || answerHasRootSum(trimmed) || strings.Contains(trimmed, "|") {
		return answer
	}
	parsed, errs := parser.Parse(trimmed)
	if len(errs) > 0 || parsed == nil {
		return answer
	}
	folded, ok := foldExponentialIntegralPairsAST(parsed, variable)
	if !ok {
		return answer
	}
	return formatExpr(folded)
}

// eiFoldTerm is one additive term of an answer. When it is coef * cofactor * exp(k) * Ei(arg), with
// coef rational, cofactor monic and cofactor, k free of the variable, ei is set.
type eiFoldTerm struct {
	expr     ast.Expr
	negated  bool
	ei       bool
	coef     *big.Rat
	cofactor eiForm
	k        eiForm
	arg      eiForm
}

// eiFoldGroup pools the Ei terms with one cofactor, k and argument.
type eiFoldGroup struct {
	members []int
	coef    *big.Rat
	term    *eiFoldTerm
	paired  bool
}

func foldExponentialIntegralPairsAST(expr ast.Expr, variable string) (ast.Expr, bool) {
	var terms []*eiFoldTerm
	collectEiFoldTerms(expr, false, &terms)
	var groups []*eiFoldGroup
	byKey := map[string]*eiFoldGroup{}
	for i, t := range terms {
		classifyEiFoldTerm(t, variable)
		if !t.ei {
			continue
		}
		key := t.cofactor.key() + "|" + t.k.key() + "|" + t.arg.key()
		g, ok := byKey[key]
		if !ok {
			g = &eiFoldGroup{coef: new(big.Rat), term: t}
			byKey[key] = g
			groups = append(groups, g)
		}
		g.members = append(g.members, i)
		g.coef.Add(g.coef, t.coef)
	}

	replacement := map[int][]*foldedCall{} // first member of a pair -> its Shi/Chi terms
	consumed := map[int]bool{}
	for i, gi := range groups {
		for _, gj := range groups[i+1:] {
			if gi.paired || gj.paired {
				continue
			}
			out, ok := foldEiPair(gi, gj)
			if !ok {
				continue
			}
			first := gi.members[0]
			for _, m := range append(append([]int(nil), gi.members...), gj.members...) {
				consumed[m] = true
				first = min(first, m)
			}
			replacement[first] = out
			gi.paired, gj.paired = true, true
		}
	}
	if len(consumed) == 0 {
		return nil, false
	}

	var items []foldItem
	for i, t := range terms {
		if out, ok := replacement[i]; ok {
			for _, c := range out {
				items = append(items, foldItem{call: c})
			}
			continue
		}
		if !consumed[i] {
			term, negated := t.expr, t.negated
			if inner, neg := stripLeadingUnaryMinus(term); neg {
				term, negated = inner, !negated
			}
			items = append(items, foldItem{original: term, negated: negated})
		}
	}
	return buildFoldSum(items), true
}

// foldEiPair folds the groups of Ei(u) and Ei(-u) when their cofactors agree and their k are
// opposite, as the file comment derives.
func foldEiPair(gi, gj *eiFoldGroup) ([]*foldedCall, bool) {
	ti, tj := gi.term, gj.term
	if ti.cofactor.key() != tj.cofactor.key() || !ti.arg.negates(tj.arg) || !ti.k.negates(tj.k) {
		return nil, false
	}
	pos, neg := gi, gj
	if ti.arg.leading().Sign() < 0 {
		pos, neg = gj, gi
	}
	r, s := pos.coef, neg.coef
	k := pos.term.k
	call := func(coef *big.Rat, name string, extra ast.Expr) *foldedCall {
		return &foldedCall{r: coef, cofactor: pos.term.cofactor, extra: extra, name: name, arg: pos.term.arg.toAST()}
	}
	var out []*foldedCall
	if len(k) == 0 {
		if shi := new(big.Rat).Sub(r, s); shi.Sign() != 0 {
			out = append(out, call(shi, "Shi", nil))
		}
		if chi := new(big.Rat).Add(r, s); chi.Sign() != 0 {
			out = append(out, call(chi, "Chi", nil))
		}
		return out, true
	}
	if r.Sign() == 0 && s.Sign() == 0 {
		return nil, true // the pooled terms cancel exactly
	}
	twoR := new(big.Rat).Mul(big.NewRat(2, 1), r)
	sinhCoef := new(big.Rat).Set(twoR)
	if k.allNegative() {
		k = k.scaled(big.NewRat(-1, 1))
		sinhCoef.Neg(sinhCoef)
	}
	cosh := ast.NewCall("cosh", k.toAST())
	sinh := ast.NewCall("sinh", k.toAST())
	switch {
	case new(big.Rat).Add(r, s).Sign() == 0:
		return []*foldedCall{call(twoR, "Shi", cosh), call(sinhCoef, "Chi", sinh)}, true
	case r.Cmp(s) == 0:
		return []*foldedCall{call(sinhCoef, "Shi", sinh), call(twoR, "Chi", cosh)}, true
	}
	return nil, false
}

// foldedCall is the term r * cofactor * extra * name(arg) of a folded pair.
type foldedCall struct {
	r        *big.Rat
	cofactor eiForm
	extra    ast.Expr
	name     string
	arg      ast.Expr
}

// build prints the term with coefficient r (its sign included) in the shape of the Ei terms it
// replaces: coefficient first, then the call, as (1/4)*Shi(3*x), 3/(4*a)*Shi(u) or
// cosh(a - (b*c)/d)/d*Shi(u).
func (c *foldedCall) build(r *big.Rat) ast.Expr {
	call := ast.Expr(ast.NewCall(c.name, cloneExprAST(c.arg)))
	var extra []ast.Expr
	if c.extra != nil {
		extra = []ast.Expr{c.extra}
	}
	var coef ast.Expr
	mono, single := eiSingleMono(c.cofactor)
	switch {
	case single && eiMonoHasDenominator(mono):
		coef = mono.toAST(r, extra)
	default:
		var factors []ast.Expr
		if r.Cmp(big.NewRat(1, 1)) != 0 {
			factors = append(factors, ast.NewNumberLiteral(r))
		}
		if single {
			if len(mono.exps) > 0 {
				factors = append(factors, mono.toAST(big.NewRat(1, 1), nil))
			}
		} else {
			factors = append(factors, c.cofactor.toAST())
		}
		factors = append(factors, extra...)
		if len(factors) == 1 && r.Cmp(big.NewRat(-1, 1)) == 0 {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: call}
		}
		if len(factors) > 0 {
			coef = multiplyASTFactorList(factors)
		}
	}
	if coef == nil {
		return call
	}
	return ast.NewMul(coef, call)
}

func eiSingleMono(f eiForm) (*eiMono, bool) {
	if len(f) != 1 {
		return nil, false
	}
	for _, m := range f {
		return m, true
	}
	return nil, false
}

func eiMonoHasDenominator(m *eiMono) bool {
	for _, e := range m.exps {
		if e < 0 {
			return true
		}
	}
	return false
}

// foldItem is one term of the folded sum: an untouched term of the answer or a folded call.
type foldItem struct {
	original ast.Expr
	negated  bool
	call     *foldedCall
}

func (it foldItem) isNegative() bool {
	if it.call != nil {
		return it.call.r.Sign() < 0
	}
	return it.negated
}

// buildFoldSum adds the items up, leading with a positive term when there is one (the sum commutes,
// and a leading minus prints badly).
func buildFoldSum(items []foldItem) ast.Expr {
	if len(items) == 0 {
		return ast.NewNumberLiteral(new(big.Rat))
	}
	if items[0].isNegative() {
		for i, it := range items {
			if !it.isNegative() {
				items = append(append([]foldItem{it}, items[:i]...), items[i+1:]...)
				break
			}
		}
	}
	var sum ast.Expr
	for _, it := range items {
		var term ast.Expr
		negative := it.isNegative()
		switch {
		case it.call != nil && sum == nil:
			sum = it.call.build(it.call.r)
			continue
		case it.call != nil:
			term = it.call.build(new(big.Rat).Abs(it.call.r))
		default:
			term = it.original
		}
		switch {
		case sum == nil && negative:
			sum = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: term}
		case sum == nil:
			sum = term
		case negative:
			sum = ast.NewSub(sum, term)
		default:
			sum = ast.NewAdd(sum, term)
		}
	}
	return sum
}

// collectEiFoldTerms flattens the additive structure of e (+, -, unary signs) into signed terms. A
// product or quotient of an Ei-free factor and a sum carrying Ei is distributed over the Ei terms of
// that sum: the hyperexponential routes print exp(-a)*(c*Ei(-u) + R) + exp(a)*(c*Ei(u) + S).
func collectEiFoldTerms(e ast.Expr, negated bool, out *[]*eiFoldTerm) {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd:
			collectEiFoldTerms(n.Left, negated, out)
			collectEiFoldTerms(n.Right, negated, out)
			return
		case ast.BinarySub:
			collectEiFoldTerms(n.Left, negated, out)
			collectEiFoldTerms(n.Right, !negated, out)
			return
		case ast.BinaryMul:
			if distributeEiFoldTerms(n.Left, n.Right, false, true, negated, out) ||
				distributeEiFoldTerms(n.Right, n.Left, false, false, negated, out) {
				return
			}
		case ast.BinaryDiv:
			if distributeEiFoldTerms(n.Left, n.Right, true, true, negated, out) {
				return
			}
		}
	case *ast.UnaryExpr:
		switch n.Op {
		case ast.UnaryMinus:
			collectEiFoldTerms(n.Expr, !negated, out)
			return
		case ast.UnaryPlus:
			collectEiFoldTerms(n.Expr, negated, out)
			return
		}
	}
	*out = append(*out, &eiFoldTerm{expr: e, negated: negated})
}

// distributeEiFoldTerms handles sum*other (sumFirst), other*sum, or sum/other (divide): when sum,
// stripped of its signs, is a sum carrying Ei and other is free of Ei, every Ei term t of the sum
// becomes the term t*other (other*t, t/other), and the remaining terms R stay together as R*other.
// It reports whether it distributed.
func distributeEiFoldTerms(sum, other ast.Expr, divide, sumFirst, negated bool, out *[]*eiFoldTerm) bool {
	inner := sum
	for {
		u, ok := inner.(*ast.UnaryExpr)
		if !ok {
			break
		}
		if u.Op == ast.UnaryMinus {
			negated = !negated
		}
		inner = u.Expr
	}
	bin, ok := inner.(*ast.BinaryExpr)
	if !ok || (bin.Op != ast.BinaryAdd && bin.Op != ast.BinarySub) || !astContainsEiCall(bin) || astContainsEiCall(other) {
		return false
	}
	combine := func(t ast.Expr) ast.Expr {
		switch {
		case divide:
			return ast.NewDiv(t, other)
		case sumFirst:
			return ast.NewMul(t, other)
		default:
			return ast.NewMul(other, t)
		}
	}
	var terms []*eiFoldTerm
	collectEiFoldTerms(bin, false, &terms)
	var rest []foldItem
	for _, t := range terms {
		if astContainsEiCall(t.expr) {
			*out = append(*out, &eiFoldTerm{expr: combine(t.expr), negated: negated != t.negated})
			continue
		}
		rest = append(rest, foldItem{original: t.expr, negated: t.negated})
	}
	if len(rest) > 0 {
		*out = append(*out, &eiFoldTerm{expr: combine(buildFoldSum(rest)), negated: negated})
	}
	return true
}

// classifyEiFoldTerm marks t as coef * cofactor * exp(k) * Ei(arg) when its product has exactly one
// Ei factor, in the numerator, and every other factor is free of Ei and of the variable. The exp
// factors make up k; the others, with the rational coefficient, the cofactor.
func classifyEiFoldTerm(t *eiFoldTerm, variable string) {
	coef := big.NewRat(1, 1)
	if t.negated {
		coef.Neg(coef)
	}
	var num, den []ast.Expr
	if !splitEiFoldProduct(t.expr, coef, &num, &den, false) {
		return
	}
	eiAt := -1
	for i, f := range num {
		if call, ok := f.(*ast.CallExpr); ok && isEiCall(call) {
			if eiAt >= 0 {
				return
			}
			eiAt = i
		}
	}
	if eiAt < 0 {
		return
	}
	arg, ok := eiFormOf(num[eiAt].(*ast.CallExpr).Args[0])
	if !ok || len(arg) == 0 {
		return
	}
	cofactor, k := eiConstForm(coef), eiForm{}
	absorb := func(f ast.Expr, sign int) bool {
		if exprContainsSymbol(f, variable) || astContainsEiCall(f) {
			return false
		}
		if call, ok := f.(*ast.CallExpr); ok && call.Callee != nil && len(call.Args) == 1 && strings.EqualFold(call.Callee.Name, "exp") {
			form, ok := eiFormOf(call.Args[0])
			if ok {
				k = k.plus(form, sign)
			}
			return ok
		}
		form, ok := eiFormOf(f)
		if ok && sign < 0 {
			form, ok = form.power(-1)
		}
		if ok {
			cofactor, ok = cofactor.times(form)
		}
		return ok
	}
	for i, f := range num {
		if i != eiAt && !absorb(f, 1) {
			return
		}
	}
	for _, f := range den {
		if !absorb(f, -1) {
			return
		}
	}
	if len(cofactor) == 0 {
		return
	}
	r, monic := cofactor.monic()
	t.ei, t.coef, t.cofactor, t.k, t.arg = true, r, monic, k, arg
}

// splitEiFoldProduct writes e as coef * prod(num) / prod(den), pulling every rational literal and
// sign into coef. inDen says e sits in a denominator. It fails only on a zero literal divisor.
func splitEiFoldProduct(e ast.Expr, coef *big.Rat, num, den *[]ast.Expr, inDen bool) bool {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return false
		}
		if !inDen {
			coef.Mul(coef, n.Value)
			return true
		}
		if n.Value.Sign() == 0 {
			return false
		}
		coef.Quo(coef, n.Value)
		return true
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			coef.Neg(coef)
		}
		return splitEiFoldProduct(n.Expr, coef, num, den, inDen)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			return splitEiFoldProduct(n.Left, coef, num, den, inDen) && splitEiFoldProduct(n.Right, coef, num, den, inDen)
		case ast.BinaryDiv:
			return splitEiFoldProduct(n.Left, coef, num, den, inDen) && splitEiFoldProduct(n.Right, coef, num, den, !inDen)
		}
	}
	if inDen {
		*den = append(*den, e)
	} else {
		*num = append(*num, e)
	}
	return true
}

func isEiCall(call *ast.CallExpr) bool {
	return call != nil && call.Callee != nil && len(call.Args) == 1 &&
		canonicalSpecialOutputFunctionName(call.Callee.Name) == "Ei"
}

func astContainsEiCall(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		if isEiCall(n) {
			return true
		}
		for _, a := range n.Args {
			if astContainsEiCall(a) {
				return true
			}
		}
	case *ast.UnaryExpr:
		return astContainsEiCall(n.Expr)
	case *ast.BinaryExpr:
		return astContainsEiCall(n.Left) || astContainsEiCall(n.Right)
	}
	return false
}
