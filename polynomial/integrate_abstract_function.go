package polynomial

// Integrands in unspecified functions (RUBI 8.1, batch 18):
//
//	Derivative(1)(f)(x)/(a+b*f(x)),  (g(x)*f'(x) - f(x)*g'(x))/(f(x)^2+g(x)^2),
//	f(x)*Derivative(1)(F)(f(x)^2*g(x))*(2*g(x)*f'(x)+f(x)*g'(x)),  F^(a+b*x)*f'''(x) + ...
//
// An unspecified function and its derivatives are differential indeterminates, so this is integration in
// a differential ring. Let Y = F^(n)(u) be a highest atom, L = F^(n-1)(u), D(L) = Y*D(u), and write the
// integrand I = A*Y + B with A, B free of Y. If I = D(P), then P contains Y's level only through L and
// dP/dL * D(u) = A: the top atom enters a total derivative linearly and only through the chain rule. So
// P = int A/D(u) dL, with the other atoms held fixed, and I - D(P) has no Y left. Repeating down the
// atoms ends in an expression of x alone. (This is the usual reduction for total derivatives; it is a
// decision only among exact integrands, so a step that does not reduce is a decline, never a verdict.)
//
// Only the check of the assembled answer decides: integrate_abstract_function_check.go tests D(answer) - I
// with the atoms as independent symbols.
//
// An order may be symbolic, Derivative(m)(f)(x), with D(f^(m+k)) = f^(m+k+1); its atoms are keyed by the
// canonical order of integrate_abstract_function_order.go. A step's coefficient with symbolic powers of atoms,
// f^(m-1)*g^n/(1 - f^(2m)*g^(2n)), is integrated through a power product s = f^m*g^n
// (integrate_abstract_function_monomial.go).

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"os"
	"regexp"
	"sort"
	"strconv"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const afMaxSteps = 10

// abstractFunctionName reports a call of an unspecified function: a one-letter name, which no function
// of this system has, other than the letters that read as constants.
func abstractFunctionName(name string) bool {
	if len(name) != 1 {
		return false
	}
	c := name[0]
	if !(c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z') {
		return false
	}
	switch name {
	case "e", "i", "E", "I":
		return false
	}
	return true
}

// abstractFunctionCallText matches where a call of an unspecified function starts.
var abstractFunctionCallText = regexp.MustCompile(`(^|[^A-Za-z0-9_])([A-Za-z]\(|Derivative\()`)

func hasAbstractFunctionCall(text string) bool {
	for _, m := range abstractFunctionCallText.FindAllStringSubmatch(text, -1) {
		call := m[2]
		if call == "Derivative(" || abstractFunctionName(strings.TrimSuffix(call, "(")) {
			return true
		}
	}
	return false
}

// matchParenText returns the index just past the parenthesis matching text[open].
func matchParenText(text string, open int) int {
	depth := 0
	for i := open; i < len(text); i++ {
		switch text[i] {
		case '(':
			depth++
		case ')':
			depth--
			if depth == 0 {
				return i + 1
			}
		}
	}
	return -1
}

// instantiateAbstractFunctions replaces every call of an unspecified function in text by the family's
// concrete one. The text may hold a root sum, so it works on the text. ok=false on an order it cannot read.
func instantiateAbstractFunctions(text string, family afInstanceFamily) (string, bool) {
	var b strings.Builder
	for i := 0; i < len(text); {
		boundary := i == 0 || !isIdentifierByte(text[i-1])
		if boundary && strings.HasPrefix(text[i:], "Derivative(") {
			open1 := i + len("Derivative")
			end1 := matchParenText(text, open1)
			if end1 < 0 || end1 >= len(text) || text[end1] != '(' {
				return "", false
			}
			end2 := matchParenText(text, end1)
			if end2 < 0 || end2 >= len(text) || text[end2] != '(' {
				return "", false
			}
			end3 := matchParenText(text, end2)
			if end3 < 0 {
				return "", false
			}
			base, order, okO := afReadOrderText(text[open1+1:end1-1], "")
			name := strings.TrimSpace(text[end1+1 : end2-1])
			if !okO || !abstractFunctionName(name) || order > afMaxInstanceOrder || order < -afMaxInstanceOrder {
				return "", false
			}
			arg, ok := instantiateAbstractFunctions(text[end2+1:end3-1], family)
			if !ok {
				return "", false
			}
			b.WriteString(abstractFunctionInstanceOfOrder(name, base, order, arg, family))
			i = end3
			continue
		}
		if boundary && i+1 < len(text) && text[i+1] == '(' && abstractFunctionName(text[i:i+1]) {
			end := matchParenText(text, i+1)
			if end < 0 {
				return "", false
			}
			arg, ok := instantiateAbstractFunctions(text[i+2:end-1], family)
			if !ok {
				return "", false
			}
			b.WriteString(abstractFunctionInstance(text[i:i+1], 0, arg, family))
			i = end
			continue
		}
		b.WriteByte(text[i])
		i++
		if b.Len() > afMaxInstanceText {
			return "", false
		}
	}
	if b.Len() > afMaxInstanceText {
		return "", false
	}
	return b.String(), true
}

func isIdentifierByte(c byte) bool {
	return c == '_' || c >= '0' && c <= '9' || c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z'
}

// afAtom is F^(base+order)(arg), with arg in the engine's symbols. base is zero for a numeric order, else the
// symbolic part of the order (integrate_abstract_function_order.go), and order is the integer offset.
type afAtom struct {
	fn    string
	base  afLinear
	order int64
	arg   ast.Expr
	sym   string
}

// chain names the atoms related by differentiation: one function, one argument and one base.
func (a *afAtom) chain() string {
	return a.fn + "|" + a.base.text() + "|" + sfbpKey(a.arg)
}

type afEngine struct {
	sfbp    *sfbpEngine
	atoms   map[string]*afAtom // by "F|order|arg"
	bySym   map[string]*afAtom
	created []*afAtom // in order of creation
	next    int
}

func newAfEngine(variable string, params []string) *afEngine {
	return &afEngine{
		sfbp:  &sfbpEngine{variable: variable, params: append([]string(nil), params...), inner: sfbpMaxInner, memo: map[string]ast.Expr{}},
		atoms: map[string]*afAtom{},
		bySym: map[string]*afAtom{},
	}
}

// canonicalArg returns the argument already in use for F when it equals arg as a function: F(x+x) and F(2*x)
// are one value, and the check treats distinct atoms as independent. Only the exact test can say so: sqrt(x^2)
// and x agree on half the plane.
func (s *afEngine) canonicalArg(fn string, arg ast.Expr) ast.Expr {
	key := sfbpKey(arg)
	for _, a := range s.created {
		if a.fn != fn {
			continue
		}
		if sfbpKey(a.arg) == key || afExactVerdict(ast.NewSub(a.arg, arg)) == afZero {
			return a.arg
		}
	}
	return arg
}

func (s *afEngine) intern(fn string, base afLinear, order int64, arg ast.Expr) *afAtom {
	arg = s.canonicalArg(fn, arg)
	key := fn + "|" + strconv.FormatInt(order, 10) + "|" + sfbpKey(arg)
	if !base.isZero() {
		// The base's canonical text, so that -1+m, m-1 and m+(-1) name one atom.
		key = fn + "|" + base.text() + "#" + strconv.FormatInt(order, 10) + "|" + sfbpKey(arg)
	}
	if a, ok := s.atoms[key]; ok {
		return a
	}
	s.next++
	a := &afAtom{fn: fn, base: base, order: order, arg: arg, sym: "Zab" + strconv.Itoa(s.next)}
	s.atoms[key] = a
	s.bySym[a.sym] = a
	s.created = append(s.created, a)
	s.sfbp.params = append(s.sfbp.params, a.sym)
	return a
}

// abstract replaces every atom of e by its symbol.
func (s *afEngine) abstract(e ast.Expr) (ast.Expr, bool) {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		l, ok1 := s.abstract(n.Left)
		r, ok2 := s.abstract(n.Right)
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}, ok1 && ok2
	case *ast.UnaryExpr:
		inner, ok := s.abstract(n.Expr)
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, ok
	case *ast.CallExpr:
		if ast.IsDerivativeCall(n) {
			base, order, ok := afReadOrder(n.Args[0], s.sfbp.variable)
			name, isSym := n.Args[1].(*ast.Symbol)
			if !ok || !isSym || !abstractFunctionName(name.Name) {
				return nil, false
			}
			arg, okA := s.abstract(n.Args[2])
			if !okA {
				return nil, false
			}
			return ast.NewVar(s.intern(name.Name, base, order, arg).sym), true
		}
		if n.Callee != nil && len(n.Args) == 1 && abstractFunctionName(n.Callee.Name) {
			arg, okA := s.abstract(n.Args[0])
			if !okA {
				return nil, false
			}
			return ast.NewVar(s.intern(n.Callee.Name, afLinearInt(0), 0, arg).sym), true
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			arg, okA := s.abstract(a)
			if !okA {
				return nil, false
			}
			args[i] = arg
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}, true
	}
	return e, true
}

// isAtom reports a symbol standing for an atom.
func (s *afEngine) isAtom(name string) bool {
	_, ok := s.bySym[name]
	return ok
}

// symbols lists the atoms' symbols occurring in e, sorted.
func (s *afEngine) symbols(e ast.Expr) []string {
	seen := map[string]bool{}
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.Symbol:
			if _, ok := s.bySym[v.Name]; ok {
				seen[v.Name] = true
			}
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			for _, a := range v.Args {
				walk(a)
			}
		}
	}
	walk(e)
	out := make([]string, 0, len(seen))
	for name := range seen {
		out = append(out, name)
	}
	sort.Strings(out)
	return out
}

// totalDerivative is D(e) = d/dx + sum_atoms d/dA * D(A), with D(F^(n)(u)) = F^(n+1)(u)*D(u).
func (s *afEngine) totalDerivative(e ast.Expr) (ast.Expr, bool) {
	x := s.sfbp.variable
	out, ok := sfbpParse(computeDerivative(e, x))
	if !ok {
		return nil, false
	}
	for _, sym := range s.symbols(e) {
		partial, okP := sfbpParse(computeDerivative(e, sym))
		if !okP {
			return nil, false
		}
		if sfbpIsZero(partial) {
			continue
		}
		atom := s.bySym[sym]
		dArg, okD := s.totalDerivative(atom.arg)
		if !okD {
			return nil, false
		}
		above := s.intern(atom.fn, atom.base, atom.order+1, atom.arg)
		out = ast.NewAdd(out, ast.NewMul(partial, ast.NewMul(ast.NewVar(above.sym), dArg)))
	}
	return out, true
}

// topAtom is the atom to remove next: one whose argument has atoms of its own, else the highest order. Only the
// highest atom of its chain can be removed (its primitive in the atom below is the chain rule), and orders of
// different chains are not compared by size, since m and n, or m and 2, have no order; among the highest of
// their chains the larger offset is taken. With numeric orders alone this is the highest order overall.
func (s *afEngine) topAtom(e ast.Expr) *afAtom {
	symbols := s.symbols(e)
	highest := map[string]int64{}
	for _, sym := range symbols {
		a := s.bySym[sym]
		if top, ok := highest[a.chain()]; !ok || a.order > top {
			highest[a.chain()] = a.order
		}
	}
	var best *afAtom
	better := func(a, b *afAtom) bool {
		ca, cb := len(s.symbols(a.arg)) > 0, len(s.symbols(b.arg)) > 0
		if ca != cb {
			return ca
		}
		return a.order > b.order
	}
	for _, sym := range symbols {
		a := s.bySym[sym]
		if a.order != highest[a.chain()] {
			continue
		}
		if best == nil || better(a, best) {
			best = a
		}
	}
	return best
}

// primitiveIn returns P with dP/dL = c and its total derivative. A root sum, which has no AST, stays text:
// it comes only from a coefficient c = m*h(L*m), where D(H(L*m)) = h(L*m)*D(L*m) needs no H.
func (s *afEngine) primitiveIn(c ast.Expr, l string) (string, ast.Expr, bool) {
	L := ast.NewVar(l)
	if !containsVariable(c, l) {
		p := ast.NewMul(cloneExprAST(c), L)
		d, ok := s.totalDerivative(p)
		if !ok {
			return "", nil, false
		}
		return sfbpKey(p), d, true
	}
	for _, m := range s.symbols(c) {
		if m == l {
			continue
		}
		for _, pq := range [][2]int64{{1, 1}, {2, 1}, {2, 3}, {3, 1}, {3, 2}, {1, 2}, {1, 3}} {
			if text, d, ok := s.primitiveThroughMonomial(c, l, m, pq[0], pq[1]); ok {
				return text, d, true
			}
		}
	}
	// s = L^p * prod M_j^(q_j) with the exponents read from c, symbolic ones included: f^(m-1)*g^n/(1-f^(2m)*g^(2n))
	// in f is d/df atanh(f^m*g^n)/m (integrate_abstract_function_monomial.go). With a symbolic power of an atom in c
	// it goes before the plain integral, which reads L^m as exp(m*log(L)) and answers m*L^(m-1)/(1-L^(2m)) in
	// logarithms of exp(m*log(L) - log(L))*L, or in 2F1. Otherwise after it, which keeps its answers, and before the
	// Gauss 2F1 below, which an elementary H(s) is better than.
	symbolicPowers := afHasSymbolicAtomPower(c, s.isAtom)
	if symbolicPowers {
		if text, d, okP := s.primitiveThroughPowerProduct(c, l); okP {
			return text, d, true
		}
	}
	answer, ok := postFailureFormula(integrateInnerOutcome(sfbpKey(c), l, s.sfbp.params))
	if !symbolicPowers && (!ok || answerHasRootSum(answer)) {
		if text, d, okP := s.primitiveThroughPowerProduct(c, l); okP {
			return text, d, true
		}
	}
	if !ok {
		// K*L^m*(A + B*X)^p, X = L^n or (c*L)^n with a symbolic n: the certified Gauss 2F1 primitive
		// (integrate_binomial_symbolic_degree.go). The pipeline's own fallback for it does not run on a
		// nested request.
		answer, ok = binomialSymbolicDegreeCandidate(c, l)
	}
	if !ok || answerHasRootSum(answer) {
		return "", nil, false
	}
	p, okP := sfbpParse(answer)
	if !okP {
		return "", nil, false
	}
	d, okD := s.totalDerivative(p)
	if !okD {
		return "", nil, false
	}
	return answer, d, true
}

// primitiveThroughMonomial integrates c dL when P = H(s) with s = L^p*m^q, so that
// c = H'(s)*p*L^(p-1)*m^q and h = c/(p*L^(p-1)*m^q) is a function of s alone. That is tested on pairs (L, m)
// with one s; h(s) is then read off at m = 1, where L = s^(1/p), and D(H(s)) = h(s)*D(s) needs no H, which
// may be a root sum. It is the only way m is removed from the coefficient field: 2*L*m/(a+b*L^4*m^2) in L
// is a root sum over four roots, and 1/(a+b*s^2) in s is an arctangent.
func (s *afEngine) primitiveThroughMonomial(c ast.Expr, l, m string, p, q int64) (string, ast.Expr, bool) {
	L, M := ast.NewVar(l), ast.NewVar(m)
	num := func(k int64) ast.Expr { return ast.NewInteger(big.NewInt(k)) }
	jacobian := ast.Expr(ast.NewMul(num(p), ast.NewMul(ast.NewPower(L, num(p-1)), ast.NewPower(M, num(q)))))
	ratio := ast.NewDiv(cloneExprAST(c), jacobian)
	names := collectFreeParams(ratio, "\x00")
	for _, t := range []float64{1.3, 0.7} {
		env := map[string]complex128{}
		for i, name := range names {
			env[name] = complex(0.4+0.23*float64(i+1), 0)
		}
		first, err := cdEval(ratio, "\x00", env)
		if err != nil {
			return "", nil, false
		}
		env[l] *= complex(math.Pow(t, float64(q)), 0)
		env[m] *= complex(math.Pow(t, float64(-p)), 0)
		second, err := cdEval(ratio, "\x00", env)
		if err != nil || cmplx.Abs(first.v-second.v) > 1e-10*(1+cmplx.Abs(first.v)) {
			return "", nil, false
		}
	}
	scaled := "Zas" + strconv.Itoa(s.next+1)
	engine := &sfbpEngine{variable: scaled, params: append([]string(nil), s.sfbp.params...), inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	atOne := substituteSymbolAST(cloneExprAST(ratio), m, sfbpOne())
	r := "Zar" + strconv.Itoa(s.next+1)
	inR := &sfbpEngine{variable: r, params: engine.params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	tidied := inR.tidy(inR.sfbpTidyArguments(substituteSymbolAST(atOne, l, ast.NewVar(r))))
	h, ok := afPowersOfRoot(tidied, r, scaled, p)
	if !ok {
		return "", nil, false
	}
	answer, okA := postFailureFormula(integrateInnerOutcome(sfbpKey(h), scaled, engine.params))
	if !okA {
		return "", nil, false
	}
	var monomial ast.Expr = ast.NewMul(ast.NewPower(L, num(p)), ast.NewPower(M, num(q)))
	dMonomial, okD := s.totalDerivative(monomial)
	if !okD {
		return "", nil, false
	}
	d := ast.NewMul(substituteSymbolAST(cloneExprAST(h), scaled, monomial), dMonomial)
	text := regexp.MustCompile(`\b`+scaled+`\b`).ReplaceAllString(answer, "("+sfbpKey(monomial)+")")
	return text, d, true
}

// afPowersOfRoot rewrites an expression in r as one in s = r^p; ok=false when r occurs otherwise.
func afPowersOfRoot(e ast.Expr, r, s string, p int64) (ast.Expr, bool) {
	if p == 1 {
		return substituteSymbolAST(cloneExprAST(e), r, ast.NewVar(s)), true
	}
	switch n := e.(type) {
	case *ast.Symbol:
		return n, n.Name != r
	case *ast.UnaryExpr:
		inner, ok := afPowersOfRoot(n.Expr, r, s, p)
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, ok
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if base, isSym := n.Left.(*ast.Symbol); isSym && base.Name == r {
				k, isInt := sfbpSmallInteger(n.Right)
				if !isInt || k%p != 0 {
					return nil, false
				}
				return ast.NewPower(ast.NewVar(s), ast.NewInteger(big.NewInt(k/p))), true
			}
		}
		left, ok1 := afPowersOfRoot(n.Left, r, s, p)
		right, ok2 := afPowersOfRoot(n.Right, r, s, p)
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, ok1 && ok2
	case *ast.CallExpr:
		if containsVariable(n, r) {
			return nil, false
		}
	}
	return e, true
}

// atomText prints an atom back, its argument included.
func (s *afEngine) atomText(a *afAtom) string {
	arg := s.backText(sfbpKey(a.arg))
	if a.base.isZero() && a.order == 0 {
		return a.fn + "(" + arg + ")"
	}
	return "Derivative(" + afOrderText(a.base, a.order) + ")(" + a.fn + ")(" + arg + ")"
}

var afSymbolText = regexp.MustCompile(`\bZab[0-9]+\b`)

func (s *afEngine) backText(text string) string {
	return afSymbolText.ReplaceAllStringFunc(text, func(sym string) string {
		if a, ok := s.bySym[sym]; ok {
			return s.atomText(a)
		}
		return sym
	})
}

// abstractFunctionAnswer is the route. See the file comment.
func abstractFunctionAnswer(expr ast.Expr, variable string, params []string) (string, bool) {
	s := newAfEngine(variable, params)
	// Function names are not parameters here, and the variable may be one in an inner request.
	var kept []string
	for _, p := range s.sfbp.params {
		if !abstractFunctionName(p) || symbolOccursOutsideCalls(expr, p) {
			kept = append(kept, p)
		}
	}
	s.sfbp.params = append(kept, variable)
	current, ok := s.abstract(cloneExprAST(expr))
	if !ok {
		return "", false
	}
	current = s.normalize(current)
	var pieces, eliminated []string
	for step := 0; step < afMaxSteps; step++ {
		if afZeroTest(current) == afZero {
			return s.assemble(pieces)
		}
		top := s.topAtom(current)
		if top == nil {
			piece, okP := postFailureFormula(integrateInnerOutcome(sfbpKey(current), variable, kept))
			if !okP {
				return "", false
			}
			pieces = append(pieces, piece)
			return s.assemble(pieces)
		}
		a, okA := sfbpParse(computeDerivative(current, top.sym))
		if !okA {
			return "", false
		}
		a = s.normalize(a)
		for afHasSymbolicAtomPower(current, s.isAtom) && afZeroTest(a) == afZero {
			// The normal form keeps f^(m-1)*f and f^m apart, so an atom whose coefficient is zero can stay in the
			// remainder; the remainder does not depend on it, and it is set to 0. Each pass removes one symbol.
			current = s.normalize(substituteSymbolAST(current, top.sym, ast.NewInteger(big.NewInt(0))))
			if afZeroTest(current) == afZero {
				return s.assemble(pieces)
			}
			if top = s.topAtom(current); top == nil {
				break
			}
			if a, okA = sfbpParse(computeDerivative(current, top.sym)); !okA {
				return "", false
			}
			a = s.normalize(a)
		}
		if top == nil {
			piece, okP := postFailureFormula(integrateInnerOutcome(sfbpKey(current), variable, kept))
			if !okP {
				return "", false
			}
			return s.assemble(append(pieces, piece))
		}
		if containsVariable(a, top.sym) {
			return "", false // not linear in the top atom: no total derivative
		}
		dArg, okD := s.totalDerivative(top.arg)
		if !okD {
			return "", false
		}
		lower := s.intern(top.fn, top.base, top.order-1, top.arg)
		c := s.normalize(ast.NewDiv(a, s.sfbp.tidyVariableFree(dArg)))
		piece, derivative, okP := s.primitiveIn(c, lower.sym)
		if !okP {
			return "", false
		}
		pieces = append(pieces, piece)
		current = s.normalize(ast.NewSub(current, derivative))
		eliminated = append(eliminated, top.sym)
		if s.reintroduces(current, eliminated) {
			return "", false
		}
	}
	return "", false
}

// reintroduces reports a remainder in which an atom removed by an earlier step is back with a coefficient proved
// nonzero. For an exact integrand that never happens: after Y = F^(n)(u) is removed the remainder is D(Q) with Q
// free of Y and of L = F^(n-1)(u) (Y would enter D(Q) through dQ/dL alone), so every later primitive is free of L
// and adds no Y. A remainder with Y again is not a total derivative, and the steps would only cycle: removing f'
// and g' in turn from f^(m-1)*g^(n-1)*(m*g*f' + (1+n)*f*g')/(1-f^(2m)*g^(2n)) alternates atanh(f^m*g^n) and
// -atanh(f^m*g^n)/n. It is a decline, never a verdict.
func (s *afEngine) reintroduces(current ast.Expr, eliminated []string) bool {
	for _, sym := range eliminated {
		if !containsVariable(current, sym) {
			continue
		}
		// The zero test evaluates at points, so the coefficient is not normalized first: that costs a gcd.
		coefficient, ok := sfbpParse(computeDerivative(current, sym))
		if ok && afZeroTest(coefficient) == afNonzero {
			return true
		}
	}
	return false
}

func (s *afEngine) assemble(pieces []string) (string, bool) {
	if len(pieces) == 0 {
		return "", false
	}
	wrapped := make([]string, len(pieces))
	for i, p := range pieces {
		wrapped[i] = "(" + s.backText(p) + ")"
	}
	answer := strings.Join(wrapped, " + ")
	if parsed, ok := sfbpParse(answer); ok {
		return sfbpKey(s.sfbp.tidy(parsed)), true
	}
	return answer, true
}

// symbolOccursOutsideCalls reports the symbol as a value, not only as a callee: F in F^(a+b*x).
func symbolOccursOutsideCalls(e ast.Expr, name string) bool {
	switch n := e.(type) {
	case *ast.Symbol:
		return n.Name == name
	case *ast.BinaryExpr:
		return symbolOccursOutsideCalls(n.Left, name) || symbolOccursOutsideCalls(n.Right, name)
	case *ast.UnaryExpr:
		return symbolOccursOutsideCalls(n.Expr, name)
	case *ast.CallExpr:
		for i, a := range n.Args {
			if ast.IsDerivativeCall(n) && i == 1 {
				continue
			}
			if symbolOccursOutsideCalls(a, name) {
				return true
			}
		}
	}
	return false
}

// normalize is tidyVariableFree, with symbolic powers of atoms first written over their generators
// (afCanonicalAtomPowers), so that f^(m-1)*f and f^m cancel. Without such powers it is tidyVariableFree itself.
func (s *afEngine) normalize(e ast.Expr) ast.Expr {
	if afHasSymbolicAtomPower(e, s.isAtom) {
		e = afCanonicalAtomPowers(e, afMonomialContext{isAtom: s.isAtom, variable: s.sfbp.variable})
	}
	return s.sfbp.tidyVariableFree(e)
}

// tidyVariableFree is tidy with no distinguished variable: x is one more opaque symbol.
func (s *sfbpEngine) tidyVariableFree(e ast.Expr) ast.Expr {
	text, ok := itsTidy(e, "\x00", nil)
	if !ok {
		return e
	}
	parsed, okP := sfbpParse(text)
	if !okP {
		return e
	}
	return parsed
}

// abstractFunctionFallbackOutcome is the post-failure route of integrateExprPipeline.
func abstractFunctionFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	if !hasAbstractFunctionCall(expr) {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	answer, ok := abstractFunctionRun(parsed, variable, params)
	if !ok {
		return nil, false
	}
	if !abstractFunctionCheck(expr, answer, variable) {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "abstract-function refuted on %q: %s\n", expr, answer)
		}
		return nil, false
	}
	ver := newVerified("total derivative with the unspecified functions' derivatives as independent indeterminates (concrete generic instances when the answer holds a root sum)")
	reason := "Total derivative in a differential ring: the top atom Y = F^(n)(u) enters linearly, and P = int A/D(u) dL " +
		"removes it; D(answer) - integrand was then tested with the atoms as independent indeterminates."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "abstract-function-total-derivative", "Unspecified Functions", reason), true
}

func abstractFunctionRun(parsed ast.Expr, variable string, params []string) (answer string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "abstract-function panic: %v\n", r)
			}
			answer, ok = "", false
		}
	}()
	return abstractFunctionAnswer(parsed, variable, params)
}
