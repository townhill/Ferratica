package polynomial

import (
	"fmt"
	"maps"
	"math"
	"math/big"
	"math/cmplx"
	"regexp"
	"slices"
	"sort"
	"strconv"
	"strings"

	"ferratica/ast"
)

// Systems that are polynomial in functions of the unknowns: exp(x), sin(x), log(x), a root.
//
// Substitute. Every function f(A) of the equations gets a symbol w of its own (sysAtom), with the
// polynomial relations known between them:
//
//   - A root A^(p/q) is s^p with s^q = A and s the principal value. The roots of one A share one s.
//   - exp(c1*m1 + c2*m2 + ...) is a product of powers of exp(m_j/L), L the common denominator of
//     the multiples of m_j that occur.
//   - sin and cos of integer multiples of one argument are polynomials in S = sin(u) and
//     C = cos(u), with S^2 + C^2 = 1. One of the three functions sin, cos, tan on its own is
//     one symbol.
//   - log and the inverse circular functions are one symbol for each argument.
//
// For every solution of the original system, the values of the functions there give a solution of
// the polynomial system in the unknowns and the symbols. That system is solved completely
// (solve_system_families.go), so nothing is missed.
//
// Go back. A solution of the polynomial system is a solution of the original one exactly when
// w = f(A) holds for every symbol. These constraints are imposed one after another, and each step
// is an equivalence:
//
//   - A symbol that the polynomial system leaves free, and that A does not depend on, is replaced
//     by f(A).
//   - A root is principal exactly when its argument lies in (-pi/q, pi/q] (Corless-Jeffrey 1996,
//     p.28: -pi < arg A <= pi). For s^q = b that selects one of the q roots, b^(1/q).
//   - If A is a constant, w = f(A) is decided exactly, or the system is declined.
//   - If A contains a free unknown v that w does not depend on, f(A) = w is solved for v by the
//     one-unknown solver, whose general solutions are complete. Each integer parameter gets a name
//     of its own.
//   - Otherwise v occurs both inside f and outside it, as in exp(x) = 1 - x. No step here can be
//     undone, and the system is declined.
//
// Divisions that the functions themselves contain are guarded like the ones in the equations: a
// logarithm has no value where its argument vanishes, tan(u) = S/C none where C = 0. The symbol
// of an exponential is never 0, and tan(u)^2 + 1 is never 0.
//
// At the end every solution is substituted into the original equations and evaluated in 256-bit
// arithmetic at sample values of its free symbols. That is a check of this code and of the printed
// text, not part of the argument: a failure declines the system.

type sysAtomKind int

const (
	sysRoot   sysAtomKind = iota // sym = arg^(1/index), principal
	sysCall                      // sym = fn(arg)
	sysSinCos                    // sym = sin(arg), cos = cos(arg)
)

type sysAtom struct {
	kind  sysAtomKind
	sym   string
	cos   string // sysSinCos: the symbol of cos(arg)
	fn    string
	arg   ast.Expr // in the unknowns and the symbols of earlier atoms
	index int      // sysRoot
}

// sysUse is one function call of the input: fn applied to mult*key. For exp each term of the
// argument is a use of its own.
type sysUse struct {
	fn   string
	key  string // canonical text of the argument, up to a rational factor for exp and trig
	arg  ast.Expr
	mult *big.Rat
}

type sysProblem struct {
	vars    []string
	exprs   []ast.Expr // the equations, as lhs - rhs
	used    map[string]bool
	symbols map[string]bool // the unknowns, the placeholders and the symbols of the atoms
	uses    map[string]sysUse
	order   []string // the placeholders, inner functions first
	atoms   []*sysAtom
	guards  []ast.Expr
}

func (p *sysProblem) fresh(base string) string {
	name := unusedSymbol(base, p.used)
	p.symbols[name] = true
	return name
}

func (p *sysProblem) dependsOnUnknown(e ast.Expr) bool {
	names := map[string]bool{}
	collectSymbolNames(e, names)
	for name := range names {
		if p.symbols[name] {
			return true
		}
	}
	return false
}

// place returns the placeholder of a use; equal uses share one.
func (p *sysProblem) place(u sysUse) ast.Expr {
	for _, name := range p.order {
		if v := p.uses[name]; v.fn == u.fn && v.key == u.key && v.mult.Cmp(u.mult) == 0 {
			return ast.NewVariable(name)
		}
	}
	name := p.fresh("solvePlaceholder")
	p.uses[name] = u
	p.order = append(p.order, name)
	return ast.NewVariable(name)
}

// extract replaces the functions in e by placeholders, innermost first. argument is true inside
// the argument of a function that needs no polynomial form: constants stay as they are there.
func (p *sysProblem) extract(e ast.Expr, argument bool) (ast.Expr, error) {
	if argument && !p.dependsOnUnknown(e) {
		return e, nil
	}
	one := ast.NewNumberLiteral(big.NewRat(1, 1))
	switch n := e.(type) {
	case *ast.ComplexLiteral:
		if z, ok := complexLiteralExact(n); ok {
			root, err := p.root(ast.NewNumberLiteral(big.NewRat(-1, 1)), big.NewRat(1, 2))
			if err != nil {
				return nil, err
			}
			return ast.NewAdd(ast.NewNumberLiteral(z.re), ast.NewMul(ast.NewNumberLiteral(z.im), root)), nil
		}
	case *ast.UnaryExpr:
		inner, err := p.extract(n.Expr, argument)
		if err != nil {
			return nil, err
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, nil
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			return p.extractPower(n, argument)
		}
		left, err := p.extract(n.Left, argument)
		if err != nil {
			return nil, err
		}
		right, err := p.extract(n.Right, argument)
		if err != nil {
			return nil, err
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, nil
	case *ast.CallExpr:
		if len(n.Args) != 1 {
			return nil, fmt.Errorf("the function %s is not one this command can undo", n.Callee.Name)
		}
		u, name := n.Args[0], n.Callee.Name
		if !p.dependsOnUnknown(e) && name != "sqrt" {
			if name == "exp" {
				if q, ok := rationalConstant(u); ok {
					return p.extractPower(ast.NewPower(ast.NewVariable("e"), ast.NewNumberLiteral(q)), argument)
				}
			}
			return nil, fmt.Errorf("%s is not a rational number or a root of one, so exact zero tests with it are not available", ast.Format(e))
		}
		switch name {
		case "sqrt":
			inner, err := p.extract(u, false)
			if err != nil {
				return nil, err
			}
			return p.root(inner, big.NewRat(1, 2))
		case "sinh", "cosh", "tanh", "coth", "sech", "csch":
			form, _ := hyperbolicAsExponentials(n)
			return p.extract(form, argument)
		case "sec", "csc":
			of := map[string]string{"sec": "cos", "csc": "sin"}[name]
			return p.extract(ast.NewDiv(one, ast.NewCall(of, u)), argument)
		case "cot":
			return p.extract(ast.NewDiv(ast.NewCall("cos", u), ast.NewCall("sin", u)), argument)
		case "log", "ln", "arctan", "atan":
			if name == "ln" {
				name = "log"
			}
			inner, err := p.extract(u, false)
			if err != nil {
				return nil, err
			}
			return p.place(sysUse{fn: name, key: ast.Format(inner), arg: inner, mult: big.NewRat(1, 1)}), nil
		case "arcsin", "asin", "arccos", "acos":
			inner, err := p.extract(u, true)
			if err != nil {
				return nil, err
			}
			return p.place(sysUse{fn: name, key: ast.Format(inner), arg: inner, mult: big.NewRat(1, 1)}), nil
		case "exp", "sin", "cos", "tan":
			inner, err := p.extract(u, true)
			if err != nil {
				return nil, err
			}
			return p.periodic(name, inner)
		}
		return nil, fmt.Errorf("the function %s is not one this command can undo", name)
	}
	return e, nil
}

func (p *sysProblem) extractPower(n *ast.BinaryExpr, argument bool) (ast.Expr, error) {
	if q, ok := rationalConstant(n.Right); ok {
		if q.IsInt() {
			base, err := p.extract(n.Left, argument)
			if err != nil {
				return nil, err
			}
			return ast.NewPower(base, ast.NewNumberLiteral(q)), nil
		}
		base, err := p.extract(n.Left, false)
		if err != nil {
			return nil, err
		}
		return p.root(base, q)
	}
	if p.dependsOnUnknown(n.Left) || !p.dependsOnUnknown(n.Right) {
		return nil, fmt.Errorf("the power %s has an exponent that is not a rational number", ast.Format(n))
	}
	// b^u = exp(u*log(b)) for a constant b, the principal value.
	exponent := n.Right
	if s, ok := n.Left.(*ast.Symbol); !ok || s.Name != "e" {
		exponent = ast.NewMul(n.Right, ast.NewCall("log", n.Left))
	}
	return p.extract(ast.NewCall("exp", exponent), argument)
}

// canonicalArgument expands an argument and prints it.
func canonicalArgument(e ast.Expr) (*spPoly, *spGens, error) {
	g := newSpGens()
	q, err := spFromAST(e, g, true)
	if err != nil {
		return nil, nil, err
	}
	if gi, ok := g.index["i"]; ok {
		q = q.reduceImaginaryUnit(gi)
	}
	return q, g, nil
}

func (p *sysProblem) root(base ast.Expr, exponent *big.Rat) (ast.Expr, error) {
	key := ast.Format(base)
	if q, g, err := canonicalArgument(base); err == nil {
		key, _ = q.format(g)
	}
	return p.place(sysUse{fn: "^", key: key, arg: base, mult: exponent}), nil
}

// periodic places exp, sin, cos or tan of arg.
func (p *sysProblem) periodic(fn string, arg ast.Expr) (ast.Expr, error) {
	q, g, err := canonicalArgument(arg)
	if err != nil {
		return nil, err
	}
	if q.isZero() {
		value := int64(0)
		if fn == "exp" || fn == "cos" {
			value = 1
		}
		return ast.NewNumberLiteral(big.NewRat(value, 1)), nil
	}
	use := func(part *spPoly) (ast.Expr, error) {
		scale := spPrimitiveScale(part, g)
		prim := part.clone()
		prim.scaleBy(new(big.Rat).Inv(scale))
		text, _ := prim.format(g)
		parsed, err := parseStandaloneExpr(text)
		if err != nil {
			return nil, err
		}
		return p.place(sysUse{fn: fn, key: text, arg: parsed, mult: scale}), nil
	}
	if fn != "exp" {
		return use(q)
	}
	// exp(c0 + c1*m1 + ...) = e^c0 * exp(m1)^c1 * ...: split only when every term but an integer
	// constant contains an unknown, so that no constant such as exp(a) or exp(1/2) is split off.
	dependent := func(k string) bool {
		idx, _ := spKeyPairs(k)
		for _, gi := range idx {
			for name := range identifiersIn(g.names[gi]) {
				if p.symbols[name] {
					return true
				}
			}
		}
		return false
	}
	split := true
	var keys []string
	for k, c := range q.terms {
		if k == "" {
			split = split && new(big.Rat).SetFrac(c, q.den).IsInt()
			continue
		}
		split = split && dependent(k)
		keys = append(keys, k)
	}
	if !split {
		return use(q)
	}
	sort.Strings(keys)
	var product ast.Expr = ast.NewNumberLiteral(big.NewRat(1, 1))
	if c := q.terms[""]; c != nil {
		product = ast.NewPower(ast.NewVariable("e"), ast.NewNumberLiteral(new(big.Rat).SetFrac(c, q.den)))
	}
	for _, k := range keys {
		part := &spPoly{terms: map[string]*big.Int{k: new(big.Int).Set(q.terms[k])}, den: new(big.Int).Set(q.den)}
		factor, err := use(part)
		if err != nil {
			return nil, err
		}
		product = ast.NewMul(product, factor)
	}
	return product, nil
}

// sysMaxMultiple bounds the multiples of one argument inside sin and cos that are expanded.
const sysMaxMultiple = 16

// sysMaxPower bounds the powers of exp(u) that stand for the exponentials of multiples of u.
const sysMaxPower = 1 << 10

// resolve turns the placeholders into atoms and returns what each stands for.
func (p *sysProblem) resolve() (map[string]ast.Expr, error) {
	group := func(u sysUse) string {
		switch u.fn {
		case "sin", "cos", "tan":
			return "trig\x00" + u.key
		}
		return u.fn + "\x00" + u.key
	}
	members := map[string][]string{}
	var groups []string
	for _, name := range p.order {
		k := group(p.uses[name])
		if members[k] == nil {
			groups = append(groups, k)
		}
		members[k] = append(members[k], name)
	}
	number := func(q *big.Rat) ast.Expr { return ast.NewNumberLiteral(q) }
	integer := func(n int64) ast.Expr { return number(big.NewRat(n, 1)) }
	replacement := map[string]ast.Expr{}
	settle := func(e ast.Expr) ast.Expr {
		return mapExprAST(e, func(n ast.Expr) ast.Expr {
			if s, ok := n.(*ast.Symbol); ok && replacement[s.Name] != nil {
				return replacement[s.Name]
			}
			return n
		})
	}
	for _, k := range groups {
		names := members[k]
		first := p.uses[names[0]]
		arg := settle(first.arg)
		lcm := big.NewInt(1)
		for _, name := range names {
			d := p.uses[name].mult.Denom()
			lcm.Mul(lcm, new(big.Int).Quo(d, new(big.Int).GCD(nil, nil, lcm, d)))
		}
		if !lcm.IsInt64() || lcm.Int64() > 1<<10 {
			return nil, fmt.Errorf("the denominators of the exponents are too large")
		}
		// multiple is the integer mult*lcm divided by common, which may be of any size.
		common := big.NewInt(1)
		multiple := func(name string) *big.Int {
			m := new(big.Rat).Mul(p.uses[name].mult, new(big.Rat).SetInt(lcm)).Num()
			return new(big.Int).Quo(m, common)
		}
		commonFactor := func() *big.Int {
			d := new(big.Int)
			for _, name := range names {
				d.GCD(nil, nil, d, new(big.Int).Abs(multiple(name)))
			}
			return d
		}
		scaled := func(q *big.Rat) ast.Expr {
			if q.Cmp(big.NewRat(1, 1)) == 0 {
				return arg
			}
			return ast.NewMul(number(q), arg)
		}
		switch first.fn {
		case "^":
			a := &sysAtom{kind: sysRoot, sym: p.fresh("solveRoot"), arg: arg, index: int(lcm.Int64())}
			p.atoms = append(p.atoms, a)
			for _, name := range names {
				replacement[name] = ast.NewPower(ast.NewVariable(a.sym), number(new(big.Rat).SetInt(multiple(name))))
			}
		case "exp":
			for _, name := range names {
				if multiple(name).CmpAbs(big.NewInt(sysMaxPower)) > 0 {
					// exp(10^20*u) as a power of exp(u) is out of reach: take exp(d*u) for the
					// largest d that all the multiples contain.
					common = commonFactor()
					break
				}
			}
			a := &sysAtom{kind: sysCall, sym: p.fresh("solveExponential"), fn: "exp", arg: scaled(new(big.Rat).SetFrac(common, lcm))}
			p.atoms = append(p.atoms, a)
			p.guards = append(p.guards, ast.NewVariable(a.sym))
			for _, name := range names {
				replacement[name] = ast.NewPower(ast.NewVariable(a.sym), number(new(big.Rat).SetInt(multiple(name))))
			}
		case "sin", "cos", "tan":
			common = commonFactor()
			functions, sizes := map[string]bool{}, map[string]bool{}
			for _, name := range names {
				functions[p.uses[name].fn], sizes[new(big.Int).Abs(multiple(name)).String()] = true, true
			}
			u := scaled(new(big.Rat).SetFrac(common, lcm))
			if len(functions) == 1 && len(sizes) == 1 {
				a := &sysAtom{kind: sysCall, sym: p.fresh("solveCircular"), fn: first.fn, arg: u}
				p.atoms = append(p.atoms, a)
				w := ast.NewVariable(a.sym)
				if a.fn == "tan" {
					p.guards = append(p.guards, ast.NewAdd(ast.NewPower(w, integer(2)), integer(1)))
				}
				for _, name := range names {
					replacement[name] = w
					if a.fn != "cos" && multiple(name).Sign() < 0 {
						replacement[name] = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: w}
					}
				}
				continue
			}
			a := &sysAtom{kind: sysSinCos, sym: p.fresh("solveSine"), cos: p.fresh("solveCosine"), arg: u}
			p.atoms = append(p.atoms, a)
			S, C := ast.NewVariable(a.sym), ast.NewVariable(a.cos)
			for _, name := range names {
				if multiple(name).CmpAbs(big.NewInt(sysMaxMultiple)) > 0 {
					return nil, fmt.Errorf("the multiples of %s inside sin and cos are too large", ast.Format(arg))
				}
				m, negative := multiple(name).Int64(), false
				if m < 0 {
					m, negative = -m, true
				}
				// (C + i*S)^m by the addition theorem.
				var sin, cos ast.Expr = integer(0), integer(1)
				for ; m > 0; m-- {
					sin, cos = ast.NewAdd(ast.NewMul(sin, C), ast.NewMul(cos, S)), ast.NewSub(ast.NewMul(cos, C), ast.NewMul(sin, S))
				}
				if negative {
					sin = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: sin}
				}
				switch p.uses[name].fn {
				case "sin":
					replacement[name] = sin
				case "cos":
					replacement[name] = cos
				default:
					replacement[name] = ast.NewDiv(sin, cos)
				}
			}
		default:
			a := &sysAtom{kind: sysCall, sym: p.fresh("solveFunction"), fn: first.fn, arg: arg}
			p.atoms = append(p.atoms, a)
			switch a.fn {
			case "log":
				p.guards = append(p.guards, arg)
			case "arctan", "atan":
				p.guards = append(p.guards, ast.NewAdd(ast.NewPower(arg, integer(2)), integer(1)))
			}
			for _, name := range names {
				replacement[name] = ast.NewVariable(a.sym)
			}
		}
	}
	return replacement, nil
}

// system builds the polynomial system in the unknowns and the symbols of the atoms. The order of
// elimination puts the unknowns that no function contains first, then the others, so that these
// stay free where there is a choice (y = exp(x) has x free), and the symbols last: a symbol that
// is determined is then a number. With rootsFirst the roots of an expression in the unknowns come
// before those unknowns instead, so that sqrt(x) is found from x and not x from sqrt(x).
func (p *sysProblem) system(polys []ast.Expr, rootsFirst bool) (s *exSystem, guard string, err error) {
	inside := map[string]bool{}
	for _, a := range p.atoms {
		collectSymbolNames(a.arg, inside)
	}
	var order, late, roots, symbols, constants []string
	for _, v := range p.vars {
		if inside[v] {
			late = append(late, v)
		} else {
			order = append(order, v)
		}
	}
	for _, a := range p.atoms {
		switch {
		case a.kind == sysRoot && !p.dependsOnUnknown(a.arg):
			constants = append(constants, a.sym)
		case a.kind == sysRoot && rootsFirst:
			roots = append(roots, a.sym)
		default:
			symbols = append(symbols, a.sym)
			if a.kind == sysSinCos {
				symbols = append(symbols, a.cos)
			}
		}
	}
	order = append(append(append(append(order, roots...), late...), symbols...), constants...)

	divisors := append([]ast.Expr(nil), p.guards...)
	for _, e := range polys {
		divisors = append(divisors, systemDivisors(e)...)
	}
	for _, a := range p.atoms {
		divisors = append(divisors, systemDivisors(a.arg)...)
	}
	var needed []ast.Expr
	for _, d := range divisors {
		if q, ok := rationalConstant(d); !ok || q.Sign() == 0 {
			needed = append(needed, d)
		}
	}
	if len(needed) > 0 {
		guard = p.fresh("solveInverse")
		order = append([]string{guard}, order...)
	}

	s = &exSystem{c: newExCtx(), isVar: map[int]int{}}
	for _, v := range order {
		gi, err := s.c.g.intern(v, false, true)
		if err != nil {
			return nil, "", err
		}
		s.isVar[gi] = len(s.vars)
		s.vars = append(s.vars, v)
	}
	add := func(e ast.Expr) error {
		frac, err := spFractionFromAST(e, spPolynomialLeaf(s.c.g))
		if err != nil {
			return fmt.Errorf("the equations are not polynomial in the unknowns and in functions of them that can be undone (%v)", err)
		}
		s.nums = append(s.nums, frac.num)
		return nil
	}
	for _, e := range polys {
		if err := add(e); err != nil {
			return nil, "", err
		}
	}
	number := func(n int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(n, 1)) }
	for _, a := range p.atoms {
		w := ast.NewVariable(a.sym)
		var relation ast.Expr
		switch a.kind {
		case sysRoot:
			relation = ast.NewSub(ast.NewPower(w, number(int64(a.index))), a.arg)
		case sysSinCos:
			relation = ast.NewSub(ast.NewAdd(ast.NewPower(w, number(2)), ast.NewPower(ast.NewVariable(a.cos), number(2))), number(1))
		default:
			continue
		}
		if err := add(relation); err != nil {
			return nil, "", err
		}
	}
	if guard != "" {
		if err := s.addGuard(guard, needed); err != nil {
			return nil, "", err
		}
	}
	return s, guard, s.c.checkConstants()
}

// sysState is a solution on the way back: the value of every unknown and symbol, as text in the
// symbols still free, and the expressions in them that must not vanish.
type sysState struct {
	vals  map[string]string
	conds []string
	// integers names the integer parameters in this solution, and integerConds holds the
	// conditions on them, as the one-unknown solver prints them.
	integers     []string
	integerConds []string
}

func (st *sysState) substitute(name, value string) (*sysState, error) {
	next := &sysState{
		vals:         make(map[string]string, len(st.vals)),
		integers:     append([]string(nil), st.integers...),
		integerConds: append([]string(nil), st.integerConds...),
	}
	binding := map[string]string{name: value}
	for k, v := range st.vals {
		if !identifiersIn(v)[name] {
			next.vals[k] = v
			continue
		}
		text, err := SubsExprString(v, binding)
		if err != nil {
			return nil, err
		}
		next.vals[k] = tidySystemText(text)
	}
	for _, c := range st.conds {
		if identifiersIn(c)[name] {
			text, err := SubsExprString(c, binding)
			if err != nil {
				return nil, err
			}
			c = tidySystemText(text)
		}
		next.conds = append(next.conds, c)
	}
	return next, nil
}

// tidySystemText simplifies a value for display: the shorter of its expanded form, which is how
// the one-unknown solver prints, and the answer of the certified simplifier.
func tidySystemText(text string) string {
	if exAtomic(text) && !strings.Contains(text, "(") {
		return text
	}
	size := func(s string) int { return len(strings.ReplaceAll(s, " ", "")) }
	best := text
	if s, err := SimplifyAutoString(text); err == nil && exCleanText(s) {
		best = s
	}
	if flat, _, err := ExpandFlatString(text); err == nil && exCleanText(flat) && (size(flat) <= size(best) || size(flat) <= size(best)+4 && identifiersIn(flat)["pi"] || strings.Contains(best, "1i)")) {
		best = flat
	}
	best = strings.ReplaceAll(best, "(0+1i)", "i")
	if strings.HasPrefix(best, "(") && exAtomic("f"+best) {
		best = strings.TrimSpace(best[1 : len(best)-1])
	}
	return best
}

func systemIsRational(text string) bool {
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return false
	}
	_, ok := rationalConstant(parsed)
	return ok
}

type sysBack struct {
	p        *sysProblem
	integers map[string]bool // every name used for an integer parameter
}

// integerName returns a name for one more integer parameter of the solution st: the first of the
// solver's names that neither the input nor st uses. Another solution may use it again, as the
// members of a list of general solutions do.
func (b *sysBack) integerName(st *sysState) string {
	used := map[string]bool{}
	for name := range b.p.used {
		used[name] = true
	}
	for _, name := range st.integers {
		used[name] = true
	}
	for _, name := range solveIntegerNames {
		if !used[name] {
			b.integers[name] = true
			return name
		}
	}
	name := unusedSymbol(solveIntegerNames[0], used)
	b.integers[name] = true
	return name
}

// free lists the free unknowns and symbols of the state in text, other the remaining names (the
// parameters and the integer parameters).
func (b *sysBack) free(st *sysState, text string) (free, other []string) {
	expr, err := parseStandaloneExpr(text)
	if err != nil {
		return nil, nil
	}
	names := map[string]bool{}
	collectSymbolNames(expr, names)
	for name := range names {
		switch {
		case exIsNumberSymbol(name) || name == "i":
		case st.vals[name] == name:
			free = append(free, name)
		default:
			other = append(other, name)
		}
	}
	sort.Strings(free)
	sort.Strings(other)
	return free, other
}

func (a *sysAtom) isSymbol(name string) bool { return name == a.sym || (a.cos != "" && name == a.cos) }

func sysContains(list []string, name string) bool {
	for _, s := range list {
		if s == name {
			return true
		}
	}
	return false
}

// text is f(arg) with the values of the state in arg.
func (a *sysAtom) argText(st *sysState) (string, error) {
	return SubsExprString(ast.Format(a.arg), st.vals)
}

func rootText(base string, index int) string {
	if index == 2 {
		return "sqrt(" + base + ")"
	}
	return fmt.Sprintf("(%s)^(1/%d)", base, index)
}

// mixed reports that an unknown occurs both inside the function of a and outside it.
func (b *sysBack) mixed(a *sysAtom) error {
	function := a.sym
	if a.kind == sysSinCos {
		function = a.cos
	}
	function = b.p.showAtoms(function)
	unknown := "an unknown"
	for _, v := range b.p.vars {
		if identifiersIn(function)[v] {
			unknown = v
			break
		}
	}
	return fmt.Errorf("the equations tie %s to %s, so %s cannot be isolated by substitution. Such an equation can have infinitely many complex solutions, and no list of them is proved complete (nsolve finds single real ones)", unknown, function, unknown)
}

// goBack imposes w = f(A) for every atom on one solution of the polynomial system.
func (b *sysBack) goBack(st *sysState, pending []*sysAtom) ([]*sysState, error) {
	if len(pending) == 0 {
		return []*sysState{st}, nil
	}
	without := func(k int) []*sysAtom {
		return append(append([]*sysAtom(nil), pending[:k]...), pending[k+1:]...)
	}
	// Symbols the polynomial system leaves free.
	for k, a := range pending {
		if st.vals[a.sym] != a.sym || (a.kind == sysSinCos && st.vals[a.cos] != a.cos) {
			continue
		}
		arg, err := a.argText(st)
		if err != nil {
			return nil, err
		}
		if used := identifiersIn(arg); used[a.sym] || (a.cos != "" && used[a.cos]) {
			continue
		}
		var next *sysState
		switch a.kind {
		case sysRoot:
			next, err = st.substitute(a.sym, rootText(arg, a.index))
		case sysCall:
			next, err = st.substitute(a.sym, a.fn+"("+arg+")")
		case sysSinCos:
			if next, err = st.substitute(a.sym, "sin("+arg+")"); err == nil {
				next, err = next.substitute(a.cos, "cos("+arg+")")
			}
		}
		if err != nil {
			return nil, err
		}
		return b.goBack(next, without(k))
	}
	// Constraints. One that cannot be imposed yet may become possible after another.
	var firstErr error
	for k, a := range pending {
		states, err := b.impose(st, a)
		if err != nil {
			if firstErr == nil {
				firstErr = err
			}
			continue
		}
		var out []*sysState
		for _, next := range states {
			more, err := b.goBack(next, without(k))
			if err != nil {
				return nil, err
			}
			out = append(out, more...)
		}
		return out, nil
	}
	return nil, firstErr
}

// impose returns the states in which a.sym = f(arg) holds.
func (b *sysBack) impose(st *sysState, a *sysAtom) ([]*sysState, error) {
	value := st.vals[a.sym]
	if a.kind == sysRoot {
		keep, err := b.principal(st, a)
		if err != nil || !keep {
			return nil, err
		}
		return []*sysState{st}, nil
	}
	arg, err := a.argText(st)
	if err != nil {
		return nil, err
	}
	argFree, argOther := b.free(st, arg)
	valueFree, valueOther := b.free(st, value)
	shown := a.fn + "(" + arg + ")"
	checks := [][2]string{{shown, value}}
	if a.kind == sysSinCos {
		shown = "sin(" + arg + ")"
		cosine := st.vals[a.cos]
		f, o := b.free(st, cosine)
		valueFree, valueOther = append(valueFree, f...), append(valueOther, o...)
		checks = [][2]string{{shown, value}, {"cos(" + arg + ")", cosine}}
	}
	if len(argFree) == 0 {
		if len(argOther)+len(valueFree)+len(valueOther) > 0 {
			return nil, fmt.Errorf("whether %s = %s holds depends on the symbols in it", shown, value)
		}
		for _, c := range checks {
			equal, err := systemConstantsEqual(c[0], c[1])
			if err != nil || !equal {
				return nil, err
			}
		}
		return []*sysState{st}, nil
	}
	if a.kind == sysSinCos && len(valueFree)+len(valueOther) > 0 {
		for _, v := range argFree {
			if sysContains(valueFree, v) {
				return nil, b.mixed(a)
			}
		}
		return nil, fmt.Errorf("sin and cos of %s are given by expressions with symbols in them, and the angle is not determined from those", b.p.showAtoms(arg))
	}
	for _, v := range argFree {
		if !sysContains(b.p.vars, v) {
			continue
		}
		if sysContains(valueFree, v) {
			// One equation in v alone (log(v) = -log(v)) is still one the solver may take.
			if len(argFree)+len(valueFree) == 2 && len(argOther)+len(valueOther) == 0 {
				if states, err := b.solveFor(st, a, arg, v, true, checks); err == nil {
					return states, nil
				}
			}
			continue
		}
		alone := len(argFree) == 1 && len(argOther)+len(valueFree)+len(valueOther) == 0
		if !alone && !linearWithNumericSlope(arg, v) {
			continue
		}
		states, err := b.solveFor(st, a, arg, v, alone, checks)
		if err != nil {
			return nil, err
		}
		return states, nil
	}
	for _, v := range argFree {
		if sysContains(valueFree, v) || !sysContains(b.p.vars, v) {
			return nil, b.mixed(a)
		}
	}
	return nil, fmt.Errorf("%s = %s could not be solved for one of its unknowns", b.p.showAtoms(shown), b.p.showAtoms(value))
}

// linearWithNumericSlope reports that text = q*v + r with a nonzero number q and r free of v.
func linearWithNumericSlope(text, v string) bool {
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return false
	}
	p, g, err := canonicalArgument(parsed)
	if err != nil {
		return false
	}
	gi, ok := g.index[v]
	if !ok {
		return false
	}
	for j, name := range g.names {
		if j != gi && identifiersIn(name)[v] {
			return false
		}
	}
	coeffs := exCoefficientsIn(p, gi)
	return len(coeffs) == 2 && len(coeffs[1].terms) == 1 && coeffs[1].terms[""] != nil
}

// solveFor solves f(arg) = value for the free unknown v. alone: the equation has no other symbol.
func (b *sysBack) solveFor(st *sysState, a *sysAtom, arg, v string, alone bool, checks [][2]string) ([]*sysState, error) {
	equation, selector := checks[0], checks[0]
	if a.kind == sysSinCos {
		// Solve one of cos(arg) = C and sin(arg) = S, the one with a rational value if there is
		// one (its inverse may be a rational multiple of pi), and select with the other.
		equation = checks[1]
		if systemIsRational(checks[0][1]) && !systemIsRational(checks[1][1]) {
			equation, selector = checks[0], checks[1]
		}
	}
	var guards, kept []string
	for _, c := range st.conds {
		free, other := b.free(st, c)
		if alone && len(free) == 1 && free[0] == v && len(other) == 0 {
			guards = append(guards, c)
		} else {
			kept = append(kept, c)
		}
	}
	text := equation[0] + " = " + equation[1]
	res, err := solveEquationGuarded(text, v, guards)
	if err != nil && len(guards) > 0 {
		guards, kept = nil, st.conds
		res, err = solveEquationGuarded(text, v, nil)
	}
	if err != nil {
		return nil, fmt.Errorf("%s (%v)", b.p.showAtoms(text), strings.TrimPrefix(err.Error(), ErrSolveDeclined.Error()+": "))
	}
	integer := ""
	if len(res.Parameters) > 0 {
		integer = b.integerName(st)
	}
	var out []*sysState
	for k, solution := range res.Solutions {
		condition := res.Conditions[k]
		if integer != "" && integer != res.Parameters[0] {
			// The solver's own name is not in the equation, so every occurrence is the parameter.
			name := regexp.MustCompile(`\b` + res.Parameters[0] + `\b`)
			solution, condition = name.ReplaceAllLiteralString(solution, integer), name.ReplaceAllLiteralString(condition, integer)
		}
		base := *st
		base.conds = kept
		next, err := base.substitute(v, "("+solution+")")
		if err != nil {
			return nil, err
		}
		next.vals[v] = tidySystemText(solution)
		if integer != "" {
			next.integers = append(next.integers, integer)
		}
		if condition != "" {
			next.integerConds = append(next.integerConds, strings.Split(condition, " and ")...)
		}
		if a.kind == sysSinCos {
			// cos(arg) = C holds for every member and S^2 + C^2 = 1, so sin(arg) is S or -S, and
			// the same at every member; likewise with sin and cos exchanged.
			member, err := SubsExprString("("+selector[0]+") - ("+selector[1]+")", map[string]string{v: "(" + solution + ")"})
			if err != nil {
				return nil, err
			}
			keep, err := b.selects(member, selector[1], len(res.Parameters) > 0)
			if err != nil {
				return nil, err
			}
			if !keep {
				continue
			}
		}
		out = append(out, next)
	}
	return out, nil
}

// selects decides whether difference = f(arg) - value is zero, where f(arg) is known to be value
// or -value, the same at every member: difference is 0 or -2*value, so its size against that of
// value decides, however small value is.
func (b *sysBack) selects(difference, value string, integer bool) (bool, error) {
	if zero, err := solveDecideZero(value); err != nil || zero {
		return zero, err
	}
	undecided := fmt.Errorf("the sign of %s is not decided", b.p.showAtoms(value))
	v, ok := systemValue(value, nil)
	if !ok || cmplx.Abs(v) < 1e-60 { // too close to the rounding errors at 256 bits
		return false, undecided
	}
	equal, opposite := 0, 0
	for _, n := range []float64{0, 1, -2} {
		d, ok := systemValue(difference, b.samplePoint(difference, n))
		if !ok {
			return false, fmt.Errorf("%s has no value at a sample point", b.p.showAtoms(difference))
		}
		switch ratio := cmplx.Abs(d) / cmplx.Abs(v); {
		case ratio < 0.1:
			equal++
		case math.Abs(ratio-2) < 0.1:
			opposite++
		default:
			return false, undecided
		}
		if !integer {
			break
		}
	}
	if equal > 0 && opposite > 0 {
		return false, undecided
	}
	return equal > 0, nil
}

// samplePoint gives every symbol of text a value: n and its neighbours for integer parameters,
// fixed complex numbers for the others.
func (b *sysBack) samplePoint(text string, n float64) map[string]complex128 {
	expr, err := parseStandaloneExpr(text)
	if err != nil {
		return nil
	}
	names := map[string]bool{}
	collectSymbolNames(expr, names)
	list := make([]string, 0, len(names))
	for name := range names {
		if !exIsNumberSymbol(name) && name != "i" {
			list = append(list, name)
		}
	}
	sort.Strings(list)
	point := map[string]complex128{}
	for k, name := range list {
		if b.integers[name] {
			point[name] = complex(n+float64(k), 0)
		} else {
			point[name] = complex(0.37+0.21*float64(k)+0.13*n, 0.11+0.05*n)
		}
	}
	return point
}

// systemValue evaluates text in 256-bit arithmetic.
func systemValue(text string, point map[string]complex128) (complex128, bool) {
	ev, err := NewAnswerEvaluator(text, "")
	if err != nil {
		return 0, false
	}
	v := ev.Eval(point)
	if v.Err != "" {
		return 0, false
	}
	re, _ := v.Re.Float64()
	im, _ := v.Im.Float64()
	return complex(re, im), !cmplx.IsNaN(complex(re, im)) && !cmplx.IsInf(complex(re, im))
}

// systemConstantsEqual decides a = b for two constant expressions (solveDecideZero).
func systemConstantsEqual(a, b string) (bool, error) {
	zero, err := solveDecideZero("(" + a + ") - (" + b + ")")
	if err != nil {
		return false, fmt.Errorf("whether %s and %s are equal is not decided", a, b)
	}
	return zero, nil
}

// principal decides whether the value s of a root symbol is the principal q-th root of s^q.
func (b *sysBack) principal(st *sysState, a *sysAtom) (bool, error) {
	value := st.vals[a.sym]
	free, other := b.free(st, value)
	if len(free)+len(other) == 0 {
		principal, decided := solveIsPrincipalRoot(value, a.index)
		if !decided {
			return false, fmt.Errorf("the branch of the root %s is not decided", value)
		}
		return principal, nil
	}
	arg, err := a.argText(st)
	if err != nil {
		return false, err
	}
	if solveProvedZero("(" + value + ") - " + rootText(arg, a.index)) {
		return true, nil
	}
	if a.index == 2 && solveProvedZero("("+value+") + "+rootText(arg, a.index)) {
		return false, nil // the other square root; it is the same one where the root is 0
	}
	return false, fmt.Errorf("the branch of %s depends on the symbols in it", rootText(b.p.showAtoms(arg), a.index))
}

// showAtoms writes the functions for their symbols in a message.
func (p *sysProblem) showAtoms(text string) string {
	for k := len(p.atoms) - 1; k >= 0; k-- {
		a := p.atoms[k]
		arg := ast.Format(a.arg)
		shown := map[string]string{a.sym: a.fn + "(" + arg + ")"}
		switch a.kind {
		case sysRoot:
			shown[a.sym] = rootText(arg, a.index)
		case sysSinCos:
			shown = map[string]string{a.sym: "sin(" + arg + ")", a.cos: "cos(" + arg + ")"}
		}
		for name, function := range shown {
			text = regexp.MustCompile(`\b`+name+`\b`).ReplaceAllLiteralString(text, function)
		}
	}
	return text
}

// solveWideSystem solves a system that the finite polynomial solver does not cover: unknowns in
// denominators, infinitely many solutions, functions of the unknowns. texts are the equations as
// lhs - rhs, and used holds every name written in the input.
func solveWideSystem(exprs []ast.Expr, texts, vars []string, used map[string]bool) (*SystemSolution, error) {
	p := &sysProblem{vars: vars, exprs: exprs, used: used, symbols: map[string]bool{}, uses: map[string]sysUse{}}
	for _, v := range vars {
		p.symbols[v] = true
	}
	polys := make([]ast.Expr, len(exprs))
	for i, e := range exprs {
		var err error
		if polys[i], err = p.extract(e, false); err != nil {
			return nil, fmt.Errorf("equation %d: %v", i+1, err)
		}
	}
	replacement, err := p.resolve()
	if err != nil {
		return nil, err
	}
	rootsOfUnknowns := false
	for i := range polys {
		polys[i] = mapExprAST(polys[i], func(n ast.Expr) ast.Expr {
			if s, ok := n.(*ast.Symbol); ok && replacement[s.Name] != nil {
				return replacement[s.Name]
			}
			return n
		})
	}
	for _, a := range p.atoms {
		rootsOfUnknowns = rootsOfUnknowns || a.kind == sysRoot && p.dependsOnUnknown(a.arg)
	}
	res, err := p.solve(polys, texts, false)
	if err != nil && rootsOfUnknowns {
		if other, otherErr := p.solve(polys, texts, true); otherErr == nil {
			return other, nil
		}
	}
	if err != nil {
		if _, input := err.(*ExactInputError); input {
			return nil, err
		}
		return nil, fmt.Errorf("%s", p.showAtoms(err.Error()))
	}
	return res, nil
}

// solve runs one order of elimination and the way back.
func (p *sysProblem) solve(polys []ast.Expr, texts []string, rootsFirst bool) (*SystemSolution, error) {
	s, guard, err := p.system(polys, rootsFirst)
	if err != nil {
		return nil, err
	}
	s.rootTexts = p.rootTexts(s)
	branches, err := s.decompose()
	if err != nil {
		return nil, err
	}
	// Conditions that always hold: exp(u) != 0 and tan(u)^2 + 1 != 0.
	trivial := map[string]bool{}
	for _, a := range p.atoms {
		if a.kind == sysCall && a.fn == "exp" {
			trivial[a.sym] = true
		}
		if a.kind == sysCall && a.fn == "tan" {
			trivial[a.sym+"^2 + 1"] = true
		}
	}
	back := &sysBack{p: p, integers: map[string]bool{}}
	var states []*sysState
	for _, br := range branches {
		var conds []string
		for _, c := range s.denominators(br) {
			if !trivial[c] {
				conds = append(conds, c)
			}
		}
		rows, err := s.emit(br)
		if err != nil {
			return nil, err
		}
		for _, row := range rows {
			st := &sysState{vals: map[string]string{}, conds: conds}
			for j, v := range s.vars {
				if v != guard {
					st.vals[v] = tidySystemText(row[j])
				}
			}
			more, err := back.goBack(st, p.atoms)
			if err != nil {
				return nil, err
			}
			states = append(states, more...)
		}
	}
	res := &SystemSolution{Variables: p.vars, Method: "groebner", Solutions: [][]string{}}
	if len(p.atoms) > 0 {
		res.Method = "substitution"
	}
	if err := back.finish(res, states, texts); err != nil {
		return nil, err
	}
	res.Conditions = s.c.conditions()
	return res, nil
}

// rootTexts names the roots of a generator that are known without solving for them: the symbol
// of a root of index q with s^q = b is the principal root of b, and the others are no solutions;
// S = sin(u) beside a free C = cos(u) stands for itself, since the two square roots of 1 - C^2
// are both reached as u varies. The roots of s^2 = b with a symbol in b are written as plain
// square roots.
func (p *sysProblem) rootTexts(s *exSystem) func(exBranch, int, string) ([]string, bool) {
	position := map[string]int{}
	for j, v := range s.vars {
		position[v] = j
	}
	return func(br exBranch, k int, constant string) ([]string, bool) {
		name := s.vars[br.gens[k]]
		for _, a := range p.atoms {
			switch {
			case a.sym != name:
			case a.kind == sysRoot && constant != "" && br.t.deg[k] == a.index:
				return []string{rootText(constant, a.index)}, true
			case a.kind == sysSinCos && br.free[position[a.cos]] && br.t.deg[k] == 2:
				return []string{name}, true
			}
		}
		if br.t.deg[k] == 2 && constant != "" && !systemIsRational(constant) {
			return []string{rootText(constant, 2), "-" + rootText(constant, 2)}, true
		}
		return nil, false
	}
}

// finish decides the conditions left, checks every solution in the equations as typed, and
// writes the result: families first, those with more free unknowns before those with fewer, then
// the single solutions in the order of exSortSolutions.
func (b *sysBack) finish(res *SystemSolution, states []*sysState, texts []string) error {
	type solution struct {
		row, free, conds []string
	}
	var list []solution
	seen := map[string]bool{}
	for _, st := range states {
		sol := solution{free: []string{}, conds: []string{}}
		for _, v := range b.p.vars {
			sol.row = append(sol.row, st.vals[v])
			if st.vals[v] == v {
				sol.free = append(sol.free, v)
			}
		}
		keep := true
		for _, c := range st.conds {
			if free, other := b.free(st, c); len(free)+len(other) > 0 {
				sol.conds = append(sol.conds, c+" != 0")
				continue
			}
			zero, err := solveDecideZero(c)
			if err != nil {
				return err
			}
			if zero {
				// The formula of this family has no value here. The solutions with c = 0 are a
				// subsystem of their own (solve_system_families.go).
				keep = false
			}
		}
		for _, c := range st.integerConds {
			if !slices.Contains(sol.conds, c) {
				sol.conds = append(sol.conds, c)
			}
		}
		if keep {
			bounds, err := b.realMemberConditions(sol.row, st.integers, sol.conds)
			if err != nil {
				return err
			}
			sol.conds = append(sol.conds, bounds...)
		}
		key := strings.Join(sol.row, "\x00") + "\x01" + strings.Join(sol.conds, "\x00")
		if !keep || seen[key] {
			continue
		}
		seen[key] = true
		for k, text := range texts {
			if err := b.check(sol.row, sol.conds, text); err != nil {
				return fmt.Errorf("a solution failed the numeric check against equation %d (%v), so the solution set is not established", k+1, err)
			}
		}
		list = append(list, sol)
	}
	sort.SliceStable(list, func(x, y int) bool { return len(list[x].free) > len(list[y].free) })
	families := 0
	var single [][]string
	conditions := map[string][][]string{} // by row, in the order of the list
	for _, sol := range list {
		if len(sol.free) > 0 {
			families++
		} else {
			single = append(single, sol.row)
			key := strings.Join(sol.row, "\x00")
			conditions[key] = append(conditions[key], sol.conds)
		}
	}
	anyFree, anyConds := families > 0, false
	names := map[string]bool{}
	for k, sol := range list {
		if k < families {
			res.Solutions, res.Free, res.SolutionConditions = append(res.Solutions, sol.row), append(res.Free, sol.free), append(res.SolutionConditions, sol.conds)
		}
		anyConds = anyConds || len(sol.conds) > 0
		for name := range identifiersIn(sol.row...) {
			names[name] = true
		}
	}
	exSortSolutions(single)
	for _, row := range single {
		key := strings.Join(row, "\x00")
		res.Solutions, res.Free = append(res.Solutions, row), append(res.Free, []string{})
		res.SolutionConditions = append(res.SolutionConditions, conditions[key][0])
		conditions[key] = conditions[key][1:]
	}
	if !anyFree {
		res.Free = nil
	}
	if !anyConds {
		res.SolutionConditions = nil
	}
	for name := range b.integers {
		if names[name] {
			res.Parameters = append(res.Parameters, name)
		}
	}
	rank := func(name string) int {
		for k, preferred := range solveIntegerNames {
			if name == preferred {
				return k
			}
		}
		return len(solveIntegerNames)
	}
	sort.Slice(res.Parameters, func(x, y int) bool {
		p, q := res.Parameters[x], res.Parameters[y]
		if rank(p) != rank(q) {
			return rank(p) < rank(q)
		}
		return p < q
	})
	res.Consistent = len(res.Solutions) > 0
	return nil
}

// check evaluates an equation at a solution, at a few sample values of the free symbols that
// satisfy the conditions.
func (b *sysBack) check(row, conds []string, text string) error {
	bindings := map[string]string{}
	for j, v := range b.p.vars {
		bindings[v] = "(" + row[j] + ")"
	}
	substituted, err := SubsExprString(text, bindings)
	if err != nil {
		return err
	}
	all := substituted + " + " + strings.Join(append([]string{"0"}, row...), " + ")
	checked := 0
	for k, point := range b.samplePoints(all+" + "+conditionTerms(conds), conds) {
		if k >= 4 && checked > 0 {
			break // the points further out are for families with a bound, "n <= -5"
		}
		if !systemConditionsHold(conds, point) {
			continue
		}
		v, ok := systemValue(substituted, point)
		if !ok {
			continue
		}
		if size := cmplx.Abs(v); size > 1e-20 || solveProvedNonzero(substituted) {
			return fmt.Errorf("it leaves %.3g", size)
		}
		checked++
	}
	if checked == 0 {
		return fmt.Errorf("it could not be evaluated")
	}
	return nil
}

// conditionSides splits "a != b", "a >= b", "a <= b" or "a = b".
func conditionSides(condition string) (left, relation, right string, ok bool) {
	for _, relation := range []string{"!=", ">=", "<=", "="} {
		if sides := strings.SplitN(condition, " "+relation+" ", 2); len(sides) == 2 {
			return sides[0], relation, sides[1], true
		}
	}
	return "", "", "", false
}

// conditionTerms is a sum in which every symbol of the conditions occurs.
func conditionTerms(conds []string) string {
	terms := []string{"0"}
	for _, c := range conds {
		if left, _, right, ok := conditionSides(c); ok {
			terms = append(terms, "("+left+")", "("+right+")")
		}
	}
	return strings.Join(terms, " + ")
}

func hasBound(conds []string) bool {
	return slices.ContainsFunc(conds, func(c string) bool {
		_, relation, _, ok := conditionSides(c)
		return ok && (relation == ">=" || relation == "<=")
	})
}

// samplePoints gives the symbols of text values at points near 0 first, then further out, and then
// with integer parameters of different signs, and last at the bounds that conds state, "n >= 3183". With an
// inequality among conds they are real: it has no meaning at others.
func (b *sysBack) samplePoints(text string, conds []string) []map[string]complex128 {
	values := []float64{1, -2, 3, 6, 0, -7, 12, -25, 50, -101, 202}
	var points []map[string]complex128
	for _, n := range values {
		points = append(points, b.samplePoint(text, n))
	}
	var integers []string
	for _, name := range slices.Sorted(maps.Keys(points[0])) {
		if b.integers[name] {
			integers = append(integers, name)
		}
	}
	if len(integers) > 1 {
		for _, n := range values {
			for _, m := range values {
				point := maps.Clone(points[0])
				for k, name := range integers {
					point[name] = complex([]float64{n, m}[k%2], 0)
				}
				points = append(points, point)
			}
		}
	}
	points = append(points, b.pointsAtBounds(points[0], conds)...)
	if hasBound(conds) {
		for _, point := range points {
			for name, v := range point {
				point[name] = complex(real(v), 0)
			}
		}
	}
	return points
}

// pointsAtBounds moves every integer parameter with a bound to it, just outside it and further inside.
func (b *sysBack) pointsAtBounds(start map[string]complex128, conds []string) []map[string]complex128 {
	if start == nil {
		return nil // the text has no reading
	}
	var points []map[string]complex128
	for _, inside := range []int64{0, 1, 2, 5, -1} {
		point, moved := maps.Clone(start), false
		for _, c := range conds {
			name, relation, right, ok := conditionSides(c)
			bound, err := strconv.ParseInt(right, 10, 64)
			if !ok || err != nil || !b.integers[name] || relation != ">=" && relation != "<=" {
				continue
			}
			if relation == "<=" {
				bound -= inside
			} else {
				bound += inside
			}
			point[name], moved = complex(float64(bound), 0), true
		}
		if moved {
			points = append(points, point)
		}
	}
	return points
}

func systemConditionsHold(conds []string, point map[string]complex128) bool {
	const noise = 1e-10
	for _, c := range conds {
		left, relation, right, ok := conditionSides(c)
		if !ok {
			return false
		}
		v, ok := systemValue("("+left+") - ("+right+")", point)
		if !ok {
			return false
		}
		isZero, isReal := cmplx.Abs(v) < noise, math.Abs(imag(v)) < noise
		if holds := map[string]bool{
			"!=": !isZero,
			"=":  isZero,
			">=": isReal && real(v) > -noise,
			"<=": isReal && real(v) < noise,
		}[relation]; !holds {
			return false
		}
	}
	return true
}
