package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// Limits of expressions with the Bessel functions J, Y, I and K, which the differential field of limit_string.go does
// not have.
//
//  1. At a finite point, the expansion of bessel_series.go in h = x - p. For a limit from one side x = p +- h with
//     h -> 0+, and ln h is a constant of the engine: h^k (ln h)^m -> 0 for k > 0, so that the leading power of h, and
//     in its coefficient the leading power of ln h, decide.
//
//  2. At infinity, and for other orders at 0, term by term of a sum. In a product a Bessel function is replaced by
//     its limiting form, to which its ratio tends to 1, from the NIST Handbook: for u -> 0+
//
//     J_nu(u), I_nu(u) ~ (u/2)^nu/Gamma(nu+1)      (10.7.3), (10.30.1),
//     Y_nu(u) ~ -Gamma(nu) (u/2)^(-nu)/pi,  Y_0(u) ~ (2/pi) ln u          (10.7.4), (10.7.1),
//     K_nu(u) ~ Gamma(nu) (u/2)^(-nu)/2,  K_0(u) ~ -ln u                  (10.30.2), (10.30.3),  nu > 0,
//
//     and for u -> +oo
//
//     I_nu(u) ~ e^u/sqrt(2 pi u),  K_nu(u) ~ sqrt(pi/(2u)) e^(-u)         (10.30.4), (10.25.3).
//
//     J_nu(u) and Y_nu(u) oscillate there and are O(u^(-1/2)) (10.7.8): a product with them has the limit 0 when it has
//     with u^(-1/2) in their place, and otherwise is not decided.

// errBesselLimit is the decline of a limit with a Bessel function.
var errBesselLimit = fmt.Errorf("%w: the expansions of the Bessel functions do not decide it", errLimitUndetermined)

// limitOfBessel is the limit of an expression with a Bessel function. handled is false for one without.
func limitOfBessel(expr ast.Expr, variable string, kind limitPointKind, point ast.Expr, dir string) (out string, handled bool, err error) {
	if !containsBesselCall(expr) {
		return "", false, nil
	}
	expr, _ = besselFoldAll(expr)
	if kind != limitPointFinite {
		if kind == limitPointNegInf {
			expr = substituteSymbolAST(cloneExprAST(expr), variable, negatedAST(&ast.Symbol{Name: variable}))
		}
		if out, ok := besselLimitByTerms(expr, variable, true); ok {
			return out, true, nil
		}
		return "", true, errBesselLimit
	}
	if containsVariable(point, variable) || containsVariable(point, "oo") {
		return "", true, errBesselLimit
	}
	if t, s, ok := besselExpand(expr, variable, point, false); ok {
		if out, ok := t.besselLimitOf(s, dir); ok {
			return out, true, nil
		}
	}
	if dir == "" {
		return "", true, fmt.Errorf("%w; a limit from one side needs --direction", errBesselLimit)
	}
	step := unusedSymbol("besselLimitH", identifiersIn(ast.Format(expr), ast.Format(point), variable))
	h := ast.Expr(&ast.Symbol{Name: step})
	if dir == "-" {
		h = negatedAST(h)
	}
	if !isZeroAST(point) {
		h = ast.NewAdd(cloneExprAST(point), h)
	}
	expr = substituteSymbolAST(cloneExprAST(expr), variable, h)
	if t, s, ok := besselExpand(expr, step, integerAST(0), true); ok {
		if out, ok := t.besselLimitOf(s, "+"); ok {
			return out, true, nil
		}
	}
	if out, ok := besselLimitByTerms(expr, step, false); ok {
		return out, true, nil
	}
	return "", true, errBesselLimit
}

// besselExpand is the expansion of expr around a point, far enough to have its leading term or to be O(h).
func besselExpand(expr ast.Expr, variable string, point ast.Expr, logarithms bool) (*tsEngine, *tsSeries, bool) {
	for _, work := range []int{2, 6, 14, 30, 60} {
		t := &tsEngine{g: newSpGens(), variable: variable, work: work}
		if logarithms {
			t.logarithm = "log(" + variable + ")"
		}
		at, err := spFromAST(point, t.g, true)
		if err != nil {
			return nil, nil, false
		}
		t.point = t.reduce(at)
		x := &tsSeries{c: []*spPoly{t.point, spConst(big.NewRat(1, 1))}, prec: tsUnbounded}
		s, err := t.eval(expr, map[string]*tsSeries{variable: t.trim(x)})
		if err == errSeriesWiden || err == nil && len(s.c) == 0 && s.prec < 0 {
			continue
		}
		if err != nil {
			return nil, nil, false
		}
		return t, s, true
	}
	return nil, nil, false
}

// besselLimitOf reads the limit for h -> 0 off an expansion: for h -> 0+ with dir "+", 0- with "-", and both for "".
func (t *tsEngine) besselLimitOf(s *tsSeries, dir string) (string, bool) {
	if len(s.c) == 0 || s.val > 0 {
		return "0", true
	}
	if s.val == 0 && s.prec < 0 {
		return "", false
	}
	lead := t.reduce(s.c[0])
	power := 0 // of the logarithm
	if t.logarithm != "" {
		var ok bool
		if lead, power, ok = t.leadingLogarithm(lead); !ok {
			return "", false
		}
	}
	if s.val == 0 && power < 0 {
		return "0", true
	}
	if s.val == 0 && power == 0 {
		text, _ := lead.format(t.g)
		return text, true
	}
	sign := t.constantSign(lead)
	if sign == 0 {
		return "", false
	}
	if power%2 != 0 {
		sign = -sign // ln h -> -oo
	}
	if s.val%2 != 0 && dir != "+" {
		if dir == "" {
			return limitDoesNotExist, true
		}
		sign = -sign
	}
	if sign > 0 {
		return limitPositiveInfinity, true
	}
	return limitNegativeInfinity, true
}

// leadingLogarithm is the coefficient of the highest power of the logarithm in p, and that power.
func (t *tsEngine) leadingLogarithm(p *spPoly) (lead *spPoly, power int, ok bool) {
	parts := map[int]*spPoly{}
	first := true
	for key, c := range p.terms {
		exponent := 0
		rest := spConst(new(big.Rat).SetFrac(c, p.den))
		idx, exp := spKeyPairs(key)
		for j, gi := range idx {
			if !strings.Contains(t.g.names[gi], t.variable) {
				factor, err := spGen(gi).pow(exp[j])
				if err != nil {
					return nil, 0, false
				}
				if rest, err = rest.mul(factor); err != nil {
					return nil, 0, false
				}
				continue
			}
			if t.g.names[gi] != t.logarithm {
				return nil, 0, false
			}
			if t.g.inverse[gi] {
				exponent -= exp[j]
			} else {
				exponent += exp[j]
			}
		}
		if parts[exponent] == nil {
			parts[exponent] = spZero()
		}
		parts[exponent] = parts[exponent].add(rest, 1)
		if first || exponent > power {
			power, first = exponent, false
		}
	}
	if parts[power] == nil || parts[power].isZero() {
		return nil, 0, false
	}
	return parts[power], power, true
}

// mentionsLogarithm reports a generator of p with the variable in it, which only the logarithm brings.
func (t *tsEngine) mentionsLogarithm(p *spPoly) bool {
	for key := range p.terms {
		idx, _ := spKeyPairs(key)
		for _, gi := range idx {
			if strings.Contains(t.g.names[gi], t.variable) {
				return true
			}
		}
	}
	return false
}

// besselLimitByTerms is the limit for variable -> +oo, or -> 0+, by the limiting forms of the header.
func besselLimitByTerms(expr ast.Expr, variable string, atInfinity bool) (string, bool) {
	limit := func(e ast.Expr) (string, bool) {
		var out string
		var err error
		if atInfinity {
			out, err = LimitString(ast.Format(e), variable, "oo")
		} else {
			out, err = LimitString(ast.Format(e), variable, "0", "right")
		}
		if err != nil || out == limitDoesNotExist || strings.Contains(out, variable) {
			return "", false
		}
		return out, true
	}
	var plain ast.Expr // the terms without a Bessel function of the variable
	var results []string
	for _, term := range signedTerms(expr) {
		if !besselOfVariable(term, variable) && !containsBesselCall(term) {
			if plain == nil {
				plain = term
			} else {
				plain = ast.NewAdd(plain, term)
			}
			continue
		}
		p := besselProduct{variable: variable, limit: limit, rest: integerAST(1), root: integerAST(1), sign: 1}
		if !p.collect(term, 1) {
			return "", false
		}
		out, ok := p.value()
		if !ok {
			return "", false
		}
		results = append(results, out)
	}
	if plain != nil {
		out, ok := limit(plain)
		if !ok {
			return "", false
		}
		results = append(results, out)
	}
	infinite, sum := "", ""
	for _, out := range results {
		if out == limitPositiveInfinity || out == limitNegativeInfinity {
			if infinite != "" && infinite != out {
				return "", false
			}
			infinite = out
		} else if sum == "" {
			sum = "(" + out + ")"
		} else {
			sum += "+(" + out + ")"
		}
	}
	if infinite != "" {
		return infinite, true
	}
	out, err := SimplifyAutoString(sum)
	return out, err == nil
}

// signedTerms are the terms of a sum, each with its sign.
func signedTerms(e ast.Expr) []ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		out := signedTerms(n.Expr)
		if n.Op == ast.UnaryMinus {
			for i := range out {
				out[i] = negatedAST(out[i])
			}
		}
		return out
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryAdd {
			return append(signedTerms(n.Left), signedTerms(n.Right)...)
		}
		if n.Op == ast.BinarySub {
			return append(signedTerms(n.Left), signedTerms(negatedAST(n.Right))...)
		}
	}
	return []ast.Expr{e}
}

// besselOfVariable reports a Bessel function of an expression in the variable.
func besselOfVariable(e ast.Expr, variable string) bool {
	return containsBesselCall(e) && containsVariable(e, variable)
}

// besselProduct is rest * sqrt(root (2 pi)^twoPi (pi/2)^halfPi) * constants * (a factor that is bounded), up to a factor that tends to 1.
type besselProduct struct {
	variable   string
	limit      func(ast.Expr) (string, bool)
	rest, root ast.Expr
	constants  []string
	sign       int // of the constants
	// The powers of 2 pi and of pi/2 under the root, apart from the rest of it.
	twoPi, halfPi int
	bounded       bool
}

func (p *besselProduct) times(e ast.Expr, power int) {
	if power != 1 {
		e = ast.NewPower(e, integerAST(int64(power)))
	}
	p.rest = ast.NewMul(p.rest, e)
}

func (p *besselProduct) timesRoot(e ast.Expr, power int) {
	if power != 1 {
		e = ast.NewPower(e, integerAST(int64(power)))
	}
	p.root = ast.NewMul(p.root, e)
}

func (p *besselProduct) constant(e ast.Expr, power int) bool {
	text := "(" + ast.Format(e) + ")"
	sign := besselConstantSign(text)
	if sign == 0 {
		return false
	}
	if power%2 != 0 {
		p.sign *= sign
	}
	if power != 1 {
		text += fmt.Sprintf("^(%d)", power)
	}
	p.constants = append(p.constants, text)
	return true
}

func (p *besselProduct) collect(e ast.Expr, power int) bool {
	if !containsBesselCall(e) {
		p.times(e, power)
		return true
	}
	if !containsVariable(e, p.variable) {
		return p.constant(e, power)
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus && power%2 != 0 {
			p.times(integerAST(-1), 1)
		}
		return p.collect(n.Expr, power)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			return p.collect(n.Left, power) && p.collect(n.Right, power)
		case ast.BinaryDiv:
			return p.collect(n.Left, power) && p.collect(n.Right, -power)
		case ast.BinaryPow:
			k, ok := spSmallInteger(n.Right)
			return ok && k != 0 && p.collect(n.Left, power*int(k))
		}
	case *ast.CallExpr:
		if call, kind := besselCall(n); call != nil {
			return p.function(call, kind, power)
		}
	}
	return false
}

// function multiplies by a power of a Bessel function of the variable.
func (p *besselProduct) function(call *ast.CallExpr, kind byte, power int) bool {
	order, u := call.Args[0], call.Args[1]
	if containsVariable(order, p.variable) || containsBesselCall(u) || containsBesselCall(order) {
		return false
	}
	entire := kind == 'J' || kind == 'I'
	n, whole := besselIntegerOrder(order)
	reflect := func() bool { // F_n(-u) = (-1)^n F_n(u), (10.11.1) and (10.34.1)
		if !entire || !whole {
			return false
		}
		if n%2 != 0 && power%2 != 0 {
			p.times(integerAST(-1), 1)
		}
		u = negatedAST(u)
		return true
	}
	at, ok := p.limit(u)
	if !ok {
		return false
	}
	switch at {
	case limitNegativeInfinity:
		if !reflect() {
			return false
		}
		fallthrough
	case limitPositiveInfinity:
		switch kind {
		case 'J', 'Y':
			if power < 0 {
				return false
			}
			p.bounded = true
			p.timesRoot(u, -power)
		case 'I':
			p.times(ast.NewCall("exp", u), power)
			p.timesRoot(u, -power)
			p.twoPi -= power
		case 'K':
			p.times(ast.NewCall("exp", negatedAST(u)), power)
			p.timesRoot(u, -power)
			p.halfPi += power
		}
		return true
	case "0":
		side, ok := p.limit(ast.NewDiv(integerAST(1), u))
		if !ok || side == limitNegativeInfinity && !reflect() || side != limitNegativeInfinity && side != limitPositiveInfinity {
			return false
		}
		nu, numeric := evalNumericRat(order)
		if !numeric || nu.Sign() < 0 && (nu.IsInt() || !entire) {
			return false
		}
		half := ast.NewDiv(u, integerAST(2))
		pi := &ast.Symbol{Name: "pi"}
		nuAST := explicitRationalExponentAST(nu)
		switch {
		case entire:
			p.times(ast.NewDiv(ast.NewPower(half, nuAST), ast.NewCall("gamma", explicitRationalExponentAST(new(big.Rat).Add(nu, big.NewRat(1, 1))))), power)
		case nu.Sign() == 0 && kind == 'Y':
			p.times(ast.NewMul(ast.NewDiv(integerAST(2), pi), ast.NewCall("log", u)), power)
		case nu.Sign() == 0:
			p.times(negatedAST(ast.NewCall("log", u)), power)
		case kind == 'Y':
			p.times(negatedAST(ast.NewDiv(ast.NewCall("gamma", nuAST), ast.NewMul(pi, ast.NewPower(half, nuAST)))), power)
		default:
			p.times(ast.NewDiv(ast.NewCall("gamma", nuAST), ast.NewMul(integerAST(2), ast.NewPower(half, nuAST))), power)
		}
		return true
	}
	// A finite limit: the function is continuous there, off the cut.
	value, err := parseStandaloneExpr(at)
	if err != nil || !(entire && whole) && besselConstantSign(at) <= 0 {
		return false
	}
	folded, _ := besselFold(ast.NewCall(call.Callee.Name, order, value))
	return p.constant(folded, power)
}

func (p *besselProduct) value() (string, bool) {
	rootless := ast.Format(p.root) == "1"
	var out string
	var ok bool
	if rootless {
		if out, ok = p.limit(p.rest); !ok {
			return "", false
		}
	} else {
		squared := ast.Expr(ast.NewMul(ast.NewPower(p.rest, integerAST(2)), p.root))
		square, ok := p.limit(squared)
		if !ok {
			text, err := SimplifyAutoString(ast.Format(squared))
			if err != nil {
				return "", false
			}
			if squared, err = parseStandaloneExpr(text); err != nil {
				return "", false
			}
			if square, ok = p.limit(squared); !ok {
				return "", false
			}
		}
		if square == "0" {
			return "0", true
		}
		sign := p.restSign()
		if sign == 0 {
			return "", false
		}
		if out = square; square != limitPositiveInfinity {
			out = p.rootOf(square)
		}
		if sign < 0 {
			out = "-" + out
		}
	}
	switch {
	case out == "0":
		return out, true
	case p.bounded:
		return "", false
	case out == limitPositiveInfinity && p.sign < 0:
		return limitNegativeInfinity, true
	case out == limitNegativeInfinity && p.sign < 0:
		return limitPositiveInfinity, true
	case out == limitPositiveInfinity || out == limitNegativeInfinity || len(p.constants) == 0:
		return out, true
	}
	return "(" + out + ")*" + strings.Join(p.constants, "*"), true
}

// rootOf is sqrt(square (2 pi)^twoPi (pi/2)^halfPi).
func (p *besselProduct) rootOf(square string) string {
	two := new(big.Rat).SetInt(new(big.Int).Lsh(big.NewInt(1), uint(max(p.twoPi-p.halfPi, p.halfPi-p.twoPi))))
	if p.twoPi < p.halfPi {
		two.Inv(two)
	}
	inside := ast.Expr(ast.NewNumberLiteral(two))
	if r, ok := new(big.Rat).SetString(square); ok {
		if two.Mul(two, r); p.twoPi+p.halfPi == 0 {
			if root, exact := sqrtRational(two); exact {
				return root.RatString()
			}
		}
		inside = explicitRationalExponentAST(two)
	} else if e, err := parseStandaloneExpr(square); err == nil {
		inside = ast.NewMul(inside, e)
	}
	pi := ast.Expr(&ast.Symbol{Name: "pi"})
	switch power := p.twoPi + p.halfPi; {
	case power > 0:
		inside = ast.NewMul(inside, ast.NewPower(pi, integerAST(int64(power))))
	case power < 0:
		inside = ast.NewDiv(inside, ast.NewPower(pi, integerAST(int64(-power))))
	}
	return "sqrt(" + ast.Format(rewriteNeutralElements(inside)) + ")"
}

// restSign is the sign of rest near the limit, 0 where it is not known.
func (p *besselProduct) restSign() int {
	for _, e := range []ast.Expr{p.rest, ast.NewDiv(integerAST(1), p.rest)} {
		out, ok := p.limit(e)
		switch {
		case !ok || out == "0":
			continue
		case out == limitPositiveInfinity:
			return 1
		case out == limitNegativeInfinity:
			return -1
		}
		return besselConstantSign(out)
	}
	return 0
}
