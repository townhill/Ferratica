package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"sort"
	"strconv"
	"strings"

	"ferratica/ast"
)

// Integrals of powers of x times Bessel functions J, Y, I and K of c*x^p.
//
// Write F for one of them, z for its argument and D for d/dz. The recurrences (10.6.2) and (10.29.2) of the NIST Handbook
// of Mathematical Functions are, with (u, v) = (-1, 1) for J and Y, (1, 1) for I and (-1, -1) for K,
//
//	D F_mu = u F_(mu+1) + (mu/z) F_mu = v F_(mu-1) - (mu/z) F_mu.                          (1)
//
// So every F_(nu+n) with an integer n is a combination of F_nu and F_(nu+1) with coefficients in z and 1/z, and these
// combinations are closed under D. The rules, for an integrand in z:
//
//   - z^(nu+1) F_nu and z^(1-nu) F_nu have the antiderivatives v z^(nu+1) F_(nu+1) and u z^(1-nu) F_(nu-1): (10.22.1),
//     (10.43.1), which is (1) again.
//   - z F_mu G_mu, for two of the functions with the same argument and pair (u, v), has the antiderivative
//     z^2/4 (2 F_mu G_mu - F_(mu-1) G_(mu+1) - F_(mu+1) G_(mu-1)): (10.22.5).
//   - Any other sum linear in F is A F_nu + B F_(nu+1) with an unknown sum of powers B: besselLinear solves for B from
//     the highest power down.
//   - Any other product of the functions of one argument, of rational orders, is matched with unknown coefficients
//     (besselProducts).
//
// Every answer is differentiated and compared with the integrand in the same normal form, exactly (besselVerify). That no
// rule applies is no proof about the integral.

// errBesselIntegral is the decline of an integrand with a Bessel function.
var errBesselIntegral = fmt.Errorf("%w this integrand with Bessel functions", ErrFunctionNotIntegrated)

// integrateBessel integrates an integrand with a Bessel function. handled is false for one without; an error wraps
// ErrFunctionNotIntegrated.
func integrateBessel(expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (outcome *IntegrationOutcome, err error, handled bool) {
	parsed, parseErr := parseStandaloneExpr(expr)
	if parseErr != nil || !containsBesselCall(parsed) {
		return nil, nil, false
	}
	parsed, _ = besselFoldAll(parsed)
	inner := func(e ast.Expr) (*IntegrationOutcome, error) {
		nested := IntegrateOptions{AllowSplit: true, AllowHeuristics: true, Verify: true, DisplayMode: AlgebraicLogDisplayExplicit}
		if opts != nil {
			nested = *opts
		}
		nested.nestedWork = true
		return IntegrateExpr(ast.Format(e), variable, &nested)
	}
	// A Bessel function of constants is a constant, and so is a zero.
	constants := map[string]ast.Expr{}
	used := identifiersIn(expr, variable)
	parsed = mapExprAST(parsed, func(n ast.Expr) ast.Expr {
		if _, isCall := n.(*ast.CallExpr); !isCall || !containsBesselCall(n) || containsVariable(n, variable) {
			return n
		}
		if call, kind := besselCall(n); call == nil || kind == 0 {
			if name := strings.ToLower(n.(*ast.CallExpr).Callee.Name); name != "besselj_zero" && name != "bessely_zero" {
				return n
			}
		}
		for known, value := range constants {
			if ast.Format(value) == ast.Format(n) {
				return &ast.Symbol{Name: known}
			}
		}
		name := unusedSymbol("besselConstant", used)
		constants[name] = n
		return &ast.Symbol{Name: name}
	})
	restore := func(text string) (string, error) {
		e, err := parseStandaloneExpr(text)
		if err != nil {
			return "", err
		}
		for range constants { // a constant may stand in another
			for name, value := range constants {
				e = substituteSymbolAST(e, name, value)
			}
		}
		return ast.Format(e), nil
	}
	if !containsBesselCall(parsed) {
		outcome, err := inner(parsed)
		if err != nil || outcomeHasNoAntiderivative(outcome) {
			return nil, errBesselIntegral, true
		}
		if outcome.Formatted, err = restore(outcome.Formatted); err != nil {
			return nil, errBesselIntegral, true
		}
		outcome.Expr = expr
		return outcome, nil, true
	}

	answer, conditions, plain, ok := besselAntiderivative(parsed, variable)
	if !ok {
		return nil, errBesselIntegral, true
	}
	verified := true
	if plain != nil {
		rest, err := inner(plain)
		if err != nil || outcomeHasNoAntiderivative(rest) {
			return nil, errBesselIntegral, true
		}
		verified = rest.Certificate != nil && rest.Certificate.Verified
		if answer = rest.Formatted + " + " + answer; strings.HasPrefix(answer[len(rest.Formatted)+3:], "-") {
			answer = rest.Formatted + " - " + answer[len(rest.Formatted)+4:]
		}
	}
	if answer, err = restore(answer); err != nil {
		return nil, errBesselIntegral, true
	}
	ver := newVerified("the derivative of the answer equals the integrand, in the normal form of the recurrences of the Bessel functions")
	if !verified {
		ver = newSkipped("the terms without a Bessel function were not verified")
	}
	var user Tracer
	if len(tracers) > 0 {
		user = tracers[0]
	}
	outcome = sfbpOutcome(expr, variable, opts, user, answer, ver, "bessel-recurrences", "Bessel Functions",
		"The integrand is a combination of powers and Bessel functions of one argument, which the recurrences NIST Handbook 10.6.2 and 10.29.2 "+
			"reduce to two orders; the antiderivative is 10.22.1, 10.22.5, 10.43.1 or a combination of the same shape, and was differentiated exactly.")
	outcome.Semantics = IntegrationSemanticCertifiedSpecialFunction // in any spelling of the names
	if !verified {
		outcome.Semantics = IntegrationSemanticSpecialFunctionPendingReview // a Bessel answer claims no elementarity (Ferratica-ksb37)
	}
	for _, c := range conditions {
		if c, err := restore(c); err == nil {
			outcome.Assumptions = append(outcome.Assumptions, IntegrationAssumption{Kind: besselConditionKind, Text: c + " != 0"})
		}
	}
	return outcome, nil, true
}

const besselConditionKind = "condition"

// AnswerConditions are the conditions on the parameters under which an antiderivative was found, as relations.
func AnswerConditions(outcome *IntegrationOutcome) []string {
	if outcome == nil {
		return nil
	}
	var out []string
	for _, a := range outcome.Assumptions {
		if a.Kind == besselConditionKind {
			out = append(out, a.Text)
		}
	}
	return out
}

// besselFactor is a Bessel function of c*x^p.
type besselFactor struct {
	name  string // as it is spelled in the input
	kind  byte
	order *spPoly
	c     *spPoly
	p     *big.Rat
}

// besselTerm is coef * x^power * product of factors, the factors by their keys and each with its exponent.
type besselTerm struct {
	coef, power *spPoly
	factors     map[string]int
}

type besselReader struct {
	g        *spGens
	variable string
	factors  map[string]*besselFactor
}

var errBesselShape = errors.New("not a sum of powers times Bessel functions")

func (r *besselReader) text(p *spPoly) string { s, _ := p.format(r.g); return s }

func (r *besselReader) mul(p, q *spPoly) *spPoly {
	out, err := p.mul(q)
	if err != nil {
		panic(errBesselShape)
	}
	out = cancelInverses(out, r.g)
	if gi, ok := r.g.index["i"]; ok {
		out = out.reduceImaginaryUnit(gi)
	}
	return out
}

// zero reports whether a coefficient is 0, also where it holds the reciprocal of a sum.
func (r *besselReader) zero(p *spPoly) bool {
	if p.isZero() {
		return true
	}
	if _, rational := spRationalConstant(p); rational {
		return false
	}
	for key := range p.terms {
		idx, _ := spKeyPairs(key)
		for _, gi := range idx {
			if !r.g.atomic[gi] {
				return symbolicIsZero(r.text(p))
			}
		}
	}
	return false
}

func (r *besselReader) inverse(p *spPoly) *spPoly {
	out, err := spReciprocal(p.clone(), r.g, true)
	if err != nil {
		panic(errBesselShape)
	}
	return out
}

func (r *besselReader) constant(e ast.Expr) *spPoly {
	p, err := spFromAST(e, r.g, true)
	if err != nil {
		panic(errBesselShape)
	}
	return cancelInverses(p, r.g)
}

func (r *besselReader) termKey(t besselTerm) string {
	var keys []string
	for k, n := range t.factors {
		keys = append(keys, fmt.Sprintf("%s^%d", k, n))
	}
	sort.Strings(keys)
	return r.text(t.power) + "|" + strings.Join(keys, "|")
}

// merge adds the terms with equal powers and factors, in the order of their first appearance.
func (r *besselReader) merge(ts []besselTerm) []besselTerm {
	at := map[string]int{}
	var out []besselTerm
	for _, t := range ts {
		k := r.termKey(t)
		if i, ok := at[k]; ok {
			out[i].coef = out[i].coef.add(t.coef, 1)
			continue
		}
		at[k] = len(out)
		out = append(out, t)
	}
	kept := out[:0]
	for _, t := range out {
		if !r.zero(t.coef) {
			kept = append(kept, t)
		}
	}
	return kept
}

func (r *besselReader) product(a, b []besselTerm) []besselTerm {
	if len(a)*len(b) > 2000 {
		panic(errBesselShape)
	}
	var out []besselTerm
	for _, s := range a {
		for _, t := range b {
			factors := map[string]int{}
			for k, n := range s.factors {
				factors[k] += n
			}
			for k, n := range t.factors {
				factors[k] += n
			}
			out = append(out, besselTerm{r.mul(s.coef, t.coef), s.power.add(t.power, 1), factors})
		}
	}
	return r.merge(out)
}

func (r *besselReader) scaled(ts []besselTerm, c *spPoly) []besselTerm {
	out := make([]besselTerm, len(ts))
	for i, t := range ts {
		out[i] = besselTerm{r.mul(t.coef, c), t.power, t.factors}
	}
	return out
}

// read expands e into terms; it panics with errBesselShape where e has another shape.
func (r *besselReader) read(e ast.Expr) []besselTerm {
	one := spConst(big.NewRat(1, 1))
	if !containsVariable(e, r.variable) {
		if c := r.constant(e); !c.isZero() {
			return []besselTerm{{c, spZero(), nil}}
		}
		return nil
	}
	switch n := e.(type) {
	case *ast.Symbol:
		return []besselTerm{{one, one, nil}}
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			return r.scaled(r.read(n.Expr), one.neg())
		}
		return r.read(n.Expr)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd:
			return r.merge(append(r.read(n.Left), r.read(n.Right)...))
		case ast.BinarySub:
			return r.merge(append(r.read(n.Left), r.scaled(r.read(n.Right), one.neg())...))
		case ast.BinaryMul:
			return r.product(r.read(n.Left), r.read(n.Right))
		case ast.BinaryDiv:
			d := r.read(n.Right)
			if len(d) != 1 || len(d[0].factors) > 0 {
				panic(errBesselShape)
			}
			return r.product(r.read(n.Left), []besselTerm{{r.inverse(d[0].coef), d[0].power.neg(), nil}})
		case ast.BinaryPow:
			return r.power(n.Left, n.Right)
		}
	case *ast.CallExpr:
		if n.Callee != nil && n.Callee.Name == "sqrt" && len(n.Args) == 1 {
			return r.power(n.Args[0], ratLiteralAST(halfRat))
		}
		call, kind := besselCall(n)
		if call == nil || containsVariable(call.Args[0], r.variable) {
			break
		}
		arg := r.read(call.Args[1])
		if len(arg) != 1 || len(arg[0].factors) > 0 {
			break
		}
		p, ok := spRationalConstant(arg[0].power)
		if !ok || p.Sign() == 0 {
			break
		}
		f := &besselFactor{call.Callee.Name, kind, r.constant(call.Args[0]), arg[0].coef, p}
		return []besselTerm{{one, spZero(), map[string]int{r.factorKey(f): 1}}}
	}
	panic(errBesselShape)
}

func (r *besselReader) factorKey(f *besselFactor) string {
	key := fmt.Sprintf("%c(%s; %s; %s)", f.kind, r.text(f.order), r.text(f.c), f.p.RatString())
	if r.factors[key] == nil {
		r.factors[key] = f
	}
	return key
}

func (r *besselReader) power(base, exponent ast.Expr) []besselTerm {
	b := r.read(base)
	if k, ok := spSmallInteger(exponent); ok && k >= -64 && k <= 64 {
		if k < 0 {
			if len(b) != 1 || len(b[0].factors) > 0 {
				panic(errBesselShape)
			}
			b, k = []besselTerm{{r.inverse(b[0].coef), b[0].power.neg(), nil}}, -k
		}
		out := []besselTerm{{spConst(big.NewRat(1, 1)), spZero(), nil}}
		for ; k > 0; k-- {
			out = r.product(out, b)
		}
		return out
	}
	// x^e is the principal power; (c x^m)^e is not c^e x^(m e) everywhere.
	if containsVariable(exponent, r.variable) || len(b) != 1 || len(b[0].factors) > 0 || r.text(b[0].coef) != "1" || r.text(b[0].power) != "1" {
		panic(errBesselShape)
	}
	return []besselTerm{{b[0].coef, r.constant(exponent), nil}}
}

// besselAntiderivative is an antiderivative of the terms with Bessel functions, the coefficients it needs to be not 0, and
// the rest of the integrand, nil where there is none.
func besselAntiderivative(e ast.Expr, variable string) (answer string, nonzero []string, plain ast.Expr, ok bool) {
	defer func() {
		if p := recover(); p != nil {
			if p != errBesselShape {
				panic(p)
			}
			answer, nonzero, plain, ok = "", nil, nil, false
		}
	}()
	if shifted, back, scale, ok := besselShiftedArgument(e, variable); ok {
		answer, nonzero, plain, ok := besselAntiderivative(shifted, variable)
		if !ok {
			return "", nil, nil, false
		}
		parsed, err := parseStandaloneExpr(answer)
		if err != nil {
			return "", nil, nil, false
		}
		if plain != nil {
			// The rest as a function of x: d(back)/dx = scale.
			plain = ast.NewMul(substituteSymbolAST(plain, variable, back), scale)
		}
		if _, numeric := evalNumericRat(scale); !numeric {
			nonzero = append(nonzero, ast.Format(scale))
		}
		return ast.Format(substituteSymbolAST(parsed, variable, back)), nonzero, plain, true
	}
	var special ast.Expr
	for _, term := range signedTerms(e) {
		into := &plain
		if besselOfVariable(term, variable) {
			into = &special
		}
		if *into == nil {
			*into = term
		} else {
			*into = ast.NewAdd(*into, term)
		}
	}
	r := &besselReader{g: newSpGens(), variable: variable, factors: map[string]*besselFactor{}}
	terms := r.read(special)
	var solved, left []besselTerm
	for _, t := range terms {
		if len(t.factors) == 0 { // from a product of sums
			rest, err := parseStandaloneExpr(r.format([]besselTerm{t}))
			if err != nil {
				return "", nil, nil, false
			}
			if plain == nil {
				plain = rest
			} else {
				plain = ast.NewAdd(plain, rest)
			}
			continue
		}
		if direct, ok := r.direct(t); ok {
			solved = append(solved, direct...)
		} else {
			left = append(left, t)
		}
	}
	if len(left) > 0 {
		more, ok := r.reduced(left)
		if !ok {
			return "", nil, nil, false
		}
		solved = append(solved, more...)
	}
	solved = r.merge(solved)
	if len(solved) == 0 {
		return "0", nil, plain, true
	}
	answer = r.format(solved)
	if !besselVerify(answer, special, plain != nil, variable) {
		return "", nil, nil, false
	}
	seen := map[string]bool{}
	for _, t := range solved {
		for k := range t.factors {
			c := r.factors[k].c
			if _, numeric := spRationalConstant(c); !numeric && !seen[r.text(c)] && r.divides(solved, c) {
				seen[r.text(c)] = true
				nonzero = append(nonzero, r.text(c))
			}
		}
	}
	sort.Strings(nonzero)
	return answer, nonzero, plain, true
}

// divides reports a term with the reciprocal of a generator of c.
func (r *besselReader) divides(ts []besselTerm, c *spPoly) bool {
	names := map[string]bool{r.text(c): true}
	for key := range c.terms {
		idx, _ := spKeyPairs(key)
		for _, gi := range idx {
			names[r.g.names[gi]] = true
		}
	}
	for _, t := range ts {
		for key := range t.coef.terms {
			idx, _ := spKeyPairs(key)
			for _, gi := range idx {
				if r.g.inverse[gi] && names[r.g.names[gi]] {
					return true
				}
			}
		}
	}
	return false
}

// besselShiftedArgument writes an integrand whose Bessel functions all have the argument a x + b, b != 0, as a function of
// that argument: e(x) dx = shifted(z) dz, with z = back and dz = scale dx. The variable keeps its name.
func besselShiftedArgument(e ast.Expr, variable string) (shifted, back, scale ast.Expr, ok bool) {
	var argument ast.Expr
	same := true
	mapExprAST(e, func(n ast.Expr) ast.Expr {
		if call, _ := besselCall(n); call != nil {
			if argument == nil {
				argument = call.Args[1]
			}
			same = same && ast.Format(argument) == ast.Format(call.Args[1])
		}
		return n
	})
	if argument == nil || !same {
		return nil, nil, nil, false
	}
	r := &besselReader{g: newSpGens(), variable: variable, factors: map[string]*besselFactor{}}
	a, b := spZero(), spZero()
	for _, t := range r.read(argument) {
		switch power, numeric := spRationalConstant(t.power); {
		case len(t.factors) > 0 || !numeric:
			return nil, nil, nil, false
		case power.Sign() == 0:
			b = t.coef
		case power.Cmp(big.NewRat(1, 1)) == 0:
			a = t.coef
		default:
			return nil, nil, nil, false
		}
	}
	if a.isZero() || b.isZero() {
		return nil, nil, nil, false
	}
	scale, errA := parseStandaloneExpr(r.text(a))
	shift, errB := parseStandaloneExpr(r.text(b))
	if errA != nil || errB != nil {
		return nil, nil, nil, false
	}
	z := &ast.Symbol{Name: variable}
	x := ast.NewDiv(ast.NewSub(z, shift), scale)
	shifted = mapExprAST(substituteSymbolAST(cloneExprAST(e), variable, x), func(n ast.Expr) ast.Expr {
		if call, _ := besselCall(n); call != nil {
			return ast.NewCall(call.Callee.Name, call.Args[0], z)
		}
		return n
	})
	return ast.NewDiv(shifted, scale), argument, scale, true
}

// besselSigns is (u, v) of (1).
func besselSigns(kind byte) (u, v int) {
	switch kind {
	case 'I':
		return 1, 1
	case 'K':
		return -1, -1
	}
	return -1, 1
}

func besselInteger(n int) *spPoly { return spConst(big.NewRat(int64(n), 1)) }

func besselSigned(p *spPoly, sign int) *spPoly {
	if sign < 0 {
		return p.neg()
	}
	return p
}

// shifted is the function with the order nu + by.
func (r *besselReader) shifted(f *besselFactor, by int) (string, *spPoly) {
	g := *f
	g.order = f.order.add(besselInteger(by), 1)
	sign := besselInteger(1)
	if n, ok := spRationalConstant(g.order); ok && n.IsInt() && n.Sign() < 0 { // (10.4.1), (10.27.1), (10.27.3)
		g.order = g.order.neg()
		if (f.kind == 'J' || f.kind == 'Y') && n.Num().Bit(0) == 1 {
			sign = sign.neg()
		}
	}
	return r.factorKey(&g), sign
}

// direct applies the first two rules of the header to a term.
func (r *besselReader) direct(t besselTerm) ([]besselTerm, bool) {
	var fs []*besselFactor
	for _, k := range sortedFactorKeys(t.factors) {
		for n := t.factors[k]; n > 0; n-- {
			fs = append(fs, r.factors[k])
		}
	}
	f := fs[0]
	overP := new(big.Rat).Inv(f.p)
	q := spScaled(t.power.add(besselInteger(1), 1), overP) // the integrand is a multiple of z^(q-1) dz
	switch len(fs) {
	case 1:
		u, v := besselSigns(f.kind)
		e := q.add(besselInteger(1), -1)
		answer := func(by, sign int) ([]besselTerm, bool) {
			key, s := r.shifted(f, by)
			coef := r.mul(r.mul(r.mul(t.coef, spScaled(r.inverse(f.c), overP)), s), besselInteger(sign))
			return []besselTerm{{coef, t.power.add(spConst(new(big.Rat).Sub(big.NewRat(1, 1), f.p)), 1), map[string]int{key: 1}}}, true
		}
		if r.zero(e.add(f.order, -1).add(besselInteger(1), -1)) {
			return answer(1, v)
		}
		if r.zero(e.add(f.order, 1).add(besselInteger(1), -1)) {
			return answer(-1, u)
		}
	case 2:
		h := fs[1]
		u1, v1 := besselSigns(f.kind)
		u2, v2 := besselSigns(h.kind)
		if !r.zero(q.add(besselInteger(2), -1)) || !r.zero(f.order.add(h.order, -1)) || !r.zero(f.c.add(h.c, -1)) || f.p.Cmp(h.p) != 0 || u1 != u2 || v1 != v2 {
			return nil, false
		}
		// x^(2p)/(4p) (2 F G - F_- G_+ - F_+ G_-)
		power := t.power.add(besselInteger(1), 1)
		quarter := spScaled(t.coef, new(big.Rat).Mul(overP, big.NewRat(1, 4)))
		out := []besselTerm{{spScaled(quarter, big.NewRat(2, 1)), power, t.factors}}
		for _, by := range []int{1, -1} {
			k1, s1 := r.shifted(f, by)
			k2, s2 := r.shifted(h, -by)
			factors := map[string]int{k1: 1}
			factors[k2]++
			out = append(out, besselTerm{r.mul(quarter, r.mul(s1, s2)).neg(), power, factors})
		}
		return r.merge(out), true
	}
	return nil, false
}

func sortedFactorKeys(m map[string]int) []string {
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	return keys
}

// besselLaurent is a sum of c_d z^d over integers d.
type besselLaurent map[int]*spPoly

func (l besselLaurent) add(d int, c *spPoly) {
	if old := l[d]; old != nil {
		c = old.add(c, 1)
	}
	if c.isZero() {
		delete(l, d)
	} else {
		l[d] = c
	}
}

// besselFamily is the functions of one kind whose orders differ by integers. The normal form has the orders nu and nu+1.
type besselFamily struct {
	of *besselFactor // the function of the order nu
}

// besselGroup is a part of the integrand with one argument z = c x^p and with powers z^(q-1+d), d an integer, as
// c^(-q)/p times sum parts[m] m dz: m is a monomial, with the exponents of F_nu and F_(nu+1) of each family.
type besselGroup struct {
	c        *spPoly
	p        *big.Rat
	q        *spPoly
	families []besselFamily
	parts    map[string]besselLaurent
}

func besselMonomialKey(m []int) string { return strings.Trim(fmt.Sprint(m), "[]") }

func besselMonomial(key string) []int {
	var m []int
	for _, s := range strings.Fields(key) {
		n, _ := strconv.Atoi(s)
		m = append(m, n)
	}
	return m
}

// reduced integrates terms by the last two rules of the header.
func (r *besselReader) reduced(ts []besselTerm) ([]besselTerm, bool) {
	groups, ok := r.group(ts)
	if !ok {
		return nil, false
	}
	var out []besselTerm
	for _, g := range groups {
		solution, ok := r.solve(g)
		if !ok {
			return nil, false
		}
		for _, key := range sortedLaurentKeys(solution) {
			var degrees []int
			for d := range solution[key] {
				degrees = append(degrees, d)
			}
			sort.Sort(sort.Reverse(sort.IntSlice(degrees)))
			for _, d := range degrees {
				// c^(-q)/p z^(q+d) = c^d/p x^(p(q+d))
				coef := spScaled(solution[key][d], new(big.Rat).Inv(g.p))
				scale := g.c
				if d < 0 {
					scale = r.inverse(g.c)
				}
				for i := max(d, -d); i > 0; i-- {
					coef = r.mul(coef, scale)
				}
				factors := map[string]int{}
				for i, n := range besselMonomial(key) {
					if n > 0 {
						name, sign := r.shifted(g.families[i/2].of, i%2)
						factors[name] += n
						coef = r.mul(coef, sign) // the orders are not negative: 1
					}
				}
				out = append(out, besselTerm{coef, spScaled(g.q.add(besselInteger(d), 1), g.p), factors})
			}
		}
	}
	return out, true
}

func sortedLaurentKeys(m map[string]besselLaurent) []string {
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Sort(sort.Reverse(sort.StringSlice(keys)))
	return keys
}

// besselIntegerDifference is a - b where it is an integer of moderate size.
func besselIntegerDifference(a, b *spPoly) (int, bool) {
	d, ok := spRationalConstant(a.add(b, -1))
	if !ok || !d.IsInt() || d.Num().CmpAbs(big.NewInt(200)) > 0 {
		return 0, false
	}
	return int(d.Num().Int64()), true
}

// besselRepresentative writes K of a rational order nu as K_(-nu) (10.27.3) where the fractional part of nu is above 1/2,
// so that K_nu and K_(-nu+n) are in one family.
func besselRepresentative(f *besselFactor) *besselFactor {
	n, ok := spRationalConstant(f.order)
	if f.kind != 'K' || !ok {
		return f
	}
	floor := new(big.Int).Div(n.Num(), n.Denom())
	if new(big.Rat).Sub(n, new(big.Rat).SetInt(floor)).Cmp(halfRat) <= 0 {
		return f
	}
	g := *f
	g.order = f.order.neg()
	return &g
}

// group sorts the terms by the argument and by the class of their powers, and reduces the orders by (1).
func (r *besselReader) group(ts []besselTerm) ([]*besselGroup, bool) {
	// The least order of each family.
	var families []besselFamily
	family := func(f *besselFactor) (index, by int) {
		f = besselRepresentative(f)
		for i, g := range families {
			if g.of.kind != f.kind || g.of.p.Cmp(f.p) != 0 || !r.zero(g.of.c.add(f.c, -1)) {
				continue
			}
			if by, ok := besselIntegerDifference(f.order, g.of.order); ok {
				return i, by
			}
		}
		families = append(families, besselFamily{f})
		return len(families) - 1, 0
	}
	var keys []string
	for k := range r.factors {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for _, k := range keys {
		used := false
		for _, t := range ts {
			used = used || t.factors[k] > 0
		}
		if !used {
			continue
		}
		f := r.factors[k]
		i, by := family(f)
		base := *families[i].of
		if by < 0 {
			base.order = besselRepresentative(f).order
		}
		if n, ok := spRationalConstant(base.order); ok { // in [0, 1)
			floor := new(big.Int).Div(n.Num(), n.Denom())
			base.order = spConst(new(big.Rat).Sub(n, new(big.Rat).SetInt(floor)))
		}
		families[i].of = &base
	}
	var groups []*besselGroup
	for _, t := range ts {
		var first *besselFactor
		for _, k := range sortedFactorKeys(t.factors) {
			f := r.factors[k]
			if first == nil {
				first = f
			} else if f.p.Cmp(first.p) != 0 || !r.zero(f.c.add(first.c, -1)) {
				return nil, false // a product of functions of two arguments
			}
		}
		q := spScaled(t.power.add(besselInteger(1), 1), new(big.Rat).Inv(first.p))
		var at *besselGroup
		d := 0
		for _, g := range groups {
			if by, ok := besselIntegerDifference(q, g.q); ok && g.p.Cmp(first.p) == 0 && r.zero(g.c.add(first.c, -1)) {
				at, d = g, by
			}
		}
		if at == nil {
			at = &besselGroup{c: first.c, p: first.p, q: q, families: families, parts: map[string]besselLaurent{}}
			groups = append(groups, at)
		}
		coef := t.coef // times c^(-d), as x^m dx = c^(-q-d)/p z^(q+d-1) dz
		scale := first.c
		if d > 0 {
			scale = r.inverse(first.c)
		}
		for i := max(d, -d); i > 0; i-- {
			coef = r.mul(coef, scale)
		}
		product := map[string]besselLaurent{besselMonomialKey(make([]int, 2*len(families))): {d: coef}}
		for _, k := range sortedFactorKeys(t.factors) {
			i, by := family(r.factors[k])
			low, high, ok := r.lowered(families[i].of, by)
			if !ok {
				return nil, false
			}
			for n := t.factors[k]; n > 0; n-- {
				product = r.times(product, 2*i, low, high)
			}
		}
		for key, l := range product {
			if at.parts[key] == nil {
				at.parts[key] = besselLaurent{}
			}
			for d, c := range l {
				at.parts[key].add(d, c)
			}
		}
	}
	return groups, true
}

func (r *besselReader) times(product map[string]besselLaurent, at int, low, high besselLaurent) map[string]besselLaurent {
	out := map[string]besselLaurent{}
	for key, l := range product {
		for i, by := range []besselLaurent{low, high} {
			m := besselMonomial(key)
			m[at+i]++
			next := besselMonomialKey(m)
			if out[next] == nil {
				out[next] = besselLaurent{}
			}
			for d, c := range l {
				for e, b := range by {
					out[next].add(d+e, r.mul(c, b))
				}
			}
		}
	}
	return out
}

// lowered is F_(nu+by) = low F_nu + high F_(nu+1), from u F_(mu+1) = v F_(mu-1) - (2 mu/z) F_mu, which is (1).
func (r *besselReader) lowered(f *besselFactor, by int) (low, high besselLaurent, ok bool) {
	if by < -60 || by > 60 {
		return nil, nil, false
	}
	one := besselInteger(1)
	u, v := besselSigns(f.kind)
	a, b := [2]besselLaurent{{0: one}, {}}, [2]besselLaurent{{}, {0: one}} // F_mu-1, F_mu
	if by == 0 {
		return a[0], a[1], true
	}
	for n := 0; n > by; n-- { // F_(mu-1) = v (u F_(mu+1) + (2 mu/z) F_mu)
		mu := f.order.add(besselInteger(n), 1)
		next := [2]besselLaurent{{}, {}}
		for i := range next {
			for d, c := range b[i] {
				next[i].add(d, besselSigned(c, u*v))
			}
			for d, c := range a[i] {
				next[i].add(d-1, r.mul(spScaled(c, big.NewRat(int64(2*v), 1)), mu))
			}
		}
		if a, b = next, a; n-1 == by {
			return a[0], a[1], true
		}
	}
	for n := 1; n < by; n++ {
		mu := f.order.add(besselInteger(n), 1)
		next := [2]besselLaurent{{}, {}}
		for i := range next {
			for d, c := range a[i] {
				next[i].add(d, besselSigned(c, u*v))
			}
			for d, c := range b[i] {
				next[i].add(d-1, r.mul(spScaled(c, big.NewRat(int64(-2*u), 1)), mu))
			}
		}
		a, b = b, next
	}
	return b[0], b[1], true
}

func (r *besselReader) solve(g *besselGroup) (map[string]besselLaurent, bool) {
	degrees := map[int]bool{}
	alone := true
	for key, l := range g.parts {
		if len(l) == 0 {
			delete(g.parts, key)
			continue
		}
		total, last := 0, -1
		for i, n := range besselMonomial(key) {
			if total += n; n > 0 {
				alone = alone && (last < 0 || last == i/2)
				last = i / 2
			}
		}
		degrees[total] = true
	}
	if len(degrees) == 1 && degrees[1] && alone {
		out := map[string]besselLaurent{}
		for i := range g.families {
			if !r.linear(g, i, out) {
				return nil, false
			}
		}
		return out, true
	}
	return r.products(g)
}

// linear solves for the functions of one family. With the integrand (P F_nu + Q F_(nu+1)) dz and the antiderivative
// A F_nu + B F_(nu+1), (1) gives A = u (Q - B' + (nu+1) B/z) and, for the coefficients of z^e,
//
//	v b_e = P_e - u (e+1+nu) Q_(e+1) + u (e+1-nu)(e+1+nu) b_(e+2),
//
// from the highest power down. The powers end where the right-hand side is 0 below the least power of P and Q; nothing
// starts again there, except that a factor may be 0 at e+1 = nu or -nu.
func (r *besselReader) linear(g *besselGroup, index int, out map[string]besselLaurent) bool {
	m := make([]int, 2*len(g.families))
	m[2*index] = 1
	keyA := besselMonomialKey(m)
	m[2*index], m[2*index+1] = 0, 1
	keyB := besselMonomialKey(m)
	P, Q := g.parts[keyA], g.parts[keyB]
	if len(P) == 0 && len(Q) == 0 {
		return true
	}
	f := g.families[index].of
	u, v := besselSigns(f.kind)
	first := true
	lo, hi := 0, 0
	for _, l := range []besselLaurent{P, Q} {
		for d := range l {
			if first || d < lo {
				lo = d
			}
			if first || d > hi {
				hi = d
			}
			first = false
		}
	}
	// Exponents: the integrand has z^(q-1+d), the answer z^(q+d).
	e := func(d int) *spPoly { return g.q.add(besselInteger(d), 1) } // e(d)+... = the exponent of z^(q+d)
	at := func(l besselLaurent, d int) *spPoly {
		if c := l[d]; c != nil {
			return c
		}
		return spZero()
	}
	extra := 12
	if q, ok := spRationalConstant(g.q); ok {
		if _, ok := spRationalConstant(f.order); ok {
			lowest, _ := new(big.Rat).Add(q, big.NewRat(int64(lo), 1)).Float64()
			extra = max(4, min(200, int(lowest)+6))
		}
	}
	B := besselLaurent{}
	done := false
	for d := hi; d >= lo-extra-2; d-- { // b with the exponent q+d, from P with d+1 and Q with d+2
		next := e(d + 1) // e+1
		sum := at(P, d+1)
		sum = sum.add(r.mul(next.add(f.order, 1), at(Q, d+2)), -u)
		sum = sum.add(r.mul(r.mul(next.add(f.order, -1), next.add(f.order, 1)), at(B, d+2)), u)
		if !r.zero(sum) {
			B.add(d, besselSigned(sum, v))
		}
		if d < lo-2 && B[d] == nil && B[d+1] == nil {
			done = true
			break
		}
	}
	if !done {
		return false
	}
	A := besselLaurent{}
	for d, c := range Q {
		A.add(d-1, besselSigned(c, u)) // z^(q-1+d) = z^(q+(d-1))
	}
	for d, c := range B { // -B' + (nu+1) B/z
		A.add(d-1, besselSigned(r.mul(c, f.order.add(besselInteger(1), 1).add(e(d), -1)), u))
	}
	for d, c := range A {
		if r.zero(c) {
			delete(A, d)
		}
	}
	out[keyA], out[keyB] = A, B
	return true
}

// products matches an antiderivative of the same degree in the functions with unknown rational coefficients, for rational
// orders and powers. The powers run from a few below those of the integrand to one above.
func (r *besselReader) products(g *besselGroup) (map[string]besselLaurent, bool) {
	q, ok := spRationalConstant(g.q)
	if !ok {
		return nil, false
	}
	orders := make([]*big.Rat, len(g.families))
	for i, f := range g.families {
		if orders[i], ok = spRationalConstant(f.of.order); !ok {
			return nil, false
		}
	}
	const below, most = 6, 700
	type place struct {
		key string
		d   int
	}
	var unknowns []place
	rows := map[place]int{}
	row := func(p place) int {
		if _, ok := rows[p]; !ok {
			rows[p] = len(rows)
		}
		return rows[p]
	}
	columns := []map[int]*big.Rat{}
	seen := map[string]bool{}
	lo, hi := 1<<20, -(1 << 20)
	for _, l := range g.parts {
		for d := range l {
			lo, hi = min(lo, d), max(hi, d)
		}
	}
	for _, key := range sortedLaurentKeys(g.parts) {
		for _, basis := range besselMonomialsLike(besselMonomial(key)) {
			name := besselMonomialKey(basis)
			if seen[name] {
				continue
			}
			seen[name] = true
			for d := lo - below; d <= hi+1; d++ {
				if unknowns = append(unknowns, place{name, d}); len(unknowns) > most {
					return nil, false
				}
				column := map[int]*big.Rat{}
				put := func(m []int, d int, c *big.Rat) {
					i := row(place{besselMonomialKey(m), d})
					if column[i] == nil {
						column[i] = new(big.Rat)
					}
					column[i].Add(column[i], c)
				}
				// The derivative of z^(q+d) times the monomial; z^(q-1+d') has the index d'.
				own := new(big.Rat).Add(q, big.NewRat(int64(d), 1))
				for i, n := range basis {
					if n == 0 {
						continue
					}
					u, v := besselSigns(g.families[i/2].of.kind)
					to, sign := append([]int(nil), basis...), u
					to[i]--
					times := big.NewRat(int64(n), 1)
					if i%2 == 0 { // F_nu' = u F_(nu+1) + nu/z F_nu
						to[i+1]++
						own.Add(own, times.Mul(times, orders[i/2]))
					} else { // F_(nu+1)' = v F_nu - (nu+1)/z F_(nu+1)
						to[i-1]++
						sign = v
						own.Sub(own, times.Mul(times, new(big.Rat).Add(orders[i/2], big.NewRat(1, 1))))
					}
					put(to, d+1, big.NewRat(int64(sign*n), 1))
				}
				put(basis, d, own)
				columns = append(columns, column)
			}
		}
	}
	// One right-hand side for each monomial of the parameters.
	sides := map[string]map[int]*big.Rat{}
	for key, l := range g.parts {
		for d, c := range l {
			for parameters, n := range c.terms {
				if sides[parameters] == nil {
					sides[parameters] = map[int]*big.Rat{}
				}
				sides[parameters][row(place{key, d})] = new(big.Rat).SetFrac(n, c.den)
			}
		}
	}
	names := make([]string, 0, len(sides))
	for k := range sides {
		names = append(names, k)
	}
	sort.Strings(names)
	matrix := make([][]*big.Rat, len(rows))
	for i := range matrix {
		matrix[i] = make([]*big.Rat, len(columns)+len(names))
		for j := range matrix[i] {
			if j < len(columns) {
				matrix[i][j] = columns[j][i]
			} else {
				matrix[i][j] = sides[names[j-len(columns)]][i]
			}
			if matrix[i][j] == nil {
				matrix[i][j] = new(big.Rat)
			}
		}
	}
	pivots := besselEliminate(matrix, len(columns))
	for _, line := range matrix[len(pivots):] {
		for _, c := range line[len(columns):] {
			if c.Sign() != 0 {
				return nil, false
			}
		}
	}
	out := map[string]besselLaurent{}
	for i, j := range pivots {
		for k, name := range names {
			if c := matrix[i][len(columns)+k]; c.Sign() != 0 {
				at := unknowns[j]
				if out[at.key] == nil {
					out[at.key] = besselLaurent{}
				}
				one := &spPoly{terms: map[string]*big.Int{name: big.NewInt(1)}, den: big.NewInt(1)}
				out[at.key].add(at.d, spScaled(one, c))
			}
		}
	}
	return out, true
}

// besselMonomialsLike are the monomials with the same degree in each family.
func besselMonomialsLike(m []int) [][]int {
	out := [][]int{append([]int(nil), m...)}
	for i := 0; i < len(m); i += 2 {
		var next [][]int
		for _, b := range out {
			for n := m[i] + m[i+1]; n >= 0; n-- {
				c := append([]int(nil), b...)
				c[i], c[i+1] = n, m[i]+m[i+1]-n
				next = append(next, c)
			}
		}
		out = next
	}
	return out
}

// besselEliminate brings the first columns of a matrix to reduced echelon form, with the pivots in the first rows, and
// returns the columns of the pivots.
func besselEliminate(m [][]*big.Rat, columns int) (pivots []int) {
	for j := 0; j < columns && len(pivots) < len(m); j++ {
		at := len(pivots)
		found := -1
		for i := at; i < len(m); i++ {
			if m[i][j].Sign() != 0 {
				found = i
				break
			}
		}
		if found < 0 {
			continue
		}
		m[at], m[found] = m[found], m[at]
		inverse := new(big.Rat).Inv(m[at][j])
		var filled []int
		for k := j; k < len(m[at]); k++ {
			if m[at][k].Sign() != 0 {
				m[at][k].Mul(m[at][k], inverse)
				filled = append(filled, k)
			}
		}
		for i := range m {
			if i == at || m[i][j].Sign() == 0 {
				continue
			}
			factor := new(big.Rat).Set(m[i][j])
			for _, k := range filled {
				m[i][k].Sub(m[i][k], new(big.Rat).Mul(factor, m[at][k]))
			}
		}
		pivots = append(pivots, j)
	}
	return pivots
}

// besselVerify differentiates the answer by the rules of `diff` and compares it with the integrand: the difference is
// brought to the normal form with two orders of each family, in which it must be 0. withRest allows terms without a Bessel
// function, which are integrated apart.
func besselVerify(answer string, integrand ast.Expr, withRest bool, variable string) (ok bool) {
	defer func() {
		if p := recover(); p != nil {
			if p != errBesselShape {
				panic(p)
			}
			ok = false
		}
	}()
	derivative, err := DiffExprString(answer, variable)
	if err != nil {
		return false
	}
	parsed, err := parseStandaloneExpr(derivative)
	if err != nil {
		return false
	}
	r := &besselReader{g: newSpGens(), variable: variable, factors: map[string]*besselFactor{}}
	folded, _ := besselFoldAll(ast.NewSub(parsed, integrand))
	var terms []besselTerm
	for _, t := range r.read(folded) {
		if len(t.factors) > 0 {
			terms = append(terms, t)
		} else if !withRest {
			return false
		}
	}
	groups, ok := r.group(terms)
	if !ok {
		return false
	}
	for _, g := range groups {
		for _, l := range g.parts {
			for _, c := range l {
				if !r.zero(c) {
					return false
				}
			}
		}
	}
	return true
}

// format prints terms: those with the same coefficient and power together.
func (r *besselReader) format(ts []besselTerm) string {
	type part struct {
		front besselTerm
		sum   string
		count int
	}
	var parts []*part
	at := map[string]*part{}
	for _, t := range ts {
		var factors []string
		for _, k := range sortedFactorKeys(t.factors) {
			f := r.factors[k]
			arg := r.monomial(f.c, spConst(f.p))
			s := f.name + "(" + r.text(f.order) + ", " + arg + ")"
			if n := t.factors[k]; n > 1 {
				s += "^" + strconv.Itoa(n)
			}
			factors = append(factors, s)
		}
		product, minus := strings.Join(factors, "*"), false
		key := r.text(t.coef) + "|" + r.text(t.power)
		p := at[key]
		if p == nil {
			if p = at[r.text(t.coef.neg())+"|"+r.text(t.power)]; p != nil {
				minus = true
			} else {
				p = &part{front: t}
				at[key] = p
				parts = append(parts, p)
			}
		}
		switch {
		case p.count == 0:
			p.sum = product
		case minus:
			p.sum += " - " + product
		default:
			p.sum += " + " + product
		}
		p.count++
	}
	var b strings.Builder
	for i, p := range parts {
		coef, sign := p.front.coef, "+"
		if text := r.text(coef); strings.HasPrefix(text, "-") && len(coef.terms) == 1 {
			coef, sign = coef.neg(), "-"
		}
		front := r.monomial(coef, p.front.power)
		sum := p.sum
		if p.count > 1 && front != "1" {
			sum = "(" + sum + ")"
		} else if p.count > 1 && sign == "-" {
			sum = "(" + sum + ")"
		}
		switch {
		case sum == "":
			sum = front
		case front != "1":
			sum = r.quotient(coef, p.front.power, sum)
		}
		switch {
		case i > 0:
			b.WriteString(" " + sign + " ")
		case sign == "-":
			b.WriteString("-")
		}
		b.WriteString(sum)
	}
	return b.String()
}

func (r *besselReader) monomial(coef, power *spPoly) string { return r.quotient(coef, power, "") }

// quotient prints coef * x^power * last, with the denominators last.
func (r *besselReader) quotient(coef, power *spPoly, last string) string {
	var numerator, denominator []string
	coef.normalize()
	if len(coef.terms) != 1 {
		numerator = append(numerator, "("+r.text(coef)+")")
	} else {
		for key, c := range coef.terms {
			if n := c.String(); n != "1" {
				numerator = append(numerator, n)
			}
			if d := coef.den.String(); d != "1" {
				denominator = append(denominator, d)
			}
			idx, exp := spKeyPairs(key)
			for j, gi := range idx {
				s := r.g.names[gi]
				if !r.g.atomic[gi] {
					s = spParen(s)
				}
				if exp[j] > 1 {
					s += "^" + strconv.Itoa(exp[j])
				}
				if r.g.inverse[gi] {
					denominator = append(denominator, s)
				} else {
					numerator = append(numerator, s)
				}
			}
		}
	}
	if n, ok := spRationalConstant(power); ok {
		into := &numerator
		if n.Sign() < 0 {
			n, into = new(big.Rat).Neg(n), &denominator
		}
		switch {
		case n.Sign() == 0:
		case n.Cmp(big.NewRat(1, 1)) == 0:
			*into = append(*into, r.variable)
		case n.IsInt():
			*into = append(*into, r.variable+"^"+n.RatString())
		case n.Cmp(halfRat) == 0:
			*into = append(*into, "sqrt("+r.variable+")")
		default:
			*into = append(*into, r.variable+"^("+n.RatString()+")")
		}
	} else {
		numerator = append(numerator, r.variable+"^"+spParen(r.text(power)))
	}
	if last != "" {
		numerator = append(numerator, last)
	}
	out := strings.Join(numerator, "*")
	if out == "" {
		out = "1"
	}
	switch len(denominator) {
	case 0:
		return out
	case 1:
		return out + "/" + denominator[0]
	}
	return out + "/(" + strings.Join(denominator, "*") + ")"
}
