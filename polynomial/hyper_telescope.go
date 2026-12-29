package polynomial

import (
	"errors"
	"fmt"
	"maps"
	"math/big"
	"slices"
	"strings"
	"time"

	"ferratica/ast"
)

// Creative telescoping (Zeilberger's algorithm) for proper hypergeometric terms: Petkovšek, Wilf and Zeilberger, A=B, Chapter 6. For a
// term F(n, k) it finds polynomials a_0, ..., a_J in n, not all 0, and a rational function R(n, k) with
//
//	sum_j a_j(n)*F(n+j, k) = G(n, k+1) - G(n, k),   G = R*F.
//
// The left side is P(k)*h(k), h = F'/D, where F' is F without its polynomial factor, D a common denominator of the ratios F'(n+j,k)/F'(n,k), and P a
// polynomial in which the a_j are linear. h is a product of factorials, powers and factors that are linear in k, so the canonical
// form h(k+1)/h(k) = p(k+1)/p(k) * q(k)/r(k) of Section 5.3, with q(k) and r(k+i) coprime for all i >= 0, is read off the factors. Gosper's
// equation is then
//
//	P(k)*p(k) = q(k)*x(k+1) - r(k-1)*x(k),
//
// a homogeneous linear system for the a_j and the coefficients of the polynomial x together, and G = r(k-1)/p(k) * x(k) * h(k).
//
// The system is solved without fractions: its rank and its pivots are found modulo a prime at a random point, and Bareiss' elimination,
// whose divisions are exact, runs on the pivots alone. The rank at a point is never above the true one, so an order without a solution
// there has none. Any solution is accepted only after Gosper's equation has been checked as an identity of polynomials.

var (
	errHyperNotProper = errors.New("the summand is not a proper hypergeometric term")
	errHyperTimeout   = errors.New("the search for a recurrence was stopped at its time limit")
)

const (
	hyperMaxShift = 24 // how far one step of n or k may move a factorial
	hyperMaxTerms = 12
	hyperMaxSize  = 60 // unknowns of the linear system
)

// hyperPower is (num/den)^(k*K + n*N + 0); num and den are free of the index and the recurrence variable.
type hyperPower struct {
	num, den packedPoly
	K, N     int64
}

// hyperTerm is scale * num(k)/den * product of affine factors * product of factorials * product of powers.
type hyperTerm struct {
	scale *big.Rat
	num   hyperPoly
	den   packedPoly // free of the index
	lin   map[hyperAffine]int
	fact  map[hyperAffine]int
	pow   []hyperPower
}

func newHyperTerm() *hyperTerm {
	return &hyperTerm{scale: big.NewRat(1, 1), num: hyperPoly{packedInt(1)}, den: packedInt(1), lin: map[hyperAffine]int{}, fact: map[hyperAffine]int{}}
}

func (t *hyperTerm) clone() *hyperTerm {
	return &hyperTerm{scale: new(big.Rat).Set(t.scale), num: t.num, den: t.den, lin: maps.Clone(t.lin), fact: maps.Clone(t.fact), pow: slices.Clone(t.pow)}
}

func (t *hyperTerm) addLinear(a hyperAffine, e int) error {
	a, g := a.normal()
	if a.isZero() {
		return fmt.Errorf("%w: a factor is zero", errHyperNotProper)
	}
	t.scale.Mul(t.scale, dfRatPowInt(big.NewRat(g, 1), int64(e)))
	if a.K == 0 && a.S == ([hyperSymbols]int64{}) {
		return nil // a = 1
	}
	if t.lin[a] += e; t.lin[a] == 0 {
		delete(t.lin, a)
	}
	return nil
}

func (t *hyperTerm) addFactorial(a hyperAffine, e int) error {
	if a.K == 0 && a.S == ([hyperSymbols]int64{}) {
		if a.C < 0 || a.C > sumEvalMaxIndex {
			return fmt.Errorf("%w: the factorial of %d", errHyperNotProper, a.C)
		}
		t.scale.Mul(t.scale, dfRatPowInt(new(big.Rat).SetInt(factorialBigInt(int(a.C))), int64(e)))
		return nil
	}
	if t.fact[a] += e; t.fact[a] == 0 {
		delete(t.fact, a)
	}
	return nil
}

func (t *hyperTerm) addPower(p hyperPower) {
	if p.K == 0 && p.N == 0 {
		return
	}
	for i := range t.pow {
		if q := &t.pow[i]; q.num.equal(p.num) && q.den.equal(p.den) {
			q.K += p.K
			q.N += p.N
			return
		}
	}
	t.pow = append(t.pow, p)
}

func (t *hyperTerm) times(o *hyperTerm) (*hyperTerm, error) {
	out := t.clone()
	out.scale.Mul(out.scale, o.scale)
	out.num, out.den = t.num.mul(o.num), t.den.mul(o.den)
	for a, e := range o.lin {
		if err := out.addLinear(a, e); err != nil {
			return nil, err
		}
	}
	for a, e := range o.fact {
		if err := out.addFactorial(a, e); err != nil {
			return nil, err
		}
	}
	for _, p := range o.pow {
		out.addPower(p)
	}
	return out, nil
}

// ---- reading ----

// hyperReader reads a summand. names[0] is the recurrence variable; constants that are not rational functions of symbols get a name
// of their own.
type hyperReader struct {
	k      string
	names  []string
	opaque map[string]string // the name of a constant by its text
	texts  map[string]string // and back
}

func newHyperReader(k, n string) *hyperReader {
	return &hyperReader{k: k, names: []string{n}, opaque: map[string]string{}, texts: map[string]string{}}
}

func (z *hyperReader) symbol(name string) error {
	if name == z.k || indexOfString(z.names, name) >= 0 {
		return nil
	}
	if len(z.names) == hyperSymbols {
		return fmt.Errorf("%w: it has too many symbols", errHyperNotProper)
	}
	z.names = append(z.names, name)
	return nil
}

func (z *hyperReader) constant(e ast.Expr) (ast.Expr, error) {
	text := ast.Format(e)
	if standaloneMentionsImaginaryUnit(e) {
		return nil, fmt.Errorf("%w: it has the imaginary unit", errHyperNotProper)
	}
	name, ok := z.opaque[text]
	if !ok {
		name = fmt.Sprintf("hyperconst%d", len(z.opaque)+1)
		z.opaque[text], z.texts[name] = name, text
	}
	return ast.NewVariable(name), z.symbol(name)
}

func standaloneMentionsImaginaryUnit(e ast.Expr) bool {
	symbols := map[string]bool{}
	sumCollectSymbols(e, symbols)
	return symbols["i"] || symbols["I"]
}

// restore writes the constants back.
func (z *hyperReader) restore(e ast.Expr) ast.Expr {
	return mapExprAST(e, func(n ast.Expr) ast.Expr {
		if s, ok := n.(*ast.Symbol); ok {
			if text, ok := z.texts[s.Name]; ok {
				if c, err := parseStandaloneExpr(text); err == nil {
					return c
				}
			}
		}
		return n
	})
}

func (z *hyperReader) free(e ast.Expr) bool {
	return !containsVariable(e, z.k) && !containsVariable(e, z.names[0])
}

// rational reads a rational function of the symbols and the index.
func (z *hyperReader) rational(e ast.Expr) (*RationalFunc, error) {
	symbols := map[string]bool{}
	sumCollectSymbols(e, symbols)
	if standaloneMentionsImaginaryUnit(e) {
		return nil, errHyperNotProper
	}
	for _, name := range slices.Sorted(maps.Keys(symbols)) {
		if name == "e" || name == "pi" {
			return nil, errHyperNotProper
		}
		if err := z.symbol(name); err != nil {
			return nil, err
		}
	}
	rf, ok := sumPlainRational(e, z.k)
	if !ok {
		return nil, errHyperNotProper
	}
	return rf, nil
}

func (z *hyperReader) affine(e ast.Expr) (a hyperAffine, err error) {
	fail := fmt.Errorf("%w: %s is not linear with integer coefficients", errHyperNotProper, ast.Format(e))
	rf, err := z.rational(e)
	if err != nil {
		return a, fail
	}
	if a, ok := z.affineOf(rf.Simplify()); ok {
		return a, nil
	}
	return a, fail
}

func (z *hyperReader) affineOf(rf *RationalFunc) (a hyperAffine, ok bool) {
	if !rf.Den.IsConstant() {
		return a, false
	}
	p, den, ok := readHyperPoly(rf.Num.Mul(NewPolyConst(new(big.Rat).Inv(rf.Den.Const))), z.k, z.names)
	if !ok || den.Cmp(big.NewInt(1)) != 0 {
		return a, false
	}
	return affineOfPoly(p)
}

func affineOfPoly(p hyperPoly) (a hyperAffine, ok bool) {
	small := func(n *big.Int) (int64, bool) { return n.Int64(), n.IsInt64() && n.BitLen() < 40 }
	if p.degree() > 1 {
		return a, false
	}
	if p.degree() == 1 {
		n, isNumber := p[1].integer()
		if !isNumber {
			return a, false
		}
		if a.K, ok = small(n); !ok {
			return a, false
		}
	}
	if len(p) == 0 {
		return a, true
	}
	for _, t := range p[0] {
		n, ok := small(t.c)
		if !ok {
			return a, false
		}
		if t.e == 0 {
			a.C = n
			continue
		}
		found := false
		for i := 0; i < hyperSymbols; i++ {
			if t.e == 1<<packedShift(i) {
				a.S[i], found = n, true
			}
		}
		if !found {
			return a, false
		}
	}
	return a, true
}

// polynomialPower multiplies t by p^e. A negative power needs factors that are linear, or free of the index and of n.
func (z *hyperReader) polynomialPower(t *hyperTerm, p *PolyMV, e int) error {
	q, den, ok := readHyperPoly(p, z.k, z.names)
	if !ok || len(q) == 0 {
		return errHyperNotProper
	}
	t.scale.Mul(t.scale, dfRatPowInt(new(big.Rat).SetFrac(big.NewInt(1), den), int64(e)))
	if a, ok := affineOfPoly(q); ok {
		if a.K == 0 && a.S == ([hyperSymbols]int64{}) {
			t.scale.Mul(t.scale, dfRatPowInt(big.NewRat(a.C, 1), int64(e)))
			return nil
		}
		if e < 0 {
			return t.addLinear(a, e)
		}
	}
	if e > 0 {
		for ; e > 0; e-- {
			t.num = t.num.mul(q)
		}
		return nil
	}
	g := newSpGens()
	sp, err := spFromPolyMV(q.polyMV(z.k, z.names), g)
	if err != nil {
		return err
	}
	unit, factors, err := spFactorize(sp, g)
	if err != nil {
		return err
	}
	t.scale.Mul(t.scale, dfRatPowInt(unit, int64(e)))
	for _, f := range factors {
		q, den, ok := readHyperPoly(spToPolyMV(f.poly, g), z.k, z.names)
		if !ok {
			return errHyperNotProper
		}
		t.scale.Mul(t.scale, dfRatPowInt(new(big.Rat).SetFrac(big.NewInt(1), den), int64(e*f.mult)))
		if a, ok := affineOfPoly(q); ok {
			if err := t.addLinear(a, e*f.mult); err != nil {
				return err
			}
			continue
		}
		if q.degree() > 0 || q[0].degree(0) > 0 {
			return fmt.Errorf("%w: its denominator has a factor that is not linear", errHyperNotProper)
		}
		t.den = t.den.mul(q[0].pow(-e * f.mult))
	}
	return nil
}

func (p hyperPoly) polyMV(k string, names []string) *PolyMV {
	out := NewPolyConst(new(big.Rat))
	for i, c := range p {
		term := c.polyMV(names)
		if i > 0 {
			term = term.Mul(NewPolyMVTerm(k, i))
		}
		out = out.Add(term)
	}
	return out
}

func (z *hyperReader) read(e ast.Expr) ([]*hyperTerm, error) {
	one := func(t *hyperTerm, err error) ([]*hyperTerm, error) {
		if err != nil {
			return nil, err
		}
		if len(t.num) == 0 {
			return nil, nil
		}
		return []*hyperTerm{t}, nil
	}
	if rf, err := z.rational(e); err == nil {
		rf = rf.Simplify()
		if rf.IsZero() {
			return nil, nil
		}
		t := newHyperTerm()
		if err := z.polynomialPower(t, rf.Num, 1); err != nil {
			return nil, err
		}
		return one(t, z.polynomialPower(t, rf.Den, -1))
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		terms, err := z.read(n.Expr)
		if err == nil && n.Op == ast.UnaryMinus {
			for _, t := range terms {
				t.scale.Neg(t.scale)
			}
		}
		return terms, err
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			return z.readPower(n)
		}
		left, err := z.read(n.Left)
		if err != nil {
			return nil, err
		}
		right, err := z.read(n.Right)
		if err != nil {
			return nil, err
		}
		switch n.Op {
		case ast.BinarySub:
			for _, t := range right {
				t.scale.Neg(t.scale)
			}
			fallthrough
		case ast.BinaryAdd:
			return append(left, right...), nil
		case ast.BinaryDiv:
			if len(right) != 1 {
				return nil, fmt.Errorf("%w: it divides by a sum", errHyperNotProper)
			}
			inverse, err := z.inverse(right[0])
			if err != nil {
				return nil, err
			}
			right = []*hyperTerm{inverse}
		}
		return hyperProducts(left, right)
	case *ast.CallExpr:
		name := ""
		if n.Callee != nil {
			name = strings.ToLower(n.Callee.Name)
		}
		t := newHyperTerm()
		switch {
		case (name == "factorial" || name == "gamma") && len(n.Args) == 1:
			a, err := z.affine(n.Args[0])
			if err != nil {
				return nil, err
			}
			if name == "gamma" {
				a.C--
			}
			return one(t, t.addFactorial(a, 1))
		case (name == "binomial" || name == "binom" || name == "choose") && len(n.Args) == 2:
			top, err := z.affine(n.Args[0])
			if err != nil {
				return nil, err
			}
			bottom, err := z.affine(n.Args[1])
			if err != nil {
				return nil, err
			}
			return one(t, errors.Join(t.addFactorial(top, 1), t.addFactorial(bottom, -1), t.addFactorial(top.plus(bottom, -1), -1)))
		case name == "exp" && len(n.Args) == 1 && !z.free(e):
			return z.readPower(&ast.BinaryExpr{Op: ast.BinaryPow, Left: ast.NewVariable("e"), Right: n.Args[0]})
		}
	}
	if z.free(e) {
		c, err := z.constant(e)
		if err != nil {
			return nil, err
		}
		return z.read(c)
	}
	return nil, errHyperNotProper
}

func hyperProducts(left, right []*hyperTerm) ([]*hyperTerm, error) {
	if len(left)*len(right) > hyperMaxTerms {
		return nil, fmt.Errorf("%w: it has too many terms", errHyperNotProper)
	}
	var out []*hyperTerm
	for _, a := range left {
		for _, b := range right {
			t, err := a.times(b)
			if err != nil {
				return nil, err
			}
			out = append(out, t)
		}
	}
	return out, nil
}

func (z *hyperReader) inverse(t *hyperTerm) (*hyperTerm, error) {
	out := newHyperTerm()
	out.scale.Inv(t.scale)
	out.num = hyperPoly{t.den}
	for a, e := range t.lin {
		out.lin[a] = -e
	}
	for a, e := range t.fact {
		out.fact[a] = -e
	}
	for _, p := range t.pow {
		out.addPower(hyperPower{p.num, p.den, -p.K, -p.N})
	}
	return out, z.polynomialPower(out, t.num.polyMV(z.k, z.names), -1)
}

func (z *hyperReader) readPower(n *ast.BinaryExpr) ([]*hyperTerm, error) {
	if q, ok := evalNumericRationalConstant(n.Right); ok {
		e, small := sumSmallInt(q, 12)
		if !small {
			if z.free(n.Left) {
				c, err := z.constant(n)
				if err != nil {
					return nil, err
				}
				return z.read(c)
			}
			return nil, errHyperNotProper
		}
		base, err := z.read(n.Left)
		if err != nil {
			return nil, err
		}
		if e < 0 {
			if len(base) != 1 {
				return nil, errHyperNotProper
			}
			inverse, err := z.inverse(base[0])
			if err != nil {
				return nil, err
			}
			base, e = []*hyperTerm{inverse}, -e
		}
		out := []*hyperTerm{newHyperTerm()}
		for ; e > 0; e-- {
			if out, err = hyperProducts(out, base); err != nil {
				return nil, err
			}
		}
		return out, nil
	}
	if !z.free(n.Left) {
		return nil, fmt.Errorf("%w: a base and its exponent hold an index", errHyperNotProper)
	}
	exponent, err := z.rational(n.Right)
	if err != nil {
		return nil, errHyperNotProper
	}
	base := n.Left
	rf, err := z.rational(base)
	if err != nil {
		if base, err = z.constant(base); err != nil {
			return nil, err
		}
		if rf, err = z.rational(base); err != nil {
			return nil, err
		}
	}
	rf = rf.Simplify()
	if rf.IsZero() {
		return nil, errHyperNotProper
	}
	// base^(K*k + N*n + rest) = base^(K*k) * base^(N*n) * base^rest for integers K and N times integers k and n.
	p, den, ok := readHyperPoly(exponent.Num, z.k, z.names)
	if !ok || !exponent.Den.IsConstant() {
		return nil, errHyperNotProper
	}
	scale := new(big.Rat).SetFrac(big.NewInt(1), den)
	scale.Quo(scale, exponent.Den.Const)
	slope := func(c packedPoly) (int64, bool) {
		n, isNumber := c.integer()
		if !isNumber {
			return 0, false
		}
		return sumRatInt64(new(big.Rat).Mul(scale, new(big.Rat).SetInt(n)))
	}
	power := hyperPower{}
	if p.degree() > 1 {
		return nil, errHyperNotProper
	}
	if p.degree() == 1 {
		if power.K, ok = slope(p[1]); !ok {
			return nil, errHyperNotProper
		}
	}
	var rest packedPoly
	for _, t := range p[0] {
		switch e := t.e >> packedShift(0) & 0xffff; {
		case e == 0:
			rest = append(rest, t)
		case t.e == 1<<packedShift(0):
			if power.N, ok = sumRatInt64(new(big.Rat).Mul(scale, new(big.Rat).SetInt(t.c))); !ok {
				return nil, errHyperNotProper
			}
		default:
			return nil, errHyperNotProper
		}
	}
	num, denominator, ok := z.symbolsOnly(rf)
	if !ok {
		return nil, errHyperNotProper
	}
	power.num, power.den = num, denominator
	out := newHyperTerm()
	out.addPower(power)
	if rest.isZero() {
		return []*hyperTerm{out}, nil
	}
	restValue := rest.rational(z.names).Mul(NewRationalConst(scale)).Simplify()
	restExpr, err := parseStandaloneExpr(restValue.String())
	if err != nil {
		return nil, err
	}
	constant := ast.Expr(ast.NewPower(base, restExpr))
	if q, ok := algorithmHyperConstantRat(restValue); !ok || !q.IsInt() {
		if constant, err = z.constant(z.restore(constant)); err != nil {
			return nil, err
		}
	}
	factor, err := z.read(constant)
	if err != nil {
		return nil, err
	}
	return hyperProducts([]*hyperTerm{out}, factor)
}

// symbolsOnly splits a rational function without the index and the recurrence variable into integer polynomials.
func (z *hyperReader) symbolsOnly(rf *RationalFunc) (num, den packedPoly, ok bool) {
	a, da, okA := readHyperPoly(rf.Num, z.k, z.names)
	b, db, okB := readHyperPoly(rf.Den, z.k, z.names)
	if !okA || !okB || len(a) != 1 || len(b) != 1 || a[0].degree(0) > 0 || b[0].degree(0) > 0 {
		return nil, nil, false
	}
	num, den = a[0].scale(db), b[0].scale(da)
	content := new(big.Int)
	for _, t := range append(slices.Clone(num), den...) {
		content.GCD(nil, nil, content, new(big.Int).Abs(t.c))
	}
	if den[0].c.Sign() < 0 {
		content.Neg(content)
	}
	num, _ = num.quotient(packedBig(content))
	den, _ = den.quotient(packedBig(content))
	return num, den, true
}

// ---- telescoping ----

// hyperRatio is a quotient of two values of a term without its polynomial factor.
type hyperRatio struct {
	c   *big.Rat
	lin map[hyperAffine]int
	pow []int64 // the exponent of each power of the term
}

// ratio is F'(n+dn, k+dk)/F'(n, k).
func (t *hyperTerm) ratio(dn, dk int64) (*hyperRatio, error) {
	out := newHyperTerm()
	step := func(a hyperAffine) int64 { return a.K*dk + a.S[0]*dn }
	for a, m := range t.fact {
		d := step(a)
		if d > hyperMaxShift || d < -hyperMaxShift {
			return nil, fmt.Errorf("%w: a factorial moves too far", errHyperNotProper)
		}
		for i := int64(1); i <= d; i++ {
			if err := out.addLinear(a.plus(hyperAffine{C: i}, 1), m); err != nil {
				return nil, err
			}
		}
		for i := int64(0); i < -d; i++ {
			if err := out.addLinear(a.plus(hyperAffine{C: i}, -1), -m); err != nil {
				return nil, err
			}
		}
	}
	for a, m := range t.lin {
		if d := step(a); d != 0 {
			if err := errors.Join(out.addLinear(a.plus(hyperAffine{C: d}, 1), m), out.addLinear(a, -m)); err != nil {
				return nil, err
			}
		}
	}
	r := &hyperRatio{c: out.scale, lin: out.lin}
	for _, p := range t.pow {
		r.pow = append(r.pow, p.K*dk+p.N*dn)
	}
	return r, nil
}

func hyperProduct(factors map[hyperAffine]int) hyperPoly {
	out := hyperPoly{packedInt(1)}
	for a, e := range factors {
		for ; e > 0; e-- {
			out = out.mul(a.poly())
		}
	}
	return out
}

// hyperTelescoper is a proved relation sum_j a[j]*F(n+j, k) = G(n, k+1) - G(n, k).
type hyperTelescoper struct {
	a []packedPoly
	g *hyperTerm // G
}

// telescope searches for the relation of the least order from `from` to maxOrder. nil without an error says that there is none.
func (t *hyperTerm) telescope(from, maxOrder int, until time.Time) (*hyperTelescoper, error) {
	for order := from; order <= maxOrder; order++ {
		out, err := t.telescopeOrder(order, until)
		if out != nil || err != nil {
			return out, err
		}
	}
	return nil, nil
}

func (t *hyperTerm) telescopeOrder(order int, until time.Time) (*hyperTelescoper, error) {
	ratios := make([]*hyperRatio, order+1)
	lowest := map[hyperAffine]int{} // the least exponents: D = product of a^(-lowest)
	high, low := make([]int64, len(t.pow)), make([]int64, len(t.pow))
	common := big.NewInt(1)
	for j := range ratios {
		r, err := t.ratio(int64(j), 0)
		if err != nil {
			return nil, err
		}
		ratios[j] = r
		for a, e := range r.lin {
			lowest[a] = min(lowest[a], e)
		}
		for i, e := range r.pow {
			if e > high[i] {
				high[i] = e
			}
			if e < low[i] {
				low[i] = e
			}
		}
		common.Mul(common, new(big.Int).Quo(r.c.Denom(), new(big.Int).GCD(nil, nil, common, r.c.Denom())))
	}
	h := t.clone() // F'/D, with the constants of D
	h.num = hyperPoly{packedInt(1)}
	h.scale.Quo(h.scale, new(big.Rat).SetInt(common))
	for a, e := range lowest {
		if e != 0 {
			if err := h.addLinear(a, e); err != nil {
				return nil, err
			}
		}
	}
	for i, p := range t.pow {
		h.den = h.den.mul(p.den.pow(int(high[i]))).mul(p.num.pow(int(-low[i])))
	}
	P := make([]hyperPoly, order+1)
	for j, r := range ratios {
		extra := map[hyperAffine]int{}
		for a, e := range lowest {
			extra[a] = r.lin[a] - e
		}
		c := packedBig(new(big.Int).Quo(new(big.Int).Mul(r.c.Num(), common), r.c.Denom()))
		for i, p := range t.pow {
			c = c.mul(p.num.pow(int(r.pow[i] - low[i]))).mul(p.den.pow(int(high[i] - r.pow[i])))
		}
		P[j] = t.num.mapCoefficients(func(q packedPoly) packedPoly { return q.shifted(0, int64(j)) }).mul(hyperProduct(extra)).scale(c)
	}

	// The canonical form of h(k+1)/h(k).
	step, err := h.ratio(0, 1)
	if err != nil {
		return nil, err
	}
	up, down := map[hyperAffine]int{}, map[hyperAffine]int{}
	for a, e := range step.lin {
		if e > 0 {
			up[a] = e
		} else {
			down[a] = -e
		}
	}
	joint := map[hyperAffine]int{} // the factors of p(k)
	for {
		var f, g hyperAffine
		gap := int64(-1)
		for a := range up {
			for b := range down {
				d := a.plus(b, -1)
				if a.K == 0 || a.K != b.K || d.S != ([hyperSymbols]int64{}) || d.C < 0 || d.C%a.K != 0 {
					continue
				}
				if i := d.C / a.K; gap < 0 || i < gap {
					f, g, gap = a, b, i
				}
			}
		}
		if gap < 0 {
			break
		}
		if gap > 1000 {
			return nil, fmt.Errorf("%w: two factors are too far apart", errHyperNotProper)
		}
		m := min(up[f], down[g])
		if up[f] -= m; up[f] == 0 {
			delete(up, f)
		}
		if down[g] -= m; down[g] == 0 {
			delete(down, g)
		}
		for s := int64(1); s <= gap; s++ {
			joint[f.plus(hyperAffine{C: s * f.K}, -1)] += m
		}
	}
	cUp, cDown := packedBig(step.c.Num()), packedBig(step.c.Denom())
	for i, p := range h.pow {
		above, below := p.num, p.den
		e := step.pow[i]
		if e < 0 {
			above, below, e = below, above, -e
		}
		cUp, cDown = cUp.mul(above.pow(int(e))), cDown.mul(below.pow(int(e)))
	}
	before := map[hyperAffine]int{} // the factors of r(k-1), up to the constant from normal, which is 1 as a factor keeps its first coefficient
	for a, e := range down {
		before[a.plus(hyperAffine{C: a.K}, -1)] += e
	}
	p, q, r := hyperProduct(joint), hyperProduct(up).scale(cUp), hyperProduct(before).scale(cDown)
	for j := range P {
		P[j] = P[j].mul(p)
	}

	// The degree of x, for a left side of degree top or less.
	top := -1
	for j := range P {
		top = max(top, P[j].degree())
	}
	bound := top - max(q.degree(), r.degree())
	if d := q.degree(); d == r.degree() && q[d].equal(r[d]) {
		bound = top - d + 1
		if d > 0 {
			// The coefficient of k^(m+d-1) in q(k)*x(k+1) - r(k-1)*x(k) for x = k^m is m*lc + q_(d-1) - r_(d-1).
			if m, ok := r[d-1].sub(q[d-1]).quotient(q[d]); ok {
				if n, isNumber := m.integer(); isNumber && n.Sign() >= 0 && n.IsInt64() && n.Int64() < 1000 {
					bound = max(bound, int(n.Int64()))
				}
			}
		} else {
			bound = max(bound, 0)
		}
	}
	if bound < 0 {
		// x = 0: the left side vanishes, which only a combination of the P_j can bring about.
		bound = -1
	}
	unknowns := bound + 1 + order + 1
	if unknowns > hyperMaxSize {
		return nil, fmt.Errorf("%w: the linear system is too large", errHyperNotProper)
	}
	columns := make([]hyperPoly, 0, unknowns)
	index, next := hyperPoly{packedInt(1)}, hyperPoly{packedInt(1)}
	for i := 0; i <= bound; i++ {
		columns = append(columns, r.mul(index).add(q.mul(next), -1))
		index, next = index.mul(hyperPoly{nil, packedInt(1)}), next.mul(hyperPoly{packedInt(1), packedInt(1)})
	}
	columns = append(columns, P...)
	solution, err := hyperNullVector(columns, bound+1, until)
	if err != nil || solution == nil {
		return nil, err
	}
	solution = hyperPrimitive(solution)
	x, a := hyperPoly(solution[:bound+1]).trim(), solution[bound+1:]

	// The proof: Gosper's equation, as an identity of polynomials.
	var left hyperPoly
	for j := range P {
		left = left.add(P[j].scale(a[j]), 1)
	}
	right := q.mul(x.compose(hyperPoly{packedInt(1), packedInt(1)})).add(r.mul(x), -1)
	if len(left.add(right, -1)) != 0 {
		return nil, fmt.Errorf("internal check failed: the relation found by creative telescoping does not hold")
	}
	if order > 0 && (a[order].isZero() || a[0].isZero()) || order == 0 && a[0].isZero() {
		if a[order].isZero() {
			return nil, nil // a lower order would have been found
		}
	}
	g := h.clone()
	g.num = x.scale(cDown)
	for f, e := range before {
		if err := g.addLinear(f, e); err != nil {
			return nil, err
		}
	}
	for f, e := range joint {
		if err := g.addLinear(f, -e); err != nil {
			return nil, err
		}
	}
	return &hyperTelescoper{a: a, g: g}, nil
}

// hyperNullVector is a solution v of sum_i v_i*columns[i] = 0 in which an unknown from first on is not 0, or nil. The solutions with
// v_i = 0 for all i >= first are only 0: q(k)*x(k+1) = r(k-1)*x(k) has no polynomial solution unless F is a rational function of k alone.
func hyperNullVector(columns []hyperPoly, first int, until time.Time) ([]packedPoly, error) {
	rows := 0
	for _, c := range columns {
		rows = max(rows, len(c))
	}
	n := len(columns)
	entry := func(i, j int) packedPoly {
		if i < len(columns[j]) {
			return columns[j][i]
		}
		return nil
	}
	// The pivots at a point modulo a prime.
	point := [hyperSymbols]uint64{1099511628211, 2305843009213693907 / 7, 1000000007 * 97, 982451653 * 101}
	m := make([][]uint64, rows)
	order := make([]int, rows)
	for i := range m {
		m[i], order[i] = make([]uint64, n), i
		for j := range m[i] {
			m[i][j] = entry(i, j).at(point)
		}
	}
	var pivots []int
	free := -1
	rank := 0
	for j := 0; j < n; j++ {
		at := -1
		for i := rank; i < rows; i++ {
			if m[i][j] != 0 {
				at = i
				break
			}
		}
		if at < 0 {
			if free < 0 && j >= first {
				free = j
				break
			}
			if j < first {
				continue
			}
			break
		}
		m[rank], m[at], order[rank], order[at] = m[at], m[rank], order[at], order[rank]
		inverse := powPrime(m[rank][j], packedPrime-2)
		for i := rank + 1; i < rows; i++ {
			if m[i][j] == 0 {
				continue
			}
			f := mulPrime(m[i][j], inverse)
			for l := j; l < n; l++ {
				s := m[i][l] + packedPrime - mulPrime(f, m[rank][l])
				if s >= packedPrime {
					s -= packedPrime
				}
				m[i][l] = s
			}
		}
		pivots = append(pivots, j)
		rank++
	}
	if free < 0 {
		return nil, nil
	}
	// Bareiss on the pivot rows and columns, with the free column as the right side.
	w := make([][]packedPoly, rank)
	for i := range w {
		w[i] = make([]packedPoly, rank+1)
		for j, column := range pivots {
			w[i][j] = entry(order[i], column)
		}
		w[i][rank] = entry(order[i], free).neg()
	}
	previous := packedInt(1)
	for s := 0; s < rank; s++ {
		best := -1
		for i := s; i < rank; i++ {
			if !w[i][s].isZero() && (best < 0 || len(w[i][s]) < len(w[best][s])) {
				best = i
			}
		}
		if best < 0 {
			return nil, fmt.Errorf("internal error: a pivot of the linear system vanishes")
		}
		w[s], w[best] = w[best], w[s]
		for i := s + 1; i < rank; i++ {
			if !until.IsZero() && time.Now().After(until) {
				return nil, errHyperTimeout
			}
			for j := s + 1; j <= rank; j++ {
				value := w[s][s].mul(w[i][j])
				if !w[i][s].isZero() && !w[s][j].isZero() {
					value = value.sub(w[i][s].mul(w[s][j]))
				}
				exact, ok := value.quotient(previous)
				if !ok {
					return nil, fmt.Errorf("internal error: an elimination step does not divide")
				}
				w[i][j] = exact
			}
			w[i][s] = nil
		}
		previous = w[s][s]
	}
	out := make([]packedPoly, n)
	determinant := packedInt(1)
	if rank > 0 {
		determinant = w[rank-1][rank-1]
	}
	out[free] = determinant
	for i := rank - 1; i >= 0; i-- {
		value := determinant.mul(w[i][rank])
		for j := i + 1; j < rank; j++ {
			value = value.sub(w[i][j].mul(out[pivots[j]]))
		}
		exact, ok := value.quotient(w[i][i])
		if !ok {
			return nil, fmt.Errorf("internal error: a back substitution does not divide")
		}
		out[pivots[i]] = exact
	}
	return out, nil
}

// hyperPrimitive divides the entries by their greatest common divisor, with a positive leading coefficient of the last one that is not 0.
func hyperPrimitive(v []packedPoly) []packedPoly {
	names := []string{"n1", "n2", "n3", "n4"}
	var common *PolyMV
	for _, p := range v {
		if p.isZero() {
			continue
		}
		if common == nil {
			common = p.polyMV(names)
		} else if !common.IsConstant() {
			common = PolyMVGCD(common, p.polyMV(names))
		}
	}
	divide := func(q packedPoly) bool {
		out := make([]packedPoly, len(v))
		for i, p := range v {
			var ok bool
			if out[i], ok = p.quotient(q); !ok {
				return false
			}
		}
		v = out
		return true
	}
	if common != nil && !common.IsConstant() {
		if q, _, ok := readHyperPoly(common, "", names); ok && len(q) == 1 {
			// The divisor as a primitive integer polynomial: Gauss' lemma makes the division exact over Z.
			content := new(big.Int)
			for _, t := range q[0] {
				content.GCD(nil, nil, content, new(big.Int).Abs(t.c))
			}
			if primitive, ok := q[0].quotient(packedBig(content)); ok {
				divide(primitive)
			}
		}
	}
	content := new(big.Int)
	negative := false
	for _, p := range v {
		for _, t := range p {
			content.GCD(nil, nil, content, new(big.Int).Abs(t.c))
		}
		if len(p) > 0 {
			negative = p[0].c.Sign() < 0
		}
	}
	if negative {
		content.Neg(content)
	}
	divide(packedBig(content))
	return v
}
