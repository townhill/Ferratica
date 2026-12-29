package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// An exact certificate that D(answer) = integrand on principal branches, for towers mixing square
// roots with exp, log, sin, cos, tan and arctan (Ferratica-bst9g).
//
// Every call becomes a formal generator of one ring, and only identities of FUNCTIONS are used to
// share one: equal arguments give the same principal value; exp(n*w) = exp(w)^n and
// a^(n/2) = sqrt(a)^n for integer n; sqrt(a)^2 = a; cos^2 + sin^2 = 1; tan = sin/cos. No logarithm or
// radical is split or merged, those being the rewrites that fail by a factor or a multiple of 2*pi*i
// (Corless-Jeffrey 1996, Theorems 1-5, pp.30-31). Each generator has its true derivative, so
// D(answer) - integrand = 0 in the ring is an identity of functions wherever both sides are defined.
//
// "Defined" is the second half: a divisor that is nonzero in the ring must not vanish as a function.
// It cannot when the ring is a field that embeds in the germs of meromorphic functions:
//
//   - Bronstein Corollary 9.2.2 (p.281): if Dv_i = Du_i/u_i and no nontrivial product of integer
//     powers of the u_i is constant, C(x)(u_i, v_i) has transcendence degree >= n over C(x). For a
//     tower with one new transcendental per pair the generators are then algebraically independent.
//     The hypothesis is that the Dv_i are linearly independent over Q (independentPairs). sin, cos,
//     tan and arctan contribute i times a real pair.
//   - The square roots generate a field by Kummer theory (Lang VI Theorem 8.1, pp.294-295:
//     squareClassSolver), and sqrt(b) is quadratic over K(s) when the norm of b to K is no square
//     there (squareRootsFormField).
//
// Anything else is declined, which says nothing about the answer.
//
// CLAUDE.md §7 override (scope): roots of index above 2, two square roots nested in others, the
// constants e and i, constant exp and log values, and inputs above the work caps below are declined.
// The complete version needs Kneser's theorem for the roots and a decision for constants, for which
// no algorithm is known.

const (
	formalCertificateMaxNodes      = 250
	formalCertificateMaxGenerators = 6
	formalCertificateMaxRoots      = 3
	formalCertificateMaxExpScale   = 12
)

var errFormalCertificateScope = errors.New("polynomial: outside the scope of the formal generator certificate")

// errFormalExpScale asks for a restart with the generators exp(w/scale).
type errFormalExpScale struct{ scale int64 }

func (e errFormalExpScale) Error() string {
	return fmt.Sprintf("exp arguments need the scale %d", e.scale)
}

type formalKind int

const (
	formalExp formalKind = iota
	formalLog
	formalSinCos
	formalTan
	formalArctan
)

// formalCall is one generator: arg is its argument in the ring, pair the derivative Du/u of its
// logarithmic pair (without the factor i of the trigonometric kinds).
type formalCall struct {
	kind       formalKind
	arg, value *RationalFunc
	cos        *RationalFunc
	pair       *RationalFunc
}

func (c formalCall) imaginary() bool { return c.kind != formalExp && c.kind != formalLog }

type formalRoot struct {
	v        string
	radicand *RationalFunc
	cosine   bool // cos(u) stored as a root of 1 - sin(u)^2: not the principal one
}

type formalRing struct {
	k        *algebraicFieldArith
	D        *DiffOperator
	variable string
	expScale int64
	useSin   bool
	calls    []formalCall
	roots    []formalRoot
}

// formalGeneratorCertifies reports whether D(answer) = integrand is proved. False is no verdict.
func formalGeneratorCertifies(answer, integrand, variable string) (ok bool) {
	defer func() {
		if recover() != nil {
			ok = false
		}
	}()
	a, errs := parser.Parse(answer)
	if len(errs) > 0 || a == nil {
		return false
	}
	f, errs := parser.Parse(integrand)
	if len(errs) > 0 || f == nil {
		return false
	}
	if astNodeCount(a) > formalCertificateMaxNodes || astNodeCount(f) > formalCertificateMaxNodes ||
		len(radicalTransportParams(variable, a, f)) > 2 {
		return false
	}
	useSin := false
	for _, name := range []string{"sin", "cos"} {
		useSin = useSin || astHasCall(a, name) || astHasCall(f, name)
	}
	for scale := int64(1); scale <= formalCertificateMaxExpScale; {
		r := &formalRing{
			k:        &algebraicFieldArith{},
			D:        &DiffOperator{VarDeriv: map[string]*RationalFunc{variable: rationalOne}},
			variable: variable, expScale: scale, useSin: useSin,
		}
		err := r.certify(a, f)
		var rescale errFormalExpScale
		if errors.As(err, &rescale) && rescale.scale > scale {
			scale = rescale.scale
			continue
		}
		return err == nil
	}
	return false
}

func (r *formalRing) certify(answer, integrand ast.Expr) error {
	a, err := r.build(answer)
	if err != nil {
		return err
	}
	f, err := r.build(integrand)
	if err != nil {
		return err
	}
	da, err := r.k.canon(r.D.DerivRationalFunc(a))
	if err != nil {
		return err
	}
	difference, err := r.k.canon(da.Sub(f))
	if err != nil {
		return err
	}
	if !difference.IsZero() || !r.squareRootsFormField() || !r.independentPairs() {
		return errFormalCertificateScope
	}
	return nil
}

func (r *formalRing) build(e ast.Expr) (*RationalFunc, error) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return NewRationalFunc(NewPolyConst(n.Value), polyOne), nil
	case *ast.Symbol:
		if n.Name == r.variable {
			return NewRationalFunc(NewPolyVar(n.Name), polyOne), nil
		}
		switch strings.ToLower(n.Name) {
		case "e", "i", "inf", "infinity", "oo", "nan", "undefined":
			return nil, errFormalCertificateScope
		}
		if strings.HasPrefix(n.Name, formalPrefix) {
			return nil, errFormalCertificateScope
		}
		return NewRationalFunc(NewPolyVar(n.Name), polyOne), nil
	case *ast.UnaryExpr:
		u, err := r.build(n.Expr)
		if err != nil || n.Op == ast.UnaryPlus {
			return u, err
		}
		return u.Neg(), nil
	case *ast.BinaryExpr:
		return r.buildBinary(n)
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			return nil, errFormalCertificateScope
		}
		u, err := r.build(n.Args[0])
		if err != nil {
			return nil, err
		}
		return r.call(strings.ToLower(n.Callee.Name), u)
	}
	return nil, errFormalCertificateScope
}

func (r *formalRing) buildBinary(n *ast.BinaryExpr) (*RationalFunc, error) {
	a, err := r.build(n.Left)
	if err != nil {
		return nil, err
	}
	b, err := r.build(n.Right)
	if err != nil {
		return nil, err
	}
	switch n.Op {
	case ast.BinaryAdd:
		return r.k.canon(a.Add(b))
	case ast.BinarySub:
		return r.k.canon(a.Sub(b))
	case ast.BinaryMul:
		return r.k.canon(a.Mul(b))
	case ast.BinaryDiv:
		return r.quotient(a, b)
	case ast.BinaryPow:
		q, ok := rationalFuncAsRat(b)
		if !ok || !q.Num().IsInt64() || !q.Denom().IsInt64() || q.Denom().Int64() > 2 {
			return nil, errFormalCertificateScope
		}
		if q.Denom().Int64() == 2 {
			if a, err = r.sqrt(a); err != nil {
				return nil, err
			}
		}
		return r.power(a, q.Num().Int64())
	}
	return nil, errFormalCertificateScope
}

// quotient refuses a divisor that is zero in the ring; canon refuses a zero divisor.
func (r *formalRing) quotient(a, b *RationalFunc) (*RationalFunc, error) {
	b, err := r.k.canon(b)
	if err != nil {
		return nil, err
	}
	if b.IsZero() {
		return nil, errFormalCertificateScope
	}
	return r.k.canon(a.Div(b))
}

func (r *formalRing) power(a *RationalFunc, n int64) (*RationalFunc, error) {
	const maxExponent = 24
	if n > maxExponent || n < -maxExponent {
		return nil, errFormalCertificateScope
	}
	out := rationalOne
	steps := n
	if n < 0 {
		steps = -n
	}
	for i := int64(0); i < steps; i++ {
		var err error
		if out, err = r.k.canon(out.Mul(a)); err != nil {
			return nil, err
		}
	}
	if n < 0 {
		return r.quotient(rationalOne, out)
	}
	return out, nil
}

const formalPrefix = "formalgen_"

func (r *formalRing) fresh() (string, *RationalFunc) {
	v := fmt.Sprintf("%s%d", formalPrefix, len(r.D.VarDeriv))
	return v, NewRationalFunc(NewPolyVar(v), polyOne)
}

// sqrt returns the principal root of u: the generator of an equal radicand, or a new one. sqrt(cos(u)^2) is
// not cos(u): it becomes a second root of the same radicand, which squareRootsFormField refuses.
func (r *formalRing) sqrt(u *RationalFunc) (*RationalFunc, error) {
	u, err := r.k.canon(u)
	if err != nil {
		return nil, err
	}
	if u.IsZero() || len(r.roots) >= formalCertificateMaxRoots {
		return nil, errFormalCertificateScope
	}
	for _, s := range r.roots {
		if !s.cosine && s.radicand.Sub(u).Simplify().IsZero() {
			return NewRationalFunc(NewPolyVar(s.v), polyOne), nil
		}
	}
	return r.adjoinRoot(u)
}

// adjoinRoot adds s with s^2 = u and Ds = (Du/(2u))*s.
func (r *formalRing) adjoinRoot(u *RationalFunc) (*RationalFunc, error) {
	du, err := r.k.canon(r.D.DerivRationalFunc(u))
	if err != nil {
		return nil, err
	}
	factor, err := r.quotient(du, u.Mul(NewRationalFuncFromInt(2)))
	if err != nil {
		return nil, err
	}
	v, s := r.fresh()
	m := NewPolyOverFieldMonomial(v, NewRationalOne(), 2).Sub(NewPolyOverFieldConst(u))
	r.k = &algebraicFieldArith{relations: append(append([]towerRelation{}, r.k.relations...), towerRelation{v, m})}
	r.roots = append(r.roots, formalRoot{v: v, radicand: u})
	r.D.VarDeriv[v] = factor.Mul(s).Simplify()
	return s, nil
}

func (r *formalRing) call(name string, u *RationalFunc) (*RationalFunc, error) {
	switch name {
	case "sqrt":
		return r.sqrt(u)
	case "exp":
		return r.exp(u)
	case "log", "ln":
		return r.adjoin(formalLog, u)
	case "arctan", "atan":
		return r.adjoin(formalArctan, u)
	case "tan":
		if !r.useSin {
			return r.adjoin(formalTan, u)
		}
		s, c, err := r.sinCos(u)
		if err != nil {
			return nil, err
		}
		return r.quotient(s, c)
	case "sin", "cos":
		s, c, err := r.sinCos(u)
		if name == "cos" {
			return c, err
		}
		return s, err
	}
	return nil, errFormalCertificateScope
}

// exp writes exp(u) as an integer power of a generator exp(w/expScale), w an argument met before.
func (r *formalRing) exp(u *RationalFunc) (*RationalFunc, error) {
	u, err := r.k.canon(u)
	if err != nil {
		return nil, err
	}
	if u.IsZero() {
		return rationalOne, nil
	}
	scale := NewRationalFuncFromInt(int(r.expScale))
	for _, c := range r.calls {
		if c.kind != formalExp {
			continue
		}
		ratio, err := r.quotient(u, c.arg)
		if err != nil {
			return nil, err
		}
		if q, ok := rationalFuncAsRat(ratio); ok {
			if !q.IsInt() {
				return nil, errFormalExpScale{r.expScale * q.Denom().Int64()}
			}
			if !q.Num().IsInt64() {
				return nil, errFormalCertificateScope
			}
			return r.power(c.value, q.Num().Int64())
		}
	}
	g, err := r.adjoin(formalExp, u.Div(scale))
	if err != nil {
		return nil, err
	}
	return r.power(g, r.expScale)
}

func (r *formalRing) sinCos(u *RationalFunc) (s, c *RationalFunc, err error) {
	if s, err = r.adjoin(formalSinCos, u); err != nil {
		return nil, nil, err
	}
	for _, call := range r.calls {
		if call.value == s {
			return s, call.cos, nil
		}
	}
	return nil, nil, errFormalCertificateScope
}

// adjoin returns the generator of kind at the argument u, a new one when no equal argument was met.
func (r *formalRing) adjoin(kind formalKind, u *RationalFunc) (*RationalFunc, error) {
	u, err := r.k.canon(u)
	if err != nil {
		return nil, err
	}
	for _, c := range r.calls {
		if c.kind == kind && c.arg.Sub(u).Simplify().IsZero() {
			return c.value, nil
		}
	}
	if len(r.calls) >= formalCertificateMaxGenerators {
		return nil, errFormalCertificateScope
	}
	du, err := r.k.canon(r.D.DerivRationalFunc(u))
	if err != nil {
		return nil, err
	}
	if du.IsZero() {
		return nil, errFormalCertificateScope // a constant value: independence is not decidable here
	}
	pair := du
	switch kind {
	case formalLog:
		pair, err = r.quotient(du, u)
	case formalArctan:
		pair, err = r.quotient(du, rationalOne.Add(u.Mul(u)))
	}
	if err != nil {
		return nil, err
	}
	v, g := r.fresh()
	call := formalCall{kind: kind, arg: u, value: g, pair: pair}
	switch kind {
	case formalExp:
		r.D.VarDeriv[v] = pair.Mul(g).Simplify()
	case formalTan:
		r.D.VarDeriv[v] = pair.Mul(rationalOne.Add(g.Mul(g))).Simplify()
	case formalLog, formalArctan:
		r.D.VarDeriv[v] = pair
	case formalSinCos:
		// c^2 = 1 - s^2 with Ds = u'*c and Dc = -u'*s.
		r.D.VarDeriv[v] = rationalZero
		c, err := r.adjoinRoot(rationalOne.Sub(g.Mul(g)).Simplify())
		if err != nil {
			return nil, err
		}
		r.roots[len(r.roots)-1].cosine = true
		r.D.VarDeriv[v] = pair.Mul(c).Simplify()
		r.D.VarDeriv[c.Num.Var] = pair.Mul(g).Neg().Simplify()
		call.cos = c
	}
	r.calls = append(r.calls, call)
	return g, nil
}

// squareRootsFormField proves that the relations generate a field over Q(x, generators), and one
// without sqrt(-1) when a trigonometric pair needs i to be new.
func (r *formalRing) squareRootsFormField() bool {
	isRoot := map[string]bool{}
	for _, s := range r.roots {
		isRoot[s.v] = true
	}
	var base []*RationalFunc
	baseVars := map[string]*RationalFunc{}
	var nested []*RationalFunc
	for _, s := range r.roots {
		if len(rootsIn(s.radicand, isRoot)) == 0 {
			base = append(base, s.radicand)
			baseVars[s.v] = s.radicand
		} else {
			nested = append(nested, s.radicand)
		}
	}
	kummer := base
	for _, c := range r.calls {
		if c.imaginary() {
			if len(nested) > 0 {
				return false
			}
			kummer = append(append([]*RationalFunc{}, base...), NewRationalFuncFromInt(-1))
			break
		}
	}
	if independent, decided := (&squareClassSolver{gens: kummer}).independent(); !decided || !independent {
		return false
	}
	switch len(nested) {
	case 0:
		return true
	case 1:
	default:
		return false
	}
	// b = p + q*s with s^2 = u: if b is a square in K(roots), N(b) = p^2 - u*q^2 is one in the field
	// without s.
	names := rootsIn(nested[0], isRoot)
	if len(names) != 1 || baseVars[names[0]] == nil {
		return false
	}
	u := baseVars[names[0]]
	b, err := (&algebraicFieldArith{}).reduceNumerator(nested[0].Num, towerRelation{names[0],
		NewPolyOverFieldMonomial(names[0], NewRationalOne(), 2).Sub(NewPolyOverFieldConst(u))})
	if err != nil || polyMVDependsOnVar(nested[0].Den, names[0]) {
		return false
	}
	p, q := getCoeffAtDegree(b, 0), getCoeffAtDegree(b, 1)
	den := NewRationalFunc(nested[0].Den, polyOne)
	norm := p.Mul(p).Sub(u.Mul(q).Mul(q)).Div(den.Mul(den)).Simplify()
	var others []*RationalFunc
	for v, radicand := range baseVars {
		if v != names[0] {
			others = append(others, radicand)
		}
	}
	_, _, found, decided := (&squareClassSolver{gens: others}).express(norm)
	return decided && !found
}

func rootsIn(u *RationalFunc, isRoot map[string]bool) []string {
	var out []string
	for _, v := range rdeSortedVariables(u) {
		if isRoot[v] {
			out = append(out, v)
		}
	}
	return out
}

// independentPairs reports whether the derivatives Dv_i are linearly independent over Q, the real
// kinds and the trigonometric ones separately: a + i*b = 0 with a, b in a field without i gives
// a = b = 0.
func (r *formalRing) independentPairs() bool {
	var real, imaginary []*RationalFunc
	for _, c := range r.calls {
		if c.imaginary() {
			imaginary = append(imaginary, c.pair)
		} else {
			real = append(real, c.pair)
		}
	}
	return independentOverQ(real) && independentOverQ(imaginary)
}

// independentOverQ compares coefficient vectors over a common denominator. The elements are in
// canonical form, so a combination is zero in the ring exactly when it is zero coefficientwise.
func independentOverQ(elements []*RationalFunc) bool {
	if len(elements) == 0 {
		return true
	}
	common := polyOne
	for _, e := range elements {
		common = common.Mul(e.Den)
	}
	index := map[string]int{}
	vectors := make([]map[int]*big.Rat, len(elements))
	for i, e := range elements {
		numerator := NewRationalFunc(e.Num.Mul(common), e.Den).Simplify()
		if !numerator.Den.IsConstant() {
			return false
		}
		scale := numerator.Den.Const
		if scale == nil || scale.Sign() == 0 {
			return false
		}
		vectors[i] = map[int]*big.Rat{}
		collectMonomials(numerator.Num, map[string]int{}, func(monomial string, c *big.Rat) {
			j, seen := index[monomial]
			if !seen {
				j = len(index)
				index[monomial] = j
			}
			vectors[i][j] = new(big.Rat).Quo(c, scale)
		})
	}
	rows := make([][]*big.Rat, len(elements))
	for i := range rows {
		rows[i] = make([]*big.Rat, len(index))
		for j := range rows[i] {
			rows[i][j] = new(big.Rat)
			if c := vectors[i][j]; c != nil {
				rows[i][j] = c
			}
		}
	}
	return ratMatrixRank(rows, len(index)) == len(elements)
}

// collectMonomials calls emit once for every monomial of p with its rational coefficient.
func collectMonomials(p *PolyMV, exponents map[string]int, emit func(string, *big.Rat)) {
	if p == nil || p.IsZero() {
		return
	}
	if p.Var == "" {
		c := p.Const
		if c == nil {
			c = big.NewRat(1, 1)
		}
		emit(fmt.Sprint(exponents), c) // fmt prints maps in key order
		return
	}
	for t := p.Head; t != nil; t = t.Next {
		next := map[string]int{}
		for v, n := range exponents {
			next[v] = n
		}
		if t.Exp != 0 {
			next[p.Var] = t.Exp
		}
		collectMonomials(t.Coeff, next, emit)
	}
}
