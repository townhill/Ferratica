package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strconv"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// Decision of ∫ f*exp(w) for w a Laurent polynomial in one exponential (gap 30: exp(sin(x))).
//
// exp_of_exp_rde.go proves the case w = h*θ^d, one power of θ, with a coefficient free of θ. Here
// w may have any finite number of powers of θ, of both signs, and the coefficient of exp(w) may
// be any Laurent polynomial in θ. sin, cos, sinh, cosh (and tan, sec, ... where they end up in a
// place that admits a denominator) are read as rational functions of exp(i*g) or exp(g).
//
// The class. K = Q(c_1, ..., c_s) with the parameters c_j indeterminates, C = K(i), k0 = C(x).
// θ = exp(u), u ∈ k0 nonconstant; every inner exponential is exp(n_j*u), n_j ∈ Z, so it IS θ^n_j
// (no branch enters). Every outer exponential is exp(E), E ∈ k0[θ, 1/θ]. The integrand is a sum
// of c_E*exp(E) with c_E ∈ k0(θ); products and integer powers of outer exponentials add their
// exponents. For the exponents E that involve θ there must be one η with E = m*η + n*u, m, n ∈ Z,
// so that exp(E) = t^m*θ^n, t = exp(η); an exponent free of θ must be n*u. Then the integrand is
// p = Σ a_m t^m with a_m ∈ k = k0(θ). Everything is decided exactly in canonical form; anything
// else (a second, incommensurable exponential, a radical, an unknown call) is declined.
//
// The constants. C contains i although the integrand may be real. That is harmless: an elementary
// integral over the real field is one over the field with i adjoined, so "none over C(x)(θ,t)"
// implies "none" for the integrand as written; and the theorems below hold for any field of
// constants of characteristic 0 (Thm 5.9.1 allows the constants of the logarithms in C-bar).
//
//  1. θ is a monomial. For w0 ∈ k0*, Dw0/w0 has at each of its poles a nonzero integer residue, while the
//     derivative of an element of k0 has residue 0 everywhere. So Dw0/w0 = Dg with g ∈ k0 forces both
//     sides to be 0 (*). With g = n*u this is impossible for n ≠ 0, so by Bronstein Thm 5.1.2 (p.130) θ is a
//     hyperexponential monomial over k0, Const(k0(θ)) = C and S^irr = {θ}.
//  2. t is a monomial. η = Σ h_d θ^d with some h_d ≠ 0, d ≠ 0; Dη = Σ (h_d' + d*u'*h_d) θ^d, and
//     h_d' + d*u'*h_d ≠ 0 for d ≠ 0 by (*). For w = w0*θ^e*∏ p_j^(m_j) ∈ k*, p_j monic, normal and irreducible,
//     Dw/w is an element of k0 plus Σ m_j*r_j/p_j with 0 ≠ r_j, deg r_j < deg p_j. n*Dη is a Laurent
//     polynomial, so equality forces every m_j = 0, hence Dw/w ∈ k0, but n*Dη ∉ k0 for n ≠ 0. So Dη
//     is not a logarithmic derivative of a k-radical, t is a monomial over k and Const(k(t)) = C
//     (Thm 5.1.2 again).
//  3. By Thm 5.9.1 and its proof (pp.160-161, eqs. 5.16-5.17), if ∫p is elementary over k(t) then
//     Dv + m*Dη*v = a_m has a solution v ∈ k for EVERY m ≠ 0; nothing is asked of a_0. One m
//     without a solution proves that ∫p is not elementary.
//  4. Let a_m be a Laurent polynomial in θ, a_m ≠ 0. m*Dη has no pole at a normal irreducible q, so
//     it is weakly normalized (Def. 6.1.1, p.181), and by Lemma 6.1.1 (p.182) ν_q(v) < 0 would
//     give ν_q(a_m) = ν_q(v) - 1 < 0. So v = Σ_{j=r..R} v_j θ^j, v_r, v_R ≠ 0. With b_d the
//     coefficients of m*Dη the equation reads, power by power,
//
//     v_l' + l*u'*v_l + Σ_d b_d*v_(l-d) = α_l,   a_m = Σ α_l θ^l.
//
//     Let P be the largest d with b_d ≠ 0 and Q the smallest. By symmetry (θ -> 1/θ) take P > 0.
//     - The top power of the left side is θ^(R+P) with coefficient b_P*v_R ≠ 0, so R = top(a_m) - P.
//     - If Q < 0, the bottom power is θ^(r+Q), likewise nonzero, so r = bottom(a_m) - Q.
//     - If Q ≥ 0, the bottom power θ^r has coefficient v_r' + (r*u' + b_0)*v_r. Either r ≥
//     bottom(a_m), or it is 0; then Dv_r/v_r = -D(r*u + m*h_0), so by (*) r*u' + b_0 = 0. This
//     fixes at most one integer r*, and r ≥ min(bottom(a_m), r*).
//     The exceptional r* is real: h_0 = u gives exp(exp(x)+x) = D(exp(exp(x))), v = θ^(-1). (For
//     h_0 = 0 it is r* = 0; for h_0 = x^2, u = x there is none.)
//     When -b_0/u' is a constant that depends on the parameters the equation is declined: r* exists for
//     infinitely many of their values (exp(exp(x)+a*x), a = 1, 2, ...).
//     - The equations of θ^(R+P), θ^(R+P-1), ..., θ^(r_min+P) give v_R, ..., v_(r_min) one after the
//     other by a division by b_P. The remaining equations are then checked. They hold or there
//     is no solution: v was forced at every step.
//
// So the equation is decided both ways. If each one is solvable the answer is Σ v_m*t^m + ∫a_0.
// A coefficient a_m with a denominator in θ other than a power of θ is not decided here.
//
// Parameters are indeterminates, so a verdict is the generic one, as in exp_of_exp_rde.go.
//
// Only an elementary answer, checked, is given earlier (laurentExponentRDEPreCoreOutcome).
// The verdict runs AFTER every route has failed: exp(exp(a*x)) has an Ei answer, worth more than the
// verdict.

const (
	laurentExponentRDEMethod = "laurent-exponent-hyperexponential-rde"
	// Caps on the work. Beyond them the input is declined, never decided.
	laurentExponentMaxTerms = 200
	laurentExponentMaxSpan  = 200
)

// lxeUnit is the arithmetic of F(i), F = K(x) or K(x, θ), as pairs: q.a = i^2 = -1. F is formally
// real, so -1 is not a square in it and the norm of a nonzero element is nonzero.
var lxeUnit = ksArith{a: NewRationalConst(big.NewRat(-1, 1))}

func lxeInt(n int) ksElem { return ksReal(NewRationalConst(big.NewRat(int64(n), 1))) }

func lxeSimplify(e ksElem) ksElem { return ksElem{e.u.Simplify(), e.v.Simplify()} }

func lxeMul(a, b ksElem) ksElem { return lxeSimplify(lxeUnit.mul(a, b)) }
func lxeAdd(a, b ksElem) ksElem { return lxeSimplify(lxeUnit.add(a, b)) }
func lxeSub(a, b ksElem) ksElem { return lxeSimplify(lxeUnit.sub(a, b)) }

var lxeImaginaryUnit = ksElem{rationalZero, rationalOne}

// lxeRational returns the rational number e is equal to.
func lxeRational(e ksElem) (*big.Rat, bool) {
	if !e.v.IsZero() {
		return nil, false
	}
	return rationalFuncAsRat(e.u.Simplify())
}

// lxeLaurent is a Laurent polynomial in θ over k0: exponent -> nonzero coefficient.
type lxeLaurent map[int]ksElem

func (p lxeLaurent) exponents() []int {
	out := make([]int, 0, len(p))
	for d := range p {
		out = append(out, d)
	}
	sort.Ints(out)
	return out
}

func (p lxeLaurent) at(d int) ksElem {
	if c, ok := p[d]; ok {
		return c
	}
	return ksZero()
}

func (p lxeLaurent) addTerm(d int, c ksElem) {
	if s := lxeAdd(p.at(d), c); s.isZero() {
		delete(p, d)
	} else {
		p[d] = s
	}
}

// plus returns p + c*q.
func (p lxeLaurent) plus(c ksElem, q lxeLaurent) lxeLaurent {
	out := lxeLaurent{}
	for d, a := range p {
		out[d] = a
	}
	for d, b := range q {
		out.addTerm(d, lxeMul(c, b))
	}
	return out
}

func (p lxeLaurent) scaled(c ksElem) lxeLaurent { return lxeLaurent{}.plus(c, p) }

// reflected is p(1/θ).
func (p lxeLaurent) reflected() lxeLaurent {
	out := lxeLaurent{}
	for d, c := range p {
		out[-d] = c
	}
	return out
}

func (p lxeLaurent) hasTheta() bool {
	for d := range p {
		if d != 0 {
			return true
		}
	}
	return false
}

// lxeTerm is coeff*exp(exponent), coeff ∈ C(x)(θ).
type lxeTerm struct {
	exponent lxeLaurent
	coeff    ksElem
}

// lxeSum is a sum of terms with distinct exponents and nonzero coefficients.
type lxeSum []lxeTerm

// lxeReader reads an integrand. A false return is a decline and claims nothing.
type lxeReader struct {
	variable  string
	constants map[string]bool
	theta     string
	d         *DiffOperator
	// u is set by findTheta; until then no exponential can be read.
	u     ksElem
	ready bool
}

func (r *lxeReader) derive(e ksElem) ksElem {
	return lxeSimplify(ksElem{r.d.DerivRationalFunc(e.u), r.d.DerivRationalFunc(e.v)})
}

func (r *lxeReader) sumOf(terms ...lxeTerm) (lxeSum, bool) {
	var out lxeSum
next:
	for _, t := range terms {
		for i := range out {
			if len(out[i].exponent.plus(lxeInt(-1), t.exponent)) == 0 {
				out[i].coeff = lxeAdd(out[i].coeff, t.coeff)
				continue next
			}
		}
		out = append(out, t)
		if len(out) > laurentExponentMaxTerms {
			return nil, false
		}
	}
	kept := out[:0]
	for _, t := range out {
		if !t.coeff.isZero() {
			kept = append(kept, t)
		}
	}
	return kept, true
}

func lxeConstantSum(c ksElem) lxeSum {
	if c.isZero() {
		return nil
	}
	return lxeSum{{lxeLaurent{}, c}}
}

func (r *lxeReader) add(a, b lxeSum) (lxeSum, bool) {
	return r.sumOf(append(append([]lxeTerm{}, a...), b...)...)
}

func (r *lxeReader) mul(a, b lxeSum) (lxeSum, bool) {
	if len(a)*len(b) > laurentExponentMaxTerms {
		return nil, false
	}
	var terms []lxeTerm
	for _, s := range a {
		for _, t := range b {
			terms = append(terms, lxeTerm{s.exponent.plus(lxeInt(1), t.exponent), lxeMul(s.coeff, t.coeff)})
		}
	}
	return r.sumOf(terms...)
}

// scale multiplies by a constant or a function free of outer exponentials.
func (r *lxeReader) scale(a lxeSum, c ksElem) lxeSum {
	var out lxeSum
	if c.isZero() {
		return out
	}
	for _, t := range a {
		out = append(out, lxeTerm{t.exponent, lxeMul(t.coeff, c)})
	}
	return out
}

// inv inverts a single term. A sum of several outer exponentials is declined: its formal value can
// be nonzero where the function is 0 (exp(E1) - exp(E2)*θ with E1 = E2 + u).
func (r *lxeReader) inv(a lxeSum) (lxeSum, bool) {
	if len(a) != 1 {
		return nil, false
	}
	c, err := lxeUnit.inv(a[0].coeff)
	if err != nil {
		return nil, false
	}
	return lxeSum{{a[0].exponent.scaled(lxeInt(-1)), lxeSimplify(c)}}, true
}

func (r *lxeReader) quotient(a, b lxeSum) (lxeSum, bool) {
	inverse, ok := r.inv(b)
	if !ok {
		return nil, false
	}
	return r.mul(a, inverse)
}

func (r *lxeReader) pow(a lxeSum, n int) (lxeSum, bool) {
	out, ok := lxeConstantSum(lxeInt(1)), true
	for k := 0; k < absInt(n) && ok; k++ {
		out, ok = r.mul(out, a)
	}
	if ok && n < 0 {
		return r.inv(out)
	}
	return out, ok
}

// laurent writes a value free of outer exponentials as a Laurent polynomial in θ. A formula in i is one
// iff both components are (each is a combination of the formula and its image under i -> -i).
func (r *lxeReader) laurent(c ksElem) (lxeLaurent, bool) {
	out := lxeLaurent{}
	for k, part := range []*RationalFunc{c.u.Simplify(), c.v.Simplify()} {
		if part.IsZero() {
			continue
		}
		coeffs, ok := laurentCoefficientsInIndeterminate(part, r.theta)
		if !ok {
			return nil, false
		}
		for d, a := range coeffs {
			if k == 0 {
				out.addTerm(d, ksReal(a))
			} else {
				out.addTerm(d, ksElem{rationalZero, a})
			}
		}
	}
	return out, true
}

func (r *lxeReader) thetaPower(n int) (ksElem, bool) {
	p, ok := integerPowerRF(NewRationalFunc(NewPolyVar(r.theta), newPolyOneDetached()), n)
	if !ok {
		return ksElem{}, false
	}
	return ksReal(p), true
}

// integerMultipleOfU returns n with w = n*u.
func (r *lxeReader) integerMultipleOfU(w ksElem) (int, bool) {
	if w.isZero() {
		return 0, true
	}
	q, err := lxeUnit.div(w, r.u)
	if err != nil {
		return 0, false
	}
	n, ok := lxeRational(lxeSimplify(q))
	if !ok || !n.IsInt() || !n.Num().IsInt64() || absInt64(n.Num().Int64()) > powerTowerRDEMaxIntPower {
		return 0, false
	}
	return int(n.Num().Int64()), true
}

// exponential is exp(e). An exponent free of θ must be n*u.
func (r *lxeReader) exponential(e lxeSum) (lxeSum, bool) {
	if !r.ready || len(e) > 1 || len(e) == 1 && len(e[0].exponent) != 0 {
		return nil, false
	}
	if len(e) == 0 {
		return lxeConstantSum(lxeInt(1)), true
	}
	w, ok := r.laurent(e[0].coeff)
	if !ok {
		return nil, false
	}
	if w.hasTheta() {
		return lxeSum{{w, lxeInt(1)}}, true
	}
	n, ok := r.integerMultipleOfU(w.at(0))
	if !ok {
		return nil, false
	}
	power, ok := r.thetaPower(n)
	if !ok {
		return nil, false
	}
	return lxeConstantSum(power), true
}

// lxeCall names the functions read through an exponential: exp(g), or exp(i*g) for the circular ones,
// which then have the kind of their hyperbolic counterpart.
var lxeCall = map[string]struct {
	circular bool
	kind     string
}{
	"exp": {false, "exp"},
	"sin": {true, "sin"}, "cos": {true, "cos"}, "tan": {true, "tan"},
	"cot": {true, "cot"}, "sec": {true, "sec"}, "csc": {true, "csc"},
	"sinh": {false, "sin"}, "cosh": {false, "cos"}, "tanh": {false, "tan"},
	"coth": {false, "cot"}, "sech": {false, "sec"}, "csch": {false, "csc"},
}

// exponentialForm returns g and the reading of a node that is a function of exp(g) or exp(i*g).
func (r *lxeReader) exponentialForm(e ast.Expr) (arg ast.Expr, circular bool, kind string, ok bool) {
	if g, isExp := exponentialCallArgument(e, r.constants); isExp {
		return g, false, "exp", true
	}
	call, isCall := e.(*ast.CallExpr)
	if !isCall || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, false, "", false
	}
	f, known := lxeCall[call.Callee.Name]
	return call.Args[0], f.circular, f.kind, known
}

// call evaluates a function of E = exp(g) (E = exp(i*g) for the circular ones).
func (r *lxeReader) call(arg ast.Expr, circular bool, kind string) (lxeSum, bool) {
	g, ok := r.read(arg)
	if !ok {
		return nil, false
	}
	if circular {
		g = r.scale(g, lxeImaginaryUnit)
	}
	E, ok := r.exponential(g)
	if !ok || kind == "exp" {
		return E, ok
	}
	F, ok := r.inv(E)
	if !ok {
		return nil, false
	}
	// sinh = (E-F)/2, cosh = (E+F)/2; sin = (E-F)/(2i), cos = (E+F)/2.
	minus, ok1 := r.add(E, r.scale(F, lxeInt(-1)))
	plus, ok2 := r.add(E, F)
	if !ok1 || !ok2 {
		return nil, false
	}
	half := ksReal(NewRationalConst(big.NewRat(1, 2)))
	sine, cosine := r.scale(minus, half), r.scale(plus, half)
	if circular {
		sine = r.scale(sine, lxeUnit.neg(lxeImaginaryUnit))
	}
	one := lxeConstantSum(lxeInt(1))
	switch kind {
	case "sin":
		return sine, true
	case "cos":
		return cosine, true
	case "tan":
		return r.quotient(sine, cosine)
	case "cot":
		return r.quotient(cosine, sine)
	case "sec":
		return r.quotient(one, cosine)
	case "csc":
		return r.quotient(one, sine)
	}
	return nil, false
}

func (r *lxeReader) read(e ast.Expr) (lxeSum, bool) {
	if arg, circular, kind, ok := r.exponentialForm(e); ok {
		return r.call(arg, circular, kind)
	}
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return nil, false
		}
		return lxeConstantSum(ksReal(NewRationalConst(n.Value))), true
	case *ast.Symbol:
		if n == nil {
			return nil, false
		}
		name := strings.TrimSpace(n.Name)
		switch {
		case name != "" && (name == r.variable || r.constants[name]):
			return lxeConstantSum(ksReal(NewRationalFunc(NewPolyVar(name), newPolyOneDetached()))), true
		case name == "i" || name == "I":
			return lxeConstantSum(lxeImaginaryUnit), true
		}
	case *ast.UnaryExpr:
		if n == nil {
			return nil, false
		}
		inner, ok := r.read(n.Expr)
		if ok && n.Op == ast.UnaryMinus {
			return r.scale(inner, lxeInt(-1)), true
		}
		return inner, ok && n.Op == ast.UnaryPlus
	case *ast.BinaryExpr:
		if n == nil {
			return nil, false
		}
		left, ok := r.read(n.Left)
		if !ok {
			return nil, false
		}
		if n.Op == ast.BinaryPow {
			k, isLiteral := extractSimpleRationalLiteral(n.Right)
			if !isLiteral || k == nil || !k.IsInt() || !k.Num().IsInt64() || absInt64(k.Num().Int64()) > powerTowerRDEMaxIntPower {
				return nil, false
			}
			return r.pow(left, int(k.Num().Int64()))
		}
		right, ok := r.read(n.Right)
		if !ok {
			return nil, false
		}
		switch n.Op {
		case ast.BinaryAdd:
			return r.add(left, right)
		case ast.BinarySub:
			return r.add(left, r.scale(right, lxeInt(-1)))
		case ast.BinaryMul:
			return r.mul(left, right)
		case ast.BinaryDiv:
			return r.quotient(left, right)
		}
	}
	return nil, false
}

// findTheta reads the innermost exponentials, those whose argument g is a formula of K(i)(x), and sets
// u with every g (i*g for a circular function) in Z*u. It is false when there is no exponential of an
// exponential (nothing to decide here) or when an argument is constant or not read.
func (r *lxeReader) findTheta(e ast.Expr) bool {
	var args []ksElem
	nested := false
	var walk func(e ast.Expr) (hasExponential, ok bool)
	walk = func(e ast.Expr) (bool, bool) {
		if arg, circular, _, isForm := r.exponentialForm(e); isForm {
			inner, ok := walk(arg)
			if !ok {
				return false, false
			}
			if inner {
				nested = true
				return true, true
			}
			g, ok := r.read(arg)
			if !ok || len(g) > 1 {
				return false, false
			}
			if len(g) == 0 {
				return false, true // exp(0) is a number
			}
			w := g[0].coeff
			if r.derive(w).isZero() {
				return false, false // exp(2), sin(a): a constant about which nothing is decided
			}
			if circular {
				w = lxeMul(w, lxeImaginaryUnit)
			}
			args = append(args, w)
			return true, true
		}
		switch n := e.(type) {
		case *ast.UnaryExpr:
			if n != nil {
				return walk(n.Expr)
			}
		case *ast.BinaryExpr:
			if n != nil {
				a, ok1 := walk(n.Left)
				if !ok1 {
					return false, false
				}
				b, ok2 := walk(n.Right)
				return a || b, ok2
			}
		case *ast.Symbol, *ast.NumberLiteral:
			return false, true
		}
		return false, false
	}
	if _, ok := walk(e); !ok || !nested || len(args) == 0 {
		return false
	}
	// u = args[0]/L, L the common denominator of the ratios.
	lcm := big.NewInt(1)
	for _, w := range args {
		q, err := lxeUnit.div(w, args[0])
		if err != nil {
			return false
		}
		ratio, ok := lxeRational(lxeSimplify(q))
		if !ok {
			return false
		}
		lxeLCM(lcm, ratio.Denom())
	}
	r.u = lxeMul(args[0], ksReal(NewRationalConst(new(big.Rat).SetFrac(big.NewInt(1), lcm))))
	r.ready = true
	return true
}

// lxeLCM sets acc to lcm(acc, d).
func lxeLCM(acc, d *big.Int) {
	g := new(big.Int).GCD(nil, nil, acc, d)
	acc.Mul(acc, new(big.Int).Quo(d, g))
}

// lxeEquation is Dv + m*Dη*v = a for one m ≠ 0, with its decision.
type lxeEquation struct {
	m        int
	a        lxeLaurent
	solution lxeLaurent // nil when there is none
	why      string     // why there is none
}

// solve decides Dv + (m*Dη)*v = a in k0(θ), a ≠ 0 (step 4 of the file comment). ok=false is a
// decline (a cap), never a verdict.
func (r *lxeReader) solve(eta lxeLaurent, m int, a lxeLaurent) (eq lxeEquation, ok bool) {
	eq = lxeEquation{m: m, a: a}
	b := lxeLaurent{} // m*Dη
	du := r.derive(r.u)
	for d, h := range eta {
		b.addTerm(d, lxeMul(lxeInt(m), lxeAdd(r.derive(h), lxeMul(lxeMul(lxeInt(d), du), h))))
	}
	if !b.hasTheta() || len(a) == 0 {
		return eq, false // excluded by step 2 and by the caller
	}
	theta := "theta"
	bExps := b.exponents()
	reflect := bExps[len(bExps)-1] <= 0
	if reflect {
		b, a, du, theta = b.reflected(), a.reflected(), lxeUnit.neg(du), "1/theta"
		bExps = b.exponents()
	}
	P, Q := bExps[len(bExps)-1], bExps[0]
	aExps := a.exponents()
	top, bottom := aExps[len(aExps)-1], aExps[0]
	R := top - P
	rMin := bottom
	if Q < 0 {
		rMin = bottom - Q
		if R < rMin {
			eq.why = fmt.Sprintf("comparing the extreme powers, the highest power of v would be theta^(%d) and the lowest theta^(%d)", R, rMin)
			return eq, true
		}
	} else {
		// r*u' + b_0 = 0, r ∈ Z.
		quotient, err := lxeUnit.div(lxeUnit.neg(b.at(0)), du)
		if err != nil {
			return eq, false
		}
		exceptional := "no integer r has r*u'+b_0=0"
		quotient = lxeSimplify(quotient)
		if r.derive(quotient).isZero() && !(quotient.u.IsConstant() && quotient.v.IsConstant()) {
			// It depends on the parameters alone, so it is an integer for infinitely many of their values:
			// exp(exp(x)+a*x) is elementary for every a = 1, 2, 3, .... The generic verdict would mislead.
			return eq, false
		}
		if q, isRational := lxeRational(quotient); isRational && q.IsInt() {
			if !q.Num().IsInt64() || absInt64(q.Num().Int64()) > 1<<30 {
				return eq, false
			}
			r0 := int(q.Num().Int64())
			exceptional = fmt.Sprintf("that holds only for r=%d", r0)
			rMin = minInt(rMin, r0)
		}
		if R < rMin {
			eq.why = fmt.Sprintf("comparing the extreme powers of %s, the highest power of v would be %d; its lowest power r is at least %d, "+
				"since below the lowest power %d of the right side it needs v_r'+(r*u'+b_0)*v_r=0 with b_0 the coefficient of Dw free of theta, "+
				"a logarithmic derivative equal to the derivative of a rational function, hence r*u'+b_0=0, and %s",
				theta, R, rMin, bottom, exceptional)
			return eq, true
		}
	}
	if R-rMin > laurentExponentMaxSpan {
		return eq, false
	}
	lead, err := lxeUnit.inv(b.at(P))
	if err != nil {
		return eq, false
	}
	v := lxeLaurent{}
	// residual returns α_l minus the left side's coefficient of θ^l.
	residual := func(l int) ksElem {
		out := a.at(l)
		if vl := v.at(l); !vl.isZero() {
			out = lxeSub(out, lxeAdd(r.derive(vl), lxeMul(lxeMul(lxeInt(l), du), vl)))
		}
		for d, c := range b {
			if w := v.at(l - d); !w.isZero() {
				out = lxeSub(out, lxeMul(c, w))
			}
		}
		return out
	}
	for j := R; j >= rMin; j-- {
		v.addTerm(j, lxeMul(lead, residual(j+P)))
	}
	// Every power that either side can have.
	for l := top; l >= minInt(bottom, rMin+minInt(Q, 0)); l-- {
		if !residual(l).isZero() {
			eq.why = fmt.Sprintf("v can only have the powers %d..%d of %s, the equations of the powers %d..%d determine its coefficients "+
				"one after the other, and the equation of the power %d then fails", rMin, R, theta, rMin+P, R+P, l)
			return eq, true
		}
	}
	if reflect {
		v = v.reflected()
	}
	eq.solution = v
	return eq, true
}

// lxeDecision is what was decided about ∫p, p = Σ a_m t^m.
type lxeDecision struct {
	reader *lxeReader
	eta    lxeLaurent
	// refuted is an equation without a solution: then ∫p is proved non-elementary.
	refuted *lxeEquation
	// solved are the solutions for every m ≠ 0 when refuted is nil, and rest is a_0.
	solved []lxeEquation
	rest   ksElem
	params []string
}

// lxeConstants is the set of symbols read as indeterminate constants, nil to decline. A nested request
// is the image of a route, which may have named a special constant by a symbol: only its declared
// parameters are generic.
func lxeConstants(expr ast.Expr, variable string, opts *IntegrateOptions) map[string]bool {
	var params []string
	declared := opts != nil && len(opts.Params) > 0
	switch {
	case declared:
		params = opts.Params
	case opts == nil || !opts.nestedWork:
		params = extractSymbolicParams(expr, variable)
	}
	constants := decidedVerdictConstantSymbols(params, variable)
	if !declared {
		delete(constants, "e") // Euler's number: e^g is read, a bare e is not
	}
	symbols := map[string]bool{}
	collectFreeSymbols(expr, symbols)
	for name := range symbols {
		if name == variable {
			continue
		}
		switch strings.ToLower(name) {
		case "inf", "infinity", "oo", "nan", "undefined", "true", "false":
			return nil
		case "pi":
			// pi is transcendental over Q, hence an indeterminate beside generic parameters. Another
			// spelling could be a second name for it, and nothing is known about pi beside e.
			if name != "pi" || constants["e"] {
				return nil
			}
			constants[name] = true
		}
	}
	return constants
}

// decideLaurentExponent decides the integrals of the class in the file comment. ok=false claims nothing.
func decideLaurentExponent(expr ast.Expr, variable string, opts *IntegrateOptions) (decision *lxeDecision, ok bool) {
	if expr == nil || variable == "" || variable == "i" || variable == "I" || astNodeCount(expr) > powerTowerRDEMaxNodes {
		return nil, false
	}
	defer func() {
		// The rational arithmetic panics on a zero denominator; that is a decline.
		if recover() != nil {
			decision, ok = nil, false
		}
	}()
	constants := lxeConstants(expr, variable, opts)
	if constants == nil {
		return nil, false
	}
	r := &lxeReader{
		variable:  variable,
		constants: constants,
		theta:     freshIndeterminateNameAvoiding(expr, "zqtheta", map[string]bool{}),
		d:         &DiffOperator{VarDeriv: map[string]*RationalFunc{variable: rationalOne}, ConstantVars: constants},
	}
	if !r.findTheta(expr) || opts.integrationDeadlineExpired() {
		return nil, false
	}
	p, ok := r.read(expr)
	if !ok || opts.integrationDeadlineExpired() {
		return nil, false
	}
	eta, groups, ok := r.group(p)
	if !ok {
		return nil, false
	}
	decision = &lxeDecision{reader: r, eta: eta, rest: groups[0], params: constantSymbolsOccurring(expr, constants)}
	var powers []int
	for m, a := range groups {
		if m != 0 && !a.isZero() {
			powers = append(powers, m)
		}
	}
	// The verdict quotes the equation of the smallest |m|.
	sort.Slice(powers, func(i, j int) bool {
		a, b := absInt(powers[i]), absInt(powers[j])
		return a < b || a == b && powers[i] > powers[j]
	})
	undecided := len(powers) == 0
	for _, m := range powers {
		if opts.integrationDeadlineExpired() {
			return nil, false
		}
		a, isLaurent := r.laurent(groups[m])
		if !isLaurent {
			undecided = true
			continue
		}
		eq, ok := r.solve(eta, m, a)
		switch {
		case !ok:
			undecided = true
		case eq.solution == nil:
			decision.refuted = &eq
			return decision, true
		default:
			decision.solved = append(decision.solved, eq)
		}
	}
	return decision, !undecided
}

// group finds η and writes p = Σ a_m t^m, t = exp(η). The result always has the entry a_0.
func (r *lxeReader) group(p lxeSum) (lxeLaurent, map[int]ksElem, bool) {
	put := func(groups map[int]ksElem, m, n int, c ksElem) bool {
		power, ok := r.thetaPower(n)
		if !ok {
			return false
		}
		old, seen := groups[m]
		if !seen {
			old = ksZero()
		}
		groups[m] = lxeAdd(old, lxeMul(c, power))
		return true
	}
	var outer lxeSum
	free := map[int]ksElem{0: ksZero()}
	for _, t := range p {
		if t.exponent.hasTheta() {
			outer = append(outer, t)
			continue
		}
		n, ok := r.integerMultipleOfU(t.exponent.at(0))
		if !ok || !put(free, 0, n, t.coeff) {
			return nil, nil, false
		}
	}
candidate:
	for _, base := range outer {
		groups := map[int]ksElem{0: free[0]}
		ratios := make([]*big.Rat, len(outer))
		lcm := big.NewInt(1)
		for j, t := range outer {
			q, ok := lxeThetaPartRatio(t.exponent, base.exponent)
			if !ok {
				return nil, nil, false // incommensurable whatever the base
			}
			ratios[j] = q
			lxeLCM(lcm, q.Denom())
		}
		eta := base.exponent.scaled(ksReal(NewRationalConst(new(big.Rat).SetFrac(big.NewInt(1), lcm))))
		for j, t := range outer {
			m := new(big.Rat).Mul(ratios[j], new(big.Rat).SetInt(lcm)).Num()
			if !m.IsInt64() || absInt64(m.Int64()) > powerTowerRDEMaxIntPower {
				return nil, nil, false
			}
			shift := t.exponent.plus(lxeInt(-int(m.Int64())), eta)
			n, ok := r.integerMultipleOfU(shift.at(0))
			if !ok || shift.hasTheta() {
				continue candidate
			}
			if !put(groups, int(m.Int64()), n, t.coeff) {
				return nil, nil, false
			}
		}
		return eta, groups, true
	}
	return nil, nil, false
}

// lxeThetaPartRatio returns the rational q with e = q*f up to an element of k0. Both involve θ.
func lxeThetaPartRatio(e, f lxeLaurent) (*big.Rat, bool) {
	var ratio *big.Rat
	for d := range f {
		if _, ok := e[d]; d != 0 && !ok {
			return nil, false
		}
	}
	for d, c := range e {
		if d == 0 {
			continue
		}
		g, ok := f[d]
		if !ok {
			return nil, false
		}
		q, err := lxeUnit.div(c, g)
		if err != nil {
			return nil, false
		}
		v, ok := lxeRational(lxeSimplify(q))
		if !ok || ratio != nil && ratio.Cmp(v) != 0 {
			return nil, false
		}
		ratio = v
	}
	return ratio, ratio != nil
}

// ---------------------------------------------------------------------------------------------
// Text
// ---------------------------------------------------------------------------------------------

// lxeText prints an element of k0 as one factor.
func lxeText(e ksElem) string {
	e = lxeSimplify(e)
	switch {
	case e.v.IsZero():
		return "(" + e.u.String() + ")"
	case e.u.IsZero():
		return "(" + e.v.String() + ")*i"
	}
	return "((" + e.u.String() + ") + (" + e.v.String() + ")*i)"
}

// lxePrinter writes a Laurent polynomial in θ = exp(u) in the functions of the integrand.
type lxePrinter struct {
	u    ksElem
	trig bool // sin and cos (u = i*g) or sinh and cosh (u = g) instead of exponentials
}

func (d *lxeDecision) printer(expr ast.Expr) lxePrinter {
	names := map[string]bool{}
	var walk func(e ast.Expr)
	walk = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.CallExpr:
			if n.Callee != nil {
				names[n.Callee.Name] = true
			}
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(expr)
	u := d.reader.u
	for name := range names {
		if f, ok := lxeCall[name]; ok && f.kind != "exp" && (f.circular && u.u.IsZero() || !f.circular && u.v.IsZero()) {
			return lxePrinter{u, true}
		}
	}
	return lxePrinter{u, false}
}

func (p lxePrinter) laurent(a lxeLaurent) string {
	var terms []string
	add := func(c ksElem, factor string) {
		if c = lxeSimplify(c); c.isZero() {
			return
		}
		if q, ok := lxeRational(c); ok && factor != "" && q.Cmp(big.NewRat(1, 1)) == 0 {
			terms = append(terms, factor)
		} else if factor == "" {
			terms = append(terms, lxeText(c))
		} else {
			terms = append(terms, lxeText(c)+"*"+factor)
		}
	}
	if !p.trig {
		exps := a.exponents()
		for k := len(exps) - 1; k >= 0; k-- {
			if d := exps[k]; d == 0 {
				add(a[d], "")
			} else {
				add(a[d], "exp("+lxeText(lxeMul(lxeInt(d), p.u))+")")
			}
		}
	} else {
		// c*θ^j + c'*θ^(-j) = (c+c')*cosh(j*u) + (c-c')*sinh(j*u), cosh(i*g) = cos(g), sinh(i*g) = i*sin(g).
		sine, cosine, angle, unit := "sinh", "cosh", p.u.u, lxeInt(1)
		if p.u.u.IsZero() {
			sine, cosine, angle, unit = "sin", "cos", p.u.v, lxeImaginaryUnit
		}
		seen := map[int]bool{}
		for d := range a {
			seen[absInt(d)] = true
		}
		orders := make([]int, 0, len(seen))
		for d := range seen {
			orders = append(orders, d)
		}
		sort.Sort(sort.Reverse(sort.IntSlice(orders)))
		for _, j := range orders {
			if j == 0 {
				add(a.at(0), "")
				continue
			}
			g := lxeText(lxeMul(lxeInt(j), ksReal(angle)))
			add(lxeUnit.mul(unit, lxeUnit.sub(a.at(j), a.at(-j))), sine+g)
			add(lxeUnit.add(a.at(j), a.at(-j)), cosine+g)
		}
	}
	if len(terms) == 0 {
		return "0"
	}
	return strings.Join(terms, " + ")
}

// lxeTidy prints a generated formula the way the engine prints its own.
func lxeTidy(text, variable string) string {
	parsed, errs := parser.Parse(text)
	if len(errs) > 0 || parsed == nil {
		return text
	}
	return formatExpr(simplifyOutputASTMode(parsed, variable, true))
}

// Reason is the certificate of a refuted decision.
func (d *lxeDecision) Reason() string {
	eq := d.refuted
	raw := lxePrinter{d.reader.u, false}
	field := "C(x), C=Q(i)"
	if len(d.params) > 0 {
		field = "C(x), C=Q(i," + strings.Join(d.params, ",") + ")"
	}
	m := strconv.Itoa(eq.m)
	text := "with theta=exp(u), u=" + lxeTidy(lxeText(d.reader.u), d.reader.variable) + ", and t=exp(w), w=" + lxeTidy(raw.laurent(d.eta), d.reader.variable) +
		", over " + field + ". sin, cos, sinh and cosh are Laurent polynomials in such a theta. The constants were extended by i, " +
		"which does not change the verdict: an elementary integral over the smaller field is one over the larger. n*u' (n!=0) is never " +
		"a logarithmic derivative in C(x) (its residues vanish), so theta is a hyperexponential monomial with S^irr={theta}; Dw is a " +
		"Laurent polynomial in theta that is not free of theta, so n*Dw is no logarithmic derivative in C(x)(theta) and t is a " +
		"monomial with no new constant (Bronstein Thm 5.1.2 p.130). The integrand is sum_m a_m*t^m with a_" + m + "=" +
		lxeTidy(raw.laurent(eq.a), d.reader.variable) + ", and by Thm 5.9.1 (eqs. 5.16-5.17, pp.160-161) its integral is elementary only if Dv+" + m +
		"*(Dw)*v=a_" + m + " has a solution v in C(x)(theta). Decided: no solution. v has no pole at a normal irreducible (Lemma 6.1.1 " +
		"p.182), so it is a Laurent polynomial in theta; " + eq.why
	if len(d.params) > 0 {
		text += ". The symbols are read as generic constants: at special values of them (a zero frequency or amplitude, for example) the integral can be elementary"
	}
	return text
}

// laurentExponentRDEOutcome is a post-failure step of integrateExprPipeline: when no route found an
// antiderivative and nothing is proved, it decides the integrals of the class above.
func laurentExponentRDEOutcome(expr, variable string, opts *IntegrateOptions, failed *IntegrationOutcome, user Tracer) (*IntegrationOutcome, bool) {
	if !outcomeHasNoAntiderivative(failed) || outcomeProvesNonElementary(failed) {
		return nil, false
	}
	if opts == nil {
		opts = DefaultIntegrateOptions()
	}
	// The core has its own proof for this request; it ships at the end (residue_criterion_verdict.go).
	if _, proved := opts.routeWorkContext().residueCriterionProofRecordFor(residueCriterionProofKey(expr, variable, opts)); proved {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	decision, ok := decideLaurentExponent(parsed, variable, opts)
	if !ok {
		return nil, false
	}
	if decision.refuted != nil {
		return &IntegrationOutcome{
			Expr:      expr,
			Variable:  variable,
			Formatted: "Non-elementary integral",
			Certificate: &IntegrationCertificate{
				Engine:   "service-postcore-verdict",
				Method:   laurentExponentRDEMethod,
				Verified: false,
				Reason:   decision.Reason(),
			},
			Status:    IntegrationStatusNonElementary,
			Semantics: IntegrationSemanticProvedNonElementary,
		}, true
	}
	return decision.antiderivativeOutcome(parsed, expr, variable, opts, user)
}

// laurentExponentRDEPreCoreOutcome is the elementary answer alone, ahead of the product-rule matcher and
// the exact core, which can spend minutes on such a derivative. Only a verified Σ v_m*t^m that covers
// the whole integrand is returned: a refutation, an undecided equation and a remaining ∫a_0 leave
// everything to the routes below, which may have a special-function answer. It is limited to the inputs
// those routes are slow on, a trigonometric θ (u not real) and some v_m that is not a constant; on the
// others they answer at once, in their own form. Outermost request only.
func laurentExponentRDEPreCoreOutcome(expr, variable string, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || opts.nestedWork || !opts.AllowHeuristics {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	decision, ok := decideLaurentExponent(parsed, variable, opts)
	if !ok || decision.refuted != nil || !decision.rest.isZero() || decision.reader.u.v.IsZero() {
		return nil, false
	}
	r, constant := decision.reader, true
	for _, eq := range decision.solved {
		for d, c := range eq.solution {
			constant = constant && d == 0 && r.derive(c).isZero()
		}
	}
	if constant {
		return nil, false
	}
	return decision.antiderivativeOutcome(parsed, expr, variable, opts, user)
}

// antiderivativeOutcome is Σ v_m*t^m + ∫a_0 when every equation has a solution. ∫a_0 is left to a nested
// request; without an answer to it nothing is claimed.
func (d *lxeDecision) antiderivativeOutcome(parsed ast.Expr, expr, variable string, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	printer := d.printer(parsed)
	var parts []string
	for _, eq := range d.solved {
		parts = append(parts, "("+printer.laurent(eq.solution)+")*exp("+printer.laurent(d.eta.scaled(lxeInt(eq.m)))+")")
	}
	if !d.rest.isZero() {
		rest, ok := d.reader.laurent(d.rest)
		if !ok {
			return nil, false
		}
		inner, err := integrateInnerOutcomeWith(lxeTidy(printer.laurent(rest), variable), variable, d.params, shareCoreMemoWithinDeadline(opts))
		answer, ok := postFailureFormula(inner, err)
		if !ok {
			return nil, false
		}
		parts = append(parts, "("+answer+")")
	}
	answer := lxeTidy(strings.Join(parts, " + "), variable)
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() || bppfRefutedOnRealAxis(laurentExponentRDEMethod, expr, answer, variable, opts, parsed) ||
		!certifiesWithEulerRestored(expr, answer, variable, opts.eulerAlias) {
		return nil, false
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, laurentExponentRDEMethod, "Risch Equation in the Powers of an Exponential",
		"with theta an exponential and t=exp(w), w a Laurent polynomial in theta, the equations Dv+m*(Dw)*v=a_m (Bronstein Thm 5.9.1, "+
			"eqs. 5.16-5.17, pp.160-161) were solved exactly by the recurrence in the powers of theta, and the sum of the v_m*t^m was "+
			"checked against the integrand."), true
}
