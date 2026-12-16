package polynomial

// Appell F1 antiderivatives of  C * (d+e*x)^m * (a+b*x+c*x^2)^p  (Ferratica, RUBI 1.2.1.2
// rows (d+e*x)^m*(a+b*x+c*x^2)^p, (a+b*x+c*x^2)^p/(d+e*x)^k, (a+b*x+c*x^2)^p/(d+e*x)^(2*p), ...).
//
// m and p are each a rational number OR a symbolic x-free exponent (a parameter p, or an affine
// form such as -1-2*p, 3/2+q); a rational integer p is declined (the integrand is rational). The
// route is a post-failure fallback inside appellF1FallbackOutcome (integrate_binomial_hypergeometric.go):
// the elementary members of the family (e.g. sqrt(a+b*x+c*x^2)/(d+e*x), genus 0) are found by the
// earlier routes, and a special-function answer never preempts them.
//
// THE MATH. Write u = d + e*x (so x = (u-d)/e, dx = du/e, exact), D = b^2 - 4*a*c, and
//
//	a + b*x + c*x^2 = c (x-r1)(x-r2),   r_{1,2} = (-b -+ sqrt(D))/(2c)        (over K(sqrt D)),
//	                = (c/e^2) (u - A1)(u - A2),   A_i = d + e*r_i,   2c*A_{+-} = W_{+-} := 2cd - e*b +- e*sqrt(D).
//
// (Both identities are polynomial identities in x; sqrt(D) is any fixed root, the other choice only
// exchanges A1 and A2. For b = 0 this is the pair r = -+ sqrt(-a/c), RUBI rows 738/739.)
//
// LEMMA A (NIST Handbook of Mathematical Functions 2010, Ch.16, eq 16.13.1, p.413; the file header of
// integrate_binomial_hypergeometric.go has the proof). For t a variable, s not in {0,-1,-2,...} and
// constants A1, A2, p,
//
//	d/dt [ t^s/s F1(s; -p, -p; s+1; t/A1, t/A2) ] = t^(s-1) (1-t/A1)^p (1-t/A2)^p,
//
// termwise, from (s)_N/(s+1)_N = s/(s+N) and the binomial series (1-X)^p = sum (-p)_j X^j/j!
// (DLMF 15.4.6). It is a formal identity in s and p, so s and p may be symbolic exactly as in the
// binomial route; the generic assumption is "s is not a nonpositive integer" (a symbolic s never is).
//
// LEMMA B (the locally constant prefactor; Corless & Jeffrey, The Unwinding Number, SIGSAM Bulletin
// 30(2) (1996), Thm 1 p.30). Both ratios below have zero logarithmic derivative, hence are locally
// constant (they differ from a constant power only by the unwinding unit exp(2 pi i p K)), and the
// answer keeps them EXACTLY as written, never as a constant power:
//
//	U-FORM.  With G_u = (1 - u/A1)^p (1 - u/A2)^p (principal powers), d/dx log G_u =
//	  p e [1/(u-A1) + 1/(u-A2)] = p Q'/Q, so Q^p/G_u is locally constant.
//	  Then C u^m Q^p = C (Q^p/G_u) u^m G_u, and Lemma A with t = u, s = m+1 gives (dx = du/e)
//	    int C u^m Q^p dx = C/(e s) * Q^p * u^s * F1(s; -p,-p; s+1; u/A1, u/A2) / G_u        (s = m+1).
//	  Requires m+1 not in {0,-1,-2,...}. RUBI uses it for rows 738, 739, 2569-2574.
//
//	V-FORM (m a nonpositive integer, where the U-form's s = m+1 is a pole of Lemma A). With v = 1/u,
//	  u - A_i = (1 - A_i v)/v, so Q = (c/e^2) v^(-2) (1-A1 v)(1-A2 v). Put G_v = (1 - A1 v)^p (1 - A2 v)^p.
//	  d/dx log G_v = p e v^2 [A1/(1-A1 v) + A2/(1-A2 v)] and d/dx log(u^(2p)) = 2 p e v, while
//	  Q'/Q = e v [1/(1-A1 v) + 1/(1-A2 v)]; since 1/(1-A v) - A v/(1-A v) = 1,
//	  p Q'/Q - d/dx log G_v = p e v (1 + 1) = 2 p e v = d/dx log(u^(2p)), so Q^p/(u^(2p) G_v)
//	  is locally constant. Then C u^m Q^p = C (Q^p/(u^(2p) G_v)) u^(m+2p) G_v and, with du = -dv/v^2,
//	  u^(m+2p) du = -v^(-m-2p-2) dv, Lemma A in t = v with s_v = -m-2p-1 gives
//	    int C u^m Q^p dx = -C/(e s_v) * Q^p * u^(m+1) * F1(s_v; -p,-p; s_v+1; A1/u, A2/u) / G_v    (s_v = -m-2p-1),
//	  where the principal powers combine exactly: (1/u)^(s_v) = u^(-s_v) and u^(m+2p+1)/u^(2p) = u^(m+1)
//	  (exp(a Log u)/exp(b Log u) = exp((a-b) Log u)); the inversion only changes the series variable.
//	  Requires s_v not in {0,-1,-2,...}. RUBI uses it for rows 2566-2568 (m = -1,-2,-3), and
//	  2485-2487, 2492 (rational p = 4/3, -7/3 with integer m).
//
// The U-form is tried first (RUBI's choice when m+1 is not a nonpositive integer), then the V-form;
// when neither s is admissible the route declines. EVERY answer is accepted only if
// verifyHypergeometricAnswerByComplexAD certifies it against the integrand as written, at two
// parameter bindings (symbolic exponents bound too): the Lemmas prove the identity, the certificate
// is what ships. GENERIC ASSUMPTIONS, as for the symbolic exponents of the binomial route: c, e, D and
// both A_i are nonzero, and a symbolic s is not a nonpositive integer (for the parameter values where it
// is, the formula has a pole of Lemma A); the answer is claimed for generic parameters only. A numeric
// guard (c, e, D and both A_i nonzero at every binding) declines the
// degenerate family: A_i = 0 is a root of Q at u = 0 (Q is divisible by d+e*x, the integrand is
// then a binomial product, e.g. a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2 = (d+e*x)*(a*e+c*d*x)), and D = 0
// makes Q a perfect square.

import (
	"math/big"
	"math/cmplx"
	"sort"

	"ferratica/ast"
)

// expForm is an exponent as an affine form over Q in x-free atoms: c + sum coef_k * atom_k. It
// carries both rational exponents (no atoms) and symbolic ones (-1-2*p), and does the exponent
// arithmetic s = m+1, s_v = -m-2p-1 exactly.
type expForm struct {
	c     *big.Rat
	coef  map[string]*big.Rat
	atoms map[string]ast.Expr
}

func newExpForm(c *big.Rat) expForm {
	r := new(big.Rat)
	if c != nil {
		r.Set(c)
	}
	return expForm{c: r, coef: map[string]*big.Rat{}, atoms: map[string]ast.Expr{}}
}

func (f expForm) clone() expForm {
	g := newExpForm(f.c)
	for k, v := range f.coef {
		g.coef[k] = new(big.Rat).Set(v)
		g.atoms[k] = f.atoms[k]
	}
	return g
}

// scaled returns r * f.
func (f expForm) scaled(r *big.Rat) expForm {
	g := newExpForm(new(big.Rat).Mul(f.c, r))
	if r.Sign() == 0 {
		return g
	}
	for k, v := range f.coef {
		g.coef[k] = new(big.Rat).Mul(v, r)
		g.atoms[k] = f.atoms[k]
	}
	return g
}

// plus returns f + g.
func (f expForm) plus(g expForm) expForm {
	h := f.clone()
	h.c.Add(h.c, g.c)
	for k, v := range g.coef {
		if cur, ok := h.coef[k]; ok {
			cur.Add(cur, v)
			if cur.Sign() == 0 {
				delete(h.coef, k)
				delete(h.atoms, k)
			}
			continue
		}
		h.coef[k] = new(big.Rat).Set(v)
		h.atoms[k] = g.atoms[k]
	}
	return h
}

func (f expForm) plusConst(r *big.Rat) expForm { return f.plus(newExpForm(r)) }

func (f expForm) neg() expForm { return f.scaled(big.NewRat(-1, 1)) }

// constant returns the rational value when f has no atoms.
func (f expForm) constant() (*big.Rat, bool) {
	if len(f.coef) != 0 {
		return nil, false
	}
	return new(big.Rat).Set(f.c), true
}

// isNonpositiveInteger reports a rational exponent in {0,-1,-2,...}: the values of s that Lemma A
// excludes. A form with an atom is never one (the generic assumption).
func (f expForm) isNonpositiveInteger() bool {
	c, ok := f.constant()
	return ok && c.IsInt() && c.Sign() <= 0
}

// isRationalInteger reports a symbol-free integer exponent (of either sign).
func (f expForm) isRationalInteger() bool {
	c, ok := f.constant()
	return ok && c.IsInt()
}

// isZero reports the exponent 0.
func (f expForm) isZero() bool {
	c, ok := f.constant()
	return ok && c.Sign() == 0
}

// expr renders the form as an AST: the constant first, then the atoms in key order.
func (f expForm) expr() ast.Expr {
	type term struct {
		r *big.Rat
		a ast.Expr // nil for the constant term
	}
	var terms []term
	if f.c.Sign() != 0 {
		terms = append(terms, term{r: f.c})
	}
	keys := make([]string, 0, len(f.coef))
	for k := range f.coef {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for _, k := range keys {
		terms = append(terms, term{r: f.coef[k], a: f.atoms[k]})
	}
	if len(terms) == 0 {
		return ast.NewNumberLiteral(big.NewRat(0, 1))
	}
	mag := func(t term) ast.Expr {
		abs := new(big.Rat).Abs(t.r)
		if t.a == nil {
			return ast.NewNumberLiteral(abs)
		}
		if abs.Cmp(big.NewRat(1, 1)) == 0 {
			return cloneExprAST(t.a)
		}
		return ast.NewMul(ast.NewNumberLiteral(abs), cloneExprAST(t.a))
	}
	var out ast.Expr = mag(terms[0])
	if terms[0].r.Sign() < 0 {
		if t0 := terms[0]; t0.a != nil && new(big.Rat).Abs(t0.r).Cmp(big.NewRat(1, 1)) != 0 {
			out = ast.NewMul(ast.NewNumberLiteral(new(big.Rat).Set(t0.r)), cloneExprAST(t0.a)) // -2*p, not -(2*p)
		} else {
			out = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: out}
		}
	}
	for _, t := range terms[1:] {
		if t.r.Sign() < 0 {
			out = ast.NewSub(out, mag(t))
		} else {
			out = ast.NewAdd(out, mag(t))
		}
	}
	return out
}

// leadingTermSign is the sign of the first term expr() renders: the constant when nonzero, else the
// first atom in key order.
func leadingTermSign(f expForm) int {
	if f.c.Sign() != 0 {
		return f.c.Sign()
	}
	keys := make([]string, 0, len(f.coef))
	for k := range f.coef {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	if len(keys) == 0 {
		return 0
	}
	return f.coef[keys[0]].Sign()
}

// parseExpForm reads an x-free exponent AST as an affine form: rational constants, +, -, unary
// minus, a product with a rational constant and a quotient by one; anything else x-free is one atom
// keyed by its printed text.
func parseExpForm(e ast.Expr) (expForm, bool) {
	if e == nil {
		return expForm{}, false
	}
	if r, ok := evalNumericRationalConstant(e); ok {
		return newExpForm(r), true
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		inner, ok := parseExpForm(n.Expr)
		if !ok {
			return expForm{}, false
		}
		switch n.Op {
		case ast.UnaryMinus:
			return inner.neg(), true
		case ast.UnaryPlus:
			return inner, true
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			l, okL := parseExpForm(n.Left)
			r, okR := parseExpForm(n.Right)
			if !okL || !okR {
				return expForm{}, false
			}
			if n.Op == ast.BinarySub {
				r = r.neg()
			}
			return l.plus(r), true
		case ast.BinaryMul:
			l, okL := parseExpForm(n.Left)
			r, okR := parseExpForm(n.Right)
			if okL && okR {
				if lc, ok := l.constant(); ok {
					return r.scaled(lc), true
				}
				if rc, ok := r.constant(); ok {
					return l.scaled(rc), true
				}
			}
		case ast.BinaryDiv:
			l, okL := parseExpForm(n.Left)
			if q, ok := evalNumericRationalConstant(n.Right); ok && okL && q.Sign() != 0 {
				return l.scaled(new(big.Rat).Inv(q)), true
			}
		}
	}
	key := formatExpr(e)
	f := newExpForm(nil)
	f.coef[key] = big.NewRat(1, 1)
	f.atoms[key] = cloneExprAST(e)
	return f, true
}

// peeledExpForm converts peelRadicalFactor's (rational, symbolic) exponent pair to a form.
func peeledExpForm(exp *big.Rat, expSym ast.Expr) (expForm, bool) {
	if expSym != nil {
		return parseExpForm(expSym)
	}
	if exp == nil {
		return expForm{}, false
	}
	return newExpForm(exp), true
}

// xPolynomial is a polynomial of degree <= 2 in the variable with x-free AST coefficients; a nil
// coefficient is an absent (zero) one.
type xPolynomial struct {
	coef [3]ast.Expr
	deg  int
	base ast.Expr // the base as written
	key  string   // canonical text of the coefficients, to merge repeated bases
}

// parseXPolynomial reads base as c0 + c1*x + c2*x^2 (collectBinomialTerms flattens sums, products and
// integer powers of x; an x-dependent factor that is not a power of x is declined).
func parseXPolynomial(base ast.Expr, variable string) (*xPolynomial, bool) {
	groups := map[int64]*binomialGroup{}
	if !collectBinomialTerms(base, 1, variable, groups) {
		return nil, false
	}
	p := &xPolynomial{base: base}
	for k, g := range groups {
		if k < 0 || k > 2 {
			return nil, false
		}
		expr, _ := binomialGroupExpr(g)
		if expr == nil {
			continue // the group cancelled to 0
		}
		p.coef[k] = expr
		if int(k) > p.deg {
			p.deg = int(k)
		}
	}
	if p.coef[p.deg] == nil || p.deg == 0 {
		return nil, false
	}
	p.key = formatExpr(orLiteralZero(p.coef[0])) + "|" + formatExpr(orLiteralZero(p.coef[1])) + "|" + formatExpr(orLiteralZero(p.coef[2]))
	return p, true
}

func orLiteralZero(e ast.Expr) ast.Expr {
	if e == nil {
		return ast.NewNumberLiteral(big.NewRat(0, 1))
	}
	return e
}

// linearQuadraticIntegrand is C * (d+e*x)^m * (a+b*x+c*x^2)^p.
type linearQuadraticIntegrand struct {
	cRat *big.Rat
	cAST []ast.Expr
	lin  *xPolynomial // d + e*x; coef[0] = d, coef[1] = e
	quad *xPolynomial // a + b*x + c*x^2; coef[0] = a, coef[1] = b (either may be nil), coef[2] = c
	m, p expForm
}

// matchLinearQuadraticIntegrand recognizes C * (d+e*x)^m * (a+b*x+c*x^2)^p with exactly one linear
// base (d and e both present) and one quadratic base, exponents rational or symbolic, repeated equal
// bases merged by adding exponents (exact for principal powers of one and the same value). A rational
// integer p is declined: that integrand is rational. It returns false, never an error, on anything else.
func matchLinearQuadraticIntegrand(expr ast.Expr, variable string) (*linearQuadraticIntegrand, bool) {
	return matchLinearQuadraticIntegrandWith(expr, variable, false)
}

// matchLinearQuadraticIntegrandWith is matchLinearQuadraticIntegrand; allowIntegerP also accepts a rational
// integer p when m is NOT a rational number (a symbolic m): then the integrand is not rational, and Lemma A
// holds for every p (the binomial series of (1-t/A)^p is a polynomial or a convergent series alike). Only
// the end-of-chain route of integrate_quadratic_power_b21.go sets it, so the Appell F1 fallback is unchanged.
func matchLinearQuadraticIntegrandWith(expr ast.Expr, variable string, allowIntegerP bool) (*linearQuadraticIntegrand, bool) {
	if expr == nil {
		return nil, false
	}
	in := &linearQuadraticIntegrand{cRat: big.NewRat(1, 1), m: newExpForm(nil), p: newExpForm(nil)}
	sawLin, sawQuad := false, false
	for _, f := range flattenMulFactors(expr) {
		if !exprDependsOnVariable(f, variable) {
			if r, ok := evalNumericRationalConstant(f); ok {
				in.cRat.Mul(in.cRat, r)
			} else {
				in.cAST = append(in.cAST, f)
			}
			continue
		}
		base, exp, expSym, ok := peelRadicalFactor(f, variable)
		if !ok {
			return nil, false
		}
		ef, ok := peeledExpForm(exp, expSym)
		if !ok {
			return nil, false
		}
		poly, ok := parseXPolynomial(base, variable)
		if !ok {
			return nil, false
		}
		switch poly.deg {
		case 1:
			if poly.coef[0] == nil {
				// A bare power of x is the linear factor with d = 0: the compressed image of the
				// affine descent, 1/(u^2*(K1+K2*u+K3*u^2)^(7/3)) for RUBI 1.2.1.2
				// 1/((d+e*x)^2*(a+b*x+c*x^2)^(7/3)), arrives this way (Ferratica-uzrxh).
				// The shift u = e*x is then the identity up to scale and every formula below
				// holds with d = 0 (A_i = (-e*b +- e*sqrt(D))/(2c), nonzero in the nondegenerate
				// check).
				poly.coef[0] = orLiteralZero(nil)
			}
			if !sawLin {
				in.lin, sawLin = poly, true
			} else if in.lin.key != poly.key {
				return nil, false
			}
			in.m = in.m.plus(ef)
		case 2:
			if !sawQuad {
				in.quad, sawQuad = poly, true
			} else if in.quad.key != poly.key {
				return nil, false
			}
			in.p = in.p.plus(ef)
		default:
			return nil, false
		}
	}
	if !sawLin || !sawQuad || in.cRat.Sign() == 0 || in.m.isZero() || in.p.isZero() {
		return nil, false
	}
	if in.p.isRationalInteger() {
		if _, mRational := in.m.constant(); !allowIntegerP || mRational {
			return nil, false
		}
	}
	if in.quad.coef[0] == nil && in.quad.coef[1] == nil {
		return nil, false // c*x^2: a monomial, D = 0
	}
	for _, r := range []expForm{in.m, in.p} {
		if c, ok := r.constant(); ok && (!c.Num().IsInt64() || !c.Denom().IsInt64()) {
			return nil, false
		}
	}
	return in, true
}

// lqFold replaces every rational-constant subtree of an x-free AST by its literal and sqrt of a
// nonnegative rational perfect square by its exact root, so that numeric coefficients print as
// (6 - 2 + 2*sqrt(-23)) -> (4 + 2*sqrt(-23)) rather than as the unevaluated recipe. Exact arithmetic
// on rationals only: it never changes the value, and leaves every symbolic subtree as built.
func lqFold(e ast.Expr) ast.Expr {
	if e == nil {
		return nil
	}
	if r, ok := evalNumericRationalConstant(e); ok {
		return ast.NewNumberLiteral(r)
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: lqFold(n.Expr)}
	case *ast.BinaryExpr:
		folded := &ast.BinaryExpr{Op: n.Op, Left: lqFold(n.Left), Right: lqFold(n.Right)}
		if r, ok := evalNumericRationalConstant(folded); ok {
			return ast.NewNumberLiteral(r)
		}
		return folded
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = lqFold(a)
		}
		if n.Callee != nil && n.Callee.Name == "sqrt" && len(args) == 1 {
			if r, ok := evalNumericRationalConstant(args[0]); ok {
				if root, isSq := ratSqrtIfPerfectSquare(r); isSq {
					return ast.NewNumberLiteral(root)
				}
			}
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// discriminant returns D = b^2 - 4*a*c as an AST (the b and a terms are omitted when absent).
func (in *linearQuadraticIntegrand) discriminant() ast.Expr {
	a, b, c := in.quad.coef[0], in.quad.coef[1], in.quad.coef[2]
	four := ast.NewNumberLiteral(big.NewRat(4, 1))
	var fourAC ast.Expr
	if a != nil {
		fourAC = tcMul(tcMul(four, cloneExprAST(a)), cloneExprAST(c))
	}
	switch {
	case b != nil && a != nil:
		return lqFold(ast.NewSub(ast.NewPower(cloneExprAST(b), ast.NewNumberLiteral(big.NewRat(2, 1))), fourAC))
	case b != nil:
		return lqFold(ast.NewPower(cloneExprAST(b), ast.NewNumberLiteral(big.NewRat(2, 1))))
	default:
		return lqFold(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: fourAC})
	}
}

// w returns W_sigma = 2*c*d - e*b + sigma*e*sqrt(D), sigma = +1 or -1, so that A_sigma = W_sigma/(2c)
// is d + e*r for the root r = (-b + sigma*sqrt(D))/(2c).
func (in *linearQuadraticIntegrand) w(sigma int) ast.Expr {
	b, c := in.quad.coef[1], in.quad.coef[2]
	d, e := in.lin.coef[0], in.lin.coef[1]
	two := ast.NewNumberLiteral(big.NewRat(2, 1))
	out := tcMul(tcMul(two, cloneExprAST(c)), cloneExprAST(d))
	if b != nil {
		out = ast.NewSub(out, tcMul(cloneExprAST(e), cloneExprAST(b)))
	}
	root := tcMul(cloneExprAST(e), lqFold(ast.NewCall("sqrt", in.discriminant())))
	if sigma > 0 {
		return lqFold(ast.NewAdd(out, root))
	}
	return lqFold(ast.NewSub(out, root))
}

// twoCU returns 2*c*u with u the linear base as written.
func (in *linearQuadraticIntegrand) twoCU() ast.Expr {
	two := ast.NewNumberLiteral(big.NewRat(2, 1))
	return lqFold(tcMul(tcMul(two, cloneExprAST(in.quad.coef[2])), cloneExprAST(in.lin.base)))
}

// argument returns the F1 argument for root sigma: A_sigma/u in the V-form and u/A_sigma in the U-form,
// with A_sigma = W_sigma/(2c). When W_sigma and 2c are both rational literals (a rational-coefficient
// quadratic with a rational root, D a perfect square) the constant ratio is folded to one literal.
func (in *linearQuadraticIntegrand) argument(sigma int, vForm bool) ast.Expr {
	w := in.w(sigma)
	twoC := lqFold(tcMul(ast.NewNumberLiteral(big.NewRat(2, 1)), cloneExprAST(in.quad.coef[2])))
	if wr, ok := evalNumericRationalConstant(w); ok && wr.Sign() != 0 {
		if cr, ok := evalNumericRationalConstant(twoC); ok {
			if vForm {
				return ast.NewDiv(ast.NewNumberLiteral(new(big.Rat).Quo(wr, cr)), cloneExprAST(in.lin.base)) // A/u
			}
			return tcMul(ast.NewNumberLiteral(new(big.Rat).Quo(cr, wr)), cloneExprAST(in.lin.base)) // u/A
		}
	}
	if vForm {
		return ast.NewDiv(w, in.twoCU())
	}
	return ast.NewDiv(in.twoCU(), w)
}

// lqNondegenerate is the numeric degeneracy guard, evaluated at the parameter bindings of
// verifyHypergeometricAnswerByComplexAD: c, e, D, W_+ and W_- (so A_+ and A_-) must each be nonzero at
// EVERY binding.
func (in *linearQuadraticIntegrand) nondegenerate(expr ast.Expr, variable string) bool {
	_, sets, ok := hypergeometricFreeParams(variable, expr)
	if !ok {
		return false
	}
	const tiny = 1e-9
	checks := []ast.Expr{
		cloneExprAST(in.quad.coef[2]), cloneExprAST(in.lin.coef[1]), in.discriminant(), in.w(1), in.w(-1),
	}
	for _, env := range sets {
		for _, ck := range checks {
			v, err := cdEval(ck, variable, env)
			if err != nil || cmplx.Abs(v.v) < tiny {
				return false
			}
		}
	}
	return true
}

// answer builds the antiderivative for the chosen form (see the file header), or ok=false.
func (in *linearQuadraticIntegrand) answer(variable string) (ast.Expr, string, bool) {
	one := big.NewRat(1, 1)
	mPlus1 := in.m.plusConst(one)
	// U-form s = m+1; V-form s = -m-2p-1.
	s := mPlus1
	vForm := false
	if s.isNonpositiveInteger() {
		s = in.m.neg().plus(in.p.scaled(big.NewRat(-2, 1))).plusConst(big.NewRat(-1, 1))
		vForm = true
		if s.isNonpositiveInteger() {
			return nil, "", false
		}
	}
	form := "u-form"
	if vForm {
		form = "v-form"
	}
	u := func() ast.Expr { return cloneExprAST(in.lin.base) }
	// Arguments of F1 and the bases of the locally constant denominator.
	var args [2]ast.Expr
	for i, sigma := range []int{1, -1} {
		args[i] = in.argument(sigma, vForm)
	}
	negP := in.p.neg()
	f1 := ast.NewCall("AppellF1", s.expr(), negP.expr(), negP.expr(), s.plusConst(one).expr(),
		cloneExprAST(args[0]), cloneExprAST(args[1]))
	pExpr := func() ast.Expr { return in.p.expr() }
	oneMinus := func(a ast.Expr) ast.Expr {
		return ast.NewPower(ast.NewSub(ast.NewNumberLiteral(one), a), pExpr())
	}

	rat := new(big.Rat).Set(in.cRat)
	var nums, dens []ast.Expr
	for _, c := range in.cAST {
		nums = append(nums, cloneExprAST(c))
	}
	if vForm {
		rat.Neg(rat)
	}
	if sc, ok := s.constant(); ok {
		rat.Quo(rat, sc)
	} else if len(s.coef) == 1 && s.c.Sign() == 0 {
		// s = r*atom (-2*p): 1/s = (1/r) * 1/atom, the rational r joining the coefficient.
		for k, r := range s.coef {
			rat.Quo(rat, r)
			dens = append(dens, cloneExprAST(s.atoms[k]))
		}
	} else {
		// 1/s with s = -p-1 written as -1/(p+1): a leading negative term moves into the sign.
		sd := s
		if first := leadingTermSign(s); first < 0 {
			sd = s.neg()
			rat.Neg(rat)
		}
		dens = append(dens, sd.expr())
	}
	// the 1/e of dx = du/e
	if er, ok := evalNumericRationalConstant(in.lin.coef[1]); ok && er.Sign() != 0 {
		rat.Quo(rat, er)
	} else {
		dens = append(dens, cloneExprAST(in.lin.coef[1]))
	}
	nums = append(nums, ast.NewPower(cloneExprAST(in.quad.base), pExpr()))
	if !mPlus1.isZero() {
		if c, ok := mPlus1.constant(); ok && c.Cmp(one) == 0 {
			nums = append(nums, u())
		} else {
			nums = append(nums, ast.NewPower(u(), mPlus1.expr()))
		}
	}
	nums = append(nums, f1)
	dens = append(dens, oneMinus(args[0]), oneMinus(args[1]))

	absRat := new(big.Rat).Abs(rat)
	if n := new(big.Rat).SetInt(absRat.Num()); n.Cmp(one) != 0 {
		nums = append([]ast.Expr{ast.NewNumberLiteral(n)}, nums...)
	}
	if d := new(big.Rat).SetInt(absRat.Denom()); d.Cmp(one) != 0 {
		dens = append([]ast.Expr{ast.NewNumberLiteral(d)}, dens...)
	}
	var out ast.Expr = buildMulFromFactors(nums)
	if len(dens) > 0 {
		out = ast.NewDiv(out, buildMulFromFactors(dens))
	}
	if rat.Sign() < 0 {
		out = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: out}
	}
	return out, form, true
}

// appellF1LinearQuadraticCandidate is the F1 builder for C*(d+e*x)^m*(a+b*x+c*x^2)^p with its
// certificate: it returns the answer, and which form built it ("u-form" or "v-form"), only when the
// branch-aware complex-AD helper certifies it against the integrand as written (Valid and not
// Skipped). ok=false is "not handled" and never a verdict about elementarity.
func appellF1LinearQuadraticCandidate(expr ast.Expr, variable string) (string, string, bool) {
	in, ok := matchLinearQuadraticIntegrand(expr, variable)
	if !ok || !in.nondegenerate(expr, variable) {
		return "", "", false
	}
	out, form, ok := in.answer(variable)
	if !ok {
		return "", "", false
	}
	answer := formatExpr(out)
	if ver := verifyHypergeometricAnswerByComplexAD(formatExpr(expr), answer, variable); !ver.Certifies() {
		return "", "", false
	}
	return answer, form, true
}
