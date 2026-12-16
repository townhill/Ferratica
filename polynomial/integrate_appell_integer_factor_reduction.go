package polynomial

// Products of powers with MORE singular points than Appell F1 carries, reduced to sums of F1 / 2F1
// products when the surplus factors have INTEGER exponents (Ferratica-fywtx):
//
//	x^m*(e+f*x)^n/((a+b*x)*(c+d*x)),  (a+b*x)^m*(c+d*x)^n*(e+f*x)^p*(g+h*x)^k           (RUBI 1.1.1.4)
//	(a+b*x)^m*(A+B*x)*(c+d*x)^n*(e+f*x)^(-m-n)                                           (RUBI 1.1.1.4)
//	(a+b*x^4)^p/(c+e*x^2)^2,  (1+b*x^4)^p/(1-x^2)^3                                      (RUBI 1.2.2.3)
//	(f*x)^m*(d+e*x^2)^q/(a+b*x^2+c*x^4),  x*(d+e*x^n)^q/(a+b*x^n+c*x^(2*n))              (RUBI 1.2.2.4, 1.2.3.4)
//
// THE CLASS. Fix W = x^n: n = 1, an integer n >= 2, or a symbolic degree (the power x^n as the
// integrand writes it). The integrand is C * (powers of x) * prod_i (A_i + B_i*W)^(e_i) * (integer
// powers of further polynomials in W, listed below), the e_i rational or symbolic. Appell F1 (NIST
// Handbook of Mathematical Functions 2010, Ch.16, eq 16.13.1, p.413) integrates such a product with at
// most three singular points in W, the origin included: three linear bases for n = 1
// (integrate_appell_three_linear.go), x^m and two binomial bases otherwise
// (integrate_binomial_hypergeometric.go, integrate_binomial_symbolic_degree.go). The reductions below
// are EXACT IDENTITIES OF RATIONAL FUNCTIONS (integer exponents only, so no branch is involved), each
// lowering the number of bases, until every term is such a product:
//
//	R1 (quadratic in W, any integer k).  With s = sqrt(c1^2 - 4*c0*c2) and l_(+-) = c1 -+ s + 2*c2*W,
//	    l_+ * l_- = (c1 + 2*c2*W)^2 - s^2 = 4*c2*(c0 + c1*W + c2*W^2),
//	    so (c0 + c1*W + c2*W^2)^k = (4*c2)^(-k) * l_+^k * l_-^k. This is RUBI's split over sqrt(b^2-4*a*c).
//	R2 (conjugate, A + B*x^k' with r = n/k' an integer >= 2, exponent -j < 0).  With y = -B*x^k'/A,
//	    (1 - y)*(1 + y + ... + y^(r-1)) = 1 - y^r, so
//	    (A + B*x^k')^(-j) = (sum_(i<r) A^(r-1-i)*(-B)^i*x^(k'*i))^j * (A^r - (-B)^r*W)^(-j);
//	    the numerator is expanded into monomials. This is RUBI's multiplication by (c - e*x^2)^k.
//	R3 (positive integer power, n = 1).  For a base u = a + b*x with a non-integer exponent,
//	    g + h*x = (g - a*h/b) + (h/b)*u, expanded by the binomial theorem; u^m*u^j = u^(m+j) is exact for one
//	    and the same principal power. For n >= 2 the power is expanded into monomials of x instead.
//	R4 (two negative integer powers).  For l_i = A_i + B_i*W and delta = B_1*A_2 - B_2*A_1,
//	    B_1*l_2 - B_2*l_1 = delta, so 1/(l_1^j*l_2^k) = (B_1/delta)/(l_1^j*l_2^(k-1)) - (B_2/delta)/(l_1^(j-1)*l_2^k):
//	    partial fractions, one step at a time, ending when one exponent reaches 0.
//
// Every base with a non-integer exponent is kept EXACTLY as the integrand writes it (R3 only adds an
// integer to its exponent), so each term's own Lemma B prefactor (Corless & Jeffrey, The Unwinding
// Number, SIGSAM Bulletin 30(2) (1996), Thm 1 p.30) is the one of the original integrand.
//
// Each term is integrated by the existing certified builders (ifrLeafAnswer); the sum ships only when
// appellF1FallbackOutcome certifies it against the integrand as written by complex AD. The route is a
// post-failure fallback, so it never preempts an elementary answer; ok=false is "not handled", never a
// verdict. A product with four or more non-integer bases (Lauricella F_D) is declined.

import (
	"math/big"
	"math/cmplx"
	"sort"
	"strings"

	"ferratica/ast"
)

// Cost guards, not mathematics (CLAUDE.md §7): above them the route declines ("not handled"). The
// correct behaviour there is the same reduction with no bound.
const (
	ifrMaxTerms        = 64 // terms of the reduced sum
	ifrMaxIntegerPower = 8  // |integer exponent| of a reduced factor
)

// ifrBase is one factor (a + b*W)^exp of a term.
type ifrBase struct {
	orig ast.Expr // the factor as the integrand writes it, while its exponent is unchanged; else nil
	base ast.Expr // the base a + b*W as written (or as built by R1/R2)
	a, b ast.Expr // a may be a literal 0 (a power of x when n = 1)
	exp  expForm
}

func (b ifrBase) integerExponent() (int64, bool) {
	c, ok := b.exp.constant()
	if !ok || !c.IsInt() || !c.Num().IsInt64() {
		return 0, false
	}
	return c.Num().Int64(), true
}

// ifrTerm is rat * prod nums / prod dens * (x-power factors) * x^xint * prod bases.
type ifrTerm struct {
	rat        *big.Rat
	nums, dens []ast.Expr
	xfac       []ast.Expr // powers of x as written (n != 1 only)
	xint       int64
	bases      []ifrBase
}

func (t *ifrTerm) clone() *ifrTerm {
	c := &ifrTerm{rat: new(big.Rat).Set(t.rat), xint: t.xint}
	c.nums = append(c.nums, t.nums...)
	c.dens = append(c.dens, t.dens...)
	c.xfac = append(c.xfac, t.xfac...)
	for _, b := range t.bases {
		b.exp = b.exp.clone()
		c.bases = append(c.bases, b)
	}
	return c
}

// mulPower multiplies the coefficient by e^k (k any integer), folding rational literals; ok=false
// when e is a literal 0 with k < 0. A literal 0 with k > 0 makes the term vanish (rat = 0).
func (t *ifrTerm) mulPower(e ast.Expr, k int64) bool {
	if k == 0 {
		return true
	}
	if r, isRat := evalNumericRationalConstant(e); isRat {
		if r.Sign() == 0 {
			if k < 0 {
				return false
			}
			t.rat.SetInt64(0)
			return true
		}
		t.rat.Mul(t.rat, ratPowIntSigned(r, int(k)))
		return true
	}
	if k > 0 {
		t.nums = append(t.nums, threeLinearPower(e, k))
	} else {
		t.dens = append(t.dens, threeLinearPower(e, -k))
	}
	return true
}

// ifrProblem is the reading of the integrand: the atom W and the unreduced terms.
type ifrProblem struct {
	variable string
	linear   bool                // n = 1: powers of x are bases, and a term carries up to three bases
	n        int64               // the integer degree of W = x^n; 0 for a symbolic degree
	atom     ast.Expr            // W as the integrand writes it, for a symbolic degree
	wVar     string              // the fresh symbol standing for W while reading a symbolic degree
	terms    []*ifrTerm          // the integrand as a sum (R1 and R2 applied)
	reduced  bool                // some reduction was applied
	keys     map[string]struct{} // distinct base keys, for the count
}

func (p *ifrProblem) capacity() int {
	if p.linear {
		return 3
	}
	return 2
}

// wPower renders W^k in the integrand's own terms.
func (p *ifrProblem) wPower(k int64) ast.Expr {
	if p.atom != nil {
		return threeLinearPower(p.atom, k)
	}
	return rationalPowerExpr(ast.NewVariable(p.variable), big.NewRat(p.n*k, 1))
}

// linearBase renders a + b*W.
func (p *ifrProblem) linearBase(a, b ast.Expr) ast.Expr {
	term := tcMul(cloneExprAST(b), p.wPower(1))
	if r, ok := evalNumericRationalConstant(a); ok && r.Sign() == 0 {
		return term
	}
	if neg, isNeg := splitLeadingMinus(cloneExprAST(term)); isNeg {
		return ast.NewSub(cloneExprAST(a), neg)
	}
	return ast.NewAdd(cloneExprAST(a), term)
}

// ifrPolynomial reads base as a polynomial in v with x-free coefficients: degree -> coefficient.
func ifrPolynomial(base ast.Expr, v string) (map[int64]ast.Expr, []int64, bool) {
	groups := map[int64]*binomialGroup{}
	if !collectBinomialTerms(base, 1, v, groups) {
		return nil, nil, false
	}
	coef := map[int64]ast.Expr{}
	var degs []int64
	for k, g := range groups {
		e, _ := binomialGroupExpr(g)
		if e == nil {
			continue // a group that cancels to 0
		}
		if k < 0 {
			return nil, nil, false
		}
		coef[k] = e
		degs = append(degs, k)
	}
	sort.Slice(degs, func(i, j int) bool { return degs[i] < degs[j] })
	return coef, degs, len(degs) > 0
}

// ifrFactor is one x-dependent factor of the integrand as read.
type ifrFactor struct {
	node ast.Expr
	base ast.Expr
	exp  expForm
	coef map[int64]ast.Expr
	degs []int64
}

func (f *ifrFactor) isMonomial() bool { return len(f.degs) == 1 && f.degs[0] != 0 }

// ifrSymbolicAtom finds the powers x^E of symbolic degree in expr. With E0 the exponent of which every
// other one is the double, it returns expr with x^E0 -> w and x^(2*E0) -> w^2. ok=false when there is
// no such power or the exponents are not {E0} or {E0, 2*E0}.
func ifrSymbolicAtom(expr ast.Expr, variable, w string) (ast.Expr, ast.Expr, bool) {
	type power struct {
		node ast.Expr
		form expForm
	}
	byKey := map[string]power{}
	var walk func(e ast.Expr)
	walk = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow && isSymbolNamed(n.Left, variable) {
				if exponent, ok := symbolicDegreePower(n, variable); ok {
					if form, okF := parseExpForm(exponent); okF {
						byKey[formatExpr(n)] = power{node: n, form: form}
						return
					}
				}
			}
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.CallExpr:
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	// A top-level power x^m is a power of x beside the bases, not the atom.
	for _, f := range flattenMulFactors(expr) {
		if base, _, _, ok := peelRadicalFactor(f, variable); ok && isSymbolNamed(base, variable) {
			continue
		}
		walk(f)
	}
	if len(byKey) == 0 || len(byKey) > 2 {
		return nil, nil, false
	}
	var atomKey string
	for key, cand := range byKey {
		isAtom := true
		for other, q := range byKey {
			if other == key {
				continue
			}
			diff := q.form.plus(cand.form.scaled(big.NewRat(-2, 1)))
			if c, isConst := diff.constant(); !isConst || c.Sign() != 0 {
				isAtom = false
			}
		}
		if isAtom {
			atomKey = key
		}
	}
	if atomKey == "" {
		return nil, nil, false
	}
	var out []ast.Expr
	for _, f := range flattenMulFactors(expr) {
		if base, _, _, ok := peelRadicalFactor(f, variable); ok && isSymbolNamed(base, variable) {
			out = append(out, f)
			continue
		}
		g := cloneExprAST(f)
		for key := range byKey {
			var repl ast.Expr = ast.NewVariable(w)
			if key != atomKey {
				repl = ast.NewPower(ast.NewVariable(w), ast.NewNumberLiteral(big.NewRat(2, 1)))
			}
			g = trinomialReplaceSubexpr(g, key, repl)
		}
		out = append(out, g)
	}
	return buildMulFromFactors(out), cloneExprAST(byKey[atomKey].node), true
}

// ifrRead reads the integrand (see THE CLASS) and applies R1 and R2. ok=false is "not this shape".
func ifrRead(expr ast.Expr, variable string) (*ifrProblem, bool) {
	p := &ifrProblem{variable: variable, keys: map[string]struct{}{}}
	work, v := expr, variable
	if w := freshVariableName("w", expr); true {
		if image, atom, ok := ifrSymbolicAtom(expr, variable, w); ok {
			work, v, p.atom, p.wVar = image, w, atom, w
		}
	}
	start := &ifrTerm{rat: big.NewRat(1, 1)}
	var factors []*ifrFactor
	for _, f := range flattenMulFactors(work) {
		if !exprDependsOnVariable(f, variable) && !exprDependsOnVariable(f, v) {
			if r, ok := evalNumericRationalConstant(f); ok {
				start.rat.Mul(start.rat, r)
			} else {
				start.nums = append(start.nums, f)
			}
			continue
		}
		if p.atom != nil && !exprDependsOnVariable(f, v) {
			// A power of x beside the bases in W = x^n: kept as written.
			if base, _, _, ok := peelRadicalFactor(f, variable); !ok || !isSymbolNamed(base, variable) {
				return nil, false
			}
			start.xfac = append(start.xfac, f)
			continue
		}
		if exprDependsOnVariable(f, variable) && v != variable {
			return nil, false // x and W mixed inside one factor
		}
		base, exp, expSym, ok := peelRadicalFactor(f, v)
		if !ok {
			return nil, false
		}
		ef, ok := peeledExpForm(exp, expSym)
		if !ok {
			return nil, false
		}
		coef, degs, ok := ifrPolynomial(base, v)
		if !ok {
			// (c*x)^m and x^m with a symbolic m beside binomials of degree n >= 2.
			if c, okC := homogeneousLinearCoeff(base, v); okC && c != nil && !exprDependsOnVariable(c, v) {
				coef, degs = map[int64]ast.Expr{1: c}, []int64{1}
			} else {
				return nil, false
			}
		}
		factors = append(factors, &ifrFactor{node: f, base: base, exp: ef, coef: coef, degs: degs})
	}
	if start.rat.Sign() == 0 || !p.chooseDegree(factors) {
		return nil, false
	}
	p.terms = []*ifrTerm{start}
	for _, f := range factors {
		if !p.addFactor(f) || len(p.terms) > ifrMaxTerms {
			return nil, false
		}
	}
	return p, true
}

// chooseDegree fixes n: the common degree of the binomial bases with a non-integer exponent (1 for a
// symbolic degree, where the bases are read in W).
func (p *ifrProblem) chooseDegree(factors []*ifrFactor) bool {
	if p.atom != nil {
		return true
	}
	for _, f := range factors {
		if f.exp.isRationalInteger() || f.isMonomial() {
			continue
		}
		if len(f.degs) != 2 || f.degs[0] != 0 {
			return false // a non-integer power of anything but a binomial is not this route's
		}
		if p.n != 0 && p.n != f.degs[1] {
			return false
		}
		p.n = f.degs[1]
	}
	p.linear = p.n == 1
	return p.n >= 1
}

// addFactor multiplies every term by one factor, applying R1 and R2.
func (p *ifrProblem) addFactor(f *ifrFactor) bool {
	n := p.n
	if p.atom != nil {
		n = 1
	}
	k, isInt := f.exp.constant()
	isInt = isInt && k.IsInt() && k.Num().IsInt64()
	if isInt && new(big.Rat).Abs(k).Cmp(big.NewRat(ifrMaxIntegerPower, 1)) > 0 {
		return false
	}
	zero := func() ast.Expr { return ast.NewNumberLiteral(new(big.Rat)) }
	switch {
	case f.isMonomial():
		return p.addMonomial(f, isInt)
	case len(f.degs) == 2 && f.degs[0] == 0 && f.degs[1] == n:
		p.appendBase(ifrBase{orig: f.node, base: f.base, a: f.coef[0], b: f.coef[n], exp: f.exp})
		return true
	case !isInt:
		return false
	case len(f.degs) == 3 && f.degs[0] == 0 && f.degs[1] == n && f.degs[2] == 2*n:
		return p.splitQuadratic(f.coef[0], f.coef[n], f.coef[2*n], k.Num().Int64())
	case len(f.degs) == 2 && f.degs[0] == 0 && f.degs[1] == 2*n:
		return p.splitQuadratic(f.coef[0], zero(), f.coef[2*n], k.Num().Int64())
	case len(f.degs) == 2 && f.degs[0] == 0 && p.atom == nil && n%f.degs[1] == 0 && k.Sign() < 0:
		return p.conjugate(f.coef[0], f.coef[f.degs[1]], f.degs[1], -k.Num().Int64())
	}
	return false
}

// addMonomial records a power of x: a base (0, c) for n = 1, a factor kept as written otherwise.
func (p *ifrProblem) addMonomial(f *ifrFactor, isInt bool) bool {
	if p.linear {
		if f.degs[0] != 1 {
			return false
		}
		p.appendBase(ifrBase{orig: f.node, base: f.base, a: ast.NewNumberLiteral(new(big.Rat)), b: f.coef[1], exp: f.exp})
		return true
	}
	if p.atom != nil {
		return false // a bare power of W beside the bases: not read
	}
	for _, t := range p.terms {
		t.xfac = append(t.xfac, f.node)
	}
	return true
}

func (p *ifrProblem) appendBase(b ifrBase) {
	key := formatExpr(b.a) + "|" + formatExpr(b.b)
	p.keys[key] = struct{}{}
	if k, isInt := b.integerExponent(); isInt && len(p.terms) > 0 {
		// An integer power of a constant multiple of a recorded base, (a+a*t)^k beside (1+t)^e:
		// (c*l)^k = c^k*l^k exactly. Proportionality is judged numerically at the certificate's parameter
		// bindings; a wrong judgement only makes the final certificate fail.
		for i, old := range p.terms[0].bases {
			if formatExpr(old.a)+"|"+formatExpr(old.b) == key || !p.proportional(old, b) {
				continue
			}
			ratio := lqFold(ast.NewDiv(cloneExprAST(b.b), cloneExprAST(old.b)))
			for _, t := range p.terms {
				if !t.mulPower(ratio, k) {
					return
				}
				t.bases[i].exp, t.bases[i].orig = t.bases[i].exp.plus(b.exp), nil
			}
			p.reduced = true
			return
		}
	}
	for _, t := range p.terms {
		merged := false
		for i := range t.bases {
			if formatExpr(t.bases[i].a)+"|"+formatExpr(t.bases[i].b) == key {
				t.bases[i].exp = t.bases[i].exp.plus(b.exp)
				t.bases[i].orig = nil
				merged = true
				break
			}
		}
		if !merged {
			nb := b
			nb.exp = b.exp.clone()
			t.bases = append(t.bases, nb)
		}
	}
}

// proportional reports that the bases a1 + b1*W and a2 + b2*W have a1*b2 - a2*b1 = 0 at every parameter
// binding of the complex-AD certificate (with b1 nonzero there).
func (p *ifrProblem) proportional(x, y ifrBase) bool {
	cross := ast.NewSub(ast.NewMul(cloneExprAST(x.a), cloneExprAST(y.b)), ast.NewMul(cloneExprAST(y.a), cloneExprAST(x.b)))
	_, sets, ok := hypergeometricFreeParams(p.variable, cross)
	if !ok {
		return false
	}
	const tiny = 1e-12
	for _, env := range sets {
		v, err := cdEval(cross, p.variable, env)
		if err != nil || cmplx.Abs(v.v) > tiny {
			return false
		}
		if bv, err := cdEval(x.b, p.variable, env); err != nil || cmplx.Abs(bv.v) < tiny {
			return false
		}
	}
	return true
}

// splitQuadratic is R1: (c0 + c1*W + c2*W^2)^k = (4*c2)^(-k) * l_+^k * l_-^k.
func (p *ifrProblem) splitQuadratic(c0, c1, c2 ast.Expr, k int64) bool {
	two, four := ast.NewNumberLiteral(big.NewRat(2, 1)), ast.NewNumberLiteral(big.NewRat(4, 1))
	disc := lqFold(ast.NewSub(ast.NewPower(cloneExprAST(c1), two), tcMul(tcMul(four, cloneExprAST(c0)), cloneExprAST(c2))))
	if r, ok := evalNumericRationalConstant(c1); ok && r.Sign() == 0 {
		disc = lqFold(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: tcMul(tcMul(four, cloneExprAST(c0)), cloneExprAST(c2))})
	}
	root := lqFold(ast.NewCall("sqrt", disc))
	fourC2 := lqFold(tcMul(four, cloneExprAST(c2)))
	twoC2 := lqFold(tcMul(two, cloneExprAST(c2)))
	for _, t := range p.terms {
		if !t.mulPower(fourC2, -k) {
			return false
		}
	}
	for _, sign := range []int{1, -1} {
		var a ast.Expr
		if sign > 0 {
			a = lqFold(ast.NewSub(cloneExprAST(c1), cloneExprAST(root)))
		} else {
			a = lqFold(ast.NewAdd(cloneExprAST(c1), cloneExprAST(root)))
		}
		p.appendBase(ifrBase{base: p.linearBase(a, twoC2), a: a, b: cloneExprAST(twoC2), exp: newExpForm(big.NewRat(k, 1))})
	}
	p.reduced = true
	return true
}

// conjugate is R2 for (A + B*x^kp)^(-j), r = n/kp >= 2.
func (p *ifrProblem) conjugate(a, b ast.Expr, kp, j int64) bool {
	r := p.n / kp
	if r < 2 {
		return false
	}
	// c[i] = the coefficient of y^i in (1 + y + ... + y^(r-1))^j.
	c := []*big.Int{big.NewInt(1)}
	for step := int64(0); step < j; step++ {
		next := make([]*big.Int, int64(len(c))+r-1)
		for i := range next {
			next[i] = new(big.Int)
		}
		for i, ci := range c {
			for d := int64(0); d < r; d++ {
				next[int64(i)+d].Add(next[int64(i)+d], ci)
			}
		}
		c = next
	}
	negB := lqFold(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(b)})
	var out []*ifrTerm
	for _, t := range p.terms {
		for i, ci := range c {
			nt := t.clone()
			nt.rat.Mul(nt.rat, new(big.Rat).SetInt(ci))
			if !nt.mulPower(a, j*(r-1)-int64(i)) || !nt.mulPower(negB, int64(i)) {
				return false
			}
			nt.xint += kp * int64(i)
			if nt.rat.Sign() != 0 {
				out = append(out, nt)
			}
		}
	}
	p.terms = out
	// The new base A^r - (-B)^r * W.
	na := lqFold(threeLinearPower(a, r))
	nb := lqFold(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: threeLinearPower(negB, r)})
	p.appendBase(ifrBase{base: p.linearBase(na, nb), a: na, b: nb, exp: newExpForm(big.NewRat(-j, 1))})
	p.reduced = true
	return len(out) > 0 && len(out) <= ifrMaxTerms
}

// reduce applies R3 and R4 to t until it carries at most capacity bases; ok=false is a decline.
func (p *ifrProblem) reduce(t *ifrTerm, out *[]*ifrTerm) bool {
	var live []ifrBase
	for _, b := range t.bases {
		if !b.exp.isZero() {
			live = append(live, b)
		}
	}
	t.bases = live
	if t.rat.Sign() == 0 {
		return true
	}
	if len(live) <= p.capacity() {
		*out = append(*out, t)
		return len(*out) <= ifrMaxTerms
	}
	p.reduced = true
	var negatives []int
	for i, b := range live {
		k, isInt := b.integerExponent()
		if !isInt {
			continue
		}
		if k > 0 {
			return p.expandPositive(t, i, k, out)
		}
		negatives = append(negatives, i)
	}
	if len(negatives) < 2 {
		return false // four or more non-integer bases: Lauricella F_D, not F1
	}
	i, j := negatives[0], negatives[1]
	delta := lqFold(ast.NewSub(tcMul(cloneExprAST(live[i].b), cloneExprAST(live[j].a)), tcMul(cloneExprAST(live[j].b), cloneExprAST(live[i].a))))
	one := big.NewRat(1, 1)
	first, second := t.clone(), t.clone()
	first.bases[j].exp, first.bases[j].orig = first.bases[j].exp.plusConst(one), nil
	second.bases[i].exp, second.bases[i].orig = second.bases[i].exp.plusConst(one), nil
	second.rat.Neg(second.rat)
	if !first.mulPower(live[i].b, 1) || !first.mulPower(delta, -1) || !second.mulPower(live[j].b, 1) || !second.mulPower(delta, -1) {
		return false
	}
	return p.reduce(first, out) && p.reduce(second, out)
}

// expandPositive is R3 for the base at index i with the positive integer exponent k.
func (p *ifrProblem) expandPositive(t *ifrTerm, i int, k int64, out *[]*ifrTerm) bool {
	f := t.bases[i]
	u := -1
	if p.linear {
		for j, b := range t.bases {
			if _, isInt := b.integerExponent(); !isInt {
				u = j
				break
			}
		}
		if u < 0 {
			return false
		}
	} else if p.atom != nil {
		return false // powers of a symbolic W are not folded into the powers of x
	}
	// f = alpha + beta*Z with Z = u (n = 1) or Z = W (monomials of x).
	alpha, beta := cloneExprAST(f.a), cloneExprAST(f.b)
	if u >= 0 {
		bu := t.bases[u].b
		beta = lqFold(ast.NewDiv(cloneExprAST(f.b), cloneExprAST(bu)))
		alpha = lqFold(ast.NewSub(cloneExprAST(f.a), tcMul(cloneExprAST(t.bases[u].a), cloneExprAST(beta))))
	}
	binom := big.NewInt(1)
	for j := int64(0); j <= k; j++ {
		if j > 0 {
			binom.Mul(binom, big.NewInt(k-j+1))
			binom.Quo(binom, big.NewInt(j))
		}
		nt := t.clone()
		nt.bases[i].exp = newExpForm(nil)
		nt.rat.Mul(nt.rat, new(big.Rat).SetInt(binom))
		if !nt.mulPower(alpha, k-j) || !nt.mulPower(beta, j) {
			return false
		}
		if u >= 0 {
			if j > 0 {
				nt.bases[u].exp, nt.bases[u].orig = nt.bases[u].exp.plusConst(big.NewRat(j, 1)), nil
			}
		} else {
			nt.xint += p.n * j
		}
		if !p.reduce(nt, out) {
			return false
		}
	}
	return true
}

// render writes a term as an integrand.
func (p *ifrProblem) render(t *ifrTerm) ast.Expr {
	nums := append([]ast.Expr(nil), t.nums...)
	dens := append([]ast.Expr(nil), t.dens...)
	nums = append(nums, t.xfac...)
	if t.xint != 0 {
		nums = append(nums, rationalPowerExpr(ast.NewVariable(p.variable), big.NewRat(t.xint, 1)))
	}
	for _, b := range t.bases {
		switch k, isInt := b.integerExponent(); {
		case b.orig != nil:
			nums = append(nums, cloneExprAST(b.orig))
		case isInt && k > 0:
			nums = append(nums, threeLinearPower(b.base, k))
		case isInt:
			dens = append(dens, threeLinearPower(b.base, -k))
		default:
			nums = append(nums, ast.NewPower(cloneExprAST(b.base), b.exp.expr()))
		}
	}
	out := trinomialRenderProduct(t.rat, nums, dens)
	if p.wVar != "" {
		out = substituteSymbolAST(out, p.wVar, cloneExprAST(p.atom))
	}
	return out
}

// ifrLeafAnswer integrates one reduced term by the certified F1 / 2F1 builders, each of which returns
// an answer only on its own complex-AD certificate against the term.
func ifrLeafAnswer(term ast.Expr, variable string) (string, bool) {
	ok := func(s string, good bool) bool { return good && strings.TrimSpace(s) != "" }
	if s, _, good := appellF1BinomialProductCandidate(term, variable); ok(s, good) {
		return s, true
	}
	if s, _, good := symbolicBinomial2F1Candidate(term, variable); ok(s, good) {
		return s, true
	}
	if s, good := appellF1ThreeLinearCandidate(term, variable); ok(s, good) {
		return s, true
	}
	if s, good := appellF1BinomialPullbackCandidate(term, variable); ok(s, good) {
		return s, true
	}
	if s, good := binomialSymbolicDegreeCandidate(term, variable); ok(s, good) {
		return s, true
	}
	if s, good := bppfRun(term, variable); ok(s, good) {
		if ver := verifyHypergeometricAnswerByComplexAD(formatExpr(term), s, variable); ver.Certifies() {
			return s, true
		}
	}
	return "", false
}

// appellF1IntegerFactorReductionCandidate is the route of the file comment. The caller certifies the
// sum against the integrand as written; ok=false is "not handled".
func appellF1IntegerFactorReductionCandidate(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	p, ok := ifrRead(cloneExprAST(expr), variable)
	if !ok {
		return "", false
	}
	var reduced []*ifrTerm
	for _, t := range p.terms {
		if !p.reduce(t, &reduced) {
			return "", false
		}
	}
	if !p.reduced || len(reduced) == 0 {
		return "", false // already a product the direct builders read
	}
	var total ast.Expr
	for _, t := range reduced {
		ans, ok := ifrLeafAnswer(p.render(t), variable)
		if !ok {
			return "", false
		}
		piece, err := parseStandaloneExpr(ans)
		if err != nil || piece == nil {
			return "", false
		}
		switch neg, isNeg := piece.(*ast.UnaryExpr); {
		case total == nil:
			total = piece
		case isNeg && neg.Op == ast.UnaryMinus:
			total = ast.NewSub(total, neg.Expr)
		default:
			total = ast.NewAdd(total, piece)
		}
	}
	return strings.TrimSpace(formatExpr(total)), true
}

// integerFactorReductionFallback runs the reduction for the pipeline's own post-failure request only:
//
//   - not for the images other routes hand to appellF1FallbackOutcome with nil options, nor for the nested
//     requests of substitution routes (their own builders and pinned answers stay as they are: RUBI 4.3.2.1's
//     tangent rows are answered by the special-image route, TestTrigTangentSpecialImageRubiB23Rows), and
//   - not over a non-elementarity PROOF of the exact core, which is kept as the answer (the standing decision
//     pinned by TestBppfExpandedPowersControlsUkqrq); the verdicts of the pre-core power-image certificates are
//     returned precisely so that the post-failure routes answer, and are not such a proof of the core.
func integerFactorReductionFallback(parsed ast.Expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions) (string, bool) {
	if opts == nil || opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
		return "", false
	}
	if outcomeProvesNonElementary(failed) && (failed.Certificate == nil || !strings.HasPrefix(failed.Certificate.Method, "power-image-")) {
		return "", false
	}
	return appellF1IntegerFactorReductionCandidate(parsed, variable)
}
