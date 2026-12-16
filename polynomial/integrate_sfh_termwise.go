package polynomial

// Termwise integration of special functions into generalized hypergeometric functions (RUBI 8.1-8.6,
// batch 26 family B):
//
//	erf(b*x)/x,  E_1(b*x)/x,  Ci(b*x)/x,  GAMMA(n, a*x)/x,  Ei(n, b*x)/(d*x)^n,  (d*x)^(3/2)*Ei(-3/2, b*x),
//	e^(c+b^2*x^2)*erf(b*x)/x^3,  erfc(b*x)*sin(c+i*b^2*x^2),  x^6*FresnelS(b*x)*sin(pi*b^2*x^2/2),
//	(c+d*x)^2*FresnelC(a+b*x)^2.
//
// SERIES BLOCKS. With u the function's argument, every function here is a constant, a logarithm and
// "blocks" u^s * pFq(a; b; lambda*u^rho) (NIST Handbook; each identity is checked numerically in
// integrate_sfh_test.go against the repo's evaluators, on and off the real axis):
//
//	erf(u)  = 2/sqrt(pi) * u*1F1(1/2; 3/2; -u^2)                      (7.6.1, with 13.2.2)
//	erfi(u) = 2/sqrt(pi) * u*1F1(1/2; 3/2; u^2)                       (7.6.1 at i*u)
//	C(u) +- i*S(u) = u*1F1(1/2; 3/2; +-i*pi*u^2/2)                    (7.6.4, 7.6.6)
//	G(z) := z*2F2(1,1; 2,2; z) = sum_{n>=1} z^n/(n*n!)                (6.6.4: Ein(z) = -G(-z))
//	E_1(u) = -gamma - ln(u) - G(-u),   Ei(u) = gamma + ln(u) + G(u)   (6.6.2, 6.6.1)
//	Si(u) = (G(i*u) - G(-i*u))/(2i),   Ci(u) = gamma + ln(u) + (G(i*u) + G(-i*u))/2    (6.6.5, 6.6.6)
//	Shi(u) = (G(u) - G(-u))/2,         Chi(u) = gamma + ln(u) + (G(u) + G(-u))/2       (6.2.15, 6.2.16)
//	Gamma(s, u) = Gamma(s) - u^s/s * 1F1(s; s+1; -u)                  (8.2.3, 8.5.1)
//	E_nu(u) = Gamma(1-nu)*u^(nu-1) - 1F1(1-nu; 2-nu; -u)/(1-nu)       (8.19.1 with the line above)
//
// TERMWISE RULE. Let P(x) be "power-like": x*D(P)/P = mu, a constant (P = (d*x)^(3/2), x^(-n), (b*x)^s;
// P/x^mu is locally constant and need not be constant). With z = lambda*x^rho and c = (mu+1)/rho, by 16.2.1
//
//	int P * pFq(a; b; z) dx = P*x/(mu+1) * (p+1)F(q+1)(a, c; b, c+1; z),
//
// because P*x*z^n has logarithmic derivative (mu+1+rho*n)/x. When c = -N is a nonpositive integer the
// term n = N is K/x with K = P*x*z^N locally constant, integrating to K*log(x); the terms n < N are
// integrated one by one, and the tail is t_(N+1)*z^(N+1) * (p+1)F(q+1)(a+N+1, 1; b+N+1, N+2; z) (16.2.1
// re-indexed), integrated by the rule above with c = 1. A logarithm times P is integrated in closed form.
//
// The Gaussian products, by parts and squares are in integrate_sfh_gaussian.go; the route, its
// certificate and the hook are in integrate_sfh_route.go. Only the certificate of the assembled answer
// against the ORIGINAL integrand decides (verifyHypergeometricAnswerByComplexAD). Classifications made on
// the way (is this exponent beta*x^2 with beta = -eta*b^2?) are numeric at two parameter samples: a wrong
// one produces an answer the certificate refutes, i.e. a decline, never a verdict.

import (
	"math"
	"math/big"
	"math/cmplx"
	"strings"

	"ferratica/ast"
)

const (
	sfhMaxTerms = 96 // additive terms of one distributed integrand
	sfhMaxDepth = 6  // nesting of by-parts reductions
	sfhMaxPeel  = 12 // series terms peeled off before a logarithm
	sfhMaxPower = 40 // integer power of x reduced by parts
)

// sfhLin is an exponent rat + sum of coef*e with every e free of the variable, like terms merged.
type sfhLin struct {
	rat   *big.Rat
	terms []sfhLinTerm
}

type sfhLinTerm struct {
	coef *big.Rat
	e    ast.Expr
}

func sfhLinRat(r *big.Rat) sfhLin { return sfhLin{rat: new(big.Rat).Set(r)} }

func sfhLinInt(n int64) sfhLin { return sfhLin{rat: big.NewRat(n, 1)} }

// sfhLinOf reads an x-free exponent, splitting sums and rational multiples.
func sfhLinOf(e ast.Expr) sfhLin {
	if r, ok := evalNumericRationalConstant(e); ok {
		return sfhLinRat(r)
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		inner := sfhLinOf(n.Expr)
		if n.Op == ast.UnaryMinus {
			return inner.scale(big.NewRat(-1, 1))
		}
		return inner
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd:
			return sfhLinOf(n.Left).add(sfhLinOf(n.Right))
		case ast.BinarySub:
			return sfhLinOf(n.Left).add(sfhLinOf(n.Right).scale(big.NewRat(-1, 1)))
		case ast.BinaryMul:
			if r, ok := evalNumericRationalConstant(n.Left); ok {
				return sfhLinOf(n.Right).scale(r)
			}
			if r, ok := evalNumericRationalConstant(n.Right); ok {
				return sfhLinOf(n.Left).scale(r)
			}
		case ast.BinaryDiv:
			if r, ok := evalNumericRationalConstant(n.Right); ok && r.Sign() != 0 {
				return sfhLinOf(n.Left).scale(new(big.Rat).Inv(r))
			}
		}
	}
	return sfhLin{rat: new(big.Rat), terms: []sfhLinTerm{{big.NewRat(1, 1), cloneExprAST(e)}}}
}

func (l sfhLin) numeric() bool { return len(l.terms) == 0 }

func (l sfhLin) add(m sfhLin) sfhLin {
	out := sfhLin{rat: new(big.Rat).Add(l.rat, m.rat)}
	for _, t := range append(append([]sfhLinTerm(nil), l.terms...), m.terms...) {
		merged := false
		for i := range out.terms {
			if sfbpKey(out.terms[i].e) == sfbpKey(t.e) {
				out.terms[i].coef = new(big.Rat).Add(out.terms[i].coef, t.coef)
				merged = true
				break
			}
		}
		if !merged {
			out.terms = append(out.terms, sfhLinTerm{new(big.Rat).Set(t.coef), t.e})
		}
	}
	kept := out.terms[:0]
	for _, t := range out.terms {
		if t.coef.Sign() != 0 {
			kept = append(kept, t)
		}
	}
	out.terms = kept
	return out
}

func (l sfhLin) scale(r *big.Rat) sfhLin {
	out := sfhLin{rat: new(big.Rat).Mul(l.rat, r)}
	if r.Sign() == 0 {
		return out
	}
	for _, t := range l.terms {
		out.terms = append(out.terms, sfhLinTerm{new(big.Rat).Mul(t.coef, r), t.e})
	}
	return out
}

// expr prints the exponent.
func (l sfhLin) expr() ast.Expr {
	var out ast.Expr
	if l.rat.Sign() != 0 || len(l.terms) == 0 {
		out = sfbpRat(l.rat)
	}
	one := big.NewRat(1, 1)
	for _, t := range l.terms {
		abs := new(big.Rat).Abs(t.coef)
		piece := cloneExprAST(t.e)
		if abs.Cmp(one) != 0 {
			piece = ast.NewMul(sfbpRat(abs), piece)
		}
		switch {
		case out == nil && t.coef.Sign() < 0:
			out = sfbpNegate(piece)
		case out == nil:
			out = piece
		case t.coef.Sign() < 0:
			out = ast.NewSub(out, piece)
		default:
			out = ast.NewAdd(out, piece)
		}
	}
	return out
}

// sfhTerm is coef * power * exp(expo) * atom^count with coef free of the variable and power power-like
// of degree mu.
type sfhTerm struct {
	coef  ast.Expr
	power ast.Expr
	mu    sfhLin
	expo  ast.Expr
	atom  *sfbpAtom
	count int
}

// sfhBlock is coef * u^pow * [ln(u)] * [pFq(a; b; lambda*u^rho)] of an atom's argument u.
type sfhBlock struct {
	coef   ast.Expr
	pow    sfhLin
	log    bool
	series bool
	a, b   []ast.Expr
	lambda ast.Expr
	rho    int64
	// gauss is eta of a Gaussian block g(u) = u*1F1(1/2; 3/2; eta*u^2), D g = exp(eta*u^2)*D u, and native
	// is g in the integrand's own functions.
	gauss  ast.Expr
	native func(u ast.Expr) ast.Expr
}

// sfhEngine carries one request.
type sfhEngine struct {
	variable string
	sf       *sfbpEngine
	samples  []map[string]complex128
	work     int
}

func sfhInt(n int64) ast.Expr { return ast.NewInteger(big.NewInt(n)) }

func sfhMustParse(text string) ast.Expr {
	parsed, ok := sfbpParse(text)
	if !ok {
		panic("sfh: internal expression does not parse: " + text)
	}
	return parsed
}

func sfhImag() ast.Expr { return sfhMustParse("i") }

func sfhMulAll(factors ...ast.Expr) ast.Expr {
	var out ast.Expr
	for _, f := range factors {
		if f == nil {
			continue
		}
		if out == nil {
			out = f
		} else {
			out = ast.NewMul(out, f)
		}
	}
	if out == nil {
		return sfbpOne()
	}
	return out
}

func sfhPFQ(a, b []ast.Expr, z ast.Expr) ast.Expr {
	return ast.NewCall("HypergeometricPFQ", ast.NewCall(ast.ListHead, a...), ast.NewCall(ast.ListHead, b...), z)
}

// sfhFold folds numeric subtrees and the identities of 0 and 1; the value is unchanged.
func sfhFold(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		inner := sfhFold(n.Expr)
		if n.Op != ast.UnaryMinus {
			return inner
		}
		if r, ok := inner.(*ast.NumberLiteral); ok {
			return sfbpRat(new(big.Rat).Neg(r.Value))
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = sfhFold(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.BinaryExpr:
		return sfhFoldBinary(n.Op, sfhFold(n.Left), sfhFold(n.Right))
	}
	return e
}

func sfhFoldBinary(op ast.BinaryOp, l, r ast.Expr) ast.Expr {
	ln, lNum := l.(*ast.NumberLiteral)
	rn, rNum := r.(*ast.NumberLiteral)
	lZero, lOne := lNum && ln.Value.Sign() == 0, lNum && ln.IsOne()
	rZero, rOne := rNum && rn.Value.Sign() == 0, rNum && rn.IsOne()
	keep := &ast.BinaryExpr{Op: op, Left: l, Right: r}
	switch op {
	case ast.BinaryAdd:
		switch {
		case lNum && rNum:
			return sfbpRat(new(big.Rat).Add(ln.Value, rn.Value))
		case lZero:
			return r
		case rZero:
			return l
		}
	case ast.BinarySub:
		switch {
		case lNum && rNum:
			return sfbpRat(new(big.Rat).Sub(ln.Value, rn.Value))
		case rZero:
			return l
		case lZero:
			return sfbpNegate(r)
		}
	case ast.BinaryMul:
		switch {
		case lNum && rNum:
			return sfbpRat(new(big.Rat).Mul(ln.Value, rn.Value))
		case lZero || rZero:
			return sfbpZero()
		case lOne:
			return r
		case rOne:
			return l
		}
	case ast.BinaryDiv:
		switch {
		case lNum && rNum && !rZero:
			return sfbpRat(new(big.Rat).Quo(ln.Value, rn.Value))
		case lZero && !rZero:
			return sfbpZero()
		case rOne:
			return l
		}
	case ast.BinaryPow:
		switch {
		case rOne:
			return l
		case rZero && !lZero:
			return sfbpOne()
		case lOne:
			return sfbpOne()
		case lZero && rNum && rn.Value.Sign() > 0:
			return sfbpZero()
		case lNum && rNum && rn.Value.IsInt() && rn.Value.Num().IsInt64() && !lZero:
			if k := rn.Value.Num().Int64(); k >= -8 && k <= 8 {
				out := big.NewRat(1, 1)
				for j := int64(0); j < k || j < -k; j++ {
					out.Mul(out, ln.Value)
				}
				if k < 0 {
					out.Inv(out)
				}
				return sfbpRat(out)
			}
		}
	}
	return keep
}

// sfhSamples are two deterministic generic parameter assignments.
func sfhSamples(names []string) []map[string]complex128 {
	sets := make([]map[string]complex128, 2)
	for k := range sets {
		sets[k] = map[string]complex128{}
		for i, name := range names {
			frac := math.Mod(0.6180339887*float64(i+1)+0.2718281828*float64(k+1), 1)
			sets[k][name] = complex(0.55+1.3*frac, 0)
		}
	}
	return sets
}

// at evaluates e at x in sample k.
func (s *sfhEngine) at(e ast.Expr, x complex128, k int) (complex128, bool) {
	env := make(map[string]complex128, len(s.samples[k])+1)
	for name, v := range s.samples[k] {
		env[name] = v
	}
	env[s.variable] = x
	out, err := cdEval(e, s.variable, env)
	if err != nil || cmplx.IsNaN(out.v) || cmplx.IsInf(out.v) {
		return 0, false
	}
	return out.v, true
}

const sfhProbe = complex(0.7310585786, 0)

// shape reads e as c0 + c*x^rho numerically: rho = 0 (constant), 1 or 2, with the value of c at each
// sample; ok=false for any other shape.
func (s *sfhEngine) shape(e ast.Expr) (rho int64, c []complex128, ok bool) {
	rho = -1
	for k := range s.samples {
		v0, ok0 := s.at(e, 0, k)
		v1, ok1 := s.at(e, sfhProbe, k)
		v2, ok2 := s.at(e, 2*sfhProbe, k)
		v3, ok3 := s.at(e, -1.5*sfhProbe, k)
		if !ok0 || !ok1 || !ok2 || !ok3 {
			return 0, nil, false
		}
		d1, d2, d3 := v1-v0, v2-v0, v3-v0
		scale := 1e-9 * (1 + cmplx.Abs(v0) + cmplx.Abs(v1) + cmplx.Abs(v2))
		var here int64
		switch {
		case cmplx.Abs(d1) < scale && cmplx.Abs(d2) < scale && cmplx.Abs(d3) < scale:
			here = 0
		case cmplx.Abs(d2-2*d1) < scale && cmplx.Abs(d3+1.5*d1) < scale:
			here = 1
		case cmplx.Abs(d2-4*d1) < scale && cmplx.Abs(d3-2.25*d1) < scale:
			here = 2
		default:
			return 0, nil, false
		}
		if rho >= 0 && rho != here {
			return 0, nil, false
		}
		rho = here
		c = append(c, d1/cmplx.Pow(sfhProbe, complex(float64(here), 0)))
	}
	return rho, c, true
}

// constantValues evaluates an x-free expression at the samples.
func (s *sfhEngine) constantValues(e ast.Expr) ([]complex128, bool) {
	out := make([]complex128, len(s.samples))
	for k := range s.samples {
		v, ok := s.at(e, sfhProbe, k)
		if !ok {
			return nil, false
		}
		out[k] = v
	}
	return out, true
}

// sfhMonomialDegree is d with x*D(e)/e = d for a product of x-free factors and rational powers of x.
func sfhMonomialDegree(e ast.Expr, variable string) (*big.Rat, bool) {
	if !containsVariable(e, variable) {
		return new(big.Rat), true
	}
	switch n := e.(type) {
	case *ast.Symbol:
		return big.NewRat(1, 1), true
	case *ast.UnaryExpr:
		return sfhMonomialDegree(n.Expr, variable)
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 && strings.EqualFold(n.Callee.Name, "sqrt") {
			d, ok := sfhMonomialDegree(n.Args[0], variable)
			if !ok {
				return nil, false
			}
			return d.Mul(d, big.NewRat(1, 2)), true
		}
	case *ast.BinaryExpr:
		l, okL := sfhMonomialDegree(n.Left, variable)
		if !okL {
			return nil, false
		}
		switch n.Op {
		case ast.BinaryMul, ast.BinaryDiv:
			r, okR := sfhMonomialDegree(n.Right, variable)
			if !okR {
				return nil, false
			}
			if n.Op == ast.BinaryMul {
				return l.Add(l, r), true
			}
			return l.Sub(l, r), true
		case ast.BinaryPow:
			if r, ok := evalNumericRationalConstant(n.Right); ok {
				return l.Mul(l, r), true
			}
		}
	}
	return nil, false
}

// sfhReader accumulates the factors of one term.
type sfhReader struct {
	s    *sfhEngine
	term sfhTerm
	ok   bool
}

func (r *sfhReader) addCoef(e ast.Expr, sign int) {
	if sign < 0 {
		r.term.coef = ast.NewDiv(r.term.coef, e)
	} else {
		r.term.coef = ast.NewMul(r.term.coef, e)
	}
}

func (r *sfhReader) addPower(e ast.Expr, degree sfhLin, sign int) {
	if sign < 0 {
		degree = degree.scale(big.NewRat(-1, 1))
		if r.term.power == nil {
			r.term.power = ast.NewDiv(sfbpOne(), e)
		} else {
			r.term.power = ast.NewDiv(r.term.power, e)
		}
	} else if r.term.power == nil {
		r.term.power = e
	} else {
		r.term.power = ast.NewMul(r.term.power, e)
	}
	r.term.mu = r.term.mu.add(degree)
}

func (r *sfhReader) addExpo(arg ast.Expr, sign int) {
	if sign < 0 {
		arg = sfbpNegate(arg)
	}
	if r.term.expo == nil {
		r.term.expo = arg
	} else {
		r.term.expo = ast.NewAdd(r.term.expo, arg)
	}
}

func (r *sfhReader) addAtom(a sfbpAtom, count, sign int) {
	if sign < 0 || (r.term.atom != nil && r.term.atom.key != a.key) {
		r.ok = false
		return
	}
	r.term.atom = &a
	r.term.count += count
}

func sfhIsExpCall(e ast.Expr) (*ast.CallExpr, bool) {
	c, ok := e.(*ast.CallExpr)
	if !ok || c.Callee == nil || len(c.Args) != 1 || !strings.EqualFold(c.Callee.Name, "exp") {
		return nil, false
	}
	return c, true
}

func (r *sfhReader) walk(e ast.Expr, sign int) {
	if !r.ok {
		return
	}
	v := r.s.variable
	if !containsVariable(e, v) {
		r.addCoef(e, sign)
		return
	}
	switch n := e.(type) {
	case *ast.Symbol:
		r.addPower(e, sfhLinInt(1), sign)
		return
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			r.term.coef = sfbpNegate(r.term.coef)
		}
		r.walk(n.Expr, sign)
		return
	case *ast.CallExpr:
		if a, ok := sfbpAtomOf(n, v); ok {
			r.addAtom(a, 1, sign)
			return
		}
		if c, ok := sfhIsExpCall(n); ok {
			r.addExpo(c.Args[0], sign)
			return
		}
		if d, ok := sfhMonomialDegree(n, v); ok {
			r.addPower(e, sfhLinRat(d), sign)
			return
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			r.walk(n.Left, sign)
			r.walk(n.Right, sign)
			return
		case ast.BinaryDiv:
			r.walk(n.Left, sign)
			r.walk(n.Right, -sign)
			return
		case ast.BinaryPow:
			r.walkPower(n, sign)
			return
		}
	}
	r.ok = false
}

func (r *sfhReader) walkPower(n *ast.BinaryExpr, sign int) {
	v := r.s.variable
	if containsVariable(n.Right, v) {
		r.ok = false
		return
	}
	if call, isCall := n.Left.(*ast.CallExpr); isCall {
		if a, ok := sfbpAtomOf(call, v); ok {
			k, isInt := sfbpSmallInteger(n.Right)
			if !isInt || k < 1 {
				r.ok = false
				return
			}
			r.addAtom(a, int(k), sign)
			return
		}
		if c, ok := sfhIsExpCall(call); ok {
			r.addExpo(ast.NewMul(cloneExprAST(n.Right), c.Args[0]), sign)
			return
		}
	}
	d, ok := sfhMonomialDegree(n.Left, v)
	if !ok {
		r.ok = false
		return
	}
	r.addPower(n, sfhLinOf(n.Right).scale(d), sign)
}

// read reads one distributed term.
func (s *sfhEngine) read(e ast.Expr) (sfhTerm, bool) {
	r := &sfhReader{s: s, ok: true, term: sfhTerm{coef: sfbpOne(), mu: sfhLinInt(0)}}
	r.walk(e, 1)
	return r.term, r.ok
}

// pochTerm is t_n = prod_i (a_i)_n / (prod_j (b_j)_n * n!) (NIST 16.2.1), folded.
func sfhPochTerm(a, b []ast.Expr, n int64) ast.Expr {
	num, den := sfbpOne(), sfbpOne()
	for k := int64(0); k < n; k++ {
		for _, p := range a {
			num = ast.NewMul(num, ast.NewAdd(cloneExprAST(p), sfhInt(k)))
		}
		for _, p := range b {
			den = ast.NewMul(den, ast.NewAdd(cloneExprAST(p), sfhInt(k)))
		}
		den = ast.NewMul(den, sfhInt(k+1))
	}
	return sfhFold(ast.NewDiv(num, den))
}

// sfhShiftParams is the list with every entry raised by n, and extra entries appended; top entries equal
// to a bottom entry are cancelled by the caller (sfhCancelParams).
func sfhShiftParams(list []ast.Expr, n int64, extra ...ast.Expr) []ast.Expr {
	out := make([]ast.Expr, 0, len(list)+len(extra))
	for _, p := range list {
		out = append(out, sfhLinOf(p).add(sfhLinInt(n)).expr())
	}
	return append(out, extra...)
}

// sfhCancelParams removes parameters that occur in both lists (the Pochhammer symbols cancel).
func sfhCancelParams(a, b []ast.Expr) ([]ast.Expr, []ast.Expr) {
	used := make([]bool, len(b))
	var top []ast.Expr
	for _, p := range a {
		hit := false
		for j, q := range b {
			if !used[j] && sfbpKey(p) == sfbpKey(q) {
				used[j], hit = true, true
				break
			}
		}
		if !hit {
			top = append(top, p)
		}
	}
	var bottom []ast.Expr
	for j, q := range b {
		if !used[j] {
			bottom = append(bottom, q)
		}
	}
	return top, bottom
}

// powerRule is int coef*P dx: coef*P*x/(mu+1), or coef*P*x*log(x) at mu = -1.
func (s *sfhEngine) powerRule(coef, power ast.Expr, mu sfhLin) ast.Expr {
	x := ast.NewVar(s.variable)
	lead := sfhMulAll(coef, power, x)
	next := mu.add(sfhLinInt(1))
	if next.numeric() && next.rat.Sign() == 0 {
		return ast.NewMul(lead, ast.NewCall("log", x))
	}
	return ast.NewDiv(lead, next.expr())
}

// logRule is int coef*P*ln(u) dx for u a constant multiple of x: by parts, or ln(u)^2/2 at mu = -1.
func (s *sfhEngine) logRule(coef, power ast.Expr, mu sfhLin, u ast.Expr) ast.Expr {
	x := ast.NewVar(s.variable)
	lead := sfhMulAll(coef, power, x)
	logU := ast.NewCall("log", cloneExprAST(u))
	next := mu.add(sfhLinInt(1))
	if next.numeric() && next.rat.Sign() == 0 {
		return ast.NewDiv(ast.NewMul(lead, ast.NewPower(logU, sfhInt(2))), sfhInt(2))
	}
	n := next.expr()
	return ast.NewMul(lead, ast.NewSub(ast.NewDiv(logU, n), ast.NewDiv(sfbpOne(), ast.NewPower(cloneExprAST(n), sfhInt(2)))))
}

// seriesRule is int coef*P*pFq(a; b; z) dx with z = lambda*x^rho. See the file comment.
func (s *sfhEngine) seriesRule(coef, power ast.Expr, mu sfhLin, a, b []ast.Expr, z ast.Expr, rho int64) (ast.Expr, bool) {
	x := ast.NewVar(s.variable)
	lead := sfhMulAll(coef, power, x)
	c := mu.add(sfhLinInt(1)).scale(big.NewRat(1, rho))
	plain := func(lead ast.Expr, a, b []ast.Expr, c sfhLin) ast.Expr {
		top, bottom := sfhCancelParams(append(append([]ast.Expr(nil), a...), c.expr()), append(append([]ast.Expr(nil), b...), c.add(sfhLinInt(1)).expr()))
		return ast.NewDiv(ast.NewMul(lead, sfhPFQ(top, bottom, cloneExprAST(z))), c.scale(big.NewRat(rho, 1)).expr())
	}
	if !c.numeric() || c.rat.Sign() > 0 || !c.rat.IsInt() {
		return plain(lead, a, b, c), true
	}
	if !c.rat.Num().IsInt64() || -c.rat.Num().Int64() > sfhMaxPeel {
		return nil, false
	}
	peel := -c.rat.Num().Int64()
	var answer ast.Expr
	for n := int64(0); n <= peel; n++ {
		piece := sfhMulAll(cloneExprAST(lead), sfhPochTerm(a, b, n), ast.NewPower(cloneExprAST(z), sfhInt(n)))
		if n < peel {
			piece = ast.NewDiv(piece, sfhInt(rho*(n-peel)))
		} else {
			piece = ast.NewMul(piece, ast.NewCall("log", x))
		}
		answer = sfbpAdd(answer, sfhFold(piece))
	}
	one := sfhInt(1)
	tailLead := sfhMulAll(cloneExprAST(lead), sfhPochTerm(a, b, peel+1), ast.NewPower(cloneExprAST(z), sfhInt(peel+1)))
	tail := plain(tailLead, sfhShiftParams(a, peel+1, one), sfhShiftParams(b, peel+1, sfhInt(peel+2)), sfhLinInt(1))
	return sfbpAdd(answer, sfhFold(tail)), true
}
