package polynomial

// Polynomials in x times rational functions of one exponential, and logarithms of such functions, in
// polylogarithms (RUBI batch 22, family C):
//
//	(c+d*x)^3*csc(a+b*x),  (e+f*x)*sin(c+d*x)/(a+b*sin(c+d*x))^2,  x^5/(a+b*sin(c+d*x^2)),
//	x/sqrt(a-a*cos(x)),  log(a*sin(x)),  x^3*log(d+e*(f^(c*(a+b*x)))^n).
//
// SETTING. Let E = exp(w) for an expression w affine in x (E = exp(i*u) for sin, cos, tan, cot, sec, csc of
// multiples m*u of one affine u; E = exp(u) for the hyperbolic functions; E = the exponential itself for
// exp and f^(affine) carriers). Then sin(m*u) = (E^m - E^-m)/(2i) and the other calls are their quotients
// (NIST Handbook 4.14.1, 4.14.4-4.14.7, 4.28.1-4.28.7), so the integrand is a polynomial in T = e+f*x with
// coefficients rational in E. Over K2 = Q(params)(i)(sqrt(Delta)) the denominators split into linear factors
// (E - rho) (exp_polylog_field.go), and with lambda = D_T E / E:
//
//	D_T Li_s(E/rho) = lambda*Li_(s-1)(E/rho),  Li_1(z) = -log(1-z)             (NIST 25.12.1, 25.12.2)
//	int T^n Li_s(z) dT = sum_k (-1)^k n!/(n-k)! T^(n-k) Li_(s+1+k)(z)/lambda^(k+1)    (repeated parts)
//	int T^m E/(E-rho) dT = T^m log(1-z)/lambda + (m/lambda) int T^(m-1) Li_1(z) dT,  z = E/rho
//	1/(E-rho)^j = -D[(E-rho)^(1-j)]/((j-1)*lambda*rho) - (E-rho)^(1-j)/rho         (parts in T lowers j)
//
// Each identity is checked numerically in exp_polylog_test.go. A logarithm u = log(g) is kept as the
// user's call (its derivative is D g/g read in the same field), and int P*u = S*u - int S*Du with S = int P,
// which must again be a polynomial in T and E (Laurent in E). A square root sqrt(R), R = 2a*s^2 with
// s a sine or cosine of u/2 (+pi/4), is replaced by kappa*s with kappa = sqrt(R)/s LOCALLY CONSTANT
// (D kappa = 0 pointwise since kappa^2 = 2a), carried explicitly (Corless-Jeffrey, The Unwinding Number).
//
// The answer is certified against the ORIGINAL integrand by complex AD; a decline is "not handled".

import (
	"fmt"
	"math/big"
	"os"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const epTName = "epT"

var (
	epTrigNames = map[string]bool{"sin": true, "cos": true, "tan": true, "cot": true, "sec": true, "csc": true}
	epHypNames  = map[string]bool{"sinh": true, "cosh": true, "tanh": true, "coth": true, "sech": true, "csch": true}
)

type epReader struct {
	ctx         *epCtx
	variable    string
	mode        string // trig, hyp, exp
	baseSlope   epK
	baseIcpt    epK
	eAST        ast.Expr
	carrierKey  string
	carrierMult map[string]int // exp mode: every carrier node's key -> m with carrier = E^m
	lamX, lamT  epK
	tAST        ast.Expr
	tE, tF      epK
	nested      bool
	extras      []ast.Expr
}

func epCallName(e ast.Expr) (string, *ast.CallExpr) {
	if c, ok := e.(*ast.CallExpr); ok && c.Callee != nil {
		return strings.ToLower(c.Callee.Name), c
	}
	return "", nil
}

func (r *epReader) free(e ast.Expr) bool { return !containsVariable(e, r.variable) }

// affine returns slope and intercept of an expression affine in the variable.
func (r *epReader) affine(e ast.Expr) (epK, epK, bool) {
	a, b, ok := invTrigAffine(e, r.variable)
	if !ok {
		return epK{}, epK{}, false
	}
	return r.ctx.fromAST(a), r.ctx.fromAST(b), true
}

func (r *epReader) isCarrierLike(e ast.Expr) bool {
	if name, c := epCallName(e); name == "exp" && len(c.Args) == 1 {
		return !r.free(c.Args[0])
	}
	if b, ok := e.(*ast.BinaryExpr); ok && b.Op == ast.BinaryPow {
		if r.free(b.Left) && !r.free(b.Right) {
			return true
		}
		if r.free(b.Right) && r.isCarrierLike(b.Left) {
			return true
		}
	}
	return false
}

// scan collects the calls and carriers that decide the mode; it fails on anything it cannot read.
func (r *epReader) scan(e ast.Expr, args *[]ast.Expr, carriers map[string]ast.Expr, hyp, trig *bool) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		r.scan(n.Expr, args, carriers, hyp, trig)
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow && r.isCarrierLike(n) {
			carriers[sfbpKey(n)] = n
			return
		}
		if n.Op == ast.BinaryPow && !r.free(n.Right) {
			epFail("variable exponent")
		}
		r.scan(n.Left, args, carriers, hyp, trig)
		r.scan(n.Right, args, carriers, hyp, trig)
	case *ast.CallExpr:
		name, _ := epCallName(n)
		if r.free(n) {
			return
		}
		switch {
		case epTrigNames[name] && len(n.Args) == 1:
			*trig = true
			*args = append(*args, n.Args[0])
		case epHypNames[name] && len(n.Args) == 1:
			*hyp = true
			*args = append(*args, n.Args[0])
		case name == "exp" && len(n.Args) == 1:
			carriers[sfbpKey(n)] = n
		case name == "log" && len(n.Args) == 1:
			r.scan(n.Args[0], args, carriers, hyp, trig)
		default:
			epFail("unsupported call " + name)
		}
	}
}

// pickT chooses the affine polynomial variable T = e + f*x: the first affine node outside the calls.
func (r *epReader) pickT(e ast.Expr) (ast.Expr, bool) {
	switch n := e.(type) {
	case *ast.Symbol:
		if n.Name == r.variable {
			return n, true
		}
	case *ast.UnaryExpr:
		return r.pickT(n.Expr)
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryAdd || n.Op == ast.BinarySub {
			if _, _, ok := r.affine(n); ok && !r.free(n) {
				return n, true
			}
		}
		if t, ok := r.pickT(n.Left); ok {
			return t, true
		}
		if n.Op == ast.BinaryPow {
			return nil, false
		}
		return r.pickT(n.Right)
	case *ast.CallExpr:
		if name, _ := epCallName(n); name == "log" && len(n.Args) == 1 {
			return r.pickT(n.Args[0])
		}
	}
	return nil, false
}

func epIntExponent(e ast.Expr) (int, bool) {
	if n, ok := e.(*ast.NumberLiteral); ok && n.Value.IsInt() && n.Value.Num().IsInt64() {
		k := n.Value.Num().Int64()
		if k >= -12 && k <= 12 {
			return int(k), true
		}
	}
	if u, ok := e.(*ast.UnaryExpr); ok && u.Op == ast.UnaryMinus {
		if k, okk := epIntExponent(u.Expr); okk {
			return -k, true
		}
	}
	return 0, false
}

// carrierLambda is D log(node) for a carrier node, an x-free expression.
func (r *epReader) carrierLambda(e ast.Expr) epK {
	if name, c := epCallName(e); name == "exp" {
		s, _, ok := r.affine(c.Args[0])
		if !ok {
			epFail("carrier argument not affine")
		}
		return s
	}
	b, ok := e.(*ast.BinaryExpr)
	if !ok || b.Op != ast.BinaryPow {
		epFail("carrier shape")
	}
	if r.free(b.Left) {
		s, _, okA := r.affine(b.Right)
		if !okA {
			epFail("carrier exponent not affine")
		}
		return r.ctx.epMul(s, r.ctx.fromAST(ast.NewLog(cloneExprAST(b.Left))))
	}
	return r.ctx.epMul(r.ctx.fromAST(b.Right), r.carrierLambda(b.Left))
}

// setup decides the mode, the base and T for the whole integrand.
func (r *epReader) setup(e ast.Expr) {
	var args []ast.Expr
	carriers := map[string]ast.Expr{}
	var hyp, trig bool
	r.scan(e, &args, carriers, &hyp, &trig)
	if hyp && trig || ((hyp || trig) && len(carriers) > 0) || (!hyp && !trig && len(carriers) == 0) {
		epFail("mixed or missing exponential carriers")
	}
	ctx := r.ctx
	switch {
	case trig || hyp:
		r.mode = "trig"
		if hyp {
			r.mode = "hyp"
		}
		found := false
		for _, cand := range args {
			s0, b0, ok := r.affine(cand)
			if !ok || epIsZero(s0) {
				continue
			}
			all := true
			for _, other := range args {
				if _, ok2 := r.multiple(other, s0, b0); !ok2 {
					all = false
					break
				}
			}
			if all {
				r.baseSlope, r.baseIcpt, found = s0, b0, true
				r.eAST = ast.NewCall("exp", r.expArg(cand))
				break
			}
		}
		if !found {
			epFail("arguments are not integer multiples of one affine form")
		}
		if r.mode == "trig" {
			r.lamX = ctx.epMul(epIK(), r.baseSlope)
		} else {
			r.lamX = r.baseSlope
		}
	default:
		r.mode = "exp"
		r.chooseBaseCarrier(carriers)
	}
	if t, ok := r.pickT(e); ok {
		f, eIc, okA := r.affine(t)
		if !okA || epIsZero(f) {
			epFail("polynomial variable")
		}
		r.tAST, r.tF, r.tE = t, f, eIc
	} else {
		r.tAST, r.tF, r.tE = ast.NewVar(r.variable), epIntK(1), epZeroK()
	}
	if epIsZero(r.lamX) {
		epFail("constant exponent")
	}
	r.lamT = ctx.epDiv(r.lamX, r.tF)
}

// expArg is the argument of E: i*u for circular, u for hyperbolic functions.
func (r *epReader) expArg(u ast.Expr) ast.Expr {
	if r.mode == "trig" {
		return ast.NewMul(ast.NewVar("i"), cloneExprAST(u))
	}
	return cloneExprAST(u)
}

// multiple reads arg = m*(base) with m a nonzero integer.
func (r *epReader) multiple(arg ast.Expr, s0, b0 epK) (int, bool) {
	s, b, ok := r.affine(arg)
	if !ok {
		return 0, false
	}
	q := r.ctx.epDiv(s, s0)
	rq, okq := epRatConst(q)
	if !okq || !rq.IsInt() || rq.Sign() == 0 || !rq.Num().IsInt64() {
		return 0, false
	}
	m := int(rq.Num().Int64())
	if m > 8 || m < -8 || !epEqual(b, r.ctx.epMul(epIntK(int64(m)), b0)) {
		return 0, false
	}
	return m, true
}

// read converts an expression to a polynomial in T over the rational functions of E.
func (r *epReader) read(e ast.Expr) epV {
	c := r.ctx
	if r.free(e) {
		return c.vConst(c.fromAST(e))
	}
	switch n := e.(type) {
	case *ast.Symbol:
		// x = (T - e)/f
		fi := c.epInv(r.tF)
		return c.vAdd(epV{1: c.eratConst(fi)}, c.vConst(epNeg(c.epMul(r.tE, fi))))
	case *ast.UnaryExpr:
		in := r.read(n.Expr)
		if n.Op == ast.UnaryMinus {
			return c.vNeg(in)
		}
		return in
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd:
			return c.vAdd(r.read(n.Left), r.read(n.Right))
		case ast.BinarySub:
			return c.vAdd(r.read(n.Left), c.vNeg(r.read(n.Right)))
		case ast.BinaryMul:
			return c.vMul(r.read(n.Left), r.read(n.Right))
		case ast.BinaryDiv:
			return c.vMul(r.read(n.Left), r.readInv(n.Right))
		case ast.BinaryPow:
			if m, ok := r.carrierM(n); ok {
				return epV{0: c.eratE(m)}
			}
			if k, ok := epIntExponent(n.Right); ok {
				if k < 0 {
					return c.vPow(r.readInv(n.Left), -k)
				}
				return c.vPow(r.read(n.Left), k)
			}
		}
	case *ast.CallExpr:
		name, call := epCallName(n)
		if m, ok := r.carrierM(n); ok && name == "exp" {
			return epV{0: c.eratE(m)}
		}
		if len(call.Args) == 1 && (epTrigNames[name] && r.mode == "trig" || epHypNames[name] && r.mode == "hyp") {
			m, ok := r.multiple(call.Args[0], r.baseSlope, r.baseIcpt)
			if !ok {
				epFail("argument not a multiple of the base")
			}
			return r.readCall(name, m)
		}
	}
	epFail("cannot read the integrand in E")
	return nil
}

// readInv reads 1/e, inverting factor by factor so that a power of a quadratic stays a power of its roots.
func (r *epReader) readInv(e ast.Expr) epV {
	c := r.ctx
	if r.free(e) {
		return c.vConst(c.epInv(c.fromAST(e)))
	}
	if b, ok := e.(*ast.BinaryExpr); ok {
		switch b.Op {
		case ast.BinaryMul:
			return c.vMul(r.readInv(b.Left), r.readInv(b.Right))
		case ast.BinaryDiv:
			// 1/(L/R) = R/L.
			return c.vMul(r.read(b.Right), r.readInv(b.Left))
		case ast.BinaryPow:
			if k, okK := epIntExponent(b.Right); okK && !r.isCarrierNode(b) {
				if k >= 0 {
					return c.vPow(r.readInv(b.Left), k)
				}
				return c.vPow(r.read(b.Left), -k)
			}
		}
	}
	return c.vInv(r.read(e))
}

func (r *epReader) readCall(name string, m int) epV {
	c := r.ctx
	p, q := c.eratE(m), c.eratE(-m)
	two := epIntK(2)
	twoI := c.epMul(two, epIK())
	var sin, cos epRat
	if r.mode == "trig" {
		sin = c.eratScale(c.eratAdd(p, c.eratNeg(q)), c.epInv(twoI))
		cos = c.eratScale(c.eratAdd(p, q), c.epInv(two))
	} else {
		sin = c.eratScale(c.eratAdd(p, c.eratNeg(q)), c.epInv(two))
		cos = c.eratScale(c.eratAdd(p, q), c.epInv(two))
	}
	switch strings.TrimSuffix(name, "h") {
	case "sin":
		return epV{0: sin}
	case "cos":
		return epV{0: cos}
	case "tan":
		return epV{0: c.eratMul(sin, c.eratInv(cos))}
	case "cot":
		return epV{0: c.eratMul(cos, c.eratInv(sin))}
	case "sec":
		return epV{0: c.eratInv(cos)}
	case "csc":
		return epV{0: c.eratInv(sin)}
	}
	// sech and csch lose only the trailing h of "sech"/"csch" to the trim above: "sec", "csc".
	epFail("call " + name)
	return nil
}

// dT is the total derivative D_T of a polynomial in T over the rational functions of E.
func (r *epReader) dT(v epV) epV {
	c := r.ctx
	out := epV{}
	for d, rf := range v {
		if d > 0 {
			out = c.vAdd(out, epV{d - 1: c.eratScale(rf, epIntK(int64(d)))})
		}
		de := c.eratScale(c.eratMul(c.eratDE(rf), c.eratE(1)), r.lamT)
		if len(de.num) > 0 {
			out = c.vAdd(out, epV{d: de})
		}
	}
	return out
}

// logDeriv is D_T log(e) as an element of V. A factor that is itself a logarithm of the variable has no
// reading in E: its term D(g)/(g*log g) (in x) is appended to r.extras for a nested request.
func (r *epReader) logDeriv(e ast.Expr) epV { return r.logDerivK(e, epIntK(1)) }

func (r *epReader) logDerivK(e ast.Expr, k epK) epV {
	c := r.ctx
	if r.free(e) {
		return epV{}
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			return r.logDerivK(n.Expr, epNeg(k))
		}
		return r.logDerivK(n.Expr, k)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			return c.vAdd(r.logDerivK(n.Left, k), r.logDerivK(n.Right, k))
		case ast.BinaryDiv:
			return c.vAdd(r.logDerivK(n.Left, k), r.logDerivK(n.Right, epNeg(k)))
		case ast.BinaryPow:
			if r.free(n.Right) && !r.isCarrierNode(n) {
				return r.logDerivK(n.Left, c.epMul(k, c.fromAST(n.Right)))
			}
		}
	case *ast.CallExpr:
		name, call := epCallName(n)
		if name == "log" && len(call.Args) == 1 && r.nested {
			d, ok := parseDerivative(call.Args[0], r.variable)
			if !ok {
				epFail("derivative of the inner logarithm")
			}
			r.extras = append(r.extras, ast.NewMul(c.toAST(k), ast.NewDiv(d, ast.NewMul(cloneExprAST(call.Args[0]), cloneExprAST(n)))))
			return epV{}
		}
		if name == "exp" && r.mode != "exp" && len(call.Args) == 1 {
			sl, _, ok := r.affine(call.Args[0])
			if !ok {
				epFail("exp argument")
			}
			return c.vConst(c.epMul(k, c.epDiv(sl, r.tF)))
		}
	}
	g := r.read(e)
	if len(g) != 1 {
		epFail("logarithm of a polynomial in T")
	}
	if _, ok := g[0]; !ok {
		epFail("logarithm of a polynomial in T")
	}
	return c.vMul(c.vConst(k), c.vMul(r.dT(g), c.vInv(g)))
}

func parseDerivative(e ast.Expr, variable string) (ast.Expr, bool) {
	return sfbpParse(computeDerivative(e, variable))
}

// epScanFactors lists the factors of a logarithm's argument that the E-reader must see (everything but
// the inner logarithms and exponentials, whose derivatives are read separately).
func epScanFactors(arg ast.Expr, variable string) (factors []ast.Expr, nested bool) {
	var num, den []ast.Expr
	epFlattenMul(arg, &num, &den)
	var walk func(f ast.Expr)
	walk = func(f ast.Expr) {
		if !containsVariable(f, variable) {
			return
		}
		if b, ok := f.(*ast.BinaryExpr); ok && b.Op == ast.BinaryPow && !containsVariable(b.Right, variable) {
			walk(b.Left)
			return
		}
		if name, c := epCallName(f); c != nil && len(c.Args) == 1 {
			if name == "log" {
				nested = true
				return
			}
			if name == "exp" {
				factors = append(factors, ast.NewNumberLiteral(big.NewRat(1, 1)))
				return
			}
		}
		factors = append(factors, f)
	}
	for _, f := range num {
		walk(f)
	}
	for _, f := range den {
		walk(f)
	}
	return factors, nested
}

// ---- the integration ladder -------------------------------------------------------------

type epTerm struct {
	coef    epK
	tp      int
	g       ast.Expr
	laurent bool
	ek      int
}

type epLin struct {
	terms map[string]*epTerm
	order []string
}

func newEPLin() *epLin { return &epLin{terms: map[string]*epTerm{}} }

func (l *epLin) add(c *epCtx, coef epK, tp int, g ast.Expr, laurent bool, ek int) {
	if epIsZero(coef) {
		return
	}
	key := fmt.Sprintf("%d|%v|%d|", tp, laurent, ek)
	if g != nil {
		key += sfbpKey(g)
	}
	if t, ok := l.terms[key]; ok {
		t.coef = epAdd(t.coef, coef)
		return
	}
	l.terms[key] = &epTerm{coef: coef, tp: tp, g: g, laurent: laurent, ek: ek}
	l.order = append(l.order, key)
}

func (l *epLin) addScaled(c *epCtx, o *epLin, k epK) {
	for _, key := range o.order {
		t := o.terms[key]
		l.add(c, c.epMul(t.coef, k), t.tp, t.g, t.laurent, t.ek)
	}
}

type epEngine struct {
	r    *epReader
	lam  epK
	lamI epK
	memo map[string]*epLin
}

func epFact(n int) int64 {
	f := int64(1)
	for i := 2; i <= n; i++ {
		f *= int64(i)
	}
	return f
}

func (en *epEngine) zAST(rho epK) ast.Expr {
	c := en.r.ctx
	return ast.NewMul(c.toAST(c.epInv(rho)), cloneExprAST(en.r.eAST))
}

func (en *epEngine) liAST(s int, rho epK) ast.Expr {
	z := en.zAST(rho)
	if s == 1 {
		return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewLog(ast.NewSub(ast.NewNumberLiteral(big.NewRat(1, 1)), z))}
	}
	return ast.NewCall("polylog", ast.NewNumberLiteral(big.NewRat(int64(s), 1)), z)
}

// laurentTerm adds int T^m E^k dT times coef.
func (en *epEngine) laurentTerm(out *epLin, coef epK, m, k int) {
	c := en.r.ctx
	if k == 0 {
		out.add(c, c.epMul(coef, c.epInv(epIntK(int64(m+1)))), m+1, nil, true, 0)
		return
	}
	kl := c.epMul(epIntK(int64(k)), en.lam)
	klI := c.epInv(kl)
	pw := klI
	for j := 0; j <= m; j++ {
		sign := int64(1)
		if j%2 == 1 {
			sign = -1
		}
		ff := epFact(m) / epFact(m-j)
		term := c.epMul(coef, c.epMul(epIntK(sign*ff), pw))
		out.add(c, term, m-j, en.ePow(k), true, k)
		pw = c.epMul(pw, klI)
	}
}

func (en *epEngine) ePow(k int) ast.Expr {
	if k == 1 {
		return cloneExprAST(en.r.eAST)
	}
	return ast.NewPower(cloneExprAST(en.r.eAST), ast.NewNumberLiteral(big.NewRat(int64(k), 1)))
}

// b1 is int T^m E/(E - rho) dT.
func (en *epEngine) b1(m int, rho epK) *epLin {
	c := en.r.ctx
	out := newEPLin()
	out.add(c, en.lamI, m, ast.NewLog(ast.NewSub(ast.NewNumberLiteral(big.NewRat(1, 1)), en.zAST(rho))), false, 0)
	for k := 0; k <= m-1; k++ {
		sign := int64(1)
		if k%2 == 1 {
			sign = -1
		}
		ff := epFact(m-1) / epFact(m-1-k)
		coef := c.epMul(epIntK(sign*int64(m)*ff), c.epPowInt(en.lamI, k+2))
		if k+2 >= 2 {
			out.add(c, coef, m-1-k, en.liAST(2+k, rho), false, 0)
		}
	}
	return out
}

// pole is int T^m (E - rho)^-j dT.
func (en *epEngine) pole(m int, rho epK, j int) *epLin {
	c := en.r.ctx
	key := fmt.Sprintf("%d|%d|%s", m, j, sfbpKey(c.toAST(rho)))
	if l, ok := en.memo[key]; ok {
		return l
	}
	rhoI := c.epInv(rho)
	out := newEPLin()
	if j == 1 {
		out.addScaled(c, en.b1(m, rho), rhoI)
		out.add(c, epNeg(c.epMul(rhoI, c.epInv(epIntK(int64(m+1))))), m+1, nil, true, 0)
	} else {
		k1 := epNeg(c.epInv(c.epMul(epIntK(int64(j-1)), c.epMul(en.lam, rho))))
		g := ast.NewPower(ast.NewAdd(cloneExprAST(en.r.eAST), c.toAST(epNeg(rho))), ast.NewNumberLiteral(big.NewRat(int64(1-j), 1)))
		out.add(c, k1, m, g, false, 0)
		if m > 0 {
			out.addScaled(c, en.pole(m-1, rho, j-1), epNeg(c.epMul(k1, epIntK(int64(m)))))
		}
		out.addScaled(c, en.pole(m, rho, j-1), epNeg(rhoI))
	}
	en.memo[key] = out
	return out
}

// integrate computes int V dT as a linear combination of basis functions.
func (en *epEngine) integrate(v epV) *epLin {
	c := en.r.ctx
	out := newEPLin()
	// The three maps are walked by descending key: epLin keeps insertion order, so Go's random map
	// order would otherwise permute the summands of the answer from run to run. The value is the same
	// either way, but the cost of verifying it is not (RUBI 5.6 acsc(a+b*x)/x^5: 19 s or 62 s for two
	// orders of the same 16 terms, a PASS / VERIFY-TIMEOUT flip under load).
	for _, m := range epSortedKeys(v) {
		pf := c.partialFractions(v[m])
		for _, k := range epSortedKeys(pf.laurent) {
			en.laurentTerm(out, pf.laurent[k], m, k)
		}
		for _, p := range pf.poles {
			for _, j := range epSortedKeys(p.parts) {
				out.addScaled(c, en.pole(m, p.root, j), p.parts[j])
			}
		}
	}
	return out
}

// epSortedKeys returns the keys of an int-keyed map in descending order.
func epSortedKeys[V any](m map[int]V) []int {
	keys := make([]int, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Sort(sort.Reverse(sort.IntSlice(keys)))
	return keys
}

// linToV converts a purely Laurent combination back to a polynomial in T over the rational functions.
func (en *epEngine) linToV(l *epLin) epV {
	c := en.r.ctx
	out := epV{}
	for _, key := range l.order {
		t := l.terms[key]
		if !t.laurent {
			epFail("antiderivative is not Laurent in E")
		}
		out = c.vAdd(out, epV{t.tp: c.eratScale(c.eratE(t.ek), t.coef)})
	}
	return out
}

func (en *epEngine) linToAST(l *epLin, scale epK) ast.Expr {
	c := en.r.ctx
	var out ast.Expr
	for _, key := range l.order {
		t := l.terms[key]
		coef := c.epMul(t.coef, scale)
		if epIsZero(coef) {
			continue
		}
		var term ast.Expr = c.toAST(coef)
		if t.tp > 0 {
			term = ast.NewMul(term, ast.NewPower(ast.NewVar(epTName), ast.NewNumberLiteral(big.NewRat(int64(t.tp), 1))))
		}
		if t.g != nil {
			term = ast.NewMul(term, cloneExprAST(t.g))
		}
		if out == nil {
			out = term
		} else {
			out = ast.NewAdd(out, term)
		}
	}
	if out == nil {
		return ast.NewNumberLiteral(new(big.Rat))
	}
	return out
}

// ---- driver --------------------------------------------------------------------------------

func epFlattenMul(e ast.Expr, num, den *[]ast.Expr) {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			epFlattenMul(n.Left, num, den)
			epFlattenMul(n.Right, num, den)
			return
		case ast.BinaryDiv:
			epFlattenMul(n.Left, num, den)
			epFlattenMul(n.Right, den, num)
			return
		}
	}
	*num = append(*num, e)
}

// epSplitLog separates the single x-dependent log call factor of a product.
func epSplitLog(e ast.Expr, variable string) (rest ast.Expr, logCall *ast.CallExpr) {
	var num, den []ast.Expr
	epFlattenMul(e, &num, &den)
	var keep []ast.Expr
	for _, f := range num {
		if name, c := epCallName(f); name == "log" && len(c.Args) == 1 && containsVariable(c, variable) {
			if logCall != nil {
				epFail("two logarithms")
			}
			logCall = c
			continue
		}
		keep = append(keep, f)
	}
	for _, f := range den {
		if containsVariable(f, variable) {
			if _, ok := epContainsLog(f); ok {
				epFail("logarithm in a denominator")
			}
		}
	}
	if logCall == nil {
		return e, nil
	}
	var out ast.Expr = ast.NewNumberLiteral(big.NewRat(1, 1))
	for _, f := range keep {
		out = ast.NewMul(out, f)
	}
	for _, f := range den {
		out = ast.NewDiv(out, f)
	}
	return out, logCall
}

func epContainsLog(e ast.Expr) (*ast.CallExpr, bool) {
	switch n := e.(type) {
	case *ast.CallExpr:
		if name, _ := epCallName(n); name == "log" {
			return n, true
		}
		for _, a := range n.Args {
			if c, ok := epContainsLog(a); ok {
				return c, true
			}
		}
	case *ast.BinaryExpr:
		if c, ok := epContainsLog(n.Left); ok {
			return c, true
		}
		return epContainsLog(n.Right)
	case *ast.UnaryExpr:
		return epContainsLog(n.Expr)
	}
	return nil, false
}

// expPolylogCore integrates expr in the variable; the answer is an AST in the variable.
func expPolylogCore(expr ast.Expr, variable string) (ast.Expr, bool) {
	expr = sfbpNormalForm(cloneExprAST(expr), variable)
	ctx := newEPCtx()
	r := &epReader{ctx: ctx, variable: variable}
	rest, logCall := epSplitLog(expr, variable)
	scanExpr := expr
	if logCall != nil {
		factors, nested := epScanFactors(logCall.Args[0], variable)
		r.nested = nested
		scanExpr = rest
		for _, f := range factors {
			scanExpr = ast.NewMul(scanExpr, f)
		}
	}
	r.setup(scanExpr)
	en := &epEngine{r: r, lam: r.lamT, lamI: ctx.epInv(r.lamT), memo: map[string]*epLin{}}
	fInv := ctx.epInv(r.tF)
	var answer ast.Expr
	if logCall == nil {
		answer = en.linToAST(en.integrate(r.read(expr)), fInv)
	} else {
		g := r.read(rest)
		s := en.integrate(g)
		sV := en.linToV(s)
		du := r.logDeriv(logCall.Args[0])
		tail := en.integrate(ctx.vMul(sV, du))
		answer = ast.NewSub(ast.NewMul(en.linToAST(s, fInv), cloneExprAST(logCall)),
			en.linToAST(tail, fInv))
		if len(r.extras) > 0 {
			sAST := substituteSymbolAST(en.polyOnlyAST(s), epTName, cloneExprAST(r.tAST))
			params := extractSymbolicParams(expr, variable)
			eng := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
			for _, extra := range r.extras {
				integrand := ast.NewMul(cloneExprAST(sAST), extra)
				piece, ok := eng.innerIntegral(eng.tidy(integrand))
				if !ok {
					epFail("nested request declined")
				}
				answer = ast.NewSub(answer, ast.NewMul(ctx.toAST(fInv), epLiPowerToEi(piece, variable)))
			}
		}
	}
	tReal := cloneExprAST(r.tAST)
	answer = substituteSymbolAST(answer, epTName, tReal)
	return answer, true
}

// polyOnlyAST prints a combination that is a polynomial in T (no E, no special functions).
func (en *epEngine) polyOnlyAST(l *epLin) ast.Expr {
	for _, key := range l.order {
		t := l.terms[key]
		if !t.laurent || t.ek != 0 {
			epFail("antiderivative has exponential terms; the nested request needs a polynomial")
		}
	}
	return en.linToAST(l, epIntK(1))
}

func epRun(f func() (ast.Expr, bool)) (out ast.Expr, ok bool) {
	defer func() {
		if rec := recover(); rec != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "exp-polylog decline: %v\n", rec)
			}
			out, ok = nil, false
		}
	}()
	return f()
}

// expPolylogAnswer is the route; see the file comment.
func expPolylogAnswer(expr ast.Expr, variable string) (string, bool) {
	if ans, ok := expPolylogAnswerOnce(expr, variable); ok {
		return ans, true
	}
	// Every circular or hyperbolic call in an even power: in E = exp(u) the denominator of x/(a+b*sinh(x)^2) is
	// a quartic, in exp(2u) a quadratic (RUBI 6.1.3, 6.2.4, batch 25). epDoubleAngle writes the same function
	// through the double argument.
	if doubled, ok := epDoubleAngle(expr, variable); ok {
		return expPolylogAnswerOnce(doubled, variable)
	}
	return "", false
}

// epDoubleAngle rewrites an integrand whose circular and hyperbolic calls all occur in even integer powers
// through the double argument (NIST Handbook 4.35.18-4.35.19 and 4.21.18-4.21.19 with 4.28/4.14 for the
// quotients):
//
//	sinh(u)^2 = (cosh(2u)-1)/2,   cosh(u)^2 = (cosh(2u)+1)/2,   sin(u)^2 = (1-cos(2u))/2,   cos(u)^2 = (1+cos(2u))/2,
//
// and tanh^2, coth^2, sech^2, csch^2, tan^2, cot^2, sec^2, csc^2 as the quotients of these. Identities of
// values, so the integrand is unchanged; ok=false when some call occurs otherwise.
func epDoubleAngle(expr ast.Expr, variable string) (ast.Expr, bool) {
	two := func() ast.Expr { return ast.NewNumberLiteral(big.NewRat(2, 1)) }
	one := func() ast.Expr { return ast.NewNumberLiteral(big.NewRat(1, 1)) }
	square := func(name string, u ast.Expr) (ast.Expr, bool) {
		d := ast.NewMul(two(), cloneExprAST(u))
		ch, c := ast.NewCall("cosh", d), ast.NewCall("cos", cloneExprAST(d))
		switch name {
		case "sinh":
			return ast.NewDiv(ast.NewSub(ch, one()), two()), true
		case "cosh":
			return ast.NewDiv(ast.NewAdd(ch, one()), two()), true
		case "tanh":
			return ast.NewDiv(ast.NewSub(ch, one()), ast.NewAdd(cloneExprAST(ch), one())), true
		case "coth":
			return ast.NewDiv(ast.NewAdd(ch, one()), ast.NewSub(cloneExprAST(ch), one())), true
		case "sech":
			return ast.NewDiv(two(), ast.NewAdd(ch, one())), true
		case "csch":
			return ast.NewDiv(two(), ast.NewSub(ch, one())), true
		case "sin":
			return ast.NewDiv(ast.NewSub(one(), c), two()), true
		case "cos":
			return ast.NewDiv(ast.NewAdd(one(), c), two()), true
		case "tan":
			return ast.NewDiv(ast.NewSub(one(), c), ast.NewAdd(one(), cloneExprAST(c))), true
		case "cot":
			return ast.NewDiv(ast.NewAdd(one(), c), ast.NewSub(one(), cloneExprAST(c))), true
		case "sec":
			return ast.NewDiv(two(), ast.NewAdd(one(), c)), true
		case "csc":
			return ast.NewDiv(two(), ast.NewSub(one(), c)), true
		}
		return nil, false
	}
	found, ok := false, true
	var walk func(e ast.Expr) ast.Expr
	walk = func(e ast.Expr) ast.Expr {
		if !ok {
			return e
		}
		switch n := e.(type) {
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow {
				if c, isCall := n.Left.(*ast.CallExpr); isCall && c.Callee != nil && len(c.Args) == 1 && containsVariable(c, variable) {
					name, _ := epCallName(c)
					if k, isInt := sfbpSmallInteger(n.Right); isInt && k%2 == 0 && k != 0 && containsVariable(c.Args[0], variable) {
						if sq, okS := square(name, c.Args[0]); okS {
							found = true
							if k == 2 {
								return sq
							}
							return ast.NewPower(sq, ast.NewInteger(big.NewInt(int64(k/2))))
						}
					}
				}
			}
			return &ast.BinaryExpr{Op: n.Op, Left: walk(n.Left), Right: walk(n.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: walk(n.Expr)}
		case *ast.CallExpr:
			name, _ := epCallName(n)
			if (epTrigNames[name] || epHypNames[name]) && containsVariable(n, variable) {
				ok = false // a circular or hyperbolic call outside an even power
				return e
			}
			args := make([]ast.Expr, len(n.Args))
			for i, a := range n.Args {
				args[i] = walk(a)
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}
		}
		return e
	}
	out := walk(expr)
	return out, ok && found
}

func expPolylogAnswerOnce(expr ast.Expr, variable string) (string, bool) {
	ans, ok := epRun(func() (ast.Expr, bool) {
		prepared, mult, okP := epPrepare(expr, variable)
		if !okP {
			return nil, false
		}
		out, okC := epPowerSubstitution(prepared, variable)
		if !okC {
			return nil, false
		}
		if mult != nil {
			out = substituteSymbolAST(out, epKappaName, mult)
		}
		return out, true
	})
	if !ok || ans == nil {
		return "", false
	}
	return strings.TrimSpace(formatExpr(epTidyAST(ans))), true
}

// expPolylogFallbackOutcome is the post-failure route of integrateExprPipeline.
func expPolylogFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	if !epQuickShape(parsed, variable) {
		return nil, false
	}
	answer, ok := expPolylogAnswer(parsed, variable)
	if !ok {
		// even trig content: an exact rewrite in trig functions of 2u (exp_polylog_double_angle.go). A
		// last-resort retry, so the outermost request only: inside other routes' inner requests it ran on
		// theta-images of RUBI 3.x log rows ((a+b*log(c*(d+e*x)^n))^2/(f+g*x)^(3/2): 372 s -> past 900 s).
		if routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
			return nil, false
		}
		rewritten, okR := trigDoubleAngleRewrite(parsed, variable)
		if !okR {
			return nil, false
		}
		if answer, ok = expPolylogAnswer(rewritten, variable); !ok {
			return nil, false
		}
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if ver.Certifies() {
		// Display only: the existing sfbp display (combined like terms, normalized arguments) is used when it
		// is strictly shorter AND the string it produces is itself certified against the original integrand.
		if pa, okP := sfbpParse(answer); okP {
			eng := &sfbpEngine{variable: variable, params: extractSymbolicParams(parsed, variable), inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
			if shorter := eng.display(pa); len(shorter) < len(answer) {
				if v2 := verifyHypergeometricAnswerByComplexAD(expr, shorter, variable); v2.Certifies() {
					answer, ver = shorter, v2
				}
			}
		}
	}
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "exp-polylog not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	reason := "Polynomial in x times a rational function of E = exp(u), integrated by partial fractions in E and the polylogarithm ladder (NIST Handbook 25.12.1-25.12.2, 4.14, 4.28); the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "exp-polylog", "Exponential Polylogarithm Route", reason), true
}

// epQuickShape declines at once what cannot be this class: no circular, hyperbolic or exponential call
// of the variable, or no variable at all.
func epQuickShape(e ast.Expr, variable string) bool {
	if !containsVariable(e, variable) {
		return false
	}
	found := false
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow && containsVariable(v.Right, variable) {
				found = true
			}
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			name, _ := epCallName(v)
			if (epTrigNames[name] || epHypNames[name] || name == "exp") && containsVariable(v, variable) {
				found = true
			}
			for _, a := range v.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return found
}

// epLiPowerToEi rewrites li(x^k), k a positive integer, as Ei(k*log(x)). Both have the derivative
// x^(k-1)/log(x) on the real axis, but only the second keeps it at complex x where log(x^k) differs from
// k*log(x) by a locally constant multiple of 2*pi*i: d/dx Ei(k*log x) = exp(k*log x)/(k*log x)*k/x
// = x^k/(x*log x) with exp(k*log x) = x^k exactly.
func epLiPowerToEi(e ast.Expr, variable string) ast.Expr {
	switch n := e.(type) {
	case *ast.CallExpr:
		if name, c := epCallName(n); name == "li" && len(c.Args) == 1 {
			if b, ok := c.Args[0].(*ast.BinaryExpr); ok && b.Op == ast.BinaryPow {
				if sy, okS := b.Left.(*ast.Symbol); okS && sy.Name == variable {
					if k, okK := epIntExponent(b.Right); okK && k > 0 {
						return ast.NewCall("Ei", ast.NewMul(ast.NewNumberLiteral(big.NewRat(int64(k), 1)), ast.NewLog(ast.NewVar(variable))))
					}
				}
			}
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = epLiPowerToEi(a, variable)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: epLiPowerToEi(n.Left, variable), Right: epLiPowerToEi(n.Right, variable)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: epLiPowerToEi(n.Expr, variable)}
	}
	return e
}
