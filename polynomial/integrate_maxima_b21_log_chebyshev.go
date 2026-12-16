package polynomial

// P(x)*(d+e*x^p)^q*(a+b*log(c*x^n)) when the binomial weight has an ELEMENTARY antiderivative (RUBI batch 21,
// Maxima 3.1): (d+e/x^(1/(1+q)))^q*(a+b*log(c*x^n)),  (f*x)^(-1-(1+q)*r)*(d+e*x^r)^q*(a+b*log(c*x^n)).
//
// THE CLASS. W = K * P(x) * B^q with B = d + e*x^p, K and d, e, p, q free of x, and P a product of monomial
// powers (k_i*x)^(m_i) with total exponent M. Put S = (M+1) + (q+1)*p. Then, for principal powers,
//
//	d/dx [ x*P*B^(q+1) ] = P*B^q * ( (M+1)*(d + e*x^p) + (q+1)*p*e*x^p ) = P*B^q * ( (M+1)*d + e*x^p*S ),
//
// because D(k x)^m = m (k x)^m / x and D B^(q+1) = (q+1) B^q e p x^(p-1) (chain and product rules; Bronstein,
// Symbolic Integration I, Lemma 3.2.2). This is Chebyshev's elementary case (M+1)/p + q + 1 = 0. When S = 0
// (decided exactly over Q(params)),
//
//	V = int W dx = K * x*P*B^(q+1) / ((M+1)*d).
//
// BY PARTS onto L = a/b + log(c*x^n), kept as the user wrote it (D L = n/x; log(c x^n) = log c + n log x only
// up to a locally constant term: Corless-Jeffrey, The Unwinding Number, eq. (5)):
//
//	int W*(a + b L) dx = V*(a + b L) - b * int V * (D L) dx,
//
// and V*(D L) is again a product of a monomial power and a power of B, integrated by the symbolic-binomial
// 2F1 builder (sfbpSymbolicBinomialSpecial; NIST Handbook 15.2.1, 15.4.6, with the locally constant unit
// carried as written). The answer is certified against the ORIGINAL integrand by complex AD and on the real
// axis. A POST-FAILURE fallback for the outermost request only; a decline is "not handled".

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// lcwBinomial reads B = d + e*x^p (e/x^s allowed): the x-free term d, and e, p.
func lcwBinomial(e ast.Expr, variable string) (d, ee, p ast.Expr, ok bool) {
	ebin, okB := ebReadBinomialRaw(e, variable)
	if !okB {
		return nil, nil, nil, false
	}
	var num, den []ast.Expr
	epFlattenMul(ebin.dep, &num, &den)
	var power ast.Expr
	coef := ast.Expr(ebOne())
	for _, f := range num {
		if !containsVariable(f, variable) {
			coef = ast.NewMul(coef, cloneExprAST(f))
			continue
		}
		if power != nil {
			return nil, nil, nil, false
		}
		pw, okP := lcwXPower(f, variable)
		if !okP {
			return nil, nil, nil, false
		}
		power = pw
	}
	for _, f := range den {
		if !containsVariable(f, variable) {
			coef = ast.NewDiv(coef, cloneExprAST(f))
			continue
		}
		if power != nil {
			return nil, nil, nil, false
		}
		pw, okP := lcwXPower(f, variable)
		if !okP {
			return nil, nil, nil, false
		}
		power = ebNeg(pw)
	}
	if power == nil {
		return nil, nil, nil, false
	}
	if ebin.depSign < 0 {
		coef = ebNeg(coef)
	}
	return ebin.free, coef, power, true
}

// lcwXPower reads x or x^s (s free of x) as the exponent.
func lcwXPower(f ast.Expr, variable string) (ast.Expr, bool) {
	if s, ok := f.(*ast.Symbol); ok && s.Name == variable {
		return ebOne(), true
	}
	if b, ok := f.(*ast.BinaryExpr); ok && b.Op == ast.BinaryPow && !containsVariable(b.Right, variable) {
		if s, okS := b.Left.(*ast.Symbol); okS && s.Name == variable {
			return cloneExprAST(b.Right), true
		}
	}
	return nil, false
}

// lcwMonomialExponent reads (k*x)^m, x^m, x, k*x as the exponent m (an AST); ok=false for anything else.
func lcwMonomialExponent(f ast.Expr, variable string) (ast.Expr, bool) {
	if trigChartIsScaledVariable(f, variable) {
		return ebOne(), true
	}
	if b, ok := f.(*ast.BinaryExpr); ok && b.Op == ast.BinaryPow && !containsVariable(b.Right, variable) && trigChartIsScaledVariable(b.Left, variable) {
		return cloneExprAST(b.Right), true
	}
	return nil, false
}

type lcwWeight struct {
	consts, monos []ast.Expr
	monoExp       ast.Expr // M
	d, e, p, q    ast.Expr
	binomial      ast.Expr // B as written
}

// lcwRead splits R into constants, monomial powers and ONE binomial power.
func lcwRead(r ast.Expr, variable string) (*lcwWeight, bool) {
	var num, den []ast.Expr
	epFlattenMul(r, &num, &den)
	w := &lcwWeight{monoExp: ebZero()}
	for part, list := range [][]ast.Expr{num, den} {
		for _, f := range list {
			if !containsVariable(f, variable) {
				if part == 0 {
					w.consts = append(w.consts, f)
				} else {
					w.consts = append(w.consts, ast.NewDiv(ebOne(), cloneExprAST(f)))
				}
				continue
			}
			if m, ok := lcwMonomialExponent(f, variable); ok {
				w.monos = append(w.monos, powerOrInverse(f, part))
				if part == 1 {
					m = ebNeg(m)
				}
				w.monoExp = ast.NewAdd(w.monoExp, m)
				continue
			}
			base, q := f, ast.Expr(ebOne())
			if bp, ok := f.(*ast.BinaryExpr); ok && bp.Op == ast.BinaryPow && !containsVariable(bp.Right, variable) {
				base, q = bp.Left, bp.Right
			}
			d, e, p, ok := lcwBinomial(base, variable)
			if !ok || w.binomial != nil {
				return nil, false
			}
			if part == 1 {
				q = ebNeg(q)
			}
			w.d, w.e, w.p, w.q, w.binomial = d, e, p, q, base
		}
	}
	return w, w.binomial != nil
}

func powerOrInverse(f ast.Expr, part int) ast.Expr {
	if part == 0 {
		return cloneExprAST(f)
	}
	return ast.NewDiv(ebOne(), cloneExprAST(f))
}

func ebZero() ast.Expr { return ast.NewNumberLiteral(big.NewRat(0, 1)) }

func lcwProduct(list []ast.Expr) ast.Expr {
	out := ebOne()
	for _, f := range list {
		out = ast.NewMul(out, cloneExprAST(f))
	}
	return out
}

// lcwAnswer assembles V*(a/b + log) - int V*D(log) for the class of the file comment.
func lcwAnswer(parsed ast.Expr, variable string, params []string) (string, bool) {
	shape, ok := matchLogPowerByParts(parsed, variable)
	if !ok || shape.s != 1 {
		return "", false
	}
	w, ok := lcwRead(shape.r, variable)
	if !ok {
		return "", false
	}
	g := func(e ast.Expr) string { return "(" + strings.TrimSpace(formatExpr(e)) + ")" }
	chebyshev := "(" + g(w.monoExp) + "+1)+(" + g(w.q) + "+1)*" + g(w.p)
	if !radicalStringIsZero(chebyshev) {
		lpDebug("log-chebyshev: (M+1)+(q+1)p = %s is not identically 0", chebyshev)
		return "", false
	}
	if radicalStringIsZero(g(w.d)) || radicalStringIsZero("("+g(w.monoExp)+"+1)") {
		return "", false
	}
	x := ast.NewVar(variable)
	qPlus := ast.NewAdd(cloneExprAST(w.q), ebOne())
	num := ast.NewMul(ast.NewMul(lcwProduct(w.consts), lcwProduct(w.monos)),
		ast.NewMul(x, ast.NewPower(cloneExprAST(w.binomial), qPlus)))
	v := ast.NewDiv(num, ast.NewMul(ast.NewAdd(cloneExprAST(w.monoExp), ebOne()), cloneExprAST(w.d)))
	logAST, errs := parser.Parse(shape.logKey)
	if len(errs) > 0 || logAST == nil {
		return "", false
	}
	du, okD := sfbpParse(computeDerivative(logAST, variable))
	if !okD {
		return "", false
	}
	eng := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	// B = d + e/x^s is read as d + e*x^(-s) (the same value) for the binomial builders.
	bStd := ast.NewAdd(cloneExprAST(w.d), ast.NewMul(cloneExprAST(w.e), ast.NewPower(x, cloneExprAST(w.p))))
	vStd := ast.NewDiv(ast.NewMul(ast.NewMul(lcwProduct(w.consts), lcwProduct(w.monos)),
		ast.NewMul(cloneExprAST(x), ast.NewPower(bStd, cloneExprAST(qPlus)))), ast.NewMul(ast.NewAdd(cloneExprAST(w.monoExp), ebOne()), cloneExprAST(w.d)))
	rawTail := ast.NewMul(vStd, du)
	tail, okT := elpIntegratePower(eng.tidy(cloneExprAST(rawTail)), variable)
	if !okT {
		tail, okT = elpIntegratePower(rawTail, variable)
	}
	if !okT || strings.TrimSpace(tail) == "" {
		lpDebug("log-chebyshev: tail declined: %s | %s", formatExpr(rawTail), formatExpr(eng.tidy(cloneExprAST(rawTail))))
		return "", false
	}
	lText := shape.logKey
	if shape.a != "0" {
		lText = "(" + shape.a + ")+" + shape.logKey
	}
	return g(v) + "*(" + lText + ")-(" + tail + ")", true
}

// logChebyshevFallbackOutcome is the post-failure route; see the file comment.
func logChebyshevFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if !strings.Contains(strings.ToLower(expr), "log(") {
		return nil, false
	}
	reason := "Chebyshev's elementary case (M+1)/p + q + 1 = 0: the binomial weight has the exact antiderivative x*P*B^(q+1)/((M+1)*d); by parts onto the user's logarithm, " +
		"the remainder a binomial power in the 2F1 form (NIST Handbook 15.2.1, 15.4.6). The answer was checked against the original integrand by complex AD and on the real axis."
	run := func(parsed ast.Expr, variable string, params []string) (answer string, ok bool) {
		defer func() {
			if r := recover(); r != nil {
				answer, ok = "", false
			}
		}()
		return lcwAnswer(parsed, variable, params)
	}
	out, ok := lpRouteOutcome(expr, variable, failed, opts, user, "log-chebyshev", run, "log-chebyshev", "Logarithm by Parts over a Chebyshev Binomial", reason)
	if os.Getenv("BL_PREEXACT_DECISIONS") != "" && !ok {
		fmt.Fprintf(os.Stderr, "log-chebyshev: no answer for %q\n", expr)
	}
	return out, ok
}
