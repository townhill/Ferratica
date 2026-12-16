package polynomial

// R(x) times a polynomial in atanh/acoth symbols (and log symbols), in logarithms and polylogarithms
// (RUBI 7.3.5 and 7.4.1, batch 26 family C):
//
//	acoth(a*x)^3/x,  acoth(c*x)^2/(d+e*x),  acoth(a+b*x)/(c+d*x^2),  (a+b*acoth(c+d*x))^2/(e+f*x)^2,
//	(a+b*acoth(c*x))*(d+e*log(f+g*x^2))/x.
//
// A call u = atanh(g) or u = acoth(g) of a rational g is, for the reduction of integrate_log_polylog.go,
// a symbol exactly like log(g): an opaque function, kept as the user wrote it, of which only the
// derivative is used. Both have the same derivative (NIST Handbook 4.38.11, 4.38.14)
//
//	D atanh(g) = D acoth(g) = D g/(1 - g^2) = (1/2)*D log((1+g)/(1-g)),
//
// a proper rational function with simple poles at the roots of g = 1 (residue -1/2) and g = -1 (residue
// +1/2) when g is affine or a Mobius function of x. The call is never rewritten into logarithms: atanh
// and acoth differ from (1/2)*log((1+g)/(1-g)) by a locally constant multiple of i*pi/2, and the two
// calls differ from each other in the same way (NIST 4.37.6, 4.37.9), so the same reduction serves both.
// The reduction is the one of integrate_log_polylog.go (by parts, the Li_2 pair function W, the ladder
// F_s in Li_(k+1) of a Mobius letter, NIST 25.12.1-25.12.2); powers u^p use the ladder up to weight p+1.
//
// The answer is certified against the ORIGINAL integrand by complex AD and accepted on the real axis by
// lpRealAxisAccept; a decline is "not handled", never a verdict.

import (
	"fmt"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// ihlpCallName reports the spellings of atanh and acoth, and of their circular counterparts arctan and
// arccot (ihlpCircularNames).
func ihlpCallName(name string) bool {
	n := strings.ToLower(strings.TrimSpace(name))
	return ihepNames[n] || ihlpCircularNames[n]
}

// ihlpCircularNames are arctan and arccot. For the reduction they are symbols exactly like atanh and
// acoth: only the derivative is read (NIST Handbook 4.24.7, 4.24.9),
//
//	D arctan(g) = -D arccot(g) = D g/(1 + g^2) = (i/2)*D log((1 - i*g)/(1 + i*g)),
//
// a proper rational function with simple poles at the roots of g = i (residue -i/2) and g = -i
// (residue +i/2) for an affine or Mobius g, over Q(params)(i). The calls are never rewritten into
// logarithms (they differ from (i/2)*log((1-i*g)/(1+i*g)) by a locally constant multiple of pi), so the
// by-parts reduction keeps the user's calls and no branch is chosen; the answer is certified against the
// original integrand (RUBI 5.3.4 (a+b*arctan(c*x))^p/(x^m*(d+e*x)), x^m*(a+b*arctan(c*x))/(d+e*x^2)^k).
var ihlpCircularNames = map[string]bool{"arctan": true, "atan": true, "arccot": true, "acot": true}

// ihlpSeedFactors decomposes 1/(1-g) and 1/(1+g) for a call atanh(g) or acoth(g) (1/(1-i*g) and 1/(1+i*g) for
// arctan(g) or arccot(g)) before its derivative
// D g/((1-g)*(1+g)) is decomposed. The results are discarded: the point is that the engine remembers the
// factors of 1-g and of 1+g with their roots (lpEngine.remember), so that their product, a quartic for a
// quadratic g such as a+b*t^2 that the factorizer does not split over Q(params), is recognised as a
// product of factors with known roots (lpEngine.candidateRoots).
func ihlpSeedFactors(e *lpEngine, call ast.Expr) {
	c, ok := call.(*ast.CallExpr)
	if !ok || c.Callee == nil || !ihlpCallName(c.Callee.Name) || len(c.Args) != 1 || !lpRationalInX(c.Args[0], e.variable) {
		return
	}
	// 1 +- g for atanh/acoth; 1 +- i*g for arctan/arccot, whose derivative is D g/((1-i*g)*(1+i*g)).
	unit := sfbpOne()
	if ihlpCircularNames[strings.ToLower(strings.TrimSpace(c.Callee.Name))] {
		unit = ast.NewVar("i")
	}
	for _, sign := range []int64{1, -1} {
		e.decompose(ast.NewDiv(sfbpOne(), ast.NewAdd(sfbpOne(), ast.NewMul(ast.NewMul(lpInt(sign), cloneExprAST(unit)), cloneExprAST(c.Args[0])))))
	}
}

// ihlpCombine is the virtual symbol u + kappa*v: an expression in the two calls with the letters of
// D u + kappa*D v (letters whose residues cancel are dropped).
func (e *lpEngine) ihlpCombine(u, v *lpSymbol, kappa ast.Expr) *lpSymbol {
	out := &lpSymbol{
		call: ast.NewAdd(cloneExprAST(u.call), ast.NewMul(cloneExprAST(kappa), cloneExprAST(v.call))),
		du:   ast.NewAdd(cloneExprAST(u.du), ast.NewMul(cloneExprAST(kappa), cloneExprAST(v.du))),
	}
	if u.duSum != nil && v.duSum != nil {
		out.duSum = ast.NewAdd(cloneExprAST(u.duSum), ast.NewMul(cloneExprAST(kappa), cloneExprAST(v.duSum)))
	}
	used := make([]bool, len(v.letters))
	add := func(beta, n, lin ast.Expr) {
		if n = e.tidy(n); !sfbpIsZero(n) {
			out.letters = append(out.letters, lpLetter{beta: beta, n: n, lin: lin})
		}
	}
	for _, lu := range u.letters {
		n := cloneExprAST(lu.n)
		for j, lv := range v.letters {
			if !used[j] && e.same(lu.beta, lv.beta) {
				used[j] = true
				n = ast.NewAdd(n, ast.NewMul(cloneExprAST(kappa), cloneExprAST(lv.n)))
			}
		}
		add(lu.beta, n, lu.lin)
	}
	for j, lv := range v.letters {
		if !used[j] {
			add(lv.beta, ast.NewMul(cloneExprAST(kappa), cloneExprAST(lv.n)), lv.lin)
		}
	}
	return out
}

// ihlpSquarePole is int A^2/(x-beta) dx for a (virtual) symbol A of one letter or of two letters of
// opposite residues: rule (d) of integrate_log_polylog.go with p = 2 (the ladder F_s, NIST 25.12.1-25.12.2).
func (e *lpEngine) ihlpSquarePole(sym *lpSymbol, pole *lpPole) (ast.Expr, bool) {
	a1, a2, n, ok := e.mobius(sym)
	if !ok {
		return nil, false
	}
	x := e.x()
	t := ast.Expr(ast.NewSub(cloneExprAST(x), cloneExprAST(a1)))
	if a2 != nil {
		t = ast.NewDiv(t, ast.NewSub(cloneExprAST(x), cloneExprAST(a2)))
	}
	var out ast.Expr
	switch {
	case e.same(pole.beta, a1):
		out = ast.NewDiv(ast.NewPower(cloneExprAST(sym.call), lpInt(3)), ast.NewMul(cloneExprAST(n), lpInt(3)))
	case a2 != nil && e.same(pole.beta, a2):
		// no dt/(t-tb) piece
	default:
		tb := ast.Expr(ast.NewSub(cloneExprAST(pole.beta), cloneExprAST(a1)))
		if a2 != nil {
			tb = ast.NewDiv(tb, ast.NewSub(cloneExprAST(pole.beta), cloneExprAST(a2)))
		}
		out = e.ladder(sym.call, 2, n, t, e.tidy(tb))
	}
	if a2 != nil {
		out = sfbpAdd2(out, sfbpNegate(e.ladder(sym.call, 2, n, t, sfbpOne())))
	}
	return out, out != nil
}

// ihlpProductPole is int u*v/(x-beta) dx for two DIFFERENT symbols that share a letter, when a constant
// kappa makes both A = u + kappa*v and B = u - kappa*v symbols of one letter or of two letters of opposite
// residues (u = acoth(c*x), v = log(1-c^2*x^2), kappa = 1/2: D A = 1/(x+1/c), D B = -1/(x-1/c)). Then
//
//	u*v = (A^2 - B^2)/(4*kappa)
//
// identically (A and B are the expressions u +- kappa*v in the user's calls, so no branch is chosen), and
// each square goes up the ladder. Anything else is declined: a product of two symbols over a foreign pole
// needs multiple polylogarithms in general.
func (e *lpEngine) ihlpProductPole(pole *lpPole, exps []int) (ast.Expr, bool) {
	var ks []int
	for k, p := range exps {
		if p > 1 {
			return nil, false
		}
		if p == 1 {
			ks = append(ks, k)
		}
	}
	if len(ks) != 2 {
		return nil, false
	}
	u, v := e.syms[ks[0]], e.syms[ks[1]]
	for _, lu := range u.letters {
		for _, lv := range v.letters {
			if !e.same(lu.beta, lv.beta) {
				continue
			}
			kappa := e.tidy(sfbpNegate(ast.NewDiv(cloneExprAST(lu.n), cloneExprAST(lv.n))))
			a, okA := e.ihlpSquarePole(e.ihlpCombine(u, v, kappa), pole)
			b, okB := e.ihlpSquarePole(e.ihlpCombine(u, v, e.tidy(sfbpNegate(cloneExprAST(kappa)))), pole)
			if okA && okB {
				return ast.NewDiv(ast.NewSub(a, b), ast.NewMul(lpInt(4), cloneExprAST(kappa))), true
			}
		}
	}
	return nil, false
}

// ihlpMentions reports an atanh/acoth call of the variable.
func ihlpMentions(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && ihlpCallName(n.Callee.Name) && containsVariable(n, variable) {
			return true
		}
		for _, a := range n.Args {
			if ihlpMentions(a, variable) {
				return true
			}
		}
	case *ast.BinaryExpr:
		return ihlpMentions(n.Left, variable) || ihlpMentions(n.Right, variable)
	case *ast.UnaryExpr:
		return ihlpMentions(n.Expr, variable)
	}
	return false
}

// ihlpCircularRationalFirst reports an integrand whose only calls of the variable are arctan/arccot of
// rational arguments, times a rational function of the variable. For these the reduction of this file is
// tried BEFORE the theta substitution (integrate_inverse_trig_substitution.go): the theta image of
// x*arctan(a+b*x)/(d+c*x) is a rational function of tan(t) over four parameters, whose partial fractions in
// exp(i*t) over Q(params)(i)(sqrt(Delta)) ran for minutes on multivariate gcds, while the reduction here
// works in x with the letters of D arctan(a+b*x) and answers in seconds (RUBI 5.3.3, batch 25).
func ihlpCircularRationalFirst(expr, variable string) bool {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return false
	}
	found := false
	var rational func(e ast.Expr) bool
	rational = func(e ast.Expr) bool {
		if !containsVariable(e, variable) {
			return true
		}
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && ihlpCircularNames[strings.ToLower(strings.TrimSpace(n.Callee.Name))] &&
				len(n.Args) == 1 && lpRationalInX(n.Args[0], variable) {
				found = true
				return true
			}
			return false
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow {
				k, ok := sfbpSmallInteger(n.Right)
				return ok && k >= -64 && k <= 64 && rational(n.Left)
			}
			return rational(n.Left) && rational(n.Right)
		case *ast.UnaryExpr:
			return rational(n.Expr)
		}
		return true
	}
	return rational(parsed) && found
}

// inverseHyperbolicLogPolylogFallbackOutcome is the post-failure route of integrateExprPipeline.
func inverseHyperbolicLogPolylogFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	// An integrand that also mentions a logarithm has been tried by logPolylogFallbackOutcome already.
	if len(errs) > 0 || parsed == nil || !ihlpMentions(parsed, variable) || lpMentionsLog(parsed, variable) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	var ver *VerificationResult
	answer, ok := lpExpandedRetry(parsed, variable, params, func(answer string) bool {
		ver = verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
		if !ver.Certifies() {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "inverse-hyperbolic-log-polylog not certified on %q: %s (%s)\n", expr, answer, ver.Details)
			}
			return false
		}
		if real, why := lpRealAxisAccept(expr, answer, variable); !real {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" || os.Getenv("BL_LP_DEBUG") != "" {
				fmt.Fprintf(os.Stderr, "inverse-hyperbolic-log-polylog declined on the real axis for %q: %s\n", expr, why)
			}
			return false
		}
		if real, why := ihRealAxisAccept(expr, answer, variable, ihRouteParams(opts, parsed, variable)); !real {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "%s declined on the real axis for %q: %s\n", "inverse-hyperbolic-log-polylog", expr, why)
			}
			return false
		}
		return true
	})
	if !ok {
		return nil, false
	}
	reason := "atanh/acoth calls kept as symbols with the derivative D g/(1-g^2) (NIST Handbook 4.38.11, 4.38.14), reduced by parts to polylogarithms (NIST 25.12.1-25.12.2); the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "inverse-hyperbolic-log-polylog", "Inverse Hyperbolic Polylogarithm Reduction", reason), true
}
