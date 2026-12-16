package polynomial

// Powers of an affine form times powers of an inverse function composed with its own function
// (RUBI 7.3.5 and 7.4.1, batch 26 family C):
//
//	atanh(tanh(a+b*x))^n/x,  x^m*acoth(tanh(a+b*x))^n,  (e+f*x)^m*arctan(cot(a+b*x))^n.
//
// SETTING. Let w = G(F(u)) with u affine in x, where G' = +-1/F' after the composition, so that
// D w = b is a nonzero CONSTANT (NIST Handbook 4.38.11, 4.38.14 with 4.34.3, 4.34.6: D atanh(g) =
// D acoth(g) = D g/(1-g^2), D tanh = 1-tanh^2, D coth = 1-coth^2; and 4.24.9, 4.24.12 with 4.20.3, 4.20.6
// for arctan, arccot of tan, cot). w is NOT a + b*x: it differs from it by a locally constant term, so
// w is kept as the user's call. With T = e + f*x and beta = b/f = D_T w, the function
//
//	k = beta*T - w            is locally constant (D k = 0),      and   1 + w/k = beta*T/k.
//
// For exponents m and n (n != -1), by NIST 15.5.4 at c = n+2 and 15.4.6,
//
//	d/dw [ w^(n+1)/(n+1) * F(-m, n+1; n+2; -w/k) ] = w^n*(1 + w/k)^m,
//
// and T^m*(beta*T/k)^(-m) is locally constant (its logarithmic derivative is m/T - m/T = 0). Hence
//
//	int T^m*w^n dx = T^m*(beta*T/k)^(-m) * w^(n+1)*F(-m, n+1; n+2; -w/k)/(b*(n+1)),
//
// on every branch, for symbolic m and n as well. The answer is certified against the ORIGINAL integrand
// by complex AD; a decline is "not handled", never a verdict.

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// icapSign is D G(F(u))/D u for the inverse call G over the call F.
var icapSign = map[string]map[string]int64{
	"atanh":   {"tanh": 1, "coth": 1},
	"arctanh": {"tanh": 1, "coth": 1},
	"acoth":   {"tanh": 1, "coth": 1},
	"arccoth": {"tanh": 1, "coth": 1},
	"atan":    {"tan": 1, "cot": -1},
	"arctan":  {"tan": 1, "cot": -1},
	"acot":    {"tan": -1, "cot": 1},
	"arccot":  {"tan": -1, "cot": 1},
}

// icapCall reads w = G(F(u)), u affine in the variable, and returns b = D w.
func icapCall(e ast.Expr, variable string) (b ast.Expr, ok bool) {
	outer, c := epCallName(e)
	if c == nil || len(c.Args) != 1 || icapSign[outer] == nil {
		return nil, false
	}
	inner, ci := epCallName(c.Args[0])
	if ci == nil || len(ci.Args) != 1 {
		return nil, false
	}
	sign, known := icapSign[outer][inner]
	if !known {
		return nil, false
	}
	slope, _, okA := invTrigAffine(ci.Args[0], variable)
	if !okA {
		return nil, false
	}
	return ast.NewMul(ast.NewInteger(big.NewInt(sign)), slope), true
}

type icapShape struct {
	constant ast.Expr // x-free factor
	t        ast.Expr // the affine base T, nil when there is none
	m, n     ast.Expr // exponents of T and w
	w        ast.Expr // the call
	b        ast.Expr // D w
}

// icapRead reads constant * T^m * w^n from a product.
func icapRead(e ast.Expr, variable string) (*icapShape, bool) {
	var num, den []ast.Expr
	epFlattenMul(e, &num, &den)
	sh := &icapShape{constant: sfbpOne(), m: sfbpZero(), n: sfbpZero()}
	take := func(f ast.Expr, sign int64) bool {
		if u, isU := f.(*ast.UnaryExpr); isU && u.Op == ast.UnaryMinus {
			sh.constant = sfbpNegate(sh.constant)
			f = u.Expr
		}
		if !containsVariable(f, variable) {
			if sign > 0 {
				sh.constant = ast.NewMul(sh.constant, f)
			} else {
				sh.constant = ast.NewDiv(sh.constant, f)
			}
			return true
		}
		base, exp := f, ast.Expr(sfbpOne())
		if p, isP := f.(*ast.BinaryExpr); isP && p.Op == ast.BinaryPow && !containsVariable(p.Right, variable) {
			base, exp = p.Left, p.Right
		}
		if sign < 0 {
			exp = sfbpNegate(exp)
		}
		if b, isW := icapCall(base, variable); isW {
			if sh.w != nil && sfbpKey(sh.w) != sfbpKey(base) {
				return false
			}
			sh.w, sh.b, sh.n = base, b, ast.NewAdd(sh.n, exp)
			return true
		}
		if _, _, affine := invTrigAffine(base, variable); !affine {
			return false
		}
		if sh.t != nil && sfbpKey(sh.t) != sfbpKey(base) {
			return false
		}
		sh.t, sh.m = base, ast.NewAdd(sh.m, exp)
		return true
	}
	for _, f := range num {
		if !take(f, 1) {
			return nil, false
		}
	}
	for _, f := range den {
		if !take(f, -1) {
			return nil, false
		}
	}
	return sh, sh.w != nil
}

// icapAnswer is the route; see the file comment.
func icapAnswer(expr ast.Expr, variable string, params []string) (string, bool) {
	sh, ok := icapRead(expr, variable)
	if !ok {
		return "", false
	}
	eng := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	n := sfbpCanonicalOrder(sh.n)
	m := sfbpCanonicalOrder(sh.m)
	n1 := sfbpCanonicalOrder(ast.NewAdd(cloneExprAST(n), sfbpOne()))
	if sfbpIsZero(n1) || sfbpIsZero(eng.tidy(cloneExprAST(sh.b))) {
		return "", false
	}
	t := sh.t
	if t == nil {
		t = ast.NewVar(variable)
	}
	f, _, okA := invTrigAffine(t, variable)
	if !okA {
		return "", false
	}
	b := eng.tidy(cloneExprAST(sh.b))
	beta := eng.tidy(ast.NewDiv(cloneExprAST(b), f))
	w := sh.w
	k := ast.NewSub(ast.NewMul(cloneExprAST(beta), cloneExprAST(t)), cloneExprAST(w))
	z := sfbpNegate(ast.NewDiv(cloneExprAST(w), cloneExprAST(k)))
	hyper := fmt.Sprintf("Hypergeometric2F1(%s,%s,%s,%s)", sfbpKey(sfbpCanonicalOrder(sfbpNegate(cloneExprAST(m)))),
		sfbpKey(n1), sfbpKey(sfbpCanonicalOrder(ast.NewAdd(cloneExprAST(n1), sfbpOne()))), sfbpKey(z))
	unit := "1"
	if !sfbpIsZero(m) {
		ratio := ast.NewDiv(ast.NewMul(cloneExprAST(beta), cloneExprAST(t)), cloneExprAST(k))
		unit = fmt.Sprintf("(%s)^(%s)*(%s)^(-(%s))", sfbpKey(t), sfbpKey(m), sfbpKey(ratio), sfbpKey(m))
	}
	answer := fmt.Sprintf("%s*(%s)^(%s)*%s/((%s)*(%s))", unit, sfbpKey(w), sfbpKey(n1), hyper, sfbpKey(b), sfbpKey(n1))
	if c := eng.tidy(cloneExprAST(sh.constant)); sfbpKey(c) != "1" {
		answer = "(" + sfbpKey(c) + ")*" + answer
	}
	answer = strings.TrimPrefix(answer, "1*")
	if _, okP := sfbpParse(answer); !okP {
		return "", false
	}
	return answer, true
}

func icapRun(parsed ast.Expr, variable string, params []string) (answer string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "inverse-composition-affine-power panic: %v\n", r)
			}
			answer, ok = "", false
		}
	}()
	return icapAnswer(parsed, variable, params)
}

// icapQuickShape reports a call G(F(u)) of the table somewhere in e.
func icapQuickShape(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		return icapQuickShape(n.Left, variable) || icapQuickShape(n.Right, variable)
	case *ast.UnaryExpr:
		return icapQuickShape(n.Expr, variable)
	case *ast.CallExpr:
		_, ok := icapCall(n, variable)
		return ok
	}
	return false
}

// inverseCompositionAffinePowerFallbackOutcome is the post-failure route of integrateExprPipeline.
func inverseCompositionAffinePowerFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	if !strings.Contains(expr, "(") {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !icapQuickShape(parsed, variable) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	answer, ok := icapRun(parsed, variable, params)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "inverse-composition-affine-power not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	if real, why := ihRealAxisAccept(expr, answer, variable, ihRouteParams(opts, parsed, variable)); !real {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "%s declined on the real axis for %q: %s\n", "inverse-composition-affine-power", expr, why)
		}
		return nil, false
	}
	reason := "w = G(F(u)) has the constant derivative b, so k = b*T/f - w is locally constant and T^m*w^n is w^n*(1+w/k)^m up to a locally constant factor; integrated in w by NIST Handbook 15.5.4 and 15.4.6; the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "inverse-composition-affine-power", "Inverse Composition Power Route", reason), true
}
