package polynomial

// sin(u)^n * cos(u)^e * (rational function of sin u with linear factors), n symbolic or fractional, e odd
// (RUBI 4.1.2.2 special parametric row sec^5 sin^n/(a+b sin)); and the cos mirror. Post-failure route,
// outermost request only.
//
// WHY THE EXISTING ROUTES DECLINE. integrate_trig_linear_chart.go reads at most ONE linear form besides 1 +- t
// with a non-integer exponent and no further integer-power form: sec^5 sin^n/(a + b sin) has t^n, (1-t)^-3,
// (1+t)^-3 and (a+b t)^-1, four distinct linear forms (one non-integer power), beyond one Appell F1.
//
// MATHEMATICS. t = sin u (kept), du = dt/cos u, cos^e du = (1-t^2)^((e-1)/2) dt with an INTEGER exponent
// ((e-1)/2 integer for odd e), so f du = coef t^n R(t) dt with R = (1-t)^m (1+t)^m prod L_i^k_i rational with
// linear factors. Its partial fractions (the structural read of integrate_log_polylog_structural.go, exact in
// Q(params), no factorisation) give terms c (t-beta)^-j. With (t-beta)^-j = (-beta)^-j (1 - t/beta)^-j (an exact
// identity for integer j) and Euler's integral (NIST Handbook 15.6.1, 15.2.1, with the termwise form
// d/dt [t^(n+1)/(n+1) 2F1(j, n+1; n+2; t/beta)] = t^n (1 - t/beta)^-j):
//	int t^n (t-beta)^-j dt = (-beta)^-j t^(n+1)/(n+1) 2F1(j, n+1; n+2; t/beta).
// The cos mirror (kept = cos u, du = -dt/sin u) has the same shape with a factor -1. A pole at t = 0 and a
// polynomial part (total degree >= 0) are declined.
//
// ACCEPTANCE. Only verifyHypergeometricAnswerByComplexAD against the ORIGINAL integrand decides.

import (
	"fmt"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

type spData struct {
	coef      ast.Expr
	arg       ast.Expr
	kept      string // "sin" or "cos"
	n         ast.Expr
	companion int
	lin       []tlFactor // linear forms of the kept function with integer exponents
	variable  string
}

// spAddTrig records name(arg)^exp; ok=false when it does not fit.
func (d *spData) addTrig(name string, exp ast.Expr, nInt *[2]int, nonInt *[2]ast.Expr) bool {
	idx := map[string]int{"sin": 0, "cos": 1}
	if k, ok := sfbpSmallInteger(exp); ok && abs64(k) <= 24 {
		kk := int(k)
		switch name {
		case "sin":
			nInt[0] += kk
		case "cos":
			nInt[1] += kk
		case "tan":
			nInt[0] += kk
			nInt[1] -= kk
		case "cot":
			nInt[0] -= kk
			nInt[1] += kk
		case "sec":
			nInt[1] -= kk
		default:
			nInt[0] -= kk
		}
		return true
	}
	i, ok := idx[name]
	if !ok {
		return false
	}
	if nonInt[i] == nil {
		nonInt[i] = cloneExprAST(exp)
	} else {
		nonInt[i] = ast.NewAdd(nonInt[i], cloneExprAST(exp))
	}
	return true
}

func spAnalyse(parsed ast.Expr, variable string) (*spData, bool) {
	var coef ast.Expr = sfbpOne()
	var fs []tlFactor
	if !tlFlatten(parsed, 1, variable, &coef, &fs) {
		return nil, false
	}
	d := &spData{coef: coef, variable: variable}
	var nInt [2]int
	var nonInt [2]ast.Expr
	var linFs []tlFactor
	for _, f := range fs {
		call, isC := f.base.(*ast.CallExpr)
		if isC && call.Callee != nil && len(call.Args) == 1 && isTrigName(strings.ToLower(call.Callee.Name)) {
			if d.arg != nil && sfbpKey(d.arg) != sfbpKey(call.Args[0]) {
				return nil, false
			}
			d.arg = call.Args[0]
			if !d.addTrig(strings.ToLower(call.Callee.Name), f.exp, &nInt, &nonInt) {
				return nil, false
			}
			continue
		}
		linFs = append(linFs, f)
	}
	return d.finish(nInt, nonInt, linFs)
}

func (d *spData) finish(nInt [2]int, nonInt [2]ast.Expr, linFs []tlFactor) (*spData, bool) {
	if (nonInt[0] == nil) == (nonInt[1] == nil) || d.arg == nil {
		return nil, false
	}
	ki, ci := 0, 1
	d.kept = "sin"
	if nonInt[1] != nil {
		ki, ci, d.kept = 1, 0, "cos"
	}
	d.n = ast.NewAdd(nonInt[ki], qInt(nInt[ki]))
	d.companion = nInt[ci]
	if d.companion%2 == 0 {
		return nil, false
	}
	for _, f := range linFs {
		name, arg, a, b, ok := tlLinearBase(f.base, d.variable)
		k, okK := sfbpSmallInteger(f.exp)
		if !ok || !okK || name != d.kept || sfbpKey(arg) != sfbpKey(d.arg) || abs64(k) > 12 || k == 0 {
			return nil, false
		}
		lin := ast.NewAdd(a, ast.NewMul(b, ast.NewVar(tlVar)))
		d.lin = append(d.lin, tlFactor{lin, qInt(int(k))})
	}
	return d, len(d.lin) > 0
}

// rational is R(z) = (1-z)^m (1+z)^m prod L_i^k_i.
func (d *spData) rational() ast.Expr {
	z := ast.NewVar(tlVar)
	m := (d.companion - 1) / 2
	var r ast.Expr = ast.NewMul(ast.NewPower(ast.NewSub(sfbpOne(), cloneExprAST(z)), qInt(m)), ast.NewPower(ast.NewAdd(sfbpOne(), cloneExprAST(z)), qInt(m)))
	for _, l := range d.lin {
		r = ast.NewMul(r, ast.NewPower(cloneExprAST(l.base), cloneExprAST(l.exp)))
	}
	return r
}

func (d *spData) integrate(params []string) (string, bool) {
	beta, ok := sfbpParse(computeDerivative(d.arg, d.variable))
	if !ok || containsVariable(beta, d.variable) {
		return "", false
	}
	eng := &lpEngine{variable: tlVar, params: params, memo: map[string]ast.Expr{}, failed: map[string]bool{}}
	eng.s = &sfbpEngine{variable: tlVar, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	dec, ok := eng.decomposeStructural(d.rational())
	if !ok || len(dec.poly) > 0 {
		return "", false
	}
	z := ast.NewCall(d.kept, cloneExprAST(d.arg))
	n1 := ast.NewAdd(cloneExprAST(d.n), sfbpOne())
	var sum ast.Expr = sfbpZero()
	for _, p := range dec.poles {
		b0 := eng.tidy(p.beta)
		if sfbpIsZero(b0) {
			return "", false
		}
		for j, c := range p.coefs {
			a1 := qInt(j)
			hyp := ast.NewCall("hypergeometric", ast.NewVar("__list"), ast.NewVar("__list2"), ast.NewDiv(cloneExprAST(z), cloneExprAST(b0)))
			_ = a1
			_ = hyp
			term := spTerm(eng.tidy(c), b0, j, z, d.n, n1)
			sum = ast.NewAdd(sum, term)
		}
	}
	sign := 1
	if d.kept == "cos" {
		sign = -1
	}
	total := ast.Expr(ast.NewDiv(ast.NewMul(ast.NewMul(qInt(sign), cloneExprAST(d.coef)), sum), beta))
	out := &sfbpEngine{variable: d.variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	return out.display(total), true
}

// spTerm is c (-beta)^-j z^(n+1)/(n+1) hypergeometric([j, n+1], [n+2], z/beta).
func spTerm(c, beta ast.Expr, j int, z, n, n1 ast.Expr) ast.Expr {
	text := fmt.Sprintf("hypergeometric([%d, %s], [%s], %s)", j, sfbpKey(n1), sfbpKey(ast.NewAdd(cloneExprAST(n1), sfbpOne())), sfbpKey(ast.NewDiv(cloneExprAST(z), cloneExprAST(beta))))
	hyp, ok := sfbpParse(text)
	if !ok {
		panic("sinpower: hypergeometric text does not parse")
	}
	pole := ast.NewPower(ast.NewMul(qInt(-1), cloneExprAST(beta)), qInt(-j))
	body := ast.NewDiv(ast.NewMul(ast.NewPower(cloneExprAST(z), cloneExprAST(n1)), hyp), cloneExprAST(n1))
	return ast.NewMul(ast.NewMul(cloneExprAST(c), pole), body)
}

func spRun(parsed ast.Expr, variable string, params []string) (answer string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "trig-sinpower-rational panic: %v\n", r)
			}
			answer, ok = "", false
		}
	}()
	d, good := spAnalyse(parsed, variable)
	if !good {
		return "", false
	}
	return d.integrate(params)
}

// trigSinPowerRationalFallbackOutcome is the post-failure route of integrateExprPipeline.
func trigSinPowerRationalFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !tlShape2(parsed) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	answer, ok := spRun(parsed, variable, params)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "trig-sinpower-rational not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	if _, bad := radicalRelationDefect(answer, variable, params); bad {
		return nil, false
	}
	reason := "t = sin u (or cos u): cos^e du is an integer power of 1-t^2, the rational factor split into partial fractions over the parameter field, " +
		"each term t^n (t-beta)^-j integrated as a Gauss 2F1 (NIST Handbook 15.2.1, 15.6.1). The answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "trig-sinpower-rational", "Trigonometric power times a rational function", reason), true
}

func tlShape2(parsed ast.Expr) bool {
	s := sfbpKey(parsed)
	return strings.Contains(s, "sin(") || strings.Contains(s, "cos(")
}
