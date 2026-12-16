package polynomial

// (g tan u)^p / (a + b sin u)^k and (g tan u)^p / (a + b cos u)^k, p symbolic or half-integer, k = 1, 2, 3
// (RUBI 4.1.1.2 / 4.2.1 special parametric rows). Post-failure route, outermost request only.
//
// WHY THE EXISTING ROUTES DECLINE. integrate_trig_linear_chart.go reads powers of linear forms in ONE trig
// function; the integrand has three bases (tan, a + b sin, and through du the other trig function), which is four
// linear forms in the chart variable.
//
// MATHEMATICS. Let L = sin (or cos) be the trig function of the linear form and K the other one. Then
//	(a + b L)^-k = (a - b L)^k / ((a^2 - b^2) + b^2 K^2)^k     (a^2 - b^2 L^2 = (a^2-b^2) + b^2 K^2),
// and (a - b L)^k = sum_i C(k,i) a^(k-i) (-b)^i L^i. Each term f_i is a power product s^(p+i) c^(-p) (L = sin)
// or s^p c^(i-p) (L = cos) over D(K)^k, D(z) = (a^2-b^2) + b^2 z^2, and with D_x K = -beta sin u (K = cos) or
// beta cos u (K = sin) it equals U_i h_i(K) D_x K, where
//	h_i = coef g^p (1-z^2)^((p+i-1)/2) z^-p / (-beta D(z)^k)   (K = cos),
//	h_i = coef g^p z^p (1-z^2)^((i-p-1)/2) / (beta D(z)^k)      (K = sin)
// and U_i = f_i/(h_i(K) D_x K) has zero logarithmic derivative (a ratio of two powers of the same values; a
// locally constant unit, kept as written: Corless-Jeffrey, The Unwinding Number, Thm 1-5, pp.30-31).
// The image h_i has the shape z^m (1-z^2)^q (A + b^2 z^2)^-k: Appell F1 in z^2 (NIST Handbook 16.13.1), which the
// ordinary pipeline integrates as a NESTED request (variable zk). The answer is sum_i U_i H_i(K(u)).
//
// ACCEPTANCE. Only verifyHypergeometricAnswerByComplexAD against the ORIGINAL integrand decides.

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const (
	tlVar     = "zk"
	tlMaxPow  = 3
	tlMaxTerm = 6
)

type tlFactor struct {
	base ast.Expr
	exp  ast.Expr
}

// tlFlatten lists the factors of a product as base^exp with AST exponents; free factors go to coef.
func tlFlatten(e ast.Expr, sign int, variable string, coef *ast.Expr, out *[]tlFactor) bool {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			*coef = ast.NewMul(qInt(-1), *coef)
		}
		return tlFlatten(n.Expr, sign, variable, coef, out)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			return tlFlatten(n.Left, sign, variable, coef, out) && tlFlatten(n.Right, sign, variable, coef, out)
		case ast.BinaryDiv:
			return tlFlatten(n.Left, sign, variable, coef, out) && tlFlatten(n.Right, -sign, variable, coef, out)
		case ast.BinaryPow:
			if containsVariable(n.Right, variable) {
				return false
			}
			if !containsVariable(n.Left, variable) {
				*coef = ast.NewMul(*coef, quartPowAST(e, sign))
				return true
			}
			*out = append(*out, tlFactor{n.Left, signedExp(n.Right, sign)})
			return true
		}
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 && containsVariable(n.Args[0], variable) {
			*out = append(*out, tlFactor{n.Args[0], signedExp(ast.NewDiv(sfbpOne(), qInt(2)), sign)})
			return true
		}
	}
	if !containsVariable(e, variable) {
		*coef = ast.NewMul(*coef, quartPowAST(e, sign))
		return true
	}
	*out = append(*out, tlFactor{e, signedExp(sfbpOne(), sign)})
	return true
}

func signedExp(e ast.Expr, sign int) ast.Expr {
	if sign < 0 {
		return ast.NewMul(qInt(-1), cloneExprAST(e))
	}
	return cloneExprAST(e)
}

// tlTanBase reads g*tan(arg) (g free of the variable): g and arg.
func tlTanBase(base ast.Expr, variable string) (g, arg ast.Expr, ok bool) {
	var coef ast.Expr = sfbpOne()
	var fs []tlFactor
	if !tlFlatten(base, 1, variable, &coef, &fs) || len(fs) != 1 {
		return nil, nil, false
	}
	call, isC := fs[0].base.(*ast.CallExpr)
	one, okOne := sfbpSmallInteger(fs[0].exp)
	if !isC || !okOne || one != 1 || call.Callee == nil || !strings.EqualFold(call.Callee.Name, "tan") || len(call.Args) != 1 {
		return nil, nil, false
	}
	return coef, call.Args[0], true
}

// tlLinearBase reads a + b*sin(arg) or a + b*cos(arg): name, arg, a, b.
func tlLinearBase(base ast.Expr, variable string) (name string, arg, a, b ast.Expr, ok bool) {
	var terms []quartTermSrc
	quartTopTerms(base, false, &terms)
	var aParts, bParts []ast.Expr
	for _, t := range terms {
		sign := ast.Expr(sfbpOne())
		if t.neg {
			sign = qInt(-1)
		}
		if !containsVariable(t.e, variable) {
			aParts = append(aParts, ast.NewMul(sign, cloneExprAST(t.e)))
			continue
		}
		var coef ast.Expr = sfbpOne()
		var fs []tlFactor
		if !tlFlatten(t.e, 1, variable, &coef, &fs) || len(fs) != 1 {
			return "", nil, nil, nil, false
		}
		call, isC := fs[0].base.(*ast.CallExpr)
		one, okOne := sfbpSmallInteger(fs[0].exp)
		if !isC || !okOne || one != 1 || call.Callee == nil || len(call.Args) != 1 {
			return "", nil, nil, nil, false
		}
		nm := strings.ToLower(call.Callee.Name)
		if (nm != "sin" && nm != "cos") || (name != "" && (nm != name || sfbpKey(arg) != sfbpKey(call.Args[0]))) {
			return "", nil, nil, nil, false
		}
		name, arg = nm, call.Args[0]
		bParts = append(bParts, ast.NewMul(sign, coef))
	}
	if name == "" || len(aParts) == 0 {
		return "", nil, nil, nil, false
	}
	return name, arg, quartSum(aParts), quartSum(bParts), true
}

type tlData struct {
	coef, g, pExp, tanNode ast.Expr
	arg                    ast.Expr
	lname                  string
	a, b                   ast.Expr
	k                      int
	variable               string
}

func tlAnalyse(parsed ast.Expr, variable string) (*tlData, bool) {
	var coef ast.Expr = sfbpOne()
	var fs []tlFactor
	if !tlFlatten(parsed, 1, variable, &coef, &fs) || len(fs) != 2 {
		return nil, false
	}
	d := &tlData{coef: coef, variable: variable}
	for _, f := range fs {
		if g, arg, ok := tlTanBase(f.base, variable); ok && d.pExp == nil {
			if _, isInt := ratOfExpr(f.exp); isInt && func() bool { r, _ := ratOfExpr(f.exp); return r.IsInt() }() {
				return nil, false
			}
			d.g, d.arg, d.pExp = g, arg, f.exp
			d.tanNode = ast.NewPower(cloneExprAST(f.base), cloneExprAST(f.exp))
			continue
		}
		name, arg, a, b, ok := tlLinearBase(f.base, variable)
		k, okK := sfbpSmallInteger(f.exp)
		if !ok || !okK || k > -1 || k < -tlMaxPow || d.lname != "" {
			return nil, false
		}
		d.lname, d.a, d.b, d.k = name, a, b, int(-k)
		if d.arg != nil && sfbpKey(d.arg) != sfbpKey(arg) {
			return nil, false
		}
		d.arg = arg
	}
	return d, d.pExp != nil && d.lname != ""
}

func qHalf(e ast.Expr) ast.Expr { return ast.NewDiv(e, qInt(2)) }

// imageH is h_i(z) as in the file comment (without the common g^p factor kept in coef).
func (d *tlData) imageH(i int, beta ast.Expr) ast.Expr {
	z := ast.NewVar(tlVar)
	A := ast.NewSub(ast.NewPower(cloneExprAST(d.a), qInt(2)), ast.NewPower(cloneExprAST(d.b), qInt(2)))
	den := ast.NewPower(ast.NewAdd(A, ast.NewMul(ast.NewPower(cloneExprAST(d.b), qInt(2)), ast.NewPower(cloneExprAST(z), qInt(2)))), qInt(d.k))
	one := ast.NewSub(sfbpOne(), ast.NewPower(cloneExprAST(z), qInt(2)))
	pe := cloneExprAST(d.pExp)
	gp := ast.NewPower(cloneExprAST(d.g), cloneExprAST(pe))
	binom := ast.NewMul(ast.NewInteger(tlBinom(d.k, i)), ast.NewMul(ast.NewPower(cloneExprAST(d.a), qInt(d.k-i)), ast.NewPower(ast.NewMul(qInt(-1), cloneExprAST(d.b)), qInt(i))))
	var core ast.Expr
	if d.lname == "sin" { // K = cos
		ex := qHalf(ast.NewAdd(cloneExprAST(pe), qInt(i-1)))
		core = ast.NewDiv(ast.NewMul(ast.NewPower(one, ex), ast.NewPower(cloneExprAST(z), ast.NewMul(qInt(-1), cloneExprAST(pe)))), ast.NewMul(qInt(-1), beta))
	} else {
		ex := qHalf(ast.NewSub(qInt(i-1), cloneExprAST(pe)))
		core = ast.NewDiv(ast.NewMul(ast.NewPower(one, ex), ast.NewPower(cloneExprAST(z), cloneExprAST(pe))), beta)
	}
	return ast.NewDiv(ast.NewMul(ast.NewMul(cloneExprAST(d.coef), binom), ast.NewMul(gp, core)), den)
}

func tlBinom(n, k int) *big.Int { return new(big.Int).Binomial(int64(n), int64(k)) }

// fi is the user's term i: coef (g tan)^p sin^i (or cos^i) / D(K)^k with D evaluated at the actual K.
func (d *tlData) termF(i int, K ast.Expr) ast.Expr {
	A := ast.NewSub(ast.NewPower(cloneExprAST(d.a), qInt(2)), ast.NewPower(cloneExprAST(d.b), qInt(2)))
	den := ast.NewPower(ast.NewAdd(A, ast.NewMul(ast.NewPower(cloneExprAST(d.b), qInt(2)), ast.NewPower(cloneExprAST(K), qInt(2)))), qInt(d.k))
	binom := ast.NewMul(ast.NewInteger(tlBinom(d.k, i)), ast.NewMul(ast.NewPower(cloneExprAST(d.a), qInt(d.k-i)), ast.NewPower(ast.NewMul(qInt(-1), cloneExprAST(d.b)), qInt(i))))
	L := ast.NewPower(ast.NewCall(d.lname, cloneExprAST(d.arg)), qInt(i))
	return ast.NewDiv(ast.NewMul(ast.NewMul(cloneExprAST(d.coef), binom), ast.NewMul(cloneExprAST(d.tanNode), L)), den)
}

func (d *tlData) integrate(params []string, opts *IntegrateOptions) (string, bool) {
	beta, ok := sfbpParse(computeDerivative(d.arg, d.variable))
	if !ok || containsVariable(beta, d.variable) {
		return "", false
	}
	kname := "cos"
	if d.lname == "cos" {
		kname = "sin"
	}
	K := ast.NewCall(kname, cloneExprAST(d.arg))
	dK, ok := sfbpParse(computeDerivative(K, d.variable))
	if !ok {
		return "", false
	}
	var total ast.Expr = sfbpZero()
	for i := 0; i <= d.k; i++ {
		h := d.imageH(i, cloneExprAST(beta))
		hText := sfbpKey(tlClean(h))
		hAST, okH := sfbpParse(hText)
		if !okH {
			return "", false
		}
		elem, ok := buildAppellF1BinomialProductAntiderivative(hAST, tlVar)
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "trig-tan-linear image %d %q -> %v\n", i, hText, ok)
		}
		if !ok {
			return "", false
		}
		parsed, ok := sfbpParse(elem)
		if !ok {
			return "", false
		}
		H := substituteSymbolAST(parsed, tlVar, cloneExprAST(K))
		hK := substituteSymbolAST(h, tlVar, cloneExprAST(K))
		unit := ast.NewDiv(d.termF(i, K), ast.NewMul(hK, cloneExprAST(dK)))
		total = ast.NewAdd(total, ast.NewMul(unit, H))
	}
	eng := &sfbpEngine{variable: d.variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	return eng.display(total), true
}

func tlShape(parsed ast.Expr) bool {
	s := sfbpKey(parsed)
	return strings.Contains(s, "tan(") && (strings.Contains(s, "sin(") || strings.Contains(s, "cos("))
}

func tlRun(parsed ast.Expr, variable string, params []string, opts *IntegrateOptions) (answer string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "trig-tan-linear panic: %v\n", r)
			}
			answer, ok = "", false
		}
	}()
	d, good := tlAnalyse(parsed, variable)
	if !good {
		return "", false
	}
	return d.integrate(params, opts)
}

// trigTanLinearFallbackOutcome is the post-failure route of integrateExprPipeline.
func trigTanLinearFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !tlShape(parsed) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	answer, ok := tlRun(parsed, variable, params, opts)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "trig-tan-linear not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	if _, bad := radicalRelationDefect(answer, variable, params); bad {
		return nil, false
	}
	reason := "Rationalised denominator (a+b L)^-k = (a-b L)^k/((a^2-b^2)+b^2 K^2)^k, each term the Appell F1 image z^m (1-z^2)^q (A+b^2 z^2)^-k " +
		"in the other trig function K (NIST Handbook 16.13.1); the locally constant unit is kept as written. The answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "trig-tan-linear", "Trigonometric tan power over a linear form", reason), true
}

func tlIsLit(e ast.Expr, v int64) bool {
	n, ok := e.(*ast.NumberLiteral)
	return ok && n.Value.IsInt() && n.Value.Num().IsInt64() && n.Value.Num().Int64() == v
}

// tlClean drops the literal factors 1 and the powers ^1, ^0 that the builders leave, so that the nested
// matchers see the factors as written.
func tlClean(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		l, r := tlClean(n.Left), tlClean(n.Right)
		switch n.Op {
		case ast.BinaryMul:
			if tlIsLit(l, 1) {
				return r
			}
			if tlIsLit(r, 1) {
				return l
			}
		case ast.BinaryPow:
			if tlIsLit(r, 1) {
				return l
			}
			if tlIsLit(r, 0) {
				return sfbpOne()
			}
		case ast.BinaryDiv:
			if tlIsLit(r, 1) {
				return l
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: tlClean(n.Expr)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = tlClean(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}
