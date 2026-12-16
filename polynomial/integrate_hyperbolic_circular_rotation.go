package polynomial

// Hyperbolic integrands with a fractional or symbolic power, integrated through the circular rotation
// (RUBI 6.1-6.6 families whose answers are Legendre elliptic integrals or hypergeometric functions).
// Post-failure route.
//
// MATHEMATICS. For every complex z (NIST Handbook 4.28.8, 4.28.9, 4.28.10)
//
//	sinh z = -i sin(i z),  cosh z = cos(i z),  tanh z = -i tan(i z),
//	coth z =  i cot(i z),  sech z = sec(i z),  csch z =  i csc(i z).
//
// These are identities of functions, so the integrand with every hyperbolic call H(u) replaced by the
// right-hand side is the SAME function of x: no branch constant arises, a radical or non-integer
// power of the rotated expression is the radical of the original value. The rotated integrand is a
// trigonometric one whose arguments are i*u. The units i and -i are carried as the fresh parameters
// iim and cim of the constant field (the engines treat a coefficient of a sine as a parameter, and
// read a complex unit inside a radical as a different, slower shape), the rotated integrand goes to
// the whole pipeline (trigonometric Legendre reduction, hypergeometric charts), and iim -> i,
// cim -> -i are substituted in the answer.
//
// ACCEPTANCE. The answer is accepted only by verifyHypergeometricAnswerByComplexAD against the ORIGINAL
// integrand. A decline is "not handled", never a verdict. Outermost request only.

import (
	"fmt"
	"math/big"
	"os"
	"reflect"
	"runtime"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// hyperbolicRotationTemplates maps a hyperbolic name to its circular image of the placeholder __u
// (the argument), with cim = -i and iim = i as parameters.
var hyperbolicRotationTemplates = map[string]struct{ unit, fn string }{
	"sinh": {"cim", "sin"},
	"cosh": {"", "cos"},
	"tanh": {"cim", "tan"},
	"coth": {"iim", "cot"},
	"sech": {"", "sec"},
	"csch": {"iim", "csc"},
}

// hyperbolicRotationShape reports a hyperbolic call of the variable together with a non-integer rational
// power or a symbolic power of an expression of the variable, outside the hyperbolic calls' arguments.
func hyperbolicRotationShape(e ast.Expr, variable string) bool {
	hasHyp, hasPower := false, false
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow && containsVariable(v.Left, variable) {
				if r, ok := ratOfExpr(v.Right); !ok || !r.IsInt() {
					hasPower = true
				}
			}
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			if v.Callee != nil {
				name := strings.ToLower(v.Callee.Name)
				if name == "sqrt" && len(v.Args) == 1 && containsVariable(v.Args[0], variable) {
					hasPower = true
				}
				if isHyperbolicName(name) && len(v.Args) == 1 && containsVariable(v.Args[0], variable) {
					// A power INSIDE the argument (sinh(sqrt(1-a*x)/sqrt(1+a*x))) is not the integrand's power: those
					// integrands are the Mobius reparametrization's, in Shi/Chi (mobius_radical_reparametrization_unfbp.go).
					hasHyp = true
					return
				}
			}
			for _, a := range v.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return hasHyp && hasPower
}

// hyperbolicRotation carries the fresh parameters of one rotation: iim = i, cim = -i, and one kappa
// per half-integer power of a hyperbolic call. H(u)^(p/2) = (unit*C(iu))^(p/2) = kappa^p C(iu)^(p/2) with
// kappa = sqrt(H(u))/sqrt(C(iu)), a locally constant value of kappa^2 = unit (Corless-Jeffrey 1996, Thm 5),
// and kappa^p = kappa * unit^((p-1)/2) for odd p, the integer power of the unit reducing by unit^2 = -1.
// The relation unit^2 = -1 is thereby applied before the trigonometric engines see the image, which
// cancels the elliptic parts of sums such as x^2/sinh(x)^(3/2) - x^2*sqrt(sinh(x)) exactly as
// sin^(-3/2) + sin^(1/2) cancels in the trigonometric corpus.
type hyperbolicRotation struct {
	iim, cim string
	used     []string // names taken
	kappas   map[string]string
	kappaFor []hyperbolicKappa
	variable string
	base     ast.Expr // the expression being rotated, for fresh names
}

type hyperbolicKappa struct {
	name  string
	call  *ast.CallExpr // H(u)
	value ast.Expr      // explicit value in the request's own symbols, nil for sqrt(H)/sqrt(C(iu))
}

// rotateSymbolicPower is kappa * unit^s * C(iu)^s for H(u)^s with s a symbolic exponent free of the variable;
// kappa = H^s / (unit^s C(iu)^s) is locally constant (Corless-Jeffrey 1996 Thm 5), carried as a parameter.
func (r *hyperbolicRotation) rotateSymbolicPower(call *ast.CallExpr, s ast.Expr) (ast.Expr, bool) {
	tpl, ok := hyperbolicRotationTemplates[strings.ToLower(call.Callee.Name)]
	if !ok || len(call.Args) != 1 {
		return nil, false
	}
	arg := r.rotate(call.Args[0])
	circ := ast.Expr(ast.NewPower(ast.NewCall(tpl.fn, ast.NewMul(ast.NewVar(r.iim), arg)), cloneExprAST(s)))
	trueUnit := func() ast.Expr {
		switch tpl.unit {
		case "cim":
			return mustParseOrNil("(-i)")
		case "iim":
			return mustParseOrNil("i")
		}
		return nil
	}
	trueCirc := ast.Expr(ast.NewPower(ast.NewCall(tpl.fn, ast.NewMul(mustParseOrNil("i"), cloneExprAST(call.Args[0]))), cloneExprAST(s)))
	denominator := trueCirc
	var coef ast.Expr
	if u := trueUnit(); u != nil {
		denominator = ast.NewMul(ast.NewPower(u, cloneExprAST(s)), trueCirc)
		name := r.iim
		if tpl.unit == "cim" {
			name = r.cim
		}
		coef = ast.NewPower(ast.NewVar(name), cloneExprAST(s))
	}
	kname := freshVariableName(fmt.Sprintf("kap%d", len(r.kappaFor)), r.base)
	r.kappaFor = append(r.kappaFor, hyperbolicKappa{name: kname, call: call, value: ast.NewDiv(ast.NewPower(cloneExprAST(call), cloneExprAST(s)), denominator)})
	out := ast.Expr(ast.NewVar(kname))
	if coef != nil {
		out = ast.NewMul(out, coef)
	}
	return ast.NewMul(out, circ), true
}

// symbolicHyperbolicPower reads H(u)^s with s free of the variable and not a numeric rational.
func (r *hyperbolicRotation) symbolicHyperbolicPower(e ast.Expr) (*ast.CallExpr, ast.Expr, bool) {
	n, ok := e.(*ast.BinaryExpr)
	if !ok || n.Op != ast.BinaryPow || containsVariable(n.Right, r.variable) {
		return nil, nil, false
	}
	if _, numeric := ratOfExpr(n.Right); numeric {
		return nil, nil, false
	}
	c, isCall := n.Left.(*ast.CallExpr)
	if !isCall || c.Callee == nil || !isHyperbolicName(c.Callee.Name) || len(c.Args) != 1 || !containsVariable(c.Args[0], r.variable) {
		return nil, nil, false
	}
	return c, n.Right, true
}

func (r *hyperbolicRotation) kappaName(call *ast.CallExpr) string {
	key := sfbpKey(call)
	if name, ok := r.kappas[key]; ok {
		return name
	}
	name := freshVariableName(fmt.Sprintf("kap%d", len(r.kappaFor)), r.base)
	r.kappas[key] = name
	r.kappaFor = append(r.kappaFor, hyperbolicKappa{name: name, call: call})
	return name
}

// halfIntegerPower reads p from exponent p/2 with p odd.
func halfIntegerPower(e ast.Expr) (int64, bool) {
	r, ok := ratOfExpr(e)
	if !ok || r.IsInt() || r.Denom().Cmp(big.NewInt(2)) != 0 || !r.Num().IsInt64() {
		return 0, false
	}
	return r.Num().Int64(), true
}

// rotateHalfPower is kappa * unit^((p-1)/2) * C(iu)^(p/2) for H(u)^(p/2).
func (r *hyperbolicRotation) rotateHalfPower(call *ast.CallExpr, p int64) (ast.Expr, bool) {
	tpl, ok := hyperbolicRotationTemplates[strings.ToLower(call.Callee.Name)]
	if !ok || len(call.Args) != 1 {
		return nil, false
	}
	arg := r.rotate(call.Args[0])
	circ := ast.Expr(ast.NewPower(ast.NewCall(tpl.fn, ast.NewMul(ast.NewVar(r.iim), arg)), ast.NewNumberLiteral(big.NewRat(p, 2))))
	var coef ast.Expr = ast.NewVar(r.kappaName(call))
	if tpl.unit != "" {
		m := (p - 1) / 2 // p is odd, so the division is exact
		unitName := r.iim
		if tpl.unit == "cim" {
			unitName = r.cim
		}
		// unit^m with unit^2 = -1: (-1)^(m/2) for even m, unit*(-1)^((m-1)/2) for odd m.
		half := m / 2
		if m%2 != 0 {
			half = (m - 1) / 2
			coef = ast.NewMul(coef, ast.NewVar(unitName))
		}
		if half%2 != 0 {
			coef = ast.NewMul(ast.NewInteger(big.NewInt(-1)), coef)
		}
	}
	return ast.NewMul(coef, circ), true
}

// hyperbolicRotate replaces every hyperbolic call by its circular image and the imaginary unit by iim.
func newHyperbolicRotation(iim, cim, variable string, base ast.Expr) *hyperbolicRotation {
	return &hyperbolicRotation{iim: iim, cim: cim, kappas: map[string]string{}, variable: variable, base: base}
}

func (r *hyperbolicRotation) rotate(e ast.Expr) ast.Expr {
	iim, cim := r.iim, r.cim
	switch n := e.(type) {
	case *ast.BinaryExpr:
		// a / H(u)^(p/2) = a * H(u)^(-p/2), the reciprocal power reduced the same way.
		if n.Op == ast.BinaryDiv {
			if call, sExp, ok := r.symbolicHyperbolicPower(n.Right); ok {
				neg := ast.NewMul(ast.NewInteger(big.NewInt(-1)), cloneExprAST(sExp))
				if out, okR := r.rotateSymbolicPower(call, neg); okR {
					return ast.NewMul(r.rotate(n.Left), out)
				}
			}
			if call, p, ok := r.halfPowerOfHyperbolic(n.Right); ok {
				if out, okR := r.rotateHalfPower(call, -p); okR {
					return ast.NewMul(r.rotate(n.Left), out)
				}
			}
		}
		if call, sExp, ok := r.symbolicHyperbolicPower(n); ok {
			if out, okR := r.rotateSymbolicPower(call, sExp); okR {
				return out
			}
		}
		if n.Op == ast.BinaryPow {
			if call, ok := n.Left.(*ast.CallExpr); ok && call.Callee != nil && isHyperbolicName(call.Callee.Name) && len(call.Args) == 1 && containsVariable(call.Args[0], r.variable) {
				if p, okP := halfIntegerPower(n.Right); okP {
					if out, okR := r.rotateHalfPower(call, p); okR {
						return out
					}
				}
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: r.rotate(n.Left), Right: r.rotate(n.Right)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: r.rotate(n.Expr)}
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 {
			if call, ok := n.Args[0].(*ast.CallExpr); ok && call.Callee != nil && isHyperbolicName(call.Callee.Name) && len(call.Args) == 1 && containsVariable(call.Args[0], r.variable) {
				if out, okR := r.rotateHalfPower(call, 1); okR {
					return out
				}
			}
		}
	}
	return r.rotateGeneric(e, iim, cim)
}

// halfPowerOfHyperbolic reads H(u)^(p/2) (p odd) or sqrt(H(u)) with u depending on the variable.
func (r *hyperbolicRotation) halfPowerOfHyperbolic(e ast.Expr) (*ast.CallExpr, int64, bool) {
	isHyp := func(x ast.Expr) (*ast.CallExpr, bool) {
		c, ok := x.(*ast.CallExpr)
		if ok && c.Callee != nil && isHyperbolicName(c.Callee.Name) && len(c.Args) == 1 && containsVariable(c.Args[0], r.variable) {
			return c, true
		}
		return nil, false
	}
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if c, ok := isHyp(n.Left); ok {
				if p, okP := halfIntegerPower(n.Right); okP {
					return c, p, true
				}
			}
		}
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 {
			if c, ok := isHyp(n.Args[0]); ok {
				return c, 1, true
			}
		}
	}
	return nil, 0, false
}

func (r *hyperbolicRotation) rotateGeneric(e ast.Expr, iim, cim string) ast.Expr {
	switch n := e.(type) {
	case *ast.Symbol:
		if n.Name == "i" || n.Name == "I" {
			return ast.NewVar(iim)
		}
		return cloneExprAST(e)
	case *ast.ComplexLiteral:
		if n.Real != nil && n.Real.Sign() == 0 && n.Imag != nil && n.Imag.Cmp(big.NewFloat(1)) == 0 {
			return ast.NewVar(iim)
		}
		return cloneExprAST(e)
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = r.rotate(a)
		}
		if n.Callee != nil && len(args) == 1 {
			if tpl, ok := hyperbolicRotationTemplates[strings.ToLower(n.Callee.Name)]; ok {
				img := ast.Expr(ast.NewCall(tpl.fn, ast.NewMul(ast.NewVar(iim), args[0])))
				switch tpl.unit {
				case "cim":
					img = ast.NewMul(ast.NewVar(cim), img)
				case "iim":
					img = ast.NewMul(ast.NewVar(iim), img)
				}
				return img
			}
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: r.rotate(n.Left), Right: r.rotate(n.Right)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: r.rotate(n.Expr)}
	}
	return cloneExprAST(e)
}

// The route registers itself with the re-entry guard (route_reentry_guard.go), which then sees the rotated
// request as outermost.
func init() {
	rotationRouteFuncNames = append(rotationRouteFuncNames, runtime.FuncForPC(reflect.ValueOf(hyperbolicCircularRotationFallbackOutcome).Pointer()).Name())
}

func hyperbolicCircularRotationFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (result *IntegrationOutcome, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "hyperbolic-rotation panic on %q: %v\n", expr, r)
			}
			result, ok = nil, false
		}
	}()
	if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
		fmt.Fprintf(os.Stderr, "hyperbolic-rotation: reached for %q (nested %v)\n", expr, opts != nil && opts.nestedWork)
	}
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	// f = H(log(c*x^n))/x is integrated as (1/k) H(w) dw in w = log(c*x^n) (integrate_hyperbolic_rotation_log_chart.go).
	work, workVar := parsed, variable
	var chartLog ast.Expr
	if h, w, lg, ok := hyperbolicLogChart(parsed, variable); ok {
		work, workVar, chartLog = h, w, lg
	}
	if !hyperbolicRotationShape(work, workVar) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	iim := freshVariableName("iim", work)
	cim := freshVariableName("cim", work)
	var powKappas []powerOfPowerKappa
	work = hyperbolicPowerOfPower(work, workVar, &powKappas)
	rot := newHyperbolicRotation(iim, cim, workVar, work)
	rotated := strings.TrimSpace(formatExpr(rot.rotate(work)))
	innerParams := append(append([]string(nil), params...), iim, cim)
	for _, k := range powKappas {
		innerParams = append(innerParams, k.name)
	}
	for _, k := range rot.kappaFor {
		innerParams = append(innerParams, k.name)
	}
	inner, err := integrateInnerOutcomeWith(rotated, workVar, innerParams, func(o *IntegrateOptions) {
		if inherit := inheritRequestLimits(opts); inherit != nil {
			inherit(o)
		}
	})
	if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
		fmt.Fprintf(os.Stderr, "hyperbolic-rotation inner returned for %q err %v\n", expr, err)
	}
	answerText, ok := postFailureFormula(inner, err)
	if !ok {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			status := ""
			if inner != nil {
				status = string(inner.Status)
			}
			fmt.Fprintf(os.Stderr, "hyperbolic-rotation inner declined on %q (rotated %q): status %q err %v\n", expr, rotated, status, err)
		}
		return nil, false
	}
	ans := mustParseOrNil(answerText)
	if ans == nil {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "hyperbolic-rotation: inner answer unparseable on %q: %s\n", expr, answerText)
		}
		return nil, false
	}
	ans = reduceUnitPowers(ans, iim, cim)
	ans = unrotateCircular(ans, iim)
	ans = substituteSymbolAST(ans, iim, mustParseOrNil("i"))
	ans = substituteSymbolAST(ans, cim, mustParseOrNil("(-i)"))
	for _, k := range rot.kappaFor {
		if k.value != nil {
			ans = substituteSymbolAST(ans, k.name, k.value)
			continue
		}
		tpl := hyperbolicRotationTemplates[strings.ToLower(k.call.Callee.Name)]
		circ := ast.NewCall(tpl.fn, ast.NewMul(mustParseOrNil("i"), cloneExprAST(k.call.Args[0])))
		kappa := ast.NewDiv(ast.NewCall("sqrt", cloneExprAST(k.call)), ast.NewCall("sqrt", circ))
		ans = substituteSymbolAST(ans, k.name, kappa)
	}
	for _, k := range powKappas {
		ans = substituteSymbolAST(ans, k.name, k.value)
	}
	if chartLog != nil {
		ans = substituteSymbolAST(ans, workVar, chartLog)
	}
	answer := strings.TrimSpace(formatExpr(ans))
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "hyperbolic-rotation not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
		fmt.Fprintf(os.Stderr, "hyperbolic-rotation certified on %q\n", expr)
	}
	reason := "Circular rotation sinh z = -i sin(iz), cosh z = cos(iz) (NIST Handbook 4.28.8-4.28.13): the rotated integrand is the same " +
		"function, integrated by the trigonometric engines with i and -i as constants; the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "hyperbolic-circular-rotation", "Hyperbolic Circular Rotation", reason), true
}

// reduceUnitPowers replaces the integer powers iim^k and cim^k of the unit parameters by their values
// i^k and (-i)^k (the relation i^2 = -1 the trigonometric engines cannot see), which keeps the answer
// short and its numeric check well conditioned.
func reduceUnitPowers(e ast.Expr, iim, cim string) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if sym, ok := n.Left.(*ast.Symbol); ok && (sym.Name == iim || sym.Name == cim) {
				if r, okR := ratOfExpr(n.Right); okR && r.IsInt() && r.Num().IsInt64() {
					k := int(((r.Num().Int64() % 4) + 4) % 4)
					switch k {
					case 0:
						return ast.NewInteger(big.NewInt(1))
					case 2:
						return ast.NewInteger(big.NewInt(-1))
					}
					// i^1 = i, i^3 = -i; (-i)^1 = -i, (-i)^3 = i.
					plusI := (sym.Name == iim) == (k == 1)
					if plusI {
						return mustParseOrNil("i")
					}
					return mustParseOrNil("(-i)")
				}
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: reduceUnitPowers(n.Left, iim, cim), Right: reduceUnitPowers(n.Right, iim, cim)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: reduceUnitPowers(n.Expr, iim, cim)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = reduceUnitPowers(a, iim, cim)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return cloneExprAST(e)
}

// unrotateCircular writes sin(i*U), cos(i*U), tan(i*U), cot(i*U), sec(i*U), csc(i*U) back as i*sinh(U), cosh(U),
// i*tanh(U), -i*coth(U), sech(U), -i*csch(U) (NIST Handbook 4.28.8-4.28.13, identities of functions), so that the
// answer reads in the hyperbolic functions of the request.
func unrotateCircular(e ast.Expr, iim string) ast.Expr {
	switch n := e.(type) {
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = unrotateCircular(a, iim)
		}
		if n.Callee != nil && len(args) == 1 {
			if u, ok := timesUnitI(args[0], iim); ok {
				unit := func(neg bool) ast.Expr {
					v := ast.Expr(ast.NewVar(iim))
					if neg {
						v = ast.NewMul(ast.NewInteger(big.NewInt(-1)), v)
					}
					return v
				}
				switch strings.ToLower(n.Callee.Name) {
				case "sin":
					return ast.NewMul(unit(false), ast.NewCall("sinh", u))
				case "cos":
					return ast.NewCall("cosh", u)
				case "tan":
					return ast.NewMul(unit(false), ast.NewCall("tanh", u))
				case "cot":
					return ast.NewMul(unit(true), ast.NewCall("coth", u))
				case "sec":
					return ast.NewCall("sech", u)
				case "csc":
					return ast.NewMul(unit(true), ast.NewCall("csch", u))
				}
			}
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: unrotateCircular(n.Left, iim), Right: unrotateCircular(n.Right, iim)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: unrotateCircular(n.Expr, iim)}
	}
	return cloneExprAST(e)
}

// timesUnitI reads U from i*U or U*i with i the unit parameter.
func timesUnitI(e ast.Expr, iim string) (ast.Expr, bool) {
	m, ok := e.(*ast.BinaryExpr)
	if !ok || m.Op != ast.BinaryMul {
		return nil, false
	}
	if s, okS := m.Left.(*ast.Symbol); okS && s.Name == iim {
		return cloneExprAST(m.Right), true
	}
	if s, okS := m.Right.(*ast.Symbol); okS && s.Name == iim {
		return cloneExprAST(m.Left), true
	}
	return nil, false
}

// powerOfPowerKappa is the locally constant ratio kappa = (c*H^m)^e / (c^e * H^(m*e)) of a power of a power of a
// hyperbolic call, carried as the parameter name through the inner request and written back as its value.
type powerOfPowerKappa struct {
	name  string
	value ast.Expr
}

// hyperbolicPowerOfPower rewrites (c*H(u)^m)^e, with e a fractional or symbolic exponent and m not 1, as
// kappa * c^e * H(u)^(m*e); the factor kappa = (c*H^m)^e / (c^e H^(m e)) is locally constant ((z w)^e =
// z^e w^e exp(2 pi i e K), (z^m)^e = z^(m e) exp(2 pi i e K'), Corless-Jeffrey 1996 Thm 5), so it passes
// through the inner request as a parameter and is written back as its explicit value.
func hyperbolicPowerOfPower(e ast.Expr, variable string, out *[]powerOfPowerKappa) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow && !containsVariable(n.Right, variable) {
			if r, ok := ratOfExpr(n.Right); !ok || !r.IsInt() {
				if call, m, coeff, okB := hyperbolicPowerBase(n.Left, variable); okB {
					exponent := ast.NewMul(cloneExprAST(m), cloneExprAST(n.Right))
					repl := ast.Expr(ast.NewPower(cloneExprAST(call), exponent))
					if coeff != nil {
						repl = ast.NewMul(ast.NewPower(cloneExprAST(coeff), cloneExprAST(n.Right)), repl)
					}
					name := freshVariableName(fmt.Sprintf("kpp%d", len(*out)), e)
					*out = append(*out, powerOfPowerKappa{name: name, value: ast.NewDiv(cloneExprAST(n), cloneExprAST(repl))})
					return ast.NewMul(ast.NewVar(name), repl)
				}
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: hyperbolicPowerOfPower(n.Left, variable, out), Right: hyperbolicPowerOfPower(n.Right, variable, out)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: hyperbolicPowerOfPower(n.Expr, variable, out)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = hyperbolicPowerOfPower(a, variable, out)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return cloneExprAST(e)
}

// hyperbolicPowerBase reads c*H(u)^m or H(u)^m (c free of the variable, m free of the variable and not 1).
func hyperbolicPowerBase(b ast.Expr, variable string) (call *ast.CallExpr, m, coeff ast.Expr, ok bool) {
	pow := func(x ast.Expr) (*ast.CallExpr, ast.Expr, bool) {
		p, isBin := x.(*ast.BinaryExpr)
		if !isBin || p.Op != ast.BinaryPow || containsVariable(p.Right, variable) {
			return nil, nil, false
		}
		if r, okR := ratOfExpr(p.Right); okR && r.Cmp(big.NewRat(1, 1)) == 0 {
			return nil, nil, false
		}
		c, isCall := p.Left.(*ast.CallExpr)
		if !isCall || c.Callee == nil || !isHyperbolicName(c.Callee.Name) || len(c.Args) != 1 || !containsVariable(c.Args[0], variable) {
			return nil, nil, false
		}
		return c, p.Right, true
	}
	if c, mm, okP := pow(b); okP {
		return c, mm, nil, true
	}
	if mul, isMul := b.(*ast.BinaryExpr); isMul && mul.Op == ast.BinaryMul {
		if !containsVariable(mul.Left, variable) {
			if c, mm, okP := pow(mul.Right); okP {
				return c, mm, mul.Left, true
			}
		}
		if !containsVariable(mul.Right, variable) {
			if c, mm, okP := pow(mul.Left); okP {
				return c, mm, mul.Right, true
			}
		}
	}
	return nil, nil, nil, false
}

// hyperbolicBareHalfPower reports H(u)^(p/2) or 1/H(u)^(p/2) (sqrt(H(u)) included), p odd, H one of sinh, cosh, sech,
// csch and u affine in the variable: the integrals of sinh^(p/2), cosh^(p/2) and their reciprocals are elliptic.
func hyperbolicBareHalfPower(parsed ast.Expr, variable string) bool {
	e := parsed
	if d, ok := e.(*ast.BinaryExpr); ok && d.Op == ast.BinaryDiv {
		if one, okOne := ratOfExpr(d.Left); !okOne || one.Cmp(big.NewRat(1, 1)) != 0 {
			return false
		}
		e = d.Right
	}
	var call *ast.CallExpr
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if n.Op != ast.BinaryPow {
			return false
		}
		if _, ok := halfIntegerPower(n.Right); !ok {
			return false
		}
		call, _ = n.Left.(*ast.CallExpr)
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 {
			call, _ = n.Args[0].(*ast.CallExpr)
		}
	}
	if call == nil || call.Callee == nil || len(call.Args) != 1 {
		return false
	}
	switch strings.ToLower(call.Callee.Name) {
	case "sinh", "cosh", "sech", "csch":
	default:
		return false
	}
	_, _, affine := invTrigAffine(call.Args[0], variable)
	return affine
}

// hyperbolicRotationPreCoreOutcome runs the rotation before the core for a bare odd half-integer power of a
// hyperbolic call (a proved-elliptic class, so nothing elementary can be preempted).
func hyperbolicRotationPreCoreOutcome(expr, variable string, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || !opts.AllowHeuristics || opts.nestedWork {
		return nil, false
	}
	parsed := mustParseOrNil(expr)
	if parsed == nil {
		return nil, false
	}
	if !hyperbolicBareHalfPower(parsed, variable) {
		// H(log(c*x^n))^(k/2)/x: in w = log(c*x^n) the same bare power over a constant. The change of variables and its
		// inverse x = (exp(w)/c)^(1/n) are elementary, so the class is still elliptic (RUBI 6.5.2, 6.6.2 lines
		// sech(a+b*log(c*x^n))^(5/2)/x, which the core does not finish).
		h, w, _, ok := hyperbolicLogChart(parsed, variable)
		if !ok || !hyperbolicBareHalfPowerTimesConstant(h, w) {
			return nil, false
		}
	}
	return hyperbolicCircularRotationFallbackOutcome(expr, variable, nil, opts, user)
}

// hyperbolicBareHalfPowerTimesConstant is hyperbolicBareHalfPower for an x-free constant times such a power.
func hyperbolicBareHalfPowerTimesConstant(e ast.Expr, variable string) bool {
	var num, den []ast.Expr
	epFlattenMul(e, &num, &den)
	var found ast.Expr
	for i, f := range append(append([]ast.Expr(nil), num...), den...) {
		if !containsVariable(f, variable) {
			continue
		}
		if found != nil {
			return false
		}
		found = f
		if i >= len(num) {
			found = ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), cloneExprAST(f))
		}
	}
	return found != nil && hyperbolicBareHalfPower(found, variable)
}
