package polynomial

// Polynomials in x times ONE inverse hyperbolic tangent or cotangent of a rational function of one
// exponential, in polylogarithms (RUBI 7.3.5 and 7.4.1, batch 26 family C):
//
//	x^2*atanh(c+d*tanh(a+b*x)),  (e+f*x)^3*acoth(tan(a+b*x)),  x*atanh(1-i*d+d*tan(a+b*x)),
//	x^2*acoth(e^(a+b*x)),  x*atanh(a+b*f^(c+d*x)),  x*acoth(cosh(x)).
//
// SETTING. As in integrate_exp_polylog.go: E = exp(w) for an affine w, T = e+f*x, and the argument g of
// the call u = atanh(g) or u = acoth(g) is a rational function of E (NIST Handbook 4.14.1-4.14.7,
// 4.28.1-4.28.7). Both inverse functions have the same derivative (NIST 4.38.11, 4.38.14):
//
//	D atanh(g) = D acoth(g) = D g/(1 - g^2),
//
// which is again rational in E. The call is kept as the user's symbol u (no rewriting into logarithms,
// so no branch of u is touched), and by parts
//
//	int (P0 + P1*u) dT = int P0 dT + S*u - int S*D_T(g)/(1-g^2) dT,   S = int P1 dT,
//
// where S must be a polynomial in T and E (Laurent in E). The last integral is a polynomial in T times
// a rational function of E, which the ladder of integrate_exp_polylog.go integrates over
// K2 = Q(params)(i)(sqrt(Delta)) by partial fractions in E (NIST 25.12.1, 25.12.2):
//
//	int T^m E/(E-rho) dT = T^m log(1-z)/lambda + (m/lambda) int T^(m-1) Li_1(z) dT,  z = E/rho.
//
// The degenerate arguments 1+d+d*tanh, 1-i*d+d*tan need no case: there 1-g^2 simply has fewer roots.
// The answer is certified against the ORIGINAL integrand by complex AD; a decline is "not handled".

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const ihepSymbol = "ihepU"

var ihepNames = map[string]bool{"atanh": true, "arctanh": true, "acoth": true, "arccoth": true}

// ihepCircularNames are arctan and arccot, read by the same route (RUBI 5.3.5, 5.4, batch 25): their
// derivative D g/(1 + g^2) = D g/((1 - i*g)*(1 + i*g)) (arccot: its negative; NIST Handbook 4.24.7,
// 4.24.9) is rational in E over the same field K2, which contains i.
var ihepCircularNames = map[string]bool{"arctan": true, "atan": true, "arccot": true, "acot": true}

// ihepCall reads atanh(g), acoth(g), arctan(g) or arccot(g) of the variable.
func ihepCall(e ast.Expr, variable string) (*ast.CallExpr, bool) {
	name, c := epCallName(e)
	if c == nil || !(ihepNames[name] || ihepCircularNames[name]) || len(c.Args) != 1 || !containsVariable(c.Args[0], variable) {
		return nil, false
	}
	return c, true
}

// ihepCalls lists the distinct inverse calls of e (outermost only).
func ihepCalls(e ast.Expr, variable string) []*ast.CallExpr {
	seen := map[string]bool{}
	var out []*ast.CallExpr
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			if c, ok := ihepCall(v, variable); ok {
				if key := sfbpKey(c); !seen[key] {
					seen[key] = true
					out = append(out, c)
				}
				return
			}
			for _, a := range v.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return out
}

// ihepExponentialArgument reports a circular, hyperbolic or exponential call of the variable, or a
// power with the variable in its exponent, inside g.
func ihepExponentialArgument(g ast.Expr, variable string) bool {
	return containsVariable(g, variable) && epQuickShape(g, variable)
}

// ihepLinear splits e = p0 + p1*u for the symbol u; it fails when e is not of degree <= 1 in u.
func ihepLinear(e ast.Expr, u string) (p0, p1 ast.Expr) {
	if !containsVariable(e, u) {
		return e, nil
	}
	switch n := e.(type) {
	case *ast.Symbol:
		return nil, sfbpOne()
	case *ast.UnaryExpr:
		a0, a1 := ihepLinear(n.Expr, u)
		wrap := func(x ast.Expr) ast.Expr {
			if x == nil {
				return nil
			}
			return &ast.UnaryExpr{Op: n.Op, Expr: x}
		}
		return wrap(a0), wrap(a1)
	case *ast.BinaryExpr:
		return ihepLinearBinary(n, u)
	}
	epFail("the inverse call is not a linear factor")
	return nil, nil
}

func ihepLinearBinary(n *ast.BinaryExpr, u string) (p0, p1 ast.Expr) {
	bin := func(op ast.BinaryOp, l, r ast.Expr) ast.Expr {
		return &ast.BinaryExpr{Op: op, Left: l, Right: r}
	}
	l0, l1 := ihepLinear(n.Left, u)
	switch n.Op {
	case ast.BinaryAdd, ast.BinarySub:
		r0, r1 := ihepLinear(n.Right, u)
		join := func(a, b ast.Expr) ast.Expr {
			switch {
			case a == nil && b == nil:
				return nil
			case b == nil:
				return a
			case a == nil && n.Op == ast.BinarySub:
				return epNegate(b)
			case a == nil:
				return b
			}
			return bin(n.Op, a, b)
		}
		return join(l0, r0), join(l1, r1)
	case ast.BinaryMul:
		r0, r1 := ihepLinear(n.Right, u)
		if l1 != nil && r1 != nil {
			epFail("a power of the inverse call")
		}
		mul := func(a, b ast.Expr) ast.Expr {
			if a == nil || b == nil {
				return nil
			}
			return bin(ast.BinaryMul, a, b)
		}
		if l1 != nil {
			return mul(l0, r0), bin(ast.BinaryMul, l1, n.Right)
		}
		return mul(l0, r0), mul(n.Left, r1)
	case ast.BinaryDiv:
		if containsVariable(n.Right, u) {
			epFail("the inverse call in a denominator")
		}
		div := func(a ast.Expr) ast.Expr {
			if a == nil {
				return nil
			}
			return bin(ast.BinaryDiv, a, n.Right)
		}
		return div(l0), div(l1)
	case ast.BinaryPow:
		if k, ok := epIntExponent(n.Right); ok && k == 1 {
			return l0, l1
		}
	}
	epFail("the inverse call is not a linear factor")
	return nil, nil
}

// ihepTangentsOnly reports that every circular or hyperbolic call of the variable is one of tan, cot (or
// one of tanh, coth), and that there is at least one.
func ihepTangentsOnly(e ast.Expr, variable string) bool {
	trig, hyp, other := false, false, false
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow && containsVariable(v.Right, variable) {
				other = true
			}
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			name, _ := epCallName(v)
			switch {
			case !containsVariable(v, variable):
			case len(v.Args) == 1 && (name == "tan" || name == "cot"):
				trig = true
			case len(v.Args) == 1 && (name == "tanh" || name == "coth"):
				hyp = true
			default:
				other = true
			}
		}
	}
	walk(e)
	return !other && trig != hyp
}

// ihepTangentsToExp rewrites tan(u) = -i*(F-1)/(F+1), cot(u) = i*(F+1)/(F-1) with F = exp(2*i*u) (NIST
// 4.14.4, 4.14.7), and tanh(u) = (F-1)/(F+1), coth(u) = (F+1)/(F-1) with F = exp(2*u) (NIST 4.28.4, 4.28.7).
func ihepTangentsToExp(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: ihepTangentsToExp(n.Left), Right: ihepTangentsToExp(n.Right)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: ihepTangentsToExp(n.Expr)}
	case *ast.CallExpr:
		name, _ := epCallName(n)
		if len(n.Args) != 1 {
			return e
		}
		two := ast.NewInteger(big.NewInt(2))
		u := cloneExprAST(n.Args[0])
		var f, unit ast.Expr
		switch name {
		case "tan", "cot":
			f, unit = ast.NewCall("exp", ast.NewMul(ast.NewMul(two, ast.NewVar("i")), u)), ast.NewVar("i")
		case "tanh", "coth":
			f, unit = ast.NewCall("exp", ast.NewMul(two, u)), sfbpOne()
		default:
			return e
		}
		minus, plus := ast.NewSub(f, sfbpOne()), ast.NewAdd(cloneExprAST(f), sfbpOne())
		if name == "tan" || name == "tanh" {
			return ast.NewDiv(minus, ast.NewMul(unit, plus))
		}
		return ast.NewDiv(ast.NewMul(unit, plus), minus)
	}
	return e
}

// ihepCore integrates expr = P0 + P1*u; see the file comment.
func ihepCore(expr ast.Expr, variable string) (ast.Expr, bool) {
	expr = sfbpNormalForm(cloneExprAST(expr), variable)
	calls := ihepCalls(expr, variable)
	if len(calls) != 1 {
		return nil, false
	}
	call := calls[0]
	image := sfbpReplaceSubexpr(expr, sfbpKey(call), ast.NewVar(ihepSymbol))
	p0, p1 := ihepLinear(image, ihepSymbol)
	if p1 == nil {
		return nil, false
	}
	ctx := newEPCtx()
	r := &epReader{ctx: ctx, variable: variable}
	scanExpr := ast.Expr(ast.NewMul(cloneExprAST(p1), cloneExprAST(call.Args[0])))
	if p0 != nil {
		scanExpr = ast.NewMul(scanExpr, cloneExprAST(p0))
	}
	arg := call.Args[0]
	if ihepTangentsOnly(scanExpr, variable) {
		// tan, cot, tanh, coth are rational in F = E^2 (NIST 4.14.4, 4.14.7, 4.28.4, 4.28.7): reading them in F
		// keeps the roots of 1 -+ g linear in F where they would be square roots in E.
		scanExpr, arg = ihepTangentsToExp(scanExpr), ihepTangentsToExp(arg)
		p1 = ihepTangentsToExp(p1)
		if p0 != nil {
			p0 = ihepTangentsToExp(p0)
		}
	}
	r.setup(scanExpr)
	en := &epEngine{r: r, lam: r.lamT, lamI: ctx.epInv(r.lamT), memo: map[string]*epLin{}}
	fInv := ctx.epInv(r.tF)
	s := en.integrate(r.read(p1))
	sV := en.linToV(s)
	g := r.read(arg)
	one := ctx.vConst(epIntK(1))
	name, _ := epCallName(call)
	circular := ihepCircularNames[name]
	if circular {
		// arctan/arccot: 1 + g^2 = (1 - i*g)*(1 + i*g).
		g = ctx.vMul(ctx.vConst(epIK()), g)
	}
	// 1/(1-g^2) = 1/(1-g) * 1/(1+g): each factor is inverted on its own, so that each numerator is
	// factored on its own (degree <= 2 in E).
	du := ctx.vMul(r.dT(g), ctx.vMul(ctx.vInv(ctx.vAdd(one, ctx.vNeg(g))), ctx.vInv(ctx.vAdd(one, g))))
	if circular {
		// D(i*g)/((1 - i*g)*(1 + i*g)) = i*D arctan(g): multiply by -i for arctan, by +i for arccot.
		unit := epNeg(epIK())
		if name == "arccot" || name == "acot" {
			unit = epIK()
		}
		du = ctx.vMul(ctx.vConst(unit), du)
	}
	tail := en.integrate(ctx.vMul(sV, du))
	answer := ast.Expr(ast.NewSub(ast.NewMul(en.linToAST(s, fInv), cloneExprAST(call)), en.linToAST(tail, fInv)))
	if p0 != nil {
		answer = ast.NewAdd(answer, en.linToAST(en.integrate(r.read(p0)), fInv))
	}
	return substituteSymbolAST(answer, epTName, cloneExprAST(r.tAST)), true
}

// ihepAnswer is the route; see the file comment.
func ihepAnswer(expr ast.Expr, variable string) (string, bool) {
	ans, ok := epRun(func() (ast.Expr, bool) { return ihepCore(expr, variable) })
	if !ok || ans == nil {
		return "", false
	}
	return strings.TrimSpace(formatExpr(epTidyAST(ans))), true
}

// inverseHyperbolicExpPolylogFallbackOutcome is the post-failure route of integrateExprPipeline.
func inverseHyperbolicExpPolylogFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || len(ihepCalls(parsed, variable)) != 1 || !epQuickShape(parsed, variable) {
		return nil, false
	}
	answer, ok := ihepAnswer(parsed, variable)
	if !ok {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "inverse-hyperbolic-exp-polylog declined %q\n", expr)
		}
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if ver.Certifies() {
		// Display only, as in expPolylogFallbackOutcome: the shorter sfbp display is used when it is itself
		// certified against the original integrand.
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
			fmt.Fprintf(os.Stderr, "inverse-hyperbolic-exp-polylog not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	if real, why := ihRealAxisAccept(expr, answer, variable, ihRouteParams(opts, parsed, variable)); !real {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "%s declined on the real axis for %q: %s\n", "inverse-hyperbolic-exp-polylog", expr, why)
		}
		return nil, false
	}
	reason := "By parts on the inverse hyperbolic call, D atanh(g) = D acoth(g) = D g/(1-g^2) (NIST Handbook 4.38.11, 4.38.14) rational in E = exp(u); the remaining polynomial times a rational function of E was integrated by partial fractions and the polylogarithm ladder (NIST 25.12.1-25.12.2); the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "inverse-hyperbolic-exp-polylog", "Inverse Hyperbolic of Exponentials Route", reason), true
}
