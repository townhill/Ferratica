package polynomial

// Trigonometric integrands with the radical (A + B*sin(u)^4)^(k/2), k odd, reduced to Legendre F, E, Pi
// (RUBI 4.1.5 special parametric rows). Post-failure route, outermost request only.
//
// CLASS. f = coef * sin(u)^es * cos(u)^ec * (A + B sin(u)^4)^(k/2) summed over terms (tan, cot, sec, csc, and
// integer powers of the radicand are exponents of sin and cos or of k), u = p*x + q. Two parity classes make
// the curve genus 1:
//   t-class  (es + ec even): t = tan u, sin^2 = t^2/(1+t^2), du = dt/(1+t^2), and
//            A + B sin^4 = Q(t)/(1+t^2)^2, Q = (A+B) t^4 + 2A t^2 + A;
//   c-class  (es odd, ec even): t = cos u, sin u du = -dt, and A + B sin^4 = Q(t) = B t^4 - 2B t^2 + (A+B).
// In both, f du = R(t) dt/y with y^2 = Q(t) = al t^4 + be t^2 + ga, R rational in t.
//
// MATHEMATICS (NIST Handbook chapter 19, 19.2.4, 19.2.5, 19.2.7; the half-angle map is derived here and
// tested numerically). Put rho^4 = ga/al and t = rho tan(theta/2). Then Q = 4 ga (1 - m sin^2 theta)/(1+cos theta)^2
// with m = (1 - kap)/2, kap = be rho^2/(2 ga), dt = rho dtheta/(1 + cos theta), so
//        R(t) dt / y = (rho / (2 sqrt(ga))) R(T(theta)) dtheta / Delta,  Delta = sqrt(1 - m sin^2 theta),
// T = rho sin theta/(1 + cos theta). The image is a rational function of sin theta, cos theta over ONE radical
// linear in sin^2 theta: the one-radical engine (mode ellipticModeSq, integrate_trig_elliptic*.go) reduces it
// to F(theta|m), E(theta|m), Pi(nu; theta|m) and elementary parts. rho and sqrt(ga) are carried through
// the engine as the stand-in symbols qr, qs (independent generators of K): every identity it proves holds for
// generic qr, qs, hence for the values rho, sqrt(ga) with their defining relations.
// The user's radical W = sqrt(A+B sin^4 u) equals eps * Y with Y = 2 sqrt(ga) Delta/((1+cos theta)(1+t^2)) (t-class)
// or Y = 2 sqrt(ga) Delta/(1+cos theta) (c-class) and eps = +-1 locally constant, kept as the written ratio.
// theta = 2 arctan(t/rho); the VALUE of the answer can jump where tan u or the amplitude folds (as RUBI's).
//
// ACCEPTANCE. Only verifyHypergeometricAnswerByComplexAD against the ORIGINAL integrand decides, then the
// real-axis check. A decline is "not handled", never a verdict.

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const (
	quartThetaVar = "qth"
	quartRhoSym   = "qr"
	quartSqrtSym  = "qs"
)

type quartTerm struct {
	coef   ast.Expr
	es, ec int
}

type quartData struct {
	terms       []quartTerm
	arg         ast.Expr
	aAST, bAST  ast.Expr
	base        ast.Expr // the radicand as written
	k           int      // the radical is base^(k/2), k odd
	cClass      bool
	al, be, ga  ast.Expr
	variable    string
	haveRadical bool
	argKey      string
	failed      bool
}

func qInt(n int) ast.Expr { return ast.NewInteger(big.NewInt(int64(n))) }

// quartMatchRadicand reads A + B sin(arg)^4 (x-free A, B).
func quartMatchRadicand(base ast.Expr, variable string) (arg, a, b ast.Expr, ok bool) {
	type tm struct {
		neg  bool
		expr ast.Expr
	}
	var flat []tm
	var walk func(e ast.Expr, neg bool)
	walk = func(e ast.Expr, neg bool) {
		if be, isB := e.(*ast.BinaryExpr); isB && (be.Op == ast.BinaryAdd || be.Op == ast.BinarySub) {
			walk(be.Left, neg)
			walk(be.Right, neg != (be.Op == ast.BinarySub))
			return
		}
		flat = append(flat, tm{neg, e})
	}
	walk(base, false)
	var aParts, bParts []ast.Expr
	for _, t := range flat {
		coef, sinArg, isQuartic := quartSplitSin4(t.expr, variable)
		term := coef
		if t.neg {
			term = ast.NewMul(qInt(-1), term)
		}
		switch {
		case !containsVariable(t.expr, variable):
			aParts = append(aParts, term)
		case isQuartic && (arg == nil || sfbpKey(arg) == sfbpKey(sinArg)):
			arg = sinArg
			bParts = append(bParts, term)
		default:
			return nil, nil, nil, false
		}
	}
	if arg == nil || len(aParts) == 0 || len(bParts) == 0 {
		return nil, nil, nil, false
	}
	return arg, quartSum(aParts), quartSum(bParts), true
}

func quartSum(parts []ast.Expr) ast.Expr {
	s := parts[0]
	for _, p := range parts[1:] {
		s = ast.NewAdd(s, p)
	}
	return s
}

// quartSplitSin4 splits c * sin(arg)^4 into the x-free c and arg.
func quartSplitSin4(e ast.Expr, variable string) (coef, arg ast.Expr, ok bool) {
	coef = sfbpOne()
	var factors []ast.Expr
	var flatten func(ast.Expr)
	flatten = func(n ast.Expr) {
		if b, isB := n.(*ast.BinaryExpr); isB && b.Op == ast.BinaryMul {
			flatten(b.Left)
			flatten(b.Right)
			return
		}
		factors = append(factors, n)
	}
	flatten(e)
	for _, f := range factors {
		if !containsVariable(f, variable) {
			coef = ast.NewMul(coef, f)
			continue
		}
		pw, isP := f.(*ast.BinaryExpr)
		if !isP || pw.Op != ast.BinaryPow || arg != nil {
			return nil, nil, false
		}
		call, isC := pw.Left.(*ast.CallExpr)
		n, okN := sfbpSmallInteger(pw.Right)
		if !isC || !okN || n != 4 || call.Callee == nil || strings.ToLower(call.Callee.Name) != "sin" || len(call.Args) != 1 {
			return nil, nil, false
		}
		arg = call.Args[0]
	}
	return coef, arg, arg != nil
}

// quartCollect accumulates the exponents of one product term; mult is the integer power applied so far.
func (q *quartData) collect(e ast.Expr, mult int, t *quartTerm) {
	if q.failed {
		return
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			t.coef = ast.NewMul(qInt(-1), t.coef)
		}
		q.collect(n.Expr, mult, t)
		return
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			q.collect(n.Left, mult, t)
			q.collect(n.Right, mult, t)
			return
		case ast.BinaryDiv:
			q.collect(n.Left, mult, t)
			q.collect(n.Right, -mult, t)
			return
		case ast.BinaryPow:
			q.collectPower(n, mult, t)
			return
		}
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 && q.takeRadical(n.Args[0], mult) {
			return
		}
		q.collectTrig(n, mult, t)
		return
	}
	if containsVariable(e, q.variable) {
		q.failed = true
		return
	}
	t.coef = ast.NewMul(t.coef, quartPowAST(e, mult))
}

func quartPowAST(e ast.Expr, mult int) ast.Expr {
	if mult == 1 {
		return cloneExprAST(e)
	}
	return ast.NewPower(cloneExprAST(e), qInt(mult))
}

func (q *quartData) collectPower(n *ast.BinaryExpr, mult int, t *quartTerm) {
	r, ok := ratOfExpr(n.Right)
	if !ok {
		if containsVariable(n.Left, q.variable) || containsVariable(n.Right, q.variable) {
			q.failed = true
			return
		}
		t.coef = ast.NewMul(t.coef, quartPowAST(n, mult))
		return
	}
	if r.IsInt() && r.Num().IsInt64() && abs64(r.Num().Int64()) <= 24 {
		q.collect(n.Left, mult*int(r.Num().Int64()), t)
		return
	}
	if r.Denom().Cmp(big.NewInt(2)) == 0 && r.Num().IsInt64() && abs64(r.Num().Int64()) <= 24 {
		if !q.takeRadical(n.Left, mult*int(r.Num().Int64())) {
			if containsVariable(n.Left, q.variable) {
				q.failed = true
				return
			}
			t.coef = ast.NewMul(t.coef, quartPowAST(n, mult))
		}
		return
	}
	q.failed = true
}

func abs64(v int64) int64 {
	if v < 0 {
		return -v
	}
	return v
}

// takeRadical records base^(m/2) when base is the quartic radicand; it reports whether it consumed the node.
func (q *quartData) takeRadical(base ast.Expr, m int) bool {
	if !containsVariable(base, q.variable) {
		return false
	}
	arg, a, b, ok := quartMatchRadicand(base, q.variable)
	if !ok || (q.haveRadical && sfbpKey(q.base) != sfbpKey(base)) {
		q.failed = true
		return true
	}
	if !q.haveRadical {
		q.haveRadical, q.base, q.arg, q.aAST, q.bAST = true, cloneExprAST(base), arg, a, b
		q.argKey = sfbpKey(arg)
	}
	q.k += m
	return true
}

func (q *quartData) collectTrig(n *ast.CallExpr, mult int, t *quartTerm) {
	if n.Callee == nil || len(n.Args) != 1 || !isTrigName(strings.ToLower(n.Callee.Name)) {
		q.failed = true
		return
	}
	if q.argKey == "" {
		q.argKey, q.arg = sfbpKey(n.Args[0]), n.Args[0]
	} else if q.argKey != sfbpKey(n.Args[0]) {
		q.failed = true
		return
	}
	switch strings.ToLower(n.Callee.Name) {
	case "sin":
		t.es += mult
	case "cos":
		t.ec += mult
	case "tan":
		t.es += mult
		t.ec -= mult
	case "cot":
		t.es -= mult
		t.ec += mult
	case "sec":
		t.ec -= mult
	default:
		t.es -= mult
	}
}

// quartTopTerms splits sums at the top level.
func quartTopTerms(e ast.Expr, neg bool, out *[]quartTermSrc) {
	if b, ok := e.(*ast.BinaryExpr); ok && (b.Op == ast.BinaryAdd || b.Op == ast.BinarySub) {
		quartTopTerms(b.Left, neg, out)
		quartTopTerms(b.Right, neg != (b.Op == ast.BinarySub), out)
		return
	}
	*out = append(*out, quartTermSrc{e, neg})
}

type quartTermSrc struct {
	e   ast.Expr
	neg bool
}

// quartAnalyse reads the integrand; ok only for the class of the file comment.
func quartAnalyse(parsed ast.Expr, variable string) (*quartData, bool) {
	q := &quartData{variable: variable}
	var srcs []quartTermSrc
	quartTopTerms(parsed, false, &srcs)
	k0 := 0
	for i, s := range srcs {
		q.k = 0
		t := quartTerm{coef: sfbpOne()}
		if s.neg {
			t.coef = qInt(-1)
		}
		q.collect(s.e, 1, &t)
		if q.failed || !q.haveRadical || q.k%2 == 0 {
			return nil, false
		}
		if i == 0 {
			k0 = q.k
		} else if q.k != k0 {
			return nil, false
		}
		q.terms = append(q.terms, t)
	}
	q.k = k0
	return q, q.classify()
}

// classify fixes the parity class and the quartic coefficients.
func (q *quartData) classify() bool {
	if len(q.terms) == 0 {
		return false
	}
	for i, t := range q.terms {
		tClass := (t.es+t.ec)%2 == 0
		cClass := t.es%2 != 0 && t.ec%2 == 0
		if !tClass && !cClass {
			return false
		}
		if i == 0 {
			q.cClass = !tClass
		} else if q.cClass != !tClass {
			return false
		}
	}
	a, b := q.aAST, q.bAST
	if q.cClass {
		q.al, q.be, q.ga = cloneExprAST(b), ast.NewMul(qInt(-2), cloneExprAST(b)), ast.NewAdd(cloneExprAST(a), cloneExprAST(b))
	} else {
		q.al, q.be, q.ga = ast.NewAdd(cloneExprAST(a), cloneExprAST(b)), ast.NewMul(qInt(2), cloneExprAST(a)), cloneExprAST(a)
	}
	return true
}

func quartRun(parsed ast.Expr, variable string, params []string, opts *IntegrateOptions) (answer string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "trig-elliptic-quartic panic: %v\n", r)
			}
			answer, ok = "", false
		}
	}()
	q, good := quartAnalyse(parsed, variable)
	if !good {
		return "", false
	}
	return q.integrate(params, opts)
}

func quartShape(e ast.Expr, variable string) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow {
				if k, ok := sfbpSmallInteger(v.Right); ok && k == 4 {
					if c, isC := v.Left.(*ast.CallExpr); isC && c.Callee != nil && strings.EqualFold(c.Callee.Name, "sin") {
						found = true
					}
				}
			}
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			for _, a := range v.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return found && ellipticTrigShape(e, variable)
}

// trigEllipticQuartic is the post-failure route of integrateExprPipeline.
func trigEllipticQuarticFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !quartShape(parsed, variable) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	answer, ok := quartRun(parsed, variable, params, opts)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "trig-elliptic-quartic not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	if okReal, why := lpRealAxisAccept(expr, answer, variable); !okReal && why != lpNoRealSample {
		return nil, false
	}
	if _, bad := radicalRelationDefect(answer, variable, params); bad {
		return nil, false
	}
	reason := "Half-angle map t = rho tan(theta/2) of the biquadratic quartic y^2 = al t^4 + be t^2 + ga (t = tan u or cos u) to Legendre " +
		"form (NIST Handbook 19.2.4, 19.2.5, 19.2.7), reduced to F, E, Pi by the exact Legendre reduction over the parameter field; the locally " +
		"constant ratio of the user's radical to the principal one is kept as written. The answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "trig-elliptic-quartic", "Trigonometric Elliptic Reduction, Quartic Radicand", reason), true
}
