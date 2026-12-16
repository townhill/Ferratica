package polynomial

// Polynomial times a trigonometric radical, integrated by parts down to the polynomial's degree 0
// (RUBI 4.1.x / 4.2.x: x^2/sin(u)^(3/2) + x^2*sqrt(sin(u)) and its cos / csc / sec twins). Post-failure
// route, outermost request only.
//
// CLASS. f(x) = sum_{k=0}^{n} x^k r_k(x), n >= 1, where every r_k is a sum of terms (an x-free
// coefficient) times a product of powers of trigonometric calls of the variable, at least one of them a
// fractional power (a trigonometric radical), and x occurs nowhere else.
//
// MATHEMATICS (elementary calculus, the integration by parts d/dx[x^k G] = x^k G' + k x^(k-1) G).
//  1. Take the top power n. If r_n has an ELEMENTARY antiderivative G_n (decided by the ordinary pipeline
//     as a nested request, which never reaches a special-function route), then
//        int x^n r_n + (lower terms) = x^n G_n + int [ (lower terms) - n x^(n-1) G_n ],
//     that is r_(n-1) is replaced by r_(n-1) - n G_n and the degree drops by one.
//  2. Repeat down to k = 1. What is left is the x-free integral of r_0', which is a nested request when it
//     is elementary and otherwise the one-radical elliptic reduction (integrate_trig_elliptic.go: F, E,
//     Pi of NIST Handbook 19.2.4, 19.2.5, 19.2.7).
//  The point of the class: each r_k alone may have NO elementary antiderivative while a SUM does
//  (sin^(-3/2) + sin^(1/2) = d/du[-2 cos u / sqrt(sin u)]: the elliptic parts F and E cancel), and the
//  term-by-term by-parts of the special-function route never sees it. A stage whose r_k has no elementary
//  antiderivative declines: this route does not integrate by parts over an elliptic G.
//
// ACCEPTANCE. Only verifyHypergeometricAnswerByComplexAD against the ORIGINAL integrand decides (and the
// real-axis check of lpRealAxisAccept when the evaluator can decide it); the pipeline's radicalRelationDefect
// veto applies. A decline is "not handled", never a verdict.

import (
	"fmt"
	"math/big"
	"os"

	"ferratica/ast"
	"ferratica/parser"
)

const trbpMaxDegree = 6

// trbpTerm is one additive term x^k * coef * carrier of the integrand.
type trbpTerm struct {
	k       int
	coef    ast.Expr
	carrier ast.Expr
}

func trbpHasFractionalTrigPower(e ast.Expr, variable string) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow && containsVariable(v.Left, variable) {
				if r, ok := ratOfExpr(v.Right); ok && !r.IsInt() {
					found = true
				}
			}
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			if v.Callee != nil && v.Callee.Name == "sqrt" && len(v.Args) == 1 && containsVariable(v.Args[0], variable) {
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

// trbpOnlyInTrigArguments reports that the variable of e occurs only inside the arguments of
// sin, cos, tan, cot, sec, csc calls (never as a bare factor or in any other function).
func trbpOnlyInTrigArguments(e ast.Expr, variable string) bool {
	switch v := e.(type) {
	case *ast.Symbol:
		return v.Name != variable
	case *ast.BinaryExpr:
		return trbpOnlyInTrigArguments(v.Left, variable) && trbpOnlyInTrigArguments(v.Right, variable)
	case *ast.UnaryExpr:
		return trbpOnlyInTrigArguments(v.Expr, variable)
	case *ast.CallExpr:
		if v.Callee != nil && isTrigName(v.Callee.Name) {
			return true
		}
		for _, a := range v.Args {
			if !trbpOnlyInTrigArguments(a, variable) {
				return false
			}
		}
	}
	return true
}

// trbpAdditiveTerms flattens sums and differences, carrying the sign into the term.
func trbpAdditiveTerms(e ast.Expr, negate bool, out *[]ast.Expr) {
	switch v := e.(type) {
	case *ast.BinaryExpr:
		if v.Op == ast.BinaryAdd || v.Op == ast.BinarySub {
			trbpAdditiveTerms(v.Left, negate, out)
			trbpAdditiveTerms(v.Right, negate != (v.Op == ast.BinarySub), out)
			return
		}
	case *ast.UnaryExpr:
		if v.Op == ast.UnaryMinus {
			trbpAdditiveTerms(v.Expr, !negate, out)
			return
		}
	}
	if negate {
		e = sfbpNegate(e)
	}
	*out = append(*out, e)
}

// trbpSplitTerm reads one term as x^k * coef * carrier. ok is false when the variable occurs outside
// the power x^k (k a small nonnegative integer) and the trigonometric arguments.
func trbpSplitTerm(term ast.Expr, variable string) (trbpTerm, bool) {
	nums, dens, sign := collectMulFactors(term)
	t := trbpTerm{coef: sfbpOne(), carrier: sfbpOne()}
	if sign < 0 {
		t.coef = sfbpNegate(t.coef)
	}
	place := func(f ast.Expr, inverse bool) bool {
		if !containsVariable(f, variable) {
			if inverse {
				t.coef = ast.NewDiv(t.coef, f)
			} else {
				t.coef = ast.NewMul(t.coef, f)
			}
			return true
		}
		if v, ok := f.(*ast.Symbol); ok && v.Name == variable {
			if inverse {
				return false
			}
			t.k++
			return true
		}
		if b, ok := f.(*ast.BinaryExpr); ok && b.Op == ast.BinaryPow {
			if base, isSym := b.Left.(*ast.Symbol); isSym && base.Name == variable {
				n, okN := sfbpSmallInteger(b.Right)
				if !okN || n < 1 || inverse {
					return false
				}
				t.k += int(n)
				return true
			}
		}
		if !trbpOnlyInTrigArguments(f, variable) {
			return false
		}
		if inverse {
			t.carrier = ast.NewDiv(t.carrier, f)
		} else {
			t.carrier = ast.NewMul(t.carrier, f)
		}
		return true
	}
	for _, f := range nums {
		if !place(f, false) {
			return t, false
		}
	}
	for _, f := range dens {
		if !place(f, true) {
			return t, false
		}
	}
	return t, t.k <= trbpMaxDegree
}

// trbpCarrier reads a carrier as M^q or N M^q (a 0 or 1) of one trig family, recording the atoms.
type trbpReader struct {
	ty       trbpType
	haveType bool
	argKey   string
	arg      ast.Expr
	mainAST  ast.Expr
}

func (r *trbpReader) factor(f ast.Expr, inverse bool) (name string, q *big.Rat, ok bool) {
	q = big.NewRat(1, 1)
	if b, isPow := f.(*ast.BinaryExpr); isPow && b.Op == ast.BinaryPow {
		e, okE := ratOfExpr(b.Right)
		if !okE {
			return "", nil, false
		}
		q, f = e, b.Left
	}
	c, isCall := f.(*ast.CallExpr)
	if !isCall || c.Callee == nil || len(c.Args) != 1 {
		return "", nil, false
	}
	name = c.Callee.Name
	if name == "sqrt" {
		inner, isPow := c.Args[0].(*ast.CallExpr)
		if !isPow || inner.Callee == nil || len(inner.Args) != 1 {
			return "", nil, false
		}
		c, name, q = inner, inner.Callee.Name, new(big.Rat).Mul(q, big.NewRat(1, 2))
	}
	if _, known := trbpTypes[name]; !known {
		if name != "cot" && name != "tan" {
			return "", nil, false
		}
	}
	key := sfbpKey(c.Args[0])
	if r.argKey == "" {
		r.argKey, r.arg = key, c.Args[0]
	} else if r.argKey != key {
		return "", nil, false
	}
	if inverse {
		q = new(big.Rat).Neg(q)
	}
	if !q.IsInt() && !r.haveType {
		if ty, okT := trbpTypes[name]; okT {
			r.ty, r.haveType, r.mainAST = ty, true, c
		}
	}
	return name, q, true
}

// read returns the exponent of M and whether N is present, once the main atom is known.
func (r *trbpReader) carrier(carrier ast.Expr) (q *big.Rat, withN bool, ok bool) {
	nums, dens, _ := collectMulFactors(carrier)
	type item struct {
		name string
		q    *big.Rat
	}
	var items []item
	for _, side := range []struct {
		fs  []ast.Expr
		inv bool
	}{{nums, false}, {dens, true}} {
		for _, f := range side.fs {
			if n, isNum := f.(*ast.NumberLiteral); isNum && n.Value.Cmp(big.NewRat(1, 1)) == 0 {
				continue
			}
			name, e, okF := r.factor(f, side.inv)
			if !okF {
				return nil, false, false
			}
			items = append(items, item{name, e})
		}
	}
	q = new(big.Rat)
	for _, it := range items {
		switch it.name {
		case r.ty.main:
			q.Add(q, it.q)
		case r.ty.comp:
			if !it.q.IsInt() || it.q.Cmp(big.NewRat(1, 1)) != 0 || withN {
				return nil, false, false
			}
			withN = true
		default:
			return nil, false, false
		}
	}
	return q, withN, true
}

// trbpGroups returns r_k as a family function per power k of x, the top power, the reader and ok.
func trbpGroups(cx *ekCtx, parsed ast.Expr, variable string) (map[int]*trbpFn, int, *trbpReader, bool) {
	var terms []ast.Expr
	trbpAdditiveTerms(parsed, false, &terms)
	var split []trbpTerm
	rd := &trbpReader{}
	for _, term := range terms {
		t, ok := trbpSplitTerm(term, variable)
		if !ok {
			return nil, 0, nil, false
		}
		split = append(split, t)
		nums, dens, _ := collectMulFactors(t.carrier)
		for _, f := range append(append([]ast.Expr(nil), nums...), dens...) {
			if _, _, okF := rd.factor(f, false); !okF {
				if n, isNum := f.(*ast.NumberLiteral); isNum && n.Value.Cmp(big.NewRat(1, 1)) == 0 {
					continue
				}
				return nil, 0, nil, false
			}
		}
	}
	if !rd.haveType {
		return nil, 0, nil, false
	}
	groups := map[int]*trbpFn{}
	top := 0
	for _, t := range split {
		q, withN, ok := rd.carrier(t.carrier)
		if !ok {
			return nil, 0, nil, false
		}
		c, err := ekFromAST(cx, t.coef, variable)
		if err != nil {
			return nil, 0, nil, false
		}
		if groups[t.k] == nil {
			groups[t.k] = newTrbpFn()
		}
		if withN {
			groups[t.k].addBeta(cx, q, c)
		} else {
			groups[t.k].addAlpha(cx, q, c)
		}
		if t.k > top {
			top = t.k
		}
	}
	return groups, top, rd, top >= 1
}

// trbpAnswer runs the by-parts descent and returns the answer text.
func trbpAnswer(parsed ast.Expr, variable string, params []string, opts *IntegrateOptions) (string, bool) {
	cx := newEkCtx()
	groups, top, rd, ok := trbpGroups(cx, parsed, variable)
	if !ok {
		return "", false
	}
	du, okD := sfbpParse(computeDerivative(rd.arg, variable))
	if !okD || containsVariable(du, variable) {
		return "", false
	}
	f, err := ekFromAST(cx, du, variable)
	if err != nil || f.IsZero() {
		return "", false
	}
	invF, err := ekInv(cx, f)
	if err != nil {
		return "", false
	}
	compAST := ast.NewCall(rd.ty.comp, cloneExprAST(rd.arg))
	x := ast.NewVar(variable)
	var answer ast.Expr = sfbpZero()
	for k := top; k >= 0; k-- {
		r := groups[k]
		if r == nil {
			continue
		}
		g, left, okI := rd.ty.integrate(cx, r)
		if !okI {
			return "", false
		}
		g = g.scaled(cx, invF)
		left = left.scaled(cx, invF)
		if len(left.alpha) > 0 && k > 0 {
			return "", false // no elementary antiderivative at a stage that is integrated by parts again
		}
		gAST, errG := trbpFnToAST(g, rd.mainAST, compAST)
		if errG != nil {
			return "", false
		}
		if k > 0 {
			answer = ast.NewAdd(answer, ast.NewMul(ast.NewPower(cloneExprAST(x), ast.NewInteger(big.NewInt(int64(k)))), gAST))
			next := g.scaled(cx, ekConst(-int64(k)))
			if groups[k-1] == nil {
				groups[k-1] = newTrbpFn()
			}
			groups[k-1] = groups[k-1].plus(cx, next)
			continue
		}
		answer = ast.NewAdd(answer, gAST)
		if len(left.alpha) > 0 {
			// the non-elementary part: lambda_(+-1/2) M^(+-1/2) du = lambda * f * (dx integrand) ...
			tailAST, errT := trbpFnToAST(left.scaled(cx, f), rd.mainAST, compAST)
			if errT != nil {
				return "", false
			}
			elliptic, okE := ellipticRun(tailAST, variable, params, opts)
			if !okE {
				return "", false
			}
			tail, okP := sfbpParse(elliptic)
			if !okP {
				return "", false
			}
			answer = ast.NewAdd(answer, tail)
		}
	}
	return sfbpKey(answer), true
}

// trigRadicalByPartsFallbackOutcome is the post-failure route of integrateExprPipeline.
func trigRadicalByPartsFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !trbpHasFractionalTrigPower(parsed, variable) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	answer, ok := trbpRun(parsed, variable, params, opts)
	if !ok {
		// x*sin(u)*sqrt(sec(u)) = x*sin(u)*cos(u)^(-1/2) up to a locally constant unit
		// (integrate_trig_elliptic_radical_split.go).
		answer, ok = runOnRadicalSplits(parsed, variable, false, func(split ast.Expr) (string, bool) {
			return trbpRun(split, variable, params, opts)
		})
	}
	if !ok {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "trig-radical-by-parts decline on %q\n", expr)
		}
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "trig-radical-by-parts not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	if okReal, why := lpRealAxisAccept(expr, answer, variable); !okReal && why != lpNoRealSample {
		return nil, false
	}
	if defect, bad := radicalRelationDefect(answer, variable, params); bad {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "trig-radical-by-parts radical relation defect on %q: %s\n", expr, defect)
		}
		return nil, false
	}
	reason := "Integration by parts of x^k times a trigonometric radical, each stage's coefficient having an elementary antiderivative " +
		"(the elliptic parts cancel within a sum), the remaining x-free integral elementary or reduced to Legendre F, E, Pi " +
		"(NIST Handbook 19.2.4, 19.2.5, 19.2.7); the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "trig-radical-by-parts", "Trigonometric Radical by Parts", reason), true
}

func trbpRun(parsed ast.Expr, variable string, params []string, opts *IntegrateOptions) (answer string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "trig-radical-by-parts panic: %v\n", r)
			}
			answer, ok = "", false
		}
	}()
	return trbpAnswer(parsed, variable, params, opts)
}
