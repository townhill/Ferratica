package polynomial

// A rational function of ONE monomial logarithm times a polylogarithm, over x (RUBI 3.3 "Logarithms",
// batch 22 family E, round 2): the class
//
//	int  (1/x) * sum_m r_m(T) * Li_(s+m)(u) dx,
//
// where T = a call log(c*x^n) (or log(x)) with x*DT = n free of x, u has x*Du/u = q free of x, the order s
// is a literal or a SYMBOL (the offsets m are integers), and each r_m is a rational function of T over the
// parameters (the user writes it as powers of a + b*log(c*x^n)).
//
// THE MATHEMATICS. NIST Handbook 25.12.10, Li_s(z) = sum_{k>=1} z^k/k^s, differentiated termwise:
// z*d/dz Li_s = Li_(s-1) (25.12.2 for s = 2), so D Li_(s+1)(u) = (q/x) Li_s(u) for every s. The ansatz
//
//	F = sum_m c_m(T) Li_m(u)      has      x*DF = sum_m [ n*c_m'(T) + q*c_(m+1)(T) ] Li_m(u)
//
// (c_m' = d c_m/dT), so F' = integrand exactly when n*c_m' + q*c_(m+1) = r_m for every order m. Starting
// at the lowest order with c = 0 (the coefficient of Li_(m-1), q*c_m, must vanish there), the system is
// solved UPWARD, c_(m+1) = (r_m - n*c_m')/q, and it closes when c becomes 0 above the highest order. For
// polynomial r_m this is repeated integration by parts (int P Li_s dx/x = (P Li_(s+1) - n int P' Li_(s+1) dx/x)/q);
// for rational r_m it closes only when the pair of terms is an exact derivative, e.g.
// q*Li_(k-1)/(b*n*x*(a+b*log(c*x^n))) - Li_k/(x*(a+b*log(c*x^n))^2) = D[Li_k/(b*n*(a+b*log(c*x^n)))].
// When it does not close (the integrand is not of this form, RUBI leaves it unintegrated) the route
// DECLINES: never a verdict.
//
// The user's calls stay as written, only D T and D u are used, and the answer is accepted only after the
// complex-AD certificate against the ORIGINAL integrand and the real-axis check of the log-polylog route.
// A POST-FAILURE fallback, outermost request only.

import (
	"fmt"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const (
	tlMaxSteps = 6 // degree of r in T plus one: the upward system closes within it or is declined
	tlMaxTerms = 48
)

type tlEngine struct {
	variable string
	tvar     string // the symbol standing for T
	p        *plgEngine
	tEng     *sfbpEngine // tidy over the symbol T
	tCall    ast.Expr
	tKey     string
	base     *plgAtom
	r        map[int]ast.Expr // offset -> r_m(T), free of x
	maxOff   int
	minOff   int
}

func tlSupportedCall(c *ast.CallExpr) bool {
	if c.Callee == nil {
		return false
	}
	name := strings.ToLower(c.Callee.Name)
	return name == "log" || plgIsPolylogName(name)
}

// findT records the one log call of the variable and rejects any other call of the variable.
func (t *tlEngine) findT(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		if !containsVariable(n, t.variable) {
			return true
		}
		if !tlSupportedCall(n) {
			return false
		}
		if plgIsPolylogName(n.Callee.Name) {
			return !containsVariable(n.Args[0], t.variable) && t.noOtherCalls(n.Args[1])
		}
		if len(n.Args) != 1 || !t.noOtherCalls(n.Args[0]) {
			return false
		}
		key := sfbpKey(n)
		if t.tCall == nil {
			if _, ok := t.xDerivative(n); !ok {
				return false
			}
			t.tCall, t.tKey = n, key
			return true
		}
		return key == t.tKey
	case *ast.BinaryExpr:
		return t.findT(n.Left) && t.findT(n.Right)
	case *ast.UnaryExpr:
		return t.findT(n.Expr)
	}
	return true
}

// xDerivative is x*De, which must be free of x.
func (t *tlEngine) xDerivative(e ast.Expr) (ast.Expr, bool) {
	d, ok := t.p.derivative(e)
	if !ok {
		return nil, false
	}
	v := t.p.tidy(ast.NewMul(ast.NewVar(t.variable), d))
	if containsVariable(v, t.variable) {
		return nil, false
	}
	return v, true
}

func (t *tlEngine) noOtherCalls(e ast.Expr) bool { return !plgHasCallOfVariable(e, t.variable) }

// readTerm reads one additive term as r(T) * atom / x: the offset of its order and the coefficient r.
func (t *tlEngine) readTerm(term ast.Expr) (int, ast.Expr, bool) {
	nums, dens, sign := collectMulFactors(term)
	var atom *plgAtom
	rest, rT := sfbpOne(), sfbpOne()
	put := func(f ast.Expr, inverse bool) bool {
		if a, ok := plgAtomOf(f, t.variable); ok && !inverse {
			if atom != nil {
				return false
			}
			atom = &a
			return true
		}
		if plgMentions(f, t.variable) {
			return false
		}
		var target *ast.Expr = &rest
		g := f
		if t.tCall != nil && sfbpContainsKey(f, t.tKey) {
			g = sfbpReplaceSubexpr(cloneExprAST(f), t.tKey, ast.NewVar(t.tvar))
			target = &rT
		}
		if inverse {
			*target = ast.NewDiv(*target, cloneExprAST(g))
		} else {
			*target = ast.NewMul(*target, cloneExprAST(g))
		}
		return true
	}
	for _, f := range nums {
		if !put(f, false) {
			return 0, nil, false
		}
	}
	for _, f := range dens {
		if !put(f, true) {
			return 0, nil, false
		}
	}
	if atom == nil {
		return 0, nil, false
	}
	xr := t.p.tidy(ast.NewMul(ast.NewVar(t.variable), rest))
	if containsVariable(xr, t.variable) {
		return 0, nil, false
	}
	off, ok := t.offsetOf(*atom)
	if !ok {
		return 0, nil, false
	}
	coef := ast.Expr(ast.NewMul(xr, rT))
	if sign < 0 {
		coef = sfbpNegate(coef)
	}
	return off, coef, true
}

// offsetOf is the integer m with order = base order + m, on the same argument.
func (t *tlEngine) offsetOf(a plgAtom) (int, bool) {
	if t.base == nil {
		t.base = &a
		return 0, true
	}
	if a.uKey() != t.base.uKey() {
		return 0, false
	}
	diff := t.p.tidy(ast.NewSub(cloneExprAST(a.order), cloneExprAST(t.base.order)))
	k, ok := sfbpSmallInteger(diff)
	if !ok || k < -16 || k > 16 {
		return 0, false
	}
	return int(k), true
}

func (t *tlEngine) collect(work ast.Expr) bool {
	terms := sfbpDistribute(work)
	if len(terms) == 0 || len(terms) > tlMaxTerms {
		return false
	}
	t.r = map[int]ast.Expr{}
	first := true
	for _, term := range terms {
		off, coef, ok := t.readTerm(term)
		if !ok {
			return false
		}
		if prev, seen := t.r[off]; seen {
			coef = ast.NewAdd(prev, coef)
		}
		t.r[off] = coef
		if first || off < t.minOff {
			t.minOff = off
		}
		if first || off > t.maxOff {
			t.maxOff = off
		}
		first = false
	}
	return t.base != nil
}

func (t *tlEngine) dT(c ast.Expr) (ast.Expr, bool) {
	if !sfbpContainsKey(c, t.tvar) {
		return sfbpZero(), true
	}
	return sfbpParse(computeDerivative(c, t.tvar))
}

// solve runs the upward system and returns the antiderivative.
func (t *tlEngine) solve(q, n ast.Expr) (ast.Expr, bool) {
	var total ast.Expr
	c := sfbpZero() // c_(minOff)
	for m := t.minOff; m <= t.maxOff+tlMaxSteps; m++ {
		r, ok := t.r[m]
		if !ok {
			r = sfbpZero()
		}
		dc, okD := t.dT(c)
		if !okD {
			return nil, false
		}
		next := t.tEng.tidy(ast.NewDiv(ast.NewSub(cloneExprAST(r), ast.NewMul(cloneExprAST(n), dc)), cloneExprAST(q)))
		if sfbpIsZero(next) {
			if m >= t.maxOff {
				return total, total != nil
			}
			c = sfbpZero()
			continue
		}
		c = next
		piece := ast.NewMul(sfbpReplaceSymbol(c, t.tvar, t.tCall), t.base.shifted(int64(m+1), t.p.s).expr())
		total = sfbpAdd(total, piece)
	}
	return nil, false
}

func sfbpReplaceSymbol(e ast.Expr, name string, to ast.Expr) ast.Expr {
	if to == nil {
		return e
	}
	return substituteSymbolAST(cloneExprAST(e), name, cloneExprAST(to))
}

func tlCore(work ast.Expr, variable string, safe []string) (ast.Expr, bool) {
	tvar := freshVariableName("tqtl", work)
	p := &plgEngine{variable: variable, s: &sfbpEngine{variable: variable, params: safe, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}}
	t := &tlEngine{variable: variable, tvar: tvar, p: p,
		tEng: &sfbpEngine{variable: tvar, params: safe, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}}
	if !t.findT(work) || !t.collect(work) {
		return nil, false
	}
	q, ok := p.homogeneity(t.base.u)
	if !ok || sfbpIsZero(q) {
		return nil, false
	}
	n := sfbpOne()
	if t.tCall != nil {
		nn, okN := t.xDerivative(t.tCall)
		if !okN || sfbpIsZero(nn) {
			return nil, false
		}
		n = nn
	}
	for k, v := range t.r {
		t.r[k] = t.tEng.tidy(v)
	}
	return t.solve(q, n)
}

func integrateTLadderAnswer(parsed ast.Expr, variable string, params []string) (string, bool) {
	renames := map[string]string{}
	work := cloneExprAST(parsed)
	var safe []string
	for _, p := range params {
		if lpReserved[p] {
			fresh := freshVariableName("qtl"+p, work)
			renames[fresh] = p
			work = substituteSymbolAST(work, p, ast.NewVar(fresh))
			safe = append(safe, fresh)
			continue
		}
		safe = append(safe, p)
	}
	total, ok := tlCore(work, variable, safe)
	if !ok {
		return "", false
	}
	for fresh, orig := range renames {
		total = substituteSymbolAST(total, fresh, ast.NewVar(orig))
	}
	disp := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	return disp.display(total), true
}

func integrateTLadderRun(parsed ast.Expr, variable string, params []string) (answer string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			answer, ok = "", false
		}
	}()
	return integrateTLadderAnswer(parsed, variable, params)
}

// logPolylogTLadderFallbackOutcome is the post-failure route of integrateExprPipeline for this class.
func logPolylogTLadderFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !plgMentions(parsed, variable) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	answer, ok := integrateTLadderRun(parsed, variable, params)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "log-polylog-tladder not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	if real, why := lpRealAxisAccept(expr, answer, variable); !real {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "log-polylog-tladder declined on the real axis for %q: %s\n", expr, why)
		}
		return nil, false
	}
	reason := "A rational function of one monomial logarithm times a polylogarithm over x, integrated by the upward order ladder " +
		"(NIST Handbook 25.12.10: z d/dz Li_s(z) = Li_(s-1)(z)); the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "log-polylog-tladder", "Logarithm times Polylogarithm Ladder", reason), true
}
