package polynomial

// Integrands LINEAR in polylogarithm calls Li_s(u), reduced along the order ladder (RUBI 8.8
// "Polylogarithm function", batch 26).
//
// THE CLASS. A finite sum of terms A(x)*Li_s(u(x)), plus terms free of polylogarithms, where s is free of
// x and A is free of polylogarithms (A may carry logarithms, powers with symbolic exponents, ...). The call
// polylog(s, u) stays exactly as the user wrote it: only its derivative is used.
//
// THE MATHEMATICS. NIST Handbook 25.12.10, Li_s(z) = sum_{k>=1} z^k/k^s, differentiated termwise:
//
//	D Li_s(u) = w*Li_(s-1)(u),  w = Du/u,   Li_1(u) = -log(1-u) (25.12.2 for s = 2),  Li_0(u) = u/(1-u).
//
// w is computed structurally (plgEngine.dlog): a product is a sum, u^n is n*Du/u, c^g is log(c)*Dg, so
// that a*x^q, c*(a+b*x), e*((a+b*x)/(c+d*x))^n and d*(F^(c*(a+b*x)))^p all have a rational or constant w.
// The steps, each a derivative identity (so valid on every branch; the answer is accepted only after the
// complex-AD certificate against the ORIGINAL integrand):
//
//	(raise)      A = c*w, c free of x:                int A*Li_s(u) = c*Li_(s+1)(u).
//	(raise, w constant) A a polynomial Q(x):          int Q*Li_s(u) = sum_j (-1)^j Q^(j)*Li_(s+1+j)(u)/w^(j+1).
//	(lower)      P = int A:                           int A*Li_s(u) = P*Li_s(u) - int P*w*Li_(s-1)(u).
//	(tail)       G with x*DG/G = lambda and x*Du/u = q both free of x, beta = (lambda+1)/q:
//	             int G/(1-u) = G*x/(lambda+1) * 2F1(1, beta; beta+1; u),
//	             since F = 2F1(1, beta; beta+1; u) = beta*sum u^k/(beta+k) (15.2.1) satisfies
//	             u*F' + beta*F = beta/(1-u).
//
// The ladder of an integer order ends at Li_1 = -log(1-u) and Li_0 = u/(1-u), which go to the existing
// pipeline as nested requests (the logarithm-polylogarithm engine of integrate_log_polylog.go among its
// routes). A symbolic or non-integer order has no bottom: only the raising steps and a bounded number of
// lowering steps are tried (the sum Li_(-3/2)(a*x) + Li_(-1/2)(a*x) = D(x*Li_(-1/2)(a*x)) closes after one).
// Terms the steps do not reduce (a product of two polylogarithms, a logarithm times Li_s) are offered to
// the pipeline once: the exact core reads polylog(n, u) of a literal integer order as a primitive
// (builder_polylog.go). Anything else is DECLINED, never a verdict. A POST-FAILURE fallback only.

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

const (
	plgMaxIterations    = 48 // ladder steps of one request
	plgMaxDepth         = 2  // nesting of P = int A through coefficients that carry polylogarithms
	plgMaxOpenLowerings = 3  // lowering steps of a symbolic or non-integer order
	plgMaxRaiseDegree   = 12 // degree of Q in the constant-w raising ladder
	plgMaxTerms         = 64 // additive terms of an integrand
)

// plgAtom is one call polylog(order, u) of the integration variable.
type plgAtom struct {
	order ast.Expr
	lit   *big.Rat // the order when it is a number
	u     ast.Expr
}

func (a plgAtom) uKey() string { return sfbpKey(a.u) }

func (a plgAtom) key() string {
	if a.lit != nil {
		return a.lit.RatString() + "|" + a.uKey()
	}
	return sfbpKey(a.order) + "|" + a.uKey()
}

// integerOrder reports a literal integer order.
func (a plgAtom) integerOrder() (int64, bool) {
	if a.lit == nil || !a.lit.IsInt() || !a.lit.Num().IsInt64() {
		return 0, false
	}
	return a.lit.Num().Int64(), true
}

type plgGroup struct {
	atom plgAtom
	coef ast.Expr
}

type plgEngine struct {
	variable string
	s        *sfbpEngine
	open     int    // lowering steps of non-integer orders so far
	steps    int    // ladder steps so far
	top      string // the request's integrand: the pipeline has already declined it
	// refs are the arguments of the logarithms the integrand already carries (its own log calls and
	// 1-u of every atom met): a primitive is rewritten over them (alignLogs).
	refs []ast.Expr
}

func plgDebug(format string, args ...any) {
	if os.Getenv("BL_PLG_DEBUG") != "" {
		fmt.Fprintf(os.Stderr, "polylog-ladder: "+format+"\n", args...)
	}
}

func plgIsPolylogName(name string) bool {
	return strings.EqualFold(name, "polylog") || strings.EqualFold(name, "polylogarithm")
}

// plgAtomOf reads polylog(s, u) with s free of the variable and u not.
func plgAtomOf(e ast.Expr, variable string) (plgAtom, bool) {
	c, ok := e.(*ast.CallExpr)
	if !ok || c.Callee == nil || !plgIsPolylogName(c.Callee.Name) || len(c.Args) != 2 {
		return plgAtom{}, false
	}
	if containsVariable(c.Args[0], variable) || !containsVariable(c.Args[1], variable) {
		return plgAtom{}, false
	}
	atom := plgAtom{order: c.Args[0], u: c.Args[1]}
	if r, okR := extractNumericConstant(c.Args[0]); okR && r != nil {
		atom.lit = r
	}
	return atom, true
}

// plgMentions reports a polylog call that depends on the variable.
func plgMentions(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && plgIsPolylogName(n.Callee.Name) && containsVariable(n, variable) {
			return true
		}
		for _, a := range n.Args {
			if plgMentions(a, variable) {
				return true
			}
		}
	case *ast.BinaryExpr:
		return plgMentions(n.Left, variable) || plgMentions(n.Right, variable)
	case *ast.UnaryExpr:
		return plgMentions(n.Expr, variable)
	}
	return false
}

// plgHasCallOfVariable reports any function call that depends on the variable.
func plgHasCallOfVariable(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		return containsVariable(n, variable)
	case *ast.BinaryExpr:
		return plgHasCallOfVariable(n.Left, variable) || plgHasCallOfVariable(n.Right, variable)
	case *ast.UnaryExpr:
		return plgHasCallOfVariable(n.Expr, variable)
	}
	return false
}

// plgNumericShape reports an expression whose powers of the variable all have numeric exponents: the
// class the pipeline integrates in closed form, where a symbolic exponent needs the 2F1 tail.
func plgNumericShape(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "log") {
			// log(c*(d+e*x)^n) is one symbol with a rational derivative for the logarithm engine.
			return true
		}
		for _, a := range n.Args {
			if !plgNumericShape(a, variable) {
				return false
			}
		}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if containsVariable(n.Right, variable) {
				return false
			}
			if containsVariable(n.Left, variable) {
				if _, ok := extractNumericConstant(n.Right); !ok {
					return false
				}
			}
		}
		return plgNumericShape(n.Left, variable) && plgNumericShape(n.Right, variable)
	case *ast.UnaryExpr:
		return plgNumericShape(n.Expr, variable)
	}
	return true
}

// shifted returns the atom of order s+k on the same argument.
func (a plgAtom) shifted(k int64, s *sfbpEngine) plgAtom {
	out := plgAtom{u: a.u}
	if a.lit != nil {
		out.lit = new(big.Rat).Add(a.lit, big.NewRat(k, 1))
		out.order = ast.NewNumberLiteral(new(big.Rat).Set(out.lit))
		return out
	}
	out.order = s.tidy(ast.NewAdd(cloneExprAST(a.order), ast.NewInteger(big.NewInt(k))))
	return out
}

// expr writes the atom: without a polylog call for the integer orders <= 1.
func (a plgAtom) expr() ast.Expr {
	if n, ok := a.integerOrder(); ok && n <= 1 && n >= -plgMaxBuilderOrder {
		return plgElementaryOrderForm(n, a.u)
	}
	return ast.NewCall("polylog", cloneExprAST(a.order), cloneExprAST(a.u))
}

func (p *plgEngine) x() ast.Expr { return ast.NewVar(p.variable) }

func (p *plgEngine) tidy(e ast.Expr) ast.Expr { return p.s.tidy(e) }

func (p *plgEngine) derivative(e ast.Expr) (ast.Expr, bool) {
	text := computeDerivative(e, p.variable)
	if strings.TrimSpace(text) == "" {
		return nil, false
	}
	return sfbpParse(text)
}

// dlog returns De/e, computed structurally so that powers with symbolic exponents cancel.
func (p *plgEngine) dlog(e ast.Expr) (ast.Expr, bool) {
	if !containsVariable(e, p.variable) {
		return sfbpZero(), true
	}
	switch n := e.(type) {
	case *ast.Symbol:
		return ast.NewDiv(sfbpOne(), p.x()), true
	case *ast.UnaryExpr:
		return p.dlog(n.Expr)
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "exp") && len(n.Args) == 1 {
			return p.derivative(n.Args[0])
		}
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 {
			inner, ok := p.dlog(n.Args[0])
			return ast.NewDiv(inner, ast.NewInteger(big.NewInt(2))), ok
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul, ast.BinaryDiv:
			l, ok1 := p.dlog(n.Left)
			r, ok2 := p.dlog(n.Right)
			if !ok1 || !ok2 {
				return nil, false
			}
			if n.Op == ast.BinaryMul {
				return ast.NewAdd(l, r), true
			}
			return ast.NewSub(l, r), true
		case ast.BinaryPow:
			if !containsVariable(n.Right, p.variable) {
				base, ok := p.dlog(n.Left)
				return ast.NewMul(cloneExprAST(n.Right), base), ok
			}
			if !containsVariable(n.Left, p.variable) {
				d, ok := p.derivative(n.Right)
				if !ok {
					return nil, false
				}
				if isEulerSymbolExpr(n.Left) {
					return d, true
				}
				return ast.NewMul(ast.NewLog(cloneExprAST(n.Left)), d), true
			}
		}
	}
	d, ok := p.derivative(e)
	if !ok {
		return nil, false
	}
	return ast.NewDiv(d, cloneExprAST(e)), true
}

// homogeneity returns lambda = x*De/e when it is free of x.
func (p *plgEngine) homogeneity(e ast.Expr) (ast.Expr, bool) {
	d, ok := p.dlog(e)
	if !ok {
		return nil, false
	}
	lambda := p.tidy(ast.NewMul(p.x(), d))
	if containsVariable(lambda, p.variable) {
		return nil, false
	}
	return lambda, true
}

// classify reads one additive term: free of polylogarithms (kind 0), coef*atom (kind 1), or anything
// else (kind 2).
func (p *plgEngine) classify(term ast.Expr) (plgAtom, ast.Expr, int) {
	if !plgMentions(term, p.variable) {
		return plgAtom{}, nil, 0
	}
	nums, dens, sign := collectMulFactors(term)
	var atom plgAtom
	found := 0
	coef := sfbpOne()
	for _, f := range nums {
		if a, ok := plgAtomOf(f, p.variable); ok {
			atom = a
			found++
			continue
		}
		if plgMentions(f, p.variable) {
			return plgAtom{}, nil, 2
		}
		coef = ast.NewMul(coef, cloneExprAST(f))
	}
	for _, f := range dens {
		if plgMentions(f, p.variable) {
			return plgAtom{}, nil, 2
		}
		coef = ast.NewDiv(coef, cloneExprAST(f))
	}
	if found != 1 {
		return plgAtom{}, nil, 2
	}
	if sign < 0 {
		coef = sfbpNegate(coef)
	}
	return atom, coef, 1
}

// plgPool is the integrand still to be integrated, sorted into its atoms.
type plgPool struct {
	groups map[string]*plgGroup
	order  []string
	rest   ast.Expr
	other  []ast.Expr
}

func (p *plgEngine) absorb(pool *plgPool, e ast.Expr) bool {
	terms := sfbpDistribute(e)
	if len(terms) > plgMaxTerms {
		return false
	}
	for _, term := range terms {
		atom, coef, kind := p.classify(term)
		switch kind {
		case 0:
			pool.rest = sfbpAdd(pool.rest, term)
		case 2:
			pool.other = append(pool.other, term)
		default:
			k := atom.key()
			if g, ok := pool.groups[k]; ok {
				g.coef = ast.NewAdd(g.coef, coef)
			} else {
				pool.groups[k] = &plgGroup{atom: atom, coef: coef}
				pool.order = append(pool.order, k)
			}
		}
	}
	return true
}

// above reports order(h) - order(g) a positive number on the same argument.
func (p *plgEngine) above(h, g plgAtom) bool {
	if h.uKey() != g.uKey() {
		return false
	}
	if h.lit != nil && g.lit != nil {
		return h.lit.Cmp(g.lit) > 0
	}
	if h.lit != nil || g.lit != nil {
		return false
	}
	diff, ok := extractNumericConstant(p.tidy(ast.NewSub(cloneExprAST(h.order), cloneExprAST(g.order))))
	return ok && diff.Sign() > 0
}

// pick removes and returns a group whose order no other group on the same argument exceeds.
func (p *plgEngine) pick(pool *plgPool) *plgGroup {
	for i, k := range pool.order {
		g := pool.groups[k]
		maximal := true
		for _, k2 := range pool.order {
			if k2 != k && p.above(pool.groups[k2].atom, g.atom) {
				maximal = false
				break
			}
		}
		if maximal {
			pool.order = append(pool.order[:i:i], pool.order[i+1:]...)
			delete(pool.groups, k)
			return g
		}
	}
	return nil
}

// solve integrates e; the answer is not yet displayed.
func (p *plgEngine) solve(e ast.Expr, depth int) (ast.Expr, bool) {
	if depth > plgMaxDepth {
		return nil, false
	}
	pool := &plgPool{groups: map[string]*plgGroup{}}
	if !p.absorb(pool, e) {
		return nil, false
	}
	var answer ast.Expr
	for len(pool.order) > 0 {
		if p.steps++; p.steps > plgMaxIterations {
			return nil, false
		}
		g := p.pick(pool)
		if g == nil {
			return nil, false
		}
		g.coef = p.tidy(g.coef)
		if sfbpIsZero(g.coef) {
			continue
		}
		plgDebug("reduce order %s of %s, coefficient %s", sfbpKey(g.atom.order), g.atom.uKey(), sfbpKey(g.coef))
		piece, next, ok := p.reduce(g, depth)
		if !ok {
			plgDebug("  declined")
			return nil, false
		}
		answer = sfbpAdd(answer, piece)
		if next != nil && !p.absorb(pool, next) {
			return nil, false
		}
	}
	for _, term := range pool.other {
		piece, ok := p.offer(term)
		if !ok {
			return nil, false
		}
		answer = sfbpAdd(answer, piece)
	}
	if pool.rest != nil {
		piece, ok := p.remainder(pool.rest)
		if !ok {
			return nil, false
		}
		answer = sfbpAdd(answer, piece)
	}
	return sfbpAnswerOrZero(answer), true
}

// offer asks the pipeline for a term that carries polylogarithms; the request's own integrand is not
// asked again.
func (p *plgEngine) offer(term ast.Expr) (ast.Expr, bool) {
	if sfbpKey(term) == p.top {
		return nil, false
	}
	p.s.rootSumForbidden++
	defer func() { p.s.rootSumForbidden-- }()
	return p.s.innerIntegral(term)
}

// remainder integrates the polylogarithm-free part: as a whole, then term by term.
func (p *plgEngine) remainder(e ast.Expr) (ast.Expr, bool) {
	e = p.tidy(e)
	if sfbpIsZero(e) {
		return sfbpZero(), true
	}
	if !containsVariable(e, p.variable) {
		return ast.NewMul(e, p.x()), true
	}
	if answer, ok := p.s.innerIntegral(e); ok {
		return answer, true
	}
	terms := sfbpDistribute(e)
	if len(terms) < 2 || len(terms) > plgMaxTerms {
		return nil, false
	}
	var answer ast.Expr
	for _, term := range terms {
		piece, ok := p.s.innerIntegral(term)
		if !ok {
			return nil, false
		}
		answer = sfbpAdd(answer, piece)
	}
	return answer, true
}

// primitive returns P with DP = a, an expression the next step multiplies and integrates again.
func (p *plgEngine) primitive(a ast.Expr, depth int) (ast.Expr, bool) {
	if plgMentions(a, p.variable) {
		return p.solve(a, depth+1)
	}
	if !containsVariable(a, p.variable) {
		return ast.NewMul(cloneExprAST(a), p.x()), true
	}
	if len(sfbpDistribute(a)) == 1 && !plgHasCallOfVariable(a, p.variable) {
		if lambda, ok := p.homogeneity(a); ok {
			if shifted := p.tidy(ast.NewAdd(lambda, sfbpOne())); !sfbpIsZero(shifted) {
				return ast.NewDiv(ast.NewMul(cloneExprAST(a), p.x()), shifted), true
			}
		}
	}
	// A cofactor with logarithms: the logarithm engine keeps the user's calls as they are, where the
	// core answers in the logarithms of its own tower (log(exp(n*log(d+e*x))) for log(f*(d+e*x)^n)).
	if lpMentionsLog(a, p.variable) {
		if prim, ok := lpCore(cloneExprAST(a), p.variable, p.s.params); ok {
			return p.alignLogs(prim), true
		}
	}
	p.s.rootSumForbidden++
	defer func() { p.s.rootSumForbidden-- }()
	prim, ok := p.s.innerIntegral(a)
	if !ok {
		return nil, false
	}
	return p.alignLogs(prim), true
}

// plgReservedParams: parameters the builder reads as constants (e, pi) or as the imaginary unit.
var plgReservedParams = map[string]bool{"e": true, "E": true, "pi": true, "i": true, "I": true}

// integratePolylogLadderAnswer runs the engine and displays its answer.
func integratePolylogLadderAnswer(parsed ast.Expr, variable string, params []string) (string, bool) {
	renames := map[string]string{}
	work := cloneExprAST(parsed)
	var safe []string
	for _, name := range params {
		if plgReservedParams[name] {
			fresh := freshVariableName("qpl"+name, work)
			renames[fresh] = name
			work = substituteSymbolAST(work, name, ast.NewVar(fresh))
			safe = append(safe, fresh)
			continue
		}
		safe = append(safe, name)
	}
	engine := &plgEngine{variable: variable, top: sfbpKey(work)}
	engine.s = &sfbpEngine{variable: variable, params: safe, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	engine.collectRefs(work)
	total, ok := engine.solve(work, 0)
	if !ok || total == nil {
		return "", false
	}
	text := engine.s.restoreRootSums(engine.s.display(total), "", "")
	if len(renames) > 0 {
		back, okP := sfbpParse(text)
		if !okP {
			return "", false
		}
		for fresh, orig := range renames {
			back = substituteSymbolAST(back, fresh, ast.NewVar(orig))
		}
		text = sfbpKey(back)
	}
	return text, true
}

func integratePolylogLadderRun(parsed ast.Expr, variable string, params []string) (answer string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "polylog-ladder panic: %v\n", r)
			}
			answer, ok = "", false
		}
	}()
	return integratePolylogLadderAnswer(parsed, variable, params)
}

var polylogLadderFallbackFuncName string

func init() {
	polylogLadderFallbackFuncName = runtime.FuncForPC(reflect.ValueOf(polylogLadderFallbackOutcome).Pointer()).Name()
}

// polylogLadderFallbackOutcome is the post-failure route of integrateExprPipeline.
func polylogLadderFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	if !strings.Contains(strings.ToLower(expr), "polylog") {
		return nil, false
	}
	// The route's own images go to the pipeline without it: the ladder is walked here, once.
	if routeFramesOnStack(polylogLadderFallbackFuncName) > 1 {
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
	answer, ok := integratePolylogLadderRun(parsed, variable, params)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" || os.Getenv("BL_PLG_DEBUG") != "" {
			fmt.Fprintf(os.Stderr, "polylog-ladder not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	reason := "An integrand linear in polylogarithms, reduced along the order ladder D Li_s(u) = Li_(s-1)(u)*Du/u " +
		"(NIST Handbook 25.12.10, 25.12.2) by raising and by parts; the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "polylog-order-ladder", "Polylogarithm Order Ladder", reason), true
}

// polylogUnreadOrderOutcome turns the builder's refusal of a polylogarithm of a symbolic or non-integer
// order into a decline: such an integrand is a well-formed request that no route handled, not an error.
func polylogUnreadOrderOutcome(expr, variable string, err error) (*IntegrationOutcome, bool) {
	if err == nil || !strings.Contains(err.Error(), "unsupported function polylog") {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !plgWellFormed(parsed) {
		return nil, false
	}
	result := &IntegrationOutcome{
		Expr:      expr,
		Variable:  variable,
		Status:    IntegrationStatusUnsupported,
		Formatted: UndecidedIntegralText,
		Certificate: &IntegrationCertificate{
			Engine: "service-postcore-substitution",
			Method: "polylog-order-not-read",
			Reason: "The exact core reads polylog(n, u) for literal integer orders only, and the polylogarithm ladder did not reduce this integrand: not handled, which is not a verdict.",
		},
	}
	result.Semantics = classifyIntegrationOutcomeSemantics(result)
	return result, true
}

// plgWellFormed reports that every polylog call has two arguments.
func plgWellFormed(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && plgIsPolylogName(n.Callee.Name) && len(n.Args) != 2 {
			return false
		}
		for _, a := range n.Args {
			if !plgWellFormed(a) {
				return false
			}
		}
	case *ast.BinaryExpr:
		return plgWellFormed(n.Left) && plgWellFormed(n.Right)
	case *ast.UnaryExpr:
		return plgWellFormed(n.Expr)
	}
	return true
}
