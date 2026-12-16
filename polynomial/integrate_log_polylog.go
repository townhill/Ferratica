package polynomial

// R(x) times a polynomial in logarithm symbols, integrated in logarithms and polylogarithms
// (RUBI 3.3 "Logarithms", batch 22 task A).
//
// THE CLASS. A finite sum of terms R(x)*u_1^p_1*...*u_k^p_k, R rational over Q(params) and each u_j a call
// log(g(x)) AS THE USER WROTE IT whose derivative is a proper rational function with only simple poles,
//
//	D u_j = sum_i n_ji/(x - alpha_ji)         (the "letters" alpha_ji, residues n_ji).
//
// The user's call stays opaque in the answer: log(c*(d+e*x)^n) differs from log(c) + n*log(d+e*x) by a
// locally constant term, so only D u_j is ever used (never a rewrite of the call).
//
// THE REDUCTION (all identities are derivative identities, so they hold on every branch; the answer is
// accepted only after the complex-AD certificate against the ORIGINAL integrand).
//
//	(a) a polynomial or higher-order-pole part of R has a rational antiderivative S; by parts
//	    int S'*M = S*M - int S*DM, DM of weight one lower.
//	(b) weight 1, a simple pole c/(x-beta): with l = log(x-beta),
//	    int u/(x-beta) = u*l - sum_i n_i W(beta, alpha_i),
//	    W(beta,alpha) = int l/(x-alpha) = l*log((x-alpha)/(beta-alpha)) + Li_2((x-beta)/(alpha-beta))
//	    (alpha != beta), = l^2/2 (alpha = beta). NIST Handbook 25.12.2: d/dz Li_2(z) = -log(1-z)/z.
//	(c) weight >= 2, u of one letter at the pole itself (D u = n/(x-beta)), N the other symbols:
//	    int u^p N/(x-beta) = u^(p+1) N/(n(p+1)) - 1/(n(p+1)) int u^(p+1) DN.
//	(d) weight >= 2, M = u^p with D u = n*Dt/t, t = x - alpha (one letter) or t = (x-a1)/(x-a2) (two letters
//	    of opposite residues). With  F_s = u^p log(1-t/s) + sum_{k=1..p} (-1)^(k+1) n^k p!/(p-k)! u^(p-k) Li_(k+1)(t/s)
//	    one has dF_s = u^p dt/(t-s) (NIST 25.12.1/25.12.2: d/dz Li_k(z) = Li_(k-1)(z)/z, Li_1 = -log(1-z)),
//	    and dx/(x-beta) = dt/(t-tb) - dt/(t-1) with tb = (beta-a1)/(beta-a2) (the single-letter case has
//	    only dt/(t-tb), tb = beta-alpha). beta = a1 (tb = 0) uses u^(p+1)/(n(p+1)), beta = a2 (tb = inf) only
//	    the second piece.
//
// A product of two different symbols over a pole that is neither of those needs multiple polylogarithms:
// DECLINED, never a verdict. A POST-FAILURE fallback only.

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const (
	lpMaxSteps   = 80
	lpMaxDepth   = 12
	lpMaxSymbols = 4
	lpMaxWeight  = 8
)

// lpLetter is one simple pole of a symbol's derivative.
type lpLetter struct {
	beta ast.Expr // the pole, x = beta
	n    ast.Expr // the residue
	lin  ast.Expr // an argument for log with derivative 1/(x-beta)
}

type lpSymbol struct {
	call ast.Expr
	// du is D u as one normalised fraction; duSum is the same function as the sum of its letters n_i/(x - beta_i).
	du      ast.Expr
	duSum   ast.Expr
	letters []lpLetter
}

// lpPole is a pole of R: coefs[j] multiplies (x-beta)^-j.
type lpPole struct {
	beta  ast.Expr
	lin   ast.Expr
	coefs map[int]ast.Expr
}

type lpDecomp struct {
	poly  []ast.Expr // coefficients of x^k
	poles []*lpPole
}

type lpEngine struct {
	variable string
	params   []string
	s        *sfbpEngine
	syms     []*lpSymbol
	steps    int
	memo     map[string]ast.Expr
	failed   map[string]bool
	active   map[string]bool // keys on the recursion stack of solve
	facts    []lpFactor      // factors met so far, see candidateRoots
	// expandedOnly switches the structural partial fractions off (lpExpandedRetry).
	expandedOnly bool
}

func lpDebug(format string, args ...any) {
	if os.Getenv("BL_LP_DEBUG") != "" {
		fmt.Fprintf(os.Stderr, "log-polylog: "+format+"\n", args...)
	}
}

func (e *lpEngine) x() ast.Expr { return ast.NewVar(e.variable) }

func (e *lpEngine) tidy(a ast.Expr) ast.Expr { return e.s.tidy(a) }

// same reports a == b as rational functions of the parameters (and equal radicals).
func (e *lpEngine) same(a, b ast.Expr) bool {
	if sfbpKey(a) == sfbpKey(b) {
		return true
	}
	return sfbpIsZero(e.tidy(ast.NewSub(cloneExprAST(a), cloneExprAST(b))))
}

func lpWeight(exps []int) int {
	w := 0
	for _, p := range exps {
		w += p
	}
	return w
}

func lpInt(k int64) ast.Expr { return ast.NewInteger(big.NewInt(k)) }

func sfbpAdd2(a, b ast.Expr) ast.Expr {
	if a == nil {
		return b
	}
	return ast.NewAdd(a, b)
}

// lpRenames: parameters the builder reads as constants (e, pi) or the imaginary unit.
var lpReserved = map[string]bool{"e": true, "E": true, "pi": true, "i": true, "I": true}

// lpCore integrates in `variable`; the answer is not yet displayed.
func lpCore(work ast.Expr, variable string, safe []string) (ast.Expr, bool) {
	return lpCoreMode(work, variable, safe, false)
}

func lpCoreMode(work ast.Expr, variable string, safe []string, expandedOnly bool) (ast.Expr, bool) {
	eng := &lpEngine{variable: variable, params: safe, memo: map[string]ast.Expr{}, failed: map[string]bool{}, expandedOnly: expandedOnly}
	eng.s = &sfbpEngine{variable: variable, params: safe, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	if !eng.findSymbols(work) || len(eng.syms) == 0 {
		lpDebug("no symbols read from %s", formatExpr(work))
		return nil, false
	}
	terms, ok := eng.expand(work)
	if !ok {
		lpDebug("expansion failed on %s", formatExpr(work))
		return nil, false
	}
	var total ast.Expr
	for _, t := range terms {
		coef := eng.tidy(t.coef)
		if sfbpIsZero(coef) {
			continue
		}
		piece, ok := eng.solve(coef, t.exps, 0)
		if !ok {
			lpDebug("solve declined: R = %s, exps %v", formatExpr(coef), t.exps)
			return nil, false
		}
		total = sfbpAdd(total, piece)
	}
	return total, total != nil
}

// integrateLogPolylogAnswer: directly, else after t = x^n (dx/x = dt/(n t), so f dx = f*x/(n*t) dt).
func integrateLogPolylogAnswer(parsed ast.Expr, variable string, params []string, expandedOnly bool) (string, bool) {
	renames := map[string]string{}
	work := cloneExprAST(parsed)
	var safe []string
	for _, p := range params {
		if lpReserved[p] {
			fresh := freshVariableName("qlp"+p, work)
			renames[fresh] = p
			work = substituteSymbolAST(work, p, ast.NewVar(fresh))
			safe = append(safe, fresh)
			continue
		}
		safe = append(safe, p)
	}
	// The imaginary unit of the request (a constant `i` such as the one in log(h*(i+j*x)^m)) is read as one more
	// generic constant while the answer is built and restored at the end: every identity is a derivative identity
	// over Q(params, i), and the certificate then decides the answer at i = sqrt(-1).
	imagName := ""
	if lpHasImaginary(work) {
		imagName = freshVariableName("qlpi", work)
		work = lpReplaceImaginary(work, imagName)
		safe = append(safe, imagName)
	}
	work, kappas, kappaNames := lpSplitScaledPowers(work, variable)
	safe = append(safe, kappaNames...)
	total, ok := lpCoreMode(work, variable, safe, expandedOnly)
	if !ok {
		eng := &sfbpEngine{variable: variable, params: safe, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
		for _, n := range lpExponentCandidates(work, variable) {
			t := freshVariableName("tqlp", work)
			// A call with derivative q/x (log(f*x^m)) has no reading in t; it travels as a placeholder symbol
			// with derivative (q/n)/t and comes back as the user's call (lpCarryMonomialLogs).
			carried, placeholders := lpCarryMonomialLogs(lpMergeXPowers(eng.tidy(ast.NewMul(cloneExprAST(work), ast.NewVar(variable))), variable, eng), variable, t, n, eng)
			g, okG := lpToPower(carried, variable, t, n, eng)
			if !okG {
				continue
			}
			integrand := ast.NewDiv(g, ast.NewMul(cloneExprAST(n), ast.NewVar(t)))
			inT, okT := lpCoreMode(integrand, t, safe, expandedOnly)
			if !okT {
				continue
			}
			for key, call := range placeholders {
				inT = sfbpReplaceSubexpr(inT, key, cloneExprAST(call))
			}
			total = substituteSymbolAST(inT, t, ast.NewPower(ast.NewVar(variable), cloneExprAST(n)))
			ok = true
			break
		}
	}
	if !ok {
		total, ok = lpMobiusAnswer(work, variable, safe)
	}
	if !ok || total == nil {
		return "", false
	}
	for name, ratio := range kappas {
		total = substituteSymbolAST(total, name, ratio)
	}
	for fresh, orig := range renames {
		total = substituteSymbolAST(total, fresh, ast.NewVar(orig))
	}
	if imagName != "" {
		total = substituteSymbolAST(total, imagName, lpImaginaryUnit())
	}
	disp := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	return lpDisplay(disp, total), true
}

// lpDisplayTidyLimit is the length (characters of the printed answer) beyond which the whole-answer combination of
// like terms is skipped: it is an optional shortening, and over the polylogarithm symbols of a long answer it
// multiplies out every coefficient over Q(params) (weight 2 over a fifth-power pole: minutes and gigabytes).
const lpDisplayTidyLimit = 6000

// lpDisplay prints the answer; the printed form is the answer's own terms when they are already long.
func lpDisplay(s *sfbpEngine, answer ast.Expr) string {
	raw := sfbpKey(s.sfbpTidyArguments(sfbpDropExpZero(answer)))
	if len(raw) > lpDisplayTidyLimit {
		return raw
	}
	return s.display(answer)
}

func lpMentionsLog(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "log") && containsVariable(n, variable) {
			return true
		}
		for _, a := range n.Args {
			if lpMentionsLog(a, variable) {
				return true
			}
		}
	case *ast.BinaryExpr:
		return lpMentionsLog(n.Left, variable) || lpMentionsLog(n.Right, variable)
	case *ast.UnaryExpr:
		return lpMentionsLog(n.Expr, variable)
	}
	return false
}

func integrateLogPolylogRun(parsed ast.Expr, variable string, params []string) (answer string, ok bool) {
	return integrateLogPolylogRunMode(parsed, variable, params, false)
}

// lpExpandedRetry runs accept on the engine's answer, and on the answer of a second run without the structural
// partial fractions when the first has none or accept refuses it. The structural read computes each Laurent
// coefficient from pole differences and needs every zero recognised; over roots that carry sqrt(-3) (the cube
// roots of a parameter) a zero can go unrecognised and the answer then divides by it. The expanded route is the
// one those integrands had before the structural read existed. accept is the route's whole acceptance test.
func lpExpandedRetry(parsed ast.Expr, variable string, params []string, accept func(answer string) bool) (string, bool) {
	for _, expandedOnly := range []bool{false, true} {
		answer, ok := integrateLogPolylogRunMode(parsed, variable, params, expandedOnly)
		if !ok {
			continue
		}
		// The pipeline's final veto withholds an answer with such a zero (radical_relation_defect.go); it is read
		// here so that the second run gets its turn.
		if defect, bad := radicalRelationDefect(answer, variable, params); bad {
			lpDebug("answer withheld (expandedOnly=%v): %s", expandedOnly, defect)
			continue
		}
		if accept(answer) {
			return answer, true
		}
	}
	return "", false
}

func integrateLogPolylogRunMode(parsed ast.Expr, variable string, params []string, expandedOnly bool) (answer string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "log-polylog panic: %v\n", r)
			}
			answer, ok = "", false
		}
	}()
	return integrateLogPolylogAnswer(parsed, variable, params, expandedOnly)
}

// logPolylogFallbackOutcome is the post-failure route of integrateExprPipeline.
func logPolylogFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !lpMentionsLog(parsed, variable) {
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
				fmt.Fprintf(os.Stderr, "log-polylog not certified on %q: %s (%s)\n", expr, answer, ver.Details)
			}
			return false
		}
		if real, why := lpRealAxisAccept(expr, answer, variable); !real {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" || os.Getenv("BL_LP_DEBUG") != "" {
				fmt.Fprintf(os.Stderr, "log-polylog declined on the real axis for %q: %s\n", expr, why)
			}
			return false
		}
		return true
	})
	if !ok {
		return nil, false
	}
	reason := "R(x) times a polynomial in logarithm symbols reduced by parts to polylogarithms (NIST Handbook 25.12.1-25.12.2); the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "log-polylog-reduction", "Logarithm Polylogarithm Reduction", reason), true
}

// lpFactor is an irreducible factor (coefficients low to high, over Q(params)) met in an earlier
// decomposition, with its explicit roots.
type lpFactor struct {
	coefs []ast.Expr
	roots []ast.Expr
}

func lpIsImaginaryUnit(e ast.Expr) bool {
	c, ok := e.(*ast.ComplexLiteral)
	if !ok || c.Real == nil || c.Imag == nil {
		return false
	}
	one := new(big.Float).SetInt64(1)
	return c.Real.Sign() == 0 && c.Imag.Cmp(one) == 0
}

func lpImaginaryUnit() ast.Expr {
	return ast.NewComplex(new(big.Float), new(big.Float).SetInt64(1))
}

func lpHasImaginary(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.ComplexLiteral:
		return lpIsImaginaryUnit(n)
	case *ast.UnaryExpr:
		return lpHasImaginary(n.Expr)
	case *ast.BinaryExpr:
		return lpHasImaginary(n.Left) || lpHasImaginary(n.Right)
	case *ast.CallExpr:
		for _, a := range n.Args {
			if lpHasImaginary(a) {
				return true
			}
		}
	}
	return false
}

// lpReplaceImaginary replaces every literal imaginary unit by the symbol name.
func lpReplaceImaginary(e ast.Expr, name string) ast.Expr {
	switch n := e.(type) {
	case *ast.ComplexLiteral:
		if lpIsImaginaryUnit(n) {
			return ast.NewVar(name)
		}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: lpReplaceImaginary(n.Expr, name)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: lpReplaceImaginary(n.Left, name), Right: lpReplaceImaginary(n.Right, name)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = lpReplaceImaginary(a, name)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}
