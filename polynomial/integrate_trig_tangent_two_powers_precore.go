package polynomial

// The pre-core run of the tangent special-image route, gated by a proof that no elementary antiderivative exists
// (Ferratica-at9jm.5; the image builder is in integrate_trig_tangent_two_powers.go).
//
// WHY BEFORE THE CORE. On main, (a+b*tan(e+f*x))^m*(c+d*tan(e+f*x))^n*(A+B*tan(e+f*x)+C*tan(e+f*x)^2) (RUBI 4.3.4
// line 163) ran past 120 s and returned nothing. Goroutine dumps of the probe (SIGQUIT at 10 s, 40 s, 85 s):
//   - the first ~25 s: the pre-exact walk's odd-parity chain integrates the image
//     (a+b*u)^m*(c+d*u)^n*(A+B*u+C*u^2)/(f*(1+u^2)) as a NESTED request (tryIntegrateTrigOddParityChain ->
//     oddParityIntegratePart -> integrateInnerAtLevel), whose parallel Risch heuristic grinds in
//     solveDenseLinearSystemOverField (Brown gcds) and declines;
//   - then, to ~80 s: the exact core's FieldBuilder.Build of the exp-of-log tower of the two symbolic powers
//     (tryRewriteExpIntegerMultipleExistingOperand -> IsConstantInField -> PolyMVGCD), which fails;
//   - then the post-failure derivative-divides route sends the image to the same nested Risch grind (phase 4),
//     past the 120 s limit.
// The special-image route that reads the image (integrate_trig_tangent_special_image.go) is post-failure and was
// never reached. Rows that grind in the exact core never reach post-failure routes, so this run sits before the
// core, after the pre-exact walk (every pre-core and pre-exact route keeps the rows it answers), for the
// outermost request only.
//
// THE GATE. The special-image route answers in special functions, so before the core it may run only where the
// core cannot have an elementary answer to give, and it must not take rows that routes after it already answer.
// The gate reads the chart image as h(u) = K * L_1^m * L_2^n * N(u) / prod_k P_k^(n_k) (ttpReadImage), requires
// TWO non-integer powers of linear forms with distinct roots, defers when a batch-23 builder answers the image
// (THE RUN), and proves:
//
//	Let k = C(u), C the algebraic closure of Q(params) (with any locally constant chart factor adjoined: it has
//	zero derivative), D = d/du, and t = L_1^m L_2^n, so Dt/t = eta = m*L_1'/L_1 + n*L_2'/L_2. If m is not a
//	rational number, the residue j*m of j*eta at the root of L_1 (the roots of L_1, L_2 are distinct) is not an
//	integer for any integer j != 0, so eta is not a logarithmic derivative of a k-radical and t is a
//	hyperexponential monomial over k. The integrand is R*t with R = K*N/prod P_k in k. By Bronstein, Symbolic
//	Integration I, Theorem 5.9.1 (pp.160-161, (5.15)-(5.16)), R*t has an elementary integral over k(t) only if
//	D(y) + eta*y = R has a solution y in k. Let P_k be a pole of R of order exactly one (n_k = 1, N(r_k) != 0,
//	no other P_j with the root r_k), coprime to L_1 and L_2. eta is weakly normalized (Definition 6.1.1, p.181:
//	its residues m, n are not positive integers) and eta lies in O_(P_k), so Lemma 6.1.1 (p.182) gives
//	nu_(P_k)(Dy + eta*y) = nu_(P_k)(y) - 1 <= -2 when y has a pole at P_k, while Dy + eta*y lies in O_(P_k)
//	when it does not. Neither equals nu_(P_k)(R) = -1, so no y exists: no elementary antiderivative in u.
//	The chart only rescales the derivation, D_x = beta*(1+u^2)*D_u (cot: the opposite sign); logarithms and
//	exponentials (Dy = Dv/v, Dy/y = Dv) are invariant under a rescaling of D, and x = (arctan(u) - alpha)/beta
//	is elementary over C(u), so an elementary antiderivative in x would be one in u.
//
// Every inequality used (m not rational, n not a positive integer, L_1 and L_2 not proportional, n_k = 1 with
// N(r_k) != 0, P_k coprime to the powers and to the other poles, K != 0) is PROVED by exact evaluation over Q(i)
// at a rational parameter point: a rational function nonzero at one point is nonzero, and one taking two values is
// not constant. A failed proof declines; nothing is inferred from a failed zero test.
//
// THE RUN. Only the partial-fraction builder of integrate_trig_tangent_two_powers.go runs here (ttsiRunWith with
// ttpOnlyCandidates), and only when no batch-23 builder (ttsiOlderCandidates) answers any form of the image
// (ttpOlderBuildersAnswer). Those images are owned by routes after the core: on main the post-failure
// derivative-divides route answers them through its nested request (e.g. (d*tan)^n*(a+b*tan), RUBI 4.3.2 line 698)
// or the special-image route does. An earlier version that ran the whole special-image route here replaced the
// answers of 59 twin rows that main answered after the core (RUBI 4.3.2 lines 287, 297, 309-328, 695-698, 1181,
// 1306; 4.3.3 lines 203-228, 481-497, 656-663; 4.3.4 lines 44, 167); every one of them had an image some batch-23
// builder answers, and so does every two-power row the special-image route answered on main (4.3.2 lines 323, 410,
// 705, 1303, 1311, 1314; 4.3.3 line 217). The images left are those only the new two-base rule over the poles
// u = +-i answers; of the 234 twin rows, row 163 is the one the gate takes. The answer ships only on the route's checks against the ORIGINAL integrand (branch-aware
// complex AD and the refuters). A decline is "not handled", never a verdict.

import (
	"fmt"
	"math/big"
	"os"
	"sort"
	"strings"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

// trigTangentSpecialImagePreCoreReason is the certificate reason of the gated pre-core run.
const trigTangentSpecialImagePreCoreReason = trigTangentSpecialImageReason +
	" No elementary antiderivative exists (checked before the exact core ran): with t = L_1^m*L_2^n (L_i linear in u, m not rational) " +
	"a hyperexponential monomial over C(u), Bronstein, Symbolic Integration I, Theorem 5.9.1 needs y' + (t'/t)*y = R to have a solution " +
	"in C(u), and Lemma 6.1.1 excludes one at a simple pole of R where t'/t is regular; every inequality used was proved by exact " +
	"evaluation at a rational parameter point. The image's partial fractions over Q(i) give the 2F1 / Appell F1 terms " +
	"(NIST Handbook 16.13.1, DLMF 15.2.1, 15.4.6)."

// ttpEvalGauss evaluates e exactly over Q(i) with case-sensitive bindings (the parameters A and a differ).
func ttpEvalGauss(e ast.Expr, env map[string]gaussRat) (gaussRat, bool) {
	switch t := e.(type) {
	case *ast.NumberLiteral:
		if t.Value == nil {
			return gaussRat{}, false
		}
		return gaussRat{new(big.Rat).Set(t.Value), new(big.Rat)}, true
	case *ast.ComplexLiteral:
		// The parser reads i as the complex literal 0 + 1i; its parts are exact binary floats.
		out := gaussRat{new(big.Rat), new(big.Rat)}
		if t.Real != nil {
			if _, acc := t.Real.Rat(out.re); acc != big.Exact {
				return gaussRat{}, false
			}
		}
		if t.Imag != nil {
			if _, acc := t.Imag.Rat(out.im); acc != big.Exact {
				return gaussRat{}, false
			}
		}
		return out, true
	case *ast.Symbol:
		if t.Name == "i" {
			return gaussRat{new(big.Rat), big.NewRat(1, 1)}, true
		}
		v, ok := env[t.Name]
		return v, ok
	case *ast.UnaryExpr:
		v, ok := ttpEvalGauss(t.Expr, env)
		if !ok {
			return gaussRat{}, false
		}
		switch t.Op {
		case ast.UnaryMinus:
			return gaussRatNeg(v), true
		case ast.UnaryPlus:
			return v, true
		}
	case *ast.BinaryExpr:
		l, okL := ttpEvalGauss(t.Left, env)
		if !okL {
			return gaussRat{}, false
		}
		if t.Op == ast.BinaryPow {
			k, okK := sfbpSmallInteger(t.Right)
			if !okK {
				return gaussRat{}, false
			}
			return gaussRatPowInt(l, k)
		}
		rr, okR := ttpEvalGauss(t.Right, env)
		if !okR {
			return gaussRat{}, false
		}
		switch t.Op {
		case ast.BinaryAdd:
			return gaussRatAdd(l, rr), true
		case ast.BinarySub:
			return gaussRatSub(l, rr), true
		case ast.BinaryMul:
			return gaussRatMul(l, rr), true
		case ast.BinaryDiv:
			return gaussRatDiv(l, rr)
		}
	}
	return gaussRat{}, false
}

// ttpPoints are fixed rational parameter values. A value nonzero at ANY point where it is defined is a nonzero
// rational function, so the choice of points affects only whether a proof is found, never its validity.
var ttpPoints = [][2]int64{{37, 11}, {-53, 17}, {71, 23}, {-29, 13}, {89, 31}, {-43, 19}, {61, 7}, {-97, 29}}

// ttpEnvPoints is the number of parameter points tried.
const ttpEnvPoints = 6

// ttpEnv binds every name to a rational: the index-th assignment.
func ttpEnv(names []string, index int) map[string]gaussRat {
	env := map[string]gaussRat{}
	for j, name := range names {
		p := ttpPoints[(index+j)%len(ttpPoints)]
		env[name] = gaussRat{big.NewRat(p[0]+int64(index*j+j), p[1]+int64(index)), new(big.Rat)}
	}
	return env
}

// ttpProof holds the parameter names of an image for the exact evaluations of the gate.
type ttpProof struct{ names []string }

func newTTPProof(r *ttpImage) *ttpProof {
	used := map[string]bool{}
	for _, p := range r.powers {
		collectFreeSymbols(p.base, used)
		collectFreeSymbols(p.exp, used)
	}
	for _, c := range append(append([]ast.Expr(nil), r.num...), r.konst...) {
		collectFreeSymbols(c, used)
	}
	for _, p := range r.poles {
		collectFreeSymbols(p.lin.p0, used)
		collectFreeSymbols(p.lin.p1, used)
	}
	var names []string
	for name := range used {
		if name != r.uVar && name != "i" {
			names = append(names, name)
		}
	}
	sort.Strings(names)
	return &ttpProof{names: names}
}

// nonzero proves every expression nonzero by exact evaluation at one parameter point where all are defined.
func (pr *ttpProof) nonzero(exprs ...ast.Expr) bool {
	for index := 0; index < ttpEnvPoints; index++ {
		env := ttpEnv(pr.names, index)
		all := true
		for _, e := range exprs {
			v, ok := ttpEvalGauss(e, env)
			if !ok || gaussRatIsZero(v) {
				all = false
				break
			}
		}
		if all {
			return true
		}
	}
	return false
}

// irrational proves that e is not a rational number: a real value of e at two points differ, so e is not constant.
func (pr *ttpProof) irrational(e ast.Expr) bool {
	var first *big.Rat
	for index := 0; index < ttpEnvPoints; index++ {
		v, ok := ttpEvalGauss(e, ttpEnv(pr.names, index))
		if !ok || v.im.Sign() != 0 {
			continue
		}
		if first == nil {
			first = v.re
		} else if first.Cmp(v.re) != 0 {
			return true
		}
	}
	return false
}

// notPositiveInteger proves that the exponent e is not a positive integer: it is not constant, or it is a rational
// literal that is not a positive integer.
func (pr *ttpProof) notPositiveInteger(e ast.Expr) bool {
	if lit, ok := evalNumericRationalConstant(e); ok {
		return !lit.IsInt() || lit.Sign() <= 0
	}
	return pr.irrational(e)
}

// konstNonzero proves every u-free factor nonzero: a power B^E (E not an integer) is nonzero when B is.
func (pr *ttpProof) konstNonzero(konst []ast.Expr) bool {
	var checks []ast.Expr
	for _, c := range konst {
		if p, ok := c.(*ast.BinaryExpr); ok && p.Op == ast.BinaryPow {
			if _, isInt := sfbpSmallInteger(p.Right); !isInt {
				checks = append(checks, p.Left)
				continue
			}
		}
		checks = append(checks, c)
	}
	return len(checks) == 0 || pr.nonzero(checks...)
}

// nonElementary is the certificate of the file comment (THE GATE).
func (r *ttpImage) nonElementary() bool {
	pr := newTTPProof(r)
	irrational := false
	for _, p := range r.powers {
		if !pr.notPositiveInteger(p.exp) {
			return false
		}
		if pr.irrational(p.exp) {
			irrational = true
		}
	}
	if !irrational || !pr.konstNonzero(r.konst) {
		return false
	}
	if len(r.powers) == 2 && !pr.nonzero(ttpCross(r.powers[0].lin, r.powers[1].lin)) {
		return false
	}
	for k, p := range r.poles {
		if p.order != 1 {
			continue
		}
		// N at the root r_k = -p0/p1, Horner.
		root := ast.NewDiv(sfbpNegate(cloneExprAST(p.lin.p0)), cloneExprAST(p.lin.p1))
		var numAtRoot ast.Expr = sfbpZero()
		for j := len(r.num) - 1; j >= 0; j-- {
			numAtRoot = ast.NewAdd(ast.NewMul(numAtRoot, cloneExprAST(root)), cloneExprAST(r.num[j]))
		}
		checks := []ast.Expr{p.lin.p1, numAtRoot}
		for _, pw := range r.powers {
			checks = append(checks, pw.lin.p1, ttpCross(p.lin, pw.lin))
		}
		for j, q := range r.poles {
			if j != k {
				checks = append(checks, ttpCross(p.lin, q.lin))
			}
		}
		if pr.nonzero(checks...) {
			return true
		}
	}
	return false
}

// ttpPreCoreShape is the cheap shape test: tan/cot calls of the variable and no other call, and a power of an
// expression in the variable whose exponent is free of it and not a numeric literal.
func ttpPreCoreShape(e ast.Expr, variable string) bool {
	calls, symbolic, okAll := 0, false, true
	var walk func(n ast.Expr)
	walk = func(n ast.Expr) {
		if !okAll {
			return
		}
		switch t := n.(type) {
		case *ast.CallExpr:
			if t.Callee == nil || (t.Callee.Name != "tan" && t.Callee.Name != "cot") || len(t.Args) != 1 || !containsVariable(t.Args[0], variable) {
				okAll = false
				return
			}
			calls++
		case *ast.BinaryExpr:
			if t.Op == ast.BinaryPow && containsVariable(t.Left, variable) && !containsVariable(t.Right, variable) {
				if _, lit := evalNumericRationalConstant(t.Right); !lit {
					symbolic = true
				}
			}
			walk(t.Left)
			walk(t.Right)
		case *ast.UnaryExpr:
			walk(t.Expr)
		}
	}
	walk(e)
	return okAll && calls > 0 && symbolic
}

// ttpGateResult is what the gate learned about the integrand's chart images.
type ttpGateResult struct {
	certified   bool // some image passes the certificate (no elementary antiderivative)
	twoPowers   bool // that image has two non-integer powers
	olderAnswer bool // a batch-23 builder answers some image form (ttpOlderBuildersAnswer)
}

// ttpGate reads the chart images of the integrand: the certificate (THE GATE) and the deferral test (THE RUN).
func ttpGate(parsed ast.Expr, variable string, params []string) ttpGateResult {
	var res ttpGateResult
	working, theta, thetaStr, beta, ok := oddParityPrepare(parsed, variable)
	if !ok || theta == nil {
		return res
	}
	uVar := freshVariableName("u", parsed)
	var images []ast.Expr
	for _, cot := range []bool{false, true} {
		b := &tangentChartBuilder{thetaStr: thetaStr, variable: variable, uVar: uVar, cot: cot, rationalRadicands: true}
		image, _, okI := b.ttsiImage(cloneExprAST(working), theta, beta)
		if !okI || image == nil || containsVariable(image, variable) {
			continue
		}
		images = append(images, image)
		if !res.certified {
			if r, okR := ttpReadImage(image, uVar, params); okR && r.nonElementary() {
				res.certified, res.twoPowers = true, len(r.powers) == 2
			}
		}
	}
	if !res.certified || !res.twoPowers {
		return res
	}
	for _, image := range images {
		if ttpOlderBuildersAnswer(image, uVar, params) {
			res.olderAnswer = true
			break
		}
	}
	return res
}

// ttpOlderBuildersAnswer reports that a batch-23 builder (ttsiOlderCandidates) answers some form of the image,
// certified against that form.
func ttpOlderBuildersAnswer(image ast.Expr, uVar string, params []string) bool {
	for _, form := range ttsiImageForms(image, uVar, params) {
		formText := sfbpKey(form.image)
		for _, cand := range ttsiOlderCandidates(form.image, uVar, params) {
			if verifyHypergeometricAnswerByComplexAD(formText, cand, uVar).Certifies() {
				return true
			}
		}
	}
	return false
}

// ttpOnlyCandidates is the candidate list of the gated pre-core run: the partial-fraction builder alone.
func ttpOnlyCandidates(image ast.Expr, uVar string, params []string) []string {
	if text, ok := ttpImageAntiderivativeText(cloneExprAST(image), uVar, params); ok {
		return []string{text}
	}
	return nil
}

// trigTangentSpecialImagePreCoreOutcome is the gated pre-core run of the special-image route (file comment).
func trigTangentSpecialImagePreCoreOutcome(expr, variable string, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || !opts.AllowHeuristics || opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
		return nil, false
	}
	if !strings.Contains(expr, "tan") && !strings.Contains(expr, "cot") {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !ttpPreCoreShape(parsed, variable) {
		return nil, false
	}
	params := opts.Params
	if len(params) == 0 {
		params = extractSymbolicParams(parsed, variable)
	}
	debug := os.Getenv("BL_PREEXACT_DECISIONS") != ""
	start := time.Now()
	gate := func() (res ttpGateResult) {
		defer func() {
			if rec := recover(); rec != nil {
				res = ttpGateResult{}
			}
		}()
		return ttpGate(parsed, variable, params)
	}()
	if !gate.certified || !gate.twoPowers || gate.olderAnswer {
		if debug {
			fmt.Fprintf(os.Stderr, "trig-tangent-special-image pre-core: declined (%+v) in %.2fs for %q\n", gate, time.Since(start).Seconds(), expr)
		}
		return nil, false
	}
	answer, ver, ok := ttsiRunWith(parsed, expr, variable, params, opts.eulerAlias, ttpOnlyCandidates)
	if debug {
		fmt.Fprintf(os.Stderr, "trig-tangent-special-image pre-core: answered=%v in %.2fs for %q\n", ok, time.Since(start).Seconds(), expr)
	}
	if !ok {
		return nil, false
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "trig-tangent-special-image", "Tangent chart image in special functions", trigTangentSpecialImagePreCoreReason), true
}
