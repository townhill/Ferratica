package polynomial

// Numeric VALUES of a rendered antiderivative at given points.
//
// WHY. An external benchmark does not trust a system's own verdict: it asks for F at x0-h, x0 and x0+h,
// forms the central difference and compares it with the integrand. That needs the value of every answer
// the integrator can print, root sums and special functions included, at real and complex points.
//
// HOW. The answer text is the one the integrator printed. Its root-sum blocks are extracted by the
// production extractor (extractNumericRootSums), so the Σ syntax never has to be parser syntax, and the
// rest is parsed once. Each point is then evaluated by the 256-bit complex evaluator the rendered verifier
// already uses as its arbiter (rsBigEnv, rootsum_highprec_eval.go), in its extended mode with every exact
// kernel switched on. The roots of each block's polynomial are recovered and validated at 256 bits
// (rsRecoverRoots), once per set of parameter values, never per point.
//
// VALUE ONLY. Every symbol, the integration variable included, is bound as a constant. The dual part of
// every node is then exactly zero, so a point where only the DERIVATIVE of a node is singular (sqrt at a
// zero of its argument) still has its value.
//
// BRANCHES. The evaluator's conventions are the repo's (Corless-Jeffrey 1996, p.28): principal branches,
// closed on the top of each cut, the inverse functions counter-clockwise continuous
// (inverse_function_cuts.go). A point whose every coordinate is real is evaluated in the real-axis mode
// (rsBigEnv.realAxis): a node that is real up to rounding is made exactly real, so that two points 1e-5
// apart on the real axis cannot be read on opposite sides of a cut because of rounding noise in an
// imaginary part.
//
// WHAT IS NOT 256-BIT. A function without a 256-bit kernel is LIFTED: evaluated in float64 at the nearest
// complex128 of its (256-bit) arguments and widened back (rsBigEnv.liftCall, and the lifted functions the
// header of rootsum_highprec_eval.go lists). Its value then carries float64 accuracy. All algebra around
// it, and every root sum, stays at 256 bits.
//
// A failure is per point: a pole, an unbound symbol or a function outside its evaluator's range is the
// error of that point only.

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"sort"
	"strconv"
	"strings"

	"ferratica/ast"
	"ferratica/internal/ball"
	"ferratica/parser"
)

// AnswerEvaluator evaluates one rendered answer at many points.
type AnswerEvaluator struct {
	variable string
	answer   string
	expr     ast.Expr
	template string
	blocks   []numericRootSumBlock
	// roots holds the recovered roots of every block by parameter binding (answerBindingKey); a nil entry
	// records that the recovery declined for that binding.
	roots map[string][]rsBlockRoots
	memo  *bigKernelMemo
	// steps: see EvaluateSteps. settled: the expression is what casesAt has left at the point.
	steps, settled bool
	// shared, when not nil, holds the values that this evaluator has in common with others (shareValues).
	shared *sharedValues
	// rootsUseVariable: a root polynomial mentions the variable, so the roots are recovered at each point.
	rootsUseVariable bool
}

// AnswerValue is the value of an answer at one point: Re and Im at 256 bits, or Err.
type AnswerValue struct {
	Re, Im *big.Float
	Err    string
}

// ErrNotAnExpression is wrapped by the error of NewAnswerEvaluator for a text that cannot be read at all.
var ErrNotAnExpression = errors.New("it does not parse as an expression")

// NewAnswerEvaluator parses a rendered answer. The error is the reason the text is not an evaluable
// expression (an undecided or non-elementary verdict, an unevaluated integral).
func NewAnswerEvaluator(answer, variable string) (*AnswerEvaluator, error) {
	ev := &AnswerEvaluator{variable: variable, answer: answer, roots: map[string][]rsBlockRoots{}}
	template, blocks, err := extractNumericRootSums(answer)
	if err != nil {
		return nil, fmt.Errorf("answer is not evaluable: %v", err)
	}
	src := answer
	if len(blocks) > 0 {
		args := make([]interface{}, len(blocks))
		for i := range blocks {
			args[i] = fmt.Sprintf("%s(%d)", rsRootSumPlaceholder, i)
		}
		src = fmt.Sprintf(template, args...)
	}
	expr, errs := parser.Parse(src)
	if len(errs) > 0 || expr == nil {
		return nil, fmt.Errorf("answer is not evaluable: %w", ErrNotAnExpression)
	}
	expr, _ = mapleZetaToHurwitz(expr) // Maple's Zeta(0, s, a) (maple_zeta_spelling.go)
	expr = incompleteBetaToGauss(expr)
	ev.expr, ev.template, ev.blocks = expr, template, blocks
	for _, blk := range blocks {
		if exprMentionsSymbol(blk.rootPoly, variable) {
			// A root polynomial whose printed coefficients contain the variable (through a factor that is
			// constant in it, such as exp(n*(log(x) - log(e*x)))): its roots are found at every point.
			ev.rootsUseVariable = true
		}
	}
	return ev, nil
}

// incompleteBetaToGauss writes IncompleteBeta(a, b, z), the integral of t^(a-1)*(1-t)^(b-1) from 0 to z, as
// z^a/a*2F1(a, 1-b; a+1; z), which defines it on principal branches off the cut of 2F1 from 1 on. The
// integral of the binomial series of (1-t)^(b-1) term by term is that series.
func incompleteBetaToGauss(e ast.Expr) ast.Expr {
	return mapExprAST(e, func(node ast.Expr) ast.Expr {
		call, ok := node.(*ast.CallExpr)
		if !ok || call.Callee == nil || len(call.Args) != 3 || !isIncompleteBetaName(call.Callee.Name) {
			return node
		}
		one := ast.NewNumberLiteral(big.NewRat(1, 1))
		a, b, z := call.Args[0], call.Args[1], call.Args[2]
		return ast.NewMul(ast.NewDiv(&ast.BinaryExpr{Op: ast.BinaryPow, Left: z, Right: a}, a),
			ast.NewCall("Hypergeometric2F1", a, ast.NewSub(one, b), ast.NewAdd(a, one), z))
	})
}

func isIncompleteBetaName(name string) bool {
	switch strings.ToLower(strings.TrimSpace(name)) {
	case "incompletebeta", "betainc", "beta_inc":
		return true
	}
	return false
}

// shareValues makes the evaluator share the values of equal parts with the others that share s. All of them have the same
// variables. An answer with root sums is left as it is.
func (ev *AnswerEvaluator) shareValues(s *sharedValues) {
	if len(ev.blocks) == 0 {
		ev.expr, ev.shared = s.share(ev.expr), s
	}
}

// answerBindingKey identifies the parameter values of a point: every coordinate except the variable.
func (ev *AnswerEvaluator) answerBindingKey(point map[string]complex128) string {
	names := make([]string, 0, len(point))
	for name := range point {
		if name != ev.variable || ev.rootsUseVariable {
			names = append(names, name)
		}
	}
	sort.Strings(names)
	var b strings.Builder
	for _, name := range names {
		v := point[name]
		b.WriteString(name)
		b.WriteByte('=')
		b.WriteString(strconv.FormatUint(math.Float64bits(real(v)), 16))
		b.WriteByte(',')
		b.WriteString(strconv.FormatUint(math.Float64bits(imag(v)), 16))
		b.WriteByte(';')
	}
	return b.String()
}

func (ev *AnswerEvaluator) parameterBinding(point map[string]complex128) map[string]complex128 {
	binding := make(map[string]complex128, len(point))
	for name, v := range point {
		if name != ev.variable || ev.rootsUseVariable {
			binding[name] = v
		}
	}
	return binding
}

// rootVariable is the variable the root recovery must keep symbolic: none when the root polynomials are
// evaluated at each point.
func (ev *AnswerEvaluator) rootVariable() string {
	if ev.rootsUseVariable {
		return ""
	}
	return ev.variable
}

func (ev *AnswerEvaluator) rootsAt(point map[string]complex128) ([]rsBlockRoots, bool) {
	if len(ev.blocks) == 0 {
		return nil, true
	}
	key := ev.answerBindingKey(point)
	if roots, seen := ev.roots[key]; seen {
		return roots, roots != nil
	}
	roots, ok := rsRecoverBindingRoots(ev.blocks, ev.parameterBinding(point), ev.rootVariable())
	if !ok {
		roots = nil
	}
	ev.roots[key] = roots
	return roots, ok
}

// Eval is the value of the answer at one point, which binds the variable and every parameter.
func (ev *AnswerEvaluator) Eval(point map[string]complex128) AnswerValue {
	return ev.evalWith(point, nil)
}

// EvalReal is Eval at a real point given at 256 bits, for a caller that needs the coordinates more
// exactly than a float64 holds them (1 - x next to x = 1). The roots of a root sum, and the float64
// pass behind a function without a 256-bit value, still see the coordinates rounded to float64. An
// exponential or hyperbolic function of a real argument is exact up to rsBigWideExpMax here, so that
// 1/cosh(x) and x/(exp(x) + 1) have their value far out on an infinite range.
func (ev *AnswerEvaluator) EvalReal(point map[string]*big.Float) AnswerValue {
	rounded := make(map[string]complex128, len(point))
	for name, v := range point {
		x, _ := v.Float64()
		rounded[name] = complex(x, 0)
	}
	return ev.evalWith(rounded, point)
}

// evalWith is Eval, with the coordinates in exact (nil for none) replacing those of point.
func (ev *AnswerEvaluator) evalWith(point map[string]complex128, exact map[string]*big.Float) AnswerValue {
	for name, v := range point {
		if math.IsNaN(real(v)) || math.IsNaN(imag(v)) || math.IsInf(real(v), 0) || math.IsInf(imag(v), 0) {
			return AnswerValue{Err: "the coordinate " + name + " is not finite"}
		}
	}
	if missing := ev.unboundSymbol(point); missing != "" {
		return AnswerValue{Err: "unbound symbol " + missing}
	}
	if !ev.settled && ev.resolvesAt() {
		// The case that applies at the point (piecewise_numeric.go).
		expr, err := ev.casesAt(point, exact)
		if err != nil {
			return AnswerValue{Err: err.Error()}
		}
		one := *ev
		one.expr, one.settled = expr, true
		return one.evalWith(point, exact)
	}
	roots, ok := ev.rootsAt(point)
	if !ok {
		return AnswerValue{Err: "the roots of a root-sum polynomial could not be isolated at these parameter values"}
	}
	realAxis := true
	for _, v := range point {
		if imag(v) != 0 {
			realAxis = false
		}
	}
	env, ok := newRsBigEnv(point)
	if !ok {
		return AnswerValue{Err: "a coordinate is not finite"}
	}
	for name, v := range exact {
		env.syms[name] = rsBigDualConst(rsBigReal(rsBFloat().Set(v)))
		env.wideExp = true
	}
	env.extended, env.liftCalls, env.cutValues, env.realAxis = true, true, true, realAxis
	env.valueKernels = true
	if ev.shared != nil && exact == nil && !ev.settled {
		ev.shared.at(point)
		env.shared = ev.shared
	}
	env.blocks = ev.blocks
	env.roots = make([][]rsBigComplex, len(roots))
	for i := range roots {
		env.roots[i] = roots[i].r256
	}
	if ev.memo == nil {
		ev.memo = newBigKernelMemo()
	}
	env.kernels = ev.memo
	out, ok := env.evalTop(ev.expr)
	if ok && out.v.re != nil && out.v.im != nil && !out.v.re.IsInf() && !out.v.im.IsInf() {
		return AnswerValue{Re: out.v.re, Im: out.v.im}
	}
	val := ev.evalFloat(point, realAxis)
	if val.Err != "" && env.liftErr != "" {
		// The float pass stops at the first call it cannot evaluate, which may be one the cut limits of
		// answerCutLimit do cover; the call that stopped the 256-bit pass is the real obstacle.
		val.Err = env.liftErr
	}
	return val
}

// evalFloat is the float64 evaluation (cdEval) of a point the 256-bit evaluator declined. The 256-bit
// evaluator reports no reason, so this pass is also what names the failure: a pole, a logarithm of zero,
// a function outside its evaluator's range.
func (ev *AnswerEvaluator) evalFloat(point map[string]complex128, realAxis bool) AnswerValue {
	expr := ev.expr
	if len(ev.blocks) > 0 {
		text, ok := expandRootSumsNumerically(ev.template, ev.blocks, ev.parameterBinding(point), ev.rootVariable())
		if !ok {
			return AnswerValue{Err: "not evaluable at this point"}
		}
		parsed, errs := parser.Parse(text)
		if len(errs) > 0 || parsed == nil {
			return AnswerValue{Err: "not evaluable at this point"}
		}
		expr = parsed
	}
	env := make(map[string]complex128, len(point)+2)
	for name, v := range point {
		env[name] = v
	}
	env[cdTinyConstantsKey] = 0
	if realAxis {
		env[cdRealAxisKey] = 0
	}
	// The variable is bound as a constant, as in Eval: "" is no symbol's name.
	out, err := cdEval(expr, "", env)
	if err != nil {
		return AnswerValue{Err: err.Error()}
	}
	if math.IsNaN(real(out.v)) || math.IsNaN(imag(out.v)) || math.IsInf(real(out.v), 0) || math.IsInf(imag(out.v), 0) {
		return AnswerValue{Err: "the value is not finite"}
	}
	return AnswerValue{Re: rsBFloat().SetFloat64(real(out.v)), Im: rsBFloat().SetFloat64(imag(out.v))}
}

// unboundSymbol is the first symbol of the answer, in name order, that the point does not bind and that
// is not a constant of the evaluator; "" when there is none.
func (ev *AnswerEvaluator) unboundSymbol(point map[string]complex128) string {
	bound := func(name string) bool {
		if _, ok := point[name]; ok {
			return true
		}
		lower := strings.ToLower(name)
		if _, ok := point[lower]; ok {
			return true
		}
		switch lower {
		case "pi", "e", "eulergamma", "catalan":
			return true
		}
		return false
	}
	missing := map[string]bool{}
	var walk func(e ast.Expr, local string)
	walk = func(e ast.Expr, local string) {
		switch n := e.(type) {
		case *ast.Symbol:
			if n.Name != local && !bound(n.Name) {
				missing[n.Name] = true
			}
		case *ast.UnaryExpr:
			walk(n.Expr, local)
		case *ast.BinaryExpr:
			walk(n.Left, local)
			walk(n.Right, local)
		case *ast.CallExpr:
			for _, a := range n.Args {
				walk(a, local)
			}
		}
	}
	walk(ev.expr, "")
	for _, blk := range ev.blocks {
		walk(blk.rootPoly, blk.zVar)
		walk(blk.coeff, blk.zVar)
		walk(blk.arg, blk.zVar)
	}
	if len(missing) == 0 {
		return ""
	}
	names := make([]string, 0, len(missing))
	for name := range missing {
		names = append(names, name)
	}
	sort.Strings(names)
	return names[0]
}

// answerLiftSymbol names the i-th argument of a lifted call in the float64 environment. It contains a NUL,
// so no symbol of an answer can clash with it.
func answerLiftSymbol(i int) string { return "\x00lift" + strconv.Itoa(i) }

// ballCallValue is the value to 256 bits of a function that only evalf's digits evaluate, such as airy_ai and
// lambertw(n, z), at arguments that are numbers.
func ballCallValue(n *ast.CallExpr, args []ball.Complex) (rsBigDual, bool) {
	if len(args) != len(n.Args) || len(args) >= len(digitsFunctions) {
		return rsBigDual{}, false
	}
	f := digitsFunctions[len(args)][ast.FunctionKey(n.Callee.Name, len(args))]
	if f == nil {
		return rsBigDual{}, false
	}
	v, _, reason := ballValue(digitsWork, func(c ball.Ctx) ball.Complex { return f(c, args) })
	if reason != "" {
		return rsBigDual{}, false
	}
	return rsBigDualConst(rsBigFromBigC(v)), true
}

// liftCall evaluates a call the 256-bit evaluator has no kernel for (FresnelS, LambertW, HypergeometricPFQ,
// the gamma family, ...) with the float64 evaluator cdEval: each argument is evaluated at 256 bits and
// handed over as the nearest complex128, and the value is widened back. It is reached only under
// env.liftCalls, which only the value evaluator of this file sets, and only when every argument is a
// constant of the environment (dual part zero): the derivative of a lifted call is not computed.
func (env *rsBigEnv) liftCall(n *ast.CallExpr) (rsBigDual, bool) {
	if n.Callee == nil {
		return rsBigDual{}, false
	}
	cdEnv := make(map[string]complex128, len(env.syms)+len(n.Args)+2)
	for name, v := range env.syms {
		if !v.d.isZero() {
			return rsBigDual{}, false
		}
		c, ok := v.v.c128()
		if !ok {
			return rsBigDual{}, false
		}
		cdEnv[name] = c
	}
	cdEnv[cdTinyConstantsKey] = 0
	if env.realAxis {
		cdEnv[cdRealAxisKey] = 0
	}
	args := make([]ast.Expr, len(n.Args))
	var balls []ball.Complex // the arguments at 256 bits, where all are numbers
	for i, arg := range n.Args {
		args[i] = arg
		if call, isCall := arg.(*ast.CallExpr); isCall && ast.IsListCall(call) {
			continue // a parameter list of HypergeometricPFQ: cdEval reads its members itself
		}
		v, ok := env.eval(arg)
		if !ok {
			continue // cdEval reports the reason, or evaluates what this evaluator cannot
		}
		if !v.d.isZero() {
			return rsBigDual{}, false
		}
		c, ok := v.v.c128()
		if !ok {
			return rsBigDual{}, false
		}
		if at := bigCFromRSBig(v.v); !at.re.IsInf() && !at.im.IsInf() {
			balls = append(balls, ballComplex(at))
		}
		name := answerLiftSymbol(i)
		cdEnv[name] = c
		args[i] = &ast.Symbol{Name: name}
	}
	lifted := &ast.CallExpr{Callee: n.Callee, Args: args}
	out, err := cdEval(lifted, "", cdEnv)
	if err != nil {
		if v, ok := ballCallValue(n, balls); ok {
			return v, true
		}
		limit, ok := answerCutLimit(lifted, cdEnv)
		if !ok {
			if env.liftErr == "" {
				env.liftErr = err.Error()
			}
			return rsBigDual{}, false
		}
		out = cdual{v: limit}
	}
	env.liftSeq++
	v, ok := rsBigFromComplex(out.v)
	if !ok {
		return rsBigDual{}, false
	}
	return rsBigDualConst(v), true
}

// FormatAnswerValue writes a 256-bit value with digits significant decimal digits.
func FormatAnswerValue(f *big.Float, digits int) string {
	if f == nil {
		return ""
	}
	if f.Sign() == 0 {
		return "0.0"
	}
	return f.Text('e', digits-1)
}

// answerCutLimit gives a value where cdEval declines because the argument sits exactly on a line the float
// evaluators leave undefined, although the function has a one-sided limit there. Only the value evaluator
// calls it, so no verifier verdict depends on it:
//
//   - elliptic_f(phi, m), elliptic_e(phi, m) and elliptic_pi(n, phi, m) on Re phi = pi/2 + k*pi off the real
//     axis, where arcsin of a real argument beyond 1 lands (ellipticFPiStripEdge, ellipticEStripEdge);
//   - HypergeometricPFQ with p = q+1 >= 3 at a real z > 1, on its cut (pfqContinueBelowCut).
func answerCutLimit(n *ast.CallExpr, env map[string]complex128) (complex128, bool) {
	callee := n.Callee
	if callee == nil {
		return 0, false
	}
	constant := func(e ast.Expr) (complex128, bool) {
		v, err := cdEval(e, "", env)
		if err != nil || v.d != 0 {
			return 0, false
		}
		return v.v, true
	}
	switch strings.ToLower(callee.Name) {
	case "elliptic_f", "elliptic_e":
		if len(n.Args) != 2 {
			return 0, false
		}
		phi, ok1 := constant(n.Args[0])
		m, ok2 := constant(n.Args[1])
		if !ok1 || !ok2 {
			return 0, false
		}
		if strings.EqualFold(callee.Name, "elliptic_e") {
			return ellipticEStripEdge(phi, cmplxPlusZeroImagWithin(m))
		}
		return ellipticFPiStripEdge(phi, 0, cmplxPlusZeroImagWithin(m), false)
	case "elliptic_pi":
		if len(n.Args) != 3 {
			return 0, false
		}
		nn, ok0 := constant(n.Args[0])
		phi, ok1 := constant(n.Args[1])
		m, ok2 := constant(n.Args[2])
		if !ok0 || !ok1 || !ok2 {
			return 0, false
		}
		nn, m = cmplxPlusZeroImagWithin(nn), cmplxPlusZeroImagWithin(m)
		if imag(nn) == 0 && imag(m) == 0 {
			if v, ok := ellipticPiPastPole(phi, real(nn), real(m)); ok {
				return v, true
			}
		}
		return ellipticFPiStripEdge(phi, nn, m, true)
	case "hypergeometricpfq", "hypergeometric":
		aExprs, bExprs, zExpr, ok := pfqCallLists(n)
		if !ok {
			return 0, false
		}
		read := func(list []ast.Expr) ([]complex128, bool) {
			out := make([]complex128, len(list))
			for i, e := range list {
				v, ok := constant(e)
				if !ok {
					return nil, false
				}
				out[i] = v
			}
			return out, true
		}
		a, okA := read(aExprs)
		b, okB := read(bExprs)
		z, okZ := constant(zExpr)
		if !okA || !okB || !okZ {
			return 0, false
		}
		return pfqContinueBelowCut(a, b, z)
	}
	return 0, false
}

// cmplxPlusZeroImagWithin drops an imaginary part that is rounding noise beside the real part, so that a
// real parameter computed through complex arithmetic keeps the real-parameter conventions.
func cmplxPlusZeroImagWithin(z complex128) complex128 {
	if math.Abs(imag(z)) <= 1e-15*math.Abs(real(z)) {
		return complex(real(z), 0)
	}
	return z
}

// ellipticEdge is a point of a line Re phi = pi/2 + k*pi off the real axis, for ellipticFPiStripEdge.
type ellipticEdge struct {
	s, x    complex128 // sin p and cos(p)^2, both real
	upper   bool       // the limiting imaginary part of cos(p)^2 is positive
	periods float64
}

func ellipticEdgeOf(phi complex128) (ellipticEdge, bool) {
	if cmplx.IsNaN(phi) || cmplx.IsInf(phi) || imag(phi) == 0 {
		return ellipticEdge{}, false
	}
	periods := math.Ceil(real(phi)/math.Pi - 0.5)
	rp := real(phi) - periods*math.Pi
	tau := imag(phi)
	if math.Abs(math.Abs(rp)-math.Pi/2) > 4e-16*math.Max(1, math.Abs(real(phi))) {
		return ellipticEdge{}, false
	}
	// On the line Re p = +pi/2 the strip is to the left; rounding can also leave p at -pi/2, with the strip
	// to the right. Either way sin p = +-cosh(tau) exactly and the limiting side of cos(p)^2 follows.
	sign := 1.0
	if rp < 0 {
		sign = -1
	}
	return ellipticEdge{
		s:       complex(sign*math.Cosh(tau), 0),
		x:       complex(-math.Sinh(tau)*math.Sinh(tau), 0),
		upper:   sign*tau < 0,
		periods: periods,
	}, true
}

// side is the argument of a Carlson integral for a limit with +0 imaginary parts, back the value for the limit taken.
func (e ellipticEdge) side(w complex128) complex128 { return cmplxPlusZeroImag(e.back(w)) }

func (e ellipticEdge) back(w complex128) complex128 {
	if e.upper {
		return w
	}
	return cmplx.Conj(w)
}

// ellipticEStripEdge is E(phi | m) on the lines of ellipticFPiStripEdge, as the same limit from inside the strip.
func ellipticEStripEdge(phi, m complex128) (complex128, bool) {
	edge, ok := ellipticEdgeOf(phi)
	if !ok {
		return 0, false
	}
	s := edge.s
	val := s // E(phi | 1) = sin(phi) on the strip
	if m != 1 {
		d := 1 - m*s*s
		if ellipticOnUndecidedCut(cmplxPlusZeroImag(d), m) {
			return 0, false
		}
		rf, okF := cmplxCarlsonRF(edge.x, edge.side(d), 1)
		rd, okD := cmplxCarlsonRD(edge.x, edge.side(d), 1)
		if !okF || !okD {
			return 0, false
		}
		val = s*edge.back(rf) - m/3*s*s*s*edge.back(rd)
	}
	if edge.periods != 0 {
		complete, ok := ellipticEOnStrip(complex(math.Pi/2, 0), m)
		if !ok {
			return 0, false
		}
		val += complex(2*edge.periods, 0) * complete
	}
	return val, carlsonUsable(val)
}

// ellipticFPiStripEdge is F(phi | m) (withPi false) or Pi(n; phi | m) on the lines Re phi = pi/2 + k*pi off
// the real axis, where cmplxEllipticFPiComplexM declines because cos(phi)^2 is on Carlson's cut. The strip
// of that function is -pi/2 < Re p <= pi/2, so the value taken is the limit from the LEFT of the line,
// from inside the strip. With p = pi/2 - delta + i*tau: sin p -> cosh(tau), cos(p)^2 -> -sinh(tau)^2 with
// an imaginary part of the sign of -tau, and for a real m > 0 the root argument D = 1 - m sin(p)^2 has an
// imaginary part of that same sign. For real parameters R_F and R_J at the conjugate point are the
// conjugates, so the limit from the side "-i0" is the conjugate of the evaluation with +0 imaginary
// parts, which is what the Carlson routines compute for a negative real argument. On the real segments
// the documented convention (+i sqrt|D|) is this same limit from below (tau < 0 at the edge).
//
// For real n > 0, q = 1 - n sin(p)^2 has the limiting side of cos(p)^2 as well, so q < 0 (the integrand's poles
// sin(t)^2 = 1/n are on the real segments, which the path to a point off the real axis does not meet) is the
// same one-sided limit, taken by the rotated quadrature of R_J. Declined: q = 0 (the pole at phi itself), a
// non-real m with D on its cut, and whatever the Carlson routines decline.
func ellipticFPiStripEdge(phi, n, m complex128, withPi bool) (complex128, bool) {
	edge, ok := ellipticEdgeOf(phi)
	if !ok || m == 1 {
		return 0, false
	}
	s, x, side, back, periods := edge.s, edge.x, edge.side, edge.back, edge.periods
	d := 1 - m*s*s
	if ellipticOnUndecidedCut(cmplxPlusZeroImag(d), m) {
		return 0, false
	}
	rfSide, ok := cmplxCarlsonRF(x, side(d), 1)
	if !ok {
		return 0, false
	}
	val := s * back(rfSide)
	if withPi {
		q := 1 - n*s*s
		if q == 0 {
			return 0, false // the pole of the integrand at phi itself
		}
		// q < 0 (n > 0, so q has the limiting side of cos(p)^2): R_J's parameter on its cut, read as the
		// same one-sided limit as the arguments (cmplxCarlsonRJRotated).
		rjSide, ok := cmplxCarlsonRJChecked(x, side(d), 1, side(q))
		if !ok {
			return 0, false
		}
		val += n / 3 * s * s * s * back(rjSide)
	}
	if periods != 0 {
		complete, ok := ellipticFPiOnStrip(complex(math.Pi/2, 0), n, m, withPi)
		if !ok && withPi {
			complete, ok = ellipticCompletePiPrincipalValue(n, m)
		}
		if !ok {
			return 0, false
		}
		val += complex(2*periods, 0) * complete
	}
	if !carlsonUsable(val) {
		return 0, false
	}
	return val, true
}

// carlsonRJPrincipalValue returns the Cauchy principal value of R_J(x, y, z, -q) for real x, y, z >= 0 (at most
// one of them 0) and q > 0, by NIST Handbook 19.20.14 with p of 19.20.15 (see ellipticPiPastPole), and R_F(x, y, z),
// which the formula computes on the way.
func carlsonRJPrincipalValue(x, y, z, q float64) (rjPV, rf complex128, ok bool) {
	if !(q > 0) || !(x >= 0) || !(y >= 0) || !(z >= 0) {
		return 0, 0, false
	}
	args := []float64{x, y, z}
	sort.Float64s(args)
	lo, mid, hi := args[0], args[1], args[2]
	if mid == 0 {
		return 0, 0, false
	}
	pp := (hi*(lo+mid+q) - lo*mid) / (hi + q)
	rf, ok = cmplxCarlsonRF(complex(lo, 0), complex(mid, 0), complex(hi, 0))
	if !ok {
		return 0, 0, false
	}
	rj, ok := cmplxCarlsonRJChecked(complex(lo, 0), complex(mid, 0), complex(hi, 0), complex(pp, 0))
	if !ok {
		return 0, 0, false
	}
	hyper := complex(0, 0)
	if lo != 0 {
		rc, ok := cmplxCarlsonRC(complex(lo*mid+pp*q, 0), complex(pp*q, 0))
		if !ok {
			return 0, 0, false
		}
		hyper = complex(3*math.Sqrt(lo*mid*hi/(lo*mid+pp*q)), 0) * rc
	}
	return (complex(pp-hi, 0)*rj - 3*rf + hyper) / complex(q+hi, 0), rf, true
}

// ellipticPiPastPole is the Cauchy principal value of Pi(n; phi | m) for real n, m where the path from 0 has
// passed the pole sin(t)^2 = 1/n of the integrand (1 - n sin(phi)^2 < 0), in the range m sin(phi)^2 < 1 where
// the root D is real and positive. phi is real, or on the strip's imaginary axis Re phi = k*pi: there
// sin(phi)^2 = -sinh(Im phi)^2 is real too, the path from k*pi is the segment of the imaginary axis, and the
// pole is on it when n < 0 (1 - n sin(t)^2 = 1 + n sinh(tau)^2 vanishes at sinh(tau)^2 = -1/n). With
// x = cos(phi)^2 = 1 - sin(phi)^2, y = D, z = 1 (NIST 19.25.14) all three are real and nonnegative and the
// parameter is -q, q = n sin(phi)^2 - 1 > 0, which is the case of NIST Handbook 19.20.14: for
// 0 <= x <= y <= z (a permutation of the three),
//
//	(q + z) R_J(x, y, z, -q) = (p - z) R_J(x, y, z, p) - 3 R_F(x, y, z)
//	                           + 3 sqrt(x y z/(x y + p q)) R_C(x y + p q, p q),
//	p = (z (x + y + q) - x y)/(z + q)                                           (19.20.15),
//
// with p > 0, so the right side is in the routines' domain. The principal value is the convention the
// quasi-period already has (ellipticCompletePiPrincipalValue), so the value is continuous through
// phi = pi/2 + k*pi; it differs from either one-sided limit by an imaginary constant on each interval
// between poles, which no derivative sees.
//
// Declined, never approximated: D <= 0 (m sin(phi)^2 >= 1 beside a pole: R_J then has a negative argument
// as well as a negative parameter, which 19.20.14 does not cover), the pole itself, and n = 1 or m = 1.
func ellipticPiPastPole(phi complex128, n, m float64) (complex128, bool) {
	if cmplx.IsNaN(phi) || cmplx.IsInf(phi) || m == 1 {
		return 0, false
	}
	periods := math.Ceil(real(phi)/math.Pi - 0.5)
	p0 := phi - complex(periods*math.Pi, 0)
	if imag(p0) != 0 && real(p0) != 0 {
		return 0, false // sin(p0)^2 is not real
	}
	s := cmplx.Sin(p0)
	s2 := real(s * s)
	x, d := 1-s2, 1-m*s2
	q := n*s2 - 1
	if !(q > 0) || !(d > 0) || !(x >= 0) {
		return 0, false
	}
	rjPV, rf, ok := carlsonRJPrincipalValue(x, d, 1, q)
	if !ok {
		return 0, false
	}
	val := s*rf + complex(n/3, 0)*s*s*s*rjPV
	if periods != 0 {
		// The quasi-period: the complete integral, a principal value when its pole is on the real path (n > 1).
		complete, ok := ellipticFPiOnStrip(complex(math.Pi/2, 0), complex(n, 0), complex(m, 0), true)
		if !ok {
			complete, ok = ellipticCompletePiPrincipalValue(complex(n, 0), complex(m, 0))
		}
		if !ok {
			return 0, false
		}
		val += complex(2*periods, 0) * complete
	}
	if !carlsonUsable(val) {
		return 0, false
	}
	return val, true
}
