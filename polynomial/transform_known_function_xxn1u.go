package polynomial

// Ferratica-xxn1u: the transforms write L_f(s) and F_f(w) for the transform of an
// UNKNOWN function f(t). A function this system defines (erf, abs, tan, floor, ...) is not
// unknown: its transform is either computed or declined, never named.

import (
	"fmt"
	"math/big"
	"regexp"
	"strings"

	"ferratica/ast"
)

// transformProbePoints are where transformKnowsFunction asks the float evaluator for a value; two
// points, so that a function undefined at one of them (arcsec at 1/2) is still recognised.
var transformProbePoints = []float64{0.5, 2}

// transformKnowsFunction reports whether name is a one-argument function this system gives a
// meaning to. It asks the system's own engines rather than a list: the name is known when the
// real differentiator has a derivative rule for it or the float evaluator has a value for it, and
// the step and impulse spellings are the ones the transform matchers themselves read.
func transformKnowsFunction(name string) bool {
	if laplaceStepCallName(name) || laplaceImpulseCallName(name) {
		return true
	}
	const probeVar = "t"
	call := ast.NewCall(name, ast.NewVariable(probeVar))
	if _, err := differentiateStandaloneRealAST(call, probeVar); err == nil {
		return true
	}
	for _, x := range transformProbePoints {
		if _, err := evalNumericExprFloat64(call, map[string]float64{probeVar: x}); err == nil {
			return true
		}
		// The complex evaluator of the verifier holds the special functions (lambertw, Ei, ...);
		// the point is off the real axis so that no branch cut or real pole is hit.
		if _, err := cdEval(call, probeVar, map[string]complex128{probeVar: complex(x, 0.25)}); err == nil {
			return true
		}
	}
	return false
}

// laplaceShiftedTrigTable is the transform of sin, cos, sinh and cosh of a*t+b with b != 0, from
// the addition theorems and the entries for b = 0:
//
//	L{sin(a*t+b)}  = (a*cos(b) + s*sin(b))/(s^2 + a^2)
//	L{cos(a*t+b)}  = (s*cos(b) - a*sin(b))/(s^2 + a^2)
//	L{sinh(a*t+b)} = (a*cosh(b) + s*sinh(b))/(s^2 - a^2)
//	L{cosh(a*t+b)} = (s*cosh(b) + a*sinh(b))/(s^2 - a^2)
//
// The second shift theorem needs them: sin(t)*H(t-c) is exp(-c*s)*L{sin(t+c)}. b is a nonzero
// rational number (see below).
func laplaceShiftedTrigTable(expr ast.Expr, timeVar, transformVar string) (string, bool) {
	arg, kind, ok := matchTrigHyperbolicCall(expr, timeVar)
	if !ok {
		return "", false
	}
	a, b, okAffine := affineExpr(arg, timeVar)
	if !okAffine || affineExprIsZero(a, timeVar) || affineExprIsZero(b, timeVar) {
		return "", false
	}
	// The simplifier prints sin(b) and cos(b) through tan(b/2) = sin(b)/(1 + cos(b)), which is
	// 0/0 at b = pi. A nonzero rational b is never an odd multiple of pi, so only such a phase
	// is answered; a symbolic phase is declined.
	if r, rational := evalNumericRat(b); !rational || r == nil || r.Sign() == 0 {
		return "", false
	}
	s := ast.NewVariable(transformVar)
	two := ast.NewNumberLiteral(big.NewRat(2, 1))
	sSquared := ast.NewPower(cloneExprAST(s), cloneExprAST(two))
	aSquared := ast.NewPower(cloneExprAST(a), two)
	of := func(name string) ast.Expr { return ast.NewCall(name, cloneExprAST(b)) }
	var numer, denom ast.Expr
	switch kind {
	case "sin":
		numer = ast.NewAdd(ast.NewMul(cloneExprAST(a), of("cos")), ast.NewMul(s, of("sin")))
		denom = ast.NewAdd(sSquared, aSquared)
	case "cos":
		numer = ast.NewSub(ast.NewMul(s, of("cos")), ast.NewMul(cloneExprAST(a), of("sin")))
		denom = ast.NewAdd(sSquared, aSquared)
	case "sinh":
		numer = ast.NewAdd(ast.NewMul(cloneExprAST(a), of("cosh")), ast.NewMul(s, of("sinh")))
		denom = ast.NewSub(sSquared, aSquared)
	case "cosh":
		numer = ast.NewAdd(ast.NewMul(s, of("cosh")), ast.NewMul(cloneExprAST(a), of("sinh")))
		denom = ast.NewSub(sSquared, aSquared)
	default:
		return "", false
	}
	return simplifyStandaloneFormattedExpr(ast.NewDiv(numer, denom), transformVar), true
}

// laplaceSpecialTable holds the transforms of known non-elementary functions.
//
//	L{erf(b*t)}  = exp(s^2/(4*b^2))*erfc(s/(2*b))/s   for b > 0, Re s > 0 (DLMF 7.14.2); erf is
//	               odd, so b < 0 changes the sign.
//	L{floor(t)}  = 1/(s*(exp(s) - 1))                  for Re s > 0: on t >= 0, floor(t) is the sum
//	               over n >= 1 of H(t-n), each term has transform exp(-n*s)/s by the second shift
//	               theorem, and the geometric series sums to exp(-s)/(s*(1 - exp(-s))).
func laplaceSpecialTable(expr ast.Expr, timeVar, transformVar string) (string, bool) {
	if out, ok := laplaceShiftedTrigTable(expr, timeVar, transformVar); ok {
		return out, true
	}
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return "", false
	}
	a, b, okAffine := affineCoeff(normalizeStandaloneExpr(cloneExprAST(call.Args[0]), timeVar), timeVar)
	if !okAffine || a == nil || b == nil || b.Sign() != 0 || a.Sign() == 0 {
		return "", false
	}
	s := transformVar
	switch strings.ToLower(strings.TrimSpace(call.Callee.Name)) {
	case "erf":
		scale := new(big.Rat).Abs(a)
		fourSq := new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(scale, scale))
		twice := new(big.Rat).Mul(big.NewRat(2, 1), scale)
		out := "exp(" + s + "^2/(" + fourSq.RatString() + "))*erfc(" + s + "/(" + twice.RatString() + "))/" + s
		if a.Sign() < 0 {
			out = "-" + out
		}
		return out, true
	case "floor":
		if a.Cmp(big.NewRat(1, 1)) != 0 {
			return "", false
		}
		return "1/(" + s + "*(exp(" + s + ") - 1))", true
	}
	return "", false
}

// fourierImpulseTransform is F{dirac(a*t+b)} = exp(i*(b/a)*w)/abs(a) under the convention
// F(w) = integral f(t) exp(-i*w*t) dt: dirac(a*t+b) = dirac(t + b/a)/abs(a) for real a != 0.
func fourierImpulseTransform(expr ast.Expr, timeVar, freqVar string) (string, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 || !laplaceImpulseCallName(call.Callee.Name) {
		return "", false
	}
	coeff, constant, ok := symbolicAffine(call.Args[0], timeVar)
	if !ok {
		return "", false
	}
	coeffText := formatRawStandaloneExpr(coeff, timeVar)
	constText := formatRawStandaloneExpr(constant, timeVar)
	if coeffText == "0" {
		return "", false
	}
	out := "1"
	if constText != "0" {
		out = "exp(i*((" + constText + ")/(" + coeffText + "))*" + freqVar + ")"
	}
	if coeffText != "1" {
		out = "(1/abs(" + coeffText + "))*" + out
	}
	return out, true
}

// collectCalleeNames records the name of every function called in expr.
func collectCalleeNames(expr ast.Expr, out map[string]bool) {
	switch e := expr.(type) {
	case *ast.CallExpr:
		if e == nil {
			return
		}
		if e.Callee != nil {
			out[e.Callee.Name] = true
		}
		for _, arg := range e.Args {
			collectCalleeNames(arg, out)
		}
	case *ast.BinaryExpr:
		if e != nil {
			collectCalleeNames(e.Left, out)
			collectCalleeNames(e.Right, out)
		}
	case *ast.UnaryExpr:
		if e != nil {
			collectCalleeNames(e.Expr, out)
		}
	}
}

// laplaceInitialValueName matches the symbols laplaceInitialValue writes for f(0), f'(0), ...:
// the function's name, an underscore and the order.
var laplaceInitialValueName = regexp.MustCompile(`^(.+)_[0-9]+$`)

// laplaceForeignSymbol returns a symbol of the answer that is neither the transform variable, a
// built-in constant, a symbol of the input, nor an initial value f_k of a function f the input
// calls. Such a symbol can only be a name some internal stage generated (a tower variable t1, a
// constant cexp2), and an answer that shows one is a function of an undefined symbol.
func laplaceForeignSymbol(answer string, inputs []ast.Expr, transformVar string) (string, bool) {
	parsed, err := parseStandaloneExpr(answer)
	if err != nil {
		return "", false
	}
	allowed := map[string]bool{transformVar: true}
	callees := map[string]bool{}
	for _, input := range inputs {
		collectSymbolNames(input, allowed)
		collectCalleeNames(input, callees)
	}
	found := map[string]bool{}
	collectSymbolNames(parsed, found)
	for name := range found {
		if allowed[name] {
			continue
		}
		if _, constant := IsBuiltinConstantName(name); constant {
			continue
		}
		if m := laplaceInitialValueName.FindStringSubmatch(name); m != nil && callees[m[1]] {
			continue
		}
		return name, true
	}
	return "", false
}

// laplaceCheckAnswerSymbols fails when the answer holds a symbol the input does not explain.
func laplaceCheckAnswerSymbols(answer string, inputs []ast.Expr, transformVar string) error {
	if name, foreign := laplaceForeignSymbol(answer, inputs, transformVar); foreign {
		return fmt.Errorf("laplace: the computed transform contains the internal symbol %s, which is not part of the input; no answer is returned", name)
	}
	return nil
}
