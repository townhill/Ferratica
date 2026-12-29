package polynomial

// Answers that are wrong on the real line alone (Ferratica-uvrv3).
//
// The variable and the parameters are real, functions take their principal values, and an antiderivative must hold at
// every real x where both sides are defined, on a cut too (user decision 2026-11-06, Ferratica-k0co7). The
// refuter compared at points off the real axis only, and discarded those near a cut, where a side is chosen by the sign
// of a rounding error. It could not see that arctan(x)^2/2 is wrong for
//
//	arctan(x)*(1/(1+x^2) + (log(x)+log(1/x))/x):
//
// log(x) + log(1/x) is 0 off the axis and for x > 0, and 2*pi*i for x < 0, where both logarithms are read from above.
//
// Here x is real and both evaluators run in their real-axis mode, which makes a number that is real up to rounding
// exactly real, so that a cut is read from above on both sides. A disagreement counts when it is confirmed at 256 bits
// (preExactBigBudget.confirms) at the point and at a second one beside it: a wrong side of a cut is wrong on an
// interval. The real-axis mode drops the part of a number that is 1e-13 of it. Where terms cancel that part can be
// genuine: RUBI's integral of (a+i*a*sinh(e+f*x))^2/(c+d*x)^3 has terms of 1e19 that cancel to 1e4. So the disagreement
// must also remain when only a part of 1e-40 is dropped. Agreement here certifies nothing.
//
// The evaluators have no abs and sign, because these are not analytic. For a real u != 0 the sign s of u is constant
// around the point, abs(u) = s*u and sign(u) = s, so both sides are read with these (signsAt). log(x)^2/2 is wrong for
// sign(x)*log(x)/x where x < 0.

import (
	"fmt"
	"math"
	"math/big"
	"strings"

	"ferratica/ast"
)

const (
	// realLineNeighbour scales a refuting point to the second one.
	realLineNeighbour = 1.0009765625
	// realLineBigSamples bounds the 256-bit samples of one binding (CLAUDE.md §7: a work cap, never a clock). When they
	// are spent the binding is not refuted.
	realLineBigSamples = 6
	// realLineOffset is the distance of the points beside the axis at which an answer with float64 roots must agree.
	realLineOffset = 1e-6
	// realLineFineNoise is the second bound for a part that is dropped as rounding noise; 256 bits are 1e-77.
	realLineFineNoise = 1e-40
	// realLineLeastSignedValue is the least size in float64 of a number whose sign is read.
	realLineLeastSignedValue = 1e-6
)

// refutedOnRealLine looks for a real point where the derivative of the answer is not the integrand, for one binding of
// the parameters to real values, and returns it with the relative disagreement.
//
// float64Roots says that the answer holds roots written in float64, which 256 bits do not make more accurate. A
// disagreement then counts only where the answer agrees beside the axis, so that it is not the error of the roots.
func refutedOnRealLine(aAST, iAST ast.Expr, variable string, binding map[string]complex128, float64Roots bool) (x, residual float64, wrong bool) {
	budget := preExactBigBudget{samples: realLineBigSamples, freeNoisy: realLineBigSamples}
	hasSigns := exprHasRealVariableSemantics(aAST) || exprHasRealVariableSemantics(iAST)
	sidesAt := func(x float64) (answer, integrand ast.Expr, ok bool) {
		if !hasSigns {
			return aAST, iAST, true
		}
		if answer, ok = signsAt(aAST, variable, binding, x); !ok {
			return nil, nil, false
		}
		integrand, ok = signsAt(iAST, variable, binding, x)
		return answer, integrand, ok
	}
	confirmedAt := func(x float64) (float64, bool) {
		answer, integrand, ok := sidesAt(x)
		if !ok || budget.spent() {
			return 0, false
		}
		sample, ok := preExactBigCompareMode(answer, integrand, variable, binding, complex(x, 0), true)
		residual, ok := budget.confirms(sample, ok)
		return residual, ok && sample.disagreesWithFineNoise()
	}
	for _, at := range ihRealAxisPoints {
		answer, integrand, ok := sidesAt(at)
		if !ok || !disagreesOnRealLine(answer, integrand, variable, binding, at) ||
			float64Roots && !agreesBesideRealLine(answer, integrand, variable, binding, at) {
			continue
		}
		residual, ok := confirmedAt(at)
		if !ok {
			continue
		}
		if _, ok := confirmedAt(at * realLineNeighbour); ok {
			return at, residual, true
		}
	}
	return 0, 0, false
}

// signsAt returns e with abs(u) as s*u and sign(u) as s, s the sign of u at the real point x. ok is false when some u is
// not real there, not known, or too close to 0 to have a sign.
func signsAt(e ast.Expr, variable string, binding map[string]complex128, x float64) (_ ast.Expr, ok bool) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		inner, ok := signsAt(n.Expr, variable, binding, x)
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, ok
	case *ast.BinaryExpr:
		left, okLeft := signsAt(n.Left, variable, binding, x)
		right, okRight := signsAt(n.Right, variable, binding, x)
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, okLeft && okRight
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			if args[i], ok = signsAt(a, variable, binding, x); !ok {
				return nil, false
			}
		}
		if !hasSignSemantics(n) || len(args) != 1 {
			return &ast.CallExpr{Callee: n.Callee, Args: args}, true
		}
		env := preExactEvalEnv(variable, binding, complex(x, 0))
		env[cdRealAxisKey] = 0
		u, err := cdEval(args[0], variable, env)
		if err != nil || imag(u.v) != 0 || imag(u.d) != 0 || !(math.Abs(real(u.v)) > realLineLeastSignedValue) {
			return nil, false
		}
		sign := ast.Expr(ast.NewInteger(big.NewInt(int64(math.Copysign(1, real(u.v))))))
		if strings.EqualFold(n.Callee.Name, "abs") {
			return ast.NewMul(sign, args[0]), true
		}
		return sign, true
	}
	return e, true
}

// disagreesWithFineNoise evaluates a real-axis sample again with the bound realLineFineNoise.
func (s preExactBigSample) disagreesWithFineNoise() bool {
	s.realAxis, s.axisNoise = true, realLineFineNoise
	if !s.evaluate() {
		return false
	}
	rel, ok := s.rel()
	return ok && rel > preExactRefuterBigTol
}

// disagreesOnRealLine is the float64 screen of refutedOnRealLine. A side without a value is no disagreement.
func disagreesOnRealLine(aAST, iAST ast.Expr, variable string, binding map[string]complex128, x float64) bool {
	env := preExactEvalEnv(variable, binding, complex(x, 0))
	env[cdRealAxisKey] = 0
	rel, status, _ := preExactFloatSampleIn(aAST, iAST, variable, env)
	return status == preExactSampleCompared && rel > preExactRefuterFloatTol
}

func agreesBesideRealLine(aAST, iAST ast.Expr, variable string, binding map[string]complex128, x float64) bool {
	for _, offset := range []float64{realLineOffset, -realLineOffset} {
		rel, status, _ := preExactFloatSample(aAST, iAST, variable, binding, complex(x, offset))
		if status == preExactSampleCompared && rel <= preExactRefuterFloatTol {
			return true
		}
	}
	return false
}

// rootSumRefutedOnRealLine is refutedOnRealLine for an answer with root sums, each written out at the binding.
func rootSumRefutedOnRealLine(expr, formatted, variable string) (bool, string) {
	iAST := mustParseOrNil(expr)
	template, blocks, err := extractNumericRootSums(formatted)
	if iAST == nil || err != nil || len(blocks) == 0 {
		return false, ""
	}
	parts, ok := rootSumParts(template, blocks)
	if !ok {
		return false, ""
	}
	iAST = rewriteHyperbolicReciprocals(iAST)
	names := radicalTransportParams(variable, append(parts, iAST)...)
	for _, binding := range radicalTransportBindings(names) {
		expanded, ok := expandRootSumsNumerically(template, blocks, binding, variable)
		if !ok {
			continue
		}
		aAST := mustParseOrNil(expanded)
		if aAST == nil {
			continue
		}
		if x, residual, wrong := refutedOnRealLine(rewriteHyperbolicReciprocals(aAST), iAST, variable, binding, true); wrong {
			return true, realLineWitness(variable, x, residual, binding, names)
		}
	}
	return false, ""
}

func realLineWitness(variable string, x, residual float64, binding map[string]complex128, names []string) string {
	return fmt.Sprintf("principal values on the real line: |D(answer) - integrand|/|integrand| = %.3g at %s = %v%s (confirmed at 256 bits)",
		residual, variable, x, formatPreExactBinding(binding, names))
}
