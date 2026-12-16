package polynomial

// Continuity of a quadratic-radical answer across the real turning points of its chart.
//
// The complex-point certificate proves F' = f pointwise; the VALUE of F can still jump where the chart folds
// (t = sin(theta) = +-1, i.e. x = 0 and the real roots of the paired base), because the Mobius amplitude
// arcsin(sqrt(w)) of the two-radical engine changes branch there while its locally constant unit changes
// sign. An antiderivative of a function that is bounded near such a point must be continuous, so a
// candidate whose value jumps at x = 0 or at a real root of a radical base is rejected (the other engine
// assignments are tried). A point where the integrand blows up (a pole) is skipped. This is a numeric
// refuter at the verifier's parameter sets, never a verdict: a candidate that cannot be evaluated there is
// kept.

import (
	"math"
	"math/cmplx"

	"ferratica/ast"
)

const (
	quadradJumpFar   = 1e-3
	quadradJumpNear  = 1e-5
	quadradJumpTol   = 1e-3
	quadradPoleBound = 1e5
)

// quadradTurningPoints are the real x at which the chart folds, for one parameter set.
func quadradTurningPoints(d *quadradData, variable string, env map[string]complex128) []float64 {
	pts := []float64{0}
	for _, a := range d.atoms {
		p, okP := lpRealValue(a.p, variable, env, 0)
		q, okQ := lpRealValue(a.q, variable, env, 0)
		if !okP || !okQ || imag(p) != 0 || imag(q) != 0 || real(q) == 0 {
			continue
		}
		if r := -real(p) / real(q); r > 0 {
			pts = append(pts, math.Sqrt(r), -math.Sqrt(r))
		}
	}
	return pts
}

// quadradJumps reports the first turning point at which the answer's value jumps although the integrand is
// bounded there, or -1 when none does at the checked parameter sets.
func quadradJumps(expr, answer, variable string, d *quadradData) (jumpAt float64, jumps bool) {
	iast, ok1 := sfbpParse(expr)
	aast, ok2 := sfbpParse(answer)
	if !ok1 || !ok2 {
		return 0, false
	}
	_, sets, ok := hypergeometricFreeParams(variable, iast, aast)
	if !ok {
		return 0, false
	}
	for _, env := range sets {
		for _, x0 := range quadradTurningPoints(d, variable, env) {
			if quadradIsPole(iast, variable, env, x0) {
				continue
			}
			if quadradValueJumps(aast, variable, env, x0) {
				return x0, true
			}
		}
	}
	return 0, false
}

// quadradValueJumps: the gap of the values on both sides of x0 does not shrink with the distance (a jump), as
// it does for a continuous function (linearly, or like a square root next to an integrable singularity).
func quadradValueJumps(a ast.Expr, variable string, env map[string]complex128, x0 float64) bool {
	gap := func(delta float64) (g, scale float64, ok bool) {
		l, okL := lpRealValue(a, variable, env, x0-delta)
		r, okR := lpRealValue(a, variable, env, x0+delta)
		return cmplx.Abs(r - l), 1 + cmplx.Abs(l), okL && okR
	}
	far, scale, okF := gap(quadradJumpFar)
	near, _, okN := gap(quadradJumpNear)
	return okF && okN && near > quadradJumpTol*scale && near > 0.5*far
}

func quadradIsPole(f ast.Expr, variable string, env map[string]complex128, x0 float64) bool {
	for _, dx := range []float64{1e-4, -1e-4} {
		v, ok := lpRealValue(f, variable, env, x0+dx)
		if !ok || cmplx.Abs(v) > quadradPoleBound {
			return true
		}
	}
	return false
}

// quadradRealEvaluable reports whether the answer evaluates on the real axis at a fixed positive parameter set
// (the i-th parameter is 1.2 + 0.43 i: distinct ratios, all radicands positive for the RUBI forms), at points
// on both sides of x = 0 and beyond. A candidate whose amplitude leaves the evaluator's range there (a Moebius
// amplitude arcsin(sqrt(w)) with w > 1 on the real line) is only a fallback.
func quadradRealEvaluable(answer, variable string, params []string) bool {
	aast, ok := sfbpParse(answer)
	if !ok {
		return false
	}
	env := map[string]complex128{}
	for i, p := range params {
		env[p] = complex(1.2+0.43*float64(i), 0)
	}
	for _, x := range []float64{-0.7, 0.35, 0.9, 1.6} {
		if _, ok := lpRealValue(aast, variable, env, x); !ok {
			return false
		}
	}
	return true
}
