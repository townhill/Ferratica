package polynomial

// Real-axis acceptance of a log-polylog answer (RUBI batch 22).
//
// The complex-point certificate (verifyHypergeometricAnswerByComplexAD) checks d/dx F = f off the real
// axis. It cannot see a defect that exists only ON the real line: the reduction treats a symbol u = log(g)
// as an opaque function with a known derivative, and a symbol with two or more real letters satisfies
// u = sum n_i log(x - alpha_i) only up to the locally constant 2 pi i K (the unwinding number, Corless and
// Jeffrey 1996, eq. (5) and Thm 1). At a real root of g where the integrand is integrable (log(g)^2/x^3 at
// a root of g) a true antiderivative is continuous, but the formal one jumps by the difference of the
// constants of the two sides, although its derivative is right on every interval.
//
// So an answer is accepted only if, at the verifier's parameter sets, the derivative agrees with the
// integrand ON the real axis (the evaluator's cut conventions: principal log, polylog cut [1, inf) read
// from below) in every interval cut out by the real critical points of the logarithm and polylogarithm
// arguments and next to each of them. The continuity of the answer across a critical point where the
// integrand is integrable is NOT required (it is the standard of this project that the derivative is right
// at every real x where the integrand is defined); lpAnswerJumps reports those jumps for diagnosis.

import (
	"math"
	"math/cmplx"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// lpIntervalFractions: where each interval between critical points is sampled, best conditioned first.
// The last four lie close to the middle: an answer with a pole of order k printed as partial fractions at an
// interior point (x^-19 terms against logarithms, for the integrand L^2/x^20) loses about
// (|x|^2*|e/d|)^(k/2) to cancellation away from that point, so at |x| = 1.6 and 3.2 on (-4, 4) the residual is
// float64 noise (5.5e-3 at x = 3.2 where the same answer agrees to 6e-13 at x = 0.5). One agreeing sample
// decides an interval (lpCheckRealSet), so more samples never accept a branch defect.
var lpIntervalFractions = []float64{0.5, 0.3, 0.7, 0.1, 0.9, 0.4, 0.6, 0.45, 0.55}

const (
	lpScanRange   = 30.0
	lpScanStep    = 0.0137
	lpRealAxisTol = 1e-6
	lpJumpTol     = 1e-5
	lpMaxCrit     = 24
)

const lpNoRealSample = "no real-axis sample was evaluable"

// lpCollectArgs lists the argument expressions whose real zero crossings are critical: log(a) gives a,
// polylog(k, z) gives 1 - z (the cut [1, inf) starts where it vanishes).
func lpCollectArgs(e ast.Expr, out *[]ast.Expr) {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil {
			switch strings.ToLower(n.Callee.Name) {
			case "log":
				if len(n.Args) == 1 {
					*out = append(*out, n.Args[0])
				}
			case "polylog":
				if len(n.Args) == 2 {
					*out = append(*out, ast.NewSub(lpInt(1), n.Args[1]))
				}
			}
		}
		for _, a := range n.Args {
			lpCollectArgs(a, out)
		}
	case *ast.BinaryExpr:
		lpCollectArgs(n.Left, out)
		lpCollectArgs(n.Right, out)
	case *ast.UnaryExpr:
		lpCollectArgs(n.Expr, out)
	}
}

func lpRealEnv(env map[string]complex128, variable string, x float64) map[string]complex128 {
	out := map[string]complex128{cdTinyConstantsKey: 0, cdRealAxisKey: 0}
	for k, v := range env {
		out[k] = v
		if lk := strings.ToLower(k); lk != k {
			if _, taken := env[lk]; !taken {
				out[lk] = v
			}
		}
	}
	out[strings.ToLower(variable)] = cdSnapRealAxis(complex(x, 0))
	return out
}

// lpRealValue is the value of e at the real point x, ok=false when undefined or not finite.
func lpRealValue(e ast.Expr, variable string, env map[string]complex128, x float64) (complex128, bool) {
	v, err := cdEval(e, variable, lpRealEnv(env, variable, x))
	if err != nil || cmplx.IsNaN(v.v) || cmplx.IsInf(v.v) {
		return 0, false
	}
	return v.v, true
}

// lpCriticalPoints: the real sign changes (zeros or poles) of the real-valued arguments, by scan and bisection.
func lpCriticalPoints(args []ast.Expr, variable string, env map[string]complex128) []float64 {
	var crit []float64
	for _, a := range args {
		prev, prevOK, prevX := 0.0, false, 0.0
		for x := -lpScanRange; x <= lpScanRange; x += lpScanStep {
			v, ok := lpRealValue(a, variable, env, x)
			if !ok || math.Abs(imag(v)) > 1e-9*(1+math.Abs(real(v))) {
				prevOK = false
				continue
			}
			if prevOK && (prev < 0) != (real(v) < 0) && prev != 0 {
				lo, hi := prevX, x
				loNeg := prev < 0
				for i := 0; i < 70; i++ {
					mid := (lo + hi) / 2
					mv, mok := lpRealValue(a, variable, env, mid)
					if !mok {
						break
					}
					if (real(mv) < 0) == loNeg {
						lo = mid
					} else {
						hi = mid
					}
				}
				crit = append(crit, (lo+hi)/2)
			}
			prev, prevOK, prevX = real(v), true, x
		}
	}
	sort.Float64s(crit)
	var out []float64
	for _, c := range crit {
		if len(out) == 0 || c-out[len(out)-1] > 1e-7 {
			out = append(out, c)
		}
	}
	return out
}

// lpRealAxisAccept reports whether the answer passes the real-axis checks described in the file comment.
func lpRealAxisAccept(expr, answer, variable string) (bool, string) {
	iast, errs := parser.Parse(expr)
	if len(errs) > 0 || iast == nil {
		return false, "integrand did not parse"
	}
	aast, errs := parser.Parse(answer)
	if len(errs) > 0 || aast == nil {
		return false, "answer did not parse"
	}
	_, sets, ok := hypergeometricFreeParams(variable, iast, aast)
	if !ok {
		return false, "too many parameters"
	}
	var args []ast.Expr
	lpCollectArgs(aast, &args)
	lpCollectArgs(iast, &args)
	for _, env := range sets {
		crit := lpCriticalPoints(args, variable, env)
		if len(crit) > lpMaxCrit {
			return false, "too many real critical points"
		}
		why := lpCheckRealSet(iast, aast, expr, answer, variable, env, crit)
		// A parameter set on a degenerate value of the answer (c*sqrt(-4*f/g) = 2 in a denominator at
		// c = 1, f = 1, g = -1) evaluates at no real sample. It is re-sampled exactly as the complex-point
		// certificate re-samples it (perturbedParamSet), and the moved set must pass the same checks.
		for retry := 1; retry <= complexADDegenerateSetRetries && why == lpNoRealSample; retry++ {
			moved := perturbedParamSet(env, retry)
			crit = lpCriticalPoints(args, variable, moved)
			if len(crit) > lpMaxCrit {
				return false, "too many real critical points"
			}
			why = lpCheckRealSet(iast, aast, expr, answer, variable, moved, crit)
		}
		if why != "" {
			return false, why
		}
	}
	return true, ""
}

func lpCheckRealSet(iast, aast ast.Expr, expr, answer, variable string, env map[string]complex128, crit []float64) string {
	// The two outer intervals are sampled within a few units of the critical points: far out, float64
	// cancellation (not the answer) limits the residual.
	lo, hi := -4.0, 4.0
	if len(crit) > 0 {
		lo, hi = crit[0]-4, crit[len(crit)-1]+4
	}
	edges := append([]float64{lo}, crit...)
	edges = append(edges, hi)
	// A branch defect of this class is F = (true antiderivative) + (locally constant) * log(x - beta): its
	// derivative error c/(x - beta) is nonzero on the WHOLE interval between two critical points, with c a
	// multiple of 2*pi*i times a coefficient of the answer. So one sample of an interval at which the
	// derivative agrees to lpRealAxisTol decides that interval, and an interval is refuted only when every
	// evaluable sample of it disagrees. Requiring every sample to agree declined correct answers: next to a
	// critical point the printed pole terms cancel to within float64 and the residual measures that
	// (6.6e-06 at 0.004 from a letter of (a*g+b*g*x)^3*(A+B*log(e*(c+d*x)/(a+b*x)))^2, which the
	// complex-point certificate confirms).
	checked := 0
	for i := 0; i+1 < len(edges); i++ {
		evaluable, agreed, worst, worstX := 0, false, 0.0, 0.0
		for _, frac := range lpIntervalFractions {
			x := edges[i] + (edges[i+1]-edges[i])*frac
			if math.Abs(x) < 0.05 {
				// The printed pole terms (x - 0)^-k cancel to within float64 near x = 0 (a pole of the
				// partial fractions, not always of the integrand).
				continue
			}
			v, err := verifyByComplexADAtRealAxis(answer, expr, variable, env, []complex128{complex(x, 0)})
			if err != nil {
				return "real-axis check failed: " + err.Error()
			}
			if v.checked == 0 {
				continue
			}
			evaluable++
			if v.worst <= lpRealAxisTol {
				agreed = true
				break
			}
			if v.worst > worst {
				worst, worstX = v.worst, x
			}
		}
		if evaluable == 0 {
			continue
		}
		checked++
		if !agreed {
			lpDebug("real-axis residual %.3g at x=%v on every sample of (%v, %v)", worst, worstX, edges[i], edges[i+1])
			return "derivative disagrees on the real axis"
		}
	}
	if checked == 0 {
		return lpNoRealSample
	}
	return ""
}

// lpIsPole: the integrand grows at least like 1/|x - c| towards c (a factor of 100 per three decades).
func lpIsPole(iast ast.Expr, variable string, env map[string]complex128, c float64) bool {
	for _, sgn := range []float64{1, -1} {
		far, ok1 := lpRealValue(iast, variable, env, c+sgn*1e-6)
		near, ok2 := lpRealValue(iast, variable, env, c+sgn*1e-9)
		if !ok1 || !ok2 {
			return true // undefined at the point: not an integrable crossing we can test
		}
		if cmplx.Abs(near) > 100*cmplx.Abs(far) {
			return true
		}
	}
	return false
}

// lpJump is a real critical point at which the answer is discontinuous although the integrand is
// integrable there.
type lpJump struct {
	At   float64
	Size float64
}

// lpAnswerJumps lists, for one parameter set, the real critical points where the answer's value jumps
// across a point at which the integrand is not a pole (diagnosis only, see the file comment).
func lpAnswerJumps(expr, answer, variable string, env map[string]complex128) []lpJump {
	iast, e1 := parser.Parse(expr)
	aast, e2 := parser.Parse(answer)
	if len(e1) > 0 || len(e2) > 0 {
		return nil
	}
	var args []ast.Expr
	lpCollectArgs(aast, &args)
	lpCollectArgs(iast, &args)
	var out []lpJump
	for _, c := range lpCriticalPoints(args, variable, env) {
		if lpIsPole(iast, variable, env, c) {
			continue
		}
		l, okL := lpRealValue(aast, variable, env, c-1e-9)
		r, okR := lpRealValue(aast, variable, env, c+1e-9)
		if okL && okR && cmplx.Abs(r-l) > lpJumpTol*(1+cmplx.Abs(l)) {
			out = append(out, lpJump{At: c, Size: cmplx.Abs(r - l)})
		}
	}
	return out
}
