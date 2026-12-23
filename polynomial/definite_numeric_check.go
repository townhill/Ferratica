package polynomial

import (
	"math"
	"math/big"
	"math/cmplx"
	"strings"

	"ferratica/ast"
)

// Numerical checks of an improper or parametric integral (definite_improper.go). They can only
// reject an answer. At a few points of every piece the derivative of the antiderivative is compared
// with the integrand, and the value with a double-exponential quadrature; symbols get sample values
// that satisfy the conditions of the answer. A quadrature that does not converge (an integrand that
// oscillates to infinity, say) concludes nothing.

// dfNumericDual is the value of e and its derivative in the integration variable at a real point, on
// principal branches with a cut read from above.
func dfNumericDual(e ast.Expr, variable string, point map[string]float64) (cdual, bool) {
	env := map[string]complex128{cdRealAxisKey: 0}
	for name, x := range point {
		env[name] = complex(x, 0)
	}
	e, ok := dfSettlePieces(e, variable, point)
	if !ok {
		return cdual{}, false
	}
	out, err := cdEval(e, variable, env)
	if err != nil || dfNotFinite(out.v) || dfNotFinite(out.d) {
		return cdual{}, false
	}
	return out, true
}

// dfSettlePieces replaces abs(u), sign(u) and floor(u), which the evaluator does not have, by what
// they are near the point: u or -u, 1 or -1, an integer.
func dfSettlePieces(e ast.Expr, variable string, point map[string]float64) (ast.Expr, bool) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		u, ok := dfSettlePieces(n.Expr, variable, point)
		if u == n.Expr {
			return e, ok
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: u}, ok
	case *ast.BinaryExpr:
		l, okL := dfSettlePieces(n.Left, variable, point)
		r, okR := dfSettlePieces(n.Right, variable, point)
		if l == n.Left && r == n.Right {
			return e, okL && okR
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}, okL && okR
	case *ast.CallExpr:
		if n.Callee == nil {
			return e, true
		}
		args := make([]ast.Expr, len(n.Args))
		same := true
		for i, a := range n.Args {
			u, ok := dfSettlePieces(a, variable, point)
			if !ok {
				return e, false
			}
			args[i], same = u, same && u == a
		}
		name := dfCallNames[strings.ToLower(n.Callee.Name)]
		if len(args) != 1 || name != "abs" && name != "sign" && name != "floor" {
			if same {
				return e, true
			}
			return ast.NewCall(n.Callee.Name, args...), true
		}
		z, ok := dfNumericDual(args[0], variable, point)
		if !ok || math.Abs(imag(z.v)) > 1e-12*(1+math.Abs(real(z.v))) {
			return e, false
		}
		x := real(z.v)
		switch {
		case name == "floor":
			return ast.NewNumberLiteral(new(big.Rat).SetInt64(int64(math.Floor(x)))), math.Abs(x) < 1e15
		case name == "sign" && x != 0:
			return ast.NewNumberLiteral(new(big.Rat).SetInt64(int64(math.Copysign(1, x)))), true
		case name == "sign":
			return e, false
		case x < 0:
			return negateExpr(args[0]), true
		}
		return args[0], true
	}
	return e, true
}

func dfNotFinite(z complex128) bool { return cmplx.IsNaN(z) || cmplx.IsInf(z) }

func dfNumeric(e ast.Expr, point map[string]float64) (complex128, bool) {
	out, ok := dfNumericDual(e, dfVariableName, point)
	return out.v, ok
}

var dfSampleValues = []float64{0.7, 1.3, 2.2, -0.6, -1.4, 3.1, 0.25, -2.6, 5.3, 0.06, 1.05, -0.12, 12.5, -11, 0.45, 40}

// dfSampleIntegers are the values of a symbol that is an integer; as many as dfSampleValues.
var dfSampleIntegers = []float64{1, 2, 3, -1, -2, 4, 5, -3, 7, 0, 6, -4, 12, -11, 9, 40}

// samplePoints returns up to n points that satisfy the facts about the symbols.
func (v *dfEnv) samplePoints(names []string, n int) []map[string]float64 {
	facts := v.withoutVariable(v.facts.list)
	all := map[string]bool{}
	for _, name := range names {
		all[name] = true
	}
	for _, f := range facts {
		f.u.symbols(all)
	}
	names = dfSortedNames(all)
	if len(names) == 0 {
		return []map[string]float64{{}}
	}
	var out []map[string]float64
	exprs := make([]ast.Expr, len(facts))
	for i, f := range facts {
		exprs[i] = v.sumAST(f.u)
	}
	state := uint32(1)
	tries := 600
	if len(names) == 1 {
		tries = len(dfSampleValues)
	}
	for i := 0; i < tries && len(out) < n; i++ {
		point := map[string]float64{}
		for j, name := range names {
			k := i
			if len(names) > 1 {
				state = state*1664525 + 1013904223
				k = int(state>>16) + 7*j
			}
			point[name] = dfSampleValues[k%len(dfSampleValues)]
			if v.integerNames[name] {
				point[name] = dfSampleIntegers[k%len(dfSampleIntegers)]
			}
		}
		good := true
		for j, f := range facts {
			z, ok := dfNumeric(exprs[j], point)
			if !ok || math.Abs(imag(z)) > 1e-9 {
				good = false
				break
			}
			sign := 0
			if math.Abs(real(z)) > 1e-9 {
				sign = int(math.Copysign(1, real(z)))
			}
			if f.signs&(1<<(sign+1)) == 0 {
				good = false
				break
			}
		}
		if good {
			out = append(out, point)
		}
	}
	return out
}

// check aborts when a numerical test refutes the answer, when no sample of the symbols satisfies its
// conditions, and when neither the engine nor a test here confirms the antiderivative.
func (w *dfWalk) check(a *dfAnswer, r dfRange) {
	v := w.v
	samples := v.samplePoints(w.p.names, 4)
	if len(samples) == 0 {
		v.fail("no values of the symbols that satisfy the conditions were found")
	}
	proved := true
	for _, p := range a.pieces {
		equal := false
		v.probe(func() { equal = v.refresh(v.sub(v.derivative(p.F, dfVariableName), p.f)).isZero() })
		proved = proved && equal
	}
	confirmed := true
	for _, point := range samples {
		for _, p := range a.pieces {
			agree, refuted := w.primitiveAgrees(p, point)
			if refuted {
				v.fail("the antiderivative does not differentiate back to the integrand everywhere between the bounds")
			}
			confirmed = confirmed && agree
		}
		if a.value != nil && w.quadratureRefutes(a, point) {
			v.fail("the value disagrees with a numerical quadrature of the integrand, so it is not reported")
		}
	}
	if !proved && !confirmed && !w.verified {
		v.fail("the antiderivative could not be verified")
	}
}

// bounds are the numeric ends of a range at a point.
func (v *dfEnv) bounds(r dfRange, point map[string]float64) (lo, hi float64, ok bool) {
	lo, hi = math.Inf(-1), math.Inf(1)
	for i, s := range []*dfForm{r.lo, r.hi} {
		if s == nil {
			continue
		}
		z, good := dfNumeric(v.sumAST(s), point)
		if !good || math.Abs(imag(z)) > 1e-9*(1+math.Abs(real(z))) {
			return 0, 0, false
		}
		if i == 0 {
			lo = real(z)
		} else {
			hi = real(z)
		}
	}
	return lo, hi, true
}

// primitiveAgrees compares F' with f at points inside a piece. agree says that every point had a
// value and none disagreed.
func (w *dfWalk) primitiveAgrees(p dfPiece, point map[string]float64) (agree, refuted bool) {
	v := w.v
	lo, hi, ok := v.bounds(p.r, point)
	if !ok || lo == hi {
		return false, false
	}
	// The derivative is compared with the integrand as it was given, and with its form on the piece.
	f, F, written := v.sumAST(p.f), v.sumAST(p.F), w.p.fExpr
	at, atWritten := map[string]float64{}, map[string]float64{}
	for name, x := range point {
		at[name], atWritten[name] = x, x
	}
	compared, wrong := 0, 0
	shares := []float64{0.37, 0.61, 0.83}
	for _, t := range shares {
		x := 0.0
		switch {
		case math.IsInf(lo, 0) && math.IsInf(hi, 0):
			x = 4 * (t - 0.5)
		case math.IsInf(lo, 0):
			x = hi - 2*t
		case math.IsInf(hi, 0):
			x = lo + 2*t
		default:
			x = lo + t*(hi-lo)
		}
		at[dfVariableName], atWritten[w.p.variable] = x, x
		got, ok := dfNumericDual(F, dfVariableName, at)
		if !ok {
			continue
		}
		known, differs := false, false
		for _, want := range []func() (cdual, bool){
			func() (cdual, bool) { return dfNumericDual(f, dfVariableName, at) },
			func() (cdual, bool) { return dfNumericDual(written, w.p.variable, atWritten) },
		} {
			if z, ok := want(); ok {
				known = true
				differs = differs || cmplx.Abs(got.d-z.v) > 1e-5*(1+cmplx.Abs(z.v))+1e-10*cmplx.Abs(got.v)
			}
		}
		if known {
			compared++
		}
		if differs {
			wrong++
		}
	}
	return compared == len(shares) && wrong == 0, wrong > 0
}

// quadratureRefutes compares the value with a quadrature of the integrand over the pieces.
func (w *dfWalk) quadratureRefutes(a *dfAnswer, point map[string]float64) bool {
	v := w.v
	value, ok := dfNumeric(v.sumAST(a.value), point)
	if !ok {
		return false
	}
	at := map[string]float64{}
	for name, x := range point {
		at[name] = x
	}
	var total complex128
	errorEstimate := 0.0
	for _, p := range a.pieces {
		lo, hi, ok := v.bounds(p.r, point)
		if !ok {
			return false
		}
		if lo == hi {
			continue
		}
		weight := complex(float64(w.sign), 0)
		if lo > hi {
			lo, hi, weight = hi, lo, -weight
		}
		// The integrand as it was given, or, when the evaluator lacks a function of it, as it reads on
		// the piece.
		written, form := w.p.fExpr, v.sumAST(p.f)
		integrand := func(x float64) (complex128, bool) {
			at[w.p.variable] = x
			out, ok := dfNumericDual(written, w.p.variable, at)
			delete(at, w.p.variable)
			if !ok {
				at[dfVariableName] = x
				out, ok = dfNumericDual(form, dfVariableName, at)
				delete(at, dfVariableName)
			}
			return out.v, ok
		}
		part, estimate, ok := dfDoubleExponential(integrand, lo, hi)
		if !ok {
			return false
		}
		total += part * weight
		errorEstimate += estimate
	}
	return cmplx.Abs(total-value) > 1e-6*(1+cmplx.Abs(total))+100*errorEstimate
}

// dfDoubleExponential integrates g over (lo, hi) by the double-exponential rules of Takahasi and
// Mori: x = lo + (hi - lo)/(1 + exp(-pi*sinh(u))) on a finite interval and x = lo + exp(pi/2*sinh(u))
// on a half-line, summed with a step that is halved until two sums agree. The estimate is the last
// change plus a multiple of the first term that was left out on each side. ok is false when the sums
// do not settle.
func dfDoubleExponential(g func(float64) (complex128, bool), lo, hi float64) (value complex128, estimate float64, ok bool) {
	if math.IsInf(lo, -1) && math.IsInf(hi, 1) {
		left, e1, ok1 := dfDoubleExponential(g, lo, 0)
		right, e2, ok2 := dfDoubleExponential(g, 0, hi)
		return left + right, e1 + e2, ok1 && ok2
	}
	node := func(u float64) (x, weight float64, inside bool) {
		q := math.Pi / 2 * math.Sinh(u)
		switch {
		case math.IsInf(hi, 1):
			d := math.Exp(q)
			return lo + d, math.Pi / 2 * math.Cosh(u) * d, lo+d > lo && !math.IsInf(d, 0)
		case math.IsInf(lo, -1):
			d := math.Exp(q)
			return hi - d, math.Pi / 2 * math.Cosh(u) * d, hi-d < hi && !math.IsInf(d, 0)
		}
		s := 1 / (1 + math.Exp(2*math.Abs(q))) // the share of the way from the nearer end
		weight = (hi - lo) * math.Pi * math.Cosh(u) * s * (1 - s)
		if u < 0 {
			x = lo + (hi-lo)*s
		} else {
			x = hi - (hi-lo)*s
		}
		return x, weight, x > lo && x < hi
	}
	previous := complex(math.NaN(), 0)
	for level := 1; level <= 7; level++ {
		h := math.Ldexp(1, -level)
		var sum complex128
		tail := 0.0
		x, weight, _ := node(0)
		z, good := g(x)
		if !good {
			return 0, 0, false
		}
		sum = z * complex(weight, 0)
		for _, side := range []float64{-1, 1} {
			small, last := 0, 0.0
			for k := 1; float64(k)*h < 7; k++ {
				x, weight, inside := node(side * float64(k) * h)
				if !inside {
					tail += last
					break
				}
				z, good := g(x)
				if !good {
					tail += last
					break
				}
				term := z * complex(weight, 0)
				sum += term
				last = cmplx.Abs(term)
				if last <= 1e-18*cmplx.Abs(sum) {
					if small++; small == 4 {
						break
					}
				} else {
					small = 0
				}
			}
		}
		sum *= complex(h, 0)
		if dfNotFinite(sum) {
			return 0, 0, false
		}
		change := cmplx.Abs(sum - previous)
		if change <= 1e-9*(1+cmplx.Abs(sum)) {
			return sum, change + 20*tail, true
		}
		if level == 7 && change <= 1e-5*(1+cmplx.Abs(sum)) {
			return sum, change + 20*tail, true
		}
		previous = sum
	}
	return 0, 0, false
}
