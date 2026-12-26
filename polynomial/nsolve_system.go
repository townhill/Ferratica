package polynomial

// Numeric solution of a system of n equations in n unknowns from a starting point, for the
// nsolve command with --vars.
//
// VALUES AND ARITHMETIC are those of nsolve.go: every equation is evaluated by the 256-bit
// evaluator of evalf, a point where some value is not real is outside the domain, and the
// iteration runs on float64 numbers. A value that is not zero at 256 bits is never taken for
// zero, also when it is below the range of float64.
//
// ITERATION. Newton's method, x -> x - J(x)^-1 F(x) with J the matrix of partial derivatives,
// symbolic where the differentiator and the evaluator have them and central differences
// otherwise. Each step is halved until the Euclidean norm of F decreases.
//
// WHAT IS ESTABLISHED. The point the iteration ends at is printed only when one of these was
// observed, and otherwise the problem is declined with the reason:
//
//   - every equation is exactly zero there;
//   - the Newton correction J^-1 F at the point is below nsolveSystemCorrection of its size, and
//     Newton's method contracts around it: one step from each of the 2n neighbours, one unknown
//     moved by nsolveProbeRelative of the size of the point, comes back to within
//     nsolveSystemContraction of that distance. At a root with an invertible Jacobian the error is
//     squared by a step, so this holds with a wide margin. Next to a pole the step leads away,
//     and at a minimum of |F| above zero or a root with a singular Jacobian it does not come back.
//
// The size of a point is its largest coordinate in absolute value, or 1 if that suffices where the
// first does not. This is numerical evidence for a root, not a proof, and it says nothing about
// other roots.

import (
	"errors"
	"fmt"
	"math"
	"sort"
	"strings"
)

const (
	nsolveSystemCorrection  = 1e-12
	nsolveSystemContraction = 1e-2
)

// NSolveSystemResult is one solution of a system.
type NSolveSystemResult struct {
	Variables []string
	Values    []float64 // parallel to Variables
	// Method is NSolveMethodNewton or NSolveMethodNewtonFD.
	Method     string
	Iterations int
	// Residual is the largest |lhs - rhs| of the equations at Values.
	Residual float64
}

type nsolveSystem struct {
	vars []string
	f    []numericRealFuncN
	df   [][]numericRealFuncN // df[i][j] = nil: no symbolic derivative
	// usedDifference reports that some derivative was taken by a difference.
	usedDifference bool
}

// numericRealFuncN evaluates a real function of several real variables.
type numericRealFuncN func(x []float64) (float64, error)

// numericRealFunctionN is numericRealFunction for several variables. The functions with the same shared evaluate what they have in
// common once at each point.
func numericRealFunctionN(expr string, vars []string, shared *sharedValues) (numericRealFuncN, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, err
	}
	if callsFloat64OnlyFunction(parsed) {
		lower := map[string]bool{}
		for _, v := range vars {
			if lower[strings.ToLower(v)] {
				return nil, fmt.Errorf("the evaluator of abs, sgn, floor and ceil does not distinguish %s from %s", v, strings.ToLower(v))
			}
			lower[strings.ToLower(v)] = true
		}
		return func(x []float64) (float64, error) {
			bindings := make(map[string]float64, len(vars))
			for j, v := range vars {
				bindings[strings.ToLower(v)] = x[j]
			}
			v, err := evalNumericExprFloat64(parsed, bindings)
			if err == nil && (math.IsNaN(v) || math.IsInf(v, 0)) {
				return 0, errors.New("the value is not finite")
			}
			return v, err
		}, nil
	}
	ev, err := NewAnswerEvaluator(expr, "")
	if err != nil {
		return nil, err
	}
	ev.shareValues(shared)
	return func(x []float64) (float64, error) {
		point := make(map[string]complex128, len(vars))
		for j, v := range vars {
			if math.IsNaN(x[j]) || math.IsInf(x[j], 0) {
				return 0, errors.New("the point is not finite")
			}
			point[v] = complex(x[j], 0)
		}
		v := ev.Eval(point)
		if v.Err != "" {
			return 0, errors.New(v.Err)
		}
		re, _ := v.Re.Float64()
		im, _ := v.Im.Float64()
		switch {
		case math.IsInf(re, 0) || math.IsNaN(re):
			return 0, errors.New("the value is not finite")
		case math.Abs(im) > 1e-13*math.Max(1, math.Abs(re)):
			return 0, errors.New("the value is not real")
		case re == 0 && v.Re.Sign() != 0:
			return math.Copysign(math.SmallestNonzeroFloat64, float64(v.Re.Sign())), nil
		}
		return re, nil
	}, nil
}

// NSolveSystemStrings solves equations ("lhs = rhs", or an expression taken as = 0) for vars by
// Newton's method from start, which gives every unknown a real value as an expression without
// symbols. An error that wraps ErrNumericInput is an input it cannot read.
func NSolveSystemStrings(equations, vars []string, start map[string]string) (*NSolveSystemResult, error) {
	isVar := map[string]bool{}
	for _, v := range vars {
		if isVar[v] {
			return nil, fmt.Errorf("%w: the unknown %s is named twice", ErrNumericInput, v)
		}
		isVar[v] = true
	}
	x := make([]float64, len(vars))
	for j, v := range vars {
		raw, ok := start[v]
		if !ok {
			return nil, fmt.Errorf("%w: the starting point has no value for %s", ErrNumericInput, v)
		}
		var err error
		if x[j], err = numericBoundValue("the starting value of "+v, raw); err != nil {
			return nil, err
		}
	}
	names := make([]string, 0, len(start))
	for name := range start {
		names = append(names, name)
	}
	sort.Strings(names)
	for _, name := range names {
		if !isVar[name] {
			return nil, fmt.Errorf("%w: the starting point names %s, which is not an unknown", ErrNumericInput, name)
		}
	}

	s := &nsolveSystem{vars: vars}
	occurs := map[string]bool{}
	texts := make([]string, len(equations))
	for i, eq := range equations {
		text, err := nsolveEquationText(eq)
		if err != nil {
			return nil, fmt.Errorf("%w: equation %d: %v", ErrNumericInput, i+1, err)
		}
		parsed, err := parseStandaloneExpr(text)
		if err != nil {
			return nil, fmt.Errorf("%w: equation %d: %v", ErrNumericInput, i+1, err)
		}
		symbols := map[string]bool{}
		collectSymbolNames(parsed, symbols)
		for _, name := range sortedSymbolNames(symbols) {
			switch {
			case isVar[name]:
				occurs[name] = true
			case name == "e" || name == "pi" || name == "i" || name == "I":
			default:
				return nil, fmt.Errorf("%w: equation %d: the symbol %s has no numeric value", ErrNumericInput, i+1, name)
			}
		}
		texts[i] = text
	}
	if len(equations) != len(vars) {
		return nil, fmt.Errorf("Newton's method needs as many equations as unknowns: there are %d and %d", len(equations), len(vars))
	}
	for _, v := range vars {
		if !occurs[v] {
			return nil, fmt.Errorf("no equation contains %s, so its value is not determined", v)
		}
	}
	shared := newSharedValues()
	for i, text := range texts {
		f, err := numericRealFunctionN(text, vars, shared)
		if err != nil {
			return nil, fmt.Errorf("equation %d: %v", i+1, err)
		}
		row := make([]numericRealFuncN, len(vars))
		for j, v := range vars {
			if d, err := DiffExprString(text, v); err == nil {
				if compiled, err := numericRealFunctionN(d, vars, shared); err == nil {
					row[j] = compiled
				}
			}
		}
		s.f, s.df = append(s.f, f), append(s.df, row)
	}
	return s.solve(x)
}

func (s *nsolveSystem) values(x []float64) ([]float64, error) {
	out := make([]float64, len(s.f))
	for i, f := range s.f {
		v, err := f(x)
		if err != nil {
			return nil, fmt.Errorf("equation %d has no value at %s: %v", i+1, s.pointText(x), err)
		}
		out[i] = v
	}
	return out, nil
}

func (s *nsolveSystem) jacobian(x []float64) ([][]float64, error) {
	J := make([][]float64, len(s.f))
	for i := range s.f {
		J[i] = make([]float64, len(x))
		for j := range x {
			if s.df[i][j] != nil {
				if v, err := s.df[i][j](x); err == nil {
					J[i][j] = v
					continue
				}
			}
			// Central difference, with the step of nsolveFromStart.
			s.usedDifference = true
			h := 6e-6 * math.Max(1, math.Abs(x[j]))
			right, err := s.f[i](movedCoordinate(x, j, h))
			if err != nil {
				return nil, err
			}
			left, err := s.f[i](movedCoordinate(x, j, -h))
			if err != nil {
				return nil, err
			}
			J[i][j] = (right - left) / (2 * h)
		}
	}
	return J, nil
}

func movedCoordinate(x []float64, j int, d float64) []float64 {
	p := append([]float64(nil), x...)
	p[j] += d
	return p
}

// step is the Newton correction J(x)^-1 F(x). Rows and columns are scaled to largest entry 1
// first, so that the test for a singular matrix does not depend on the units of an equation or
// an unknown.
func (s *nsolveSystem) step(x, fx []float64) ([]float64, error) {
	J, err := s.jacobian(x)
	if err != nil {
		return nil, fmt.Errorf("a partial derivative has no value there (%v)", err)
	}
	singular := errors.New("the matrix of partial derivatives is singular there")
	n := len(x)
	rhs, column := make([]float64, n), make([]float64, n)
	for i := range J {
		size := 0.0
		for _, v := range J[i] {
			size = math.Max(size, math.Abs(v))
		}
		if size == 0 {
			return nil, singular
		}
		for j := range J[i] {
			J[i][j] /= size
			column[j] = math.Max(column[j], math.Abs(J[i][j]))
		}
		rhs[i] = fx[i] / size
	}
	for j := range column {
		if column[j] == 0 {
			return nil, singular
		}
		for i := range J {
			J[i][j] /= column[j]
		}
	}
	d, err := solveLinearSystemFloat(J, rhs)
	if err != nil {
		return nil, singular
	}
	for j := range d {
		if d[j] /= column[j]; math.IsNaN(d[j]) || math.IsInf(d[j], 0) {
			return nil, singular
		}
	}
	return d, nil
}

func nsolveNorm(v []float64) float64 {
	norm := 0.0
	for _, x := range v {
		norm = math.Hypot(norm, x)
	}
	return norm
}

func nsolveLargest(v []float64) float64 {
	size := 0.0
	for _, x := range v {
		size = math.Max(size, math.Abs(x))
	}
	return size
}

func (s *nsolveSystem) pointText(x []float64) string {
	parts := make([]string, len(x))
	for j, v := range x {
		parts[j] = s.vars[j] + " = " + nsolveNumber(v)
	}
	return strings.Join(parts, ", ")
}

func (s *nsolveSystem) solve(start []float64) (*NSolveSystemResult, error) {
	x := start
	fx, err := s.values(x)
	if err != nil {
		return nil, err
	}
	iterations, stopped := 0, ""
	for nsolveLargest(fx) != 0 {
		if iterations >= nsolveNewtonMaxIterations {
			return nil, fmt.Errorf("Newton's method from %s did not converge in %d iterations: it is at %s, where the largest residual is %s",
				s.pointText(start), iterations, s.pointText(x), nsolveNumber(nsolveLargest(fx)))
		}
		d, err := s.step(x, fx)
		if err != nil {
			stopped = err.Error()
			break
		}
		moved := false
		for k := 0; k < nsolveNewtonMaxHalvings && !moved; k++ {
			next, same := make([]float64, len(x)), true
			for j := range x {
				next[j] = x[j] - math.Ldexp(d[j], -k)
				same = same && next[j] == x[j]
			}
			if same {
				break
			}
			if fn, err := s.values(next); err == nil && nsolveNorm(fn) < nsolveNorm(fx) {
				x, fx, moved = next, fn, true
			}
		}
		if !moved {
			break // no smaller |F| along the step: this is where the iteration ends
		}
		iterations++
	}
	res := &NSolveSystemResult{Variables: s.vars, Values: x, Iterations: iterations, Residual: nsolveLargest(fx), Method: NSolveMethodNewton}
	if res.Residual != 0 {
		size := nsolveLargest(x)
		if !(size > 0 && s.contracts(x, fx, size)) && !(size < 1 && s.contracts(x, fx, 1)) {
			reason := fmt.Sprintf("Newton's method from %s stopped at %s, where the largest residual is %s",
				s.pointText(start), s.pointText(x), nsolveNumber(res.Residual))
			if stopped != "" {
				reason += "; " + stopped
			}
			return nil, errors.New(reason + ": no real solution was established from this starting point")
		}
	}
	if s.usedDifference {
		res.Method = NSolveMethodNewtonFD
	}
	for j := range x {
		if x[j] == 0 {
			x[j] = 0 // not -0
		}
	}
	return res, nil
}

// contracts is the second test of the file header at the point x, F(x) = fx, for the given size.
func (s *nsolveSystem) contracts(x, fx []float64, size float64) bool {
	d, err := s.step(x, fx)
	if err != nil || nsolveLargest(d) > nsolveSystemCorrection*size {
		return false
	}
	h := nsolveProbeRelative * size
	for j := range x {
		probes := 0
		for _, side := range []float64{-h, h} {
			p := movedCoordinate(x, j, side)
			fp, err := s.values(p)
			if err != nil {
				continue // outside the domain
			}
			dp, err := s.step(p, fp)
			if err != nil {
				return false
			}
			for k := range p {
				if math.Abs(p[k]-dp[k]-x[k]) > nsolveSystemContraction*h {
					return false
				}
			}
			probes++
		}
		if probes == 0 {
			return false
		}
	}
	return true
}
