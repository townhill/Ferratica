// Package curvefit finds the parameters with which a model comes closest to given points, by least squares,
// for the CLI's fit command.
//
// THE PROBLEM. The model f(x; theta) is an expression in the variables x and the parameters theta. Wanted are
// the parameters for which S(theta) = sum w_i (y_i - f(x_i; theta))^2 is smallest.
//
// MODELS THAT ARE LINEAR IN THEIR PARAMETERS (linear.go) have one minimum, found by orthogonalization of the
// matrix of the derivatives, or in rational numbers (exact.go).
//
// OTHER MODELS (nonlinear.go) are solved by the Levenberg-Marquardt method from starting values that the
// caller gives or that the package looks for (start.go, scales.go). The derivatives by the parameters are
// symbolic, and compiled once with internal/f64eval, as the model is.
//
// WHAT IS ANSWERED. A point is returned only when it was checked to be a minimum: the gradient vanishes there
// to within its rounding error, and the matrix of second derivatives of S is positive definite. Any other
// outcome is a Declined, with the reason and the place where the search ended. That the minimum is the
// lowest of all is not claimed: other minima that the search met are in Result.Alternatives.
//
// CERTAIN DIGITS. The error of each parameter is estimated from a running error analysis of the model and
// its derivatives at the solution (f64eval.EvalWithError), carried through the solution of the equations.
// Result.Text has the digits that this leaves. They are the digits of the least-squares solution for these
// points, which has nothing to do with the standard errors: those say how far the noise in the points moves
// the solution.
package curvefit

import (
	"errors"
	"fmt"
	"math"
	"slices"
	"strconv"
	"strings"

	"ferratica/internal/f64eval"
	"ferratica/polynomial"
)

// Problem is a model and the points it is fitted to.
type Problem struct {
	Model      string
	Vars       []string
	Parameters []string
	// Points holds for each point the values of Vars, in that order, and then the value to come close to.
	Points [][]float64
	// Decimals are Points as decimal numbers, for Exact; the shortest decimals of the float64 numbers when nil.
	Decimals [][]string
	// Weights has one number, not negative, for each point; nil for equal weights. WeightDecimals is as Decimals.
	Weights        []float64
	WeightDecimals []string
	// Start gives starting values for some or all of the parameters of a model that is not linear in them.
	Start map[string]float64
	// Exact asks for the solution of a linear model in rational numbers.
	Exact bool
	// Elsewhere evaluates the functions that have no float64 kernel.
	Elsewhere f64eval.Elsewhere
}

// Result is a fit. Lists by parameter are in the order of Problem.Parameters.
type Result struct {
	Text   string // the model with the parameters put in, to the digits that are certain
	Values []float64
	// ExactValues and ExactSum are those of Problem.Exact, as fractions.
	ExactValues []string
	ExactSum    string

	SumOfSquares float64
	RSquared     *float64 // nil when all values are equal
	// DegreesOfFreedom is the number of points with a weight above 0 less the number of parameters. Covariance
	// and StandardErrors are nil when it is 0: then nothing is left to estimate the noise from.
	DegreesOfFreedom int
	Covariance       [][]float64
	StandardErrors   []float64

	Linear       bool
	Method       string
	Iterations   int       // 0 for a linear model
	Start        []float64 // nil for a linear model
	Alternatives []Alternative
}

// Alternative is a minimum with clearly different parameters whose sum of squares is as small as that of
// the result (to one part in a million), or smaller.
type Alternative struct {
	Values       []float64
	SumOfSquares float64
	Better       bool
}

// InputError is a problem that cannot be read: a symbol without a meaning, a point of the wrong length.
type InputError struct{ msg string }

func (e *InputError) Error() string { return e.msg }

func inputError(format string, a ...any) error { return &InputError{fmt.Sprintf(format, a...)} }

// Declined is a problem without an answer. Start, End and Iterations describe a search that did not
// settle; they are nil and 0 for any other reason.
type Declined struct {
	Reason     string
	Start, End []float64
	Iterations int
}

func (e *Declined) Error() string { return e.Reason }

func declined(format string, a ...any) *Declined { return &Declined{Reason: fmt.Sprintf(format, a...)} }

// Fit solves the problem. The error is an *InputError or a *Declined.
func Fit(problem *Problem) (*Result, error) {
	m, err := newModel(problem)
	if err != nil {
		return nil, err
	}
	switch {
	case m.linear && problem.Exact:
		return m.fitExact()
	case m.linear:
		return m.fitLinear()
	case problem.Exact:
		return nil, declined("only a model that is linear in its parameters is solved in rational numbers, and this one is not linear in %s", nameList(m.nonlinearNames()))
	}
	return m.fitNonlinear()
}

// model is a compiled Problem.
type model struct {
	*Problem
	f *f64eval.Program
	// df are the derivatives by the parameters; nil for one that has no symbolic derivative, which is then
	// taken by differences. dfText are their texts.
	df     []*f64eval.Program
	dfText []string
	// contains[j][k] says that the derivative by parameter j contains parameter k.
	contains [][]bool
	linear   bool
	slow     bool // calls functions of several arguments

	x [][]float64 // the variables at each point of positive weight
	y []float64
	w []float64 // the weight of each
	// row is sqrt(w) times a power of 2 that brings the values of y to the size of 1, so that no square
	// overflows. unit is the factor from the sum of the squares of the scaled residuals to S.
	row  []float64
	unit float64
	kept []int // the position of each point in Points

	args []float64
}

func newModel(problem *Problem) (*model, error) {
	m := &model{Problem: problem}
	if err := m.checkNames(); err != nil {
		return nil, err
	}
	if err := m.readPoints(); err != nil {
		return nil, err
	}
	names := append(append([]string(nil), m.Vars...), m.Parameters...)
	m.args = make([]float64, len(names))
	var err error
	m.f, err = f64eval.CompileStringWith(m.Model, names, m.Elsewhere)
	var syntax *f64eval.SyntaxError
	var unbound *f64eval.UnboundError
	switch {
	case errors.As(err, &syntax):
		return nil, inputError("cannot read the model: %v", err)
	case errors.As(err, &unbound):
		return nil, inputError("the symbol %s is neither a variable (%s) nor a parameter (%s)", unbound.Name,
			strings.Join(m.Vars, ", "), strings.Join(m.Parameters, ", "))
	case err != nil:
		return nil, declined("%v", err)
	}
	m.differentiate(names)
	return m, nil
}

func (m *model) checkNames() error {
	if len(m.Parameters) == 0 {
		return inputError("no parameters to find")
	}
	seen := map[string]string{}
	for _, list := range []struct {
		names []string
		role  string
	}{{m.Vars, "variable"}, {m.Parameters, "parameter"}} {
		for _, name := range list.names {
			if _, constant := polynomial.IsBuiltinConstantName(name); constant || !polynomial.IsIdentifierString(name) {
				return inputError("%q cannot name a %s", name, list.role)
			}
			switch before := seen[name]; before {
			case "":
				seen[name] = list.role
			case list.role:
				return inputError("the %s %s is listed twice", list.role, name)
			default:
				return inputError("%s is both a variable and a parameter", name)
			}
		}
	}
	for name := range m.Start {
		if seen[name] != "parameter" {
			return inputError("the starting value of %s: there is no such parameter", name)
		}
	}
	return nil
}

func (m *model) readPoints() error {
	if len(m.Points) == 0 {
		return inputError("there are no points")
	}
	if m.Weights != nil && len(m.Weights) != len(m.Points) {
		return inputError("there are %d weights for %d points", len(m.Weights), len(m.Points))
	}
	for i, p := range m.Points {
		if len(p) != len(m.Vars)+1 {
			return inputError("point %d has %d numbers, not the %d of the variables (%s) and the value", i, len(p), len(m.Vars)+1, strings.Join(m.Vars, ", "))
		}
		w := 1.0
		if m.Weights != nil {
			w = m.Weights[i]
		}
		if !(w >= 0) || math.IsInf(w, 0) {
			return inputError("the weight of point %d is %v, not a number from 0 on", i, w)
		}
		if w == 0 {
			continue
		}
		m.x = append(m.x, p[:len(m.Vars)])
		m.y = append(m.y, p[len(m.Vars)])
		m.w = append(m.w, w)
		m.kept = append(m.kept, i)
	}
	if len(m.y) == 0 {
		return inputError("every weight is 0")
	}
	size, heaviest := 0.0, slices.Max(m.w)
	for _, y := range m.y {
		size = math.Max(size, math.Abs(y))
	}
	scale := 1.0
	if size > 0 {
		_, exponent := math.Frexp(size)
		scale = math.Ldexp(1, -exponent)
	}
	m.row = make([]float64, len(m.y))
	for i, w := range m.w {
		m.row[i] = math.Sqrt(w/heaviest) * scale
	}
	m.unit = heaviest / scale / scale
	return nil
}

// differentiate fills df, contains and linear. The model is linear in its parameters when no derivative by
// one contains one.
func (m *model) differentiate(names []string) {
	p := len(m.Parameters)
	m.df, m.dfText = make([]*f64eval.Program, p), make([]string, p)
	m.contains = make([][]bool, p)
	m.linear = true
	for j, name := range m.Parameters {
		m.contains[j] = make([]bool, p)
		if d, err := polynomial.DiffPartialString(m.Model, []string{name}); err == nil {
			if prog, err := f64eval.CompileStringWith(d.Text, names, m.Elsewhere); err == nil {
				m.df[j], m.dfText[j] = prog, d.Text
			}
		}
		if m.df[j] == nil {
			for k := range m.contains[j] {
				m.contains[j][k] = true // not known
			}
			m.linear = false
			continue
		}
		m.contains[j] = m.parametersIn(m.dfText[j])
		if slices.Contains(m.contains[j], true) && m.looksConstant(m.df[j]) {
			// The parameters may cancel: that of (a + b)^2 - a^2 - b^2 by a is 2*(a + b) - 2*a.
			if text, err := polynomial.SimplifyExactString(m.dfText[j]); err == nil {
				if in := m.parametersIn(text); !slices.Contains(in, true) {
					if prog, err := f64eval.CompileStringWith(text, names, m.Elsewhere); err == nil {
						m.df[j], m.dfText[j], m.contains[j] = prog, text, in
					}
				}
			}
		}
		m.linear = m.linear && !slices.Contains(m.contains[j], true)
	}
	m.slow = m.f.CallsOfSeveralArguments() > 0
}

// parametersIn says which parameters the text contains.
func (m *model) parametersIn(text string) []bool {
	in := make([]bool, len(m.Parameters))
	symbols, _, err := polynomial.ExprSymbolsString(text)
	for k, name := range m.Parameters {
		in[k] = err != nil || slices.Contains(symbols, name)
	}
	return in
}

// looksConstant evaluates a derivative for a few values of the parameters, to save the simplification of
// one that does depend on them.
func (m *model) looksConstant(prog *f64eval.Program) bool {
	theta := make([]float64, len(m.Parameters))
	for i := range min(3, len(m.y)) {
		first := math.NaN()
		for trial := range 3 {
			for k := range theta {
				theta[k] = 0.75 + math.Mod(0.618*float64((k+1)*(trial+1)), 1)
			}
			v := prog.Eval(m.at(i, theta))
			if trial == 0 {
				first = v
			} else if math.Abs(v-first) > 1e-6*(math.Abs(v)+math.Abs(first)) {
				return false
			}
		}
	}
	return true
}

// nonlinearNames are the parameters that some derivative contains.
func (m *model) nonlinearNames() []string {
	var out []string
	for k, name := range m.Parameters {
		if slices.ContainsFunc(m.contains, func(in []bool) bool { return in[k] }) {
			out = append(out, name)
		}
	}
	return out
}

// at is the list of arguments of the programs for point i. The next call overwrites it.
func (m *model) at(i int, theta []float64) []float64 {
	copy(m.args[copy(m.args, m.x[i]):], theta)
	return m.args
}

// residuals puts row_i (y_i - f(x_i)) into r. It gives the first point where the model has no finite value,
// or -1.
func (m *model) residuals(theta, r []float64) (bad int) {
	for i := range m.y {
		v := m.row[i] * (m.y[i] - m.f.Eval(m.at(i, theta)))
		if math.IsNaN(v) || math.IsInf(v, 0) {
			return i
		}
		r[i] = v
	}
	return -1
}

// jacobian puts row_i df(x_i)/dtheta_j into jac[j][i].
func (m *model) jacobian(theta []float64, jac [][]float64) (bad int) {
	for j, prog := range m.df {
		for i := range m.y {
			v := math.NaN()
			if prog != nil {
				v = prog.Eval(m.at(i, theta))
			}
			if math.IsNaN(v) || math.IsInf(v, 0) {
				v, _ = m.difference(i, j, theta)
			}
			v *= m.row[i]
			if math.IsNaN(v) || math.IsInf(v, 0) {
				return i
			}
			jac[j][i] = v
		}
	}
	return -1
}

// difference is the derivative by parameter j at point i by differences of the model, with an estimate of its
// error. It is used where the symbolic derivative has no value although the model has one, as that of x^b,
// x^b*log(x), at x = 0.
func (m *model) difference(i, j int, theta []float64) (value, bound float64) {
	h := 0x1p-12 * math.Abs(theta[j])
	if h == 0 {
		h = 0x1p-12
	}
	shifted := append([]float64(nil), theta...)
	f := func(steps float64) float64 {
		shifted[j] = theta[j] + steps*h
		return m.f.Eval(m.at(i, shifted))
	}
	near, far := (f(1)-f(-1))/(2*h), (f(2)-f(-2))/(4*h)
	value = near + (near-far)/3
	return value, math.Abs(value-near) + 8*roundoff*math.Abs(f(0))/h
}

func (m *model) describe(point int) string {
	parts := make([]string, len(m.Vars))
	for k, name := range m.Vars {
		parts[k] = name + " = " + shortNumber(m.x[point][k])
	}
	if len(parts) == 0 {
		return fmt.Sprintf("point %d", m.kept[point])
	}
	return strings.Join(parts, ", ")
}

func (m *model) describeParameters(theta []float64) string {
	parts := make([]string, len(theta))
	for j, v := range theta {
		parts[j] = m.Parameters[j] + " = " + shortNumber(v)
	}
	return strings.Join(parts, ", ")
}

func shortNumber(v float64) string { return strconv.FormatFloat(v, 'g', 6, 64) }

// nameList is "a", "a and b" or "a, b and c".
func nameList(names []string) string {
	if len(names) < 2 {
		return strings.Join(names, "")
	}
	return strings.Join(names[:len(names)-1], ", ") + " and " + names[len(names)-1]
}
