package cmd

import (
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"strconv"
	"strings"
	"time"

	"ferratica/internal/curvefit"
	"ferratica/internal/f64eval"

	"github.com/spf13/cobra"
)

// The fit subcommand: the parameters of a model by least squares. The solver is internal/curvefit; this file
// reads the flags and the data files and writes the result.

// fitJSON holds the fields of fit in algebraJSON. method, iterations and converged are those of nsolve.
type fitJSON struct {
	SumOfSquares *float64 `json:"sum_of_squares,omitempty"`
	// SumOfSquaresExact is the same as a fraction, with --exact.
	SumOfSquaresExact string `json:"sum_of_squares_exact,omitempty"`
	// RSquared is absent when all values are equal.
	RSquared         *float64 `json:"r_squared,omitempty"`
	DegreesOfFreedom *int     `json:"degrees_of_freedom,omitempty"`
	// Covariance has a row and a column for each entry of "parameters", in that order. It is absent, as
	// the standard errors are, when there are no degrees of freedom left.
	Covariance [][]float64 `json:"covariance,omitempty"`
	Linear     *bool       `json:"linear,omitempty"`
	// Start holds the starting values that led to the result, given or found; absent for a linear model.
	Start *fitValues `json:"start,omitempty"`
	// EndedAt is where a search ended that did not settle (status "unsupported").
	EndedAt *fitValues `json:"ended_at,omitempty"`
	// Alternatives are clearly different parameters that fit equally well or better.
	Alternatives []fitAlternativeJSON `json:"alternatives,omitempty"`
	// Note says in words what Alternatives holds.
	Note string `json:"note,omitempty"`
}

type fitParameterJSON struct {
	Name          string   `json:"name"`
	Value         float64  `json:"value"`
	StandardError *float64 `json:"standard_error,omitempty"`
	// Exact is the value as a fraction, with --exact.
	Exact string `json:"exact,omitempty"`
}

type fitAlternativeJSON struct {
	Parameters   *fitValues `json:"parameters"`
	SumOfSquares float64    `json:"sum_of_squares"`
	// Better is true for a smaller sum of squares than that of the result, and false for an equal one.
	Better bool `json:"better"`
}

// fitValues is an object with a number for each parameter, in the order of --parameters.
type fitValues struct {
	names  []string
	values []float64
}

func newFitValues(names []string, values []float64) *fitValues {
	if values == nil {
		return nil
	}
	return &fitValues{names, values}
}

func (v *fitValues) MarshalJSON() ([]byte, error) {
	var b strings.Builder
	for i, name := range v.names {
		key, err := json.Marshal(name)
		if err != nil {
			return nil, err
		}
		value, err := json.Marshal(v.values[i])
		if err != nil {
			return nil, err
		}
		b.WriteString("," + string(key) + ":" + string(value))
	}
	return []byte("{" + strings.TrimPrefix(b.String(), ",") + "}"), nil
}

const fitLongHelp = `Finds the parameters for which the sum of the squares of value - model over the points is smallest:
  ferratica fit "a*exp(-k*x)" --vars x --parameters a,k --data points.json --start a=2,k=1
  points.json: [[0, 3.02], [0.5, 2.09], [1, 1.52], [1.5, 1.04]]
--data names a JSON file with a list of points, each a list of numbers: the values of --vars, in that order,
and then the value that the model should come close to. Every symbol of the model has to be in --vars or in
--parameters. The functions are those of compile. --weights names a JSON file with a list of numbers from 0
on, one for each point, that multiply its square; a point of weight 0 is left out.

"result" is the model with the parameters put in, each to the digits that are certain: those that the
rounding of the numbers leaves (this has nothing to do with the standard errors). "parameters" lists for each
its name, the full float64 value and its standard error. "sum_of_squares", "degrees_of_freedom" (points less
parameters) and "covariance", in the order of "parameters", describe the fit, and "r_squared" is 1 less the
sum of squares over that around the mean of the values, absent when these are all equal. The variance of the
values is estimated as sum_of_squares/degrees_of_freedom, and "weights" are taken as relative ones. Without
degrees of freedom there are no standard errors and no covariance.

Models that are linear in their parameters ("linear" is true), such as a + b*x + c*sin(x): the solution is
found by orthogonalization ("method" is "qr"). Where rounding errors hide what the points determine it is
calculated in rational numbers instead ("exact"). --exact always does so, with the numbers of the files taken
as the decimals they are written as, and answers with fractions, in "result", in "exact" beside each value and
in "sum_of_squares_exact". What multiplies the parameters must then be rational at every point.

Other models ("method" is "levenberg-marquardt"): the Levenberg-Marquardt method with the symbolic derivatives.
--start gives starting values, for all parameters or for some. Without it they are looked for: parameters that
enter linearly are solved for, and the others take trial values of the size that the spacing and the
range of the points give them. Frequencies are tried up to half a period between neighbouring points. "start"
says which values led to the result. A result is a point where the sum is smallest near by: the gradient is 0
to within the rounding errors and the matrix of second derivatives is positive definite. It is not proved
to be the smallest of all. "alternatives" lists clearly different parameters, at most four, that were found
to fit equally well (to one part in a million) or, with "better" true, better than those reached from
--start; "note" says so in words.

Declined with status "unsupported" and the reason: points that do not determine the parameters, such as
a*x + b*x or fewer points than parameters (the reason names them); a search that does not settle, for which
"converged" is false and "ended_at" says where it ended; a model without a real value at some point; and with
--exact a model that is not linear.`

func init() {
	c := newAlgebraCommand("fit [model] --vars x --parameters a,b --data FILE", "Fit the parameters of a model to points by least squares",
		fitLongHelp, 1, 1, fitOp)
	c.Flags().String("vars", "", "The variables, in the order of the numbers of a point: x,y")
	c.Flags().String("parameters", "", "The parameters to find: a,k")
	c.Flags().String("data", "", "JSON file: a list of points, each the values of --vars and then the value to fit")
	c.Flags().String("weights", "", "JSON file: a list with one number for each point")
	c.Flags().String("start", "", "Starting values of parameters: a=2,k=1 (default: looked for)")
	c.Flags().Bool("exact", false, "Solve a model that is linear in its parameters in rational numbers")
	c.Flags().Duration("time-limit", 20*time.Second, "Stop after this time with status unsupported (0: no limit)")
}

func fitOp(cmd *cobra.Command, args []string, out *algebraJSON) error {
	if err := needExpr(args[0]); err != nil {
		return err
	}
	problem := &curvefit.Problem{Model: args[0], Elsewhere: compileElsewhere}
	flag := func(name string) string { text, _ := cmd.Flags().GetString(name); return strings.TrimSpace(text) }
	problem.Vars, problem.Parameters = splitVarsFlag(flag("vars")), splitVarsFlag(flag("parameters"))
	problem.Exact, _ = cmd.Flags().GetBool("exact")
	if len(problem.Parameters) == 0 {
		return badInput("--parameters is required: the parameters to find, such as a,k")
	}
	if flag("data") == "" {
		return badInput("--data is required: a JSON file with a list of points, such as [[0, 3.02], [0.5, 2.09]]")
	}
	var err error
	if problem.Points, problem.Decimals, err = readFitPoints(flag("data"), problem.Vars); err != nil {
		return errAlgebraInput{err}
	}
	if path := flag("weights"); path != "" {
		if problem.Weights, problem.WeightDecimals, err = readFitWeights(path); err != nil {
			return errAlgebraInput{err}
		}
	}
	if cmd.Flags().Changed("start") {
		if problem.Start, err = fitStart(flag("start")); err != nil {
			return err
		}
	}

	limit, _ := cmd.Flags().GetDuration("time-limit")
	res, err := withinTimeLimit(limit, func() (*curvefit.Result, error) { return curvefit.Fit(problem) }) // defint.go
	if err != nil {
		var input *curvefit.InputError
		if errors.As(err, &input) {
			return errAlgebraInput{err}
		}
		var declined *curvefit.Declined
		if errors.As(err, &declined) && declined.End != nil {
			converged := false
			out.numericJSON = &numericJSON{Iterations: &declined.Iterations, Converged: &converged}
			out.fitJSON = &fitJSON{Start: newFitValues(problem.Parameters, declined.Start), EndedAt: newFitValues(problem.Parameters, declined.End)}
		}
		return err
	}
	reportFit(problem, res, out)
	return nil
}

func reportFit(problem *curvefit.Problem, res *curvefit.Result, out *algebraJSON) {
	converged := true
	out.numericJSON = &numericJSON{Converged: &converged}
	if !res.Linear {
		out.Iterations = &res.Iterations
	}
	out.Method = res.Method
	out.fitJSON = &fitJSON{
		SumOfSquares: &res.SumOfSquares, RSquared: res.RSquared, DegreesOfFreedom: &res.DegreesOfFreedom,
		Covariance: res.Covariance, Linear: &res.Linear, Start: newFitValues(problem.Parameters, res.Start),
	}
	if problem.Exact {
		out.SumOfSquaresExact = res.ExactSum
	}
	parameters := make([]fitParameterJSON, len(res.Values))
	lines := []string{res.Text}
	for j, name := range problem.Parameters {
		parameters[j] = fitParameterJSON{Name: name, Value: res.Values[j]}
		line := name + " = " + float64Text(res.Values[j])
		if problem.Exact {
			parameters[j].Exact = res.ExactValues[j]
			line = name + " = " + res.ExactValues[j]
		}
		if res.StandardErrors != nil {
			parameters[j].StandardError = &res.StandardErrors[j]
			line += " (standard error " + strconv.FormatFloat(res.StandardErrors[j], 'g', 3, 64) + ")"
		}
		lines = append(lines, line)
	}
	out.Parameters = parameters
	for _, a := range res.Alternatives {
		out.Alternatives = append(out.Alternatives, fitAlternativeJSON{newFitValues(problem.Parameters, a.Values), a.SumOfSquares, a.Better})
	}
	if out.Note = fitNote(problem.Parameters, res); out.Note != "" {
		lines = append(lines, "Note: "+out.Note)
	}
	out.Result, out.Text = res.Text, strings.Join(lines, "\n")
}

// fitNote says what the first of the alternatives is, and how many there are.
func fitNote(names []string, res *curvefit.Result) string {
	if len(res.Alternatives) == 0 {
		return ""
	}
	first := res.Alternatives[0]
	parts := make([]string, len(names))
	for j, name := range names {
		parts[j] = name + " = " + strconv.FormatFloat(first.Values[j], 'g', 6, 64)
	}
	note := "another start leads to an equally good fit, "
	if first.Better {
		note = fmt.Sprintf("another start leads to a better fit, with the sum of squares %s instead of %s, ",
			strconv.FormatFloat(first.SumOfSquares, 'g', 6, 64), strconv.FormatFloat(res.SumOfSquares, 'g', 6, 64))
	}
	note += strings.Join(parts, ", ")
	if n := len(res.Alternatives); n > 1 {
		note += fmt.Sprintf(" (the first of %d alternatives)", n)
	}
	return note
}

// fitStart reads --start: an expression with a real value for each parameter that it names.
func fitStart(raw string) (map[string]float64, error) {
	texts, err := namedStartValues(raw, "values of parameters") // nsolve_cli.go
	if err != nil {
		return nil, err
	}
	start := make(map[string]float64, len(texts))
	for name, text := range texts {
		prog, err := f64eval.CompileStringWith(text, nil, compileElsewhere)
		if err != nil {
			return nil, badInput("--start: %s: %v", name, err)
		}
		v := prog.Eval(nil)
		if v-v != 0 {
			return nil, badInput("--start: %s has no finite real value", name)
		}
		start[name] = v
	}
	return start, nil
}

// readFitPoints reads the --data of fit: the numbers as float64, and as the decimals they are written as.
func readFitPoints(path string, vars []string) (points [][]float64, decimals [][]string, err error) {
	var numbers [][]*float64
	var texts [][]json.Number
	if err := readNumberFile("--data", path, "a JSON list of lists of numbers", &numbers, &texts); err != nil {
		return nil, nil, err
	}
	points, decimals = make([][]float64, len(numbers)), make([][]string, len(numbers))
	for i, p := range numbers {
		if len(p) != len(vars)+1 {
			return nil, nil, fmt.Errorf("--data: point %d has %d numbers, but --vars names %d variables, so a point has %d: their values and the value to fit", i, len(p), len(vars), len(vars)+1)
		}
		points[i], decimals[i] = make([]float64, len(p)), make([]string, len(p))
		for j, v := range p {
			if v == nil {
				return nil, nil, fmt.Errorf("--data: point %d, number %d is null, not a number", i, j)
			}
			points[i][j], decimals[i][j] = *v, texts[i][j].String()
		}
	}
	return points, decimals, nil
}

func readFitWeights(path string) (weights []float64, decimals []string, err error) {
	var numbers []*float64
	var texts []json.Number
	if err := readNumberFile("--weights", path, "a JSON list of numbers", &numbers, &texts); err != nil {
		return nil, nil, err
	}
	weights, decimals = make([]float64, len(numbers)), make([]string, len(numbers))
	for i, v := range numbers {
		if v == nil {
			return nil, nil, fmt.Errorf("--weights: number %d is null, not a number", i)
		}
		weights[i], decimals[i] = *v, texts[i].String()
	}
	return weights, decimals, nil
}

// readNumberFile reads a JSON file twice, into float64 numbers and into their texts.
func readNumberFile(flag, path, what string, numbers, texts any) error {
	data, err := os.ReadFile(path)
	if err != nil {
		return fmt.Errorf("%s: %w", flag, err)
	}
	if err = json.Unmarshal(data, numbers); err == nil {
		err = json.Unmarshal(data, texts)
	}
	if err != nil {
		return fmt.Errorf("%s: %s is not %s: %w", flag, path, what, err)
	}
	return nil
}
