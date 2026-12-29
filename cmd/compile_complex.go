package cmd

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math"
	"math/cmplx"
	"os"
	"runtime"
	"runtime/debug"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"ferratica/internal/f64eval"
	"ferratica/polynomial"
)

// compile --complex: the values of an expression at complex points (internal/f64eval/complex.go).

// compileComplexHelp is the part of the help of compile about --complex.
const compileComplexHelp = `COMPLEX VALUES. With --complex the variables and the values are complex numbers, and the expression may
contain i:
  ferratica compile "(z-1)/(z^2+z+1)" --complex --vars z --points points.json --output json
  points.json: [[[1, 2]], [[0.5, 0]], [3]]
A coordinate is [re, im] or a number, so that these are three points of one variable. Each value is
[re, im], with 17 significant digits, or null where there is no finite value. The functions are those
above, zeta(s), and re, im, arg and conj.
The values are those of evalf in double precision: principal branches, and on a branch cut evalf's
value, however the expression comes to that point. There is no negative zero: a part that is 0 is on
the axis. Where the rounding of float64 leaves open on which side of a cut, of a step or of a
comparison an argument is, or whether a divisor is 0, evalf evaluates the whole expression at that
point, which takes about 0.1 to 1 milliseconds. Nothing is simplified: sqrt(z^2) is not z.
re(z), im(z), arg(z) and conj(z), also written conjugate(z), are the parts of a complex number: arg(z) is in
(-pi, pi], and arg(0) has no value.
floor(z) and ceil(z) are those of the real part: floor(1.9+5*i) is 1. max, min, sign, heaviside, round, trunc,
frac, mod and the comparisons < and <= have no value where an argument is not real.
Elementary functions take 0.04 to 0.25 microseconds a call. gamma, factorial, loggamma, zeta(s), erf, erfc,
erfi, and besselj(n,z) and besseli(n,z) for an integer n take 0.2 to 5, and agree with evalf to a relative
error below 1e-12, except next to their zeros. Every other special function is evaluated by evalf at each
point, on all processors: 0.1 to 1 milliseconds a call for most, and up to 30 for polylog(s,z) with a
non-integer s and for Hypergeometric2F1.`

// complexDigits are the digits asked of evalf for a float64 value.
const complexDigits = 17

// complexElsewhere is the f64eval.ComplexElsewhere of compile --complex: the value that evalf gives at the
// float64 values of the symbols, taken as exact numbers. Its parts are rounded to float64, and are 0 only where
// evalf's are exactly 0.
func complexElsewhere(text string, names []string) (func([]complex128) complex128, error) {
	variable := "x"
	if len(names) > 0 {
		variable = names[len(names)-1]
	}
	lower := strings.ToLower(strings.TrimSpace(text))
	appell := len(names) == 6 && strings.HasPrefix(lower, "appellf1(")
	if appell {
		// AppellF1(a, b1, b2, d, x, y) has a value for d = a + 1 only, which rounded numbers a and d need not have.
		text = strings.Replace(text, ","+names[3]+",", ",("+names[0]+"+1),", 1)
	}
	digits, err := polynomial.NewDigitsEvaluator(text, variable)
	if err != nil {
		return nil, err
	}
	point := make(map[string]polynomial.Coordinate, len(names))
	value := func(values []complex128) complex128 {
		if appell && cmplx.Abs(values[3]-values[0]-1) > 0x1p-50*(1+cmplx.Abs(values[0])) {
			return f64eval.NoComplexValue()
		}
		for i, name := range names {
			if point[name], err = polynomial.FloatCoordinate(values[i]); err != nil {
				return f64eval.NoComplexValue()
			}
		}
		v := digits.Eval(point, complexDigits)
		if v.Kind != polynomial.ValueFound {
			return f64eval.NoComplexValue()
		}
		re, errRe := strconv.ParseFloat(v.Re, 64)
		im, errIm := strconv.ParseFloat(v.Im, 64)
		if v.Im == "" {
			im, errIm = 0, nil
		}
		if errRe != nil || errIm != nil {
			return f64eval.TooLarge()
		}
		return complex(re, im)
	}
	if len(names) == 0 || !strings.HasPrefix(lower, "elliptic") {
		return value, nil
	}
	// The elliptic integrals: the 256-bit evaluator behind evalf has their values to float64 in a thousandth
	// of the time (TestCompileComplexEllipticShortcut). A part that is small beside the other is left to the digits.
	quick, err := polynomial.NewAnswerEvaluator(text, variable)
	if err != nil {
		return value, nil
	}
	at := make(map[string]complex128, len(names))
	return func(values []complex128) complex128 {
		for i, name := range names {
			at[name] = values[i]
		}
		v := quick.Eval(at)
		if v.Err != "" || v.Re == nil || v.Im == nil {
			return value(values)
		}
		re, _ := v.Re.Float64()
		im, _ := v.Im.Float64()
		if small := math.Min(math.Abs(re), math.Abs(im)); !(small > 1e-6*math.Max(math.Abs(re), math.Abs(im))) {
			return value(values)
		}
		return complex(re, im)
	}, nil
}

// complexCompiled is an expression with the needs of its calculated lists, as compiledNeeds are for the real
// numbers.
type complexCompiled struct {
	value           *f64eval.ComplexProgram
	finite, nonzero []*f64eval.ComplexProgram
}

func compileComplex(expr string, vars []string, calculated []*polynomial.ListCalculation) (c complexCompiled, err error) {
	if c.value, err = f64eval.CompileComplexString(expr, vars, complexElsewhere); err != nil {
		return c, err
	}
	for _, list := range calculated {
		for _, part := range list.Needs {
			program, err := f64eval.CompileComplexString(part, vars, complexElsewhere)
			if err != nil {
				return c, err
			}
			c.finite = append(c.finite, program)
		}
		for _, condition := range list.Conditions {
			program, err := f64eval.CompileComplexString(conditionSide(condition), vars, complexElsewhere)
			if err != nil {
				return c, fmt.Errorf("the lists need %s: %w", condition, err)
			}
			c.nonzero = append(c.nonzero, program)
		}
	}
	return c, nil
}

func (c complexCompiled) fork() complexCompiled {
	all := func(programs []*f64eval.ComplexProgram) []*f64eval.ComplexProgram {
		out := make([]*f64eval.ComplexProgram, len(programs))
		for i, p := range programs {
			out[i] = p.Fork()
		}
		return out
	}
	return complexCompiled{value: c.value.Fork(), finite: all(c.finite), nonzero: all(c.nonzero)}
}

func finiteComplex(z complex128) bool { return z-z == 0 }

func (c complexCompiled) at(point []complex128) complex128 {
	for _, p := range c.finite {
		if !finiteComplex(p.Eval(point)) {
			return f64eval.NoComplexValue()
		}
	}
	for _, p := range c.nonzero {
		if v := p.Eval(point); !finiteComplex(v) || v == 0 {
			return f64eval.NoComplexValue()
		}
	}
	return c.value.Eval(point)
}

// complexChunk is how many points a worker takes at a time: few enough to share out calls of milliseconds.
const complexChunk = 32

// values are the values at the points, worked out by all processors. A value depends on its point only.
func (c complexCompiled) values(points [][]complex128) []complex128 {
	out := make([]complex128, len(points))
	var next atomic.Int64
	work := func(c complexCompiled) {
		for {
			from := int(next.Add(complexChunk)) - complexChunk
			if from >= len(points) {
				return
			}
			for i := from; i < min(from+complexChunk, len(points)); i++ {
				out[i] = c.at(points[i])
			}
		}
	}
	workers := min(runtime.GOMAXPROCS(0), (len(points)+complexChunk-1)/complexChunk)
	var wait sync.WaitGroup
	for range workers - 1 {
		wait.Add(1)
		fork := c.fork()
		go func() {
			defer wait.Done()
			work(fork)
		}()
	}
	work(c)
	wait.Wait()
	return out
}

// complexCompileOp is compile --complex.
func complexCompileOp(expr, pointsPath, varsFlag string, vars []string, out *algebraJSON) error {
	points, err := readComplexPoints(pointsPath, len(vars))
	if err != nil {
		return errAlgebraInput{err}
	}
	started := time.Now()
	compiled, err := compileComplex(expr, vars, out.listsCalculated)
	compileSeconds := time.Since(started).Seconds()
	if err != nil {
		return compileError(err, expr, varsFlag)
	}
	if os.Getenv("GOGC") == "" {
		// The evaluator of evalf allocates much and keeps little: on 16 processors the default collects so often
		// that the workers wait for each other.
		defer debug.SetGCPercent(debug.SetGCPercent(400))
	}
	started = time.Now()
	values := compiled.values(points)
	evalSeconds := time.Since(started).Seconds()

	list := make([]json.RawMessage, len(values))
	var result bytes.Buffer
	result.WriteByte('[')
	for i, v := range values {
		text := []byte("null")
		if finiteComplex(v) {
			text = make([]byte, 0, 56)
			text = strconv.AppendFloat(append(text, '['), real(v), 'g', 17, 64)
			text = strconv.AppendFloat(append(text, ", "...), imag(v), 'g', 17, 64)
			text = append(text, ']')
		}
		list[i] = text
		if i > 0 {
			result.WriteString(", ")
		}
		result.Write(text)
	}
	result.WriteByte(']')
	if len(list) > 0 {
		out.Values = list
	}
	out.Result = result.String()
	out.CompileSeconds, out.EvalSeconds = &compileSeconds, &evalSeconds
	return nil
}

// complexCoordinate is a coordinate of a point: a number, or [re, im].
type complexCoordinate struct {
	z     complex128
	given bool
}

func (c *complexCoordinate) UnmarshalJSON(data []byte) error {
	if len(data) > 0 && data[0] == '[' {
		var parts []*float64
		if err := json.Unmarshal(data, &parts); err != nil {
			return err
		}
		if len(parts) != 2 || parts[0] == nil || parts[1] == nil {
			return fmt.Errorf("%s is not a pair [re, im] of numbers", data)
		}
		c.z, c.given = complex(*parts[0], *parts[1]), true
		return nil
	}
	if string(data) == "null" {
		return nil
	}
	var x float64
	if err := json.Unmarshal(data, &x); err != nil {
		return err
	}
	c.z, c.given = complex(x, 0), true
	return nil
}

// readComplexPoints reads the --points of compile --complex: a JSON list of points, each a list of nvars
// coordinates.
func readComplexPoints(path string, nvars int) ([][]complex128, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("--points: %w", err)
	}
	var raw [][]complexCoordinate
	if err := json.Unmarshal(data, &raw); err != nil {
		return nil, fmt.Errorf("--points: %s is not a JSON list of points, each a list of coordinates that are numbers or pairs [re, im]: %w", path, err)
	}
	points := make([][]complex128, len(raw))
	for i, p := range raw {
		if len(p) != nvars {
			hint := ""
			if nvars == 1 && len(p) == 2 {
				hint = "; one complex coordinate is written [[re, im]]"
			}
			return nil, fmt.Errorf("--points: point %d has %d coordinates, but --vars names %d variables%s", i, len(p), nvars, hint)
		}
		points[i] = make([]complex128, nvars)
		for j, c := range p {
			if !c.given {
				return nil, fmt.Errorf("--points: point %d, coordinate %d is null, not a number", i, j)
			}
			points[i][j] = c.z
		}
	}
	return points, nil
}
