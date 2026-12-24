package curvefit

import (
	"errors"
	"math"
	"math/big"
	"math/rand"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"testing"

	"ferratica/internal/f64eval"
	"ferratica/polynomial"
)

// sampled are n points with x evenly from lo to hi, and noise from a generator with a fixed seed.
func sampled(seed int64, n int, lo, hi, noise float64, f func(x float64) float64) [][]float64 {
	rng := rand.New(rand.NewSource(seed))
	points := make([][]float64, n)
	for i := range points {
		x := lo + (hi-lo)*float64(i)/float64(n-1)
		points[i] = []float64{x, f(x) + noise*rng.NormFloat64()}
	}
	return points
}

func fitted(t *testing.T, p *Problem) *Result {
	t.Helper()
	res, err := Fit(p)
	if err != nil {
		t.Fatalf("%s: %v", p.Model, err)
	}
	return res
}

func inX(model, parameters string, points [][]float64) *Problem {
	return &Problem{Model: model, Vars: []string{"x"}, Parameters: strings.Split(parameters, ","), Points: points}
}

func near(got, want, tolerance float64) bool { return math.Abs(got-want) <= tolerance }

// TestModelsWithoutStart: the models of the request, without starting values. Each parameter must be within
// five standard errors of the one the points were made with, and the sum of squares not above that of those.
func TestModelsWithoutStart(t *testing.T) {
	wave := func(x float64) float64 { return 2.5 * math.Sin(1.7*x+0.6) }
	for _, tc := range []struct {
		model, parameters string
		points            [][]float64
		want              []float64
	}{
		{"a*sin(w*x+p)", "a,w,p", sampled(1, 60, 0, 10, 0.1, wave), []float64{2.5, 1.7, 0.6}},
		{"a*sin(w*x+p)+c", "a,w,p,c", sampled(2, 60, 0, 10, 0.1, func(x float64) float64 { return wave(x) + 4 }), []float64{2.5, 1.7, 0.6, 4}},
		{"L/(1+exp(-k*(x-m)))", "L,k,m", sampled(3, 60, 0, 20, 0.5, func(x float64) float64 { return 50 / (1 + math.Exp(-0.8*(x-9))) }), []float64{50, 0.8, 9}},
		{"a*exp(-k*x)+b*exp(-c*x)", "a,k,b,c", sampled(4, 40, 0, 10, 0.02, func(x float64) float64 { return 3*math.Exp(-0.7*x) + 5*math.Exp(-3*x) }), []float64{3, 0.7, 5, 3}},
		{"a*x/(b+x)", "a,b", sampled(5, 12, 0.5, 60, 2, func(x float64) float64 { return 212 * x / (8 + x) }), []float64{212, 8}},
		{"a*exp(-k*x)", "a,k", sampled(6, 2000, 0, 4, 0.03, func(x float64) float64 { return 3 * math.Exp(-0.7*x) }), []float64{3, 0.7}},
		{"a*exp(-(x-m)^2/(2*s^2))", "a,m,s", sampled(7, 60, 0, 10, 0.05, func(x float64) float64 { return 4 * math.Exp(-(x-6)*(x-6)*2) }), []float64{4, 6, 0.5}},
		{"a*x^b", "a,b", sampled(8, 21, 0, 10, 0.05, func(x float64) float64 { return 1.5 * math.Pow(x, 0.7) }), []float64{1.5, 0.7}}, // x = 0 has no log(x)
		{"a+b*x+d*abs(x-c)", "a,b,c,d", sampled(9, 40, 0, 9.9, 0.05, func(x float64) float64 { return 6 + 0.7*x - 1.2*math.Abs(x-4.3) }), []float64{6, 0.7, 4.3, -1.2}},
	} {
		p := inX(tc.model, tc.parameters, tc.points)
		res := fitted(t, p)
		if res.Linear || res.Method != "levenberg-marquardt" || len(res.Start) != len(tc.want) || res.Iterations < 1 {
			t.Errorf("%s: linear %v, method %s, start %v, %d iterations", tc.model, res.Linear, res.Method, res.Start, res.Iterations)
		}
		values, errs := slices.Clone(res.Values), slices.Clone(res.StandardErrors)
		if strings.Contains(tc.model, "exp(-c*x)") && values[1] > values[3] { // the two terms exchanged
			values, errs = []float64{values[2], values[3], values[0], values[1]}, []float64{errs[2], errs[3], errs[0], errs[1]}
		}
		for j, want := range tc.want {
			if !near(values[j], want, 5*errs[j]) {
				t.Errorf("%s: %s = %v (standard error %v), made with %v", tc.model, p.Parameters[j], values[j], errs[j], want)
			}
		}
		m, err := newModel(p)
		if err != nil {
			t.Fatal(err)
		}
		r := make([]float64, len(m.y))
		m.residuals(tc.want, r)
		if made := dot(r, r) * m.unit; res.SumOfSquares > made*(1+1e-12) {
			t.Errorf("%s: the sum of squares %v is above that of the true parameters, %v", tc.model, res.SumOfSquares, made)
		}
	}
}

// TestRandomProblems: over models, sizes and positions, the search is never worse than the parameters
// that the points were made with.
func TestRandomProblems(t *testing.T) {
	between := func(r *rand.Rand, a, b float64) float64 { return a * math.Pow(b/a, r.Float64()) }
	for k, tc := range []struct {
		model, parameters string
		// made gives parameters for points over a range of length size from low on.
		made func(r *rand.Rand, low, size float64) []float64
	}{
		{"a*cos(w*x+p)+c", "a,w,p,c", func(r *rand.Rand, low, size float64) []float64 {
			return []float64{between(r, 0.1, 100), between(r, 4, 100) / size, 6 * r.Float64(), 5}
		}},
		{"a*exp(-d*x)*sin(w*x+p)", "a,d,w,p", func(r *rand.Rand, low, size float64) []float64 {
			return []float64{2 * math.Exp(low/size), 1 / size, between(r, 6, 80) / size, 6 * r.Float64()}
		}},
		{"b+(L-b)/(1+exp(-(x-m)/q))", "b,L,m,q", func(r *rand.Rand, low, size float64) []float64 {
			return []float64{1, 7, low + (0.25+0.5*r.Float64())*size, size / between(r, 8, 40)}
		}},
		{"a*exp(-(x-m)^2/(2*s^2))+c", "a,m,s,c", func(r *rand.Rand, low, size float64) []float64 {
			return []float64{3, low + (0.1+0.8*r.Float64())*size, between(r, 0.03, 0.2) * size, 1}
		}},
		{"a/(1+((x-m)/g)^2)", "a,m,g", func(r *rand.Rand, low, size float64) []float64 {
			return []float64{3, low + (0.1+0.8*r.Float64())*size, between(r, 0.03, 0.3) * size}
		}},
		{"a*atan(k*(x-m))+c", "a,k,m,c", func(r *rand.Rand, low, size float64) []float64 {
			return []float64{2, between(r, 8, 40) / size, low + (0.3+0.4*r.Float64())*size, 1}
		}},
		{"sqrt(a^2+(x-m)^2)*b", "a,m,b", func(r *rand.Rand, low, size float64) []float64 {
			return []float64{0.2 * size, low + (0.3+0.4*r.Float64())*size, 2}
		}},
	} {
		for seed := range 4 {
			r := rand.New(rand.NewSource(int64(100*k + seed)))
			size := between(r, 0.01, 1000)
			low := (3*r.Float64() - 1) * size
			p := inX(tc.model, tc.parameters, sampled(1, 50, low, low+size, 0, func(float64) float64 { return 1 }))
			m, err := newModel(p)
			if err != nil {
				t.Fatal(err)
			}
			made := tc.made(r, low, size)
			noise := between(r, 1e-4, 5e-2) * math.Abs(made[0])
			want := 0.0
			for i := range p.Points {
				e := noise * r.NormFloat64()
				p.Points[i][1] = m.f.Eval(m.at(i, made)) + e
				want += e * e
			}
			if res := fitted(t, p); res.SumOfSquares > want*(1+1e-9) {
				t.Errorf("%s made with %v: %s with the sum of squares %v, above %v", tc.model, made, res.Text, res.SumOfSquares, want)
			}
		}
	}
}

// book418 are the points of example 4.18 of the book.
var book418 = [][]float64{{1, 1.14479}, {2, 1.5767}, {3, 2.68572}, {4, 2.5199}, {5, 3.58019}, {6, 3.84176}, {7, 4.09957},
	{8, 5.09166}, {9, 5.98085}, {10, 6.49449}, {11, 6.12113}}

func TestBookPolynomials(t *testing.T) {
	for _, tc := range []struct {
		model, parameters string
		want              []float64 // to the six digits that the book prints
	}{
		{"a+b*x+c*x^2", "a,b,c", []float64{0.508266, 0.608688, -0.00519281}},
		{"a+b*x+c*x^2+d*x^3+f*x^4", "a,b,c,d,f", []float64{-0.54133, 2.02744, -0.532282, 0.0709201, -0.00310985}},
	} {
		res := fitted(t, inX(tc.model, tc.parameters, book418))
		if !res.Linear || res.Method != "qr" || res.Start != nil {
			t.Errorf("%s: linear %v, method %s, start %v", tc.model, res.Linear, res.Method, res.Start)
		}
		for j, want := range tc.want {
			if strconv.FormatFloat(res.Values[j], 'g', 6, 64) != strconv.FormatFloat(want, 'g', 6, 64) {
				t.Errorf("%s: parameter %d is %v, in the book %v", tc.model, j, res.Values[j], want)
			}
		}
	}
	if got, want := fitted(t, inX("a+b*x+c*x^2", "a,b,c", book418)).Text, "0.508266060606"; !strings.HasPrefix(got, want) || !strings.Contains(got, "*x - 0.0051928088") {
		t.Errorf("result %s, want %s... + ...*x - 0.0051928088...*x^2", got, want)
	}
}

var decimalNumber = regexp.MustCompile(`\d+(\.\d+)?(\*10\^-?\d+)?`)

// checkDigits fails when a number is not within one unit of its last place of the exact value (whose sign is
// not looked at, because the text has it in an operator).
func checkDigits(t *testing.T, what, text string, exact float64) {
	t.Helper()
	mantissa, power, _ := strings.Cut(text, "*10^")
	v, err := strconv.ParseFloat(mantissa, 64)
	if err != nil {
		t.Fatalf("%s: %q is not a number", what, text)
	}
	_, decimals, _ := strings.Cut(mantissa, ".")
	exponent, _ := strconv.Atoi(power)
	scale := math.Pow(10, float64(exponent))
	// Two roundings to float64 enter the comparison itself.
	if unit := scale * math.Pow(10, -float64(len(decimals))); math.Abs(v*scale-math.Abs(exact)) > 1.01*unit+4*roundoff*math.Abs(exact) {
		t.Errorf("%s: the result has %s, the solution is %.17g", what, text, exact)
	}
}

// TestCertainDigitsOfLinearModels compares the digits of the result with the solution in rational numbers,
// from a harmless polynomial to powers of years, whose normal equations are beyond float64.
func TestCertainDigitsOfLinearModels(t *testing.T) {
	years := func(from, step, n int) [][]float64 {
		rng := rand.New(rand.NewSource(7))
		var points [][]float64
		for i := range n {
			points = append(points, []float64{float64(from + i*step), math.Round(100*(50+3*float64(i)+2*rng.NormFloat64())) / 100})
		}
		return points
	}
	for _, tc := range []struct {
		name          string
		points        [][]float64
		degree, least int // least is how many digits the result has at least
	}{
		{"book", book418, 4, 9},
		{"years 73 to 91", years(73, 2, 10), 4, 7},
		{"years 1973 to 1991", years(1973, 1, 19), 2, 7},
		{"years 1973 to 1991, degree 6", years(1973, 1, 19), 6, 15}, // hidden by rounding, solved exactly
	} {
		model, names := "c0", []string{"c0"}
		for k := 1; k <= tc.degree; k++ {
			names = append(names, "c"+strconv.Itoa(k))
			model += "+c" + strconv.Itoa(k) + "*x^" + strconv.Itoa(k)
		}
		p := inX(model, strings.Join(names, ","), tc.points)
		res := fitted(t, p)
		p.Exact = true
		exact := fitted(t, p)
		if exact.Method != "exact" || exact.ExactSum == "" {
			t.Errorf("%s: method %s", tc.name, exact.Method)
		}
		texts := decimalNumber.FindAllString(regexp.MustCompile(`x\^\d+`).ReplaceAllString(res.Text, "x"), -1)
		if len(texts) != len(names) {
			t.Fatalf("%s: %d numbers in %s", tc.name, len(texts), res.Text)
		}
		for j, text := range texts {
			fraction, _ := new(big.Rat).SetString(exact.ExactValues[j])
			want, _ := fraction.Float64()
			checkDigits(t, tc.name, text, want)
			mantissa, _, _ := strings.Cut(text, "*")
			if digits := len(strings.TrimLeft(strings.ReplaceAll(mantissa, ".", ""), "0")); digits < tc.least {
				t.Errorf("%s: only %d digits in %s", tc.name, digits, text)
			}
			if !near(res.StandardErrors[j], exact.StandardErrors[j], 1e-5*exact.StandardErrors[j]) {
				t.Errorf("%s: standard error %v, exactly %v", tc.name, res.StandardErrors[j], exact.StandardErrors[j])
			}
		}
	}
}

// TestCertainDigitsOfOtherModels evaluates the gradient at the solution in the 256-bit arithmetic of evalf. One
// Newton step from there gives the error of the solution.
func TestCertainDigitsOfOtherModels(t *testing.T) {
	for _, tc := range []struct {
		model, parameters string
		points            [][]float64
	}{
		{"a*exp(-k*x)", "a,k", sampled(1, 20, 0, 4, 0.05, func(x float64) float64 { return 3 * math.Exp(-0.7*x) })},
		{"a*sin(w*x+p)+c", "a,w,p,c", sampled(2, 30, 0, 10, 0.3, func(x float64) float64 { return 4 + 2.5*math.Sin(1.7*x+0.6) })},
		{"a*exp(-k*x)+b*exp(-c*x)", "a,k,b,c", sampled(4, 30, 0, 10, 0.02, func(x float64) float64 { return 3*math.Exp(-0.7*x) + 5*math.Exp(-3*x) })},
		{"a*exp(b*x)", "a,b", sampled(5, 20, 1970, 1990, 2, func(x float64) float64 { return 200 * math.Exp(0.05*(x-1970)) })},
	} {
		p := inX(tc.model, tc.parameters, tc.points)
		res := fitted(t, p)
		m, err := newModel(p)
		if err != nil {
			t.Fatal(err)
		}
		low, failure := m.settle(res.Values, m.secondDerivatives())
		if failure != nil {
			t.Fatal(failure)
		}
		scale := m.row[0]
		g := make([]float64, len(p.Parameters)) // D^-1 J^T r
		for j, d := range m.dfText {
			ev, err := polynomial.NewAnswerEvaluator("(yy-("+tc.model+"))*("+d+")", "x")
			if err != nil {
				t.Fatal(err)
			}
			sum := new(big.Float).SetPrec(256)
			at := map[string]complex128{}
			for k, name := range p.Parameters {
				at[name] = complex(low.theta[k], 0)
			}
			for _, point := range p.Points {
				at["x"], at["yy"] = complex(point[0], 0), complex(point[1], 0)
				v := ev.Eval(at)
				if v.Err != "" {
					t.Fatal(v.Err)
				}
				sum.Add(sum, v.Re)
			}
			g[j], _ = sum.Float64()
			g[j] *= scale * scale / low.f.scale[j]
		}
		inv := inverseTriangular(low.f.r)
		natural := make([]float64, len(g)) // B^-1 R^-T g
		for k := range g {
			for j := range g {
				for l := range g {
					natural[k] += low.curvature[k][j] * inv[l][j] * g[l]
				}
			}
		}
		text := fitted(t, inX(tc.model, tc.parameters, tc.points)).Text
		numbers := decimalNumber.FindAllString(text, -1)
		// In the order of the model as it is written; the shape a*f(k*x + ...) keeps that of the parameters.
		if len(numbers) != len(g) {
			t.Fatalf("%s: %d numbers in %s", tc.model, len(numbers), text)
		}
		for j := range g {
			change := dot(inv[j], natural) / low.f.scale[j]
			checkDigits(t, tc.model+": "+p.Parameters[j], numbers[j], low.theta[j]+change)
			if math.Abs(change) > 1e-9*math.Abs(low.theta[j]) {
				t.Errorf("%s: %s = %v is off by %v", tc.model, p.Parameters[j], low.theta[j], change)
			}
		}
	}
}

// TestStandardErrors compares the standard errors with the spread of 200 fits to points with fresh noise. The
// spread of 200 values is known to 1/sqrt(400) = 5 percent, so that 20 percent is four times its error.
func TestStandardErrors(t *testing.T) {
	const fits = 200
	for _, tc := range []struct {
		model, parameters string
		made              []float64
		n                 int
		hi, noise         float64
	}{
		{"a+b*x+c*x^2", "a,b,c", []float64{1, 2, -0.3}, 25, 5, 0.2},
		{"a*exp(-k*x)", "a,k", []float64{3, 0.7}, 30, 4, 0.05},
		{"a*sin(w*x+p)", "a,w,p", []float64{2.5, 1.7, 0.6}, 60, 10, 0.1},
	} {
		parameters := strings.Split(tc.parameters, ",")
		truth := func(x float64) float64 {
			prog, err := f64eval.CompileString(tc.model, append([]string{"x"}, parameters...))
			if err != nil {
				t.Fatal(err)
			}
			return prog.Eval(append([]float64{x}, tc.made...))
		}
		all, covariances := newColumns(fits, len(parameters)), make([]float64, len(parameters))
		for i := range fits {
			p := inX(tc.model, tc.parameters, sampled(int64(i+1), tc.n, 0, tc.hi, tc.noise, truth))
			m, err := newModel(p)
			if err != nil {
				t.Fatal(err)
			}
			var res *Result
			if m.linear {
				res = fitted(t, p)
			} else { // from the true values: this is not about the search
				low, failure := m.settle(tc.made, m.secondDerivatives())
				if failure != nil {
					t.Fatal(failure)
				}
				res = &Result{}
				if err := m.finish(res, low.theta, low.r, low.f, low.curvature, low.last); err != nil {
					t.Fatal(err)
				}
			}
			for j := range parameters {
				all[j][i] = res.Values[j]
				covariances[j] += res.Covariance[0][j] / fits
			}
		}
		mean := func(v []float64) (sum float64) {
			for _, x := range v {
				sum += x / fits
			}
			return sum
		}
		for j, name := range parameters {
			found := 0.0
			for i := range fits {
				found += (all[0][i] - mean(all[0])) * (all[j][i] - mean(all[j])) / (fits - 1)
			}
			variance, own := 0.0, 0.0
			for i := range fits {
				d := all[j][i] - mean(all[j])
				variance += d * d / (fits - 1)
			}
			res := fitted(t, inX(tc.model, tc.parameters, sampled(1000, tc.n, 0, tc.hi, tc.noise, truth)))
			own = res.StandardErrors[j]
			// One fit estimates the noise from its own few points: compare with the known noise instead.
			own *= tc.noise / math.Sqrt(res.SumOfSquares/float64(res.DegreesOfFreedom))
			if spread := math.Sqrt(variance); math.Abs(own/spread-1) > 0.2 {
				t.Errorf("%s: standard error of %s %v, spread of %d fits %v", tc.model, name, own, fits, spread)
			}
			if scale := math.Sqrt(variance * found); j == 0 && scale == 0 {
				t.Errorf("%s: no spread", tc.model)
			}
			first := 0.0
			for i := range fits {
				d := all[0][i] - mean(all[0])
				first += d * d / (fits - 1)
			}
			if math.Abs(found-covariances[j]) > 0.3*math.Sqrt(first*variance) {
				t.Errorf("%s: covariance of %s and %s %v, found %v", tc.model, parameters[0], name, covariances[j], found)
			}
		}
	}
}

func TestWeights(t *testing.T) {
	line := [][]float64{{0, 1.1}, {1, 2.9}, {2, 5.2}, {3, 6.8}, {4, 9.3}, {9, 100}}
	for _, model := range []string{"a+b*x", "a*exp(b*x)"} {
		weighted := inX(model, "a,b", line)
		weighted.Weights = []float64{1, 2, 1, 3, 1, 0}
		repeated := inX(model, "a,b", [][]float64{line[0], line[1], line[1], line[2], line[3], line[3], line[3], line[4]})
		one, many := fitted(t, weighted), fitted(t, repeated)
		for j := range one.Values {
			if !near(one.Values[j], many.Values[j], 1e-12) {
				t.Errorf("%s: weight 2 gives %v, the point twice %v", model, one.Values, many.Values)
			}
		}
		if !near(one.SumOfSquares, many.SumOfSquares, 1e-12) || !near(*one.RSquared, *many.RSquared, 1e-12) {
			t.Errorf("%s: sums %v and %v, r squared %v and %v", model, one.SumOfSquares, many.SumOfSquares, *one.RSquared, *many.RSquared)
		}
		if one.DegreesOfFreedom != 3 { // five points of weight above 0
			t.Errorf("%s: %d degrees of freedom", model, one.DegreesOfFreedom)
		}
		weighted.Weights = []float64{10, 20, 10, 30, 10, 0}
		tenfold := fitted(t, weighted)
		if !near(tenfold.StandardErrors[1], one.StandardErrors[1], 1e-12) || !near(tenfold.SumOfSquares, 10*one.SumOfSquares, 1e-11) {
			t.Errorf("%s: weights are relative: %v and %v", model, tenfold, one)
		}
	}
	exact := inX("a+b*x", "a,b", line)
	exact.Weights, exact.Exact = []float64{0.5, 1, 0.5, 1.5, 0.5, 0}, true
	if res := fitted(t, exact); !near(res.Values[1], fitted(t, &Problem{Model: "a+b*x", Vars: []string{"x"}, Parameters: []string{"a", "b"}, Points: line, Weights: exact.Weights}).Values[1], 1e-13) {
		t.Errorf("weights with --exact: %v", res.Values)
	}
}

func TestSeveralVariables(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	var plane, bell [][]float64
	for i := -4; i <= 4; i++ {
		for j := -4; j <= 4; j++ {
			x, y := float64(i)/3, float64(j)/3
			plane = append(plane, []float64{x, y, 1 + 2*x - 3*y + 0.01*rng.NormFloat64()})
			bell = append(bell, []float64{x, y, 3*math.Exp(-(x-0.2)*(x-0.2)-y*y/2) + 1 + 0.01*rng.NormFloat64()})
		}
	}
	for _, tc := range []struct {
		model, parameters string
		points            [][]float64
		want              []float64
		linear            bool
	}{
		{"a+b*x+c*y", "a,b,c", plane, []float64{1, 2, -3}, true},
		{"a*exp(-(x-1/5)^2-y^2/2)+b", "a,b", bell, []float64{3, 1}, true},
		{"a*exp(-(x-p)^2/q-y^2/r)+b", "a,p,q,r,b", bell, []float64{3, 0.2, 1, 2, 1}, false},
	} {
		res := fitted(t, &Problem{Model: tc.model, Vars: []string{"x", "y"}, Parameters: strings.Split(tc.parameters, ","), Points: tc.points})
		if res.Linear != tc.linear {
			t.Errorf("%s: linear is %v", tc.model, res.Linear)
		}
		for j, want := range tc.want {
			if !near(res.Values[j], want, 5*res.StandardErrors[j]) {
				t.Errorf("%s: %v, want about %v", tc.model, res.Values, tc.want)
			}
		}
	}
}

// TestLinearModels: what counts as linear, among them models whose derivatives contain a parameter that
// cancels, and an offset without a parameter.
func TestLinearModels(t *testing.T) {
	points := [][]float64{{1, 2}, {2, 3}, {3, 5}, {4, 4}}
	for model, linear := range map[string]bool{
		"a+b*x": true, "a*sin(x)+b*exp(x)": true, "3+a*x+b*x^2": true, "(a+b)^2-a^2-b^2-2*a*b+a+b*x": true,
		"(a^2*x)/a+b": true, "piecewise(a, x < 5/2, b)": true, "a*b*x": false, "a+x^b": false, "a^2+b*x": false,
	} {
		m, err := newModel(inX(model, "a,b", points))
		if err != nil {
			t.Fatal(err)
		}
		if m.linear != linear {
			t.Errorf("%s: linear is %v", model, m.linear)
		}
	}
	offset := fitted(t, inX("3+a*x+b*x^2", "a,b", points))
	shifted := make([][]float64, len(points))
	for i, p := range points {
		shifted[i] = []float64{p[0], p[1] - 3}
	}
	if without := fitted(t, inX("a*x+b*x^2", "a,b", shifted)); !near(offset.Values[0], without.Values[0], 1e-14) || !near(offset.Values[1], without.Values[1], 1e-14) {
		t.Errorf("with the offset %v, without it %v", offset.Values, without.Values)
	}
	if res := fitted(t, inX("piecewise(a, x < 5/2, b)", "a,b", points)); !near(res.Values[0], 2.5, 1e-14) || !near(res.Values[1], 4.5, 1e-14) {
		t.Errorf("the means of the two cases: %v", res.Values)
	}
}

func TestExact(t *testing.T) {
	p := inX("a+b*x", "a,b", [][]float64{{0, 0.1}, {1, 0.2}, {2, 0.6}})
	p.Exact = true
	res := fitted(t, p)
	if !slices.Equal(res.ExactValues, []string{"1/20", "1/4"}) || res.ExactSum != "3/200" || res.Text != "1/20 + 1/4*x" && res.Text != "1/20 + (1/4)*x" {
		t.Errorf("%v, %s, %s", res.ExactValues, res.ExactSum, res.Text)
	}
	// Decimals beyond float64 count: the two slopes differ in the 20th digit.
	p.Decimals = [][]string{{"0", "0"}, {"1", "0.10000000000000000001"}, {"2", "0.20000000000000000002"}}
	if res = fitted(t, p); res.ExactValues[1] != "10000000000000000001/100000000000000000000" || res.ExactSum != "0" {
		t.Errorf("%v, %s", res.ExactValues, res.ExactSum)
	}
	p = inX("a*sin(x)+b*x", "a,b", [][]float64{{0, 0.1}, {1, 0.2}, {2, 0.6}})
	p.Exact = true
	requireDeclined(t, p, "what multiplies a has no rational value at the point x = 1")
	p = inX("a*exp(b*x)", "a,b", book418)
	p.Exact = true
	requireDeclined(t, p, "not linear in a and b")
}

func requireDeclined(t *testing.T, p *Problem, reason string) *Declined {
	t.Helper()
	res, err := Fit(p)
	var d *Declined
	if !errors.As(err, &d) {
		t.Fatalf("%s: %v, %v, want it declined", p.Model, res, err)
	}
	if !strings.Contains(d.Reason, reason) {
		t.Errorf("%s: %q does not contain %q", p.Model, d.Reason, reason)
	}
	return d
}

func TestUndetermined(t *testing.T) {
	for _, tc := range []struct {
		model, parameters string
		points            [][]float64
		reason            string
	}{
		{"a*x+b*x", "a,b", book418, "do not determine a and b:"},
		{"a*x+b*x+c", "a,b,c", book418, "do not determine a and b:"},
		{"c+a*x+b*(2*x+3)+d*x^2", "a,b,c,d", book418, "do not determine a, b and c:"},
		{"a+b*x", "a,b,q", book418, "do not determine q:"},
		{"a+b*x+c*x^2", "a,b,c", book418[:2], "do not determine a, b and c: 2 points cannot determine 3 parameters"},
		{"a+b*x", "a,b", [][]float64{{2, 1}, {2, 3}, {2, 4}}, "do not determine a and b:"},
		{"a*b*x", "a,b", book418, "do not determine a and b:"},
		{"a*exp(-k*x+b)", "a,k,b", book418, "do not determine a and b:"},
		{"floor(a*x)", "a", book418, "do not determine a:"},
		{"a*exp(-k*x)", "a,k", book418[:1], "do not determine a and k: 1 point cannot determine 2 parameters"},
	} {
		p := inX(tc.model, tc.parameters, tc.points)
		requireDeclined(t, p, tc.reason)
		if tc.model == "a*x+b*x" || tc.model == "c+a*x+b*(2*x+3)+d*x^2" {
			p.Exact = true
			requireDeclined(t, p, tc.reason)
		}
	}
}

func TestSearchesThatDoNotSettle(t *testing.T) {
	// The growth of an exponential function is the start of a logistic curve of any height.
	growth := sampled(1, 30, 0, 5, 0.01, func(x float64) float64 { return math.Exp(0.5 * x) })
	d := requireDeclined(t, inX("L/(1+exp(-k*(x-m)))", "L,k,m", growth), "did not settle")
	if len(d.Start) != 3 || len(d.End) != 3 || d.Iterations == 0 || !strings.Contains(d.Reason, "L = ") {
		t.Errorf("start %v, end %v, %d iterations: %s", d.Start, d.End, d.Iterations, d.Reason)
	}
	p := inX("a*exp(-k*x)", "a,k", sampled(1, 9, 0, 4, 0.05, func(x float64) float64 { return 3 * math.Exp(-0.7*x) }))
	p.Start = map[string]float64{"a": 2, "k": -1000}
	requireDeclined(t, p, "Another start leads to a = ")
	requireDeclined(t, inX("a*log(x-20)", "a", book418), "no finite real value at the point x = 1")
	requireDeclined(t, inX("log(x-20)+a^2", "a", book418), "gives the model a finite real value at every point: give starting values")
}

func TestStart(t *testing.T) {
	points := sampled(1, 60, 0, 10, 0.1, func(x float64) float64 { return 2.5 * math.Sin(1.7*x+0.6) })
	p := inX("a*sin(w*x+p)", "a,w,p", points)
	free := fitted(t, p)
	// Equally good: the wave half a period or a period on. None may be better.
	if len(free.Alternatives) == 0 {
		t.Error("the other phases are not mentioned")
	}
	for _, a := range free.Alternatives {
		if a.Better || !near(a.SumOfSquares, free.SumOfSquares, 1e-6*free.SumOfSquares) || samePlace(a.Values, free.Values) {
			t.Errorf("alternative %+v to %v", a, free.Values)
		}
	}

	p.Start = map[string]float64{"a": 2, "w": 1.6, "p": 0.5}
	given := fitted(t, p)
	if !slices.Equal(given.Start, []float64{2, 1.6, 0.5}) || !samePlace(given.Values, free.Values) {
		t.Errorf("start %v leads to %v, not to %v", given.Start, given.Values, free.Values)
	}
	// This start leads to another minimum, and the answer says that there is a better one.
	p.Start = map[string]float64{"a": 2, "w": 4, "p": 0}
	other := fitted(t, p)
	if other.SumOfSquares < 2*free.SumOfSquares || len(other.Alternatives) == 0 || !other.Alternatives[0].Better ||
		!near(other.Alternatives[0].SumOfSquares, free.SumOfSquares, 1e-6*free.SumOfSquares) {
		t.Errorf("sum of squares %v, alternatives %+v", other.SumOfSquares, other.Alternatives)
	}
	// A start for some of the parameters: the others are looked for.
	p.Start = map[string]float64{"w": 1.6}
	if some := fitted(t, p); some.Start[1] != 1.6 || !near(some.SumOfSquares, free.SumOfSquares, 1e-9) {
		t.Errorf("start %v leads to %v", some.Start, some.SumOfSquares)
	}
	// At a = 0 no derivative by w or p says anything, and the method has to leave the place by itself.
	p.Start = map[string]float64{"a": 0, "w": 1.6, "p": 0.5}
	if zero := fitted(t, p); !near(zero.SumOfSquares, free.SumOfSquares, 1e-9) {
		t.Errorf("from a = 0: %v", zero.SumOfSquares)
	}
	again := fitted(t, inX("a*sin(w*x+p)", "a,w,p", points))
	if !slices.Equal(again.Values, free.Values) || !slices.Equal(again.Start, free.Start) {
		t.Error("two searches of the same problem differ")
	}
}

// TestSaddle: (a^2 - 1)^2 has a maximum of the sum of squares at a = 0, where the gradient is 0.
func TestSaddle(t *testing.T) {
	p := inX("a^2*x", "a", [][]float64{{1, 1}, {2, 2}, {3, 3.1}})
	p.Start = map[string]float64{"a": 1e-9}
	if res := fitted(t, p); !near(math.Abs(res.Values[0]), 1, 0.02) {
		t.Errorf("a = %v", res.Values[0])
	}
}

func TestNoDegreesOfFreedomAndEqualValues(t *testing.T) {
	res := fitted(t, inX("a+b*x", "a,b", book418[:2]))
	if res.DegreesOfFreedom != 0 || res.StandardErrors != nil || res.Covariance != nil || res.RSquared == nil {
		t.Errorf("%+v", res)
	}
	res = fitted(t, inX("a+b*x", "a,b", [][]float64{{1, 5}, {2, 5}, {3, 5}}))
	if res.RSquared != nil || !near(res.Values[0], 5, 1e-14) || res.Text != "5.00000000000000 + 0*x" {
		t.Errorf("%+v", res)
	}
	// Values whose squares are beyond float64 are scaled, and only a sum that is itself beyond is declined.
	res = fitted(t, inX("a+b*x", "a,b", [][]float64{{1, 1e200}, {2, 2e200}, {3, 3e200}}))
	if !near(res.Values[1]/1e200, 1, 1e-14) || res.Method != "qr" {
		t.Errorf("%s: %v", res.Method, res.Values)
	}
	requireDeclined(t, inX("a+b*x", "a,b", [][]float64{{1, 1e200}, {2, 2e200}, {3, 1e200}}), "beyond the float64 numbers")
}

func TestInputErrors(t *testing.T) {
	points := [][]float64{{1, 2}, {2, 3}, {3, 5}}
	for _, tc := range []struct {
		problem Problem
		reason  string
	}{
		{Problem{Model: "a*x+q", Vars: []string{"x"}, Parameters: []string{"a"}, Points: points}, "the symbol q is neither"},
		{Problem{Model: "a*(x", Vars: []string{"x"}, Parameters: []string{"a"}, Points: points}, "cannot read"},
		{Problem{Model: "a*x", Vars: []string{"x"}, Parameters: []string{"a", "x"}, Points: points}, "x is both"},
		{Problem{Model: "a*x", Vars: []string{"x"}, Parameters: []string{"a", "a"}, Points: points}, "a is listed twice"},
		{Problem{Model: "e*x", Vars: []string{"x"}, Parameters: []string{"e"}, Points: points}, `"e" cannot name`},
		{Problem{Model: "a*x", Vars: []string{"x"}, Points: points}, "no parameters"},
		{Problem{Model: "a*x", Vars: []string{"x"}, Parameters: []string{"a"}}, "no points"},
		{Problem{Model: "a*x", Vars: []string{"x"}, Parameters: []string{"a"}, Points: [][]float64{{1, 2, 3}}}, "point 0 has 3 numbers"},
		{Problem{Model: "a*x", Vars: []string{"x"}, Parameters: []string{"a"}, Points: points, Weights: []float64{1}}, "1 weights for 3 points"},
		{Problem{Model: "a*x", Vars: []string{"x"}, Parameters: []string{"a"}, Points: points, Weights: []float64{1, -1, 1}}, "weight of point 1"},
		{Problem{Model: "a*x", Vars: []string{"x"}, Parameters: []string{"a"}, Points: points, Weights: []float64{0, 0, 0}}, "every weight is 0"},
		{Problem{Model: "a*x", Vars: []string{"x"}, Parameters: []string{"a"}, Points: points, Start: map[string]float64{"b": 1}}, "no such parameter"},
	} {
		_, err := Fit(&tc.problem)
		var input *InputError
		if !errors.As(err, &input) || !strings.Contains(err.Error(), tc.reason) {
			t.Errorf("%+v: %v, want an input error with %q", tc.problem, err, tc.reason)
		}
	}
	requireDeclined(t, inX("a*foo(x)", "a", points), "foo")
}
