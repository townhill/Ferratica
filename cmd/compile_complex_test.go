package cmd

import (
	"encoding/json"
	"math"
	"math/cmplx"
	"math/rand"
	"os"
	"slices"
	"strconv"
	"strings"
	"testing"

	"ferratica/internal/f64eval"
	"ferratica/polynomial"
)

// evalfAt is the value of evalf at z, to float64.
func evalfAt(t testing.TB, expr string) func(z complex128) complex128 {
	t.Helper()
	f, err := complexElsewhereDigits(expr, []string{"z"})
	if err != nil {
		t.Fatalf("evalf %s: %v", expr, err)
	}
	return func(z complex128) complex128 { return f([]complex128{z}) }
}

func compiledAt(t testing.TB, expr string) *f64eval.ComplexProgram {
	t.Helper()
	p, err := f64eval.CompileComplexString(expr, []string{"z"}, complexElsewhere)
	if err != nil {
		t.Fatalf("compile %s: %v", expr, err)
	}
	return p
}

// complexArguments are n random points with parts of either sign and magnitudes of 1e-8 to 1e2, each also moved
// next to one of the points where the elementary functions are 0, have a pole or a branch point.
func complexArguments(rng *rand.Rand, n int) []complex128 {
	part := func() float64 {
		x := math.Pow(10, -8+10*rng.Float64())
		if rng.Intn(2) == 0 {
			return -x
		}
		return x
	}
	special := []complex128{1, -1, 1i, -1i, math.Pi, math.Pi / 2, -math.Pi / 2, complex(0, math.Pi), complex(0, math.Pi/2)}
	var out []complex128
	for range n {
		z := complex(part(), part())
		out = append(out, z, special[rng.Intn(len(special))]+z*1e-3)
	}
	return out
}

// onTheAxes are points on both axes: on every cut of the elementary functions, on both sides of it, off it, and the
// branch points.
func onTheAxes() []complex128 {
	var out []complex128
	for _, x := range []float64{0, 1e-300, 1e-8, 0.3, 0.5, 1, 1 + 1e-9, 2, 7.25, 1e8, 1e200} {
		for _, side := range []float64{0, 1e-300, 1e-12, 1e-3} {
			for _, sx := range []float64{1, -1} {
				for _, sy := range []float64{1, -1} {
					z := complex(sx*x, sy*side)
					out = append(out, z, complex(imag(z), real(z)))
				}
			}
		}
	}
	return out
}

// complexElementary are the functions with a formula in complex_elementary.go, each with its other names.
var complexElementary = [][]string{
	{"sqrt"}, {"cbrt"}, {"exp"}, {"log", "ln"}, {"sin"}, {"cos"}, {"tan"}, {"csc"}, {"sec"}, {"cot"},
	{"sinh"}, {"cosh"}, {"tanh"}, {"csch"}, {"sech"}, {"coth"},
	{"asin", "arcsin"}, {"acos", "arccos"}, {"atan", "arctan"}, {"acot", "arccot"}, {"asec", "arcsec"}, {"acsc", "arccsc"},
	{"asinh", "arcsinh"}, {"acosh", "arccosh"}, {"atanh", "arctanh"}, {"acoth", "arccoth"}, {"asech", "arcsech"},
	{"acsch", "arccsch"}, {"abs", "modulus"},
}

// relativeGap is |v-w|/|w|, 0 for equal values and Inf where only one is finite.
func relativeGap(v, w complex128) float64 {
	switch {
	case v == w, !finiteComplex(v) && !finiteComplex(w):
		return 0
	case !finiteComplex(v) || !finiteComplex(w):
		return math.Inf(1)
	}
	return cmplx.Abs(v/2-w/2) / math.Max(cmplx.Abs(w/2), 0x1p-1022)
}

// TestCompileComplexElementaryAgreesWithEvalf compares both sides of every cut, the cuts and the branch points too.
func TestCompileComplexElementaryAgreesWithEvalf(t *testing.T) {
	random := complexArguments(rand.New(rand.NewSource(31)), 60)
	axes := onTheAxes()
	for _, names := range complexElementary {
		t.Run(names[0], func(t *testing.T) {
			t.Parallel()
			program, reference := compiledAt(t, names[0]+"(z)"), evalfAt(t, names[0]+"(z)")
			var others []*f64eval.ComplexProgram
			for _, name := range names[1:] {
				others = append(others, compiledAt(t, name+"(z)"))
			}
			var largest float64
			for i, z := range append(axes[:len(axes):len(axes)], random...) {
				v := program.Eval([]complex128{z})
				for _, other := range others {
					if w := other.Eval([]complex128{z}); w != v && finiteComplex(v) {
						t.Errorf("another name of %s at %v has %v, not %v", names[0], z, w, v)
					}
				}
				w := reference(z)
				if i < len(axes) && !finiteComplex(w) && cmplx.Abs(z) > 1e199 {
					continue // evalf declines the exponential of a number of this size
				}
				gap := relativeGap(v, w)
				if gap > 1e-15 {
					t.Errorf("%s(%v) = %v, evalf has %v", names[0], z, v, w)
				}
				largest = math.Max(largest, gap)
			}
			t.Logf("%s: largest relative difference %.1e", names[0], largest)
		})
	}
}

// complexElsewhereDigits is complexElsewhere without the shortcut of the elliptic integrals, which are a sum with 0 then.
func complexElsewhereDigits(text string, names []string) (func([]complex128) complex128, error) {
	return complexElsewhere("0+"+text, names)
}

func TestCompileComplexEllipticShortcut(t *testing.T) {
	for _, expr := range []string{"EllipticF(z,1/3)", "EllipticE(z,1/3)", "EllipticF(1/2,z)", "EllipticE(1/2,z)", "EllipticPi(1/4,z,1/3)", "EllipticPi(z,1/2,1/3)", "EllipticPi(1/4,1/2,z)"} {
		t.Run(expr, func(t *testing.T) {
			t.Parallel()
			requireEvalf(t, []string{expr}, []complex128{0.3 + 0.4i, -0.7 + 0.2i, 1.2 - 0.9i, 0.8 + 1e-7i, 0.4i, -0.6, 1 + 1e-3i}, 1e-12)
		})
	}
}

// randomComplexExpr is an expression in z whose steps meet the cuts at points with simple coordinates.
func randomComplexExpr(rng *rand.Rand, depth int) string {
	pick := func(from ...string) string { return from[rng.Intn(len(from))] }
	if depth == 0 || rng.Intn(6) == 0 {
		return pick("z", "z", "z", "z", "1", "2", "(1/2)", "3", "i", "pi", "(-1)", "sqrt(2)", "0.1", "(1/3)", "e")
	}
	sub := func() string { return randomComplexExpr(rng, depth-1) }
	switch rng.Intn(9) {
	case 0:
		return "(" + sub() + "+" + sub() + ")"
	case 1:
		return "(" + sub() + "-" + sub() + ")"
	case 2:
		return "(" + sub() + "*" + sub() + ")"
	case 3:
		return "(" + sub() + "/" + sub() + ")"
	case 4:
		return "(" + sub() + ")^" + pick("2", "3", "(-1)", "(-2)", "(1/2)", "(1/3)", "(-1/2)", "(3/2)", "z", "(2/3)", "i")
	case 5:
		return pick("floor", "ceil", "abs") + "(" + sub() + ")"
	}
	return pick("sqrt", "log", "exp", "sin", "cos", "tan", "sinh", "cosh", "tanh", "asin", "acos", "atan", "acot", "asec",
		"acsc", "asinh", "acosh", "atanh", "acoth", "asech", "acsch", "cbrt", "sqrt", "log", "exp") + "(" + sub() + ")"
}

// TestCompileComplexCompositionsAgreeWithEvalf is about the choice of the side of a cut inside an expression: the
// points are such that arguments fall on cuts exactly, up to rounding, or next to them.
func TestCompileComplexCompositionsAgreeWithEvalf(t *testing.T) {
	count := 700
	if os.Getenv("BL_SLOW_TESTS") == "1" {
		count = 20000
	}
	points := []complex128{0, 1, -1, 1i, -1i, 2, -2, 0.5, -0.5, 1 + 1i, 1 - 1i, -1 + 1i, -1 - 1i, 2i, -2i, 0.1, -0.1 + 0.3i, 1.2 + 0.7i, -3.7 - 0.4i}
	const shards = 8
	for shard := range shards {
		t.Run(strconv.Itoa(shard), func(t *testing.T) {
			t.Parallel()
			rng := rand.New(rand.NewSource(int64(100 + shard)))
			compared, declined, asides, far := 0, 0, 0, 0
			for range count / shards {
				expr := randomComplexExpr(rng, 4)
				program, err := f64eval.CompileComplexString(expr, []string{"z"}, complexElsewhere)
				if err != nil {
					t.Errorf("compile %s: %v", expr, err)
					continue
				}
				digits, err := polynomial.NewDigitsEvaluator(expr, "z")
				if err != nil {
					t.Fatal(err)
				}
				for range 5 {
					z := points[rng.Intn(len(points))]
					v := program.Eval([]complex128{z})
					at, err := polynomial.FloatCoordinate(z)
					if err != nil {
						t.Fatal(err)
					}
					w := digits.Eval(map[string]polynomial.Coordinate{"z": at}, 17)
					if w.Kind == polynomial.ValueUnsupported || w.Kind == polynomial.ValueFound && w.Digits == 0 {
						declined++
						continue
					}
					compared++
					if w.Kind != polynomial.ValueFound {
						if finiteComplex(v) {
							t.Errorf("%s at %v = %v, evalf: %s", expr, z, v, w.Err)
						}
						continue
					}
					re, _ := strconv.ParseFloat(w.Re, 64)
					im, _ := strconv.ParseFloat(w.Im, 64)
					want := complex(re, im)
					switch gap := relativeGap(v, want); {
					case math.IsInf(gap, 1):
						t.Errorf("%s at %v = %v, evalf has %v", expr, z, v, want)
					case gap > 1e-10 && cmplx.Abs(v-want) > 1e-13:
						far++
						t.Logf("%s at %v = %v, evalf has %v", expr, z, v, want)
					}
				}
				asides += program.Asides()
			}
			// A few expressions, such as sin(sinh(26*pi)), have no digits in float64.
			if far > compared/2000 {
				t.Errorf("%d of %d values are far from those of evalf", far, compared)
			}
			t.Logf("%d values compared, %d not decided by evalf, %d points left to evalf", compared, declined, asides)
		})
	}
}

// complexValues runs compile --complex on z and returns the parts of each value, nil for null.
func complexValues(t *testing.T, expr, points string) [][]float64 {
	t.Helper()
	out := runAlgebraOK(t, "compile", expr, "--complex", "--vars", "z", "--points", writeTempText(t, "p.json", points), "--output", "json")
	var values [][]float64
	if err := json.Unmarshal([]byte(out.Result), &values); err != nil {
		t.Fatalf("compile %s: %v in %s", expr, err, out.Result)
	}
	return values
}

func requireComplex(t *testing.T, expr string, got []float64, want complex128, tolerance float64) {
	t.Helper()
	if len(got) != 2 {
		t.Errorf("%s = %v, want %v", expr, got, want)
	} else if gap := relativeGap(complex(got[0], got[1]), want); gap > tolerance {
		t.Errorf("%s = %v, want %v: relative difference %.1e", expr, got, want, gap)
	}
}

func TestCompileComplexValues(t *testing.T) {
	for _, tc := range []struct {
		expr string
		want complex128
	}{
		{"atan(z)", 0.97024030779509898 + 0.26007495165251360i},
		{"acot(z)", 0.60055601899979763 - 0.26007495165251360i},
		{"asec(z)", 0.96563475142355183 + 0.42784129149105314i},
		{"acosh(z)", 0.97865459559367388 + 0.65944213726333650i},
		{"z^z", 0.66588653360513156 + 0.77946883857387859i},
	} {
		requireComplex(t, tc.expr, complexValues(t, tc.expr, "[[[1.2,0.7]]]")[0], tc.want, 4e-16)
	}
	// On the cut, from the number -2 and from the pair.
	for _, tc := range []struct {
		expr string
		want complex128
	}{
		{"sqrt(z)", complex(0, math.Sqrt2)},
		{"log(z)", complex(math.Ln2, math.Pi)},
		{"z^(1/3)", 0.62996052494743658 + 1.0911236359717214i},
		{"cbrt(z)", 0.62996052494743658 + 1.0911236359717214i},
		{"asin(z)", complex(-math.Pi/2, 1.3169578969248167)},
		{"acot(z/4)", -1.1071487177940904},
	} {
		for _, v := range complexValues(t, tc.expr, "[[-2],[[-2,0]],[[-2,-0.0]]]") {
			requireComplex(t, tc.expr, v, tc.want, 4e-16)
		}
	}
}

func TestCompileComplexPointsAndErrors(t *testing.T) {
	points := writeTempText(t, "p.json", "[[[1, 2]], [[0.5, 0]], [3], [0]]")
	run := runAlgebraJSON(t, "compile", "i/z", "--complex", "--vars", "z", "--points", points, "--output", "json")
	if !strings.Contains(run.raw, `"values":[[0.40000000000000002,0.20000000000000001],[0,2],[0,0.33333333333333331],null]`) ||
		!strings.Contains(run.raw, `"compile_seconds":`) || !strings.Contains(run.raw, `"eval_seconds":`) || strings.Contains(run.raw, "-0") {
		t.Errorf("i/z: %s", run.raw)
	}
	two := writeTempText(t, "two.json", "[[[1,2],3],[0,[0,-1]]]")
	if got := runAlgebraOK(t, "compile", "x*y", "--complex", "--vars", "x,y", "--points", two, "--output", "json").Result; got != "[[3, 6], [0, 0]]" {
		t.Errorf("x*y = %s", got)
	}
	requireUnsupported(t, "compile", "i*z", "--vars", "z", "--points", writeTempText(t, "real.json", "[[1]]")) // without --complex
	requireUnsupported(t, "compile", "nosuch(z)", "--complex", "--vars", "z", "--points", points)
	for name, text := range map[string]string{
		"triple": "[[[1,2,3]]]", "text": `[["1"]]`, "null": "[[null]]", "null part": "[[[1,null]]]", "flat": "[[1,2]]", "huge": "[[1e999]]",
	} {
		t.Run(name, func(t *testing.T) {
			requireInputError(t, "compile", "z", "--complex", "--vars", "z", "--points", writeTempText(t, "bad.json", text))
		})
	}
	requireInputError(t, "compile", "z", "--vars", "z", "--points", points) // pairs need --complex
	requireInputError(t, "compile", "z+q", "--complex", "--vars", "z", "--points", points)
	requireInputError(t, "compile", "(z+", "--complex", "--vars", "z", "--points", points)
	// The lists of an expression are written out first, and have no value where that does not hold.
	if got := runAlgebraOK(t, "compile", "rank([[z]])", "--complex", "--vars", "z", "--points", points, "--output", "json").Result; got != "[[1, 0], [1, 0], [1, 0], null]" {
		t.Errorf("rank([[z]]) = %s", got)
	}
}

// TestCompileComplexSameOnAllProcessors: a value does not depend on how the points are shared out.
func TestCompileComplexSameOnAllProcessors(t *testing.T) {
	compiled, err := compileComplex("sqrt(z^2-1)+log(z)*besselj(1/2,z)+asin(2*z)", []string{"z"}, nil)
	if err != nil {
		t.Fatal(err)
	}
	var points [][]complex128
	for i := range 300 {
		points = append(points, []complex128{complex(float64(i%20)/5-2, float64(i/20)/5-1)})
	}
	one := compiled.fork()
	for i, v := range compiled.values(points) {
		if w := one.at(points[i]); v != w && finiteComplex(w) {
			t.Errorf("at %v: %v and %v", points[i][0], v, w)
		}
	}
}

// requireEvalf compares compile --complex with evalf, value for value and null for no value.
func requireEvalf(t *testing.T, exprs []string, points []complex128, tolerance float64) {
	t.Helper()
	for _, expr := range exprs {
		program, reference := compiledAt(t, expr), evalfAt(t, expr)
		for _, z := range points {
			v, w := program.Eval([]complex128{z}), reference(z)
			if gap := relativeGap(v, w); gap > tolerance {
				t.Errorf("%s at %v = %v, evalf has %v", expr, z, v, w)
			}
			if finiteComplex(v) && (math.Signbit(real(v)) && real(v) == 0 || math.Signbit(imag(v)) && imag(v) == 0) {
				t.Errorf("%s at %v has a negative zero", expr, z)
			}
		}
	}
}

// TestCompileComplexWaysToACut: a value on a cut does not depend on the way the expression comes to that point. The
// arguments of the outer functions are the same numbers on the cuts, reached exactly, with a zero that another
// arithmetic would make negative, or up to rounding.
func TestCompileComplexWaysToACut(t *testing.T) {
	var exprs []string
	for _, f := range []string{"sqrt", "log", "cbrt", "asin", "acos", "atan", "acot", "asec", "acsc", "asinh", "acosh", "atanh", "acoth", "asech", "acsch"} {
		for _, way := range []string{"z", "-(-z)", "0-(0-z)", "z*(-1)*(-1)", "(-1)*(-z)", "z-0*i", "z+(1-i)*0", "1/(1/z)", "(z*i)*(-i)", "z*(-i)/(-i)",
			"z^1", "(z^(-1))^(-1)", "-z*exp(i*pi)", "z*exp(-2*i*pi)", "z*(sin(1)^2+cos(1)^2)", "z*(i^2)^2"} {
			exprs = append(exprs, f+"("+way+")")
		}
	}
	exprs = append(exprs, "(-(-z))^(1/3)", "(z*exp(2*i*pi))^z", "(-z*exp(i*pi))^(i/2)", "abs(z*exp(i*pi))^(1/2)", "(-z*exp(-i*pi))^(3/2)")
	points := []complex128{-2, 2, -0.5, 0.5, 2i, -2i, 0.5i, -0.5i, 1, -1, 1i, -1i, 0}
	const shards = 8
	for shard := range shards {
		t.Run(strconv.Itoa(shard), func(t *testing.T) {
			t.Parallel()
			var own []string
			for i := shard; i < len(exprs); i += shards {
				own = append(own, exprs[i])
			}
			requireEvalf(t, own, points, 1e-14)
		})
	}
}

// TestCompileComplexDoesNotSimplify: the branch is that of the expression as it is written.
func TestCompileComplexDoesNotSimplify(t *testing.T) {
	points := []complex128{-1.5 + 0.5i, -1.5 - 0.5i, 1.5 + 0.5i, 2i, -2i, -3, 3, 0.25}
	requireEvalf(t, []string{"sqrt(z^2)", "sqrt(z^2)-z", "sqrt(z^2-1)", "sqrt(z-1)*sqrt(z+1)",
		"log(z^2)", "2*log(z)", "log(exp(4*z))", "(z^3)^(1/3)", "asin(sin(3*z))", "sqrt(1/z)", "1/sqrt(z)"}, points, 1e-13)
	program := compiledAt(t, "sqrt(z^2)")
	if v := program.Eval([]complex128{-1.5 + 0.5i}); v != 1.5-0.5i {
		t.Errorf("sqrt(z^2) at -1.5+0.5i = %v, want 1.5-0.5i", v)
	}
	if v := compiledAt(t, "sqrt(z-1)*sqrt(z+1)").Eval([]complex128{-3}); cmplx.Abs(v+complex(math.Sqrt(8), 0)) > 1e-15 {
		t.Errorf("sqrt(z-1)*sqrt(z+1) at -3 = %v, want -sqrt(8)", v)
	}
}

// TestCompileComplexRange: a finite value is not lost where a step of an obvious formula leaves the range of float64.
func TestCompileComplexRange(t *testing.T) {
	requireEvalf(t, []string{"tan(z)", "cot(z)", "tanh(i*z)", "coth(i*z)", "tan(1+400*i)", "tanh(400+i)"},
		[]complex128{1 + 400i, 1 - 400i, 400 + 1i, 20 + 18i, 1e-310 - 1e-308i, 3 + 1e-200i}, 1e-13)
	requireEvalf(t, []string{"atan(z)", "acot(z)", "log(z)", "sqrt(z)",
		"abs(z)", "1/z", "z/(3-2*i)", "1/(1/z)", "asinh(z)", "acosh(z)", "asin(z)", "acos(z)", "atanh(z)", "acoth(z)", "asec(z)", "acsc(z)", "asech(z)", "acsch(z)", "cbrt(z)", "z^(1/5)", "z^0.3", "z^(i/9)"},
		[]complex128{1 + 400i, 1 - 400i, 400 + 1i, 1.5e308 + 1.5e308i, -1.5e308 + 1i, 1e-300 + 1e-300i, 1e-310 - 1e-308i, 3 + 1e-200i}, 1e-13)
	requireEvalf(t, []string{"sinh(z)", "cosh(z)", "exp(z)", "sin(i*z)", "sech(z)", "csch(z)", "1/cosh(z)", "exp(z)/exp(z-1)", "sinh(z)/cosh(z)", "exp(z)*exp(-z)", "log(exp(z))", "exp(-z)"},
		[]complex128{710 + 1i, -710 - 2i, 720 + 1i, 800 + 1i, 745 + 0.5i}, 1e-10)
	requireEvalf(t, []string{"1/gamma(z)", "gamma(z)/gamma(z+1)"}, []complex128{172.5, 175 + 1i}, 1e-10) // gamma is beyond float64
	// A step that is too large, and a value that is not.
	requireEvalf(t, []string{"(z+z)-z", "z+z-z", "-z+(z+z)", "2*z-z", "(z+z)-z*(3/2)", "(z*z)/z-z/2", "(z+z+1)-z", "exp(log(z)+1)-2*z", "(z+i*z+z)-z", "conj(z+z)-conj(z)"},
		[]complex128{1e308, -1e308, 1e308i, 1e308 - 1e308i, 1.7e308 + 3i}, 1e-10)
	// Too large for float64: null.
	for _, expr := range []string{"exp(z)", "exp(exp(z))", "z^200", "exp(z)+1", "2*exp(z)"} {
		if v := compiledAt(t, expr).Eval([]complex128{800 + 1i}); finiteComplex(v) {
			t.Errorf("%s at 800+i = %v, want no value", expr, v)
		}
	}
}

// TestCompileComplexNextToZerosAndPoles: a value next to a zero or a pole has all its digits.
func TestCompileComplexNextToZerosAndPoles(t *testing.T) {
	rng := rand.New(rand.NewSource(7))
	near := func(centers ...complex128) (out []complex128) {
		for _, c := range centers {
			for _, size := range []float64{1e-15, 1e-12, 1e-8, 1e-4} {
				out = append(out, c+complex(size*(2*rng.Float64()-1), size*(2*rng.Float64()-1)), c+complex(size, 0), c+complex(0, -size))
			}
		}
		return out
	}
	pi := math.Pi
	requireEvalf(t, []string{"sin(z)", "csc(z)", "cot(z)", "tan(z)", "sinh(z)", "csch(z)", "coth(z)", "tanh(z)", "1/sin(z)"}, near(0, complex(pi, 0), complex(-2*pi, 0), complex(0, pi), complex(0, 2*pi)), 1e-14)
	requireEvalf(t, []string{"cos(z)", "sec(z)", "tan(z)", "cot(z)", "cosh(z)", "sech(z)", "tanh(z)", "coth(z)", "1/cos(z)"}, near(complex(pi/2, 0), complex(-3*pi/2, 0), complex(0, pi/2)), 1e-14)
	requireEvalf(t, []string{"log(z)", "acos(z)", "acosh(z)", "atanh(z)", "acoth(z)", "asec(z)", "asech(z)", "atan(z)", "acot(z)", "1/log(z)"}, near(1, -1, 1i, -1i), 1e-14)
	// At the pole itself there is no value, also where rounding hides it.
	for _, tc := range []struct {
		expr string
		z    complex128
	}{
		{"1/z", 0}, {"cot(z)", 0}, {"1/sin(pi*z)", 1}, {"tan(pi*z)", 0.5}, {"tanh(i*pi*z)", 0.5}, {"1/(sqrt(z)^2-2)", 2}, {"log(sqrt(z)^2-2)", 2},
		{"(sqrt(z)^2-2)^(-3)", 2}, {"atanh(z)", 1}, {"acoth(z)", -1}, {"acot(z)", 1i}, {"acot(z)", 0}, {"atan(z)", 1i}, {"asec(z)", 0}, {"0^z", -1}, {"0^z", 1i}, {"log(z)", 0},
	} {
		v, w := compiledAt(t, tc.expr).Eval([]complex128{tc.z}), evalfAt(t, tc.expr)(tc.z)
		if finiteComplex(v) != finiteComplex(w) || relativeGap(v, w) > 1e-14 {
			t.Errorf("%s at %v = %v, evalf has %v", tc.expr, tc.z, v, w)
		}
	}
}

// specialRegion is where the kernels of complex_special.go change their method, or a part of the plane.
type specialRegion struct {
	name               string
	re0, re1, im0, im1 float64
	points, slow       int // slow with BL_SLOW_TESTS
}

func TestCompileComplexSpecialAgreesWithEvalf(t *testing.T) {
	regions := []specialRegion{
		{"small", -2.5, 2.5, -2.5, 2.5, 30, 400},
		{"middle", -15, 15, -15, 15, 30, 400},
		{"large", -100, 100, -100, 100, 20, 300},
		{"next to the real axis", -30, 30, -1e-6, 1e-6, 15, 200},
		{"next to the imaginary axis", -1e-6, 1e-6, -30, 30, 15, 200},
	}
	for _, expr := range []string{"gamma(z)", "loggamma(z)", "factorial(z)", "zeta(z)", "erf(z)", "erfc(z)", "erfi(z)",
		"besselj(0,z)", "besselj(1,z)", "besselj(-3,z)", "besselj(12,z)", "besselj(60,z)", "besseli(0,z)", "besseli(5,z)"} {
		t.Run(expr, func(t *testing.T) {
			t.Parallel()
			rng := rand.New(rand.NewSource(17))
			program, reference := compiledAt(t, expr), evalfAt(t, expr)
			for _, r := range regions {
				count := r.points
				if os.Getenv("BL_SLOW_TESTS") == "1" {
					count = r.slow
				}
				var worst float64
				var where complex128
				for range count {
					z := complex(r.re0+(r.re1-r.re0)*rng.Float64(), r.im0+(r.im1-r.im0)*rng.Float64())
					v, w := program.Eval([]complex128{z}), reference(z)
					if gap := relativeGap(v, w); gap > worst {
						worst, where = gap, z
					}
				}
				t.Logf("%s, %s: largest relative difference %.1e at %v", expr, r.name, worst, where)
				if worst > 1e-11 {
					t.Errorf("%s at %v = %v, evalf has %v", expr, where, program.Eval([]complex128{where}), reference(where))
				}
			}
		})
	}
}

// TestCompileComplexSpecialEdges: next to poles, zeros and branch points, on the axes, for tiny and for far arguments.
func TestCompileComplexSpecialEdges(t *testing.T) {
	shared := []complex128{0, 1, -1, 2, -2, -3, 0.5, -0.5, 1i, -1i, 5i, -7.5, 30, -30, 25i, -40i, 1e-9 + 1e-9i, -1e-12i, 1e-200 + 1e-200i, 26 + 3i, 25.0001, 6.3 + 0.25i, 6.3 + 0.5i, 0.1 + 2i, 0.1 + 2.25i}
	for expr, own := range map[string][]complex128{
		"gamma(z)":        {-3 + 1e-9i, -3 - 1e-13i, 0.5 + 0.5i, 0.499 + 0.49i, 1000i, -150.5 + 0.1i, 171 + 3i, 200 + 300i, 3000 + 5e4i, -99.5 + 20i, -101 + 19i, 1e6i, 12 + 5i},
		"loggamma(z)":     {-3 + 1e-9i, -3 - 1e-13i, -2.5, -2.5 - 1e-300i, 1e10 + 1e10i, -1e6 + 0.5i, 1e100i, -20.25 + 30i, -20.25 - 1e-5i},
		"factorial(z)":    {-3 + 1e-9i, -1 + 1e-12i, 1e-9, 170 + 1i},
		"zeta(z)":         {1 + 1e-9i, 1 - 1e-5i, 0.5 + 100.3i, 0.5 + 300.7i, -2 + 1e-7i, -0.49 + 9.9i, -0.51 + 9.9i, -0.2 + 11i, -60 + 1i, -170 + 5i, 61 + 40i, 59 - 40i, 200, -3 + 200i, 500 + 3i},
		"erf(z)":          {100 + 100i, 1e4 + 1e4i, 1e5 - 1e5i, 27 + 26i, 5e-8 + 26.655i, 1e-7 - 26.7i, 26 + 0.1i, 1.4 + 0.05i, 1.45 + 1.88i, 1.6 + 30i},
		"erfc(z)":         {100 + 100i, 1e4 + 1e4i, 26 + 0.1i, -26 + 0.1i, 6.2 + 0.1i, 6.29 + 0.1i, 5e-8 + 26.655i, 1.6 + 30i},
		"erfi(z)":         {1e4 + 1e4i, 0.1 + 26i, 26.655 + 5e-8i, 3},
		"besselj(0,z)":    {1000 + 1i, 1e6 + 3i, 1e9 + 400i, 1 + 700i, 1 + 709i},
		"besselj(1,z)":    {24.9 + 1i, 25.1 + 1i, 1000 + 1i, 3 - 700i},
		"besselj(40,z)":   {799 + 2i, 801 + 2i, 6.4 + 0.1i, 6.5 + 0.1i, 100i, 1e-5 + 1e-5i},
		"besselj(200,z)":  {50 + 1i, 2000 + 3i, 3000 + 50i, 1 + 1i, 14 + 2i},
		"besselj(3000,z)": {2900 + 5i, 54 + 1i, 20 + 500i},
		"besselj(5000,z)": {5000 + 5i, 60 + 40i},
		"besseli(3,z)":    {700 + 1i, -700 + 1i, 30 - 30i},
	} {
		t.Run(expr, func(t *testing.T) {
			t.Parallel()
			requireEvalf(t, []string{expr}, append(shared[:len(shared):len(shared)], own...), 1e-10)
		})
	}
}

// TestCompileComplexEveryFunction: each function of compile, under each name and with each number of arguments, has the
// value of evalf at a complex and at a real point.
func TestCompileComplexEveryFunction(t *testing.T) {
	declined := 0
	for _, signature := range append(f64eval.Signatures(), f64eval.Signature{Name: "zeta", Arguments: []int{1}}) {
		arities := signature.Arguments
		if arities == nil {
			arities = []int{1, 2, 3}
		}
		for _, n := range arities {
			args := slices.Repeat([]string{"1/2"}, n-1)
			name := signature.Name
			switch {
			case strings.HasSuffix(name, "_zero"):
				continue // of numbers only: TestCompileComplexSpecialValues
			case strings.HasPrefix(name, "appell"):
				args = []string{"1/3", "1/2", "1/4", "4/3", "1/5"}
			case name == "gamma" && n == 2:
				name = "Gamma"
			case (name == "psi" || name == "polygamma") && n == 2:
				args = []string{"2"}
			case name == "hypergeometricpfq" || name == "hypergeometric":
				args = []string{"[1/2,1/3]", "[3/2]"}
			}
			expr := name + "(" + strings.Join(append(args, "z"), ",") + ")"
			t.Run(expr, func(t *testing.T) {
				program, reference := compiledAt(t, expr), evalfAt(t, expr)
				if strings.HasPrefix(name, "elliptic") {
					return // TestCompileComplexEllipticShortcut
				}
				for _, z := range []complex128{0.3 + 0.4i, -0.7 + 0.2i, 0.7, -1.5} {
					v, w := program.Eval([]complex128{z}), reference(z)
					if !finiteComplex(w) {
						declined++
					}
					if gap := relativeGap(v, w); gap > 1e-11 {
						t.Errorf("%s at %v = %v, evalf has %v", expr, z, v, w)
					}
				}
			})
		}
	}
	t.Logf("%d points without a value", declined)
}

func TestCompileComplexSpecialValues(t *testing.T) {
	for _, tc := range []struct {
		expr string
		want complex128
	}{
		{"gamma(z)", 0.68574097834892489 - 0.089294027756598512i},
		{"erf(z)", 1.0663700129803381 + 0.12024336401600991i},
		{"besselj(1,z)", 0.59089244186219744 + 0.18918520879619642i},
		{"zeta(z)", 0.97142623455666974 - 1.2710763207032086i},
		{"polylog(2,z)", 1.0522383461559878 + 1.3911097497118617i},
	} {
		requireComplex(t, tc.expr, complexValues(t, tc.expr, "[[[1.2,0.7]]]")[0], tc.want, 1e-14)
	}
	// Two arguments off the real line, an order that is a variable, and an order with rounding.
	requireEvalf(t, []string{"besselj(z,z)", "polylog(z,z/3)", "GammaInc(z,1+z)", "besselj(3*(z/z),z)", "besselk(1/3,z)", "zeta(3,z)", "bessely(z,2)", "besselj_zero(0,1)*z"},
		[]complex128{1.2 + 0.7i, -0.4 - 0.3i}, 1e-12)
	requireUnsupported(t, "compile", "HankelH1(0,z)", "--complex", "--vars", "z", "--points", writeTempText(t, "p.json", "[[1]]"))
}

// TestCompileComplexParts: re, im, arg and conj, alone and inside other functions, off and on the cuts.
func TestCompileComplexParts(t *testing.T) {
	points := append(complexArguments(rand.New(rand.NewSource(37)), 20), 0, -2, 2, 2i, -2i, 1.2+0.7i, -1e200, 1e-300i)
	requireEvalf(t, []string{
		"re(z)", "im(z)", "arg(z)", "conj(z)", "conjugate(z)", "Re(z)", "ARG(z)",
		"re(sqrt(z))", "im(log(z))", "conj(sqrt(z))", "sqrt(conj(z))", "arg(sqrt(z))", "arg(conj(z))", "arg(-z)",
		"log(conj(z))", "sqrt(z)*conj(sqrt(z))", "re(z)*i", "conj(z)/z", "z/conj(z)", "arg(im(z))",
		"piecewise(1,im(z)>0,2,re(z)<0,3)", "max(re(z),im(z))", "sign(im(z))", "floor(re(z))", "mod(re(z),2)",
		"heaviside(re(z))", "heaviside(im(z))", "1/im(z*conj(z))", "arg(z*conj(z))", "log(arg(z))",
	}, points, 1e-14)
	program := compiledAt(t, "arg(z)")
	if v := program.Eval([]complex128{0}); finiteComplex(v) {
		t.Errorf("arg(0) = %v, want no value", v)
	}
	if v := program.Eval([]complex128{-1}); v != math.Pi {
		t.Errorf("arg(-1) = %v, want pi", v)
	}
	// A real program does not know them.
	for _, name := range []string{"re", "im", "arg", "conj", "conjugate"} {
		requireUnsupported(t, "compile", name+"(x)", "--vars", "x", "--points", writeTempText(t, "p.json", "[[1]]"))
	}
}

// TestCompileComplexRealOnly: the functions of a real number have no value elsewhere, and floor and ceil take the real part.
func TestCompileComplexRealOnly(t *testing.T) {
	for _, expr := range []string{"max(z,1)", "min(1,z)", "sign(z)", "heaviside(z)", "round(z)", "trunc(z)", "frac(z)", "mod(z,2)", "mod(2,z)", "piecewise(1,z<1,2)", "piecewise(1,1<=z,2)"} {
		program := compiledAt(t, expr)
		if v := program.Eval([]complex128{0.4 + 1e-12i}); finiteComplex(v) {
			t.Errorf("%s at 0.4+1e-12i = %v, want no value", expr, v)
		}
		requireEvalf(t, []string{expr}, []complex128{0.4 + 0.7i, 0.4, -1.6, 2.5}, 1e-15)
	}
	requireEvalf(t, []string{"floor(z)", "ceil(z)", "ceiling(z)"}, []complex128{1.9 + 5i, -1.9 - 5i, 2 + 1i, 2, -0.5i}, 0)
}
