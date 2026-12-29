package polynomial

import (
	"errors"
	"fmt"
	"maps"
	"math"
	"math/big"
	"math/cmplx"
	"math/rand"
	"os"
	"regexp"
	"strings"
	"sync"
	"testing"
	"time"
)

func digitsAt(t *testing.T, expr string, point map[string]Coordinate, digits int) DigitsValue {
	t.Helper()
	ev, err := NewDigitsEvaluator(expr, "")
	if err != nil {
		t.Fatalf("%s: %v", expr, err)
	}
	return ev.Eval(point, digits)
}

// digitsFamilies are the functions of the evaluator, each as an expression in x with the arguments that random points
// replace: c is a complex number, r a real one, s a small real order, n an integer from -4 to 4.
var digitsFamilies = []struct {
	expr string
	size float64 // of the arguments x and y
}{
	{"exp(x)", 30}, {"log(x)", 30}, {"ln(x)", 30}, {"sqrt(x)", 30}, {"cbrt(x)", 30}, {"x^y", 4}, {"x^(1/3)", 4}, {"x^(-5/2)", 4}, {"x^7", 4},
	{"sin(x)", 30}, {"cos(x)", 30}, {"tan(x)", 30}, {"sec(x)", 30}, {"csc(x)", 30}, {"cot(x)", 30},
	{"sinh(x)", 30}, {"cosh(x)", 30}, {"tanh(x)", 30}, {"coth(x)", 30}, {"sech(x)", 30}, {"csch(x)", 30},
	{"arcsin(x)", 3}, {"arccos(x)", 3}, {"arctan(x)", 3}, {"arccot(x)", 3}, {"arcsec(x)", 3}, {"arccsc(x)", 3},
	{"arcsinh(x)", 3}, {"arccosh(x)", 3}, {"arctanh(x)", 3}, {"arccoth(x)", 3}, {"arcsech(x)", 3}, {"arccsch(x)", 3},
	{"erf(x)", 4}, {"erfc(x)", 4}, {"erfi(x)", 4}, {"FresnelS(x)", 4}, {"FresnelC(x)", 4},
	{"Ei(x)", 30}, {"li(x)", 10}, {"Si(x)", 30}, {"Ci(x)", 30}, {"Shi(x)", 30}, {"Chi(x)", 30},
	{"gamma(x)", 20}, {"loggamma(x)", 20}, {"digamma(x)", 20}, {"factorial(x)", 20}, {"lambertw(x)", 20}, {"dilog(x)", 4},
	{"zeta(x)", 15}, {"zeta(s,x)", 5}, {"zeta(x,y)", 4}, {"polylog(n,x)", 4}, {"polylog(s,x)", 4}, {"psi(n,x)", 8},
	{"Ei(n,x)", 10}, {"Ei(s,x)", 10}, {"GammaInc(n,x)", 10}, {"GammaInc(s,x)", 10}, {"GAMMA(s,x)", 10},
	{"besselj(n,x)", 20}, {"bessely(n,x)", 20}, {"besseli(n,x)", 20}, {"besselk(n,x)", 20},
	{"besselj(s,x)", 20}, {"bessely(s,x)", 20}, {"besseli(1/3,x)", 20}, {"besselk(1/3,x)", 20}, {"besselj(x,y)", 5},
	{"binomial(x,y)", 5}, {"binomial(x,3)", 5}, {"atan2(r,q)", 5}, {"omega(7,3)*x", 5},
	{"EllipticF(x,r)", 4}, {"EllipticE(x,r)", 4}, {"EllipticPi(q,x,r)", 4}, {"EllipticF(x,y)", 2}, {"EllipticE(x,y)", 2},
	{"EllipticPi(z,x,y)", 2}, {"EllipticF(arcsin(x),r)", 3}, {"EllipticE(arcsin(x),r)", 3}, {"EllipticPi(q,arcsin(x),r)", 3},
	{"Hypergeometric1F1(s,1/3,x)", 20}, {"Hypergeometric2F1(1/2,1/3,4/3,x)", 5}, {"Hypergeometric2F1(s,1/3,7/5,x)", 5},
	{"HypergeometricPFQ([1/2,1/2,1],[3/2,3/2],x)", 5}, {"HypergeometricPFQ([1/2,1/2],[3/2,3/2],x)", 20}, {"HypergeometricPFQ([],[3/2],x)", 20},
	{"AppellF1(1/2,1/3,1/4,3/2,x,y)", 3}, {"AppellF1(1/3,-1/2,1/2,4/3,x,-x)", 3},
	{"Cl_2(x)", 9}, {"Ti_2(x)", 4}, {"harmonic(x)", 9}, {"beta(x,y)", 5}, {"EllipticK(x)", 4}, {"EllipticE(x)", 4}, {"EllipticPi(q,x)", 4},
	{"airy_ai(x)", 30}, {"airy_bi(x)", 30}, {"airy_ai_prime(x)", 30}, {"airy_bi_prime(x)", 30}, {"airy_ai(x)", 90}, {"airy_bi_prime(x)", 90},
	{"erfinv(r)", 1}, {"inverfc(r)", 2}, {"lambertw(n,x)", 5}, {"struve_h(n,x)", 20}, {"struve_h(s,x)", 20},
	{"jacobi_sn(x,r)", 3}, {"jacobi_cn(x,y)", 3}, {"jacobi_dn(x,y)", 3},
	{"legendre_p(n,x)", 4}, {"legendre_p(s,x)", 4}, {"hermite_h(n,x)", 4}, {"hermite_h(s,x)", 4}, {"chebyshev_t(s,x)", 4}, {"chebyshev_u(n,x)", 4},
	{"laguerre_l(n,x)", 9}, {"laguerre_l(s,r,x)", 9}, {"gegenbauer_c(n,r,x)", 4}, {"jacobi_p(3,r,q,x)", 4},
	{"floor(r)+ceiling(q)+round(r)+trunc(q)+frac(r)+mod(r,q)", 9}, {"abs(x)", 9}, {"sign(r)+max(r,q)+min(r,q)+heaviside(r)", 9},
}

// digitsPoint draws the arguments. Some are real, some on the lines and at the numbers where a function changes its
// branch.
func digitsPoint(rng *rand.Rand, size float64) map[string]complex128 {
	onLine := func(size float64) float64 {
		if rng.Intn(6) == 0 {
			return float64(rng.Intn(7)-3) / 2
		}
		return size * (2*rng.Float64() - 1)
	}
	number := func() complex128 {
		switch rng.Intn(5) {
		case 0, 1:
			return complex(onLine(size), 0)
		case 2:
			return complex(0, onLine(size))
		}
		return complex(onLine(size), onLine(size))
	}
	return map[string]complex128{
		"x": number(), "y": number(), "z": number(), "r": complex(onLine(size), 0), "q": complex(onLine(size), 0),
		"s": complex(onLine(3), 0), "n": complex(float64(rng.Intn(9)-4), 0),
	}
}

func coordinates(t *testing.T, point map[string]complex128) map[string]Coordinate {
	t.Helper()
	out := map[string]Coordinate{}
	for name, z := range point {
		c, err := FloatCoordinate(z)
		if err != nil {
			t.Fatal(err)
		}
		out[name] = c
	}
	return out
}

// sameDigits reports that the first n significant digits of two printed numbers agree, the longer one being rounded
// to the length of the shorter.
func sameDigits(short, long string, n, printed int) bool {
	if n == 0 {
		return true
	}
	x, _, err := big.ParseFloat(long, 10, 600, big.ToNearestEven)
	if err != nil {
		return false
	}
	rounded := FormatAnswerValue(x, printed)
	mantissa := func(s string) (string, string) {
		m, e, _ := strings.Cut(s, "e")
		return m, e
	}
	a, ea := mantissa(short)
	b, eb := mantissa(rounded)
	keep := n
	for _, r := range a {
		if r == '-' || r == '.' {
			keep++
		}
	}
	return ea == eb && a[:min(keep, len(a))] == b[:min(keep, len(b))]
}

// TestDigitsAreCertain evaluates every function at random real and complex points to 30 digits and to 60: no digit
// that is counted as certain may differ. The values must also be those of AnswerEvaluator, whose conventions the
// evaluator keeps, up to the accuracy of the float64 kernels there.
func TestDigitsAreCertain(t *testing.T) {
	points := 12
	if os.Getenv("BL_SLOW_TESTS") == "1" {
		points = 100
	}
	var wg sync.WaitGroup
	gate := make(chan struct{}, 8)
	for _, family := range digitsFamilies {
		wg.Add(1)
		go func() {
			defer wg.Done()
			gate <- struct{}{}
			defer func() { <-gate }()
			h := int64(0)
			for _, r := range family.expr {
				h = h*31 + int64(r)
			}
			rng := rand.New(rand.NewSource(h))
			ev, err := NewDigitsEvaluator(family.expr, "")
			if err != nil {
				t.Errorf("%s: %v", family.expr, err)
				return
			}
			old, _ := NewAnswerEvaluator(family.expr, "")
			old.EvaluateSteps()
			// AnswerEvaluator's sign on some cuts depends on the symbols that the expression does not use
			used := map[string]bool{}
			for _, name := range regexp.MustCompile(`\w+`).FindAllString(family.expr, -1) {
				used[name] = true
			}
			started := time.Now()
			values, full, undecided, compared, reasons := 0, 0, 0, 0, map[string]int{}
			for range points {
				floats := digitsPoint(rng, family.size)
				maps.DeleteFunc(floats, func(name string, _ complex128) bool { return !used[name] })
				point := coordinates(t, floats)
				short, long := ev.Eval(point, 30), ev.Eval(point, 60)
				where := fmt.Sprintf("%s at %v", family.expr, floats)
				if short.Kind != long.Kind {
					t.Errorf("%s: %+v, but to 60 digits %+v", where, short, long)
					continue
				}
				reference := old.Eval(floats)
				if family.expr == "psi(n,x)" && real(floats["n"]) < -2 {
					// the float64 kernel loses digits there: at n = -4, x = -3.55-0.5*i it has three
					reference.Err = "not accurate"
				}
				if short.Err != "" {
					reasons[short.Err]++
					if reference.Err == "" && short.Kind != ValueUndefined {
						t.Errorf("%s: %s, but %v before", where, short.Err, reference)
					}
					if reference.Err == "" && reference.Re.MantExp(nil) < 60 {
						t.Errorf("%s: %s, but %v %v before", where, short.Err, reference.Re.Text('g', 20), reference.Im.Text('g', 20))
					}
					continue
				}
				values++
				if short.Digits == 30 && long.Digits == 60 {
					full++
				} else if name, _, _ := strings.Cut(family.expr, "("); name == "EllipticPi" && short.Digits == 0 && (floats["r"] == 0 || floats["y"] == 0) {
					// for m = 0 the principal value of the complete integral is 0 when n > 1, which is not proved
					undecided++
				} else {
					t.Errorf("%s: only %d and %d digits of %s %s", where, short.Digits, long.Digits, long.Re, long.Im)
				}
				for _, p := range [][2]string{{short.Re, long.Re}, {short.Im, long.Im}} {
					if (p[0] == "0.0") != (p[1] == "0.0") || p[0] != "0.0" && !sameDigits(p[0], p[1], short.Digits, 30) {
						t.Errorf("%s: %s with %d digits, but to 60 digits %s", where, p[0], short.Digits, p[1])
					}
				}
				if reference.Err != "" {
					continue
				}
				compared++
				var re, im float64
				fmt.Sscan(long.Re, &re)
				fmt.Sscan(long.Im, &im)
				rr, _ := reference.Re.Float64()
				ri, _ := reference.Im.Float64()
				if gap := cmplx.Abs(complex(re-rr, im-ri)); !(gap <= 1e-8*(1+cmplx.Abs(complex(re, im)))) && !math.IsInf(re, 0) {
					t.Errorf("%s: %s %s, but %v %v before", where, long.Re, long.Im, rr, ri)
				}
			}
			t.Logf("%-52s %3d values, %3d in full, %d undecided, %3d compared, %6.2fs %v", family.expr, values, full, undecided, compared, time.Since(started).Seconds(), reasons)
		}()
	}
	wg.Wait()
}

// TestDigitsTables are the values that evalf got wrong before it counted digits, and those it could not read.
func TestDigitsTables(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		digits int
		re     string
		im     string
	}{
		{"exp(pi*sqrt(163))", 40, "2.625374126407687439999999999992500725972e+17", "0.0"},
		{"factorial(5)", 25, "1.200000000000000000000000e+02", "0.0"},
		{"factorial(5)/7", 25, "1.714285714285714285714286e+01", "0.0"},
		{"EulerGamma", 25, "5.772156649015328606065121e-01", "0.0"},
		{"digamma(1)", 25, "-5.772156649015328606065121e-01", "0.0"},
		{"sin(10^22)", 25, "-8.522008497671888017727059e-01", "0.0"},
		{"exp(-10^6)", 10, "3.296831478e-434295", "0.0"},
		{"exp(-1000)", 25, "5.075958897549456765291809e-435", "0.0"},
		{"sin(pi)", 25, "0.0", "0.0"},
		{"binomial(5, 2)", 25, "1.000000000000000000000000e+01", "0.0"},
		{"binomial(-3, 2)", 5, "6.0000e+00", "0.0"},
		{"binomial(3, 3/2+2*i)", 5, "1.9251e+01", "0.0"},
		{"binomial(7, 9)", 5, "0.0", "0.0"},
		{"binomial(-3, -2)", 0, "", ""},
		{"atan2(1, 2)", 25, "4.636476090008061162142562e-01", "0.0"},
		{"atan2(-1, -1)", 10, "-2.356194490e+00", "0.0"},
		{"atan2(0, 0)", 0, "", ""},
		{"zeta(3)", 25, "1.202056903159594285399738e+00", "0.0"},
		{"besselj(0, 1)", 25, "7.651976865579665514497175e-01", "0.0"},
		{"100!", 25, "9.332621544394415268169924e+157", "0.0"},
		{"100! - factorial(100)", 25, "0.0", "0.0"},
		{"sqrt(2)^2-2", 25, "0.0", "0.0"},
		{"sin(1)^2+cos(1)^2-1", 25, "0.0", "0.0"},
		{"zeta(2)-pi^2/6", 25, "0.0", "0.0"},
		{"exp(i*pi)", 25, "-1.000000000000000000000000e+00", "0.0"},
		{"log(-2)", 12, "6.93147180560e-01", "3.14159265359e+00"},
		{"tan(pi/2)", 0, "", ""},
		{"1/(sqrt(2)^2-2)", 0, "", ""},
		{"1/sin(pi)", 0, "", ""},
		{"gamma(-3)", 0, "", ""},
		{"zeta(1)", 0, "", ""},
		{"log(0)", 0, "", ""},
		{"oo", 0, "", ""},
		{"-oo", 0, "", ""},
	} {
		v := digitsAt(t, tc.expr, nil, max(tc.digits, 1))
		if tc.digits == 0 {
			if v.Kind != ValueUndefined || v.Err == "" {
				t.Errorf("%s: %+v, want no value", tc.expr, v)
			}
			continue
		}
		if v.Re != tc.re || v.Im != tc.im || v.Digits != tc.digits {
			t.Errorf("%s: %+v, want %s %s", tc.expr, v, tc.re, tc.im)
		}
	}
	for expr, sign := range map[string]string{"oo": "infinite: oo", "-oo": "infinite: -oo"} {
		if v := digitsAt(t, expr, nil, 25); !strings.Contains(v.Err, sign) {
			t.Errorf("%s: %q", expr, v.Err)
		}
	}
}

// TestDigitsReferences compares 40 digits with the values of Maxima 5's bfloat functions.
func TestDigitsReferences(t *testing.T) {
	for expr, want := range map[string]string{
		"zeta(3)":                 "1.202056903159594285399738161511449990765e+00",
		"gamma(1/3)":              "2.678938534707747633655692940974677644129e+00",
		"GammaInc(-2,3)":          "9.922940617803028196567711754267585151611e-04",
		"erfc(5)":                 "1.537459794428034850188343485383378890118e-12",
		"psi(2,1/3)":              "-5.512212239940160755245575595481501856907e+01",
		"EllipticF(1,1/3)":        "1.051522435638081019540908159661952379702e+00",
		"EllipticE(1,1/3)":        "9.526594143223039834784904535564182948429e-01",
		"EllipticPi(1/4,1,1/3)":   "1.135542527345145804974356935198913730142e+00",
		"EllipticF(pi/2,1/2)":     "1.854074677301371918433850347195260046218e+00",
		"Ei(1)":                   "1.895117816355936755466520934331634269017e+00",
		"Ci(2)":                   "4.229808287748649956985651531982558941357e-01",
		"polylog(2,1/2)":          "5.822405264650125059026563201596801087442e-01",
		"polylog(3,1/2)":          "5.372131936080402009406232255949658266704e-01",
		"lambertw(1)":             "5.671432904097838729999686622103555497538e-01",
		"hyp2f1(1/2,1/3,5/4,1/2)": "1.08837484432358950936626427727025799276e+00",
		"hypergeometricPFQ([1/2,1/3,1/4],[5/4,7/5],-1/2)": "9.892541064464375411615983142621981004579e-01",
		"loggamma(5/2)": "2.846828704729191596324946696827019243201e-01",
	} {
		v := digitsAt(t, expr, nil, 40)
		// the last digit of the references is not rounded
		if v.Digits != 40 || v.Im != "0.0" || !sameDigits(want, v.Re, 37, 38) {
			t.Errorf("%s: %+v, want %s", expr, v, want)
		}
	}
	// the imaginary part of the incomplete gamma function on its cut
	if v := digitsAt(t, "GammaInc(1/3,-2)", nil, 40); !strings.HasPrefix(v.Im, "-6.52430069887195464647279478464185592154") {
		t.Errorf("GammaInc(1/3,-2): %+v", v)
	}
}

// TestDigitsBesideLambertCut takes W_0 just above and just below its cut (-inf, -1/e], where log(1+z) is almost real and
// an iteration that starts there finds no root. The values at -1/2 are those of mpmath; the others must be the conjugates
// of each other, with the sign of Im z.
func TestDigitsBesideLambertCut(t *testing.T) {
	for _, sign := range []string{"", "-"} {
		v := digitsAt(t, "lambertw(-1/2"+map[string]string{"": "+", "-": "-"}[sign]+"10^(-40)*i)", nil, 30)
		if v.Digits != 30 || v.Re != "-7.94023632344689367963015321901e-01" || v.Im != sign+"7.70111750510379109681313077405e-01" {
			t.Errorf("Im z = %s10^(-40): %+v", sign, v)
		}
	}
	for _, re := range []string{"-0.37", "-0.4", "-0.7", "-1", "-1.6", "-2.5", "-2.99", "-3.01", "-20"} {
		for _, im := range []string{"0.1", "1e-3", "1e-9", "1e-17", "1e-22", "1e-40", "1e-90"} {
			at := func(im string) DigitsValue {
				c, err := ReadCoordinate(re, im)
				if err != nil {
					t.Fatal(err)
				}
				return digitsAt(t, "lambertw(x)", map[string]Coordinate{"x": c}, 30)
			}
			above, below := at(im), at("-"+im)
			if above.Digits != 30 || below.Digits != 30 || above.Re != below.Re || "-"+above.Im != below.Im {
				t.Errorf("%s, %s: %+v above the cut, %+v below", re, im, above, below)
			}
		}
	}
}

// TestDigitsMaxOfOne: the largest or smallest of one number is that number, real or not.
func TestDigitsMaxOfOne(t *testing.T) {
	for _, name := range []string{"max", "min"} {
		if v := digitsAt(t, name+"(2+i)", nil, 5); v.Re != "2.0000e+00" || v.Im != "1.0000e+00" || v.Digits != 5 {
			t.Errorf("%s(2+i): %+v", name, v)
		}
		if v := digitsAt(t, name+"(2+i,1)", nil, 5); v.Err == "" {
			t.Errorf("%s(2+i,1): %+v, want no value", name, v)
		}
	}
}

// TestDigitsOnCutInside: where an operand was evaluated on a branch cut, an expression that looks like its own conjugate
// need not be real. This holds for exact powers, for functions with real values and for max and min of one argument.
func TestDigitsOnCutInside(t *testing.T) {
	for expr, want := range map[string][2]string{
		"max(sqrt(-2))":      {"0.0", "1.4142e+00"},
		"min(log(-2))":       {"6.9315e-01", "3.1416e+00"},
		"max(min(log(-2)))":  {"6.9315e-01", "3.1416e+00"},
		"1+max((-8)^(1/3))":  {"2.0000e+00", "1.7321e+00"},
		"max(sqrt(-2)^2)":    {"-2.0000e+00", "0.0"},
		"max(log(2))":        {"6.9315e-01", "0.0"},
		"max(sqrt(-2)*i)":    {"-1.4142e+00", "0.0"},
		"exp(min(sqrt(-2)))": {"1.5594e-01", "9.8777e-01"},
		"sqrt(-4)^3*sqrt(2)": {"0.0", "-1.1314e+01"},
		"sqrt(-4)^3+sqrt(2)": {"1.4142e+00", "-8.0000e+00"},
		"i*atan2(-i*log(-1),1)-i*atan2(i*log(-1),1)":                  {"0.0", "2.5253e+00"},
		"i*max(-i*log(-1),1)-i*max(i*log(-1),1)":                      {"0.0", "2.1416e+00"},
		"i*sign(-i*log(-1))*pi-i*sign(i*log(-1))*pi":                  {"0.0", "6.2832e+00"},
		"i*(log(-2)-log(2)-i*pi)^(1/2)-i*(log(-2)-log(2)+i*pi)^(1/2)": {"1.7725e+00", "-1.7725e+00"},
	} {
		if v := digitsAt(t, expr, nil, 5); v.Re != want[0] || v.Im != want[1] || v.Digits != 5 {
			t.Errorf("%s: %+v, want %v", expr, v, want)
		}
	}
}

// TestDigitsPowerOfHiddenZero: a base that is proved to be 0 has the powers of a written 0.
func TestDigitsPowerOfHiddenZero(t *testing.T) {
	for _, zero := range []string{"0", "(sqrt(2)^2-2)", "(sin(1)^2+cos(1)^2-1)"} {
		for exponent, want := range map[string]string{
			"1/2": "0.0", "pi": "0.0", "(1/2+i)": "0.0", "(pi-3)": "0.0",
			"0": "1.0000e+00", "(sqrt(3)^2-3)": "1.0000e+00",
			"(-1/2)": "", "(-pi)": "", "(-2)": "", "(-1/2+i)": "", "i": "", "(3-pi)": "", "(sqrt(3)^2-4)": "",
		} {
			expr := zero + "^" + exponent
			v := digitsAt(t, expr, nil, 5)
			if want == "" {
				if !strings.HasPrefix(v.Err, "undefined: ") {
					t.Errorf("%s: %+v, want an undefined value", expr, v)
				}
			} else if v.Re != want || v.Im != "0.0" || v.Digits != 5 {
				t.Errorf("%s: %+v, want %s", expr, v, want)
			}
		}
	}
}

// TestDigitsMany asks for 1000 digits and compares them with 1050 of the same number.
func TestDigitsMany(t *testing.T) {
	for _, expr := range []string{"pi", "exp(1)", "log(2)", "sqrt(2)", "EulerGamma", "sin(10^22)", "gamma(1/3)", "zeta(3)",
		"besselj(0,1)", "polylog(3,1/2)", "EllipticF(1,1/3)", "erf(1)", "lambertw(1)", "arctan(1/2+i)"} {
		t.Run(expr, func(t *testing.T) {
			t.Parallel()
			v, more := digitsAt(t, expr, nil, 1000), digitsAt(t, expr, nil, 1050)
			if v.Digits != 1000 || more.Digits != 1050 {
				t.Fatalf("%d and %d digits", v.Digits, more.Digits)
			}
			mantissa := func(s string) string { m, _, _ := strings.Cut(s, "e"); return m }
			if a, b := mantissa(v.Re), mantissa(more.Re); len(a) < 1001 || a[:990] != b[:990] {
				t.Errorf("%s\n%s", a, b)
			}
		})
	}
	if v := digitsAt(t, "2/3", nil, 1); v.Re != "7e-01" || v.Digits != 1 {
		t.Errorf("2/3 to one digit: %+v", v)
	}
}

// TestDigitsUndecided: a number that no precision tells from 0 and that is not proved to be 0 has no certain digit, and
// as a denominator it gives no value.
func TestDigitsUndecided(t *testing.T) {
	const zero = "sqrt(3-2*sqrt(2))-sqrt(2)+1"
	if v := digitsAt(t, zero, nil, 25); v.Err != "" || v.Re != "0.0" || v.Im != "0.0" || v.Digits != 25 { // proved to be 0
		t.Errorf("%s: %+v", zero, v)
	}
	if v := digitsAt(t, "1/("+zero+")", nil, 25); v.Err == "" {
		t.Errorf("1/0: %+v", v)
	}
	for expr, kind := range map[string]ValueKind{"x+1": ValueUnbound, "foo(2)": ValueUnsupported, "exp(10^10)": ValueUnsupported,
		"exp(-10^12)": ValueUnsupported, "psi(1/2,3)": ValueUnsupported, "gamma(2,3)": ValueUnsupported} {
		if v := digitsAt(t, expr, nil, 25); v.Kind != kind || v.Err == "" || v.Re != "" {
			t.Errorf("%s: %+v", expr, v)
		}
	}
}

// TestDigitsCoordinates: a coordinate in text form is the number that it writes, a float64 the number that it is.
func TestDigitsCoordinates(t *testing.T) {
	read := func(re, im string) map[string]Coordinate {
		c, err := ReadCoordinate(re, im)
		if err != nil {
			t.Fatalf("%q %q: %v", re, im, err)
		}
		return map[string]Coordinate{"x": c}
	}
	for _, tc := range []struct{ expr, re, im, wantRe, wantIm string }{
		{"x", "1/3", "", "3.333333333333333333333333e-01", "0.0"},
		{"x-pi", "pi", "", "0.0", "0.0"},
		{"10*x-1", "0.1", "", "0.0", "0.0"},
		{"x*10^7", "1e-7", "", "1.000000000000000000000000e+00", "0.0"},
		{"x", "-2.5E3", "", "-2.500000000000000000000000e+03", "0.0"},
		{"x^2", "0", "sqrt(2)", "-2.000000000000000000000000e+00", "0.0"},
		{"x", "1/2", "-1/3", "5.000000000000000000000000e-01", "-3.333333333333333333333333e-01"},
	} {
		if ev, err := NewDigitsEvaluator(tc.expr, ""); err != nil {
			t.Error(err)
		} else if v := ev.Eval(read(tc.re, tc.im), 25); v.Re != tc.wantRe || v.Im != tc.wantIm || v.Digits != 25 {
			t.Errorf("%s at %q %q: %+v", tc.expr, tc.re, tc.im, v)
		}
	}
	for _, bad := range []string{"one", "", "x+1", "2+*", "0x10", "1_000"} {
		if c, err := ReadCoordinate(bad, ""); err == nil {
			t.Errorf("%q was read as %v", bad, c)
		}
	}
	for _, infinite := range []string{"oo", "-inf", "nan"} {
		if _, err := ReadCoordinate(infinite, ""); !errors.Is(err, ErrNotFinite) {
			t.Errorf("%q: %v", infinite, err)
		}
	}
	tenth, _ := FloatCoordinate(0.1)
	if ev, err := NewDigitsEvaluator("10*x-1", ""); err != nil {
		t.Error(err)
	} else if v := ev.Eval(map[string]Coordinate{"x": tenth}, 5); v.Re != "5.5511e-17" {
		t.Errorf("10*x-1 at the float64 0.1: %+v", v)
	}
}
