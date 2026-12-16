package polynomial

import (
	"math"
	"math/big"
	"testing"
)

// Ferratica-gfzjs: constant_enclosure.go proves two real constants DIFFERENT by disjoint
// outward-rounded enclosures. These tests pin the enclosures against reference digits and float64
// evaluation, and the "differ" verdict on pairs that the exact field test cannot separate.

func gfzjsParseExpr(t *testing.T, text string) fiv {
	t.Helper()
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		t.Fatalf("parse %q: %v", text, err)
	}
	enc, ok := constantEnclosure(parsed, nil, 96)
	if !ok {
		t.Fatalf("%q is not enclosed", text)
	}
	return enc
}

func gfzjsRefFloat(t *testing.T, digits string) *big.Float {
	t.Helper()
	f, _, err := big.ParseFloat(digits, 10, 400, big.ToNearestEven)
	if err != nil {
		t.Fatal(err)
	}
	return f
}

func TestGfzjsEnclosureReferenceDigits(t *testing.T) {
	for _, tc := range []struct{ expr, digits string }{
		{"pi", "3.14159265358979323846264338327950288419716939937510582097494459"},
		{"e", "2.71828182845904523536028747135266249775724709369995957496696763"},
		{"exp(1)", "2.71828182845904523536028747135266249775724709369995957496696763"},
		{"log(2)", "0.693147180559945309417232121458176568075500134360255254120680009"},
		{"ln(2)", "0.693147180559945309417232121458176568075500134360255254120680009"},
		{"sqrt(2)", "1.41421356237309504880168872420969807856967187537694807317667974"},
		{"cbrt(2)", "1.25992104989487316476721060727822835057025146470150798008197511"},
		{"atan(1)", "0.785398163397448309615660845819875721049292349843776455243736148"},
		{"sin(1)", "0.841470984807896506652502321630298999622563060798371065672751709"},
		{"cos(1)", "0.540302305868139717400936607442976603732310420617922227670097255"},
		{"tan(1)", "1.55740772465490223050697480745836017308725077238152003838394660"},
		{"sinh(1)", "1.17520119364380145688238185059560081515571798133409587022956541"},
		{"cosh(1)", "1.54308063481524377847790562075706168260152911236586370473740221"},
		{"tanh(1)", "0.761594155955764888119458282604793590412768597257936551596810501"},
		{"log(10)", "2.30258509299404568401799145468436420760110148862877297603332790"},
		{"2^(1/3)", "1.25992104989487316476721060727822835057025146470150798008197511"},
		{"2^sqrt(2)", "2.66514414269022518865029724987313984828406063419466836388538903"},
	} {
		enc := gfzjsParseExpr(t, tc.expr)
		ref := gfzjsRefFloat(t, tc.digits)
		if enc.lo.Cmp(ref) > 0 || enc.hi.Cmp(ref) < 0 {
			t.Errorf("%s: enclosure [%s, %s] does not contain %s", tc.expr, enc.lo.Text('g', 40), enc.hi.Text('g', 40), tc.digits)
		}
		width := new(big.Float).Sub(enc.hi, enc.lo)
		if width.Cmp(big.NewFloat(1e-20)) > 0 {
			t.Errorf("%s: enclosure width %s is far wider than the working precision", tc.expr, width.Text('g', 5))
		}
	}
}

// Randomised containment against float64: the enclosure must contain the float64 value up to its
// own rounding error, for expressions that combine every supported operation.
func TestGfzjsEnclosureContainsFloat64(t *testing.T) {
	type tc struct {
		expr string
		val  float64
	}
	for _, c := range []tc{
		// math.Pow(1.001, 1000) is 4e-13 off: 1.001 is not exact in float64. The exact value is
		// 1001^1000/1000^1000 = 2.716923932235892457383...
		{"(1+1/1000)^1000", 2.7169239322358925},
		{"exp(-30)", math.Exp(-30)},
		{"exp(50)", math.Exp(50)},
		{"log(1/1000)", math.Log(1.0 / 1000)},
		{"log(123456789)", math.Log(123456789)},
		{"sin(7)", math.Sin(7)},
		{"cos(-13/2)", math.Cos(-6.5)},
		{"sin(50)", math.Sin(50)},
		{"atan(1000)", math.Atan(1000)},
		{"atan(-3/7)", math.Atan(-3.0 / 7)},
		{"atan(1/10^6)", math.Atan(1e-6)},
		{"sqrt(3)*sqrt(3)", 3},
		{"sqrt(2)/2 - 1/sqrt(2)", 0},
		{"pi^2/6", math.Pi * math.Pi / 6},
		{"3^(2/5)", math.Pow(3, 0.4)},
		{"(2/3)^(-7/4)", math.Pow(2.0/3, -1.75)},
		{"2^pi", math.Pow(2, math.Pi)},
		{"tanh(-5)", math.Tanh(-5)},
		{"sinh(-3/2) + cosh(3/2)", math.Sinh(-1.5) + math.Cosh(1.5)},
		{"abs(sin(4))", math.Abs(math.Sin(4))},
		{"(-2)^3 + 2^(-2)", -7.75},
		{"1/(1+exp(-1/3))", 1 / (1 + math.Exp(-1.0/3))},
	} {
		enc := gfzjsParseExpr(t, c.expr)
		lo, _ := enc.lo.Float64()
		hi, _ := enc.hi.Float64()
		tol := 1e-13 * math.Max(1, math.Abs(c.val))
		if lo > c.val+tol || hi < c.val-tol {
			t.Errorf("%s: enclosure [%g, %g] misses the float64 value %g", c.expr, lo, hi, c.val)
		}
	}
}

func TestGfzjsEnclosureDifferVerdicts(t *testing.T) {
	type pair struct{ a, b string }
	for _, p := range []pair{
		// The constants of the bead's review: transcendentals the exact field test cannot separate.
		{"pi", "e"},
		{"pi/2", "e"},
		{"exp(1)", "2.718281828"},
		{"exp(1)", "2.7182818284590452"},
		{"pi", "3.14159265358979"},
		{"pi", "22/7"},
		{"log(2)", "log(3)"},
		{"log(2)", "0.693147"},
		// An algebraic number against a rational approximation 8e-17 away.
		{"1/sqrt(2)", "0.7071067811865476"},
		{"sqrt(2)", "1.4142135623730951"},
		// Values of functions at rational points against 0.
		{"sin(1)", "0"},
		{"cos(1)", "0"},
		{"atan(2)", "0"},
		{"cosh(1)", "0"},
		{"tan(1)", "1"},
		// Close but different.
		{"exp(1)+pi+log(2)", "pi+log(2)+exp(1)+1"},
		{"2^(1/3)", "63/50"},
		{"sqrt(2)+sqrt(3)", "sqrt(5+2*sqrt(6))+1/10^20"},
	} {
		a, err := parseStandaloneExpr(p.a)
		if err != nil {
			t.Fatal(err)
		}
		b, err := parseStandaloneExpr(p.b)
		if err != nil {
			t.Fatal(err)
		}
		if !constantsProvablyDiffer(a, b, nil) || !constantsProvablyDiffer(b, a, nil) {
			t.Errorf("%s vs %s: expected a certified difference", p.a, p.b)
		}
	}
}

// Equal values, and values the evaluator does not cover, must never be reported as different.
func TestGfzjsEnclosureNeverSeparatesEqualValues(t *testing.T) {
	type pair struct{ a, b string }
	for _, p := range []pair{
		{"atan(1)", "pi/4"},
		{"log(8)", "3*log(2)"},
		{"exp(2)", "exp(1)^2"},
		{"sqrt(12)", "2*sqrt(3)"},
		{"sqrt(3+2*sqrt(2))", "1+sqrt(2)"},
		{"cos(pi/3)", "1/2"},
		{"sin(pi)", "0"},
		{"tan(pi/4)", "1"},
		{"1/sqrt(2)", "sqrt(2)/2"},
		{"2^(1/2)", "sqrt(2)"},
		{"sinh(1)^2 - cosh(1)^2", "-1"},
		{"exp(log(7))", "7"},
		// Not covered: a complex principal value, a free symbol, a pole, a function outside the list.
		{"sqrt(-2)*sqrt(-3)", "-sqrt(6)"},
		{"a", "b"},
		{"tan(pi/2)", "1"},
		{"gamma(1/2)", "2"},
		{"(-8)^(1/3)", "1"},
	} {
		a, err := parseStandaloneExpr(p.a)
		if err != nil {
			t.Fatal(err)
		}
		b, err := parseStandaloneExpr(p.b)
		if err != nil {
			t.Fatal(err)
		}
		if constantsProvablyDiffer(a, b, nil) {
			t.Errorf("%s vs %s: reported different", p.a, p.b)
		}
	}
}

func TestGfzjsEnclosureEnvironmentAndLimits(t *testing.T) {
	parsed, err := parseStandaloneExpr("exp(-n) + 1/n")
	if err != nil {
		t.Fatal(err)
	}
	at := func(n int64) fiv {
		enc, ok := constantEnclosure(parsed, map[string]*big.Rat{"n": big.NewRat(n, 1)}, 96)
		if !ok {
			t.Fatalf("exp(-n)+1/n at %d is not enclosed", n)
		}
		return enc
	}
	if !at(1).disjointFrom(at(2)) {
		t.Errorf("exp(-n)+1/n takes different values at n = 1 and n = 2")
	}
	// Resource guards end in "not enclosed", never a long computation or a wrong enclosure.
	for _, text := range []string{"2^10000000", "exp(100000)", "sin(1000)", "7^(1/1000)", "2^(2^40)"} {
		parsed, err := parseStandaloneExpr(text)
		if err != nil {
			t.Fatal(err)
		}
		if _, ok := constantEnclosure(parsed, nil, 96); ok {
			t.Errorf("%s: expected the guard to decline", text)
		}
	}
}
