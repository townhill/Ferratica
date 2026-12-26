package f64eval

import (
	"errors"
	"math"
	"math/big"
	"math/rand"
	"strconv"
	"strings"
	"testing"
)

// TestCorrectlyRoundedSinCos: the double-double fast path agrees with the big.Float path, which
// reduces exactly and sums the series at 320 bits, on random arguments of every size, on the
// arguments closest to multiples of pi/2 (where the reduction cancels), and on the special values.
func TestCorrectlyRoundedSinCos(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	var args []float64
	for i := 0; i < 20000; i++ {
		args = append(args, (rng.Float64()*2-1)*math.Pi/4, (rng.Float64()*2-1)*30)
	}
	for i := 0; i < 3000; i++ {
		args = append(args, math.Ldexp(rng.Float64()*2-1, rng.Intn(80)-40))
	}
	for k := int64(1); k < 2000; k += 7 {
		near := float64(k) * math.Pi / 2
		for _, x := range []float64{near, math.Nextafter(near, 0), math.Nextafter(near, math.Inf(1))} {
			args = append(args, x, -x)
		}
	}
	args = append(args, 1e6, -7.5e5, 0x1p20-1, 0x1p-27, -0x1p-27, 0x1p-26, 1e-300, 5e-324, 1, 2, 3, math.Pi, math.Pi/2)
	for _, x := range args {
		for _, wantCos := range []bool{false, true} {
			got, want := crSinCos(x, wantCos), crSinCosSlow(x, wantCos)
			if got != want && !(math.IsNaN(got) && math.IsNaN(want)) {
				t.Fatalf("x = %v (cos %v): fast path %v, big.Float %v", x, wantCos, got, want)
			}
		}
	}
	// Beyond the Cody-Waite range the slow path is the value; check it against identities.
	for _, x := range []float64{0x1p20, 1e10, 1e22, 1e300, math.MaxFloat64} {
		s, c := Sin(x), Cos(x)
		if math.Abs(s*s+c*c-1) > 4e-16 {
			t.Errorf("sin^2 + cos^2 at %v: %v", x, s*s+c*c)
		}
	}
	// 1e22 is exactly representable, and sin(1e22) = -0.8522008497671888... (a classic test).
	if got := Sin(1e22); got != -0.8522008497671888 {
		t.Errorf("sin(1e22) = %v", got)
	}
	if got := Sin(math.Copysign(0, -1)); got != 0 || !math.Signbit(got) {
		t.Errorf("sin(-0) = %v, want -0", got)
	}
	for _, x := range []float64{math.NaN(), math.Inf(1), math.Inf(-1)} {
		if !math.IsNaN(Sin(x)) || !math.IsNaN(Cos(x)) {
			t.Errorf("sin and cos of %v are NaN", x)
		}
	}
}

// TestCorrectlyRoundedSinCosAgainstSeries checks a few values against the series at 600 bits
// computed here from an independently reduced argument.
func TestCorrectlyRoundedSinCosAgainstSeries(t *testing.T) {
	for _, x := range []float64{0.5, 1, 1.5, 2.5, 10, 100, -31.25, 1234.5678} {
		bx := new(big.Float).SetPrec(600).SetFloat64(x)
		twoPi := new(big.Float).SetPrec(600).Mul(bigPi(600), big.NewFloat(2))
		q, _ := new(big.Float).SetPrec(600).Quo(bx, twoPi).Int(nil)
		r := new(big.Float).SetPrec(600).Sub(bx, new(big.Float).SetPrec(600).Mul(new(big.Float).SetPrec(600).SetInt(q), twoPi))
		s, _ := bigSinCosSeries(r, false, 600).Float64()
		c, _ := bigSinCosSeries(r, true, 600).Float64()
		if Sin(x) != s || Cos(x) != c {
			t.Errorf("x = %v: sin %v cos %v, series %v %v", x, Sin(x), Cos(x), s, c)
		}
	}
}

// node is a random expression tree with its own evaluator, independent of the parser.
type node struct {
	op          byte // + - * or 's' (sin), 'c' (cos), or 0 for a leaf
	leaf        string
	left, right *node
}

var testAtoms = []string{"x", "y", "z", "a", "b", "c", "1", "2", "3"}

func randomTree(rng *rand.Rand, leaves int) *node {
	if leaves == 1 {
		return &node{leaf: testAtoms[rng.Intn(len(testAtoms))]}
	}
	k := 1 + rng.Intn(leaves-1)
	n := &node{op: "+-*"[rng.Intn(3)], left: randomTree(rng, k), right: randomTree(rng, leaves-k)}
	if rng.Intn(4) == 0 {
		return &node{op: "sc"[rng.Intn(2)], left: n}
	}
	return n
}

func (n *node) text(b *strings.Builder) {
	switch n.op {
	case 0:
		b.WriteString(n.leaf)
	case 's', 'c':
		b.WriteString(map[byte]string{'s': "sin(", 'c': "cos("}[n.op])
		n.left.text(b)
		b.WriteByte(')')
	default:
		b.WriteByte('(')
		n.left.text(b)
		b.WriteByte(n.op)
		n.right.text(b)
		b.WriteByte(')')
	}
}

func (n *node) eval(p map[string]float64) float64 {
	switch n.op {
	case 0:
		if v, ok := p[n.leaf]; ok {
			return v
		}
		return float64(n.leaf[0] - '0')
	case 's':
		return Sin(n.left.eval(p))
	case 'c':
		return Cos(n.left.eval(p))
	case '+':
		return n.left.eval(p) + n.right.eval(p)
	case '-':
		return n.left.eval(p) - n.right.eval(p)
	}
	return n.left.eval(p) * n.right.eval(p)
}

// TestProgramMatchesTreeWalk: the compiled program gives, bit for bit, the value of a direct
// double evaluation of the tree, at every point.
func TestProgramMatchesTreeWalk(t *testing.T) {
	vars := []string{"x", "y", "z", "a", "b", "c"}
	rng := rand.New(rand.NewSource(2))
	for _, leaves := range []int{1, 2, 7, 100, 3000} {
		tree := randomTree(rng, leaves)
		var b strings.Builder
		tree.text(&b)
		prog, err := CompileString(b.String(), vars)
		if err != nil {
			t.Fatalf("%d leaves: %v", leaves, err)
		}
		for i := 0; i < 50; i++ {
			args := make([]float64, len(vars))
			p := map[string]float64{}
			for j, v := range vars {
				args[j] = rng.Float64()*4 - 2
				p[v] = args[j]
			}
			got, want := prog.Eval(args), tree.eval(p)
			if got != want && !(math.IsNaN(got) && math.IsNaN(want)) {
				t.Fatalf("%d leaves, point %v: program %v, tree %v", leaves, args, got, want)
			}
		}
	}
}

func TestProgramFunctionsAndConstants(t *testing.T) {
	pi, e := math.Pi, math.E
	piPlusE := pi + e
	for _, tc := range []struct {
		expr string
		args []float64
		want float64
	}{
		{"x^2 + 3*x - 1", []float64{2}, 9},
		{"-x/4", []float64{2}, -0.5},
		{"sqrt(x)", []float64{-1}, math.NaN()},
		{"log(x)", []float64{-1}, math.NaN()},
		{"cbrt(x)", []float64{-8}, math.NaN()}, // the principal cube root of -8 is not real
		{"cbrt(x)", []float64{8}, 2},
		{"x^(1/2)", []float64{-4}, math.NaN()},
		{"x^3", []float64{-2}, -8},
		{"arcsin(x)", []float64{2}, math.NaN()},
		{"1/x", []float64{0}, math.Inf(1)},
		{"pi + e", []float64{0}, piPlusE}, // a float64 sum, not Go's exact constant sum
		{"EXP(x)", []float64{1}, math.E},
		{"acoth(x)", []float64{2}, math.Atanh(0.5)},
		{"asech(x)", []float64{0.5}, math.Acosh(2)},
		{"sin(2)*x", []float64{1}, Sin(2)}, // folded at compile time, same value
		{"2^10", []float64{0}, 1024},
		// A value that is not real stays NaN through ^, where math.Pow(NaN, 0) = math.Pow(1, NaN) = 1,
		// in a call and when folded.
		{"sqrt(x)^0", []float64{-1}, math.NaN()},
		{"1^log(x)", []float64{-1}, math.NaN()},
		{"x^sqrt(x)", []float64{-1}, math.NaN()},
		{"sqrt(-1)^0 + x", []float64{0}, math.NaN()},
		{"1^log(-1) + x", []float64{0}, math.NaN()},
		{"x^0", []float64{3}, 1},
		{"1^x", []float64{1e300}, 1},
	} {
		prog, err := CompileString(tc.expr, []string{"x"})
		if err != nil {
			t.Fatalf("%s: %v", tc.expr, err)
		}
		got := prog.Eval(tc.args)
		if got != tc.want && !(math.IsNaN(got) && math.IsNaN(tc.want)) {
			t.Errorf("%s at %v: %v, want %v", tc.expr, tc.args, got, tc.want)
		}
	}
	// A constant expression folds to one instruction.
	if prog, err := CompileString("(1+2)*sin(3)-2^0.5", nil); err != nil || prog.Len() != 1 {
		t.Errorf("constant folding: %v, %d instructions", err, prog.Len())
	}
}

// TestKernelsOnRepresentableValues: every value that is representable comes back, never an
// infinity, a zero or a wrong number caused by an intermediate result or by Go's math package
// (realLog, realPow, realExp and the hyperbolic kernels say where it fails). Each case is checked
// against something the kernel does not compute: scaled products in the normal range, math.Log2
// (exact on subnormals, unlike math.Log), the formulas used before, or identities.
func TestKernelsOnRepresentableValues(t *testing.T) {
	eval := func(expr string, x float64) float64 {
		t.Helper()
		prog, err := CompileString(expr, []string{"x"})
		if err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		return prog.Eval([]float64{x})
	}
	// near: |got - want| <= rel |want| + abs. A reference that is not finite would make the check
	// pass whatever got is, so it fails instead.
	near := func(what string, got, want, rel, abs float64) {
		t.Helper()
		if math.IsInf(want, 0) || math.IsNaN(want) {
			t.Fatalf("%s: the reference %v is not finite", what, want)
		}
		if !(math.Abs(got-want) <= rel*math.Abs(want)+abs) {
			t.Errorf("%s = %.17g, want %.17g", what, got, want)
		}
	}
	ln := func(x float64) float64 { return math.Log2(x) * math.Ln2 }

	// log of a subnormal, and x^y for a subnormal base.
	for _, x := range []float64{4.06e-313, 1e-310, 0x1p-1023, math.SmallestNonzeroFloat64} {
		name := strconv.FormatFloat(x, 'g', -1, 64)
		near("log("+name+")", eval("log(x)", x), ln(x), 1e-15, 0)
		near(name+"^0.3", eval("x^0.3", x), math.Exp(0.3*ln(x)), 1e-13, 0)
		near(name+"^-0.25", eval("x^(-0.25)", x), math.Exp(-0.25*ln(x)), 1e-13, 0)
		// 1/3 in double is 1/3 - 1.85e-17, which moves x^(1/3) by 1.85e-17 |ln x| < 1.4e-14.
		near(name+"^(1/3)", eval("x^(1/3)", x), math.Cbrt(x), 5e-14, 0)
		near(name+"^1", eval("x^1", x), x, 0, 0)
		if v := eval("x^2", x); v != 0 {
			t.Errorf("%s^2 = %v, want 0", name, v)
		}
		if v := eval("x^(-2)", x); !math.IsInf(v, 1) {
			t.Errorf("%s^-2 = %v, want +Inf", name, v)
		}
	}
	// Normal arguments are Go's values, unchanged.
	for _, x := range []float64{0x1p-1022, 1e-300, 0.37, 2, 1e300} {
		if eval("log(x)", x) != math.Log(x) || eval("x^0.3", x) != math.Pow(x, 0.3) || eval("exp(x/1000)", x) != math.Exp(x/1000) {
			t.Errorf("log, x^0.3 or exp at %v changed", x)
		}
	}

	// exp, sinh and cosh up to the overflow of their values: log(f(x)) = x (exp) or x - ln 2.
	// edge = 709.782712893383973 is below ln(MaxFloat64) = 709.782712893383997, the next double
	// above it beyond.
	edge := math.Log(math.MaxFloat64)
	for _, x := range []float64{math.Nextafter(edge, 0), edge} {
		near("log(exp(x))", eval("log(exp(x))", x), x, 1e-15, 0)
	}
	for _, x := range []float64{math.Nextafter(edge, 0), edge, 709.9, 710, 710.4} {
		near("log(cosh(x))", eval("log(cosh(x))", x), x-math.Ln2, 1e-15, 0)
		near("log(sinh(x))", eval("log(sinh(x))", x), x-math.Ln2, 1e-15, 0)
		near("log(-sinh(-x))", eval("log(-sinh(x))", -x), x-math.Ln2, 1e-15, 0)
	}
	if v := eval("exp(x)", math.Nextafter(edge, 800)); !math.IsInf(v, 1) {
		t.Errorf("exp just above ln(MaxFloat64) = %v, want +Inf", v)
	}
	for _, expr := range []string{"exp(x)", "cosh(x)", "sinh(x)"} {
		if v := eval(expr, 711); !math.IsInf(v, 1) {
			t.Errorf("%s at 711 = %v, want +Inf: the value exceeds MaxFloat64", expr, v)
		}
	}

	// sech and csch past the overflow of cosh: 2e^(-|x|), subnormal from |x| = 709. Scaled by
	// 2^1000 it is 2*(e^(-|x|/2) 2^500)^2, all in the normal range; a subnormal result is within
	// one unit of the smallest subnormal.
	slack := math.Ldexp(math.SmallestNonzeroFloat64, 1000)
	for _, x := range []float64{30, 400, 707.9, 708, 708.1, 710, 720, 740, 745, 745.5, 745.8} {
		h := math.Exp(-x/2) * 0x1p500
		want := 2 * h * h
		name := strconv.FormatFloat(x, 'g', -1, 64)
		near("2^1000 sech("+name+")", math.Ldexp(eval("sech(x)", x), 1000), want, 1e-14, slack)
		near("2^1000 sech(-"+name+")", math.Ldexp(eval("sech(x)", -x), 1000), want, 1e-14, slack)
		near("2^1000 csch("+name+")", math.Ldexp(eval("csch(x)", x), 1000), want, 1e-14, slack)
		near("-2^1000 csch(-"+name+")", -math.Ldexp(eval("csch(x)", -x), 1000), want, 1e-14, slack)
	}
	// log(sech(x)) = ln 2 - x for large x, the composition that read null before.
	near("log(sech(720))", eval("log(sech(x))", 720), math.Ln2-720, 1e-13, 0)
	near("log(-csch(-720))", eval("log(-csch(x))", -720), math.Ln2-720, 1e-13, 0)
	// Down to half the smallest subnormal the value is not 0, up to |x| = ln(2/2^-1075) = 745.83:
	// 2e^(-745) = 5.7e-324 and 2e^(-745.8) = 2.5e-324 round to the smallest subnormal, 4.9e-324.
	for _, x := range []float64{745, 745.5, 745.8} {
		if eval("sech(x)", x) != math.SmallestNonzeroFloat64 || eval("csch(x)", -x) != -math.SmallestNonzeroFloat64 {
			t.Errorf("sech or csch at |x| = %v: %v, %v; want the smallest subnormal", x, eval("sech(x)", x), eval("csch(x)", -x))
		}
	}
	near("log(sech(745.5))", eval("log(sech(x))", 745.5), ln(math.SmallestNonzeroFloat64), 1e-15, 0)
	// Below half the smallest subnormal the value rounds to 0; at infinity it is 0.
	for _, x := range []float64{745.9, 760, math.Inf(1), math.Inf(-1)} {
		if v := eval("sech(x)", x); v != 0 {
			t.Errorf("sech(%v) = %v, want 0", x, v)
		}
	}
	// Where 1/cosh and 1/sinh do not overflow, the values agree with them: unchanged up to
	// |x| = 22, the same to rounding past it.
	for _, x := range []float64{-21, -1, 0.5, 3, 21, 22} {
		if eval("sech(x)", x) != 1/math.Cosh(x) || eval("csch(x)", x) != 1/math.Sinh(x) {
			t.Errorf("sech or csch at %v changed", x)
		}
	}
	for _, x := range []float64{math.Nextafter(22, 30), 22.5, -30, 100, 700} {
		near("sech past 22", eval("sech(x)", x), 1/math.Cosh(x), 1e-15, 0)
		near("csch past 22", eval("csch(x)", x), 1/math.Sinh(x), 1e-15, 0)
	}

	// asech and acsch of a subnormal x, where 1/x overflows: ln(2/x). From x = 1e-300, where 1/x
	// is finite, the value grows by ln(1e-300) - ln(x).
	for _, x := range []float64{1e-310, 5e-320, math.SmallestNonzeroFloat64} {
		want := eval("asech(x)", 1e-300) + math.Log(1e-300) - ln(x)
		near("asech(subnormal)", eval("asech(x)", x), want, 1e-14, 0)
		near("acsch(subnormal)", eval("acsch(x)", x), want, 1e-14, 0)
		near("-acsch(-subnormal)", -eval("acsch(x)", -x), want, 1e-14, 0)
	}
	if v := eval("asech(x)", 0); !math.IsInf(v, 1) {
		t.Errorf("asech(0) = %v, want +Inf", v)
	}
	for _, x := range []float64{-1e-310, 2} {
		if v := eval("asech(x)", x); !math.IsNaN(v) {
			t.Errorf("asech(%v) = %v, want NaN: the principal value is not real", x, v)
		}
	}
}

func TestProgramErrors(t *testing.T) {
	var unsupported *UnsupportedError
	var unbound *UnboundError
	var syntax *SyntaxError
	for _, tc := range []struct {
		expr   string
		vars   []string
		target any
	}{
		{"HankelH1(0, x)", []string{"x"}, &unsupported},
		{"gamma(1/2, x)", []string{"x"}, &unsupported},
		{"x + i", []string{"x"}, &unsupported},
		{"sin(x, y)", []string{"x", "y"}, &unsupported},
		{"x + q", []string{"x"}, &unbound},
		{"(x+", []string{"x"}, &syntax},
		{"", []string{"x"}, &syntax},
	} {
		_, err := CompileString(tc.expr, tc.vars)
		if err == nil || !errors.As(err, tc.target) {
			t.Errorf("%q: want %T, got %v", tc.expr, tc.target, err)
		}
	}
	if _, err := CompileString("x", []string{"x", "x"}); err == nil {
		t.Errorf("a variable listed twice is an error")
	}
}
