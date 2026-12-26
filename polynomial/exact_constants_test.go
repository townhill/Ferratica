package polynomial

import (
	"math"
	"math/cmplx"
	"strings"
	"testing"
)

// exactConstantValue is the value of a constant by the evaluator of evalf.
func exactConstantValue(t *testing.T, text string) complex128 {
	t.Helper()
	ev, err := NewAnswerEvaluator(text, "")
	if err != nil {
		t.Fatalf("%q does not read back: %v", text, err)
	}
	z, ok := definiteFiniteValue(ev.Eval(map[string]complex128{}))
	if !ok {
		t.Fatalf("%q has no value", text)
	}
	return z
}

func TestSimplifyExactInverseTrigTable(t *testing.T) {
	for _, tc := range []struct {
		in, want string
		value    float64
	}{
		{"arcsin(0)", "0", 0},
		{"arcsin(1/2)", "pi/6", math.Pi / 6},
		{"arcsin(sqrt(2)/2)", "pi/4", math.Pi / 4},
		{"arcsin(sqrt(3)/2)", "pi/3", math.Pi / 3},
		{"arcsin(1)", "pi/2", math.Pi / 2},
		{"arcsin(-1/2)", "-pi/6", -math.Pi / 6},
		{"arcsin(-sqrt(2)/2)", "-pi/4", -math.Pi / 4},
		{"arcsin(-sqrt(3)/2)", "-pi/3", -math.Pi / 3},
		{"arcsin(-1)", "-pi/2", -math.Pi / 2},
		{"arccos(0)", "pi/2", math.Pi / 2},
		{"arccos(1/2)", "pi/3", math.Pi / 3},
		{"arccos(sqrt(2)/2)", "pi/4", math.Pi / 4},
		{"arccos(sqrt(3)/2)", "pi/6", math.Pi / 6},
		{"arccos(1)", "0", 0},
		{"arccos(-1/2)", "2*pi/3", 2 * math.Pi / 3},
		{"arccos(-sqrt(2)/2)", "3*pi/4", 3 * math.Pi / 4},
		{"arccos(-sqrt(3)/2)", "5*pi/6", 5 * math.Pi / 6},
		{"arccos(-1)", "pi", math.Pi},
		{"arctan(0)", "0", 0},
		{"arctan(sqrt(3)/3)", "pi/6", math.Pi / 6},
		{"arctan(1)", "pi/4", math.Pi / 4},
		{"arctan(sqrt(3))", "pi/3", math.Pi / 3},
		{"arctan(-sqrt(3)/3)", "-pi/6", -math.Pi / 6},
		{"arctan(-1)", "-pi/4", -math.Pi / 4},
		{"arctan(-sqrt(3))", "-pi/3", -math.Pi / 3},
		// Other spellings of the functions and of the arguments.
		{"asin(1)", "pi/2", math.Pi / 2},
		{"acos(1/sqrt(2))", "pi/4", math.Pi / 4},
		{"atan(1/sqrt(3))", "pi/6", math.Pi / 6},
		{"arcsin(sqrt(3/4))", "pi/3", math.Pi / 3},
		{"arcsin(x/x)", "pi/2", math.Pi / 2},
		{"arccot(1)", "pi/4", math.Pi / 4},
		{"arcsec(2)", "pi/3", math.Pi / 3},
		{"arccsc(-1)", "-pi/2", -math.Pi / 2},
		{"arcsinh(0)", "0", 0},
		{"arccosh(1)", "0", 0},
		{"arctanh(0)", "0", 0},
		{"(81/32)*arcsin(1) - (81/32)*arcsin(-1)", "81*pi/32", 81 * math.Pi / 32},
	} {
		got, err := SimplifyExactString(tc.in)
		if err != nil || got != tc.want {
			t.Errorf("simplify %s = %q, %v; want %q", tc.in, got, err, tc.want)
			continue
		}
		if z := exactConstantValue(t, got); cmplx.Abs(z-complex(tc.value, 0)) > 1e-14 {
			t.Errorf("simplify %s = %s = %v, want %v", tc.in, got, z, tc.value)
		}
	}
}

func TestSimplifyExactRootsOfRationals(t *testing.T) {
	for in, want := range map[string]string{
		"sqrt(9/2)":       "3*sqrt(2)/2",
		"sqrt(8)":         "2*sqrt(2)",
		"sqrt(4/9)":       "2/3",
		"sqrt(1/2)":       "sqrt(2)/2",
		"-sqrt(12)":       "-2*sqrt(3)",
		"sqrt(0)":         "0",
		"1/sqrt(8)":       "sqrt(2)/4",
		"8^(1/2)":         "2*sqrt(2)",
		"8^(3/2)":         "16*sqrt(2)",
		"(9/2)^(1/2)":     "3*sqrt(2)/2",
		"sqrt(8)+sqrt(2)": "3*sqrt(2)",
		"8^(1/3)":         "2",
		"16^(1/3)":        "2*2^(1/3)",
		"sqrt(-4)":        "2*i",
		"sqrt(-9/2)":      "3*sqrt(2)*i/2",
		// The square of a prime above the trial-division bound (1000003^2).
		"sqrt(1000006000009)": "1000003",
	} {
		got, err := SimplifyExactString(in)
		if err != nil || got != want {
			t.Errorf("simplify %s = %q, %v; want %q", in, got, err, want)
			continue
		}
		a, b := exactConstantValue(t, in), exactConstantValue(t, got)
		if cmplx.Abs(a-b) > 1e-12*(1+cmplx.Abs(a)) {
			t.Errorf("simplify %s = %s: %v is not %v", in, got, b, a)
		}
	}
}

// What holds no table value and no square factor is printed exactly as SimplifyAutoString prints it.
func TestSimplifyExactLeavesOtherResults(t *testing.T) {
	for _, in := range []string{
		"sqrt(2)", "sqrt(6)/2", "3*sqrt(2)/2", "1/sqrt(2)", "2^(-1/2)", "2^(2/3)", "(-8)^(1/3)", "sqrt(-2)",
		"arcsin(1/3)", "arcsin(2)", "arctan(2)", "arcsin(x)", "arccos(sqrt(2))", "sqrt(x^2/4)", "sqrt(8*x)",
		"pi/2", "x+x", "(x^2-1)/(x-1)", "cos(pi/12)", "log(8)", "sin(x)^2+cos(x)^2", "arctan(i)", "arccot(0)",
	} {
		want, wantErr := SimplifyAutoString(in)
		got, err := SimplifyExactString(in)
		if got != want || (err == nil) != (wantErr == nil) {
			t.Errorf("simplify %s = %q, %v; want the unchanged %q, %v", in, got, err, want, wantErr)
		}
	}
}

func TestSimplifyExactInsideExpressions(t *testing.T) {
	point := map[string]complex128{"x": complex(0.37, 0)}
	for _, in := range []string{"x + arcsin(1)", "x*sqrt(9/2) + 1", "exp(sqrt(8))*x", "arcsin(x) + arccos(-1/2)", "x^arccos(0)"} {
		got, err := SimplifyExactString(in)
		if err != nil {
			t.Errorf("simplify %s: %v", in, err)
			continue
		}
		for _, left := range []string{"arcsin(1)", "arccos(", "9/2", "sqrt(8)"} {
			if strings.Contains(got, left) {
				t.Errorf("simplify %s = %s still holds %s", in, got, left)
			}
		}
		a, okA := dfEvaluate(in, point)
		b, okB := dfEvaluate(got, point)
		if !okA || !okB || cmplx.Abs(a-b) > 1e-13 {
			t.Errorf("simplify %s = %s: %v (%v) is not %v (%v)", in, got, b, okB, a, okA)
		}
	}
}

func TestDefiniteIntegralExactInverseTrigValues(t *testing.T) {
	for _, tc := range []struct{ f, lo, hi, want string }{
		{"sqrt(1-x^2)", "-1", "1", "(1/2)*pi"},
		{"sqrt(9/4-x^2)", "-3/2", "3/2", "(9/8)*pi"},
		{"(9/4)*sqrt(9/4-x^2)", "-3/2", "3/2", "(81/32)*pi"},
		{"1/(1+x^2)", "0", "1", "(1/4)*pi"},
		{"arcsin(x)", "0", "1", "(1/2)*pi - 1"},
		{"sqrt(2-x^2)", "0", "1", "(1/4)*pi + 1/2"},
	} {
		report, err := DefiniteIntegrateReport(tc.f, "x", tc.lo, tc.hi)
		if err != nil || report.Value != tc.want {
			t.Errorf("int %s over [%s, %s] = %+v, %v; want %s", tc.f, tc.lo, tc.hi, report, err, tc.want)
		}
	}
	// No table value: unchanged.
	report, err := DefiniteIntegrateReport("1/(1+x^2)", "x", "0", "2")
	if err != nil || report.Value != "arctan(2)" {
		t.Errorf("int 1/(1+x^2) over [0, 2] = %+v, %v", report, err)
	}
}

// The value of a function where only its derivative is singular.
func TestAnswerEvaluatorAtRealDomainEndpoints(t *testing.T) {
	halfPi := math.Pi / 2
	for _, tc := range []struct {
		f    string
		x    complex128
		want complex128
		tol  float64
	}{
		{"arcsin(x)", 1, complex(halfPi, 0), 1e-15},
		{"arcsin(x)", -1, complex(-halfPi, 0), 1e-15},
		{"arccos(x)", 1, 0, 1e-15},
		{"arccos(x)", -1, complex(math.Pi, 0), 1e-15},
		{"sqrt(x)", 0, 0, 1e-15},
		{"sqrt(1-x^2)", 1, 0, 1e-15},
		{"arcsec(x)", 1, 0, 1e-15},
		{"arccsc(x)", -1, complex(-halfPi, 0), 1e-15},
		{"arccosh(x)", 1, 0, 1e-15},
		// The argument is 1 through radicals. The float64 fallback answered 1.57079631 here.
		{"arcsin(x*sqrt(3)*sqrt(3)/3)", 1, complex(halfPi, 0), 1e-15},
		// Just outside the domain: complex, counter-clockwise continuous (from below for x > 1).
		{"arcsin(x)", 1 + 0x1p-52, complex(halfPi, -math.Sqrt(0x1p-51)), 1e-15},
		{"arccos(x)", 1 + 0x1p-52, complex(0, math.Sqrt(0x1p-51)), 1e-15},
		{"arcsin(x)", -1 - 0x1p-52, complex(-halfPi, math.Sqrt(0x1p-51)), 1e-15},
		{"sqrt(x)", -0x1p-52, complex(0, 0x1p-26), 1e-15},
		{"arcsin(x)", 2, cmplx.Conj(cmplx.Asin(2)), 1e-14},
	} {
		ev, err := NewAnswerEvaluator(tc.f, "x")
		if err != nil {
			t.Fatal(err)
		}
		v := ev.Eval(map[string]complex128{"x": tc.x})
		got, ok := definiteFiniteValue(v)
		if !ok || cmplx.Abs(got-tc.want) > tc.tol {
			t.Errorf("%s at %v = %v (%s), want %v", tc.f, tc.x, got, v.Err, tc.want)
		}
	}
	// A logarithmic branch point has no value.
	for f, x := range map[string]complex128{"arctanh(x)": 1, "arctan(x)": 1i, "1/arccos(x)": 1} {
		ev, err := NewAnswerEvaluator(f, "x")
		if err != nil {
			t.Fatal(err)
		}
		if v := ev.Eval(map[string]complex128{"x": x}); v.Err == "" {
			t.Errorf("%s at %v has the value %v %v, want an error", f, x, v.Re, v.Im)
		}
	}
}

// The checks of antiderivatives use the dual evaluators, which still refuse a branch point: the
// derivative does not exist there.
func TestVerifierEvaluatorsStillRefuseBranchPoints(t *testing.T) {
	expr, err := parseStandaloneExpr("arcsin(x)")
	if err != nil {
		t.Fatal(err)
	}
	if v, err := cdEval(expr, "x", map[string]complex128{"x": 1}); err == nil {
		t.Errorf("cdEval gave %v at the branch point", v)
	}
	env, ok := newRsBigEnv(map[string]complex128{"x": 1})
	if !ok {
		t.Fatal("no environment")
	}
	env.extended = true
	if _, ok := env.evalTop(expr); ok {
		t.Error("the 256-bit verifier evaluator gave a value at the branch point")
	}
}

func TestSubsArithmeticString(t *testing.T) {
	for _, tc := range []struct {
		expr string
		bind map[string]string
		want string
	}{
		{"x^2*y", map[string]string{"x": "1", "y": "2"}, "2"},
		{"x^2+y", map[string]string{"x": "2"}, "4+y"},
		{"x*2*3", map[string]string{"x": "5"}, "30"},
		{"x/4", map[string]string{"x": "2"}, "1/2"},
		{"-x^2", map[string]string{"x": "3"}, "-9"},
		{"sin(2*x)*y", map[string]string{"x": "3"}, "sin(6)*y"},
		{"sqrt(x)", map[string]string{"x": "4"}, "2"},
		{"x^2", map[string]string{"x": "i"}, "-1"},
		{"(1+i)*x", map[string]string{"x": "2"}, "2+2*i"},
		{"[x^2,[x*y,x+1]]", map[string]string{"x": "2"}, "[4, [2*y, 3]]"},
		// Symbols are left alone.
		{"x^2+a", map[string]string{"a": "2*sin(b)"}, "x^2+2*sin(b)"},
		{"x*y", map[string]string{"x": "1"}, "1*y"},
		{"x+x", map[string]string{"x": "y"}, "y+y"},
		// No value, or one too large to print.
		{"1/x", map[string]string{"x": "0"}, "1/0"},
		{"x^y", map[string]string{"x": "0", "y": "0"}, "0^0"},
		{"x^x", map[string]string{"x": "100000"}, "100000^100000"},
		{"sqrt(x)", map[string]string{"x": "2"}, "sqrt(2)"},
	} {
		got, err := SubsArithmeticString(tc.expr, tc.bind)
		if err != nil || got != tc.want {
			t.Errorf("subs %s %v = %q, %v; want %q", tc.expr, tc.bind, got, err, tc.want)
		}
	}
	// A negative number keeps its sign beside every operator.
	for value, b := range map[string]complex128{"-2": -2, "-2/3": -2.0 / 3, "2/3": 2.0 / 3, "-1-i/2": -1 - 0.5i, "-i": -1i} {
		for _, f := range []string{"a-b", "a+b", "b^2", "b^a", "a^b", "a/b", "a/(-b)", "a/b^3", "a/(b-1)", "a/(b/3)", "a/b/b",
			"b/a", "-b", "a*b", "b*a", "b-a", "2*(b+1)^3", "sin(a)/(2*b)", "a^(1/b)"} {
			got, err := SubsArithmeticString(f, map[string]string{"b": value})
			if err != nil {
				t.Fatal(err)
			}
			want, okWant := dfEvaluate(f, map[string]complex128{"a": 0.7, "b": b})
			have, okHave := dfEvaluate(got, map[string]complex128{"a": 0.7})
			if !okWant || !okHave || cmplx.Abs(want-have) > 1e-13 {
				t.Errorf("subs %s b=%s = %s: %v (%v) is not %v (%v)", f, value, got, have, okHave, want, okWant)
			}
		}
	}
}

func TestListEntriesString(t *testing.T) {
	entries, ok := ListEntriesString("[(x+1)^2, [y, 1]]")
	if !ok || len(entries) != 2 || entries[1] != "[y, 1]" {
		t.Errorf("entries %q, %v", entries, ok)
	}
	if entries, ok = ListEntriesString(" [] "); !ok || len(entries) != 0 {
		t.Errorf("the empty list: %q, %v", entries, ok)
	}
	for _, text := range []string{"x", "[x]+[y]", "f([x])", "[x"} {
		if entries, ok := ListEntriesString(text); ok {
			t.Errorf("%s read as the list %q", text, entries)
		}
	}
}

func TestExpandFlatStringPrintsListsInInputSyntax(t *testing.T) {
	got, _, err := ExpandFlatString("HypergeometricPFQ([1,2],[3],x+x)")
	if err != nil || got != "HypergeometricPFQ([1, 2], [3], 2*x)" {
		t.Errorf("expand printed %q, %v", got, err)
	}
}
