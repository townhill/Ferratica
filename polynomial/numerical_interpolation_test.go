package polynomial

import (
	"fmt"
	"math"
	"math/big"
	"math/rand"
	"strings"
	"testing"
)

func TestDividedDifferences_SourceExample(t *testing.T) {
	out, err := DividedDifferencesString("[1.0,1.3,1.6,1.9,2.2]", "[0.7651977,0.6200860,0.4554022,0.2818186,0.1103623]", 7)
	if err != nil {
		t.Fatalf("divided_differences: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	for _, token := range []string{"0.7651977", "-0.4837057", "-0.1087339", "0.0658784", "0.0018251"} {
		if !strings.Contains(compact, token) {
			t.Fatalf("missing token %q in %q", token, out)
		}
	}
}

func TestLagrangeInterpolation_SourceExample(t *testing.T) {
	out, err := LagrangeInterpolationString("[2,2.75,4]", "[0.5,0.36363636363636365,0.25]", 6)
	if err != nil {
		t.Fatalf("lagrange_interp: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	for _, token := range []string{"L0=0.666667*x^2-4.5*x+7.333333", "L1=-1.066667*x^2+6.4*x-8.533333", "L2=0.4*x^2-1.9*x+2.2", "polynomial=0.045455*x^2-0.397727*x+1.113636"} {
		if !strings.Contains(compact, strings.ReplaceAll(token, " ", "")) {
			t.Fatalf("missing token %q in %q", token, out)
		}
	}

	out, err = LagrangeInterpolationEvalString("[2,2.75,4]", "[0.5,0.36363636363636365,0.25]", "3", 6)
	if err != nil {
		t.Fatalf("lagrange_interp_eval: %v", err)
	}
	if !strings.Contains(out, "0.329545") {
		t.Fatalf("unexpected lagrange_interp_eval output: %q", out)
	}
}

func TestNevilleInterpolation_SourceExample(t *testing.T) {
	out, err := NevilleInterpolationString("[1.0,1.3,1.6,1.9,2.2]", "[0.7651977,0.6200860,0.4554022,0.2818186,0.1103623]", "1.5", 7)
	if err != nil {
		t.Fatalf("neville_interp: %v", err)
	}
	for _, token := range []string{"Q[1,1] = 0.5233449", "Q[2,1] = 0.5102968", "Q[4,4] = 0.51182"} {
		if !strings.Contains(out, token) {
			t.Fatalf("missing token %q in %q", token, out)
		}
	}
}

func TestNewtonInterpolation_SourceExample(t *testing.T) {
	out, err := NewtonInterpolationString("[1.0,1.3,1.6,1.9,2.2]", "[0.7651977,0.6200860,0.4554022,0.2818186,0.1103623]", 7)
	if err != nil {
		t.Fatalf("newton_interp: %v", err)
	}
	if !strings.Contains(out, "polynomial =") || !strings.Contains(out, "newton =") {
		t.Fatalf("unexpected newton_interp output: %q", out)
	}

	res, err := newtonInterpolationEval(
		[]float64{1.0, 1.3, 1.6, 1.9, 2.2},
		[]float64{0.7651977, 0.6200860, 0.4554022, 0.2818186, 0.1103623},
		1.5,
		-1,
	)
	if err != nil {
		t.Fatalf("newtonInterpolationEval: %v", err)
	}
	if math.Abs(res.Approximation-0.51182) > 1e-5 {
		t.Fatalf("unexpected interpolation value: got %.10f", res.Approximation)
	}
}

func TestNewtonForwardBackward_SourceIllustration(t *testing.T) {
	out, err := NewtonForwardString("[1.0,1.3,1.6,1.9,2.2]", "[0.7651977,0.6200860,0.4554022,0.2818186,0.1103623]", "1.1", 7)
	if err != nil {
		t.Fatalf("newton_forward: %v", err)
	}
	if !strings.Contains(out, "0.719646") || !strings.Contains(out, "s = 0.3333333") {
		t.Fatalf("unexpected newton_forward output: %q", out)
	}

	out, err = NewtonBackwardString("[1.0,1.3,1.6,1.9,2.2]", "[0.7651977,0.6200860,0.4554022,0.2818186,0.1103623]", "2.0", 7)
	if err != nil {
		t.Fatalf("newton_backward: %v", err)
	}
	if !strings.Contains(out, "0.2238754") || !strings.Contains(out, "s = -0.6666667") {
		t.Fatalf("unexpected newton_backward output: %q", out)
	}
}

func TestNewtonInterpolation_PolynomialFamily(t *testing.T) {
	out, err := NewtonInterpolationString("[0,1,2]", "[1,3,7]", 6)
	if err != nil {
		t.Fatalf("newton_interp polynomial family: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "polynomial=x^2+x+1") {
		t.Fatalf("unexpected polynomial form: %q", out)
	}

	out, err = NewtonInterpolationEvalString("[0,1,2]", "[1,3,7]", "1.5", 6)
	if err != nil {
		t.Fatalf("newton_interp_eval: %v", err)
	}
	if !strings.Contains(out, "4.75") {
		t.Fatalf("unexpected newton_interp_eval output: %q", out)
	}
}

func TestHermiteInterpolation_SourceExample(t *testing.T) {
	out, err := HermiteInterpolationString(
		"[1.3,1.6,1.9]",
		"[0.6200860,0.4554022,0.2818186]",
		"[-0.5220232,-0.5698959,-0.5811571]",
		7,
	)
	if err != nil {
		t.Fatalf("hermite_interp: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	for _, token := range []string{"0.620086", "-0.5220232", "-0.0897427"} {
		if !strings.Contains(compact, token) {
			t.Fatalf("missing token %q in %q", token, out)
		}
	}
	if !strings.Contains(out, "newton =") || !strings.Contains(out, "polynomial =") {
		t.Fatalf("unexpected hermite_interp output: %q", out)
	}

	out, err = HermiteInterpolationEvalString(
		"[1.3,1.6,1.9]",
		"[0.6200860,0.4554022,0.2818186]",
		"[-0.5220232,-0.5698959,-0.5811571]",
		"1.5",
		7,
	)
	if err != nil {
		t.Fatalf("hermite_interp_eval: %v", err)
	}
	if !strings.Contains(out, "0.5118277") {
		t.Fatalf("unexpected hermite_interp_eval output: %q", out)
	}
}

func TestNaturalCubicSpline_SourceExample(t *testing.T) {
	out, err := NaturalCubicSplineString("[1,2,3]", "[2,3,5]", 6)
	if err != nil {
		t.Fatalf("natural_cubic_spline: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	for _, token := range []string{"a=[2,3]", "b=[0.75,1.5]", "c=[0,0.75]", "d=[0.25,-0.25]"} {
		if !strings.Contains(compact, token) {
			t.Fatalf("missing token %q in %q", token, out)
		}
	}

	out, err = NaturalCubicSplineEvalString("[1,2,3]", "[2,3,5]", "2.5", 6)
	if err != nil {
		t.Fatalf("natural_cubic_spline_eval: %v", err)
	}
	if !strings.Contains(out, "3.90625") {
		t.Fatalf("unexpected natural_cubic_spline_eval output: %q", out)
	}
}

func TestClampedCubicSpline_SourceExample(t *testing.T) {
	out, err := ClampedCubicSplineString("[1,2,3]", "[2,3,5]", "2", "1", 6)
	if err != nil {
		t.Fatalf("clamped_cubic_spline: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	for _, token := range []string{"a=[2,3]", "b=[2,1.5]", "c=[-2.5,2]", "d=[1.5,-1.5]"} {
		if !strings.Contains(compact, token) {
			t.Fatalf("missing token %q in %q", token, out)
		}
	}

	out, err = ClampedCubicSplineEvalString("[1,2,3]", "[2,3,5]", "2", "1", "2.5", 6)
	if err != nil {
		t.Fatalf("clamped_cubic_spline_eval: %v", err)
	}
	if !strings.Contains(out, "4.0625") {
		t.Fatalf("unexpected clamped_cubic_spline_eval output: %q", out)
	}
}

func TestParametricLagrange_SourceExample(t *testing.T) {
	out, err := ParametricLagrangeString("[0,0.25,0.5,0.75,1]", "[-1,0,1,0,1]", "[0,1,0.5,0,-1]", 6)
	if err != nil {
		t.Fatalf("parametric_lagrange: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	for _, token := range []string{"x(t)=64*t^4-117.333333*t^3+60*t^2-4.666667*t-1", "y(t)=-21.333333*t^4+48*t^3-38.666667*t^2+11*t"} {
		if !strings.Contains(compact, strings.ReplaceAll(token, " ", "")) {
			t.Fatalf("missing token %q in %q", token, out)
		}
	}

	out, err = ParametricLagrangeEvalString("[0,0.25,0.5,0.75,1]", "[-1,0,1,0,1]", "[0,1,0.5,0,-1]", "0.5", 6)
	if err != nil {
		t.Fatalf("parametric_lagrange_eval: %v", err)
	}
	if !strings.Contains(out, "x = 1") || !strings.Contains(out, "y = 0.5") {
		t.Fatalf("unexpected parametric_lagrange_eval output: %q", out)
	}
}

func TestParametricHermiteCurve_SourceExample(t *testing.T) {
	out, err := ParametricHermiteCurveString("[0,0]", "[1,0]", "[1,1]", "[0,1]", 6)
	if err != nil {
		t.Fatalf("parametric_hermite_curve: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	for _, token := range []string{"x(t)=t", "y(t)=-t^2+t"} {
		if !strings.Contains(compact, strings.ReplaceAll(token, " ", "")) {
			t.Fatalf("missing token %q in %q", token, out)
		}
	}

	out, err = ParametricHermiteEvalString("[0,0]", "[1,0]", "[1,1]", "[0,1]", "0.5", 6)
	if err != nil {
		t.Fatalf("parametric_hermite_eval: %v", err)
	}
	if !strings.Contains(out, "x = 0.5") || !strings.Contains(out, "y = 0.25") {
		t.Fatalf("unexpected parametric_hermite_eval output: %q", out)
	}
}

func TestBezierCurve_SourceExample(t *testing.T) {
	out, err := BezierCurveString("[[0,0],[1,0]]", "[[1,1]]", "[[0,1]]", 6)
	if err != nil {
		t.Fatalf("bezier_curve: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	for _, token := range []string{"x(t)=4*t^3-6*t^2+3*t", "y(t)=-3*t^2+3*t"} {
		if !strings.Contains(compact, strings.ReplaceAll(token, " ", "")) {
			t.Fatalf("missing token %q in %q", token, out)
		}
	}

	out, err = BezierCurveEvalString("[[0,0],[1,0]]", "[[1,1]]", "[[0,1]]", "0", "0.5", 6)
	if err != nil {
		t.Fatalf("bezier_curve_eval: %v", err)
	}
	if !strings.Contains(out, "x = 0.5") || !strings.Contains(out, "y = 0.75") {
		t.Fatalf("unexpected bezier_curve_eval output: %q", out)
	}
}

const (
	interpX20 = "[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]"
	interpY20 = "[1,4,9,16,25,36,49,64,81,100,121,144,169,196,225,256,289,324,361,400]"
	interpX19 = "[73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91]"
	interpY19 = "[34.8105,35.381,35.8167,40.6048,47.0132,42.4577,43.1319,37.3182,33.6343,28.0988,28.3107,29.9822,27.2542,33.407,35.4875,38.1126,41.57,42.1533,39.5108]"
)

func TestLagrangeInterpolationEval_ManyPoints(t *testing.T) {
	cases := []struct{ x, y, at, want string }{
		{interpX20, interpY20, "10", "{p = 100, degree = 19}"},
		{interpX20, interpY20, "18", "{p = 324, degree = 19}"},
		{interpX20, interpY20, "18.5", "{p = 342.25, degree = 19}"},
		{interpX19, interpY19, "74", "{p = 35.381, degree = 18}"},
		{"[0,1,2]", "[1,3,7]", "1.5", "{p = 4.75, degree = 2}"},
		{"[0,1,2]", "[0,1,4]", "1/2", "{p = 0.25, degree = 2}"},
		// Closely spaced nodes: the product of the differences is about 1e-19.
		{"[0,0.01,0.02,0.03,0.04,0.05,0.06,0.07,0.08,0.09]", "[0,1,2,3,4,5,6,7,8,9]", "0.055", "{p = 5.5, degree = 9}"},
	}
	for _, tc := range cases {
		got, err := LagrangeInterpolationEvalString(tc.x, tc.y, tc.at, 15)
		if err != nil || got != tc.want {
			t.Errorf("lagrange_interp_eval(%s, %s, %s) = %s, %v; want %s", tc.x, tc.y, tc.at, got, err, tc.want)
		}
	}
	if got, err := LagrangeInterpolationEvalString("[1,2,3]", "[1,4,9]", "1e300", 15); err == nil {
		t.Errorf("a value beyond float64 must be an error, got %s", got)
	}
}

// interpolationField returns the text of a field of "{name = ..., ...}"; the fields used here hold
// no comma. The second result is false when there is no such field.
func interpolationField(out, name string) (string, bool) {
	i := strings.Index(out, "{"+name+" = ")
	if i < 0 {
		i = strings.Index(out, ", "+name+" = ")
	}
	if i < 0 {
		return "", false
	}
	_, text, _ := strings.Cut(out[i:], " = ")
	end := strings.IndexAny(text, ",}")
	return text[:end], true
}

// interpolationCoeffs reads a printed polynomial back exactly.
func interpolationCoeffs(t *testing.T, text, variable string) []*big.Rat {
	t.Helper()
	p, err := parseStandalonePoly(text, variable)
	if err != nil {
		t.Fatal(err)
	}
	coeffs, err := polyOverFieldDenseRatCoeffs(p)
	if err != nil {
		t.Fatal(err)
	}
	return coeffs
}

// checkInterpolationField requires the printed polynomial to take the values exactly: the field
// itself, or, when it does not, the exact field beside it together with the note. slopes may be nil.
func checkInterpolationField(t *testing.T, call, out, field, exactField, variable string, x, y, slopes []string) {
	t.Helper()
	fits := func(name string) bool {
		text, ok := interpolationField(out, name)
		if !ok {
			t.Fatalf("%s: no field %s in %s", call, name, out)
		}
		coeffs := interpolationCoeffs(t, text, variable)
		for i := range x {
			at, _ := new(big.Rat).SetString(x[i])
			want, _ := new(big.Rat).SetString(y[i])
			value, slope := new(big.Rat), new(big.Rat)
			for k := len(coeffs) - 1; k >= 0; k-- {
				slope.Add(slope.Mul(slope, at), value)
				value.Add(value.Mul(value, at), coeffs[k])
			}
			if value.Cmp(want) != 0 {
				return false
			}
			if slopes != nil {
				if want, _ := new(big.Rat).SetString(slopes[i]); slope.Cmp(want) != 0 {
					return false
				}
			}
		}
		return true
	}
	_, hasExact := interpolationField(out, exactField)
	_, hasNote := interpolationField(out, "note")
	if hasExact != hasNote {
		t.Errorf("%s: %s and note must come together: %s", call, exactField, out)
	}
	if hasExact {
		if !fits(exactField) {
			t.Errorf("%s: %s does not go through the points: %s", call, exactField, out)
		}
	} else if !fits(field) {
		t.Errorf("%s: %s does not go through the points and the output does not say so: %s", call, field, out)
	}
}

func TestInterpolatingPolynomialsGoThroughThePoints(t *testing.T) {
	rng := rand.New(rand.NewSource(21))
	vector := func(v []string) string { return "[" + strings.Join(v, ",") + "]" }
	for trial := 0; trial < 45; trial++ {
		n := 2 + rng.Intn(24)
		if trial < 5 {
			n = 25
		}
		x, y, z := make([]string, n), make([]string, n), make([]string, n)
		start, unordered := rng.Intn(100)-30, rng.Perm(60)
		for i := range x {
			switch trial % 3 {
			case 0:
				x[i] = fmt.Sprint(start + i)
			case 1:
				x[i] = fmt.Sprintf("%.1f", float64(unordered[i]-30)/10)
			default:
				x[i] = fmt.Sprintf("%d/%d", 3*(start+i)+1, 3)
			}
			y[i] = fmt.Sprintf("%.4f", 100*rng.Float64()-50)
			z[i] = fmt.Sprintf("%d", rng.Intn(20)-10)
		}
		X, Y, Z := vector(x), vector(y), vector(z)
		run := func(name string, out string, err error) (string, string) {
			if err != nil {
				t.Fatalf("%s(%s, %s): %v", name, X, Y, err)
			}
			return name + "(" + X + ", " + Y + ")", out
		}
		out, err := LagrangeInterpolationString(X, Y, 15)
		call, out := run("lagrange_interp", out, err)
		checkInterpolationField(t, call, out, "polynomial", "exact_polynomial", "x", x, y, nil)
		out, err = NewtonInterpolationString(X, Y, 15, "s")
		call, out = run("newton_interp", out, err)
		checkInterpolationField(t, call, out, "polynomial", "exact_polynomial", "s", x, y, nil)
		out, err = ParametricLagrangeString(X, Y, Z, 15)
		call, out = run("parametric_lagrange", out, err)
		checkInterpolationField(t, call, out, "x(t)", "exact_x(t)", "t", x, y, nil)
		checkInterpolationField(t, call, out, "y(t)", "exact_y(t)", "t", x, z, nil)
		if n > 12 {
			continue
		}
		out, err = HermiteInterpolationString(X, Y, Z, 15)
		call, out = run("hermite_interp", out, err)
		checkInterpolationField(t, call, out, "polynomial", "exact_polynomial", "x", x, y, z)
	}
}

// TestInterpolationExactFieldOnlyWhenNeeded: a polynomial whose decimals are exact prints as before.
func TestInterpolationExactFieldOnlyWhenNeeded(t *testing.T) {
	got, err := LagrangeInterpolationString("[0,1,2]", "[1,3,7]", 15)
	if want := "{basis = [L0 = 0.5*x^2 - 1.5*x + 1, L1 = -x^2 + 2*x, L2 = 0.5*x^2 - 0.5*x], polynomial = x^2 + x + 1}"; err != nil || got != want {
		t.Errorf("got %s, %v; want %s", got, err, want)
	}
	got, err = NewtonInterpolationString("[0,1,2]", "[1,3,7]", 15)
	if want := "{coeffs = [1, 2, 1], newton = 1 + 2*x + 1*x*(x - 1), polynomial = x^2 + x + 1}"; err != nil || got != want {
		t.Errorf("got %s, %v; want %s", got, err, want)
	}
	// An irrational value is its float64 approximation, and the note says so.
	got, err = NewtonInterpolationString("[0,1]", "[0,sqrt(2)]", 6)
	if err != nil || !strings.Contains(got, "exact_polynomial does for the data rounded to float64") {
		t.Errorf("irrational data: %s, %v", got, err)
	}
}

func TestLagrangeBasisCoefficientsAreExact(t *testing.T) {
	nodes := []*big.Rat{big.NewRat(0, 1), big.NewRat(-7, 3), big.NewRat(1, 10), big.NewRat(91, 1), big.NewRat(5, 2)}
	for k, coeffs := range lagrangeBasisCoefficients(nodes) {
		if len(coeffs) != len(nodes) {
			t.Fatalf("L%d has %d coefficients", k, len(coeffs))
		}
		for i, node := range nodes {
			want := int64(0)
			if i == k {
				want = 1
			}
			if got := evalPolynomialRat(coeffs, node); got.Cmp(big.NewRat(want, 1)) != 0 {
				t.Errorf("L%d at node %d is %s, want %d", k, i, got.RatString(), want)
			}
		}
	}
}

// TestHermiteInterpolation_ManyPoints: with 25 nodes the float64 Newton form missed the values at
// the nodes by up to four orders of magnitude.
func TestHermiteInterpolation_ManyPoints(t *testing.T) {
	x, y, slopes := make([]string, 25), make([]string, 25), make([]string, 25)
	for i := range x {
		x[i] = fmt.Sprint(42 + i)
		y[i] = fmt.Sprint((i*i*7+3)%50 + 1)
		slopes[i] = fmt.Sprint((i * 5) % 11)
	}
	X, Y, S := strings.Join(x, ","), strings.Join(y, ","), strings.Join(slopes, ",")
	for i := range x {
		got, err := HermiteInterpolationEvalString("["+X+"]", "["+Y+"]", "["+S+"]", x[i], 15)
		if want := "{p = " + y[i] + ", degree = 49}"; err != nil || got != want {
			t.Errorf("at %s: %s, %v; want %s", x[i], got, err, want)
		}
	}
}

func TestParseExactReal(t *testing.T) {
	for raw, want := range map[string]string{
		"0.1": "1/10", " -2.50 ": "-5/2", "1e-3": "1/1000", "1/3": "1/3", "-(2/3)^2": "-4/9", "0": "0", "0e5": "0",
		"2^(-3)+1": "9/8",
	} {
		got, exact, err := parseExactReal(raw)
		if err != nil || !exact || got.RatString() != want {
			t.Errorf("%q: %v exact=%v %v; want %s", raw, got, exact, err, want)
		}
	}
	// Not rational, and a literal below the range of float64 that must not be expanded.
	for _, raw := range []string{"sqrt(2)", "pi", "1e-999999999", "(1+1/1000)^2000"} {
		if _, exact, err := parseExactReal(raw); err != nil || exact {
			t.Errorf("%q: exact=%v, %v", raw, exact, err)
		}
	}
}
