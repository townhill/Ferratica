package polynomial

import (
	"math"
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
