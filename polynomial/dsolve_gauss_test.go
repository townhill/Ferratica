package polynomial

import (
	"errors"
	"math/cmplx"
	"strings"
	"testing"
)

// solutionAt is the value of an expression in x at a point, with the constants C1, C2 given.
func solutionAt(t *testing.T, text string, x complex128, constants ...complex128) complex128 {
	t.Helper()
	point := map[string]complex128{"x": x}
	for i, c := range constants {
		point["C"+string(rune('1'+i))] = c
	}
	v, ok := digitsComplexValue(text, "x", point, 20)
	if !ok {
		w, ok := dsolveNumericValue(text, "x", point)
		if !ok {
			t.Fatalf("%s has no value at x = %v", text, x)
		}
		return w
	}
	re, _ := v.re.Float64()
	im, _ := v.im.Float64()
	return complex(re, im)
}

// holdsFunction checks that f is C1*y1 + C2*y2 for the general solution of a homogeneous equation of order two: the
// constants are found from two points and tried at others.
func holdsFunction(t *testing.T, general, f string, points ...complex128) {
	t.Helper()
	if len(points) == 0 {
		points = []complex128{0.21, 0.55, 0.37, 0.83}
	}
	y1 := func(x complex128) complex128 { return solutionAt(t, general, x, 1, 0) }
	y2 := func(x complex128) complex128 { return solutionAt(t, general, x, 0, 1) }
	p, q := points[0], points[1]
	det := y1(p)*y2(q) - y1(q)*y2(p)
	if cmplx.Abs(det) < 1e-9 {
		t.Fatalf("%s: the two solutions are not independent", general)
	}
	fp, fq := solutionAt(t, f, p), solutionAt(t, f, q)
	c1, c2 := (fp*y2(q)-fq*y2(p))/det, (y1(p)*fq-y1(q)*fp)/det
	for _, x := range points[2:] {
		want := solutionAt(t, f, x)
		if got := c1*y1(x) + c2*y2(x); cmplx.Abs(got-want) > 1e-8*(1+cmplx.Abs(want)) {
			t.Fatalf("%s does not hold %s: at %v it gives %v, not %v", general, f, x, got, want)
		}
	}
}

func dsolveOne(t *testing.T, equation string, conditions ...ODECondition) *DSolveSolution {
	t.Helper()
	out, err := DSolveExplicitString(equation, "y", "x", conditions)
	if err != nil {
		t.Fatalf("dsolve %s: %v", equation, err)
	}
	return out
}

// TestDSolveGaussIntegerC holds the hypergeometric equation at an integer c, where the two solutions at 0 are equal or one
// of them does not exist. The functions that the solution must hold are solutions by DLMF 15.10.
func TestDSolveGaussIntegerC(t *testing.T) {
	for _, tc := range []struct {
		equation string
		holds    []string
	}{
		{"x*(1-x)*y''+(1-3*x)*y'-y=0", []string{"1/(1-x)", "log(x)/(1-x)"}},                                                         // 1, 1; 1
		{"x*(1-x)*y''+(1-2*x)*y'-y/4=0", []string{"Hypergeometric2F1(1/2,1/2,1,x)", "Hypergeometric2F1(1/2,1/2,1,1-x)"}},            // K
		{"x*(1-x)*y''+(3-5*x)*y'-4*y=0", []string{"1/x^2", "Hypergeometric2F1(2,2,3,x)"}},                                           // 2, 2; 3
		{"x*(1-x)*y''+(2-4*x)*y'-2*y=0", []string{"1/(1-x)", "1/(x*(1-x))"}},                                                        // 1, 2; 2
		{"x*(1-x)*y''+(1-x)*y'+4*y=0", []string{"1-4*x+3*x^2", "(1-4*x+3*x^2)*log(x/(1-x))-3*x+5/2"}},                               // -2, 2; 1
		{"x*(1-x)*y''+(2-11/6*x)*y'-y/6=0", []string{"Hypergeometric2F1(1/2,1/3,2,x)", "Hypergeometric2F1(1/2,1/3,-1/6,1-x)"}},      // 1/2, 1/3; 2
		{"x*(1-x)*y''-2*x*y'-y/4=0", []string{"x*Hypergeometric2F1(3/2,3/2,2,x)", "Hypergeometric2F1(1/2,1/2,2,1-x)"}},              // 1/2, 1/2; 0
		{"x*(1-x)*y''+(-1-11/6*x)*y'-y/6=0", []string{"x^2*Hypergeometric2F1(5/2,7/3,3,x)", "Hypergeometric2F1(1/2,1/3,17/6,1-x)"}}, // 1/2, 1/3; -1
		{"x*(1-x)*y''+(3-(sqrt(2)+1)*x)*y'-y/4=0", []string{"Hypergeometric2F1((sqrt(2)+1)/2,(sqrt(2)-1)/2,3,x)"}},                  // irrational
		{"2*x*(1-x)*y''+(2-6*x)*y'-2*y=0", []string{"1/(1-x)", "log(x)/(1-x)"}},                                                     // times 2
		{"x*(1-x)*y''+(5/3-2*x)*y'-2/9*y=0", []string{"Hypergeometric2F1(1/3,2/3,5/3,x)", "x^(-2/3)"}},                              // c = 5/3
	} {
		out := dsolveOne(t, tc.equation)
		if len(out.Solutions) != 1 || len(out.Constants) != 2 {
			t.Fatalf("%s: %+v", tc.equation, out)
		}
		for _, f := range tc.holds {
			holdsFunction(t, out.Solutions[0], f)
		}
	}
}

func TestDSolveGaussSymbols(t *testing.T) {
	out := dsolveOne(t, "x*(1-x)*y''+(c-(a+b+1)*x)*y'-a*b*y=0")
	if s := strings.Join(out.ValidWhere, "; "); s != "c is not an integer" {
		t.Errorf("conditions %q", s)
	}
	if !strings.Contains(out.Solutions[0], "Hypergeometric2F1(a, b, c, x)") && !strings.Contains(out.Solutions[0], "Hypergeometric2F1(a,b,c,x)") {
		t.Errorf("solution %s", out.Solutions[0])
	}
	out = dsolveOne(t, "x*(1-x)*y''+(1-(a+b+1)*x)*y'-a*b*y=0")
	if len(out.ValidWhere) != 3 || !strings.Contains(out.Solutions[0], "1-x") {
		t.Errorf("c = 1: %+v", out)
	}
}

func TestDSolveGaussConditions(t *testing.T) {
	out := dsolveOne(t, "x*(1-x)*y''+(1-2*x)*y'-y/4=0", ODECondition{0, "1/2", "1"}, ODECondition{1, "1/2", "0"})
	if len(out.Constants) != 0 {
		t.Fatalf("%+v", out)
	}
	// The equation is unchanged by x -> 1-x, and so is the solution.
	if a, b := solutionAt(t, out.Solutions[0], 0.3), solutionAt(t, out.Solutions[0], 0.7); cmplx.Abs(a-b) > 1e-12 {
		t.Errorf("y(0.3) = %v, y(0.7) = %v", a, b)
	}
	if v := solutionAt(t, out.Solutions[0], 0.5); cmplx.Abs(v-1) > 1e-12 {
		t.Errorf("y(1/2) = %v", v)
	}
}

func TestDSolveIndependence(t *testing.T) {
	for _, tc := range []struct {
		solution string
		order    int
		general  bool
	}{
		{"C1*(1 - x)^(-1) + C2*(1 - x)^(-1)", 2, false},
		{"C1*Hypergeometric2F1(1/2,1/2,1,x) + C2*x^(0)*Hypergeometric2F1(1/2,1/2,1,x)", 2, false},
		{"C1*exp(x) + C2*exp(1001/1000*x)", 2, true},
		{"C1*sin(x)^2 + C2*cos(x)^2 + C3", 3, false},
		{"C1*exp(x)", 2, false},
		{"C1*exp(C2)*x", 2, false},
		{"C1*exp(C2*x)", 2, true},
		{"C2 - log(x+C1)", 2, true},
		{"C1*exp(x)+C2*exp(2*x)+C3*exp(3*x)+C4*exp(4*x)+C5*exp(5*x)+C6*exp(6*x)+C7*exp(7*x)+C8*exp(8*x)", 8, true},
		{"C1+x", 1, true},
	} {
		err := dsolveCheckIndependent(tc.solution, "x", tc.order)
		if (err == nil) != tc.general {
			t.Errorf("%s: %v", tc.solution, err)
		}
		if err != nil && !errors.Is(err, errDependentConstants) {
			t.Errorf("%s: %v does not wrap errDependentConstants", tc.solution, err)
		}
	}
}

// The parabolic cylinder functions have values, so that their equation is solved and checked (41.2).
func TestDSolveParabolicCylinder(t *testing.T) {
	for _, ode := range []string{"y''=(x^2+2)*y", "y''=(x^2/4+a)*y", "y''=(x^2+x+1/3)*y", "3*y''=(x^2-x)*y"} {
		out, err := DSolveExplicitString(ode, "y", "x", nil)
		if err != nil || len(out.Solutions) != 1 || len(out.Constants) != 2 || !strings.Contains(out.Solutions[0], "ParabolicCylinderV") {
			t.Errorf("%s: %+v, %v", ode, out, err)
		}
	}
}
