package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"
	"time"
)

// TestSimplifyKeepsWholeAngles: a result in half angles is given back only when it is the shortest
// form, and the circular functions at multiples of pi/6 and pi/4 have their values.
func TestSimplifyKeepsWholeAngles(t *testing.T) {
	for _, c := range []struct{ in, want string }{
		{"sin(t)*cos(y)", "sin(t)*cos(y)"},
		{"sin(t)^2", "sin(t)^2"},
		{"sin(t)*cos(t)", "sin(t)*cos(t)"},
		{"(cos(x)^2-sin(x)^2)/(cos(x)^2+sin(x)^2)", "cos(2*x)"},
		{"sin(pi/4)-cos(pi/4)", "0"},
		{"tan(pi/6)", "sqrt(3)/3"},
		{"sin(pi/6)", "1/2"},
		{"cos(pi/6)", "sqrt(3)/2"},
		{"1-cos(x)", "1-cos(x)"},
		{"sin(1)*cos(pi)", "-sin(1)"},
		// These are 1 or sin(x) through the half angles.
		{"sin(t)^2+cos(t)^2", "1"},
		{"(1-cos(x)^2)/sin(x)", "sin(x)"},
		{"tan(x)*cos(x)", "sin(x)"},
		{"x*sin(x)^2+x*cos(x)^2+y*sin(x)", "y*sin(x)+x"},
		{"exp(-t)*sin(t)^2+exp(-t)*cos(t)^2", "exp(-t)"},
		// The half angle is the shortest form.
		{"(1-cos(x))/sin(x)", "tan((1/2)*x)"},
		{"sin(20*t)^2+cos(20*t)^2", "1"},
		{"sin(20*t)-sin(19*t)*cos(t)-cos(19*t)*sin(t)", "0"},
	} {
		got, err := SimplifyExactString(c.in)
		if err != nil || got != c.want {
			t.Errorf("simplify %s = %q, %v; want %q", c.in, got, err, c.want)
		}
	}
}

// TestSimplifyLargeMultipleAnglesIsQuick: the field expands sin(60*t) in tan(t/2), a quotient of
// degree 120; that took minutes.
func TestSimplifyLargeMultipleAnglesIsQuick(t *testing.T) {
	start := time.Now()
	for _, in := range []string{"sin(20*t)*cos(19*t)", "sin(60*t)*cos(59*t)", "sin(n*t)*cos((n-1)*t)", "sin(60*t+a)*cos(59*t)"} {
		got, err := SimplifyExactString(in)
		if err != nil || strings.Contains(got, "tan(") || strings.Contains(got, "1 + cos(") {
			t.Errorf("simplify %s = %q, %v", in, got, err)
		}
	}
	if spent := time.Since(start); spent > 20*time.Second {
		t.Errorf("took %v", spent)
	}
}

// TestWholeAngleFormsAreTheSameFunction compares each result with its input at points, among them
// y = pi, where the half-angle form of sin(t)*cos(y) divided by zero.
func TestWholeAngleFormsAreTheSameFunction(t *testing.T) {
	for _, in := range []string{
		"sin(t)*cos(y)", "sin(t)^4-cos(t)^4", "cos(t)^3*sin(y)+cos(t)*sin(y)^3", "(sin(t)+cos(y))^2",
		"tan(t)+cot(t)", "t*sin(t)^2+y*cos(t)^3", "(cos(t)*cos(y)-sin(t)*sin(y))^2", "sec(t)*sin(y)-tan(t)*cos(t)",
		"sin(20*t)*cos(19*t)+sin(t)^2",
	} {
		got, err := SimplifyExactString(in)
		if err != nil {
			t.Errorf("simplify %s: %v", in, err)
			continue
		}
		multi, err := simplifyMultivariateExpr(in)
		if err != nil {
			t.Errorf("simplifyMultivariateExpr %s: %v", in, err)
			continue
		}
		for _, point := range []map[string]complex128{
			{"t": 0.71, "y": 3.141592653589793}, {"t": -1.3, "y": 0.4}, {"t": 2.2, "y": complex(0.3, 0.6)},
		} {
			want, ok := dsolveNumericValue(in, "t", point)
			if !ok {
				t.Fatalf("%s has no value at %v", in, point)
			}
			for _, form := range []string{got, multi} {
				if value, ok := dsolveNumericValue(form, "t", point); !ok || cmplx.Abs(value-want) > 1e-9*(1+cmplx.Abs(want)) {
					t.Errorf("%s -> %s: %v, want %v at %v", in, form, value, want, point)
				}
			}
		}
	}
}

// TestVectorCalculusKeepsWholeAngles: the derivatives and sums of curl and the like went through the
// same form.
func TestVectorCalculusKeepsWholeAngles(t *testing.T) {
	for _, c := range []struct{ in, variable, want string }{
		{"sin(x)*cos(y)", "x", "cos(x)*cos(y)"},
		{"sin(x)*cos(y)", "y", "-sin(x)*sin(y)"},
	} {
		if got, err := differentiateAndSimplifyMultivariate(c.in, c.variable); err != nil || got != c.want {
			t.Errorf("d(%s)/d%s = %q, %v; want %q", c.in, c.variable, got, err, c.want)
		}
	}
}
