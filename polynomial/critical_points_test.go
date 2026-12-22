package polynomial

import (
	"strings"
	"testing"
)

// criticalText lists the points as "x,y kind value determinant".
func criticalText(points []CriticalPoint) string {
	out := make([]string, len(points))
	for i, p := range points {
		out[i] = strings.Join(append([]string{strings.Join(p.Coordinates, ",")}, p.Classification, p.Value, p.Determinant), " ")
	}
	return strings.Join(out, "\n")
}

func TestCriticalPointsStrings(t *testing.T) {
	for _, tc := range []struct{ name, expr, vars, conditions, want string }{
		{"Example 3.63", "-2*x^2+x^4+3*y-y^3", "x y", "", `-1,-1 local_minimum -3 48
-1,1 saddle 1 -48
0,-1 saddle -2 -24
0,1 local_maximum 2 24
1,-1 local_minimum -3 48
1,1 saddle 1 -48`},
		{"Example 3.64", "x^2+x^2*y^2+y^4", "x y", "", "0,0 undecided 0 0"},
		{"nonreal points left out", "x^4+y^4-4*x*y", "x y", "", `-1,-1 local_minimum -2 128
0,0 saddle 0 -16
1,1 local_minimum -2 128`},
		{"other names", "u^3-3*u*v+v^3", "u v", "", "0,0 saddle 0 -9\n1,1 local_minimum -1 27"},
		{"one variable", "x+1/x", "x", "", "-1 local_maximum -2 -2\n1 local_minimum 2 2"},
		{"one variable, flat", "x^3", "x", "", "0 undecided 0 0"},
		{"three variables", "x^2+y^2+x*y+z^2-z", "x y z", "", "0,0,1/2 local_minimum -1/4 6"},
		{"both signs settle it with determinant 0", "x^2-y^2+z^3", "x y z", "", "0,0,0 saddle 0 0"},
		{"no critical point", "x+y", "x y", "", ""},
		{"no real critical point", "x^3/3+x+y^2", "x y", "", ""},
		{"outside the domain", "x^2/y+y", "x y", "", ""},
		{"exp, one real solution of infinitely many", "x^2+exp(y)-y", "x y", "", "0,0 local_minimum 1 2"},
		{"exp, two", "exp(2*x)-3*exp(x)+x", "x", "", "0 local_minimum -2 1\nlog(1/2) local_maximum log(1/2) - (5/4) -1/2"},
		{"exp, none", "exp(x)+x+y^2", "x y", "", ""},
		{"a symbol decides the sign", "a*x^2+y^2", "x y", "a != 0", "0,0 undecided 0 4*a"},
		{"x/x has no value at 0", "x^2+y^2+x/x", "x y", "", ""},
		{"cancelled divisor, zero at one point of two", "x^3-3*x+(x-1)/(x-1)", "x", "", "-1 local_maximum 3 -6"},
		{"cancelled divisor that is zero elsewhere", "x^2+y^2+(x-1)/(x-1)", "x y", "", "0,0 local_minimum 1 4"},
		{"cancelled polynomial", "(x^2+y^2)^2/(x^2+y^2)", "x y", "", ""},
		{"cancelled negative power", "x^3*x^(-1)+y^2", "x y", "", ""},
		{"cancelled logarithm", "x^2+y^2+log(x)-log(x)", "x y", "", ""},
		{"cancelled tangent", "(x-pi/2)^2+tan(x)-tan(x)", "x", "", ""},
		{"divisor never zero", "x^2+y^2+(x^2+1)/(x^2+1)", "x y", "", "0,0 local_minimum 1 4"},
		{"divisor zero for one value of a symbol", "x^2+y^2+(x-a)/(x-a)", "x y", "a != 0", "0,0 local_minimum 1 4"},
		{"real for every value of a symbol", "x^2+y^2+exp(a)+log(a^2+1)+sqrt(a^2)", "x y", "", "0,0 local_minimum exp(a) + log(a^2 + 1) + sqrt(a^2) 4"},
		{"logarithm of a positive value", "log(x^2+y^2+1)", "x y", "", "0,0 local_minimum 0 4"},
		{"real on one side only", "x^2+y^(3/2)", "x y", "", "0,0 undecided 0 "},
		{"a symbol does not matter", "x^2+a*x+y^2", "x y", "", "-a/2,0 local_minimum -1/4*a^2 4"},
	} {
		points, conditions, err := CriticalPointsStrings(tc.expr, strings.Fields(tc.vars))
		if err != nil || points == nil {
			t.Errorf("%s: %s: %v, %v", tc.name, tc.expr, points, err)
			continue
		}
		if got := criticalText(points); got != tc.want || strings.Join(conditions, "; ") != tc.conditions {
			t.Errorf("%s: %s:\n%s\nwant\n%s\nconditions %v", tc.name, tc.expr, got, tc.want, conditions)
		}
	}
}

// Three real roots that Cardano's formula writes with complex cube roots.
func TestCriticalPointsCasusIrreducibilis(t *testing.T) {
	points, _, err := CriticalPointsStrings("x^4/4-3*x^2/2+x", []string{"x"})
	if err != nil || len(points) != 3 {
		t.Fatalf("%v, %v", points, err)
	}
	minima := 0
	for _, p := range points {
		x, ok := systemValue(p.Coordinates[0], nil)
		if !ok {
			t.Fatalf("%s has no value", p.Coordinates[0])
		}
		r := real(x)
		if residual := r*r*r - 3*r + 1; residual > 1e-9 || residual < -1e-9 {
			t.Errorf("x = %v is not a root of x^3-3*x+1", x)
		}
		want := CriticalMaximum
		if 3*r*r-3 > 0 {
			want, minima = CriticalMinimum, minima+1
		}
		if p.Classification != want {
			t.Errorf("x = %v is %s, want %s", r, p.Classification, want)
		}
	}
	if minima != 2 {
		t.Errorf("%d minima, want 2", minima)
	}
}

func TestCriticalPointsDeclines(t *testing.T) {
	for _, tc := range [][2]string{
		{"sin(x)*cos(y)", "infinitely many"},
		{"(x^2+y^2-1)^2", "not isolated"},
		{"3", "every point"},
		{"i*x^2+y", "imaginary unit"},
		{"sqrt(x^2+y^2)", "no value where"},
		{"x^2*sqrt(x^2+y^2)", "no value where"},
		{"abs(x)*x^2+y^2", "no value where"},
		{"floor(x)+y", "floor"},
		{"x^4-a*x^2+y^2", "real is not decided"},
		{"f(x)+y^2", "not all found"},
		{"x^2+y^2+log(a)", "not known to be real"},
		{"x^2+y^2+sqrt(a)", "not known to be real"},
		{"x^2+y^2+a^(1/3)", "not known to be real"},
		{"sqrt(a)*x^2+y^2", "not known to be real"},
		{"(1+sqrt(-1))*x^2+y^2", "not real"},
		{"x^2+y^2+sqrt(-1)*x^3", "not real"},
		{"x^2+y^2+(-1)^(1/3)*x^3", "not real"},
		{"x^2+y^2+sqrt(-1)", "not real"},
		{"x^2+y^2+log(-2)*x^3", "not real"},
	} {
		points, _, err := CriticalPointsStrings(tc[0], []string{"x", "y"})
		if err == nil || !strings.Contains(err.Error(), tc[1]) {
			t.Errorf("%s: %v, %v; want an error with %q", tc[0], points, err, tc[1])
		}
	}
}
