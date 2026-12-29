package polynomial

import (
	"errors"
	"math"
	"math/cmplx"
	"slices"
	"strings"
	"testing"
)

func unspaced(list []string) []string {
	out := make([]string, len(list))
	for i, s := range list {
		out[i] = strings.ReplaceAll(s, " ", "")
	}
	return out
}

func TestSolveWithAlgebraicNumbers(t *testing.T) {
	for _, c := range []struct {
		equation string
		roots    int
		contains string // one of the solutions
	}{
		{"x^5-x-1=0", 5, "RootOf(x^5-x-1,0)"},
		{"x^5-5*x+12=0", 5, "RootOf(x^5-5*x+12,4)"},
		{"x^6-x-1=0", 6, "RootOf(x^6-x-1,5)"},
		{"(x-1)*(x^5-x-1)=0", 6, "1"},
		{"(x^5-x-1)*(x^5+x+3)=0", 10, "RootOf(x^5+x+3,0)"},
		{"2*x^5=2*x+2", 5, "RootOf(x^5-x-1,2)"},
		{"x^7-2*x+1/3=0", 7, "RootOf(3*x^7-6*x+1,0)"},
	} {
		res, err := SolveEquationString(c.equation, "x")
		if err != nil {
			t.Errorf("%s: %v", c.equation, err)
			continue
		}
		if len(res.Solutions) != c.roots || !slices.Contains(unspaced(res.Solutions), c.contains) {
			t.Errorf("%s: %v, want %d solutions with %s", c.equation, res.Solutions, c.roots, c.contains)
		}
		sides := strings.SplitN(c.equation, "=", 2)
		var seen []complex128
		for _, s := range res.Solutions {
			z := answerValue(t, s)
			residual := answerValue(t, strings.ReplaceAll("("+sides[0]+")-("+sides[1]+")", "x", "("+strings.ReplaceAll(s, "x", "z")+")"))
			if cmplx.Abs(residual) > 1e-8*(1+math.Pow(cmplx.Abs(z), 7)) {
				t.Errorf("%s: %s leaves %v", c.equation, s, residual)
			}
			for _, w := range seen {
				if cmplx.Abs(w-z) < 1e-9 {
					t.Errorf("%s: %v is listed twice", c.equation, z)
				}
			}
			seen = append(seen, z)
		}
	}
	if res, err := SolveEquationString("x^5+a*x+1=0", "x"); err == nil {
		t.Errorf("x^5+a*x+1=0 has no fixed order of its roots, but was solved: %v", res.Solutions)
	} else if !errors.Is(err, ErrSolveDeclined) {
		t.Errorf("x^5+a*x+1=0: %v", err)
	}
}

func TestSolveRadicalsAreTidy(t *testing.T) {
	for equation, roots := range map[string]int{"x^3-x-1=0": 3, "x^4+x+1=0": 4, "x^3+x+1=0": 3, "x^4-x-1=0": 4} {
		res, err := SolveEquationString(equation, "x")
		if err != nil || len(res.Solutions) != roots {
			t.Errorf("%s: %+v (%v)", equation, res, err)
			continue
		}
		for _, s := range res.Solutions {
			if text := strings.ReplaceAll(s, " ", ""); strings.HasSuffix(text, "-0") || strings.HasSuffix(text, "+0") || strings.Contains(text, "(0)") {
				t.Errorf("%s: %s", equation, s)
			}
		}
	}
}

// Three real roots of a cubic are written with cosines of real numbers.
func TestSolveThreeRealRootsOfACubic(t *testing.T) {
	for equation, want := range map[string][]string{
		"x^3-3*x+1=0":         {"2*cos(2*pi/9)", "2*cos(4*pi/9)", "2*cos(8*pi/9)"},
		"x^3+x^2-2*x-1=0":     nil, // 2*cos(2*pi/7) and so on, with the angle arccos(sqrt(7)/14)/3
		"x^3-4*x+1=0":         nil,
		"(x-5)^3-3*(x-5)+1=0": {"5+2*cos(2*pi/9)", "5+2*cos(4*pi/9)", "5+2*cos(8*pi/9)"},
		"2*x^3-9*x^2+3*x+3=0": nil,
	} {
		res, err := SolveEquationString(equation, "x")
		if err != nil || len(res.Solutions) != 3 {
			t.Errorf("%s: %+v (%v)", equation, res, err)
			continue
		}
		for _, s := range res.Solutions {
			if strings.Contains(s, "sqrt(-") || strings.Contains(s, "i*") || strings.Contains(s, "*i") {
				t.Errorf("%s: a real root is written with complex numbers: %s", equation, s)
			}
			if z := answerValue(t, s); math.Abs(imag(z)) > 1e-14 {
				t.Errorf("%s: %s = %v", equation, s, z)
			}
		}
		for _, w := range want {
			at := answerValue(t, w)
			if !slices.ContainsFunc(res.Solutions, func(s string) bool { return cmplx.Abs(answerValue(t, s)-at) < 1e-12 && len(s) <= len(w)+6 }) {
				t.Errorf("%s: %v, want %s", equation, res.Solutions, w)
			}
		}
	}
}

func TestSolveInequalityWithAlgebraicNumbers(t *testing.T) {
	res, err := SolveInequalitiesString([]string{"x^5-x-1>0"}, "x")
	if err != nil {
		t.Fatal(err)
	}
	if text := strings.ReplaceAll(strings.Join(res, " or "), " ", ""); text != "x>RootOf(x^5-x-1,0)" {
		t.Errorf("x^5-x-1>0: %s", text)
	}
}

func TestCompanionMatrixEigenvectors(t *testing.T) {
	const matrix = "[[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[1,1,0,0,0]]"
	res, err := MatrixEigenvectorsExact(matrix)
	if err != nil {
		t.Fatal(err)
	}
	if len(res.Spaces) != 5 {
		t.Fatalf("%d eigenspaces, want 5", len(res.Spaces))
	}
	for _, space := range res.Spaces {
		r := answerValue(t, space.Eigenvalue)
		if len(space.Basis) != 1 || len(space.Basis[0]) != 5 {
			t.Fatalf("eigenvalue %s: %v", space.Eigenvalue, space.Basis)
		}
		v := space.Basis[0]
		first := answerValue(t, v[0])
		power := complex(1, 0)
		for i := range v {
			if cmplx.Abs(answerValue(t, v[i])/first-power) > 1e-9 {
				t.Errorf("eigenvalue %s: the vector %v is not a multiple of [1,r,r^2,r^3,r^4]", space.Eigenvalue, v)
				break
			}
			power *= r
		}
	}
}

func TestCriticalPointAtAnAlgebraicNumber(t *testing.T) {
	points, _, err := CriticalPointsStrings("x^6/6-x^2/2-x", []string{"x"})
	if err != nil {
		t.Fatal(err)
	}
	if len(points) != 1 || points[0].Classification != CriticalMinimum || strings.ReplaceAll(points[0].Coordinates[0], " ", "") != "RootOf(x^5-x-1,0)" {
		t.Fatalf("critical points %+v, want one minimum at RootOf(x^5-x-1, 0)", points)
	}
	if v := answerValue(t, points[0].Value); cmplx.Abs(v+1.42695284110616) > 1e-12 {
		t.Errorf("the value there is %s = %v", points[0].Value, v)
	}
}

func TestDefiniteIntegralOverRoots(t *testing.T) {
	for _, c := range []struct {
		f, a, b string
		want    float64 // NaN: it must be declined
	}{
		{"1/(x^5-x-1)", "2", "3", 0.0132656737262677},
		{"1/(x^5-x-1)", "3", "2", -0.0132656737262677},
		{"1/(x^5-x-1)", "0", "1", math.Inf(1)},   // below the real root: compared with a quadrature
		{"1/(x^5-x-1)", "1", "2", math.NaN()},    // the pole 1.167... lies inside
		{"x^6/(x^5-x-1)", "2", "3", math.Inf(1)}, // with a polynomial part
		{"(x^3+2)/(x^5+x+3)", "0", "4", math.Inf(1)},
	} {
		rep, err := DefiniteIntegrateReport(c.f, "x", c.a, c.b)
		if math.IsNaN(c.want) {
			if err == nil && rep.Convergence != DefiniteDivergent {
				t.Errorf("%s on [%s, %s] has a pole, but the value is %s", c.f, c.a, c.b, rep.Value)
			}
			continue
		}
		if err != nil {
			t.Errorf("%s on [%s, %s]: %v", c.f, c.a, c.b, err)
			continue
		}
		want := c.want
		if math.IsInf(want, 1) {
			ev, err := NewAnswerEvaluator(c.f, "x")
			if err != nil {
				t.Fatal(err)
			}
			a, b := real(answerValue(t, c.a)), real(answerValue(t, c.b))
			v, ok := definiteAdaptiveGauss(func(x float64) (complex128, bool) {
				return definiteFiniteValue(ev.Eval(map[string]complex128{"x": complex(x, 0)}))
			}, a, b)
			if !ok {
				t.Fatalf("%s: no quadrature", c.f)
			}
			want = real(v)
		}
		if v := answerValue(t, rep.Value); cmplx.Abs(v-complex(want, 0)) > 1e-10 {
			t.Errorf("%s on [%s, %s] is %s = %v, want %v", c.f, c.a, c.b, rep.Value, v, want)
		}
	}
}

// Roots inside of functions are written as RootOf(P, k), so that every solution is read back, and each solves its equation.
func TestSolveRootNumbersInsideFunctions(t *testing.T) {
	for equation, count := range map[string]int{
		"tan(x)^5-tan(x)-1": 5, "log(x)^5-log(x)-1": 5, "exp(5*x)-exp(x)-1": 5, "sin(x)^5-3*sin(x)-1": 10,
	} {
		res, err := SolveEquationString(equation+" = 0", "x")
		if err != nil || len(res.Solutions) != count {
			t.Errorf("%s: %+v (%v), want %d solutions", equation, res, err, count)
			continue
		}
		for _, s := range res.Solutions {
			at, err := SubsExprString(s, map[string]string{"n": "1"})
			if err != nil {
				t.Fatal(err)
			}
			residual, err := SubsExprString(equation, map[string]string{"x": at})
			if err != nil {
				t.Fatal(err)
			}
			if z := answerValue(t, residual); !strings.Contains(s, "RootOf(x^5-") || cmplx.Abs(z) > 1e-9 {
				t.Errorf("%s: %s leaves %v", equation, s, z)
			}
			if _, ok := ResultLaTeX(s); !ok {
				t.Errorf("%s has no LaTeX", s)
			}
		}
	}
}
