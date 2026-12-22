package polynomial

import (
	"math"
	"math/cmplx"
	"strings"
	"testing"
)

// A family of the exact library multiplies its value by the factors without the variable. Such a
// factor may be a sum: (a+b)*x^2*exp(-x) on [0, oo) is (a+b)*Gamma(3), and was printed
// a+b*Gamma(3).
// Every family that takes a coefficient is tried with a sum, a difference and a product of sums; the
// value must be the value of the coefficient times that of the integral without it.
func TestDefiniteLibraryCoefficientIsASum(t *testing.T) {
	families := []struct{ f, a, b string }{
		{"exp(-x)", "0", "oo"},
		{"x^2*exp(-3*x)", "0", "oo"},
		{"log(x)*exp(-x)", "0", "oo"},
		{"x^2", "0", "1"},
		{"x^(1/2)*(1-x)^(1/2)", "0", "1"},
		{"sin(x)", "0", "pi/2"},
		{"sin(x)^2*cos(x)^3", "0", "pi/2"},
		{"tanh(x)^2*sech(x)^2", "0", "oo"},
		{"sinh(x)^2*cosh(x)^(-4)", "0", "oo"},
		{"log(x)*(1-x/2)^(-1)", "0", "1"},
		{"log(x)*(x^2+x+1)^(-1)", "0", "1"},
		{"x*(1-exp(-x))^(-1)", "0", "1"},
	}
	point := map[string]float64{"p": 0.7, "q": 2.3}
	matched := 0
	for _, family := range families {
		plain, err := DefiniteIntegrateReport(family.f, "x", family.a, family.b)
		if err != nil {
			t.Errorf("%s on [%s, %s]: %v", family.f, family.a, family.b, err)
			continue
		}
		if plain.Method == DefiniteMethodCuratedFamily {
			matched++
		}
		want, ok := definiteTestValue(t, plain.Value, point)
		if !ok {
			t.Errorf("%s on [%s, %s] = %s has no numeric value", family.f, family.a, family.b, plain.Value)
			continue
		}
		for coefficient, c := range map[string]float64{"(p+q)": 3, "(p-q)": -1.6, "(e-1)": math.E - 1, "(p+q)*(p-q)": -4.8, "p*(q-1)": 0.7 * 1.3} {
			f := coefficient + "*" + family.f
			report, err := DefiniteIntegrateReport(f, "x", family.a, family.b)
			if err != nil {
				t.Errorf("%s on [%s, %s]: %v", f, family.a, family.b, err)
				continue
			}
			got, ok := definiteTestValue(t, report.Value, point)
			if !ok || cmplx.Abs(got-complex(c, 0)*want) > 1e-9*(1+cmplx.Abs(want)) {
				t.Errorf("%s on [%s, %s] = %s = %v, want %v", f, family.a, family.b, report.Value, got, complex(c, 0)*want)
			}
			// The string API, which the REPL uses, prints the same family.
			if text, err := DefiniteIntegrateString(f, "x", family.a, family.b); err == nil {
				if got, ok := definiteTestValue(t, text, point); !ok || cmplx.Abs(got-complex(c, 0)*want) > 1e-9*(1+cmplx.Abs(want)) {
					t.Errorf("DefiniteIntegrateString(%s) on [%s, %s] = %s = %v, want %v", f, family.a, family.b, text, got, complex(c, 0)*want)
				}
			}
		}
	}
	if matched < 10 {
		t.Errorf("only %d of the integrals are of the exact library", matched)
	}
}

// IncompleteBeta has no numeric value here, so its coefficient is compared as text.
func TestDefiniteIncompleteBetaCoefficientIsASum(t *testing.T) {
	report, err := DefiniteIntegrateReport("(p+q)*x*(1-x)", "x", "0", "1/2")
	if want := "(p + q)*IncompleteBeta(2, 2, 1/2)"; err != nil || strings.ReplaceAll(report.Value, " ", "") != strings.ReplaceAll(want, " ", "") {
		t.Errorf("(p+q)*x*(1-x) on [0, 1/2]: %+v, %v, want %s", report, err, want)
	}
}

// The exponent n - 3 written with the constant first.
func TestDefiniteLibraryExponentConstantFirst(t *testing.T) {
	for f, want := range map[string]string{"x^(-3+n)": "1/(n-2)", "x^(n-3)": "1/(n-2)", "x^(2+n)": "1/(n+3)"} {
		text, err := DefiniteIntegrateString(f, "x", "0", "1")
		if err != nil {
			t.Errorf("%s: %v", f, err)
			continue
		}
		point := map[string]float64{"n": 5.5}
		got, ok := definiteTestValue(t, text, point)
		if value, _ := definiteTestValue(t, want, point); !ok || cmplx.Abs(got-value) > 1e-12 {
			t.Errorf("%s on [0, 1] = %s, want %s", f, text, want)
		}
	}
}

func definiteTestValue(t *testing.T, text string, point map[string]float64) (complex128, bool) {
	t.Helper()
	evaluator, err := NewAnswerEvaluator(text, "")
	if err != nil {
		t.Errorf("%s: %v", text, err)
		return 0, false
	}
	env := map[string]complex128{}
	for name, x := range point {
		env[name] = complex(x, 0)
	}
	return definiteFiniteValue(evaluator.Eval(env))
}
