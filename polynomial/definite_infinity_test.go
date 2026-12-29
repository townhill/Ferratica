package polynomial

import (
	"fmt"
	"math/cmplx"
	"testing"
)

type definiteValueCase struct {
	f, a, b string
	want    string // a closed form of the value
}

// requireDefiniteValues compares the values with closed forms, and with nintegrate where it converges.
func requireDefiniteValues(t *testing.T, cases []definiteValueCase, quadrature bool) {
	t.Helper()
	for _, tc := range cases {
		report, err := DefiniteIntegrateReport(tc.f, "x", tc.a, tc.b)
		if err != nil {
			t.Errorf("%s on [%s, %s]: %v", tc.f, tc.a, tc.b, err)
			continue
		}
		if report.Convergence == DefiniteDivergent || len(report.Conditions) > 0 {
			t.Errorf("%s on [%s, %s]: %+v", tc.f, tc.a, tc.b, report)
			continue
		}
		got, want := dfTestValue(t, report.Value, nil), dfTestValue(t, tc.want, nil)
		if cmplx.Abs(got-want) > 1e-10*(1+cmplx.Abs(want)) {
			t.Errorf("%s on [%s, %s] = %s = %v, want %s = %v", tc.f, tc.a, tc.b, report.Value, got, tc.want, want)
		}
		if quadrature {
			// nintegrate does not settle at some singular ends; the closed form is compared above in any case.
			number := func(text string) string {
				if NIntegrateInfiniteBound(text) {
					return text
				}
				return fmt.Sprintf("(%.17g)", real(dfTestValue(t, text, nil)))
			}
			if numeric, err := NIntegrateString(tc.f, "x", number(tc.a), number(tc.b)); err != nil {
				t.Logf("%s on [%s, %s]: not compared with nintegrate: %v", tc.f, tc.a, tc.b, err)
			} else if cmplx.Abs(got-complex(numeric.Value, 0)) > 1e-8*(1+cmplx.Abs(got)) {
				t.Errorf("%s on [%s, %s] = %v, but nintegrate finds %v", tc.f, tc.a, tc.b, got, numeric.Value)
			}
		}
	}
}

// requireNoValue checks that the integrals get no finite value: divergent, or declined.
func requireNoValue(t *testing.T, cases [][3]string) {
	t.Helper()
	for _, tc := range cases {
		report, err := DefiniteIntegrateReport(tc[0], "x", tc[1], tc[2])
		if err == nil && report.Convergence != DefiniteDivergent {
			t.Errorf("%s on [%s, %s] = %s, but the integral has no value", tc[0], tc[1], tc[2], report.Value)
		}
	}
}

// Polylogarithms whose argument tends to +oo along the cut, to -oo, and to +-i*oo.
func TestDefinitePolylogAtInfinity(t *testing.T) {
	requireDefiniteValues(t, []definiteValueCase{
		{"x/(exp(x)-1)", "0", "oo", "pi^2/6"},
		{"x^2/(exp(x)-1)", "0", "oo", "2*zeta(3)"},
		{"x^3/(exp(x)-1)", "0", "oo", "pi^4/15"},
		{"x/(exp(x)+1)", "0", "oo", "pi^2/12"},
		{"x^3/(exp(x)+1)", "0", "oo", "7*pi^4/120"},
		{"log(x)^2/(1+x^2)", "0", "oo", "pi^3/8"},
	}, true)
	requireNoValue(t, [][3]string{
		{"1/(exp(x)-1)", "0", "oo"}, {"x/(exp(x)-1)", "-oo", "0"}, {"log(x)^2/(1-x)", "0", "oo"},
	})
}

// The inversion formula against the values of the evaluator, on the cut and around it.
func TestPolylogInversionTerms(t *testing.T) {
	v := newDfEnv()
	for n := int64(2); n <= 9; n++ {
		for _, u := range []complex128{3, -5, 1.5 + 2i, 0.25 - 4i, -2 + 0.5i} {
			at := map[string]complex128{"u": u}
			value := func(text string) complex128 {
				z, ok := dfEvaluate(text, at)
				if !ok {
					t.Fatalf("%s has no value at %v", text, u)
				}
				return z
			}
			order := v.format(dfIntForm(n))
			want := value("polylog(" + order + ",u)")
			got := value("polylog(" + order + ",1/u)")
			if n%2 == 0 {
				got = -got
			}
			log := cmplx.Log(-u)
			if imag(u) == 0 && real(u) > 0 {
				log = complex(real(log), 3.141592653589793) // the principal logarithm on its cut
			}
			for k := int64(0); k <= n; k += 2 {
				got += value(v.format(v.polylogInversionTerm(n, k))) * cmplx.Pow(log, complex(float64(n-k), 0))
			}
			if cmplx.Abs(got-want) > 1e-10*(1+cmplx.Abs(want)) {
				t.Errorf("polylog(%d, %v) = %v, but the inversion formula gives %v", n, u, want, got)
			}
		}
	}
}

// Error functions, and exponential integrals, of a real variable with a complex shift or factor.
func TestDefiniteComplexArgumentsAtInfinity(t *testing.T) {
	requireDefiniteValues(t, []definiteValueCase{
		{"exp(-x^2)*cos(x)", "0", "oo", "sqrt(pi)*exp(-1/4)/2"},
		{"exp(-x^2)*cos(3*x)", "-oo", "oo", "sqrt(pi)*exp(-9/4)"},
		{"exp(-2*x^2)*cos(x+1)", "-oo", "oo", "sqrt(pi/2)*exp(-1/8)*cos(1)"},
		{"exp(-x)*sin(x)/x", "0", "oo", "pi/4"},
	}, true)
	requireNoValue(t, [][3]string{
		{"exp(x^2)*cos(x)", "0", "oo"}, {"exp(-x)*cos(x)/x", "0", "oo"}, {"exp(x)*sin(x)/x", "0", "oo"},
	})
}
