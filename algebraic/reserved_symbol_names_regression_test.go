package algebraic_test

// Symbols of the request named like the integrator's own variables (Ferratica-nrent).
//
// On the base every one of these went wrong, each in its own way:
//
//	1/(x*(z+b*x)^(1/3)) dx   printed Σ_{z: -z*z^3 + 1 = 0} z*log(cbrt(x*b + z) - 1 / z): the bound
//	                         variable of the root sum captured the parameter z
//	1/(z*(a+b*z)^(1/3)) dz   error: the constructed logarithmic part failed its exact check
//	1/(x*(y1+b*x)^(1/3)) dx  error in the integral basis: y1 is the builder's name for the radical
//	sqrt(x^2+t*x)/x dx       a genus-0 chart with a parameter called t, the chart's own variable
//
// IntegrateExpr now integrates an alpha-renamed copy of such a request and renames the answer
// back (polynomial/reserved_symbol_names.go), and every genus-0 chart of the core chooses its
// parameter name fresh (freshChartParameterName). As everywhere in these files the PRINTED answer
// is what is checked: re-parsed by the gaqc harness and differentiated off the real axis.

import (
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// reservedNameSpecializations bind every parameter the cases below use; the integration variable
// of each case is bound separately, to the sample point with derivative 1.
var reservedNameSpecializations = []map[string]complex128{
	{"a": 2.3, "b": 1.7, "c": 0.8, "z": -1.9, "z1": 0.6, "y1": 1.45, "t": -2.2, "t1": 3.1, "c1": -0.75, "u2": 1.15},
	{"a": 0.6, "b": -1.4, "c": 3.1, "z": 2.7, "z1": -1.3, "y1": -0.85, "t": 1.6, "t1": -0.45, "c1": 2.05, "u2": -2.6},
	{"a": complex(1.4, 0.5), "b": complex(0.9, -0.3), "c": complex(-1.1, 0.4), "z": complex(-0.7, 0.8), "z1": complex(1.9, -0.2),
		"y1": complex(0.5, 1.2), "t": complex(-1.3, -0.6), "t1": complex(0.8, 0.9), "c1": complex(1.6, -0.7), "u2": complex(-0.9, 0.35)},
}

func assertReservedNamePrimitive(t *testing.T, integrand, variable string, params []string) string {
	t.Helper()
	rendered, err := polynomial.IntegrateStringWithParams(integrand, variable, params)
	if err != nil {
		t.Fatalf("%s d%s: integration failed: %v", integrand, variable, err)
	}
	if strings.TrimSpace(rendered) == "" || polynomial.IsNoElementaryAnswerOutput(rendered) {
		t.Fatalf("%s d%s: expected an elementary primitive, got %q", integrand, variable, rendered)
	}
	t.Logf("∫ %s d%s\n  = %s", integrand, variable, rendered)
	for _, spec := range reservedNameSpecializations {
		bindings := make([]curveBinding, 0, len(params)+1)
		for _, name := range params {
			v, ok := spec[name]
			if !ok {
				t.Fatalf("no specialization value for parameter %q", name)
			}
			bindings = append(bindings, constBinding(name, v))
		}
		// The harness differentiates with respect to its sample point; bind the integration
		// variable (whatever it is called) to that point with derivative 1.
		bindings = append(bindings, curveBinding{name: variable, f: func(x complex128) cdual { return cdual{x, 1} }})
		checked := 0
		for _, x := range parametricSamples {
			got, e1 := derivativeOfRendered(rendered, x, bindings...)
			if e1 != nil {
				t.Fatalf("%s d%s: differentiating the printed answer at x=%v: %v\nrendered: %s", integrand, variable, x, e1, rendered)
			}
			want, e2 := evalIntegrandComplex(integrand, x, bindings...)
			if e2 != nil {
				t.Fatalf("%s d%s: evaluating the integrand at x=%v: %v", integrand, variable, x, e2)
			}
			if cmplx.IsNaN(got) || cmplx.IsInf(got) || cmplx.IsNaN(want) || cmplx.IsInf(want) {
				continue
			}
			if d := cmplx.Abs(got - want); d > 1e-7*(1+cmplx.Abs(want)) {
				t.Fatalf("%s d%s: PRINTED answer does not differentiate to the integrand\n  x=%v\n  d(printed) = %v\n  integrand  = %v\n  rendered: %s",
					integrand, variable, x, got, want, rendered)
			}
			checked++
		}
		if checked < 5 {
			t.Fatalf("%s d%s: only %d usable samples", integrand, variable, checked)
		}
	}
	return rendered
}

func TestReservedSymbolNamesInAlgebraicIntegrands(t *testing.T) {
	for _, tc := range []struct {
		integrand, variable string
		params              []string
	}{
		// The root-sum variable.
		{"1/(x*(z+b*x)^(1/3))", "x", []string{"z", "b"}},
		{"1/(x*(a+z*x)^(1/3))", "x", []string{"a", "z"}},
		{"1/(x*(z1+b*x)^(1/3))", "x", []string{"z1", "b"}},
		{"(z+b*x)^(2/3)/(x*(c+x))", "x", []string{"z", "b", "c"}},
		{"1/(z*(a+b*z)^(1/3))", "z", []string{"a", "b"}},
		{"(a+b*z)^(4/3)/z^2", "z", []string{"a", "b"}},
		// The builder's names for a radical, a transcendental and a constant.
		{"1/(x*(y1+b*x)^(1/3))", "x", []string{"y1", "b"}},
		{"1/(x*sqrt(y1+b*x))", "x", []string{"y1", "b"}},
		{"t1/(x*(a+c1*x)^(1/3))", "x", []string{"t1", "a", "c1"}},
		{"u2/(y1*(a+b*y1)^(1/3))", "y1", []string{"u2", "a", "b"}},
		// A genus-0 chart with a parameter, or an integration variable, called t.
		{"1/(x*(t+b*x)^(1/3))", "x", []string{"t", "b"}},
		{"1/(t*(a+b*t)^(1/3))", "t", []string{"a", "b"}},
		{"sqrt(x^2+t*x)/x", "x", []string{"t"}},
		{"sqrt(t^2+t)/t", "t", nil},
		{"((t-1)^2*(t+1))^(1/3)/t^2", "t", nil},
	} {
		t.Run(tc.integrand+" d"+tc.variable, func(t *testing.T) {
			rendered := assertReservedNamePrimitive(t, tc.integrand, tc.variable, tc.params)
			// No alias may reach the user, and a bound variable may not reuse a name of the request.
			for _, alias := range []string{"zz", "zz1", "yy1", "tt1", "cc1", "uu2"} {
				if strings.Contains(rendered, alias) {
					t.Errorf("the alias %q leaked into the answer: %s", alias, rendered)
				}
			}
			names := map[string]bool{tc.variable: true}
			for _, p := range tc.params {
				names[p] = true
			}
			for name := range names {
				if strings.Contains(rendered, "Σ_{"+name+":") {
					t.Errorf("the root sum binds %q, a symbol of the request: %s", name, rendered)
				}
			}
		})
	}
}
