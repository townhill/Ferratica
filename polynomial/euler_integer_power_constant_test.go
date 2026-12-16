package polynomial

import (
	"regexp"
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-422jc. An integer power of the symbol e used to build as the opaque constant
// exp(k) (one fresh symbol per exponent), unrelated to e*e*...*e = c^k. Every route that
// re-integrates a formatted image spells its parameters with powers, so an image of an
// integrand with the parameter e landed in a coefficient field Q(params, exp(2), exp(3), ...)
// where nothing cancelled: RUBI 1.2.1.2 row (a+c*x^2)^(3/2)/(d+e*x)^2 ran 12+ minutes at
// 1.5 GB/s in the Euler route's nested integration; renamed to f it takes 4 s.
func TestEulerIntegerPowerBuildsAsPowerOfTheConstant(t *testing.T) {
	build := func(s string) (*RationalFunc, *FieldBuilder) {
		p, errs := parser.Parse(s)
		if len(errs) != 0 {
			t.Fatal(errs)
		}
		fb := NewFieldBuilder("x")
		rf, err := fb.BuildNormalized(p)
		if err != nil || rf == nil {
			t.Fatalf("%s: %v", s, err)
		}
		return rf, fb
	}
	for _, tc := range []struct{ pow, product string }{
		{"e^2*x", "e*e*x"},
		{"e^3/(x+1)", "e*e*e/(x+1)"},
		{"x^2/e^2", "x^2/(e*e)"},
		{"e^(-2)*x^2", "x^2/(e*e)"},
		{"e^(4/2)*x", "e*e*x"},
		{"(e^2*x^2+1)/(e^5*x)", "(e*e*x^2+1)/(e*e*e*e*e*x)"},
	} {
		a, fa := build(tc.pow)
		b, _ := build(tc.product)
		if !a.Sub(b).IsZero() {
			t.Fatalf("%s builds as %v, but %s builds as %v", tc.pow, a, tc.product, b)
		}
		for name, info := range fa.VarToExpr {
			if info.FuncName == "exp" {
				t.Fatalf("%s registered the opaque constant %s = exp(%s)", tc.pow, name, info.ArgStr)
			}
		}
	}
	// Non-integer exponents keep the exponential path: e^x is the monomial exp(x), and
	// e^(1/2) is exp(1/2).
	if _, fb := build("e^x"); len(fb.Field.Extensions) != 1 || fb.Field.Extensions[0].Type != ExtensionExp {
		t.Fatalf("e^x did not build as an exponential monomial: %+v", fb.Field.Extensions)
	}
	if rf, fb := build("e^(1/2)*x"); len(fb.Field.Extensions) != 0 {
		t.Fatalf("e^(1/2) built a tower extension: %v %+v", rf, fb.Field.Extensions)
	}
}

func TestEulerIntegerPowerRendersBack(t *testing.T) {
	for input, want := range map[string]string{
		"e^2*x":      "e^2*(1/2)*x^2",
		"e^3/(x+1)":  "e^3*log(x + 1)",
		"e^(-2)*x^2": "e^(-2)*(1/3)*x^3",
		"exp(2)*x":   "exp(2)*(1/2)*x^2",
		"e^x":        "exp(x)",
	} {
		got, err := IntegrateString(input, "x")
		if err != nil || got != want {
			t.Errorf("%s: got %q (%v), want %q", input, got, err, want)
		}
	}
}

var eulerIntegerPowerInternalName = regexp.MustCompile(`(^|[^A-Za-z_0-9])(c|cexp|cexpb)[0-9]+([^A-Za-z_0-9]|$)`)

// The reported row and variations of the family through the public pipeline, with the
// parameter e: each must integrate through the Euler route and verify by complex AD.
func TestSqrtQuadraticOverLinearPowerWithParameterE(t *testing.T) {
	params := map[string]float64{"a": 3, "c": 2, "d": 5, "e": 7}
	for _, input := range []string{
		"(a+c*x^2)^(3/2)/(d+e*x)^2",
		"(a+c*x^2)^(3/2)/(d+e*x)^3",
		"sqrt(a+c*x^2)/(d+e*x)^2",
		"x*sqrt(a+c*x^2)/(d+e*x)^2",
		"1/((d+e*x)^2*sqrt(a+c*x^2))",
	} {
		t.Run(input, func(t *testing.T) {
			out, err := IntegrateExpr(input, "x", &IntegrateOptions{Params: []string{"a", "c", "d", "e"}, AllowSplit: true, AllowHeuristics: true, Verify: true, DisplayMode: AlgebraicLogDisplayExplicit})
			if err != nil || out == nil || out.Status != IntegrationStatusSuccess {
				t.Fatalf("%+v, %v", out, err)
			}
			if eulerIntegerPowerInternalName.MatchString(out.Formatted) || strings.Contains(out.Formatted, "exp(") {
				t.Fatalf("answer leaks an internal constant or an exp rewrite of e: %s", out.Formatted)
			}
			assertRadicalPullbackDerivative(t, input, out.Formatted, params)
		})
	}
}

// The two RUBI batch-6 rows reported on 2026-10-08 (1.2.1.2 Parametric), run exactly as the
// harness runs them: IntegrateStringWithParams with the row's parameter list. Each hung for more
// than ten minutes at >1 GB/s before Ferratica-egohk (PR #185) and Ferratica-422jc;
// both now take a few seconds. A regression here shows up as a shard timeout, because the hangs
// sat inside a route's nested exact core, which no cooperative deadline reaches.
func TestRubiBatch6ReportedHangs(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		params    []string
		values    map[string]float64
	}{
		{"1/((d+e*x)^(7/2)*(b*x+c*x^2)^2)", []string{"b", "c", "d", "e"}, map[string]float64{"b": 3, "c": -2, "d": 5, "e": 7}},
		{"(a+c*x^2)^(3/2)/(d+e*x)^2", []string{"a", "c", "d", "e"}, map[string]float64{"a": 3, "c": 2, "d": 5, "e": 7}},
	} {
		t.Run(tc.integrand, func(t *testing.T) {
			result, err := IntegrateStringWithParams(tc.integrand, "x", tc.params)
			if err != nil || strings.TrimSpace(result) == "" || IsNoElementaryAnswerOutput(result) {
				t.Fatalf("%q, %v", result, err)
			}
			if eulerIntegerPowerInternalName.MatchString(result) || strings.Contains(result, "exp(") {
				t.Fatalf("answer leaks an internal constant or an exp rewrite of e: %s", result)
			}
			assertRadicalPullbackDerivative(t, tc.integrand, result, tc.values)
		})
	}
}
