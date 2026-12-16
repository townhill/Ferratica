package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// 3qdmv: retain distinct quadratic poles under the exact differential
// descent t=x/y. Previously the one-factor solver declined and the Euler
// image swelled while constructing the pole-root residue coefficients.
var evenQuadraticMultiplePoleCases = []struct{ name, integrand string }{
	{"reported", "1/((a+b*x^2)^2*(c+d*x^2)*sqrt(e+f*x^2))"},
	{"ordinary-parameter", "1/((a+b*x^2)^2*(c+d*x^2)*sqrt(g+f*x^2))"},
	{"higher-orders", "1/((a+b*x^2)^3*(c+d*x^2)^2*sqrt(e+f*x^2))"},
	{"three-factors", "1/((a+b*x^2)^2*(c+d*x^2)*(g+h*x^2)*sqrt(e+f*x^2))"},
	{"improper", "(1+x^10)/((a+b*x^2)^2*(c+d*x^2)*sqrt(g+f*x^2))"},
	{"origin-pole", "1/((b*x^2)^2*(c+d*x^2)*sqrt(e+f*x^2))"},
	{"second-origin-pole", "1/((a+b*x^2)^2*(d*x^2)*sqrt(e+f*x^2))"},
	{"constant-factor", "1/(a^2*(c+d*x^2)*sqrt(e+f*x^2))"},
	{"coincident", "1/((a+b*x^2)^2*(2*a+2*b*x^2)*sqrt(e+f*x^2))"},
	{"rational-coefficients", "1/((a/b+c/d*x^2)^2*(g/h+b/a*x^2)*sqrt(e+f*x^2))"},
}

func init() {
	for _, tc := range evenQuadraticMultiplePoleCases {
		tc := tc
		BLRegisterSubprocCase(blPolySubprocKey("even-quadratic-multiple-poles", tc.name), func(t *testing.T) {
			expr, errs := parser.Parse(tc.integrand)
			if len(errs) != 0 {
				t.Fatal(errs)
			}
			answer, ok := tryIntegrateEvenQuadraticDifferential(expr, "x")
			if !ok || answer == "" || strings.Contains(answer, "__conic") {
				t.Fatalf("exact descent declined %s: %s", tc.integrand, answer)
			}
			if tc.name == "reported" {
				opts := DefaultIntegrateOptions()
				opts.Params = []string{"a", "b", "c", "d", "e", "f"}
				out, err := IntegrateExpr(tc.integrand, "x", opts)
				if err != nil || out == nil || out.Certificate == nil || out.Certificate.Method != "even-quadratic-differential-descent" {
					t.Fatalf("public route missed exact descent: %v, %v", out, err)
				}
				answer = out.Formatted
			}
			aExpr, answerErrs := parser.Parse(answer)
			if len(answerErrs) != 0 || aExpr == nil {
				t.Fatalf("invalid explicit primitive: %v", answerErrs)
			}
			// The parser's e is Euler's constant. The ordinary-parameter case
			// uses g to test a freely varying radical constant as well.
			for _, params := range []map[string]complex128{
				{"a": 2, "b": 3, "c": 5, "d": 7, "f": 13, "g": 17, "h": 19},
				{"a": 2, "b": -3, "c": -5, "d": 7, "f": -13, "g": -17, "h": 19},
				{"a": -3, "b": -2, "c": -2, "d": -3, "f": -7, "g": -11, "h": -13},
			} {
				// Large expanded coefficients can cancel severely in float64.
				// Evaluate the printed primitive independently at 256 bits.
				for _, x := range []complex128{0.23 + 0.17i, -0.7 + 0.31i, 1.4 - 0.24i, -1.8 - 0.37i, 0.61 - 0.13i} {
					rel, ok := rsBigRel(aExpr, expr, nil, nil, params, "x", x)
					if !ok || rel > 1e-20 {
						t.Fatalf("256-bit derivative disagrees at x=%v params=%v: usable=%v relative error=%g", x, params, ok, rel)
					}
				}
			}
		})
	}
}

func TestEvenQuadraticMultiplePoles(t *testing.T) {
	for _, tc := range evenQuadraticMultiplePoleCases {
		t.Run(tc.name, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("even-quadratic-multiple-poles", tc.name), parallelLoadTimeout(120*time.Second))
		})
	}
}

func TestEvenQuadraticMultiplePolesDeclinesOutsideDescent(t *testing.T) {
	for _, input := range []string{
		"1/((a+b*x)^2*(c+d*x^2)*sqrt(e+f*x^2))",
		"x/((a+b*x^2)^2*(c+d*x^2)*sqrt(e+f*x^2))",
		"1/((a+b*x^2)^2*(c+d*x^2)*sqrt(f*x^2))",
		"1/((a+b*x^2)^2*(c+d*x^2)*sqrt(e))",
	} {
		expr, errs := parser.Parse(input)
		if len(errs) != 0 {
			t.Fatal(errs)
		}
		if answer, ok := tryIntegrateEvenQuadraticDifferential(expr, "x"); ok {
			t.Fatalf("uncertified descent accepted %s: %s", input, answer)
		}
	}
}

func TestEvenQuadraticFactorHintsRequireCompleteReconstruction(t *testing.T) {
	fb := NewFieldBuilder("x")
	parse := func(source string) *RationalFunc {
		expr, errs := parser.Parse(source)
		if len(errs) != 0 {
			t.Fatal(errs)
		}
		r, err := fb.BuildNormalized(expr)
		if err != nil {
			t.Fatal(err)
		}
		return r
	}
	den := parse("(1+x^2)^2*(3+2*x^2)").Num
	for _, source := range []string{"(1+x^2)^2*(3+2*x^2)", "(2+x^2)^2*(3+2*x^2)"} {
		hints, _ := parser.Parse(source)
		image, ok := homogenizeEvenQuadraticDenominator(den, hints, "x", "t", fb, rationalOne, NewRationalFuncFromInt(3))
		if source == "(2+x^2)^2*(3+2*x^2)" {
			if ok {
				t.Fatal("accepted factor hints that do not reconstruct the denominator")
			}
			continue
		}
		if !ok || !parse(image).Sub(parse("(1-2*t^2)^2*(3-7*t^2)")).Simplify().IsZero() {
			t.Fatalf("factored homogenization is not exact: %s", image)
		}
	}
}
