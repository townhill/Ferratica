package polynomial

import (
	"fmt"
	"math"
	"math/cmplx"
	"math/rand"
	"slices"
	"strings"
	"testing"
)

func ilTestValue(t *testing.T, expr string, point map[string]complex128) complex128 {
	t.Helper()
	ev, err := NewAnswerEvaluator(expr, "")
	if err != nil {
		t.Fatalf("%q cannot be evaluated: %v", expr, err)
	}
	return ilTestAt(t, ev, expr, point)
}

func ilTestAt(t *testing.T, ev *AnswerEvaluator, expr string, point map[string]complex128) complex128 {
	t.Helper()
	v := ev.Eval(point)
	if v.Err != "" {
		t.Fatalf("%q has no value at %v: %s", expr, point, v.Err)
	}
	re, _ := v.Re.Float64()
	im, _ := v.Im.Float64()
	return complex(re, im)
}

func TestInverseLaplaceWithSymbols(t *testing.T) {
	for _, tc := range []struct {
		transform, assume, want string
		conditions              []string
	}{
		{"1/(s+a)", "", "exp(-a*t)", nil},
		{"a/(s+1)", "", "a*exp(-t)", nil},
		{"a/(s^2+a^2)", "", "sin(a*t)", nil},
		{"1/((s+a)*(s+b))", "", "(exp(-b*t) - exp(-a*t))/(a - b)", []string{"a != b"}},
		{"exp(-a*s)/s", "a > 0", "heaviside(t - a)", nil},
		{"1/(s*(s^2+s+1))", "", "1 - exp(-t/2)*(cos(sqrt(3)*t/2) + sin(sqrt(3)*t/2)/sqrt(3))", nil},
		// Multiplicities, impulses and other shapes.
		{"1/(s+a)^2", "", "t*exp(-a*t)", nil},
		{"s^2/(s+a)", "", "diff(dirac(t), t, 1) - a*dirac(t) + a^2*exp(-a*t)", nil},
		{"1/(s^2+1)^2", "", "sin(t)/2 - t*cos(t)/2", nil},
		{"1/(s^2+2)", "", "sin(sqrt(2)*t)/sqrt(2)", nil},
		{"1/(s+pi)", "", "exp(-pi*t)", nil},
		{"0*a/s", "", "0", nil},
		{"s/((s^2+a^2)*(s^2+b^2))", "", "(cos(b*t) - cos(a*t))/(a^2 - b^2)", []string{"a != b", "a + b != 0"}},
		// What the transform itself divides by is not a condition.
		{"(1/a)/(s+b)", "", "exp(-b*t)/a", nil},
		{"1/(s+1/a)", "", "exp(-t/a)", nil},
		// Assumptions settle conditions, delays and the kind of the functions.
		{"1/((s+a)*(s+b))", "a > b", "(exp(-b*t) - exp(-a*t))/(a - b)", nil},
		{"1/(s^2+2*c*s+w^2)", "w > c;c > 0", "exp(-c*t)*sin(sqrt(w^2 - c^2)*t)/sqrt(w^2 - c^2)", nil},
		{"1/(s^2+2*c*s+w^2)", "", "exp(-c*t)*sinh(sqrt(c^2 - w^2)*t)/sqrt(c^2 - w^2)", []string{"c != w", "c + w != 0"}},
		{"exp(-a*b*s)/s", "a < 0;b < 0", "heaviside(t - a*b)", nil},
		{"exp(-(a^2+1)*s)/s", "a > 0", "heaviside(t - a^2 - 1)", nil},
	} {
		t.Run(tc.transform+" "+tc.assume, func(t *testing.T) {
			if tc.assume != "" {
				withAssumed(t, strings.Split(tc.assume, ";")...)
			}
			got, err := InverseLaplaceWithConditions(tc.transform, "s", "t")
			if err != nil {
				t.Fatal(err)
			}
			if got.Result != tc.want || !slices.Equal(got.Conditions, tc.conditions) {
				t.Errorf("got %q %q\nwant %q %q", got.Result, got.Conditions, tc.want, tc.conditions)
			}
		})
	}
}

func TestInverseLaplaceWithSymbolsDeclines(t *testing.T) {
	for _, tc := range []struct{ transform, assume, reason string }{
		{"exp(-a*s)/s", "", `its sign is not known: state it with --assume "a > 0"`},
		{"exp(a*s)/s", "a > 0", "grows with s"},
		{"1/(s^3+a)", "", "irreducible factor s^3 + a of degree 3"},
		{"1/(a*s^4+b*s^3+c*s^2+d*s+f)", "", "of degree 4 in s"},
		{"1/(1+a*exp(-s))", "", "an exponential of s in a sum"},
		{"log(s+a)", "", "currently supports"}, // another kind: the reason describes the kinds
		{"1/(s+a)/(b-b)", "", "zero"},
	} {
		t.Run(tc.transform, func(t *testing.T) {
			if tc.assume != "" {
				withAssumed(t, tc.assume)
			}
			got, err := InverseLaplaceWithConditions(tc.transform, "s", "t")
			if err == nil || !strings.Contains(err.Error(), tc.reason) {
				t.Errorf("got %q, %v; want a reason with %q", got.Result, err, tc.reason)
			}
		})
	}
}

// What InverseLaplaceString answers is not changed by the route with symbols.
func TestInverseLaplaceWithConditionsKeepsAnswers(t *testing.T) {
	for _, f := range []string{"1/(s^2+1)", "1/(s*(s+1)^2)", "exp(-2*s)/(s+1)", "s/(s^2+4)", "Gamma(3/2)/s^(3/2)", "(s+3)/(s^2+2*s+5)"} {
		want, err := InverseLaplaceString(f, "s", "t")
		if err != nil {
			t.Errorf("%s: %v", f, err)
			continue
		}
		got, err := InverseLaplaceWithConditions(f, "s", "t")
		if err != nil || got.Result != TidyDisplayString(want) || got.Conditions != nil {
			t.Errorf("%s: got %q %q, %v; want %q", f, got.Result, got.Conditions, err, TidyDisplayString(want))
		}
	}
}

// Random products of linear and quadratic factors with symbols, some of them repeated. Each answer is
// transformed back by quadrature and compared with the transform, and compared with the answer for the
// same numbers put into the transform beforehand.
func TestInverseLaplaceWithSymbolsRandom(t *testing.T) {
	rng := rand.New(rand.NewSource(4))
	pick := func(list []string) string { return list[rng.Intn(len(list))] }
	factors := []string{"(s+a)", "(s-b)", "(s+a*b)", "(s+1)", "(2*s+a)", "(s+a)^2", "(s-b)^3", "s", "s^2",
		"(s^2+a^2)", "(s^2+b)", "(s^2+a*s+b)", "(s^2+s+1)", "(s^2+2*a*s+a^2+b^2)", "(s^2+a^2)^2", "(s^2+b)^2", "(s^2-a^2)"}
	numerators := []string{"1", "a", "s", "(s+b)", "(a*s+1)", "(b-a)", "(s-a)"}
	points := []map[string]string{{"a": "3/4", "b": "5/3"}, {"a": "-7/5", "b": "1/2"}, {"a": "6/5", "b": "-4/3"}}
	for i := range 40 {
		den := pick(factors) + "*" + pick(factors)
		if i%3 == 0 {
			den += "*" + pick(factors[:7])
		}
		transform := pick(numerators) + "/(" + den + ")"
		got, err := InverseLaplaceWithConditions(transform, "s", "t")
		if err != nil {
			t.Errorf("%s: %v", transform, err)
			continue
		}
		if strings.Contains(got.Result, "delta") {
			continue
		}
		answer, err := NewAnswerEvaluator(got.Result, "")
		if err != nil {
			t.Fatalf("%q: %v", got.Result, err)
		}
		values := points[i%len(points)]
		a, b := ilTestValue(t, values["a"], nil), ilTestValue(t, values["b"], nil)
		at := func(x float64) complex128 {
			return ilTestAt(t, answer, got.Result, map[string]complex128{"a": a, "b": b, "t": complex(x, 0)})
		}
		// Simpson's rule on [0, 4]; with s = 9 the rest is below 1e-9.
		const s, steps, end = 9.0, 400, 4.0
		sum := complex(0, 0)
		for j := 0; j <= steps; j++ {
			x := end * float64(j) / steps
			weight := 2.0
			if j == 0 || j == steps {
				weight = 1
			} else if j%2 == 1 {
				weight = 4
			}
			sum += complex(weight*math.Exp(-s*x), 0) * at(x)
		}
		sum *= complex(end/steps/3, 0)
		want := ilTestValue(t, transform, map[string]complex128{"a": a, "b": b, "s": s})
		if cmplx.Abs(sum-want) > 1e-5*cmplx.Abs(want)+1e-9 {
			t.Errorf("%s -> %q at %v: the transform is %v, want %v", transform, got.Result, values, sum, want)
		}
		numeric, err := SubsExprString(transform, map[string]string{"a": "(" + values["a"] + ")", "b": "(" + values["b"] + ")"})
		if err != nil {
			t.Fatal(err)
		}
		plain, err := InverseLaplaceWithConditions(numeric, "s", "t")
		if err != nil {
			t.Errorf("%s: %v", numeric, err)
			continue
		}
		for _, x := range []float64{0.3, 1.1, 2.4} {
			if v, w := at(x), ilTestValue(t, plain.Result, map[string]complex128{"t": complex(x, 0)}); cmplx.Abs(v-w) > 1e-8*(1+cmplx.Abs(w)) {
				t.Errorf("%s -> %q at %v, t = %v: %v, but the transform with numbers gives %q = %v", transform, got.Result, values, x, v, plain.Result, w)
			}
		}
	}
}

// Many symbols: the coefficients are factored without a search (laplace_inverse_symbolic_factor.go).
func TestInverseLaplaceManySymbols(t *testing.T) {
	got, err := InverseLaplaceWithConditions("1/((s+a)*(s+b)*(s+c)*(s+d)*(s+f))", "s", "t")
	if err != nil {
		t.Fatal(err)
	}
	if len(got.Conditions) != 10 || !strings.Contains(got.Result, "exp(-a*t)/((a - b)*(a - c)*(a - d)*(a - f))") {
		t.Errorf("got %q %q", got.Result, got.Conditions)
	}
}

func TestIlFieldIrreducibles(t *testing.T) {
	for _, tc := range []struct{ poly, want string }{
		{"(a-b)*(a-c)^2*(b-c)", "a - b | a - c ^2 | b - c"},
		{"a^2*b*(a+b)", "a + b | a ^2 | b"},
		{"a^2-b^2", "a + b | a - b"},
		{"a^2+b^2", "a^2 + b^2"},
		{"(a^2+b^2)^2*(a+1)", "a + 1 | a^2 + b^2 ^2"},
		{"4*a^2+4*a*b+b^2", "2*a + b ^2"},
		{"a^2-2*b^2", "a^2 - 2*b^2"},
		{"(a^3+b^3+c^3)^2", "a^3 + b^3 + c^3 ^2"},
		{"a^3-b^3", "a - b | a^2 + a*b + b^2"},
		{"(a*d-b*c)*(a*c-b*d)", "a*c - b*d | a*d - b*c"},
		{"a^2*c-b^2*c+a^2*d-b^2*d", "a + b | a - b | c + d"},
		{"-6*a*b+4*b", "3*a - 2 | b"},
	} {
		k := newIlField(newAssumptionEnv(), "s")
		e, err := parseStandaloneExpr(tc.poly)
		if err != nil {
			t.Fatal(err)
		}
		why, ok := dfTry(func() {
			p := k.constant(e).num
			factors, ok := k.irreducibles(p)
			if !ok {
				t.Fatalf("%s: not factored", tc.poly)
			}
			product, texts := spConst(dfOneRat), []string{}
			for _, f := range factors {
				product = k.mulPoly(product, k.must(f.poly.pow(f.mult)))
				text := k.polyText(f.poly)
				if f.mult > 1 {
					text += fmt.Sprintf(" ^%d", f.mult)
				}
				texts = append(texts, text)
			}
			slices.Sort(texts)
			if got := strings.Join(texts, " | "); got != tc.want || !spEqual(product, k.primitive(p)) {
				t.Errorf("%s: got %s, want %s", tc.poly, got, tc.want)
			}
		})
		if !ok {
			t.Errorf("%s: %s", tc.poly, why)
		}
	}
}
