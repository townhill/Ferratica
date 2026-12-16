package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

// Ferratica-sjhqh: the image of a radical pullback keeps the parent's nestedWork
// (integrateRadicalImage). With fresh options the flag was dropped, so the image of a nested
// request was a full request again and ran every post-failure rescue: three symbolic RUBI 3.3 rows
// whose log-power by-parts remainders carry a linear radical integrated for minutes.

// sjhqhGatedImageCases are integrands of the pre-core linear route whose image over K(y) has no
// elementary antiderivative and is answered only by a post-failure rescue that declines a nested
// request. rescue is that route's certificate method.
var sjhqhGatedImageCases = []struct {
	expr   string
	params []string
	rescue string
}{
	// y^2 = x: the image 2*y^2/(exp(y)-1), answered by the exponential-polylogarithm route.
	{"sqrt(x)/(exp(sqrt(x))-1)", nil, "exp-polylog"},
	// The same with a slope and an offset in the radicand and a symbolic pole.
	{"1/(a+b*exp(sqrt(2*x+3)))", []string{"a", "b"}, "exp-polylog"},
	// y^3 = x: the image 3*y^3/(1+exp(y)).
	{"x^(1/3)/(1+exp(x^(1/3)))", nil, "exp-polylog"},
	// The image 2*asin(y)/(1+y), answered by the inverse-trig substitution.
	{"asin(sqrt(x))/(sqrt(x)*(1+sqrt(x)))", nil, "inverse-trig-substitution"},
}

func sjhqhOpts(params []string, nested bool) *IntegrateOptions {
	opts := DefaultIntegrateOptions()
	opts.Params = append([]string(nil), params...)
	opts.nestedWork = nested
	return opts
}

// A TOP-LEVEL request keeps its fallback coverage: the image is a full request, the rescue answers
// it and the pullback ships the verified answer.
func TestSjhqhTopLevelRadicalImageKeepsRescues(t *testing.T) {
	for _, tc := range sjhqhGatedImageCases {
		t.Run(tc.expr, func(t *testing.T) {
			out, ok := integrateByLinearRadicalReparametrization(tc.expr, "x", sjhqhOpts(tc.params, false))
			if !ok || out == nil {
				t.Fatalf("the linear radical route declined the top-level request")
			}
			c := out.Certificate
			if c == nil || !c.Verified {
				t.Fatalf("expected a verified pullback, got certificate %+v", c)
			}
			if !strings.Contains(c.Reason, "method "+tc.rescue) {
				t.Fatalf("expected the image to be answered by %s, certificate reason: %s", tc.rescue, c.Reason)
			}
			if strings.TrimSpace(out.Formatted) == "" || isNonElementaryOutputString(out.Formatted) {
				t.Fatalf("expected an antiderivative, got %q", out.Formatted)
			}
		})
	}
}

// A NESTED request has a nested image: the rescue stays off, the image has no answer and the route
// declines. The decline is "not handled", never a verdict.
func TestSjhqhNestedRadicalImageStaysNested(t *testing.T) {
	for _, tc := range sjhqhGatedImageCases {
		t.Run(tc.expr, func(t *testing.T) {
			out, ok := integrateByLinearRadicalReparametrization(tc.expr, "x", sjhqhOpts(tc.params, true))
			if ok || out != nil {
				formatted := ""
				if out != nil {
					formatted = out.Formatted
				}
				t.Fatalf("the nested request was answered (%q): its image ran as a full request", formatted)
			}
		})
	}
}

// integrateRadicalImage itself: the flag follows the parent in both directions, and the image of a
// top-level request is still answered by the rescue.
func TestSjhqhRadicalImageInheritsNestedWork(t *testing.T) {
	const image = "x/(1+exp(x))"
	top, ok := integrateRadicalImage(image, "x", sjhqhOpts(nil, false), nil)
	if !ok || top == nil || top.Status != IntegrationStatusSuccess || top.Certificate == nil || top.Certificate.Method != "exp-polylog" {
		t.Fatalf("top-level image: expected the exp-polylog answer, got ok=%v outcome=%+v", ok, top)
	}
	nested, ok := integrateRadicalImage(image, "x", sjhqhOpts(nil, true), nil)
	if !ok || nested == nil {
		t.Fatalf("nested image: no outcome")
	}
	if nested.Status == IntegrationStatusSuccess || nested.Certificate != nil && nested.Certificate.Method == "exp-polylog" {
		t.Fatalf("nested image: the exp-polylog rescue ran inside a nested request: %+v", nested)
	}
	if _, accepted := acceptedRadicalImageAnswer(nested); accepted {
		t.Fatalf("nested image: the pullback would accept %q", nested.Formatted)
	}
}

// sjhqhByPartsCases are log-power integrands with a linear radical whose by-parts remainder is a
// nested request that takes the linear radical route. The first two are RUBI 3.3 rows 144 and 197
// (TestRubiLogarithms3SpecialParametric); the others vary the radical index, the log power and the
// pole.
var sjhqhByPartsCases = []struct {
	expr   string
	params []string
}{
	{"(f+g*x)^(3/2)*(a+b*log(c*(d+e*x)^n))^2", []string{"a", "b", "c", "d", "e", "f", "g", "n"}},
	{"(f+g*x)^(5/2)*(a+b*log(c*(d+e*x)^n))/(d+e*x)", []string{"a", "b", "c", "d", "e", "f", "g", "n"}},
	{"(f+g*x)^(1/2)*(a+b*log(c*(d+e*x)^n))^2", []string{"a", "b", "c", "d", "e", "f", "g", "n"}},
	{"(f+g*x)^(3/2)*(a+b*log(c*(d+e*x)^n))/(d+e*x)", []string{"a", "b", "c", "d", "e", "f", "g", "n"}},
	{"(f+g*x)^(1/2)*log(c*(d+e*x)^n)/(d+e*x)", []string{"c", "d", "e", "f", "g", "n"}},
}

var sjhqhParamSets = []map[string]complex128{
	{"a": complex(1.3, 0.2), "b": complex(0.7, -0.4), "c": complex(1.6, 0.3), "d": complex(2.1, 0.5),
		"e": complex(1.2, -0.3), "f": complex(1.9, 0.4), "g": complex(0.8, 0.2), "n": complex(1.4, 0.1)},
	{"a": complex(-0.6, 0.5), "b": complex(1.1, 0.3), "c": complex(0.9, -0.2), "d": complex(1.5, -0.6),
		"e": complex(0.7, 0.4), "f": complex(2.4, -0.3), "g": complex(1.3, -0.2), "n": complex(0.8, 0.3)},
}

var sjhqhSampleXs = []complex128{
	complex(0.7, 0.3), complex(1.9, 0.4), complex(0.4, -0.6), complex(2.6, 0.2),
}

func sjhqhByPartsKey(expr string) string {
	return blPolySubprocKey("nested-radical-image-sjhqh", expr)
}

func init() {
	for _, tc := range sjhqhByPartsCases {
		tc := tc
		BLRegisterSubprocCase(sjhqhByPartsKey(tc.expr), func(t *testing.T) {
			start := time.Now()
			got, err := IntegrateStringWithParams(tc.expr, "x", tc.params)
			if err != nil {
				t.Fatalf("%s: error: %v", tc.expr, err)
			}
			t.Logf("%s finished in %v: %.200s", tc.expr, time.Since(start), got)
			if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) || isNonElementaryOutputString(got) {
				t.Fatalf("%s: expected an antiderivative, got %q", tc.expr, got)
			}
			for si, set := range sjhqhParamSets {
				bound := map[string]complex128{}
				for _, p := range tc.params {
					bound[p] = set[p]
				}
				v, verr := verifyByComplexADAtRootSumAware(got, tc.expr, "x", bound, sjhqhSampleXs)
				if verr != nil {
					t.Fatalf("%s: verifier error at parameter set %d: %v (answer %q)", tc.expr, si, verr, got)
				}
				if v.checked < 2 {
					t.Fatalf("%s: only %d sample(s) usable at parameter set %d (excluded %v)", tc.expr, v.checked, si, v.excluded)
				}
				if v.worst > 1e-8 {
					t.Fatalf("%s: the answer does not differentiate to the integrand at parameter set %d: worst relative error %.3g\nanswer: %s",
						tc.expr, si, v.worst, got)
				}
				// Negative control: the same checker must reject the answer plus x.
				neg, nerr := verifyByComplexADAtRootSumAware("("+got+") + x", tc.expr, "x", bound, sjhqhSampleXs)
				if nerr != nil {
					t.Fatalf("%s: negative-control verifier error: %v", tc.expr, nerr)
				}
				if neg.checked < 1 || neg.worst <= 1e-3 {
					t.Fatalf("%s: negative control not rejected (checked %d, worst %.3g)", tc.expr, neg.checked, neg.worst)
				}
				t.Logf("%s: parameter set %d: %d samples, worst relative error %.3g; answer + x rejected (%.3g)",
					tc.expr, si, v.checked, v.worst, neg.worst)
			}
		})
	}
}

// The rows end to end, each in a bounded subprocess: with the image a full request they did not
// finish in three minutes; with a nested image they take seconds. The bound is a hang guard, the
// routing itself is pinned by the tests above.
func TestSjhqhLogByPartsRadicalRemaindersEndToEnd(t *testing.T) {
	for _, tc := range sjhqhByPartsCases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			BLRunBounded(t, sjhqhByPartsKey(tc.expr), loadbudget.Scale(120*time.Second))
		})
	}
}
