package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-5tum: when the integrator concludes non-elementary on a hyperelliptic
// differential, the trace must NAME the integral -- genus and first/second/third kind -- rather
// than only reporting defeat.
//
// The surfacing is deliberately additive: the internal string API (integrateStringSentinel) still
// returns exactly "Non-elementary integral", because callers such as complex_path_integrals.go compare
// it literally. The public text is the verdict only when one is proved: the third-kind row is a
// decline (a third-kind differential can be elementary; that depends on torsion) and prints
// UndecidedIntegralText.
//
// It is titled "Hyperelliptic classification" to keep it distinct from the algebraic core's
// "Abelian classification", which is a stronger certificate-backed statement emitted only when the
// first/second-kind obstruction verifies. Where both fire they agree; this one additionally names
// the KIND, and it is the only classification available when no certificate was produced.

type classificationCaptureTracer struct {
	NoOpTracer
	steps []string
}

func (c *classificationCaptureTracer) AddStep(title, detail, extra string) {
	c.steps = append(c.steps, title+" | "+detail)
}

func (c *classificationCaptureTracer) classification() string {
	for _, s := range c.steps {
		if strings.HasPrefix(s, "Hyperelliptic classification") {
			return s
		}
	}
	return ""
}

func TestNonElementaryTraceNamesTheIntegral(t *testing.T) {
	cases := []struct{ expr, want string }{
		{"1/sqrt(x^3+x+1)", "genus 1; elliptic integral of the first kind"},
		{"x/sqrt(x^3+x+1)", "genus 1; elliptic integral of the second kind"},
		{"1/((x-1)*sqrt(x^3+x+1))", "genus 1; elliptic integral of the third kind"},
		{"1/sqrt(x^5+x+1)", "genus 2; hyperelliptic Abelian integral of the first kind"},
		{"x/sqrt(x^5+x+1)", "genus 2; hyperelliptic Abelian integral of the first kind"},
		{"1/sqrt(x^4+x+1)", "genus 1; elliptic integral of the first kind"},
	}
	for _, tc := range cases {
		// Public answer: no ELEMENTARY antiderivative. Since RUBI batch 21 the full pipeline follows the core's
		// verdict on some of these (1/sqrt(x^3+x+1)) with a certified Legendre answer, which also qualifies
		// (noElementaryClaim); the verdict and its classification are pinned at the core level below.
		tr := &classificationCaptureTracer{}
		got, err := IntegrateString(tc.expr, "x", tr)
		if err != nil {
			t.Fatalf("%s: %v", tc.expr, err)
		}
		if !noElementaryClaim(tc.expr, got) {
			t.Fatalf("%s: expected no elementary antiderivative, got %q", tc.expr, got)
		}
		// Core level: the verdict text callers compare literally.
		out, err := IntegrateExpr(tc.expr, "x", coreLevelOptions())
		if err != nil || out == nil || out.Formatted != "Non-elementary integral" {
			t.Fatalf("%s: the core must return exactly \"Non-elementary integral\" "+
				"(callers compare it literally), got %+v (err %v)", tc.expr, out, err)
		}
		// The string API emits the classification step when it returns the verdict. When the public answer is a
		// certified special-function antiderivative it names the integral by that answer instead, and the classifier
		// that the step would carry is pinned directly.
		cls := tr.classification()
		if !IsNoElementaryAnswerOutput(got) {
			if cls, err = AlgebraicIntegralClassificationString(tc.expr, "x"); err != nil {
				t.Fatalf("%s: classifier: %v", tc.expr, err)
			}
		}
		if cls == "" {
			t.Fatalf("%s: no Hyperelliptic classification step was emitted", tc.expr)
		}
		if !strings.Contains(cls, tc.want) {
			t.Fatalf("%s: classification step is %q, want it to contain %q", tc.expr, cls, tc.want)
		}
		// The step must also carry its reason, not just a label.
		if !strings.Contains(cls, "reason:") {
			t.Fatalf("%s: classification step must state why: %q", tc.expr, cls)
		}
	}
}

// TestNonElementaryTraceStaysQuietOffFamily: integrands the classifier cannot prove anything about
// must get no step at all, rather than a guess.
func TestNonElementaryTraceStaysQuietOffFamily(t *testing.T) {
	for _, expr := range []string{
		"1/sqrt(x^2+1)",               // genus 0, and elementary anyway
		"1/(sqrt(x^3+1)*sqrt(x^5+1))", // two radicals
		"1/log(x)",                    // not algebraic at all
	} {
		tr := &classificationCaptureTracer{}
		if _, err := IntegrateString(expr, "x", tr); err != nil {
			continue
		}
		if cls := tr.classification(); cls != "" {
			t.Fatalf("%s: classifier must stay silent outside what it can prove, got %q", expr, cls)
		}
	}
}
