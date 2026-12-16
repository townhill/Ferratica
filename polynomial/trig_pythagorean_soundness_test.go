package polynomial

import (
	"testing"
	"time"
)

// TestPythagoreanSqrt_AdditionNotSimplified is a soundness regression: the
// Pythagorean square identity only holds for SUBTRACTION
// (1 - sin² = cos², 1 - cos² = sin²). The addition forms 1 + sin² and 1 + cos²
// have no elementary square root and must NOT be simplified. A prior bug rewrote
// sqrt(1 + sin(x)^2) to cos(x), which made ∫sqrt(1+sin²x) dx return the WRONG
// answer sin(x) and ∫sqrt(1+sin²x)/sin(x) dx the WRONG answer log(sin(x)) — and
// because the differentiation verifier shared the simplification, it rubber-stamped
// them as valid.
func TestPythagoreanSqrt_AdditionNotSimplified(t *testing.T) {
	// Direct simplifier: addition forms must be left intact; subtraction forms
	// must still collapse (no regression).
	mustNotSimplify := map[string]string{
		"sqrt(1+sin(x)^2)": "cos(x)",
		"sqrt(1+cos(x)^2)": "sin(x)",
	}
	for in, forbidden := range mustNotSimplify {
		if got := SimplifyPythagoreanIdentity(in, "x"); got == forbidden {
			t.Fatalf("SimplifyPythagoreanIdentity(%q) wrongly = %q (1+trig² is not a perfect square)", in, got)
		}
	}
	mustSimplify := map[string]string{
		"sqrt(1-sin(x)^2)": "cos(x)",
		"sqrt(1-cos(x)^2)": "sin(x)",
	}
	for in, want := range mustSimplify {
		if got := SimplifyPythagoreanIdentity(in, "x"); got != want {
			t.Fatalf("SimplifyPythagoreanIdentity(%q) = %q, want %q (regression in the valid identity)", in, got, want)
		}
	}

	// Verifier soundness: the historical regression also made the string
	// differentiator accept these wrong primitives because verification reused the
	// same unsound sqrt(1+trig^2) rewrite. Guard that path directly.
	for _, c := range []struct {
		integrand string
		wrong     string
	}{
		{"sqrt(1+sin(x)^2)", "sin(x)"},
		{"sqrt(1+sin(x)^2)/sin(x)", "log(sin(x))"},
		{"sqrt(1+cos(x)^2)", "-sin(x)"},
	} {
		if v := VerifyByDifferentiation(c.integrand, c.wrong, "x"); v != nil && v.Valid && !v.IsSkipped() {
			t.Fatalf("VerifyByDifferentiation(%q, %q) accepted a known-wrong primitive: %#v", c.integrand, c.wrong, v)
		}
		if verifyAntiderivativeNumeric(c.integrand, c.wrong, "x", nil) {
			t.Fatalf("numeric verifier accepted known-wrong primitive %q for %q", c.wrong, c.integrand)
		}
	}

	// End-to-end: the previously-wrong answers must not be produced, and any result
	// returned must genuinely differentiate back to the integrand.
	type tc struct {
		expr      string
		forbidden string // a known WRONG closed form that must never be returned
	}
	for _, c := range []tc{
		{"sqrt(1+sin(x)^2)", "sin(x)"}, // ∫√(1+sin²) ≠ sin(x) (it is EllipticE)
		{"sqrt(1+sin(x)^2)/sin(x)", "log(sin(x))"},
		{"sqrt(1+cos(x)^2)", "-sin(x)"},
	} {
		res, err := IntegrateString(c.expr, "x", NoOpTracer{})
		if err != nil {
			t.Fatalf("%s: unexpected error %v", c.expr, err)
		}
		if res == c.forbidden {
			t.Fatalf("%s: returned the known WRONG answer %q", c.expr, res)
		}
		if res != "" && !IsNoElementaryAnswerOutput(res) {
			// Accept either verifier: VerifyByDifferentiation handles EllipticE forms
			// but is unreliable on arcsin (e.g. the √(1+sin²x)/sin x bridge answer),
			// where the finite-difference numeric verifier is authoritative.
			v := VerifyByDifferentiation(c.expr, res, "x")
			symOK := v != nil && v.Valid
			if !symOK && !verifyAntiderivativeNumeric(c.expr, res, "x", nil) {
				t.Fatalf("%s -> %q: result does not verify (sym=%#v)", c.expr, res, v)
			}
		}
	}

	// The valid subtraction-identity integrals must still work end-to-end.
	for _, expr := range []string{
		"sqrt(1-sin(x)^2)/sin(x)", // cos/sin = cot ⇒ log(sin(x))
		"sqrt(1-sin(x)^2)",        // = ∫cos = sin(x)
		"sqrt(1-cos(x)^2)",        // = ∫sin = -cos(x)
	} {
		res, err := IntegrateString(expr, "x", NoOpTracer{})
		if err != nil || res == "" || IsNoElementaryAnswerOutput(res) {
			t.Fatalf("%s: expected elementary result, got %q (err %v)", expr, res, err)
		}
		if v := VerifyByDifferentiation(expr, res, "x"); v == nil || !v.Valid {
			t.Fatalf("%s -> %q: verification failed: %#v", expr, res, v)
		}
	}
}

// TestSqrtQuadraticInSin_NoCrash is a robustness regression for the reported
// failure: ∫ sqrt(A^2+B^2*sin(x)^2)/sin(x) dx crashed with
// "failed to compute integral basis: ... PolyModInverse: elements are not coprime".
// The integral-basis modular reduction can stall on a denominator that is not
// invertible modulo the minimal polynomial; that is a computational limitation, so
// the integrator must degrade to a conservative non-elementary result, never error.
var sqrtQuadraticInSinCases = []string{
	"sqrt(A^2+B^2*sin(x)^2)/sin(x)",
	"sqrt(A^2+B^2*sin(x)^2)",
	"sqrt(1+B^2*sin(x)^2)/sin(x)",
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The bound is a LAST-RESORT HANG BOUND,
// not a performance assertion.
func init() {
	for _, expr := range sqrtQuadraticInSinCases {
		expr := expr
		BLRegisterSubprocCase(blPolySubprocKey("trig-pythagorean-soundness", expr), func(t *testing.T) {
			if _, err := IntegrateString(expr, "x", NoOpTracer{}); err != nil {
				t.Fatalf("%s: must not error, got %v", expr, err)
			}
		})
	}
}

func TestSqrtQuadraticInSin_NoCrash(t *testing.T) {
	for _, expr := range sqrtQuadraticInSinCases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("trig-pythagorean-soundness", expr),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
