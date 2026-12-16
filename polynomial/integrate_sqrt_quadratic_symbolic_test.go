package polynomial

import (
	"testing"
	"time"

	"ferratica/parser"
)

// TestSqrtQuadraticInSinCos_Bridge is the ymj7 target: ∫√(P+Q·sin²x)/sin(x) dx and
// the cos analogue, with P,Q symbolic — solved by the t=cos/t=sin bridge into the
// general √-quadratic decomposition (Bronstein Ch. 5, symbolic coefficients). The
// reported case is √(A²+B²sin²x)/sin(x). Each result is checked numerically (over
// random parameter values), since the symbolic verifier blows up on these forms.
var sqrtQuadraticInSinCosBridgeCases = []struct {
	expr   string
	params []string
}{
	{"sqrt(A^2+B^2*sin(x)^2)/sin(x)", []string{"A", "B"}}, // the reported target
	{"sqrt(A^2+B^2*cos(x)^2)/cos(x)", []string{"A", "B"}}, // cos analogue
	{"sqrt(4+9*sin(x)^2)/sin(x)", nil},                    // concrete
	{"sqrt(1+sin(x)^2)/sin(x)", nil},                      // A=B=1
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The table is hoisted so the registration
// and the test cannot drift apart. The bound is a LAST-RESORT HANG BOUND.
func init() {
	for _, tc := range sqrtQuadraticInSinCosBridgeCases {
		tc := tc
		BLRegisterSubprocCase(blPolySubprocKey("sqrt-quadratic-sincos-bridge", tc.expr), func(t *testing.T) {
			r, err := IntegrateString(tc.expr, "x", NoOpTracer{})
			if err != nil {
				t.Fatalf("%s: error %v", tc.expr, err)
			}
			if r == "" || IsNoElementaryAnswerOutput(r) {
				t.Fatalf("%s: expected elementary, got %q", tc.expr, r)
			}
			if !verifyAntiderivativeNumeric(tc.expr, r, "x", tc.params) {
				t.Fatalf("%s -> %q: does not verify numerically", tc.expr, r)
			}
		})
	}
}

func TestSqrtQuadraticInSinCos_Bridge(t *testing.T) {
	for _, tc := range sqrtQuadraticInSinCosBridgeCases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("sqrt-quadratic-sincos-bridge", tc.expr),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
func TestSqrtQuadraticInSinCos_DirectVerifies(t *testing.T) {
	for _, e := range []string{
		"sqrt(A^2+B^2*sin(x)^2)/sin(x)",
		"sqrt(4+9*sin(x)^2)/sin(x)",
	} {
		parsed, errs := parser.Parse(e)
		if len(errs) > 0 {
			t.Fatalf("%s parse: %v", e, errs)
		}
		res, ok := tryIntegrateSqrtQuadraticInSinCos(parsed, "x")
		if !ok {
			t.Fatalf("%s: bridge declined", e)
		}
		params := extractSymbolicParams(parsed, "x")
		if !verifyAntiderivativeNumeric(e, res, "x", params) {
			t.Fatalf("%s -> %q: bridge result does not verify", e, res)
		}
	}
}

// TestParametricRadicalSkip_NoFalsePositives guards the secondary-verification skip:
// non-parametric radicals (only the variable, or pure numerics) must NOT be skipped —
// they still integrate and verify normally.
func TestParametricRadicalSkip_NoFalsePositives(t *testing.T) {
	for _, e := range []string{
		"sqrt(1-x^2)", "sqrt(1-x^2)/x", "1/sqrt(1-x^2)", "x/sqrt(1-x^2)",
		"sqrt(4+9*sin(x)^2)/sin(x)", // concrete radical (no parameters)
	} {
		if containsParametricRadical(e, "x") {
			t.Errorf("%s: wrongly flagged as a parametric radical (no parameters present)", e)
		}
		res, err := IntegrateString(e, "x", NoOpTracer{})
		if err != nil || res == "" || IsNoElementaryAnswerOutput(res) {
			t.Fatalf("%s: regression, got %q (err %v)", e, res, err)
		}
	}
	// Positive control: the reported integrand IS a parametric radical.
	if !containsParametricRadical("sqrt(A^2+B^2*sin(x)^2)/sin(x)", "x") {
		t.Errorf("parametric radical not detected on the reported integrand")
	}
}
