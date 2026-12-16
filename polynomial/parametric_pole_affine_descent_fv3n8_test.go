package polynomial

import (
	"testing"
	"time"
)

var parametricPoleDescentCases = []struct {
	expr   string
	params []string
}{
	{"(b*x+c*x^2)^(3/2)/(d+e*x)", []string{"b", "c", "d", "e"}},
	{"(b*x+c*x^2)^(3/2)/(d+e*x)^2", []string{"b", "c", "d", "e"}},
	{"(b*x+c*x^2)^(5/2)/(d+e*x)", []string{"b", "c", "d", "e"}},
	{"sqrt(a+b*x+c*x^2)/(d+e*x)", []string{"a", "b", "c", "d", "e"}},
}

func init() {
	for _, tc := range parametricPoleDescentCases {
		tc := tc
		BLRegisterSubprocCase(blPolySubprocKey("parametric-pole-descent-fv3n8", tc.expr), func(t *testing.T) {
			out, err := IntegrateExpr(tc.expr, "x", &IntegrateOptions{Params: tc.params, AllowSplit: true, AllowHeuristics: true, Verify: true})
			if err != nil || out == nil || out.Certificate == nil || out.Certificate.Method != "parameter-affine-descent" {
				t.Fatalf("%s: expected affine descent, got %+v, %v", tc.expr, out, err)
			}
			if IsNoElementaryAnswerOutput(out.Formatted) || verifyAntiderivativeNumericVerdict(tc.expr, out.Formatted, "x", tc.params) != numericDerivativePass {
				t.Fatalf("%s: answer failed independent derivative check: %s", tc.expr, out.Formatted)
			}
			if !radicalTransportVerifies(out.Formatted, tc.expr, "x", radicalTransportBindings(tc.params)) {
				t.Fatalf("%s: answer failed complex derivative checks with both signs of parameters: %s", tc.expr, out.Formatted)
			}
			if verifyAntiderivativeNumericVerdict(tc.expr, "(101/100)*("+out.Formatted+")", "x", tc.params) != numericDerivativeFail {
				t.Fatalf("%s: tampered answer must not certify", tc.expr)
			}
		})
	}
}

func TestParametricPoleAffineDescentRegression(t *testing.T) {
	for _, tc := range parametricPoleDescentCases {
		t.Run(tc.expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("parametric-pole-descent-fv3n8", tc.expr), parallelLoadTimeout(60*time.Second))
		})
	}
}

func TestAffineDescentPrefersPoleShift(t *testing.T) {
	expr := mustParseForTest(t, "(b*x+c*x^2)^(3/2)/(d+f*x)")
	rads, ok := collectAffineDescentRadicands(expr, "x")
	if !ok {
		t.Fatal("radicand collection failed")
	}
	poles := collectAffineDescentLinearFactors(expr, "x", true)
	cand, ok := chooseAffineDescentWithPolePreference(rads, poles, poles, "u")
	if !ok || !cand.poleShift {
		t.Fatalf("expected pole shift, got %+v", cand)
	}
	// d + f*(lambda*u + mu) must equal u exactly.
	image := composePolyOverFieldAffine(poles[0], cand.lambda, cand.mu, "u")
	if !polyOverFieldCoeffAt(image, 0).IsZero() || !polyOverFieldCoeffAt(image, 1).IsOne() {
		t.Fatalf("pole image = %s, want u", image)
	}
}
