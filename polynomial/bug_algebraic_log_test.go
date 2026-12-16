package polynomial

import (
	"testing"
)

func TestAlgebraicLog(t *testing.T) {
	// int(sqrt(1-x^2)/x)
	// Expected: ln((1-sqrt(1-x^2))/x) + sqrt(1-x^2) (or equivalent).

	tracer := NewConsoleTracer()

	cases := []struct {
		name string
		expr string
	}{
		{name: "Sqrt_over_X", expr: "sqrt(1-x^2)/x"},
		{name: "Scaled", expr: "3*sqrt(1-x^2)/x"},
		{name: "Negative", expr: "-sqrt(1-x^2)/x"},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			res, err := IntegrateString(tc.expr, "x", tracer)
			if err != nil {
				t.Fatalf("Integration failed: %v", err)
			}
			t.Logf("Result: %s", res)

			if IsNoElementaryAnswerOutput(res) {
				t.Fatalf("Unexpected non-elementary result: %s", res)
			}
			if !containsCommutativeProduct(res, "sqrt") {
				t.Errorf("Result missing sqrt term: %s", res)
			}
			if !containsCommutativeProduct(res, "log") {
				t.Errorf("Result missing log term: %s", res)
			}
			ver := VerifyByDifferentiation(tc.expr, res, "x")
			if ver == nil || !ver.Valid {
				t.Errorf("Result did not verify: %s details=%v err=%v", res, ver.Details, ver.Error)
			}
		})
	}
}
