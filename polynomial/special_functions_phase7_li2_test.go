package polynomial

import (
	"strings"
	"testing"
)

func TestSpecialFunctionsPhase7_Li2Fallback(t *testing.T) {
	testCases := []struct {
		name      string
		expr      string
		wantToken string
		minCount  int
	}{
		{name: "Li2Basic", expr: "log(1-x)/x", wantToken: "Li_2(", minCount: 1},
		{name: "Li2PlusVariant", expr: "log(x+1)/x", wantToken: "Li_2(", minCount: 1},
		{name: "Li2QuadraticArg", expr: "log(1-x^2)/x", wantToken: "Li_2(", minCount: 1},
		{name: "Li2DifferenceFamily", expr: "(log(1+2*x)-log(1+3*x))/x", wantToken: "Li_2(", minCount: 2},
		// Not Li_2(-3*x) - Li_2(-2*x) alone: the logarithm of the quotient is off by 2*pi*i from the difference of the
		// logarithms for -1/2 < x < -1/3 (Ferratica-uvrv3).
		{name: "Li2DifferenceViaLogQuotient", expr: "log((1+2*x)/(1+3*x))/x", wantToken: "polylog(2,", minCount: 2},
		{name: "Li2DifferenceNegativeShift", expr: "(log(1-2*x)-log(1-3*x))/x", wantToken: "Li_2(", minCount: 2},
		{name: "Li2ByParts_LogOverOnePlus", expr: "log(x)/(1+x)", wantToken: "Li_2(", minCount: 1},
		{name: "Li2ByParts_LogOverOneMinus", expr: "log(x)/(1-x)", wantToken: "Li_2(", minCount: 1},
		{name: "Li2ByParts_AffineScaled", expr: "log(2*x)/(1+2*x)", wantToken: "Li_2(", minCount: 1},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			res, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			if !strings.Contains(res, tc.wantToken) {
				t.Fatalf("IntegrateString(%q) = %q, want token %q", tc.expr, res, tc.wantToken)
			}
			if tc.minCount > 0 && strings.Count(res, tc.wantToken) < tc.minCount {
				t.Fatalf("IntegrateString(%q) = %q, expected at least %d occurrences of %q", tc.expr, res, tc.minCount, tc.wantToken)
			}
			ver := VerifyByDifferentiation(tc.expr, res, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("result did not verify by differentiation: expr=%q result=%q details=%v err=%v", tc.expr, res, ver.Details, ver.Error)
			}
		})
	}
}

func TestSpecialFunctionsPhase7_ArctanOverXDelegatesToTi2Phase14(t *testing.T) {
	res, err := IntegrateString("arctan(x)/x", "x")
	if err != nil {
		t.Fatalf("IntegrateString(arctan(x)/x) error: %v", err)
	}
	if !strings.Contains(res, "Ti_2(") {
		t.Fatalf("IntegrateString(arctan(x)/x) = %q, want Ti_2 token", res)
	}
	ver := VerifyByDifferentiation("arctan(x)/x", res, "x")
	if ver == nil || !ver.Valid {
		t.Fatalf("result did not verify by differentiation: result=%q details=%v err=%v", res, ver.Details, ver.Error)
	}
}
