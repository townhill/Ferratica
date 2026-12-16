package polynomial

import "testing"

func TestIntegrateString_PiTrigConstantSimplification(t *testing.T) {
	testCases := []struct {
		expr             string
		want             string
		equivalentForVer string
	}{
		{expr: "sin(2*pi)", want: "0", equivalentForVer: "0"},
		{expr: "sin(6*π)", want: "0", equivalentForVer: "0"},
		{expr: "cos(2*pi)", want: "x", equivalentForVer: "1"},
		{expr: "cos(3*pi)", want: "-x", equivalentForVer: "-1"},
	}

	for _, tc := range testCases {
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) returned error: %v", tc.expr, err)
			}
			if got != tc.want {
				t.Fatalf("IntegrateString(%q) = %q, want %q", tc.expr, got, tc.want)
			}

			ver := VerifyByDifferentiation(tc.equivalentForVer, got, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for equivalent integrand %q with result %q: %+v", tc.equivalentForVer, got, ver)
			}
		})
	}
}
