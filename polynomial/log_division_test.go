package polynomial

import "testing"

func TestIntegrate_LogOfDivisionArgs(t *testing.T) {
	for _, expr := range []string{
		"log(1/x)",
		"log((x+1)/(x-1))",
	} {
		t.Run(expr, func(t *testing.T) {
			fNum, fDen, field := buildIntegrandForTest(t, expr, "x")
			res, err := Integrate(fNum, fDen, field)
			if err != nil {
				t.Fatalf("Integrate(%q) error: %v", expr, err)
			}
			if res == nil || !res.IsElementary {
				t.Fatalf("Integrate(%q) expected elementary, got %+v", expr, res)
			}
			ver := VerifyIntegrationResult(res, fNum, fDen, field, nil)
			if !ver.Valid {
				t.Fatalf("verification failed for %q: %v\n%s", expr, ver.Error, ver.Details)
			}
		})
	}
}
