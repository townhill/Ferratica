package polynomial

import "testing"

func TestIntegrate_TanScaledArgument(t *testing.T) {
	expr := "tan(2*x)"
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
}
