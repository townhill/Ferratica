package polynomial

import "testing"

func TestIntegrateString_Round9ElementaryMisclassifications(t *testing.T) {
	cases := []string{
		"sqrt(x)*arctan(x)",
		"sinh(x)^3*cosh(x)^2",
		"sinh(x)^2*cosh(x)^3",
		"1/cosh(x)^4",
	}
	for _, expr := range cases {
		t.Run(expr, func(t *testing.T) {
			got, err := IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", expr, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) unexpectedly returned non-elementary", expr)
			}
			ver := VerifyByDifferentiation(expr, got, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q -> %q: %#v", expr, got, ver)
			}
		})
	}
}

func TestIntegrateString_Round9ArctanSquareRemainsNonElementary(t *testing.T) {
	got, err := IntegrateString("arctan(x)^2", "x")
	if err != nil {
		t.Fatalf("IntegrateString(arctan(x)^2) error: %v", err)
	}
	if !noElementaryClaim("arctan(x)^2", got) { // undecided, or a certified dilogarithm answer (batch 22)
		t.Fatalf("IntegrateString(arctan(x)^2) = %q, want no elementary antiderivative", got)
	}
}
