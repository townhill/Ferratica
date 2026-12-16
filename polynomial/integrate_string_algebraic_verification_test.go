package polynomial

import "testing"

func TestShouldForceAlgebraicStringVerification(t *testing.T) {
	coeff := NewPolyOverFieldMonomial("z", rationalOne, 2).Add(NewPolyOverFieldConst(rationalOne))
	argNoZ := NewPolyOverFieldMonomial("t", rationalOne, 2).Add(NewPolyOverFieldConst(rationalOne))
	argWithZ := NewPolyOverFieldMonomial("z", rationalOne, 1).Add(NewPolyOverFieldConst(rationalOne))

	force := shouldForceAlgebraicStringVerification(&IntegrationResult{
		IsElementary: true,
		LogParts: []LogPart{{
			CoeffPoly: coeff,
			ArgPoly:   argNoZ,
		}},
	})
	if !force {
		t.Fatalf("expected forcing algebraic verification when ArgPoly has no z")
	}

	force = shouldForceAlgebraicStringVerification(&IntegrationResult{
		IsElementary: true,
		LogParts: []LogPart{{
			CoeffPoly: coeff,
			ArgPoly:   argWithZ,
		}},
	})
	if force {
		t.Fatalf("did not expect forcing algebraic verification when ArgPoly depends on z")
	}
}

func TestIntegrateString_RejectsUnverifiedAlgebraicLogForEllipticTrigRadicals(t *testing.T) {
	cases := []string{
		"sqrt(sin(x))",
		"sqrt(cos(x))",
	}
	for _, expr := range cases {
		got, err := IntegrateString(expr, "x")
		if err != nil {
			t.Fatalf("IntegrateString(%q) error: %v", expr, err)
		}
		if got != "Non-elementary integral" && !specialAnswerCertifies(expr, got) { // or a certified Legendre E (batch 22)
			t.Fatalf("IntegrateString(%q) = %q, want %q or a certified special-function answer", expr, got, "Non-elementary integral")
		}
	}
}
