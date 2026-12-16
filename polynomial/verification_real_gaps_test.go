package polynomial

import (
	"ferratica/parser"
	"strings"
	"testing"
)

func TestVerifyByDifferentiation_HyperbolicFunctionsAreVerified(t *testing.T) {
	tests := []struct {
		name      string
		integrand string
		integral  string
	}{
		{
			name:      "Sinh",
			integrand: "sinh(x)",
			integral:  "cosh(x)",
		},
		{
			name:      "Tanh",
			integrand: "tanh(x)",
			integral:  "log(cosh(x))",
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			ver := VerifyByDifferentiation(tt.integrand, tt.integral, "x")
			if ver == nil {
				t.Fatalf("verification returned nil result")
			}
			if strings.Contains(ver.Details, "skipped: unsupported verification syntax") {
				t.Fatalf("unexpected unsupported-syntax skip: %+v", ver)
			}
			if !ver.Valid {
				t.Fatalf("verification failed: err=%v details=%s", ver.Error, ver.Details)
			}
		})
	}
}

func TestVerifyByDifferentiation_InverseHyperbolicNoSyntaxSkip(t *testing.T) {
	ver := VerifyByDifferentiation("1/sqrt(x^2+1)", "arcsinh(x)", "x")
	if ver == nil {
		t.Fatalf("verification returned nil result")
	}
	if strings.Contains(ver.Details, "skipped: unsupported verification syntax") {
		t.Fatalf("unexpected unsupported-syntax skip: %+v", ver)
	}
	if !ver.Valid {
		t.Fatalf("verification failed: err=%v details=%s", ver.Error, ver.Details)
	}
}

func TestVerifyByDifferentiation_LogTimesDerivativeByTheorem(t *testing.T) {
	ver := VerifyByDifferentiation("log(cos(x))*sin(x)", "-cos(x)*log(cos(x)) + cos(x)", "x")
	if ver == nil {
		t.Fatalf("verification returned nil result")
	}
	if !ver.Valid {
		t.Fatalf("verification failed: err=%v details=%s", ver.Error, ver.Details)
	}
}

func TestVerifyByDifferentiation_ShiftedSinRatioByTheorem(t *testing.T) {
	ver := VerifyByDifferentiation(
		"sin(129*x)/sin(129*x+3)",
		"cos(3)*x + (-sin(3)/(129))*log(sin(129*x+3))",
		"x",
	)
	if ver == nil {
		t.Fatalf("verification returned nil result")
	}
	if !ver.Valid {
		t.Fatalf("verification failed: err=%v details=%s", ver.Error, ver.Details)
	}
}

func TestVerifyByDifferentiation_TrigEvenPowerReductionByTheorem(t *testing.T) {
	for _, integrand := range []string{"sin(x)^6", "cos(x)^6", "tan(x)^6"} {
		parsed, errs := parser.Parse(integrand)
		if len(errs) > 0 {
			t.Fatalf("parse %q failed: %v", integrand, errs[0])
		}
		integral, ok := tryIntegrateTrigEvenPowerReduction(parsed, "x")
		if !ok {
			t.Fatalf("tryIntegrateTrigEvenPowerReduction(%q) did not match", integrand)
		}
		ver := VerifyByDifferentiation(integrand, integral, "x")
		if ver == nil {
			t.Fatalf("verification returned nil result for %s", integrand)
		}
		if !ver.Valid {
			t.Fatalf("verification failed for %s: integral=%q err=%v details=%s", integrand, integral, ver.Error, ver.Details)
		}
	}
}

func TestVerifyByDifferentiation_ChainRuleByTheorem(t *testing.T) {
	ver := VerifyByDifferentiation(
		"cos(sin(sin(x)))*cos(sin(x))*cos(x)",
		"sin(sin(sin(x)))",
		"x",
	)
	if ver == nil {
		t.Fatalf("verification returned nil result")
	}
	if !ver.Valid {
		t.Fatalf("verification failed: err=%v details=%s", ver.Error, ver.Details)
	}
}

func TestVerifyIntegrationResult_AlgebraicWithSkipDisabled(t *testing.T) {
	fNum, fDen, field := buildIntegrandForTest(t, "1/(2*sqrt(x))", "x")

	result, err := Integrate(fNum, fDen, field)
	if err != nil {
		t.Fatalf("Integrate error: %v", err)
	}
	if result == nil {
		t.Fatalf("Integrate returned nil result")
	}

	opts := DefaultVerificationOptions()
	opts.SkipAlgebraic = false
	ver := VerifyIntegrationResult(result, fNum, fDen, field, opts)
	if ver == nil {
		t.Fatalf("verification returned nil result")
	}
	if strings.Contains(ver.Details, "skipped: algebraic extension") {
		t.Fatalf("verification unexpectedly skipped algebraic result with SkipAlgebraic=false: %s", ver.Details)
	}
	if !ver.Valid {
		t.Fatalf("verification failed: err=%v details=%s", ver.Error, ver.Details)
	}
}
