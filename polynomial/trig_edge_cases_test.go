package polynomial

import (
	"ferratica/parser"
	"testing"
)

// Regression: tan(x)^2 integrates to tan(x) - arctan(tan(x)) (up to constants/branches)
// and should verify at the polynomial level.
func TestVerification_TanSquared(t *testing.T) {
	const expr = "tan(x)^2"

	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse %q error: %v", expr, errs[0])
	}

	builder := NewFieldBuilder("x")
	fNum, fDen, err := builder.BuildFraction(parsed)
	if err != nil {
		t.Fatalf("build %q error: %v", expr, err)
	}

	field := builder.Field
	if hasTrigFunctions(fNum, fDen) {
		rewNum, rewDen, rewField, err := RewriteTrigToRational(fNum, fDen, field)
		if err != nil {
			t.Fatalf("trig rewrite %q error: %v", expr, err)
		}
		fNum, fDen, field = rewNum, rewDen, rewField
	}

	result, err := Integrate(fNum, fDen, field)
	if err != nil {
		t.Fatalf("Integrate(%q) error: %v", expr, err)
	}

	verification := VerifyIntegrationResult(result, fNum, fDen, field, nil)
	if !verification.Valid {
		t.Fatalf("Verification failed for %q: %v\n%s", expr, verification.Error, verification.Details)
	}
}
