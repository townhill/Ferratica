package polynomial

import (
	"ferratica/parser"
	"testing"
)

// Regression: building exp(2*x)/(exp(x)+1) must not fail due to exp dependency ordering.
func TestIntegrate_Exp2xOverExpxPlus1(t *testing.T) {
	const expr = "exp(2*x)/(exp(x)+1)"

	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse %q error: %v", expr, errs[0])
	}

	builder := NewFieldBuilder("x")
	fNum, fDen, err := builder.BuildFraction(parsed)
	if err != nil {
		t.Fatalf("BuildFraction(%q) error: %v", expr, err)
	}

	res, err := Integrate(fNum, fDen, builder.Field)
	if err != nil {
		t.Fatalf("Integrate(%q) error: %v", expr, err)
	}

	verification := VerifyIntegrationResult(res, fNum, fDen, builder.Field, nil)
	if !verification.Valid {
		t.Fatalf("Verification failed for %q: %v\n%s", expr, verification.Error, verification.Details)
	}
}

// Regression: mixed exp and hyperbolic rewrite should stay in the same exp generator.
func TestIntegrate_ExpTimesCosh(t *testing.T) {
	const expr = "exp(2*x)*cosh(4*x)"

	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse %q error: %v", expr, errs[0])
	}

	builder := NewFieldBuilder("x")
	fNum, fDen, err := builder.BuildFraction(parsed)
	if err != nil {
		t.Fatalf("BuildFraction(%q) error: %v", expr, err)
	}

	res, err := Integrate(fNum, fDen, builder.Field)
	if err != nil {
		t.Fatalf("Integrate(%q) error: %v", expr, err)
	}

	rewrittenNum, rewrittenDen, newField, err := RewriteHyperbolicToExponential(fNum, fDen, builder.Field)
	if err != nil {
		t.Fatalf("RewriteHyperbolicToExponential(%q) error: %v", expr, err)
	}

	verification := VerifyIntegrationResult(res, rewrittenNum, rewrittenDen, newField, nil)
	if !verification.Valid {
		t.Fatalf("Verification failed for %q: %v\n%s", expr, verification.Error, verification.Details)
	}
}
