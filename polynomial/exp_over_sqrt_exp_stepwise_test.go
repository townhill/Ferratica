package polynomial

import (
	"ferratica/parser"
	"testing"
)

func TestStepwiseFormatting_ExpOver1PlusSqrtExp(t *testing.T) {
	// This is a regression guard for a bug where the final string output became
	// "(3)*log(exp(x))" (clearly wrong) for exp(x)/(1+sqrt(exp(x))).
	//
	// We run the same formatting pipeline as IntegrateString, step by step, and
	// ensure we don't lose the expected sqrt(exp(x)) structure.
	expr := "exp(x)/(1+sqrt(exp(x)))"
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse error: %v", errs[0])
	}

	builder := NewFieldBuilder("x")
	fNum, fDen, err := builder.BuildFraction(parsed)
	if err != nil {
		t.Fatalf("BuildFraction: %v", err)
	}
	fNum, fDen = reorderFieldAndPolynomials(builder.Field, fNum, fDen)

	res, err := Integrate(fNum, fDen, builder.Field, nil)
	if err != nil {
		t.Fatalf("Integrate: %v", err)
	}
	if res == nil || !res.IsElementary {
		t.Fatalf("expected elementary result, got: %+v", res)
	}

	out := FormatIntegrationResult(res, "x")
	out = builder.FormatWithSubstitution(out)

	// The integral should involve sqrt(exp(x)) in any reasonable form.
	if !contains(out, "sqrt(exp(x))") {
		t.Logf("fNum=%s", fNum)
		t.Logf("fDen=%s", fDen)
		for i, ext := range builder.Field.Extensions {
			if ext == nil {
				continue
			}
			t.Logf("ext[%d]=%s", i, describeExtension(ext))
			if ext.MinimalPoly != nil {
				t.Logf("  minpoly=%s", ext.MinimalPoly)
			}
		}
		t.Logf("raw formatted=%s", FormatIntegrationResult(res, "x"))
		t.Logf("substituted=%s", out)
		t.Fatalf("after substitution missing sqrt(exp(x)): %s", out)
	}

	steps := []struct {
		name string
		fn   func(string) string
	}{
		{"simplifyExpPowers", func(s string) string { return simplifyExpPowers(s, builder) }},
		{"simplifyFuncPowerParens", simplifyFuncPowerParens},
		{"simplifySqrtPowers", simplifySqrtPowers},
		{"convertExpToHyperbolic", func(s string) string { return convertExpToHyperbolic(s, "x") }},
		{"ApplyVarSubstitutions", func(s string) string { return ApplyVarSubstitutions(s, res.VarSubstitutions) }},
		{"substituteTanHalfGenerator #1", func(s string) string { return substituteTanHalfGenerator(s, "x", res.TrigArg, "t") }},
		{"substituteTanHalfGenerator #2", func(s string) string { return substituteTanHalfGenerator(s, "x", res.TrigArg, "t") }},
		{"simplifyTanHalfAngle", func(s string) string { return simplifyTanHalfAngle(s, "x") }},
		{"ApplyTrigSimplification", func(s string) string { return ApplyTrigSimplification(s, "x") }},
		{"stripLeadingConstant", stripLeadingConstant},
		{"simplifyRedundantMultDiv", func(s string) string { return simplifyRedundantMultDiv(s, "x") }},
		{"sanitizeCancellingOutput", sanitizeCancellingOutput},
	}

	for _, step := range steps {
		out = step.fn(out)
		if !contains(out, "sqrt(exp(x))") {
			t.Fatalf("after %s missing sqrt(exp(x)): %s", step.name, out)
		}
	}
}

func contains(s, substr string) bool {
	return len(substr) == 0 || (len(s) >= len(substr) && (func() bool {
		// strings.Contains without importing strings in this test file.
		for i := 0; i+len(substr) <= len(s); i++ {
			if s[i:i+len(substr)] == substr {
				return true
			}
		}
		return false
	})())
}
