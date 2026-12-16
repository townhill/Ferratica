package polynomial

import "testing"

func TestBuildExp_AfterTanLogContext_DoesNotCollapseToOne(t *testing.T) {
	builder := NewFieldBuilder("x")

	// This introduces a structure basis containing tan/log-related primitives.
	_ = buildInBuilder(t, builder, "-log(cos(x))")

	expRat := buildInBuilder(t, builder, "exp(x)").Simplify()
	if IsZeroInField(expRat.Sub(rationalOne), builder.Field) {
		t.Fatalf("expected exp(x) not to collapse to 1 after tan/log context, got %s", expRat.String())
	}
	if countExtensionsOf(builder.Field, ExtensionExp) == 0 {
		t.Fatalf("expected an exp extension to be present after building exp(x)")
	}
}

func TestIntegrateString_TanPlusExp_VerifiesByDifferentiation(t *testing.T) {
	expr := "tan(x)+exp(x)"
	got, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString(%q) error: %v", expr, err)
	}

	ver := VerifyByDifferentiation(expr, got, "x")
	if ver == nil {
		t.Fatalf("VerifyByDifferentiation returned nil for expr=%q result=%q", expr, got)
	}
	if !ver.Valid {
		t.Fatalf("verification failed for expr=%q result=%q: %s", expr, got, ver.Details)
	}
}

func TestCheckExpDependency_DoesNotUseTanBasis(t *testing.T) {
	builder := NewFieldBuilder("x")
	_ = buildInBuilder(t, builder, "tan(x)")

	xRat := NewRationalFunc(NewPolyVar("x"), polyOne)
	dep, err := CheckExpDependency(xRat, builder.Field)
	if err != nil {
		t.Fatalf("CheckExpDependency error: %v", err)
	}
	if dep != nil {
		t.Fatalf("expected no exp dependency for exp(x) in tan-only field, got dependency on %s (%v)", dep.Var, dep.Type)
	}
}
