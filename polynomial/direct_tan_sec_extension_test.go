package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

func buildDirectTanExpr(t *testing.T, builder *FieldBuilder, expr string) *RationalFunc {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse(%q) failed: %v", expr, errs[0])
	}
	rf, err := builder.BuildNormalized(parsed)
	if err != nil {
		t.Fatalf("build(%q) failed: %v", expr, err)
	}
	return rf.Simplify()
}

func TestFieldBuilder_DirectTanMode_SecDerivative(t *testing.T) {
	builder := NewFieldBuilder("x")
	builder.UseTanDirectExtension = true

	secRF := buildDirectTanExpr(t, builder, "sec(x)")
	expectedRF := buildDirectTanExpr(t, builder, "sec(x)*tan(x)")

	deriv := builder.Field.DerivOp.DerivRationalFunc(secRF).Simplify()
	if !IsZeroInField(deriv.Sub(expectedRF), builder.Field) {
		t.Fatalf("direct tan sec derivative mismatch: D(sec(x))=%s, expected %s", deriv, expectedRF)
	}

	hasAlg := false
	hasTan := false
	for _, ext := range builder.Field.Extensions {
		if ext == nil {
			continue
		}
		if ext.Type == ExtensionAlgebraic {
			hasAlg = true
		}
		if ext.Type == ExtensionTan {
			hasTan = true
		}
	}
	if !hasTan || !hasAlg {
		t.Fatalf("expected direct tan + algebraic sec extensions, got hasTan=%v hasAlg=%v", hasTan, hasAlg)
	}

	sawTan := false
	for _, info := range builder.VarToExpr {
		if info.FuncName != "tan" {
			continue
		}
		sawTan = true
		if strings.Contains(info.ArgStr, "/2") {
			t.Fatalf("direct tan mode should not use half-angle tan extension, got tan(%s)", info.ArgStr)
		}
	}
	if !sawTan {
		t.Fatalf("expected a tan extension entry in VarToExpr")
	}
}

func TestFieldBuilder_DirectTanMode_SinCosConsistency(t *testing.T) {
	builder := NewFieldBuilder("x")
	builder.UseTanDirectExtension = true

	sinRF := buildDirectTanExpr(t, builder, "sin(x)")
	cosRF := buildDirectTanExpr(t, builder, "cos(x)")

	derivSin := builder.Field.DerivOp.DerivRationalFunc(sinRF).Simplify()
	if !IsZeroInField(derivSin.Sub(cosRF), builder.Field) {
		t.Fatalf("direct tan sin/cos mismatch: D(sin(x))=%s, cos(x)=%s", derivSin, cosRF)
	}

	identityRF := buildDirectTanExpr(t, builder, "sin(x)^2+cos(x)^2")
	if !IsZeroInField(identityRF.Sub(rationalOne), builder.Field) {
		t.Fatalf("sin^2+cos^2 identity failed in direct tan mode: %s", identityRF)
	}
}

func TestFieldBuilder_DirectTanMode_SecPropagatesDirectModeError(t *testing.T) {
	builder := NewFieldBuilder("x")
	builder.UseTanDirectExtension = true

	parsed, errs := parser.Parse("sec(unknown_func(x))")
	if len(errs) > 0 {
		t.Fatalf("parse failed: %v", errs[0])
	}
	_, err := builder.BuildNormalized(parsed)
	if err == nil {
		t.Fatalf("expected direct sec build to fail")
	}
	if !strings.Contains(err.Error(), "sec: failed to build direct tan/sec extensions") {
		t.Fatalf("expected sec direct-mode error context, got: %v", err)
	}
}
