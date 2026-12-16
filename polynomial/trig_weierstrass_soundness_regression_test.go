package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

func TestTrigRewriteSoundness_DirectTanUsesFullAngle(t *testing.T) {
	parsed, errs := parser.Parse("1/(1+tan(x))^2")
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse failed: %v", errs)
	}
	builder := newIntegrationServiceBuilder(parsed, "x", nil)
	fNum, fDen, err := builder.BuildFraction(parsed)
	if err != nil {
		t.Fatalf("build failed: %v", err)
	}
	_, _, field, err := RewriteTrigToRational(fNum, fDen, builder.Field)
	if err != nil {
		t.Fatalf("trig rewrite failed: %v", err)
	}
	ext := field.GetTopExtension()
	if ext == nil || ext.Type != ExtensionTan || ext.Operand == nil {
		t.Fatalf("expected tangent extension, got %#v", ext)
	}
	if got := ext.Operand.String(); got != "x" {
		t.Fatalf("direct tangent rewrite must retain u=tan(x), operand=%q", got)
	}
}

func TestTrigRewriteSoundness_AffinePhaseRoundTrip(t *testing.T) {
	parsed, errs := parser.Parse("e^x*cos(4+3*x)")
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse failed: %v", errs)
	}
	builder := newIntegrationServiceBuilder(parsed, "x", nil)
	if _, err := builder.BuildNormalized(parsed); err != nil {
		t.Fatalf("build failed: %v", err)
	}
	var tanVar string
	for _, ext := range builder.Field.Extensions {
		if ext != nil && ext.Type == ExtensionTan {
			tanVar = ext.Var
			break
		}
	}
	if tanVar == "" {
		t.Fatal("expected affine half-angle tangent extension")
	}
	if got := strings.ReplaceAll(deriveWeierstrassTrigArg(builder, tanVar), " ", ""); got != "3*x+4" {
		t.Fatalf("half-angle reconstruction must double the complete affine operand; got %q", got)
	}
	core, err := integrateExprExactCore("e^x*cos(4+3*x)", "x", DefaultIntegrateOptions(), NoOpTracer{})
	if err != nil {
		t.Fatalf("exact core failed: %v", err)
	}
	if core == nil || core.Result == nil {
		t.Fatal("exact core returned no result")
	}
	if got := strings.ReplaceAll(core.Result.TrigArg, " ", ""); got != "" && got != "3*x+4" {
		t.Fatalf("exact result carried a corrupt affine trig argument %q", got)
	}
	if got, ok := applyWeierstrassPostProcess(core.Result, "x", core.Builder); ok {
		compact := strings.ReplaceAll(got, " ", "")
		if !strings.Contains(compact, "3*x+4") {
			t.Fatalf("Weierstrass rational-part reconstruction lost the affine phase: %q", got)
		}
	}
}

func TestTrigIntegrationSoundness_RubiAuditFamily(t *testing.T) {
	cases := []string{
		"1/(1+tan(x))^2",
		"1/tan(x)^3",
		"sqrt(2+3*cos(x))*tan(x)",
		"e^x*cos(4+3*x)",
		"(1+tan(x)^2)/(1-tan(x)^2)",
		"1/tan(x)^5",
		"(1/2-3*cot(x))*(3-2*cot(x))^3",
		"cos(5*x)/sin(x)^5",
		"sin(4*x)/sin(x)^4",
		"(5-tan(x)-6*tan(x)^2)/(1+3*tan(x))^3",
		"sin(x)^2/cos(2*x)",
		"sin(x)^3/cos(3*x)",
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			assertCircularTrigPrimitive(t, expr)
		})
	}
}
