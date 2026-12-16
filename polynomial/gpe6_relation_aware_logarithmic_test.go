package polynomial

import (
	"ferratica/parser"
	"strings"
	"testing"
	"time"
)

const gpe6WelzIntegrand = "(-a+x-sqrt(1+a^2))/((-a+x+sqrt(1+a^2))*sqrt((-a+x)*(1+x^2)))"

func TestGPE6BuilderUsesOneRelativeConstantAndOneCurveGenerator(t *testing.T) {
	parsed, errs := parser.Parse(gpe6WelzIntegrand)
	if len(errs) != 0 || parsed == nil {
		t.Fatalf("parse failed: %v", errs)
	}
	builder := newIntegrationServiceBuilder(parsed, "x", []string{"a"})
	if _, err := builder.BuildNormalized(parsed); err != nil {
		t.Fatalf("build failed: %v", err)
	}
	if builder.Field.ConstField == nil || len(builder.Field.ConstField.AlgebraicConstants) != 1 {
		if builder.Field.ConstField != nil {
			for i, ac := range builder.Field.ConstField.AlgebraicConstants {
				t.Logf("constant %d: rep=%v min=%v", i, ac.Rep, ac.MinimalPoly)
			}
		}
		got := 0
		if builder.Field.ConstField != nil {
			got = len(builder.Field.ConstField.AlgebraicConstants)
		}
		t.Fatalf("expected one relative algebraic constant, got %d", got)
	}
	if countExtensionsOf(builder.Field, ExtensionAlgebraic) != 1 {
		t.Fatalf("expected one x-dependent algebraic extension, got %#v", builder.Field.Extensions)
	}
}

func TestGPE6RelationAwareExactCoreReturnsCertifiedTangentLog(t *testing.T) {
	tracer := NewStructuredTracer("x")
	core, err := integrateExprExactCore(gpe6WelzIntegrand, "x", &IntegrateOptions{
		Params:      []string{"a"},
		Verify:      true,
		DisplayMode: AlgebraicLogDisplayExplicit,
	}, tracer)
	if err != nil {
		t.Fatalf("exact core failed: %v", err)
	}
	if core == nil || core.Result == nil {
		t.Fatal("exact core returned no result")
	}
	if !core.Result.IsElementary || len(core.Result.LogParts) != 1 {
		t.Fatalf("expected one certified logarithmic term, got elementary=%v logs=%d reason=%q",
			core.Result.IsElementary, len(core.Result.LogParts), core.Result.NonElementaryReason)
	}
	logPart := core.Result.LogParts[0]
	if logPart.CoeffPoly == nil || logPart.CoeffPoly.Degree() != 2 || logPart.RootCoeffPoly == nil {
		t.Fatalf("expected quadratic residue orbit with tangent multiplicity coefficient, got %#v", logPart)
	}
	if got := logPart.RootCoeffPoly.String(); got != "(1/2)*z" {
		t.Fatalf("tangent divisor must use the half-residue coefficient z/2, got %s", got)
	}
	if core.Verification == nil || !core.Verification.Valid {
		t.Fatalf("exact core did not retain a successful certificate: %#v", core.Verification)
	}
	certified := false
	for _, entry := range tracer.Entries() {
		if entry.Type == IntegrationTraceStep && entry.Title == "Certified verdict" &&
			strings.Contains(entry.Description, "verified elementary") {
			certified = true
			break
		}
	}
	if !certified {
		t.Fatal("trace did not record the exact function-field verification")
	}
}

func TestGPE6WelzParametricRelationAwareLogarithmicIntegral(t *testing.T) {
	done := make(chan struct {
		value string
		err   error
	}, 1)
	go func() {
		value, err := IntegrateStringWithParams(gpe6WelzIntegrand, "x", []string{"a"})
		done <- struct {
			value string
			err   error
		}{value: value, err: err}
	}()

	select {
	case got := <-done:
		if got.err != nil {
			t.Fatalf("gpe6 integration failed: %v", got.err)
		}
		if strings.TrimSpace(got.value) == "" || isNonElementaryOutputString(got.value) {
			t.Fatalf("gpe6 returned no elementary primitive: %q", got.value)
		}
		if strings.Contains(got.value, "c1") || strings.Contains(got.value, "y2") {
			t.Fatalf("gpe6 output leaked internal field generators: %q", got.value)
		}
		if !strings.Contains(got.value, "Σ_{z:") || !strings.Contains(got.value, "log(") ||
			!strings.Contains(got.value, "sqrt(a^2 + 1)") {
			t.Fatalf("gpe6 output did not expose the certified relative RootSum: %q", got.value)
		}
	case <-time.After(parallelLoadTimeout(90 * time.Second)):
		t.Fatal("gpe6 did not terminate within 90s")
	}
}

func TestGPE6RelationAwareTangentFamily(t *testing.T) {
	tests := []struct {
		name   string
		expr   string
		params []string
	}{
		{
			name:   "constant-radical conjugate",
			expr:   "(-a+x+sqrt(1+a^2))/((-a+x-sqrt(1+a^2))*sqrt((-a+x)*(1+x^2)))",
			params: []string{"a"},
		},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			core, err := integrateExprExactCore(tc.expr, "x", &IntegrateOptions{
				Params:      tc.params,
				Verify:      true,
				DisplayMode: AlgebraicLogDisplayExplicit,
			}, NewStructuredTracer("x"))
			if err != nil {
				t.Fatalf("relation-aware family integration failed: %v", err)
			}
			if core == nil || core.Result == nil || !core.Result.IsElementary || len(core.Result.LogParts) == 0 {
				t.Fatalf("expected a certified tangent-log primitive, got %#v", core)
			}
		})
	}
}

func TestGPE6IndependentRadicalParameterIsNotFalselyElementary(t *testing.T) {
	const independent = "(-a+x-s)/((-a+x+s)*sqrt((-a+x)*(1+x^2)))"
	done := make(chan struct {
		core *integrationExactCore
		err  error
	}, 1)
	go func() {
		core, err := integrateExprExactCore(independent, "x", &IntegrateOptions{
			Params:      []string{"a", "s"},
			Verify:      true,
			DisplayMode: AlgebraicLogDisplayExplicit,
		}, NewStructuredTracer("x"))
		done <- struct {
			core *integrationExactCore
			err  error
		}{core: core, err: err}
	}()
	select {
	case result := <-done:
		if result.err != nil {
			t.Fatalf("generic control errored: %v", result.err)
		}
		if result.core != nil && result.core.Result != nil && result.core.Result.IsElementary {
			t.Fatalf("generic independent s was falsely classified elementary: %s",
				FormatIntegrationResult(result.core.Result, "x"))
		}
	case <-time.After(parallelLoadTimeout(30 * time.Second)):
		t.Fatal("generic independent-s control did not terminate within 30s")
	}
}
