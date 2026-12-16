package polynomial

import (
	"math"
	"strings"
	"testing"

	"ferratica/parser"
)

func TestFieldBuilderPiAndEAreSymbolicConstants(t *testing.T) {
	builder := NewFieldBuilder("x")
	parsed, errs := parser.Parse("e*x + pi")
	if len(errs) > 0 {
		t.Fatalf("parse failed: %v", errs[0])
	}

	got, err := builder.BuildNormalized(parsed)
	if err != nil {
		t.Fatalf("BuildNormalized failed: %v", err)
	}
	if rationalFuncDependsOnVar(got, "e") || rationalFuncDependsOnVar(got, "pi") {
		t.Fatalf("pi/e leaked as ordinary variables: %s", got)
	}

	var sawPi, sawE bool
	for name, info := range builder.VarToExpr {
		if info.FuncName != "const" {
			continue
		}
		if !builder.Field.DerivOp.ConstantVars[name] {
			t.Fatalf("constant %s was not registered as a derivation constant", name)
		}
		if d, ok := builder.Field.DerivOp.VarDeriv[name]; ok && d != nil && !d.IsZero() {
			t.Fatalf("constant %s has nonzero derivative %v", name, d)
		}
		switch info.ArgStr {
		case "pi":
			sawPi = true
		case "e":
			sawE = true
		}
	}
	if !sawPi || !sawE {
		t.Fatalf("expected pi and e symbolic constants, got VarToExpr=%v", builder.VarToExpr)
	}
}

func TestZeroValueFieldBuilderInitializesPublicBuildMethods(t *testing.T) {
	var builder FieldBuilder
	parsed, errs := parser.Parse("x + 1")
	if len(errs) > 0 {
		t.Fatalf("parse failed: %v", errs[0])
	}
	got, err := builder.BuildNormalized(parsed)
	if err != nil {
		t.Fatalf("zero-value BuildNormalized failed: %v", err)
	}
	if builder.Field == nil || builder.Field.BaseVar != "x" {
		t.Fatalf("zero-value builder did not initialize base field: %#v", builder.Field)
	}
	if !rationalFuncDependsOnVar(got, "x") {
		t.Fatalf("expected result to depend on x, got %s", got)
	}
}

func TestFieldBuilderNestedSqrtFlatteningAvoidsRedundantInnerExtension(t *testing.T) {
	builder := NewFieldBuilder("x")
	parsed, errs := parser.Parse("sqrt(sqrt(x))")
	if len(errs) > 0 {
		t.Fatalf("parse failed: %v", errs[0])
	}
	if _, err := builder.BuildNormalized(parsed); err != nil {
		t.Fatalf("BuildNormalized failed: %v", err)
	}

	var algebraic []*Extension
	for _, ext := range builder.Field.Extensions {
		if ext.Type == ExtensionAlgebraic {
			algebraic = append(algebraic, ext)
		}
	}
	if len(algebraic) != 1 {
		t.Fatalf("expected one flattened algebraic extension, got %d: %#v", len(algebraic), builder.Field.Extensions)
	}
	if algebraic[0].MinimalPoly == nil || algebraic[0].MinimalPoly.Degree() != 4 {
		t.Fatalf("expected a fourth-root minimal polynomial, got %#v", algebraic[0].MinimalPoly)
	}
}

func TestRootSignRejectsNonFiniteValues(t *testing.T) {
	for _, v := range []float64{math.NaN(), math.Inf(1), math.Inf(-1)} {
		if _, err := rootSign(v); err == nil || !strings.Contains(err.Error(), "not finite") {
			t.Fatalf("expected non-finite rootSign error for %v, got %v", v, err)
		}
	}
}

func TestNewtonStepStagnationRequiresSmallResidual(t *testing.T) {
	f := func(float64) (float64, error) { return 1, nil }
	df := func(float64) (float64, error) { return 1e20, nil }
	if _, err := newtonRoot(f, df, 0, 1e-8, 3); err == nil || !strings.Contains(err.Error(), "residual") {
		t.Fatalf("expected stagnation residual error, got %v", err)
	}
}
