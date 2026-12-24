package polynomial

import (
	"math/big"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

func TestFieldBuilderLambertW_DerivativeFormula(t *testing.T) {
	parsed, errs := parser.Parse("LambertW(x^2)")
	if len(errs) > 0 {
		t.Fatalf("parse error: %s", errs[0].Message)
	}

	builder := NewFieldBuilder("x")
	w, err := builder.BuildNormalized(parsed)
	if err != nil {
		t.Fatalf("BuildNormalized(LambertW(x^2)) failed: %v", err)
	}
	if len(builder.Field.Extensions) != 1 {
		t.Fatalf("expected one LambertW extension, got %d", len(builder.Field.Extensions))
	}
	ext := builder.Field.Extensions[0]
	if ext == nil || ext.Var == "" {
		t.Fatalf("missing LambertW extension metadata: %#v", ext)
	}
	if info := builder.VarToExpr[ext.Var]; info.FuncName != "LambertW" || info.ArgStr != "x^2" {
		t.Fatalf("unexpected display metadata for %s: %#v", ext.Var, info)
	}

	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	onePlusW := w.Add(rationalOne)
	expected := NewRationalConst(big.NewRat(2, 1)).Mul(w).Div(x).Div(onePlusW).Simplify()
	got := builder.Field.DerivOp.DerivRationalFunc(w).Simplify()
	if !IsZeroInField(got.Sub(expected), builder.Field) {
		t.Fatalf("LambertW derivative mismatch: got=%s want=%s", got, expected)
	}
}

func TestFieldBuilderLambertW_NotPurelyLogarithmic(t *testing.T) {
	parsed, errs := parser.Parse("LambertW(x)")
	if len(errs) > 0 {
		t.Fatalf("parse error: %s", errs[0].Message)
	}

	builder := NewFieldBuilder("x")
	if _, err := builder.BuildNormalized(parsed); err != nil {
		t.Fatalf("BuildNormalized(LambertW(x)) failed: %v", err)
	}
	if builder.Field.IsPurelyLogarithmic() {
		t.Fatalf("LambertW extension was misclassified as a purely logarithmic tower")
	}
	if CanUseFastLogPath(builder.Field) {
		t.Fatalf("LambertW extension must not use the Trager pure-log fast path")
	}
	if depth := builder.Field.LogDepth(); depth != 0 {
		t.Fatalf("LambertW extension should not contribute to log depth, got %d", depth)
	}
}

func TestParallelRischPhase4_BronsteinExample1034LambertW(t *testing.T) {
	integrand := "(x^2 + (x^2 + 2)*LambertW(x^2))/(x*(1+LambertW(x^2))^2)"
	parsed, errs := parser.Parse(integrand)
	if len(errs) > 0 {
		t.Fatalf("parse error: %s", errs[0].Message)
	}

	builder := NewFieldBuilder("x")
	rf, err := builder.BuildNormalized(parsed)
	if err != nil {
		t.Fatalf("BuildNormalized(%q) failed: %v", integrand, err)
	}

	h := denDK(builder.Field)
	specials := findSpecialsMV(builder.Field, h, nil)
	foundW := false
	for _, s := range specials {
		if s != nil && strings.HasPrefix(s.String(), "w") {
			foundW = true
			break
		}
	}
	if !foundW {
		t.Fatalf("FindSpecials(hD) did not discover the LambertW generator; specials=%v", specials)
	}

	anti, logTerms, ok := tryParallelIntegratePhase4(rf, builder.Field, time.Time{})
	if !ok {
		t.Fatalf("tryParallelIntegratePhase4 failed for Bronstein Ch.10 Example 10.3.4")
	}

	got := builder.Field.DerivOp.DerivRationalFunc(anti).Simplify()
	for _, term := range logTerms {
		if term.Arg == nil || parallelCoeffIsZero(term.Coeff, builder.Field) {
			continue
		}
		Dq := builder.Field.DerivOp.DerivPolyMV(term.Arg)
		if Dq == nil || Dq.IsZero() {
			continue
		}
		got = got.Add(Dq.Div(NewRationalFunc(term.Arg, polyOne)).Mul(term.Coeff)).Simplify()
	}
	if !IsZeroInField(got.Sub(rf), builder.Field) {
		t.Fatalf("exact verification failed: got derivative %s, want %s (anti=%s logs=%v)", got, rf, anti, logTerms)
	}
}

func TestIntegrateString_BronsteinExample1034LambertW(t *testing.T) {
	integrand := "(x^2 + (x^2 + 2)*LambertW(x^2))/(x*(1+LambertW(x^2))^2)"
	got, err := IntegrateString(integrand, "x")
	if err != nil {
		t.Fatalf("IntegrateString failed: %v", err)
	}
	if !strings.Contains(got, "LambertW(x^2)") || !strings.Contains(got, "log(1 + LambertW(x^2))") {
		t.Fatalf("unexpected LambertW antiderivative display: %s", got)
	}
	if ver := VerifyByDifferentiation(integrand, got, "x"); ver == nil || !ver.Valid {
		t.Fatalf("VerifyByDifferentiation failed for %q -> %q: %#v", integrand, got, ver)
	}
}
