package polynomial

import (
	"math"
	"math/cmplx"
	"strconv"
	"strings"
	"testing"
)

func mustParseFloatForTest(t *testing.T, s string) float64 {
	t.Helper()
	v, err := strconv.ParseFloat(strings.TrimSpace(s), 64)
	if err != nil {
		t.Fatalf("ParseFloat(%q): %v", s, err)
	}
	return v
}

func TestTryEvaluateNumericString_ConfluentHypergeometric1F1(t *testing.T) {
	got, handled, err := TryEvaluateNumericString("Hypergeometric1F1(1,2,1)", 12)
	if err != nil {
		t.Fatalf("TryEvaluateNumericString error: %v", err)
	}
	if !handled {
		t.Fatalf("expected numeric evaluator to handle Hypergeometric1F1")
	}
	want := math.E - 1
	if math.Abs(mustParseFloatForTest(t, got)-want) > 1e-9 {
		t.Fatalf("got %q, want %.12f", got, want)
	}
}

func TestTryEvaluateNumericString_ConfluentHypergeometric1F1LargeNegative(t *testing.T) {
	got, handled, err := TryEvaluateNumericString("Hypergeometric1F1(1,2,-40)", 12)
	if err != nil {
		t.Fatalf("TryEvaluateNumericString error: %v", err)
	}
	if !handled {
		t.Fatalf("expected numeric evaluator to handle Hypergeometric1F1")
	}
	want := (1 - math.Exp(-40)) / 40
	if math.Abs(mustParseFloatForTest(t, got)-want) > 1e-9 {
		t.Fatalf("got %q, want %.12f", got, want)
	}
}

func TestTryEvaluateNumericString_ConfluentHypergeometric1F1ComplexArgument(t *testing.T) {
	got, handled, err := TryEvaluateNumericString("Hypergeometric1F1(1,2,1+i)", 12)
	if err != nil {
		t.Fatalf("TryEvaluateNumericString error: %v", err)
	}
	if !handled {
		t.Fatalf("expected numeric evaluator to handle complex Hypergeometric1F1")
	}
	gotZ, err := parseStandaloneComplex128(got)
	if err != nil {
		t.Fatalf("parseStandaloneComplex128(%q): %v", got, err)
	}
	z := complex(1.0, 1.0)
	want := (cmplx.Exp(z) - 1) / z
	if cmplx.Abs(gotZ-want) > 1e-9 {
		t.Fatalf("got %q (%v), want %v", got, gotZ, want)
	}
}

func TestTryEvaluateNumericString_ConfluentHypergeometric1F1ComplexLargeNegative(t *testing.T) {
	got, handled, err := TryEvaluateNumericString("Hypergeometric1F1(1,2,-20+5*i)", 12)
	if err != nil {
		t.Fatalf("TryEvaluateNumericString error: %v", err)
	}
	if !handled {
		t.Fatalf("expected numeric evaluator to handle complex Hypergeometric1F1")
	}
	gotZ, err := parseStandaloneComplex128(got)
	if err != nil {
		t.Fatalf("parseStandaloneComplex128(%q): %v", got, err)
	}
	z := complex(-20.0, 5.0)
	want := (cmplx.Exp(z) - 1) / z
	if cmplx.Abs(gotZ-want) > 1e-8 {
		t.Fatalf("got %q (%v), want %v", got, gotZ, want)
	}
}

func TestTryEvaluateNumericString_ConfluentHypergeometric1F1ComplexKummerDegenerate(t *testing.T) {
	got, handled, err := TryEvaluateNumericString("Hypergeometric1F1(2,2,1-i)", 12)
	if err != nil {
		t.Fatalf("TryEvaluateNumericString error: %v", err)
	}
	if !handled {
		t.Fatalf("expected numeric evaluator to handle complex Hypergeometric1F1")
	}
	gotZ, err := parseStandaloneComplex128(got)
	if err != nil {
		t.Fatalf("parseStandaloneComplex128(%q): %v", got, err)
	}
	want := cmplx.Exp(complex(1.0, -1.0))
	if cmplx.Abs(gotZ-want) > 1e-9 {
		t.Fatalf("got %q (%v), want %v", got, gotZ, want)
	}
}

func TestTryEvaluateNumericString_ConfluentHypergeometricU(t *testing.T) {
	got, handled, err := TryEvaluateNumericString("HypergeometricU(0,3,5)", 12)
	if err != nil {
		t.Fatalf("TryEvaluateNumericString error: %v", err)
	}
	if !handled {
		t.Fatalf("expected numeric evaluator to handle HypergeometricU")
	}
	if math.Abs(mustParseFloatForTest(t, got)-1) > 1e-12 {
		t.Fatalf("got %q, want 1", got)
	}

	got, handled, err = TryEvaluateNumericString("HypergeometricU(2,3,40)", 12)
	if err != nil {
		t.Fatalf("TryEvaluateNumericString error: %v", err)
	}
	if !handled {
		t.Fatalf("expected numeric evaluator to handle HypergeometricU")
	}
	want := 1.0 / 1600.0
	if math.Abs(mustParseFloatForTest(t, got)-want) > 1e-12 {
		t.Fatalf("got %q, want %.12f", got, want)
	}
}

func TestTryEvaluateNumericString_ConfluentHypergeometricUComplexArgument(t *testing.T) {
	got, handled, err := TryEvaluateNumericString("HypergeometricU(1,2,1+i)", 12)
	if err != nil {
		t.Fatalf("TryEvaluateNumericString error: %v", err)
	}
	if !handled {
		t.Fatalf("expected numeric evaluator to handle complex HypergeometricU")
	}
	gotZ, err := parseStandaloneComplex128(got)
	if err != nil {
		t.Fatalf("parseStandaloneComplex128(%q): %v", got, err)
	}
	want := 1 / complex(1.0, 1.0)
	if cmplx.Abs(gotZ-want) > 1e-9 {
		t.Fatalf("got %q (%v), want %v", got, gotZ, want)
	}
}

func TestTryEvaluateNumericString_ConfluentHypergeometricUNegativeRealBranchCut(t *testing.T) {
	_, handled, err := TryEvaluateNumericString("HypergeometricU(1,2,-1)", 12)
	if !handled {
		t.Fatalf("expected numeric evaluator to recognize HypergeometricU")
	}
	if err == nil || !strings.Contains(err.Error(), "principal branch is cut") {
		t.Fatalf("expected principal-branch cut error, got %v", err)
	}
}

func TestTryEvaluateNumericString_WhittakerFunctions(t *testing.T) {
	for _, expr := range []string{"WhittakerM(1/2,0,2)", "WhittakerW(1/2,0,2)"} {
		got, handled, err := TryEvaluateNumericString(expr, 12)
		if err != nil {
			t.Fatalf("%s: TryEvaluateNumericString error: %v", expr, err)
		}
		if !handled {
			t.Fatalf("%s: expected numeric evaluator to handle expression", expr)
		}
		want := math.Sqrt(2) / math.E
		if math.Abs(mustParseFloatForTest(t, got)-want) > 1e-9 {
			t.Fatalf("%s: got %q, want %.12f", expr, got, want)
		}
	}
}

func TestTryEvaluateNumericString_WhittakerFunctionsComplexArgument(t *testing.T) {
	for _, expr := range []string{"WhittakerM(1/2,0,2*i)", "WhittakerW(1/2,0,2*i)"} {
		got, handled, err := TryEvaluateNumericString(expr, 12)
		if err != nil {
			t.Fatalf("%s: TryEvaluateNumericString error: %v", expr, err)
		}
		if !handled {
			t.Fatalf("%s: expected numeric evaluator to handle expression", expr)
		}
		gotZ, err := parseStandaloneComplex128(got)
		if err != nil {
			t.Fatalf("%s: parseStandaloneComplex128(%q): %v", expr, got, err)
		}
		want := cmplx.Exp(-complex(0, 1)) * cmplx.Sqrt(complex(0, 2))
		if cmplx.Abs(gotZ-want) > 1e-8 {
			t.Fatalf("%s: got %q (%v), want %v", expr, got, gotZ, want)
		}
	}
}

func TestTryEvaluateNumericString_WhittakerNegativeRealBranchCut(t *testing.T) {
	for _, expr := range []string{"WhittakerM(1/2,0,-1)", "WhittakerW(1/2,0,-1)"} {
		_, handled, err := TryEvaluateNumericString(expr, 12)
		if !handled {
			t.Fatalf("%s: expected numeric evaluator to recognize expression", expr)
		}
		if err == nil || !strings.Contains(err.Error(), "principal branch is cut") {
			t.Fatalf("%s: expected principal-branch cut error, got %v", expr, err)
		}
	}
}

func TestTryEvaluateNumericString_LaguerreComplexArgument(t *testing.T) {
	got, handled, err := TryEvaluateNumericString("LaguerreL(2,1+i)", 12)
	if err != nil {
		t.Fatalf("TryEvaluateNumericString error: %v", err)
	}
	if !handled {
		t.Fatalf("expected numeric evaluator to handle complex LaguerreL")
	}
	gotZ, err := parseStandaloneComplex128(got)
	if err != nil {
		t.Fatalf("parseStandaloneComplex128(%q): %v", got, err)
	}
	z := complex(1.0, 1.0)
	want := 1 - 2*z + 0.5*z*z
	if cmplx.Abs(gotZ-want) > 1e-9 {
		t.Fatalf("got %q (%v), want %v", got, gotZ, want)
	}
}

func TestCompileNumericFunction1D_ConfluentHypergeometric(t *testing.T) {
	f, err := compileNumericFunction1D("Hypergeometric1F1(1,2,x)", "x")
	if err != nil {
		t.Fatalf("compileNumericFunction1D error: %v", err)
	}
	got, err := f(1)
	if err != nil {
		t.Fatalf("compiled evaluation error: %v", err)
	}
	want := math.E - 1
	if math.Abs(got-want) > 1e-9 {
		t.Fatalf("got %.12f, want %.12f", got, want)
	}
}
