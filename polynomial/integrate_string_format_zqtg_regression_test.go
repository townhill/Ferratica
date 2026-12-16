package polynomial

import (
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

func TestExtractConstantRational_CanonicalZero(t *testing.T) {
	got := extractConstantRational(rationalZero)
	if got == nil || got.Sign() != 0 {
		t.Fatalf("expected 0/1 for canonical zero rational, got: %v", got)
	}
}

func TestIntegrateStringFormat_UsesSingleConstantExtractor(t *testing.T) {
	_, thisFile, _, ok := runtime.Caller(0)
	if !ok {
		t.Fatalf("runtime.Caller failed")
	}
	formatPath := filepath.Join(filepath.Dir(thisFile), "integrate_string_format.go")
	src, err := os.ReadFile(formatPath)
	if err != nil {
		t.Fatalf("read integrate_string_format.go: %v", err)
	}
	text := string(src)

	if strings.Contains(text, "func tryExtractRationalConstant(") {
		t.Fatalf("found deprecated duplicate constant extractor tryExtractRationalConstant")
	}
	if strings.Count(text, "func extractConstantRational(") != 1 {
		t.Fatalf("expected exactly one extractConstantRational helper")
	}
}
