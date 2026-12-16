package polynomial

import (
	"os"
	"path/filepath"
	"regexp"
	"runtime"
	"testing"
)

// Regression guard for Ferratica-crtp:
// avoid chaining .Add() directly off DerivRationalFunc(b) without nil checks.
func TestPrimitive_DerivRationalFuncB_IsNilGuarded(t *testing.T) {
	_, thisFile, _, ok := runtime.Caller(0)
	if !ok {
		t.Fatalf("runtime.Caller failed")
	}
	primitivePath := filepath.Join(filepath.Dir(thisFile), "primitive.go")
	src, err := os.ReadFile(primitivePath)
	if err != nil {
		t.Fatalf("read primitive.go: %v", err)
	}

	unsafePattern := regexp.MustCompile(`DerivRationalFunc\(b\)\s*\.\s*Add\(`)
	if unsafePattern.Match(src) {
		t.Fatalf("found nil-unsafe DerivRationalFunc(b).Add(...) chain in primitive.go")
	}
}
