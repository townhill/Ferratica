package polynomial

import (
	"os"
	"path/filepath"
	"regexp"
	"runtime"
	"testing"
)

func TestCoupledDE_DerivPolyOverFieldErrorsNotDiscarded(t *testing.T) {
	_, thisFile, _, ok := runtime.Caller(0)
	if !ok {
		t.Fatal("runtime.Caller failed")
	}
	dir := filepath.Dir(thisFile)
	srcPath := filepath.Join(dir, "coupled_de.go")
	data, err := os.ReadFile(srcPath)
	if err != nil {
		t.Fatalf("failed reading %s: %v", srcPath, err)
	}
	// Regression guard: do not reintroduce patterns that discard DerivPolyOverField
	// errors (e.g. Dq, _ := D.DerivPolyOverField(...)).
	discardPattern := regexp.MustCompile(`(?m)\b[\w]+\s*,\s*_\s*:=\s*[^\\n]*DerivPolyOverField\(`)
	if discardPattern.Match(data) {
		t.Fatalf("coupled_de.go contains discarded DerivPolyOverField errors; propagate errors instead")
	}
}
