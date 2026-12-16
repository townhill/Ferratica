package polynomial

import (
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

func TestCoupledDECancelTan_UsesLambdaT(t *testing.T) {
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
	src := string(data)

	start := strings.Index(src, "func CoupledDECancelTan")
	if start < 0 {
		t.Fatalf("CoupledDECancelTan not found in %s", srcPath)
	}
	end := strings.Index(src[start:], "func coupledDEDirect")
	if end < 0 {
		t.Fatalf("could not locate end of CoupledDECancelTan in %s", srcPath)
	}
	block := src[start : start+end]

	if !strings.Contains(block, "LambdaT(") {
		t.Fatalf("expected CoupledDECancelTan to use LambdaT(D, fieldVar)")
	}
	if strings.Contains(block, "EtaT(") {
		t.Fatalf("CoupledDECancelTan must not use EtaT(D, fieldVar)")
	}
}
