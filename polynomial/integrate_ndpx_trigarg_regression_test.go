package polynomial

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestIntegrate_ReturnPathsUseWithTrigArgWrapper(t *testing.T) {
	srcPath := filepath.Join("integrate.go")
	data, err := os.ReadFile(srcPath)
	if err != nil {
		t.Fatalf("read %s: %v", srcPath, err)
	}
	src := string(data)

	if strings.Contains(src, "_ = withTrigArg") {
		t.Fatalf("Integrate should not suppress withTrigArg usage via '_ = withTrigArg'")
	}
	if strings.Contains(src, "return attachSubstitutions(") {
		t.Fatalf("Integrate has a return path that bypasses withTrigArg wrapper")
	}
}
