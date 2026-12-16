package polynomial

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestIntegrateStringWithRenderMode_LaTeX(t *testing.T) {
	got, err := IntegrateStringWithRenderMode("1/(x^2+1)", "x", AlgebraicLogDisplayExplicit, OutputSyntaxLaTeX)
	if err != nil {
		t.Fatalf("IntegrateStringWithRenderMode latex error: %v", err)
	}
	if !strings.Contains(got, `\arctan\left(x\right)`) {
		t.Fatalf("expected arctan latex output, got %q", got)
	}
}

func TestIntegrateStringWithRenderMode_TextUnchanged(t *testing.T) {
	got, err := IntegrateStringWithRenderMode("x^2", "x", AlgebraicLogDisplayExplicit, OutputSyntaxText)
	if err != nil {
		t.Fatalf("IntegrateStringWithRenderMode text error: %v", err)
	}
	if strings.Contains(got, `\`) {
		t.Fatalf("expected plain text output, got %q", got)
	}
}

func TestIntegrateStringWithRenderMode_PNG(t *testing.T) {
	requireMathPNGRenderer(t)

	tempDir := t.TempDir()
	t.Setenv("BL_OUTPUT_IMAGE_DIR", tempDir)

	got, err := IntegrateStringWithRenderMode("1/(x^2+1)", "x", AlgebraicLogDisplayExplicit, OutputSyntaxPNG)
	if err != nil {
		t.Fatalf("IntegrateStringWithRenderMode png error: %v", err)
	}
	if filepath.Ext(got) != ".png" {
		t.Fatalf("expected png path output, got %q", got)
	}
	info, statErr := os.Stat(got)
	if statErr != nil {
		t.Fatalf("expected png file at %q: %v", got, statErr)
	}
	if info.Size() == 0 {
		t.Fatalf("png output file is empty: %q", got)
	}
}
