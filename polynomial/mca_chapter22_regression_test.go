package polynomial

import (
	"strings"
	"testing"
)

func TestMCAChapter22_Algorithm2210_Exercise2210RationalCase(t *testing.T) {
	// Modern Computer Algebra, Ex. 22.10 (trace-style rational test case).
	expr := "x^9/(x^7+3*x^6-5*x^5-23*x^4-8*x^3+40*x^2+48*x+16)"
	got, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString failed: %v", err)
	}
	if strings.TrimSpace(got) == "" {
		t.Fatalf("empty integral output")
	}
	if !strings.Contains(got, "log(") {
		t.Fatalf("expected logarithmic terms in rational-output form, got %q", got)
	}
	verifyIntegralNoSkip(t, expr, got)
}

func TestMCAChapter22_Algorithm2219_Example2216Style_EndToEnd(t *testing.T) {
	// Ex. 22.16 style: g=(x^3+x^2)exp(x) should remain in AZ/hyperexponential class.
	expr := "(x^3+x^2)*exp(x)"
	got, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString failed: %v", err)
	}
	if strings.TrimSpace(got) == "" {
		t.Fatalf("empty integral output")
	}
	if !strings.Contains(got, "exp(x)") {
		t.Fatalf("expected hyperexponential-form output, got %q", got)
	}
	verifyIntegralNoSkip(t, expr, got)
}

func TestMCAChapter22_Algorithm2219_Example2220Boundary(t *testing.T) {
	// Ex. 22.20 boundary: for g=1/x, the AZ rational-part solver must report no
	// hyperexponential primitive.
	x := NewPolyOverFieldVar("x")
	azRes, err := azSolveHyperexponentialRationalPart(pofInt(-1), x)
	if err != nil {
		t.Fatalf("azSolveHyperexponentialRationalPart failed: %v", err)
	}
	if azRes == nil || azRes.HasSolution {
		t.Fatalf("expected no AZ rational solution for 1/x, got %+v", azRes)
	}

	// End-to-end integration still succeeds via logarithmic form.
	expr := "1/x"
	got, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString failed: %v", err)
	}
	if !strings.Contains(got, "log(") {
		t.Fatalf("expected logarithmic integral for 1/x, got %q", got)
	}
	verifyIntegralNoSkip(t, expr, got)
}

func TestMCAChapter22_HyperexpBoundary_ExpMinusXOverXUsesEi(t *testing.T) {
	// Hyperexponential boundary where no hyperexponential primitive exists in the
	// same class, but the full integrator may return a special function.
	expr := "exp(-x)/x"
	got, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString failed: %v", err)
	}
	if !strings.Contains(got, "Ei(") {
		t.Fatalf("expected Ei-based result, got %q", got)
	}
	verifyIntegralNoSkip(t, expr, got)
}
