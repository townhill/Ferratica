package polynomial

import (
	"fmt"
	"io"
	"os"
	"strings"
	"testing"
)

func captureStdout(t *testing.T, fn func()) string {
	t.Helper()
	orig := os.Stdout
	r, w, err := os.Pipe()
	if err != nil {
		t.Fatalf("os.Pipe failed: %v", err)
	}
	os.Stdout = w

	fn()

	_ = w.Close()
	os.Stdout = orig
	out, err := io.ReadAll(r)
	if err != nil {
		t.Fatalf("ReadAll failed: %v", err)
	}
	return string(out)
}

func TestTraceHeaderAndResultIncludeEducationalGuidance(t *testing.T) {
	tr := NewConsoleTracer()
	out := captureStdout(t, func() {
		tr.PrintHeader("x", "x")
		tr.PrintResult("x", "x", "(1/2)*x^2")
	})

	if !strings.Contains(out, "How to read this trace:") {
		t.Fatalf("trace header missing guidance block:\n%s", out)
	}
	if !strings.Contains(out, "Classification:") || !strings.Contains(out, "Elementary antiderivative found.") {
		t.Fatalf("trace result missing elementary interpretation:\n%s", out)
	}
}

func TestDifferentiationTraceHeaderAndResultIncludeEducationalGuidance(t *testing.T) {
	tr := NewConsoleTracer()
	out := captureStdout(t, func() {
		tr.PrintDifferentiationHeader("x^3", "x")
		tr.PrintDifferentiationResult("x^3", "x", "3*x^2")
	})

	if !strings.Contains(out, "How to read this trace:") {
		t.Fatalf("differentiation trace header missing guidance block:\n%s", out)
	}
	if !strings.Contains(out, "Symbolic Differentiation Trace") {
		t.Fatalf("differentiation trace header missing title:\n%s", out)
	}
	if !strings.Contains(out, "d/dx (x^3) = 3*x^2") {
		t.Fatalf("differentiation trace result missing final derivative:\n%s", out)
	}
}

func TestTraceResultIncludesNonElementaryInterpretation(t *testing.T) {
	tr := NewConsoleTracer()
	out := captureStdout(t, func() {
		tr.PrintResult("sin(x)/x", "x", "Non-elementary integral")
	})

	if !strings.Contains(out, "No verified elementary antiderivative was returned by the current integration path.") {
		t.Fatalf("trace result missing conservative non-elementary interpretation:\n%s", out)
	}
	if !strings.Contains(out, "structured") || !strings.Contains(out, "certificate") {
		t.Fatalf("trace result should distinguish unsupported residuals from certified non-elementarity:\n%s", out)
	}
	if strings.Contains(out, "Non-elementary integral + C") {
		t.Fatalf("trace result should not append + C to a non-antiderivative placeholder:\n%s", out)
	}
}

func TestTraceResultIncludesSpecialFunctionInterpretation(t *testing.T) {
	tr := NewConsoleTracer()
	out := captureStdout(t, func() {
		tr.PrintResult("x*(1+x^3)^(1/4)", "x", "x^2/2*Hypergeometric2F1(-1/4, 2/3, 5/3, -(x^3))")
	})

	// A special-function answer is not a proof of non-elementarity, and a direct PrintResult knows
	// no verification record: the old "Certified non-elementary ... outside the elementary class"
	// claimed both from the answer's function names (steps-mode spec F3, Ferratica-ducgu).
	if !strings.Contains(out, "Antiderivative expressed with special functions.") {
		t.Fatalf("trace result missing special-function interpretation:\n%s", out)
	}
	if !strings.Contains(out, "does not by itself prove") || strings.Contains(out, "Certified") || strings.Contains(out, "outside the elementary class") {
		t.Fatalf("trace result overclaims for a special-function answer:\n%s", out)
	}
}

func TestTraceShowsNormalizationSection(t *testing.T) {
	tr := NewConsoleTracer()
	out := captureStdout(t, func() {
		_, _ = IntegrateString("exp(log(x))", "x", tr)
	})

	if !strings.Contains(out, "Normalization Rewrites") {
		t.Fatalf("expected normalization section in trace, got:\n%s", out)
	}
}

func TestTraceShowsAdditiveDecompositionRecoverySection(t *testing.T) {
	// The additive-decomposition section runs when the global exact core does not deliver an
	// answer. This test used to rely on 1/sqrt(x^2+1) + cos(x) failing globally -- but that
	// failure was a FALSE negative of the hypertangent case, which dropped the remainder in k
	// (Ferratica-rhzgu T4); the core now integrates the sum directly, so the input no longer
	// exercises this section. No natural input with a genuine global decline and term-wise
	// success was found (sums of independent radicals are handled up front, and nested radicals
	// such as sqrt(x+sqrt(x)) fail term-wise too), and pinning another false negative would be
	// dishonest. So the global decline is made explicit: the hypertangent polynomial step is
	// forced to fail -- a typed decline, reported as undecided, never as a proof -- for the
	// global field only (it carries the algebraic generator as well as x and t; cos(x) alone
	// is integrated over Q(x)(t) or by a trig route and is untouched). The trace must then show
	// the term-by-term recovery.
	orig := integrateHypertangentPolynomialMainFn
	defer func() { integrateHypertangentPolynomialMainFn = orig }()
	integrateHypertangentPolynomialMainFn = func(p *PolyOverField, D *DiffOperator, fieldVar string) (*IntegrateHypertangentPolynomialResult, error) {
		if D != nil && len(D.VarDeriv) > 2 {
			return nil, fmt.Errorf("forced decline of the global hypertangent polynomial step")
		}
		return orig(p, D, fieldVar)
	}

	tr := NewConsoleTracer()
	var got string
	out := captureStdout(t, func() {
		got, _ = IntegrateString("1/sqrt(x^2+1) + cos(x)", "x", tr)
	})

	if !strings.Contains(out, "Additive Decomposition") {
		t.Fatalf("expected additive decomposition section in trace, got:\n%s", out)
	}
	if !strings.Contains(out, "Recovered") {
		t.Fatalf("expected additive recovery step in trace, got:\n%s", out)
	}
	if ver := VerifyByDifferentiation("1/sqrt(x^2+1) + cos(x)", got, "x"); ver == nil || !ver.Valid {
		t.Fatalf("recovered answer %q fails derivative verification", got)
	}
}

func TestDifferentiateStringTraceShowsWorkingFieldAndDerivative(t *testing.T) {
	tr := NewConsoleTracer()
	out := captureStdout(t, func() {
		_, _ = DifferentiateString("exp(log(x))", "x", tr)
	})

	if !strings.Contains(out, "Choose Differential Field Representation") {
		t.Fatalf("expected field-construction section in differentiation trace, got:\n%s", out)
	}
	if !strings.Contains(out, "Differentiate in Working Field") {
		t.Fatalf("expected differentiation section in trace, got:\n%s", out)
	}
	if !strings.Contains(out, "Final derivative") {
		t.Fatalf("expected final derivative step in trace, got:\n%s", out)
	}
}
