package polynomial

import (
	"ferratica/parser"
	"strings"
	"testing"
)

func TestSimplifyString_RationalCancellation(t *testing.T) {
	got, err := SimplifyString("((x^2-1)/(x-1))", "x")
	if err != nil {
		t.Fatalf("SimplifyString failed: %v", err)
	}

	gotAST, gotErrs := parser.Parse(got)
	if len(gotErrs) > 0 || gotAST == nil {
		t.Fatalf("simplified output is not parseable: %q", got)
	}
	wantAST, wantErrs := parser.Parse("x+1")
	if len(wantErrs) > 0 || wantAST == nil {
		t.Fatalf("test expectation parse failed")
	}

	builder := NewFieldBuilder("x")
	gotRF, err := builder.BuildNormalized(gotAST)
	if err != nil {
		t.Fatalf("failed to normalize simplified output: %v", err)
	}
	wantRF, err := builder.BuildNormalized(wantAST)
	if err != nil {
		t.Fatalf("failed to normalize expected output: %v", err)
	}
	if !IsZeroInField(gotRF.Sub(wantRF), builder.Field) {
		t.Fatalf("expected simplified result equivalent to x+1, got %q", got)
	}
}

func TestSimplifyStringWithRenderMode_LaTeX(t *testing.T) {
	got, err := SimplifyStringWithRenderMode("((x^2-1)/(x-1))", "x", OutputSyntaxLaTeX)
	if err != nil {
		t.Fatalf("SimplifyStringWithRenderMode failed: %v", err)
	}
	if got == "" {
		t.Fatalf("expected non-empty latex output")
	}
}

func TestSimplifyString_InverseHyperbolicCompositions(t *testing.T) {
	cases := []struct {
		expr string
		want string
	}{
		{"cosh(arcsinh(x))", "sqrt(1+x^2)"},
		{"1/cosh(arcsinh(x))", "1/sqrt(1+x^2)"},
		{"sinh(arccosh(x))", "sqrt(x^2-1)"},
		{"x*cosh(arcsinh(x))", "x*sqrt(1+x^2)"},
	}

	for _, tc := range cases {
		got, err := SimplifyString(tc.expr, "x")
		if err != nil {
			t.Fatalf("SimplifyString(%q) failed: %v", tc.expr, err)
		}
		gotAST, gotErrs := parser.Parse(got)
		if len(gotErrs) > 0 || gotAST == nil {
			t.Fatalf("simplified output for %q is not parseable: %q", tc.expr, got)
		}
		wantAST, wantErrs := parser.Parse(tc.want)
		if len(wantErrs) > 0 || wantAST == nil {
			t.Fatalf("test expectation parse failed for %q", tc.want)
		}
		builder := NewFieldBuilder("x")
		gotRF, err := builder.BuildNormalized(gotAST)
		if err != nil {
			t.Fatalf("failed to normalize simplified output for %q: %v", tc.expr, err)
		}
		wantRF, err := builder.BuildNormalized(wantAST)
		if err != nil {
			t.Fatalf("failed to normalize expected output for %q: %v", tc.want, err)
		}
		if !IsZeroInField(gotRF.Sub(wantRF), builder.Field) {
			t.Fatalf("expected %q to simplify to %q, got %q", tc.expr, tc.want, got)
		}
	}
}

func TestSimplifyString_QuadraticSurdDenesting(t *testing.T) {
	cases := []struct {
		expr string
		want string
	}{
		{"sqrt(2+sqrt(3))", "sqrt(3/2) + sqrt(1/2)"},
		{"sqrt(2-sqrt(3))", "sqrt(3/2) - sqrt(1/2)"},
		{"sqrt(3+2*sqrt(2))", "sqrt(2) + 1"},
		{"sqrt(3-2*sqrt(2))", "sqrt(2) - 1"},
	}

	for _, tc := range cases {
		got, err := SimplifyString(tc.expr, "x")
		if err != nil {
			t.Fatalf("SimplifyString(%q) failed: %v", tc.expr, err)
		}
		if got != tc.want {
			t.Fatalf("SimplifyString(%q) = %q, want %q", tc.expr, got, tc.want)
		}
	}
}

func TestSimplifyString_KnownGammaIntegerConstants(t *testing.T) {
	got, err := SimplifyString("Gamma(4)+gamma(2)", "x")
	if err != nil {
		t.Fatalf("SimplifyString(Gamma integer constants) failed: %v", err)
	}
	if got != "7" {
		t.Fatalf("SimplifyString(Gamma integer constants) = %q, want %q", got, "7")
	}
}

func TestSimplifyString_PreservesFractionalPowerGrouping(t *testing.T) {
	got, err := SimplifyString("abs(x - 2^(1/5))", "x")
	if err != nil {
		t.Fatalf("SimplifyString(fractional power grouping) failed: %v", err)
	}
	if !strings.Contains(strings.ReplaceAll(got, " ", ""), "2^(1/5)") {
		t.Fatalf("SimplifyString(fractional power grouping) = %q, want grouped 2^(1/5)", got)
	}
}

func TestSimplifyString_HyperbolicParity(t *testing.T) {
	cases := []struct {
		expr string
		want string
	}{
		{"sinh(-pi)", "-sinh(pi)"},
		{"cosh(-pi)", "cosh(pi)"},
		{"tanh(-pi)", "-tanh(pi)"},
		{"coth(-pi)", "-coth(pi)"},
		{"csch(-pi)", "-csch(pi)"},
		{"sech(-pi)", "sech(pi)"},
	}

	for _, tc := range cases {
		got, err := SimplifyString(tc.expr, "x")
		if err != nil {
			t.Fatalf("SimplifyString(%q) failed: %v", tc.expr, err)
		}
		diff, err := SimplifyString("(("+got+")-("+tc.want+"))", "x")
		if err != nil {
			t.Fatalf("SimplifyString(diff for %q) failed: %v", tc.expr, err)
		}
		if strings.TrimSpace(diff) != "0" {
			t.Fatalf("expected %q to simplify to %q, got %q (diff %q)", tc.expr, tc.want, got, diff)
		}
	}
}
