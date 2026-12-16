package polynomial

import (
	"strings"
	"testing"
	"time"
)

func TestNestedRadicalRationalization(t *testing.T) {
	t.Run("sqrt(1+sqrt(x))", func(t *testing.T) {
		result, err := IntegrateString("sqrt(1+sqrt(x))", "x")
		if err != nil {
			t.Fatalf("IntegrateString failed: %v", err)
		}
		if IsNoElementaryAnswerOutput(result) || strings.Contains(result, "Σ") {
			t.Fatalf("Expected elementary nested radical result, got: %s", result)
		}
		if !strings.Contains(result, "sqrt") {
			t.Fatalf("Expected sqrt form in result, got: %s", result)
		}
	})

	t.Run("1/sqrt(1+sqrt(x))", func(t *testing.T) {
		result, err := IntegrateString("1/sqrt(1+sqrt(x))", "x")
		if err != nil {
			t.Fatalf("IntegrateString failed: %v", err)
		}
		if strings.Contains(result, "Σ") {
			t.Fatalf("Expected to avoid residue reduction, got: %s", result)
		}
	})

	t.Run("1/(x*sqrt(1+sqrt(x)))", func(t *testing.T) {
		expr := "1/(x*sqrt(1+sqrt(x)))"
		result, err := IntegrateString(expr, "x")
		if err != nil {
			t.Fatalf("IntegrateString failed: %v", err)
		}
		if IsNoElementaryAnswerOutput(result) || strings.Contains(result, "Σ") {
			t.Fatalf("Expected elementary logarithmic nested radical result, got: %s", result)
		}
		for _, want := range []string{"log", "sqrt(1+sqrt(x))"} {
			if !strings.Contains(result, want) {
				t.Fatalf("expected %q in result, got: %s", want, result)
			}
		}
		verify := VerifyByDifferentiation(expr, result, "x")
		if verify == nil || !verify.Valid {
			t.Fatalf("verification failed for %q -> %q: %#v", expr, result, verify)
		}
	})

	t.Run("reciprocal shifted sqrt difference rationalizes", func(t *testing.T) {
		cases := []string{
			"1/(sqrt(x)-sqrt(x-1))",
			"1/(-(-1+x)^(1/2)+x^(1/2))",
		}
		for _, expr := range cases {
			result := integrateOrTimeout(t, expr, "x", 10*time.Second)
			if strings.TrimSpace(result) == "" || IsNoElementaryAnswerOutput(result) {
				t.Fatalf("expected elementary rationalized radical primitive for %q, got: %s", expr, result)
			}
			for _, want := range []string{"sqrt(x)", "sqrt(x - 1)"} {
				if !strings.Contains(result, want) {
					t.Fatalf("expected %q in primitive for %q, got: %s", want, expr, result)
				}
			}
		}
	})

	t.Run("chain u prime over u sqrt one plus sqrt u", func(t *testing.T) {
		expr := "(2*x)/(x^2*sqrt(1+sqrt(x^2)))"
		result, err := IntegrateString(expr, "x")
		if err != nil {
			t.Fatalf("IntegrateString failed: %v", err)
		}
		if IsNoElementaryAnswerOutput(result) || strings.Contains(result, "Σ") {
			t.Fatalf("Expected elementary logarithmic chain result, got: %s", result)
		}
		verify := VerifyByDifferentiation(expr, result, "x")
		if verify == nil || !verify.Valid {
			t.Fatalf("verification failed for %q -> %q: %#v", expr, result, verify)
		}
	})

	t.Run("x/sqrt(1+sqrt(x^2+1))", func(t *testing.T) {
		result, err := IntegrateString("x/sqrt(1+sqrt(x^2+1))", "x")
		if err != nil {
			t.Fatalf("IntegrateString failed: %v", err)
		}
		if strings.Contains(result, "Σ") || IsNoElementaryAnswerOutput(result) {
			t.Fatalf("Expected elementary nested radical result, got: %s", result)
		}
		verify := VerifyByDifferentiation("x/sqrt(1+sqrt(x^2+1))", result, "x")
		if verify == nil || !verify.Valid {
			t.Fatalf("verification failed for %q -> %q: %#v", "x/sqrt(1+sqrt(x^2+1))", result, verify)
		}
	})

	t.Run("x/sqrt(1+sqrt(3*x^2+1))", func(t *testing.T) {
		expr := "x/sqrt(1+sqrt(3*x^2+1))"
		result, err := IntegrateString(expr, "x")
		if err != nil {
			t.Fatalf("IntegrateString failed: %v", err)
		}
		if strings.Contains(result, "Σ") || IsNoElementaryAnswerOutput(result) {
			t.Fatalf("Expected elementary nested radical result, got: %s", result)
		}
		verify := VerifyByDifferentiation(expr, result, "x")
		if verify == nil || !verify.Valid {
			t.Fatalf("verification failed for %q -> %q: %#v", expr, result, verify)
		}
	})

	t.Run("sqrt one plus x over x plus nested sqrt", func(t *testing.T) {
		expr := "sqrt(1+x)/(x+sqrt(1+sqrt(1+x)))"
		result, err := IntegrateString(expr, "x")
		if err != nil {
			t.Fatalf("IntegrateString failed: %v", err)
		}
		if strings.Contains(result, "Σ") || strings.Contains(result, "cbrt(") || len(result) > 350 {
			t.Fatalf("expected compact rationalized nested-radical primitive, got: %s", result)
		}
		for _, want := range []string{"sqrt(5)", "sqrt(1+sqrt(1+x))", "log("} {
			if !strings.Contains(result, want) {
				t.Fatalf("expected %q in result, got: %s", want, result)
			}
		}
		verify := VerifyByDifferentiation(expr, result, "x")
		if verify == nil || !verify.Valid {
			t.Fatalf("verification failed for %q -> %q: %#v", expr, result, verify)
		}
	})

	t.Run("reciprocal x minus nested sqrt rationalizes", func(t *testing.T) {
		expr := "1/(x-sqrt(1+sqrt(1+x)))"
		result := integrateOrTimeout(t, expr, "x", 5*time.Second)
		if IsNoElementaryAnswerOutput(result) {
			t.Fatalf("expected elementary nested-radical reciprocal primitive, got: %s", result)
		}
		for _, want := range []string{"sqrt(5)", "sqrt(1+sqrt(1+x))", "log("} {
			if !strings.Contains(result, want) {
				t.Fatalf("expected %q in result, got: %s", want, result)
			}
		}
		verify := VerifyByDifferentiation(expr, result, "x")
		if verify == nil || !verify.Valid {
			t.Fatalf("verification failed for %q -> %q: %#v", expr, result, verify)
		}
	})

	t.Run("reciprocal x plus nested sqrt rationalizes", func(t *testing.T) {
		expr := "1/(x+sqrt(1+sqrt(1+x)))"
		result := integrateOrTimeout(t, expr, "x", 5*time.Second)
		if IsNoElementaryAnswerOutput(result) {
			t.Fatalf("expected elementary nested-radical reciprocal primitive, got: %s", result)
		}
		for _, want := range []string{"sqrt(5)", "sqrt(1+sqrt(1+x))", "log("} {
			if !strings.Contains(result, want) {
				t.Fatalf("expected %q in result, got: %s", want, result)
			}
		}
		verify := VerifyByDifferentiation(expr, result, "x")
		if verify == nil || !verify.Valid {
			t.Fatalf("verification failed for %q -> %q: %#v", expr, result, verify)
		}
	})

	t.Run("reciprocal one plus asinh nested radical rationalizes", func(t *testing.T) {
		cases := []string{
			"1/(1+sqrt(x+sqrt(1+x^2)))",
			"3/(1+sqrt(x+sqrt(1+x^2)))",
		}
		for _, expr := range cases {
			result := integrateOrTimeout(t, expr, "x", 5*time.Second)
			if strings.TrimSpace(result) == "" || IsNoElementaryAnswerOutput(result) {
				t.Fatalf("expected elementary asinh-nested radical primitive for %q, got: %s", expr, result)
			}
			compact := strings.ReplaceAll(result, " ", "")
			for _, want := range []string{"sqrt(x+sqrt(1+x^2))", "log(1+sqrt(x+sqrt(1+x^2)))", "log(x+sqrt(1+x^2))"} {
				if !strings.Contains(compact, want) {
					t.Fatalf("expected %q in result for %q, got: %s", want, expr, result)
				}
			}
			verify := VerifyByDifferentiation(expr, result, "x")
			if verify == nil || !verify.Valid {
				t.Fatalf("verification failed for %q -> %q: %#v", expr, result, verify)
			}
		}
	})

	t.Run("lcm radical root sum avoids special candidate hang", func(t *testing.T) {
		expr := "x/(1+x^(1/2)+x^(1/3)+x^(1/4))"
		result := integrateOrTimeout(t, expr, "x", 5*time.Second)
		if IsNoElementaryAnswerOutput(result) {
			t.Fatalf("expected elementary LCM-radical result, got: %s", result)
		}
		for _, want := range []string{"Σ_{", "x^(1/12)"} {
			if !strings.Contains(result, want) {
				t.Fatalf("expected %q in result, got: %s", want, result)
			}
		}
	})

	t.Run("dependent nested sqrt verification does not panic", func(t *testing.T) {
		expr := "x/(x+sqrt(1-sqrt(1+x)))"
		result := integrateOrTimeout(t, expr, "x", 10*time.Second)
		if strings.TrimSpace(result) == "" {
			t.Fatalf("expected a symbolic integration result for %q", expr)
		}
		compact := strings.ReplaceAll(result, " ", "")
		for _, want := range []string{"sqrt(1-sqrt(1+x))", "sqrt(5)", "atanh("} {
			if !strings.Contains(compact, want) {
				t.Fatalf("expected %q in result, got: %s", want, result)
			}
		}
		verify := VerifyByDifferentiation(expr, result, "x")
		if verify == nil || !verify.Valid {
			t.Fatalf("verification failed for %q -> %q: %#v", expr, result, verify)
		}
	})

	t.Run("nested radical over quadratic denominator does not hang", func(t *testing.T) {
		expr := "sqrt(x+sqrt(1+x))/((1+x^2)*sqrt(1+x))"
		result := integrateOrTimeout(t, expr, "x", 10*time.Second)
		if strings.TrimSpace(result) == "" || IsNoElementaryAnswerOutput(result) {
			t.Fatalf("expected exact rationalized root-sum result for %q, got: %s", expr, result)
		}
		for _, want := range []string{"atanh(", "arctan(", "sqrt(1-i)", "sqrt(1+i)", "sqrt(x+sqrt(1+x))"} {
			if !strings.Contains(result, want) {
				t.Fatalf("expected %q in result, got: %s", want, result)
			}
		}
	})

	t.Run("nested radical over quadratic denominator without sqrt factor does not hang", func(t *testing.T) {
		expr := "sqrt(x+sqrt(1+x))/(1+x^2)"
		result := integrateOrTimeout(t, expr, "x", 10*time.Second)
		if strings.TrimSpace(result) == "" || IsNoElementaryAnswerOutput(result) {
			t.Fatalf("expected exact rationalized root-sum result for %q, got: %s", expr, result)
		}
		for _, want := range []string{"Σ_{", "4*r^6-8*r^5+8*r+4", "sqrt(x+sqrt(1+x))-sqrt(1+x)", "log("} {
			if !strings.Contains(result, want) {
				t.Fatalf("expected %q in result, got: %s", want, result)
			}
		}
	})

	t.Run("shifted nested radical pole reduction", func(t *testing.T) {
		expr := "sqrt(x+sqrt(1+x))/x^2"
		result := integrateOrTimeout(t, expr, "x", 10*time.Second)
		if strings.TrimSpace(result) == "" || IsNoElementaryAnswerOutput(result) {
			t.Fatalf("expected elementary shifted nested-radical pole primitive for %q, got: %s", expr, result)
		}
		compact := strings.ReplaceAll(result, " ", "")
		for _, want := range []string{"arctan(", "atanh(", "sqrt(x+sqrt(1+x))/x"} {
			if !strings.Contains(compact, want) {
				t.Fatalf("expected %q in result, got: %s", want, result)
			}
		}
		verify := VerifyByDifferentiation(expr, result, "x")
		if verify == nil || !verify.Valid {
			t.Fatalf("verification failed for %q -> %q: %#v", expr, result, verify)
		}
	})

	t.Run("reciprocal shifted nested radical pole reduction", func(t *testing.T) {
		expr := "sqrt(1/x+sqrt(1+1/x))"
		result := integrateOrTimeout(t, expr, "x", 10*time.Second)
		if strings.TrimSpace(result) == "" || IsNoElementaryAnswerOutput(result) {
			t.Fatalf("expected elementary reciprocal shifted nested-radical primitive for %q, got: %s", expr, result)
		}
		compact := strings.ReplaceAll(result, " ", "")
		for _, want := range []string{"arctan(", "atanh(", "x*sqrt(1/x+sqrt(1+1/x))"} {
			if !strings.Contains(compact, want) {
				t.Fatalf("expected %q in result, got: %s", want, result)
			}
		}
		verify := VerifyByDifferentiation(expr, result, "x")
		if verify == nil || !verify.Valid {
			t.Fatalf("verification failed for %q -> %q: %#v", expr, result, verify)
		}
	})

	t.Run("sqrt2 sqrtx nested radical does not hang", func(t *testing.T) {
		expr := "sqrt(sqrt(2)+sqrt(x)+sqrt(2+2*x+sqrt(8)*sqrt(x)))"
		result := integrateOrTimeout(t, expr, "x", 10*time.Second)
		if strings.TrimSpace(result) == "" || IsNoElementaryAnswerOutput(result) {
			t.Fatalf("expected exact split-radical result for %q, got: %s", expr, result)
		}
		for _, want := range []string{"2/15", "sqrt(2)", "sqrt(x)", "x^(3/2)"} {
			if !strings.Contains(result, want) {
				t.Fatalf("expected %q in result, got: %s", want, result)
			}
		}
	})

	t.Run("one plus sqrtx nested quadratic radical rationalizes", func(t *testing.T) {
		expr := "sqrt(1+sqrt(x)+sqrt(1+2*x+2*sqrt(x)))"
		result := integrateOrTimeout(t, expr, "x", 10*time.Second)
		if strings.TrimSpace(result) == "" || IsNoElementaryAnswerOutput(result) {
			t.Fatalf("expected elementary nested-radical primitive for %q, got: %s", expr, result)
		}
		compact := strings.ReplaceAll(result, " ", "")
		for _, want := range []string{"2/15", "x^(3/2)", "sqrt(1+sqrt(x)+sqrt(1+2*x+2*sqrt(x)))"} {
			if !strings.Contains(compact, want) {
				t.Fatalf("expected %q in result, got: %s", want, result)
			}
		}
		verify := VerifyByDifferentiation(expr, result, "x")
		if verify == nil || !verify.Valid {
			t.Fatalf("verification failed for %q -> %q: %#v", expr, result, verify)
		}
	})

	t.Run("equivalent one plus sqrtx nested quadratic radical rationalizes", func(t *testing.T) {
		tests := []string{
			"sqrt(1+sqrt(x)+sqrt((1+sqrt(x))^2+x))",
			"sqrt(sqrt(x)+1+sqrt(x+(sqrt(x)+1)^2))",
		}
		for _, expr := range tests {
			result := integrateOrTimeout(t, expr, "x", 10*time.Second)
			if strings.TrimSpace(result) == "" || IsNoElementaryAnswerOutput(result) {
				t.Fatalf("expected elementary nested-radical primitive for %q, got: %s", expr, result)
			}
			if !strings.Contains(result, "sqrt(") || !strings.Contains(result, "2/15") {
				t.Fatalf("expected compact split primitive for %q, got: %s", expr, result)
			}
			verify := VerifyByDifferentiation(expr, result, "x")
			if verify == nil || !verify.Valid {
				t.Fatalf("verification failed for %q -> %q: %#v", expr, result, verify)
			}
		}
	})

	t.Run("constant plus sqrtx nested quadratic split handles unexpanded radicand", func(t *testing.T) {
		expr := "sqrt(sqrt(2)+sqrt(x)+sqrt((sqrt(2)+sqrt(x))^2+x))"
		result := integrateOrTimeout(t, expr, "x", 10*time.Second)
		if strings.TrimSpace(result) == "" || IsNoElementaryAnswerOutput(result) {
			t.Fatalf("expected elementary split primitive for %q, got: %s", expr, result)
		}
		for _, want := range []string{"2/15", "sqrt(2)", "sqrt(x)", "x^(3/2)"} {
			if !strings.Contains(result, want) {
				t.Fatalf("expected %q in result, got: %s", want, result)
			}
		}
		verify := VerifyByDifferentiation(expr, result, "x")
		if verify == nil || !verify.Valid {
			t.Fatalf("verification failed for %q -> %q: %#v", expr, result, verify)
		}
	})

	t.Run("sec nested radical rationalizes", func(t *testing.T) {
		expr := "sqrt(-sqrt(-1+sec(x))+sqrt(1+sec(x)))"
		result := integrateOrTimeout(t, expr, "x", 10*time.Second)
		if strings.TrimSpace(result) == "" || IsNoElementaryAnswerOutput(result) {
			t.Fatalf("expected exact root-sum result for %q, got: %s", expr, result)
		}
		// "sec(x)" and "(1-r)": the sign factor sqrt(-1+sec(x))/(sqrt(1+sec(x))*tan((1/2)*x)) that
		// makes the answer valid for x < 0 as well, and the shift log((u-r)/(1-r)) that makes it
		// continuous across x = 0 (Ferratica-d523). The differentiation checks are in
		// sec_nested_radical_branch_d523_test.go.
		for _, want := range []string{"Σ_{", "r^8+1", "sqrt(sqrt(2))", "tan((1/2)*x)", "sec(x)", "/(1-r)"} {
			if !strings.Contains(result, want) {
				t.Fatalf("expected %q in result, got: %s", want, result)
			}
		}
	})
}

func TestCharlwoodInverseTrigRegressions(t *testing.T) {
	t.Run("arcsin nested radical hermite stall is cleanly unsupported", func(t *testing.T) {
		expr := "arcsin(-sqrt(x)+sqrt(1+x))"
		result := integrateOrTimeout(t, expr, "x", 10*time.Second)
		if strings.TrimSpace(result) == "" {
			t.Fatalf("expected clean integration response for %q, got empty result", expr)
		}
		if strings.Contains(result, "HermiteReduce") || strings.Contains(result, "multiplicity measure") {
			t.Fatalf("internal Hermite reduction invariant leaked for %q: %s", expr, result)
		}
	})

	t.Run("sin over sqrt one minus sin sixth", func(t *testing.T) {
		expr := "sin(x)/sqrt(1-sin(x)^6)"
		result := integrateOrTimeout(t, expr, "x", 10*time.Second)
		if strings.TrimSpace(result) == "" || IsNoElementaryAnswerOutput(result) {
			t.Fatalf("expected elementary Charlwood primitive for %q, got: %s", expr, result)
		}
		compact := strings.ReplaceAll(result, " ", "")
		for _, want := range []string{"atanh(", "sqrt(3)", "cos(x)", "sqrt(1-sin(x)^6)"} {
			if !strings.Contains(compact, want) {
				t.Fatalf("expected %q in result, got: %s", want, result)
			}
		}
	})

	t.Run("arcsin x over sqrt one minus x squared", func(t *testing.T) {
		expr := "arcsin(x/sqrt(1-x^2))"
		result := integrateOrTimeout(t, expr, "x", 10*time.Second)
		if strings.TrimSpace(result) == "" || IsNoElementaryAnswerOutput(result) {
			t.Fatalf("expected elementary integration-by-parts result for %q, got: %s", expr, result)
		}
		compact := strings.ReplaceAll(result, " ", "")
		for _, want := range []string{"x*arcsin(x/sqrt(1-x^2))", "arctan(sqrt(1-2*x^2))"} {
			if !strings.Contains(compact, want) {
				t.Fatalf("expected %q in result, got: %s", want, result)
			}
		}
		verify := VerifyByDifferentiation(expr, result, "x")
		if verify == nil || !verify.Valid {
			t.Fatalf("verification failed for %q -> %q: %#v", expr, result, verify)
		}
	})
}

func TestSqrtArgPlusSqrtArgLogDerivative(t *testing.T) {
	tests := []struct {
		name string
		expr string
		want string
	}{
		{
			name: "cubic chain",
			expr: "((3/2)*x^2)/(1+x^3+sqrt(1+x^3))",
			want: "log(1+sqrt(1+x^3))",
		},
		{
			name: "quadratic chain",
			expr: "x/(x^2+2+sqrt(x^2+2))",
			want: "log(1+sqrt(x^2+2))",
		},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			result := integrateOrTimeout(t, tc.expr, "x", 10*time.Second)
			if strings.TrimSpace(result) == "" || IsNoElementaryAnswerOutput(result) {
				t.Fatalf("expected elementary sqrt-log derivative result for %q, got: %s", tc.expr, result)
			}
			compact := strings.ReplaceAll(result, " ", "")
			if !strings.Contains(compact, tc.want) {
				t.Fatalf("expected %q in result, got: %s", tc.want, result)
			}
			verify := VerifyByDifferentiation(tc.expr, result, "x")
			if verify == nil || !verify.Valid {
				t.Fatalf("verification failed for %q -> %q: %#v", tc.expr, result, verify)
			}
		})
	}
}
