package polynomial

import (
	"math"
	"math/cmplx"
	"math/rand"
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-gs7sa: formatStructuralSpecialProduct decided parentheses with
//
//	Contains("+") || Contains("-") && !HasPrefix("-")
//
// and && binds tighter than ||, so a coefficient with a leading minus, a later binary
// minus and no "+" ("-a - b") was NOT parenthesised. (-a-b)*2*x/log(x^2+1) therefore
// shipped "-a - b*li(x^2 + 1)" = -a - b*li(...), as a verified chain-rule success.
// These tests pin the structural decision: an operand is wrapped exactly when its
// top-level operator is a binary + or -.

// gs7saNumeric evaluates text numerically. The carrier li is opaque to the float
// evaluator, so it is mapped to exp, an unrelated smooth function of the same arity
// that both sides of every comparison share; this loses nothing, because li(u) is an
// atom of the product and only the placement of parentheses around it is under test.
func gs7saNumeric(t *testing.T, text string, bindings map[string]float64) float64 {
	t.Helper()
	parsed, errs := parser.Parse(strings.ReplaceAll(text, "li(", "exp("))
	if len(errs) != 0 || parsed == nil {
		t.Fatalf("%q does not parse: %v", text, errs)
	}
	v, err := evalNumericExprFloat64(parsed, bindings)
	if err != nil {
		t.Fatalf("%q does not evaluate: %v", text, err)
	}
	return v
}

func gs7saBindings(rng *rand.Rand) map[string]float64 {
	pick := func() float64 { return 0.6 + 2.5*rng.Float64() }
	return map[string]float64{"a": pick(), "b": pick(), "c": pick(), "x": 1.2 + 1.8*rng.Float64()}
}

// gs7saEqualsProduct reports whether text equals coeff*term at every sample.
func gs7saEqualsProduct(t *testing.T, text, coeff, term string) bool {
	t.Helper()
	rng := rand.New(rand.NewSource(20261007))
	for i := 0; i < 8; i++ {
		binds := gs7saBindings(rng)
		want := gs7saNumeric(t, coeff, binds) * gs7saNumeric(t, term, binds)
		got := gs7saNumeric(t, text, binds)
		if math.Abs(got-want) > 1e-9*math.Max(1, math.Abs(want)) {
			return false
		}
	}
	return true
}

func TestFormatStructuralSpecialProductIsCoefficientTimesTermGs7sa(t *testing.T) {
	const li = "li(x^2 + 1)"
	coeffs := []string{
		// The issue's family: leading minus, later binary minus, no plus.
		"-a - b", "-a - 1", "-2*a - 3", "-a/b - c", "-a - b*c", "-a*b - c",
		// Other additive coefficients.
		"a - b", "-a + b", "a + b", "-a - b + c", "a*b - c", "x - a",
		// Coefficients that must NOT be wrapped, or wrapped only where needed.
		"-a/(b-c)", "a", "-a", "2", "-1", "1", "-2", "1/2", "-1/2", "2*a", "-2*a*b",
		"1/(a + b)", "2^(a + 1)", "(a + b)/2", "-(a + b)", "(-a - b)", "sqrt(a + b)", "a/(b - c)",
	}
	terms := []string{
		li,
		"x/(log(x) + c)",
		"(2/3*(1 + x)^(3/2) - 2*c*sqrt(1 + x))",
		"log(x)^2",
		"x + 1",
	}
	for _, term := range terms {
		for _, coeff := range coeffs {
			got := formatStructuralSpecialProduct(coeff, term)
			if _, errs := parser.Parse(got); len(errs) != 0 {
				t.Errorf("formatStructuralSpecialProduct(%q, %q) = %q does not parse: %v", coeff, term, got, errs)
				continue
			}
			if !gs7saEqualsProduct(t, got, coeff, term) {
				t.Errorf("formatStructuralSpecialProduct(%q, %q) = %q is not (%s)*(%s)", coeff, term, got, coeff, term)
			}
		}
	}
}

// The comparator must be able to tell the old output from the right one, otherwise the
// table above proves nothing.
func TestFormatStructuralSpecialProductComparatorRejectsOldOutputGs7sa(t *testing.T) {
	if gs7saEqualsProduct(t, "-a - b*li(x^2 + 1)", "-a - b", "li(x^2 + 1)") {
		t.Fatal("the comparator accepted -a - b*li(...) as (-a - b)*li(...)")
	}
	if gs7saEqualsProduct(t, "-a - 2*a*li(x^2 + 1)", "-a - 2*a", "li(x^2 + 1)") {
		t.Fatal("the comparator accepted -a - 2*a*li(...) as (-a - 2*a)*li(...)")
	}
	if !gs7saEqualsProduct(t, "(-a - b)*li(x^2 + 1)", "-a - b", "li(x^2 + 1)") {
		t.Fatal("the comparator rejected the correct product")
	}
}

func TestFormatStructuralSpecialProductExactTextGs7sa(t *testing.T) {
	const li = "li(x^2 + 1)"
	cases := []struct{ coeff, term, want string }{
		{"-a - b", li, "(-a - b)*li(x^2 + 1)"},
		{"-a - 1", li, "(-a - 1)*li(x^2 + 1)"},
		{"-2*a - 3", li, "(-2*a - 3)*li(x^2 + 1)"},
		{"-a/b - c", li, "(-a/b - c)*li(x^2 + 1)"},
		{"a - b", li, "(a - b)*li(x^2 + 1)"},
		{"-a + b", li, "(-a + b)*li(x^2 + 1)"},
		{"a + b", li, "(a + b)*li(x^2 + 1)"},
		{"(-a - b)", li, "(-a - b)*li(x^2 + 1)"},
		{"-a/(b-c)", li, "-a/(b-c)*li(x^2 + 1)"},
		{"a", li, "a*li(x^2 + 1)"},
		{"-a", li, "-a*li(x^2 + 1)"},
		{"2", li, "2*li(x^2 + 1)"},
		{"-2", li, "-2*li(x^2 + 1)"},
		{"-1", li, "-li(x^2 + 1)"},
		{"1", li, "li(x^2 + 1)"},
		{"", li, "li(x^2 + 1)"},
		// The negation and product operands are also checked on the TERM side: an
		// unparenthesised sum term must not be captured by a prefix minus or a factor.
		{"-1", "x + 1", "-(x + 1)"},
		{"2", "x + 1", "2*(x + 1)"},
		{"-a - b", "x + 1", "(-a - b)*(x + 1)"},
		{"-1", "(x + 1)", "-(x + 1)"},
		{"-1", "x/(log(x) + c)", "-x/(log(x) + c)"},
		{"-a - b", "x/(log(x) + c)", "(-a - b)*x/(log(x) + c)"},
	}
	for _, tc := range cases {
		if got := formatStructuralSpecialProduct(tc.coeff, tc.term); got != tc.want {
			t.Errorf("formatStructuralSpecialProduct(%q, %q) = %q, want %q", tc.coeff, tc.term, got, tc.want)
		}
	}
}

func TestStructuralProductOperandNeedsParensGs7sa(t *testing.T) {
	cases := map[string]bool{
		"-a - b":            true,
		"a + b":             true,
		"a - b":             true,
		"-a + b":            true,
		"-2*a - 3":          true,
		"x^2 - 1":           true,
		"(a + b) - c":       true,
		"a*b - c*d":         true,
		"-a":                false,
		"a":                 false,
		"2":                 false,
		"-2":                false,
		"a/b":               false,
		"a/(b - c)":         false,
		"-a/(b - c)":        false,
		"2*a*b":             false,
		"x^2":               false,
		"2^(a + 1)":         false,
		"li(x^2 + 1)":       false,
		"sqrt(a + b)":       false,
		"x/(log(x) + c)":    false,
		"(a + b)":           false,
		"(a + b)*(c + d)":   false,
		"-(a + b)":          false,
		"(a + b)/(c - d)":   false,
		"(2/3*x - 2*c)":     false,
		"":                  false,
		"  -a - b  ":        true,
		"  (a - b)  ":       false,
		"(2*x)*(3 - c)":     false,
		"(a + b)^2":         false,
		"(a + b)^2 - c":     true,
		"((a + b))":         false,
		"(a)*(b) - (c)*d":   true,
		"f(a - b, c) - 1":   true,
		"f(a - b, c)":       false,
		"f(a - b, c)*2":     false,
		"x^-2":              false,
		"a*-b":              false,
		"-a*b":              false,
		"2*(1 + x)^(3/2)":   false,
		"2*(1 + x)^(3/2) -": true,
	}
	for text, want := range cases {
		if got := structuralProductOperandNeedsParens(text); got != want {
			t.Errorf("structuralProductOperandNeedsParens(%q) = %v, want %v", text, got, want)
		}
	}
}

// The scanner is the fallback for text the parser rejects. It must wrap anything with a
// top-level binary + or -, and only that: a sign at the start, or right after an
// operator, an opening parenthesis or a comma, is unary.
func TestHasTopLevelBinaryAdditiveOperatorGs7sa(t *testing.T) {
	cases := map[string]bool{
		"":             false,
		"a":            false,
		"-a":           false,
		"+a":           false,
		"a - b":        true,
		"a + b":        true,
		"-a - b":       true,
		"-a + b":       true,
		"a*b - c*d":    true,
		"a-b":          true,
		"(a - b)":      false,
		"(a - b)*c":    false,
		"(a) - (b)":    true,
		"a/(b - c)":    false,
		"2^(a + 1)":    false,
		"x^-2":         false,
		"x^-2 + 1":     true,
		"a*-b":         false,
		"a/-b":         false,
		"a - -b":       true,
		"f(a, -b)":     false,
		"f(a, b - c)":  false,
		"-(a + b)":     false,
		"-(a + b) - c": true,
	}
	for text, want := range cases {
		if got := hasTopLevelBinaryAdditiveOperator(text); got != want {
			t.Errorf("hasTopLevelBinaryAdditiveOperator(%q) = %v, want %v", text, got, want)
		}
	}
}

// gs7saComplexDerivativeCheck differentiates the printed answer by complex automatic
// differentiation at points off every branch cut of the radicals involved and compares
// it with the integrand. It is independent of VerifyByDifferentiation, which skips
// algebraic-root answers.
func gs7saComplexDerivativeCheck(t *testing.T, integrand, answer string, points []complex128) {
	t.Helper()
	in, errs := parser.Parse(integrand)
	if len(errs) != 0 || in == nil {
		t.Fatalf("integrand %q does not parse: %v", integrand, errs)
	}
	out, errs := parser.Parse(answer)
	if len(errs) != 0 || out == nil {
		t.Fatalf("answer %q does not parse: %v", answer, errs)
	}
	for _, x := range points {
		env := map[string]complex128{"x": x, "a": 1.3, "b": 0.7, "c": 2.1}
		want, err := cdEval(in, "x", env)
		if err != nil {
			t.Fatalf("integrand %q at %v: %v", integrand, x, err)
		}
		got, err := cdEval(out, "x", env)
		if err != nil {
			t.Fatalf("answer %q at %v: %v", answer, x, err)
		}
		den := math.Max(1, cmplx.Abs(want.v))
		if cmplx.Abs(got.d-want.v) > 1e-9*den {
			t.Errorf("D(%s) = %v but integrand %s = %v at x=%v", answer, got.d, integrand, want.v, x)
		}
	}
}

func TestStructuralSpecialProductParensEndToEndGs7sa(t *testing.T) {
	cases := []struct {
		name   string
		expr   string
		want   string // exact text, or "" when only wantPrefix is pinned
		prefix string
		method string
	}{
		{name: "li-minus-a-minus-b", expr: "(-a-b)*2*x/log(x^2+1)", want: "(-a - b)*li(x^2 + 1)", method: "chain-rule"},
		{name: "li-minus-1-minus-a", expr: "(-1-a)*2*x/log(x^2+1)", want: "(-a - 1)*li(x^2 + 1)", method: "chain-rule"},
		{name: "li-minus-2a-minus-3", expr: "(-2*a-3)*2*x/log(x^2+1)", want: "(-2*a - 3)*li(x^2 + 1)", method: "chain-rule"},
		{name: "li-a-minus-b", expr: "(a-b)*2*x/log(x^2+1)", want: "(a - b)*li(x^2 + 1)", method: "chain-rule"},
		{name: "li-minus-a-plus-b", expr: "(-a+b)*2*x/log(x^2+1)", want: "(b - a)*li(x^2 + 1)", method: "chain-rule"},
		{name: "Si-minus-a-minus-b", expr: "(-a-b)*sin(x)*(1/x)", want: "(-a - b)*Si(x)", method: "sine-integral-logarithmic-carrier"},
		{name: "Si-x2-minus-a-minus-b", expr: "(-a-b)*sin(x^2)*(2/x)", want: "(-a - b)*Si(x^2)", method: "sine-integral-logarithmic-carrier"},
		{name: "log-quotient-minus-a-minus-b", expr: "(-a-b)*(log(x)-1)/log(x)^2", want: "(-a - b)*x/log(x)", method: "primitive-logarithm-rde"},
		{name: "shifted-carrier-minus-a-minus-b", expr: "(-a-b)*x/sqrt(1+x)", prefix: "(-a - b)*(", method: "shifted-carrier-quadratic-radical"},
		// Controls: coefficients that were already printed correctly.
		{name: "control-a-plus-b", expr: "(a+b)*2*x/log(x^2+1)", want: "(a + b)*li(x^2 + 1)", method: "chain-rule"},
		{name: "control-plain", expr: "2*x/log(x^2+1)", want: "li(x^2 + 1)", method: "chain-rule"},
		{name: "control-minus-one", expr: "(-1)*2*x/log(x^2+1)", want: "-li(x^2 + 1)", method: "chain-rule"},
		{name: "control-minus-two", expr: "(-2)*2*x/log(x^2+1)", want: "-2*li(x^2 + 1)", method: "chain-rule"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			outcome, err := IntegrateExpr(tc.expr, "x", DefaultIntegrateOptions())
			if err != nil || outcome == nil {
				t.Fatalf("IntegrateExpr(%q) = %+v, %v", tc.expr, outcome, err)
			}
			if outcome.Status != IntegrationStatusSuccess {
				t.Fatalf("IntegrateExpr(%q) status %v, answer %q", tc.expr, outcome.Status, outcome.Formatted)
			}
			if tc.want != "" && outcome.Formatted != tc.want {
				t.Errorf("IntegrateExpr(%q) = %q, want %q", tc.expr, outcome.Formatted, tc.want)
			}
			if tc.prefix != "" && !strings.HasPrefix(outcome.Formatted, tc.prefix) {
				t.Errorf("IntegrateExpr(%q) = %q, want prefix %q", tc.expr, outcome.Formatted, tc.prefix)
			}
			if outcome.Certificate == nil || outcome.Certificate.Method != tc.method {
				t.Errorf("IntegrateExpr(%q) method = %+v, want %q", tc.expr, outcome.Certificate, tc.method)
			}
			ver := VerifyByDifferentiation(tc.expr, outcome.Formatted, "x")
			if ver == nil || !ver.Valid || ver.IsSkipped() {
				t.Errorf("answer %q for %q was not verified by differentiation: %+v", outcome.Formatted, tc.expr, ver)
			}
		})
	}
}

// (-a-b)*sin(x)*cos(x)/sqrt(1+sin(x)) used to decline; with the coefficient parenthesised the
// shifted-carrier route's answer is correct. Its radical makes VerifyByDifferentiation skip,
// so the derivative is checked by independent complex automatic differentiation instead.
func TestStructuralSpecialProductParensShiftedCarrierComplexADGs7sa(t *testing.T) {
	points := []complex128{0.3 + 0.2i, -0.5 + 0.1i, 0.9 - 0.15i, 1.1 + 0.3i}
	for _, expr := range []string{
		"(-a-b)*sin(x)*cos(x)/sqrt(1+sin(x))",
		"(-a-b)*x/sqrt(1+x)",
		"(a-b)*x/sqrt(1+x)",
		"(-2*a-3)*x/sqrt(1+x)",
	} {
		t.Run(expr, func(t *testing.T) {
			outcome, err := IntegrateExpr(expr, "x", DefaultIntegrateOptions())
			if err != nil || outcome == nil || outcome.Status != IntegrationStatusSuccess {
				t.Fatalf("IntegrateExpr(%q) = %+v, %v", expr, outcome, err)
			}
			if !strings.Contains(outcome.Formatted, ")*(") {
				t.Errorf("IntegrateExpr(%q) = %q: expected a parenthesised coefficient times a parenthesised primitive", expr, outcome.Formatted)
			}
			gs7saComplexDerivativeCheck(t, expr, outcome.Formatted, points)
		})
	}
}

// The complex-AD checker must reject the answer the old formatter produced.
func TestStructuralSpecialProductComplexADCheckerRejectsOldOutputGs7sa(t *testing.T) {
	in, _ := parser.Parse("(-a-b)*x/sqrt(1+x)")
	bad, _ := parser.Parse("-a - b*((2/3)*(1 + x)^(3/2) - 2*1*sqrt(1 + x))")
	good, _ := parser.Parse("(-a - b)*((2/3)*(1 + x)^(3/2) - 2*1*sqrt(1 + x))")
	env := map[string]complex128{"x": 0.3 + 0.2i, "a": 1.3, "b": 0.7}
	want, err := cdEval(in, "x", env)
	if err != nil {
		t.Fatal(err)
	}
	gotBad, err := cdEval(bad, "x", env)
	if err != nil {
		t.Fatal(err)
	}
	gotGood, err := cdEval(good, "x", env)
	if err != nil {
		t.Fatal(err)
	}
	if cmplx.Abs(gotBad.d-want.v) < 1e-6 {
		t.Fatal("the checker accepted the old, wrongly parenthesised answer")
	}
	if cmplx.Abs(gotGood.d-want.v) > 1e-9 {
		t.Fatalf("the checker rejected the correct answer: %v vs %v", gotGood.d, want.v)
	}
}

// The special-primitive-power route (D[F^2] = 2*F*F') is the fifth caller of
// formatStructuralSpecialProduct. Its sum coefficient was already wrapped before gs7sa; this
// pins that the structural decision keeps wrapping it and that the answer still verifies.
func TestStructuralSpecialProductParensPrimitivePowerGs7sa(t *testing.T) {
	for _, tc := range []struct{ expr, suffix string }{
		{"(-a-b)*2/sqrt(pi)*exp(-x^2)*erf(x)", ")*erf(x)^2"},
		{"(-a-b)*sin(x)/x*Si(x)", ")*Si(x)^2"},
		{"(-a-b)*2*x/log(x^2+1)*li(x^2+1)", ")*li(x^2 + 1)^2"},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			outcome, err := IntegrateExpr(tc.expr, "x", DefaultIntegrateOptions())
			if err != nil || outcome == nil || outcome.Status != IntegrationStatusSuccess {
				t.Fatalf("IntegrateExpr(%q) = %+v, %v", tc.expr, outcome, err)
			}
			if !strings.HasPrefix(outcome.Formatted, "(") || !strings.HasSuffix(outcome.Formatted, tc.suffix) {
				t.Errorf("IntegrateExpr(%q) = %q: want a parenthesised coefficient and suffix %q", tc.expr, outcome.Formatted, tc.suffix)
			}
			if ver := VerifyByDifferentiation(tc.expr, outcome.Formatted, "x"); ver == nil || !ver.Valid || ver.IsSkipped() {
				t.Errorf("answer %q for %q was not verified by differentiation: %+v", outcome.Formatted, tc.expr, ver)
			}
		})
	}
}
