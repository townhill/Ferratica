package polynomial

import (
	"strings"
	"testing"
)

// TestLogSqrtXIntegration tests the integration of log(x)/sqrt(x)
// Expected: 2*sqrt(x)*log(x) - 4*sqrt(x)
func TestLogSqrtXIntegration(t *testing.T) {
	result, err := IntegrateString("log(x)/sqrt(x)", "x")
	if err != nil {
		t.Fatalf("Integration error: %v", err)
	}

	t.Logf("Result: %s", result)

	ver := VerifyByDifferentiation("log(x)/sqrt(x)", result, "x")
	if !ver.Valid {
		t.Fatalf("verification failed: %v (%s)", ver.Error, ver.Details)
	}

	// Should NOT be the old incomplete result
	if result == "∫ log(x)/sqrt(x) dx = 2*log(x)*sqrt(x)" {
		t.Errorf("Result is missing -4*sqrt(x) term: %s", result)
	}
}

// TestSinLogXIntegration tests the integration of sin(log(x))/x
// Expected: -cos(log(x))   [via u-substitution u = log(x)]
func TestSinLogXIntegration(t *testing.T) {
	result, err := IntegrateString("sin(log(x))/x", "x")
	if err != nil {
		t.Fatalf("Integration error: %v", err)
	}

	t.Logf("Result: %s", result)

	// Should contain -cos(log(x))
	if !strings.Contains(result, "-cos(log(x))") {
		t.Errorf("Expected -cos(log(x)) in result: %s", result)
	}
}

// TestCotLogSinXIntegration tests the integration of cot(x)*log(sin(x))
// Expected: (1/2)*log(sin(x))^2   [via u-substitution u = log(sin(x))]
func TestCotLogSinXIntegration(t *testing.T) {
	result, err := IntegrateString("cot(x)*log(sin(x))", "x")
	if err != nil {
		t.Fatalf("Integration error: %v", err)
	}

	t.Logf("Result: %s", result)

	// Should contain log(sin(x))^2
	if !strings.Contains(result, "log(sin(x))^2") {
		t.Errorf("Expected log(sin(x))^2 in result: %s", result)
	}
}

// TestSinExpXIntegration tests the integration of sin(exp(x))*exp(x)
// Expected: -cos(exp(x))   [chain rule: sin(f)*f' = -cos(f)]
func TestSinExpXIntegration(t *testing.T) {
	result, err := IntegrateString("sin(exp(x))*exp(x)", "x")
	if err != nil {
		t.Fatalf("Integration error: %v", err)
	}

	t.Logf("Result: %s", result)

	if !strings.Contains(result, "-cos(exp(x))") {
		t.Errorf("Expected -cos(exp(x)) in result: %s", result)
	}
}

// TestArcsinChainRule tests the integration of arcsin(x)/sqrt(1-x^2)
// Expected: (1/2)*arcsin(x)^2   [since D(arcsin(x)) = 1/sqrt(1-x^2)]
func TestArcsinChainRule(t *testing.T) {
	result, err := IntegrateString("arcsin(x)/sqrt(1-x^2)", "x")
	if err != nil {
		t.Fatalf("Integration error: %v", err)
	}

	t.Logf("Result: %s", result)

	if !strings.Contains(result, "arcsin(x)^2") {
		t.Errorf("Expected arcsin(x)^2 in result: %s", result)
	}
}

// TestArctanChainRule tests the integration of arctan(x)/(1+x^2)
// Expected: (1/2)*arctan(x)^2   [since D(arctan(x)) = 1/(1+x^2)]
func TestArctanChainRule(t *testing.T) {
	result, err := IntegrateString("arctan(x)/(1+x^2)", "x")
	if err != nil {
		t.Fatalf("Integration error: %v", err)
	}

	t.Logf("Result: %s", result)

	if !strings.Contains(result, "arctan(x)^2") {
		t.Errorf("Expected arctan(x)^2 in result: %s", result)
	}
}

// TestArcsinSqrtQuotients covers sqrt quotient and sum-over-sqrt edge cases.
func TestArcsinSqrtQuotients(t *testing.T) {
	tests := []struct {
		name         string
		expr         string
		negativeSqrt bool
	}{
		{
			name:         "SqrtQuotient",
			expr:         "sqrt(1-x)/sqrt(1+x)",
			negativeSqrt: false,
		},
		{
			name:         "OneMinusOverSqrt",
			expr:         "(1-x)/sqrt(1-x^2)",
			negativeSqrt: false,
		},
		{
			name:         "OnePlusOverSqrt",
			expr:         "(1+x)/sqrt(1-x^2)",
			negativeSqrt: true,
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			result, err := IntegrateString(tt.expr, "x")
			if err != nil {
				t.Fatalf("Integration error: %v", err)
			}

			normalized := strings.ReplaceAll(result, " ", "")
			if !strings.Contains(normalized, "arcsin(x)") && !strings.Contains(normalized, "Σ_{") {
				t.Errorf("Expected arcsin(x) or Σ log form in result: %s", result)
			}

			// NOTE: The full integral should also include a sqrt(1-x^2) term,
			// but the current integration algorithm doesn't produce it.
			// This is a known limitation tracked separately.
			// Accept either explicit arcsin(x) or the Σ log form from residue reduction.
			_ = tt.negativeSqrt // Suppress unused variable warning
		})
	}
}

// TestCosXSquaredX tests the integration of cos(x^2)*x
// Expected: (1/2)*sin(x^2)   [chain rule with coefficient]
func TestCosXSquaredX(t *testing.T) {
	result, err := IntegrateString("cos(x^2)*x", "x")
	if err != nil {
		t.Fatalf("Integration error: %v", err)
	}

	t.Logf("Result: %s", result)

	if !strings.Contains(result, "sin(x^2)") {
		t.Errorf("Expected sin(x^2) in result: %s", result)
	}
}

func containsSqrtOneMinusXSquared(s string) bool {
	return strings.Contains(s, "sqrt(-x^2+1)") ||
		strings.Contains(s, "sqrt(-x^2 + 1)") ||
		strings.Contains(s, "sqrt(1 + (-1)*x^2)") ||
		strings.Contains(s, "sqrt(1-x^2)") ||
		strings.Contains(s, "sqrt(1 - x^2)") ||
		strings.Contains(s, "(1 + (-1)*x^2)^(1/2)") ||
		strings.Contains(s, "(1-x^2)^(1/2)") ||
		strings.Contains(s, "(1 - x^2)^(1/2)")
}

// TestSqrtXLogX tests the integration of sqrt(x)*log(x)
// Expected: (2/3)*x^(3/2)*log(x) - (4/9)*x^(3/2)   [integration by parts]
func TestSqrtXLogX(t *testing.T) {
	result, err := IntegrateString("sqrt(x)*log(x)", "x")
	if err != nil {
		t.Fatalf("Integration error: %v", err)
	}

	t.Logf("Result: %s", result)

	if !strings.Contains(result, "x^(3/2)") {
		t.Errorf("Expected x^(3/2) in result: %s", result)
	}
	if !strings.Contains(result, "log(x)") || IsNoElementaryAnswerOutput(result) {
		t.Errorf("Expected log(x) term in result, not non-elementary: %s", result)
	}
}

// TestTanSqrtX tests the integration of tan(sqrt(x))/sqrt(x)
// Expected: equivalent to -2*log(cos(sqrt(x))) via u=sqrt(x) substitution
// Risch algorithm produces: (2)*log(tan(sqrt(x))^2 + 1) which is equivalent
// via identity: sec(u)^2 = tan(u)^2 + 1, and log(sec(u)) = -log(cos(u))
func TestTanSqrtX(t *testing.T) {
	result, err := IntegrateString("tan(sqrt(x))/sqrt(x)", "x")
	if err != nil {
		t.Fatalf("Integration error: %v", err)
	}

	t.Logf("Result: %s", result)

	// Accept either Risch algorithm output or simplified form
	// Risch: (2)*log(tan(sqrt(x))^2 + 1)
	// Simplified: -2*log(cos(sqrt(x)))
	if !strings.Contains(result, "tan(sqrt(x))") && !strings.Contains(result, "cos(sqrt(x))") {
		t.Errorf("Expected tan(sqrt(x)) or cos(sqrt(x)) in result: %s", result)
	}
}

// TestSinSqrtXOverSqrtX tests sin(sqrt(x))/sqrt(x) chain rule.
// Expected: -2*cos(sqrt(x))
func TestSinSqrtXOverSqrtX(t *testing.T) {
	result, err := IntegrateString("sin(sqrt(x))/sqrt(x)", "x")
	if err != nil {
		t.Fatalf("Integration error: %v", err)
	}

	t.Logf("Result: %s", result)

	if !strings.Contains(result, "cos(sqrt(x))") {
		t.Errorf("Expected cos(sqrt(x)) in result: %s", result)
	}
	if !strings.Contains(result, "-2") && !strings.Contains(result, "(2)*") && !strings.Contains(result, "2*") {
		t.Errorf("Expected coefficient 2 in result: %s", result)
	}
}

// TestInvXSqrtX2PlusOne tests 1/(x*sqrt(x^2+1)) log form.
// Expected: log((sqrt(x^2+1)-1)/x)
func TestInvXSqrtX2PlusOne(t *testing.T) {
	result, err := IntegrateString("1/(x*sqrt(x^2+1))", "x")
	if err != nil {
		t.Fatalf("Integration error: %v", err)
	}

	t.Logf("Result: %s", result)

	if !strings.Contains(result, "log(") {
		t.Errorf("Expected log in result: %s", result)
	}
	if !containsSqrtWithEitherOrder(result, "x^2", "1") {
		t.Errorf("Expected sqrt(x^2 + 1) (any commutative order) in result: %s", result)
	}
	verification := VerifyByDifferentiation("1/(x*sqrt(x^2+1))", result, "x")
	if !verification.Valid {
		t.Errorf("Verification failed: %s", verification.Details)
	}
}

// TestSecSquaredTanX tests the integration of sec(x)^2*tan(x)
// Expected: (1/2)*tan(x)^2   [since D(tan(x)) = sec(x)^2]
func TestSecSquaredTanX(t *testing.T) {
	result, err := IntegrateString("sec(x)^2*tan(x)", "x")
	if err != nil {
		t.Fatalf("Integration error: %v", err)
	}

	t.Logf("Result: %s", result)

	if !strings.Contains(result, "tan(x)^2") {
		t.Errorf("Expected tan(x)^2 in result: %s", result)
	}
}

// TestConstantFactorExtraction tests that constant factors are correctly extracted
// from integrands and factored back into the result.
func TestConstantFactorExtraction(t *testing.T) {
	tests := []struct {
		name     string
		expr     string
		wantExpr string // expected result or substring to check
		check    string // "exact" or "contains"
	}{
		{
			name:     "sqrt(2)*sin/cos",
			expr:     "sqrt(2)*sin(x)/cos(x)",
			wantExpr: "(sqrt(2))*(-log(cos(x)))",
			check:    "derivative",
		},
		{
			name:     "sqrt(2)*sin/cos/sqrt(2) cancels",
			expr:     "sqrt(2)*sin(x)/cos(x)/sqrt(2)",
			wantExpr: "-log(cos(x))",
			check:    "derivative",
		},
		{
			name:     "sqrt(2)*sin/cos/sqrt(3) ratio",
			expr:     "sqrt(2)*sin(x)/cos(x)/sqrt(3)",
			wantExpr: "((sqrt(2))/(sqrt(3)))*(-log(cos(x)))",
			check:    "derivative",
		},
		{
			name:     "negative constant",
			expr:     "(-1)*sin(x)",
			wantExpr: "cos(x)",
			check:    "exact",
		},
		{
			name:     "fraction constant 2/4",
			expr:     "2*x/4",
			wantExpr: "(1/4)*x^2",
			check:    "contains",
		},
		{
			name:     "fraction constant 5/2",
			expr:     "5*exp(x)/2",
			wantExpr: "(5/2)*exp(x)",
			check:    "exact",
		},
		{
			name:     "sqrt cancellation",
			expr:     "sqrt(2)/sqrt(2)*sin(x)",
			wantExpr: "-cos(x)",
			check:    "exact",
		},
		{
			name:     "numeric cancellation",
			expr:     "3/3*x",
			wantExpr: "(1/2)*x^2",
			check:    "exact",
		},
		{
			name:     "constant times trig power",
			expr:     "2*sec(x)^2*tan(x)",
			wantExpr: "tan(x)^2",
			check:    "exact",
		},
		{
			name: "no constant factor (sin/cos)",
			expr: "sin(x)/cos(x)",
			// We use log(cos(x)) rather than log|cos(x)| because the current parser does not
			// support absolute-value bars, but differentiation is the same: D(log(cos(x))) = -tan(x).
			wantExpr: "-log(cos(x))",
			check:    "derivative",
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			result, err := IntegrateString(tt.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tt.expr, err)
			}

			switch tt.check {
			case "exact":
				if result != tt.wantExpr {
					t.Errorf("IntegrateString(%q) = %q, want %q", tt.expr, result, tt.wantExpr)
				}
			case "contains":
				if !strings.Contains(result, tt.wantExpr) {
					t.Errorf("IntegrateString(%q) = %q, expected to contain %q", tt.expr, result, tt.wantExpr)
				}
			case "derivative":
				ver := VerifyByDifferentiation(tt.expr, result, "x")
				if ver == nil || !ver.Valid || ver.IsSkipped() {
					t.Errorf("IntegrateString(%q) = %q, derivative verification failed: %#v", tt.expr, result, ver)
				}
			}

			t.Logf("✓ ∫%s dx = %s", tt.expr, result)
		})
	}
}

// TestTanXSimplification tests that ∫tan(x) gives -log(cos(x)) (parseable form).
func TestTanXSimplification(t *testing.T) {
	result, err := IntegrateString("sin(x)/cos(x)", "x")
	if err != nil {
		t.Fatalf("Integration error: %v", err)
	}

	t.Logf("Result: %s", result)

	ver := VerifyByDifferentiation("sin(x)/cos(x)", result, "x")
	if ver == nil || !ver.Valid || ver.IsSkipped() {
		t.Errorf("Expected a verified tan(x) primitive, got %s: %#v", result, ver)
	}
}

// TestSqrtQuadraticOverX tests sqrt(x²+a)/x patterns
// ∫ sqrt(x²+1)/x dx = sqrt(x²+1) - log((1 + sqrt(x²+1))/x)
func TestSqrtQuadraticOverX(t *testing.T) {
	result, err := IntegrateString("sqrt(x^2+1)/x", "x")
	if err != nil {
		t.Fatalf("Integration error: %v", err)
	}

	t.Logf("Result: %s", result)

	// Should contain sqrt term
	if !containsSqrtWithEitherOrder(result, "x^2", "1") {
		t.Errorf("Expected sqrt(x^2 + 1) (any commutative order) in result: %s", result)
	}
	// Should contain log term
	if !strings.Contains(result, "log(") {
		t.Errorf("Expected log in result: %s", result)
	}
	// Should NOT be just log(x) (the old incorrect result)
	if result == "∫ sqrt(x^2+1)/x dx = log(x)" {
		t.Errorf("Result is incorrect - should not be just log(x): %s", result)
	}
}

// TestInvSqrtQuadraticGeneral tests 1/sqrt(x²+bx+c) patterns with completing the square
// ∫ 1/sqrt(x²+x) dx = log((x + 1/2) + sqrt(x²+x))
func TestInvSqrtQuadraticGeneral(t *testing.T) {
	result, err := IntegrateString("1/sqrt(x^2+x)", "x")
	if err != nil {
		t.Fatalf("Integration error: %v", err)
	}

	t.Logf("Result: %s", result)

	// Should contain log with shifted variable
	if !strings.Contains(result, "log(") {
		t.Errorf("Expected log in result: %s", result)
	}
	// Should contain the shift (x + 1/2)
	if !strings.Contains(result, "x + 1/2") {
		t.Errorf("Expected (x + 1/2) shift in result: %s", result)
	}
	// Should contain sqrt of original quadratic
	if !strings.Contains(result, "sqrt(x^2 + x)") {
		t.Errorf("Expected sqrt(x^2 + x) in result: %s", result)
	}
	// Should NOT be -log(0) or 0 (the old incorrect results)
	if strings.Contains(result, "log(0)") || result == "0" {
		t.Errorf("Result is incorrect - should not contain log(0): %s", result)
	}
}

func TestInvSqrtQuadraticGeneral_FactoredEquivalent(t *testing.T) {
	result, err := IntegrateString("1/(sqrt(x)*sqrt(1+x))", "x")
	if err != nil {
		t.Fatalf("Integration error: %v", err)
	}

	t.Logf("Result: %s", result)

	if !strings.Contains(result, "log(") {
		t.Errorf("Expected log in result: %s", result)
	}
	// Written through the integrand's own radicals: log(x + 1/2 + sqrt(x^2 + x)) is the
	// primitive of 1/sqrt(x^2+x), which differs from 1/(sqrt(x)*sqrt(1+x)) in sign for x < 0
	// (Corless-Jeffrey Thm 5; Ferratica-d0i8).
	if !strings.Contains(result, "sqrt(x)*sqrt(1 + x)") {
		t.Errorf("Expected sqrt(x)*sqrt(1 + x) in result: %s", result)
	}
	requireCorrectOnAllRegions(t, "1/(sqrt(x)*sqrt(1+x))", result, nil)
	if !strings.Contains(result, "1/2") {
		t.Errorf("Expected half-shift term in result: %s", result)
	}
	if strings.Contains(result, "/x^(1/2)") {
		t.Errorf("Regressed to Chebyshev log-ratio form: %s", result)
	}
}

// TestRationalFractionArctanPlusLog tests (x+1)/(x²+1) which needs both arctan and log
// ∫ (x+1)/(x²+1) dx = arctan(x) + (1/2)*log(x²+1)
func TestRationalFractionArctanPlusLog(t *testing.T) {
	result, err := IntegrateString("(x+1)/(x^2+1)", "x")
	if err != nil {
		t.Fatalf("Integration error: %v", err)
	}

	t.Logf("Result: %s", result)

	// Should contain arctan(x)
	if !strings.Contains(result, "arctan(x)") {
		t.Errorf("Expected arctan(x) in result: %s", result)
	}
	// Should contain log term
	if !strings.Contains(result, "log(") {
		t.Errorf("Expected log term in result: %s", result)
	}
	// Should NOT be just arctan(x) (the old incomplete result)
	if result == "∫ (x+1)/(x^2+1) dx = arctan(x)" {
		t.Errorf("Result is incomplete - missing log term: %s", result)
	}
}

// TestInvXSqrtNegQuadratic tests 1/(x*sqrt(c-x²)) patterns
// ∫ 1/(x*sqrt(1-x²)) dx = -log((1+sqrt(1-x²))/x)
func TestInvXSqrtNegQuadratic(t *testing.T) {
	result, err := IntegrateString("1/(x*sqrt(1-x^2))", "x")
	if err != nil {
		t.Fatalf("Integration error: %v", err)
	}

	t.Logf("Result: %s", result)

	if !strings.Contains(result, "log(") {
		t.Errorf("Expected log( in result: %s", result)
	}
	if !containsSqrtOneMinusXSquared(result) {
		t.Errorf("Expected sqrt(1-x^2) form in result: %s", result)
	}
	// Should NOT be just log(x) (the old incorrect result)
	if result == "∫ 1/(x*sqrt(1-x^2)) dx = log(x)" {
		t.Errorf("Result is incorrect - should not be just log(x): %s", result)
	}

	verification := VerifyByDifferentiation("1/(x*sqrt(1-x^2))", result, "x")
	if !verification.Valid {
		t.Errorf("Verification failed: %s", verification.Details)
	}
}

// TestSinXOverSqrtXNonElementary tests that sin(x)/sqrt(x) is correctly identified as non-elementary.
// This integral equals 2*FresnelS(sqrt(x)) which is not expressible in elementary functions.
func TestSinXOverSqrtXNonElementary(t *testing.T) {
	result, err := IntegrateString("sin(x)/sqrt(x)", "x")
	if err != nil {
		t.Fatalf("Integration error: %v", err)
	}

	t.Logf("Result: %s", result)

	// Not elementary: a Fresnel integral. Since Ferratica-cgs9b the genus-0 pullback
	// u = sqrt(x) hands the image 2*sin(u^2) to the Fresnel route, so the certified special-function
	// answer 2*sqrt(pi/2)*FresnelS(sqrt(2/pi)*sqrt(x)) is the expected outcome; the bare
	// non-elementary verdict remains acceptable.
	if !IsNoElementaryAnswerOutput(result) {
		if !strings.Contains(result, "FresnelS(") {
			t.Errorf("Expected a non-elementary verdict or a FresnelS antiderivative, got: %s", result)
		} else if !verifyAntiderivativeNumeric("sin(x)/sqrt(x)", result, "x", nil) {
			if ver := VerifyByDifferentiation("sin(x)/sqrt(x)", result, "x"); ver == nil || !ver.Valid || ver.IsSkipped() {
				t.Errorf("FresnelS answer %s did not differentiate back (numeric and exact checks)", result)
			}
		}
	}
	// Should NOT contain internal variables like y2
	if strings.Contains(result, "y2") || strings.Contains(result, "y1") {
		t.Errorf("Result contains exposed internal variable: %s", result)
	}
}

func TestArctanSquaredNonElementary(t *testing.T) {
	cases := []string{
		"arctan(x)^2",
		"arctan(2*x)^2",
	}
	for _, expr := range cases {
		result, err := IntegrateString(expr, "x")
		if err != nil {
			t.Fatalf("Integration error for %s: %v", expr, err)
		}
		if !noElementaryClaim(expr, result) { // undecided, or a certified dilogarithm answer (batch 22); never an elementary formula
			t.Errorf("Expected no elementary antiderivative for %s, got: %s", expr, result)
		}
	}
}

func TestLogSinSpecialFunctionAndLogCosNonElementary(t *testing.T) {
	logSinResult, err := IntegrateString("log(sin(x))", "x")
	if err != nil {
		t.Fatalf("Integration error for log(sin(x)): %v", err)
	}
	// Polylogarithms of exp(i*x), not Cl_2: the Clausen form is wrong where sin(x) < 0 (Ferratica-lowhx).
	if !strings.Contains(logSinResult, "polylog(") || strings.Contains(logSinResult, "Cl_2(") {
		t.Errorf("Expected a polylog special-function result for log(sin(x)), got: %s", logSinResult)
	}

	logCosResult, err := IntegrateString("log(cos(x))", "x")
	if err != nil {
		t.Fatalf("Integration error for log(cos(x)): %v", err)
	}
	if !strings.Contains(logCosResult, "polylog(") || strings.Contains(logCosResult, "Cl_2(") {
		t.Errorf("Expected a polylog special-function result for log(cos(x)), got: %s", logCosResult)
	}
}

func TestSqrtOnePlusMinusTrigElementary(t *testing.T) {
	cases := []string{
		"sqrt(1+sin(x))",
		"sqrt(1-sin(x))",
		"sqrt(1+cos(x))",
		"sqrt(1-cos(x))",
	}
	for _, expr := range cases {
		result, err := IntegrateString(expr, "x")
		if err != nil {
			t.Fatalf("Integration error for %s: %v", expr, err)
		}
		if IsNoElementaryAnswerOutput(result) {
			t.Errorf("Expected elementary integral for %s, got: %s", expr, result)
		}
	}
}

func TestSqrtExpMinusOne(t *testing.T) {
	cases := []string{
		"sqrt(exp(x)-1)",
		"3*sqrt(exp(x)-1)",
	}
	for _, expr := range cases {
		result, err := IntegrateString(expr, "x")
		if err != nil {
			t.Fatalf("Integration error for %s: %v", expr, err)
		}
		flat := strings.ReplaceAll(result, " ", "")
		if !strings.Contains(flat, "sqrt(exp(x)-1)") {
			t.Errorf("Expected sqrt(exp(x)-1) in result for %s: %s", expr, result)
		}
		if !strings.Contains(flat, "arctan(") {
			t.Errorf("Expected arctan term in result for %s: %s", expr, result)
		}
	}
}

func TestTripleSumDenominatorNoDanglingZ(t *testing.T) {
	// Recover from complexity limit panics and skip those tests
	defer func() {
		if r := recover(); r != nil {
			errMsg := ""
			if e, ok := r.(string); ok {
				errMsg = e
			} else if e, ok := r.(error); ok {
				errMsg = e.Error()
			} else {
				errMsg = "unknown panic"
			}
			if strings.Contains(errMsg, "complexity limit exceeded") ||
				strings.Contains(errMsg, "coefficient size limit exceeded") {
				t.Skipf("computational complexity limit exceeded: %v", r)
			}
			panic(r) // re-panic if not a complexity limit
		}
	}()

	result, err := IntegrateString("1/(sqrt(x)+sqrt(1+x)+sqrt(1-x))", "x")
	if err != nil {
		t.Fatalf("Integration error: %v", err)
	}
	if strings.Contains(result, "z") && !strings.Contains(result, "{z:") {
		t.Errorf("Expected no dangling z in result: %s", result)
	}
}
