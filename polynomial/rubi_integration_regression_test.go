package polynomial

import (
	"strings"
	"testing"
	"time"
)

func TestRubiRegression_TanHalfAngleDoesNotLeakOntoBaseVariableT(t *testing.T) {
	cases := []struct {
		expr     string
		variable string
		want     []string
	}{
		{
			expr:     "t*(1+t)^(1/4)",
			variable: "t",
			want:     []string{"(t + 1)^(1/4)"},
		},
		{
			expr:     "log(1-t)/(1-t)",
			variable: "t",
			want:     []string{"(-1/2)*log(1 - t)^2"},
		},
	}

	for _, tc := range cases {
		got := integrateOrTimeout(t, tc.expr, tc.variable, 10*time.Second)
		if strings.Contains(got, "tan(t/2)") || strings.Contains(got, "sin(tan") {
			t.Fatalf("IntegrateString(%q) leaked tan-half-angle state: %s", tc.expr, got)
		}
		for _, needle := range tc.want {
			if !strings.Contains(got, needle) {
				t.Fatalf("IntegrateString(%q) = %s, missing %q", tc.expr, got, needle)
			}
		}
		if !IsNoElementaryAnswerOutput(got) {
			if ver := VerifyByDifferentiation(tc.expr, got, tc.variable); ver == nil || (!ver.Valid && !ver.IsSkipped()) {
				t.Fatalf("IntegrateString(%q) returned unverifiable result %q (ver=%+v)", tc.expr, got, ver)
			}
		}
	}
}

func TestRubiRegression_RationalPowerDerivativeFamilies(t *testing.T) {
	cases := []struct {
		expr       string
		variable   string
		verify     bool
		wantSubstr []string
	}{
		{
			expr:       "sin(x)/sqrt(cos(x)^3)",
			variable:   "x",
			verify:     false,
			wantSubstr: []string{"sqrt(cos(x))"},
		},
		{
			expr:       "(cos(x)+sin(x))/(-cos(x)+sin(x))^(1/3)",
			variable:   "x",
			verify:     true,
			wantSubstr: []string{"(3/2)", "cbrt(-cos(x) + sin(x))^2"},
		},
		{
			expr:       "x/(sqrt(1+x^2)*sqrt(1+sqrt(1+x^2)))",
			variable:   "x",
			verify:     true,
			wantSubstr: []string{"sqrt(1 + sqrt(1 + x^2))"},
		},
		{
			expr:       "sin(2*x)*sqrt(1+3*cos(x)^2)",
			variable:   "x",
			verify:     true,
			wantSubstr: []string{"(-2/9)", "1 + 3*cos(x)^2"},
		},
	}

	for _, tc := range cases {
		got := integrateOrTimeout(t, tc.expr, tc.variable, 10*time.Second)
		if IsNoElementaryAnswerOutput(got) {
			t.Fatalf("IntegrateString(%q) unexpectedly returned %s", tc.expr, got)
		}
		for _, needle := range tc.wantSubstr {
			if !strings.Contains(got, needle) {
				t.Fatalf("IntegrateString(%q) = %s, missing %q", tc.expr, got, needle)
			}
		}
		if tc.verify {
			verifyResult(t, tc.expr, got, tc.variable)
		}
	}
}

func TestRubiRegression_AffineFractionalPowerTrig(t *testing.T) {
	expr := "sin((-1+x)^(1/4))"
	got := integrateOrTimeout(t, expr, "x", 10*time.Second)
	if strings.Contains(got, "tan((1/2)") {
		t.Fatalf("IntegrateString(%q) used tangent-half-angle fallback instead of affine fractional-power substitution: %s", expr, got)
	}
	for _, needle := range []string{
		"sin((-1 + x)^(1/4))",
		"cos((-1 + x)^(1/4))",
	} {
		if !strings.Contains(got, needle) {
			t.Fatalf("IntegrateString(%q) = %s, missing %q", expr, got, needle)
		}
	}
	// The cubic power of the radical is spelled ((-1+x)^(1/4))^3 by the affine fractional-power
	// substitution and (-1 + x)^(3/4) by the genus-0 pullback that answers it since
	// Ferratica-cgs9b; the two are the same principal power ((z^(1/4))^3 = z^(3/4),
	// Corless-Jeffrey Thm 5 with an integer outer exponent).
	if !strings.Contains(got, "((-1 + x)^(1/4))^3") && !strings.Contains(got, "(-1 + x)^(3/4)") {
		t.Fatalf("IntegrateString(%q) = %s, missing the cubic power of the radical", expr, got)
	}
	verifyResult(t, expr, got, "x")
}

func TestRubiRegression_TrigSquareRationalDoesNotHang(t *testing.T) {
	cases := []struct {
		expr       string
		variable   string
		needles    []string
		forbidden  []string
		timeoutDur time.Duration
	}{
		{
			expr:       "sin(x)^2/(1+sin(x)^2)",
			variable:   "x",
			needles:    []string{"x", "arctan((sqrt(2))*tan(x))", "sqrt(2)"},
			forbidden:  []string{"Non-elementary"},
			timeoutDur: 3 * time.Second,
		},
		{
			expr:       "cos(x)^2/(1+cos(x)^2)",
			variable:   "x",
			needles:    []string{"x", "arctan((sqrt(1/2))*tan(x))", "sqrt(2)"},
			forbidden:  []string{"Non-elementary"},
			timeoutDur: 3 * time.Second,
		},
	}
	for _, tc := range cases {
		got := integrateOrTimeout(t, tc.expr, tc.variable, tc.timeoutDur)
		for _, forbidden := range tc.forbidden {
			if strings.Contains(got, forbidden) {
				t.Fatalf("IntegrateString(%q) returned forbidden marker %q: %s", tc.expr, forbidden, got)
			}
		}
		for _, needle := range tc.needles {
			if !strings.Contains(got, needle) {
				t.Fatalf("IntegrateString(%q) = %s, missing %q", tc.expr, got, needle)
			}
		}
	}
}

func TestRubiRegression_LinearTrigNumeratorOverLinearTrigDenominator(t *testing.T) {
	cases := []struct {
		expr    string
		needles []string
	}{
		{
			expr: "sin(x)/(1+cos(x)+sin(x))",
			needles: []string{
				"(1/2)*x",
				"(-1/2)*log(1 + cos(x) + sin(x))",
				"(-1/2)*log(1 + tan((1/2)*x))",
			},
		},
		{
			expr: "cos(x)/(1+cos(x)+sin(x))",
			needles: []string{
				"(1/2)*x",
				"(1/2)*log(1 + cos(x) + sin(x))",
				"(-1/2)*log(1 + tan((1/2)*x))",
			},
		},
	}

	for _, tc := range cases {
		got := integrateOrTimeout(t, tc.expr, "x", 15*time.Second)
		if IsNoElementaryAnswerOutput(got) {
			t.Fatalf("IntegrateString(%q) returned %s", tc.expr, got)
		}
		for _, needle := range tc.needles {
			if !strings.Contains(got, needle) {
				t.Fatalf("IntegrateString(%q) = %s, missing %q", tc.expr, got, needle)
			}
		}
		verifyResult(t, tc.expr, got, "x")
	}
}
