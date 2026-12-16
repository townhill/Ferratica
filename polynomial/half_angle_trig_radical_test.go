package polynomial

import (
	"ferratica/parser"
	"math"
	"strings"
	"testing"
	"time"
)

// TestHalfAnglePerfectSquareRadicals covers the half-angle perfect-square trig radicals
// in BOTH the sqrt(...) call spelling and the (...)^(1/2) power spelling:
//
//	sqrt(1+cos x) = sqrt(2)|cos(x/2)|,  sqrt(1-cos x) = sqrt(2)|sin(x/2)|,
//	sqrt(1±sin x) = |sin(x/2) ± cos(x/2)|.
//
// Regression for Ferratica-gwqk (the power form (1+cos(x))^(1/2) leaked an
// internal Weierstrass variable u1 and returned a WRONG result) and Ferratica-1jmz
// (the power forms (1±sin(x))^(1/2), (1-cos(x))^(1/2) were reported non-elementary).
// The sqrt(...) spellings always worked; the fix canonicalizes (1±sin/cos(u))^(1/2) to
// sqrt(...) before the candidate handlers run, so both spellings take the working path.
//
// Each result must: be elementary, expose no internal variable, and verify by
// differentiation against the sqrt-call integrand (which the verifier normalizes cleanly).
func TestHalfAnglePerfectSquareRadicals(t *testing.T) {
	cases := []struct{ pow, sqrtForm string }{
		{"(1+cos(x))^(1/2)", "sqrt(1+cos(x))"},
		{"(1-cos(x))^(1/2)", "sqrt(1-cos(x))"},
		{"(1+sin(x))^(1/2)", "sqrt(1+sin(x))"},
		{"(1-sin(x))^(1/2)", "sqrt(1-sin(x))"},
	}
	for _, c := range cases {
		for _, expr := range []string{c.pow, c.sqrtForm} {
			expr := expr
			t.Run(expr, func(t *testing.T) {
				r, err := IntegrateString(expr, "x")
				if err != nil {
					t.Fatalf("IntegrateString(%q) error: %v", expr, err)
				}
				if strings.TrimSpace(r) == "" || IsNoElementaryAnswerOutput(r) {
					t.Fatalf("expected an elementary primitive for %q, got %q", expr, r)
				}
				if containsExposedInternalVar(r, "x") ||
					strings.Contains(r, "u1") || strings.Contains(r, "tEuler") || strings.Contains(r, "uSqQ") {
					t.Fatalf("result for %q leaks an internal variable: %q", expr, r)
				}
				// Verify against the sqrt-call spelling (VerifyByDifferentiation normalizes
				// sqrt cleanly; the power-form integrand is the same value).
				ver := VerifyByDifferentiation(c.sqrtForm, r, "x")
				if ver == nil || !ver.Valid || ver.IsSkipped() {
					t.Fatalf("result for %q did not verify: %q (ver=%+v)", expr, r, ver)
				}
			})
		}
	}
}

// TestHalfAnglePerfectSquareRadicalsGlobalBranch pins GLOBAL branch validity for the
// half-angle perfect-square family (Ferratica-1jmz): the plain half-angle form
// √2·(∫T^n) is only valid where T(phase) ≥ 0, so when it fails the numeric derivative
// gate the handler must return the sign-carrying assembly 2·T·(∫T^n)/sqrt(base)
// (sgn(T) = √2·T/sqrt(base)), which differentiates back exactly on every branch
// component — e.g. ∫sqrt(1−cos x) = −2·sin(x)/sqrt(1−cos x).
func TestHalfAnglePerfectSquareRadicalsGlobalBranch(t *testing.T) {
	cases := []string{
		"sqrt(1+sin(x))",   // RUBI audit: was "Non-elementary integral"
		"sqrt(1-sin(x))",   // RUBI audit: was "Non-elementary integral"
		"sqrt(1-cos(x))",   // RUBI audit: was "Non-elementary integral"
		"sqrt(1+cos(x))",   // already integrated; must stay verified
		"sqrt(1-cos(3*x))", // family: scaled angle
		"sqrt(1+sin(x/3))", // family: fractional angle scale
		"(1-cos(x))^(3/2)", // family: higher odd power, sign-carried
		"(1+sin(2*x))^(5/2)",
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			r, err := IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", expr, err)
			}
			if strings.TrimSpace(r) == "" || IsNoElementaryAnswerOutput(r) {
				t.Fatalf("expected an elementary primitive for %q, got %q", expr, r)
			}
			if !verifyAntiderivativeNumeric(expr, r, "x", nil) {
				t.Fatalf("primitive for %q = %q is not globally branch-valid (numeric derivative gate failed)", expr, r)
			}
		})
	}
}

// TestHalfAngleRewriteDoesNotTouchBinomials guards that the (1±sin/cos)^(1/2) -> sqrt
// canonicalization does NOT convert polynomial (Chebyshev/binomial) radicands of the same
// 1±... shape, which must keep integrating via their power-form handlers.
func TestHalfAngleRewriteDoesNotTouchBinomials(t *testing.T) {
	cases := []string{
		"(1+2*x)^(1/2)",   // affine binomial; primitive 1/3*(1+2x)^(3/2)
		"x*(1+x^2)^(1/2)", // primitive 1/3*(1+x^2)^(3/2)
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			r, err := IntegrateString(expr, "x")
			if err != nil || strings.TrimSpace(r) == "" || IsNoElementaryAnswerOutput(r) {
				t.Fatalf("expected an elementary primitive for %q, got %q (err=%v)", expr, r, err)
			}
			ver := VerifyByDifferentiation(expr, r, "x")
			if ver == nil || !ver.Valid || ver.IsSkipped() {
				t.Fatalf("result for %q did not verify: %q (ver=%+v)", expr, r, ver)
			}
		})
	}
}

func TestHalfAngleHalfIntegerTrigPowers(t *testing.T) {
	cases := []struct {
		expr   string
		points []float64
	}{
		{"(1-sin(2/3*x))^(5/2)", []float64{0.2, 0.4, 0.7, 1.0}},
		{"(1+sin(3*x))^(3/2)", []float64{-0.2, -0.1, 0.1, 0.2}},
		{"(1-cos(5/2*x))^(3/2)", []float64{0.2, 0.4, 0.6, 0.8}},
		{"(1+cos(x))^(5/2)", []float64{-0.6, -0.2, 0.2, 0.6}},
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr.expr, func(t *testing.T) {
			got := integrateOrTimeout(t, expr.expr, "x", 2*time.Second)
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) = %q, want elementary half-angle primitive", expr.expr, got)
			}
			if strings.Contains(got, "tan((1/2)") || containsExposedInternalVar(got, "x") {
				t.Fatalf("IntegrateString(%q) used a heavy/internal fallback instead of half-angle power reduction: %q", expr.expr, got)
			}
			if !trigFDmatchesAtPoints(t, got, expr.expr, expr.points) {
				t.Fatalf("primitive for %q does not differentiate back numerically on the regular branch: %q", expr.expr, got)
			}
		})
	}
}

func TestTryIntegrateHalfAngleSinCosHalfIntegerPower(t *testing.T) {
	parsed, errs := parser.Parse("(1-sin(2/3*x))^(5/2)")
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse failed: %v", errs)
	}
	got, ok := tryIntegrateHalfAngleSinCosHalfIntegerPower(parsed, "x")
	if !ok {
		t.Fatalf("tryIntegrateHalfAngleSinCosHalfIntegerPower did not match reported family")
	}
	// 23vv: the primitive carries the branch factor eps = sqrt(2)*h/sqrt(base) = +-1 through the
	// integrand's own radical, F = 2*h*P/sqrt(base). It used to pin the eps = +1 spelling
	// sqrt(2)*P, which is wrong (relative error 2) wherever h = sin(pi/4 - u/2) < 0
	// (half_angle_branch_23vv_test.go refutes that spelling).
	for _, want := range []string{"sqrt(1 - sin(", "pi/4", "cos("} {
		if !strings.Contains(got, want) {
			t.Fatalf("primitive %q missing %q", got, want)
		}
	}
	if strings.Contains(got, "sqrt(2)") {
		t.Fatalf("primitive %q is the eps = +1 spelling sqrt(2)*P, wrong where the half-angle factor is negative", got)
	}
}

func TestAffineTrigDerivativeSubstitution(t *testing.T) {
	cases := []struct {
		expr   string
		points []float64
	}{
		{
			"cos(x)*(-cos(x)^2+2*(1+2*sin(x))^(1/4))/(1+2*sin(x))^(3/2)",
			[]float64{-0.2, -0.1, 0.1, 0.2},
		},
		{
			"cos(x)*(1+2*sin(x))^(1/4)",
			[]float64{-0.2, -0.1, 0.1, 0.2},
		},
		{
			"cos(2*x)*(3+sin(2*x))^(1/3)",
			[]float64{-0.3, -0.1, 0.1, 0.3},
		},
		{
			"sin(x)*((2+3*cos(x))^(5/4)+sin(x)^2)/(2+3*cos(x))^(3/2)",
			[]float64{-0.4, -0.2, 0.2, 0.4},
		},
		{
			"(1+2*cos(x)^2)^(5/2)*sin(x)",
			[]float64{-0.4, -0.2, 0.2, 0.4},
		},
		{
			"(1+2*sin(x)^2)^(5/2)*cos(x)",
			[]float64{-0.4, -0.2, 0.2, 0.4},
		},
		{
			"(3+5*cos(2*x)^2)^(3/2)*sin(2*x)",
			[]float64{-0.3, -0.1, 0.1, 0.3},
		},
		{
			"cos(x)*(5*cos(x)^2+sin(x)^2)^(5/2)",
			[]float64{-0.4, -0.2, 0.2, 0.4},
		},
		{
			"sin(x)*(5*sin(x)^2+cos(x)^2)^(5/2)",
			[]float64{-0.4, -0.2, 0.2, 0.4},
		},
		{
			"cos(2*x)*(7-3*sin(2*x)^2)^(3/2)",
			[]float64{-0.3, -0.1, 0.1, 0.3},
		},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			got := integrateOrTimeout(t, tc.expr, "x", parallelLoadTimeout(8*time.Second))
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) = %q, want elementary affine-trig substitution primitive", tc.expr, got)
			}
			if strings.Contains(got, "tan((1/2)") || containsExposedInternalVar(got, "x") {
				t.Fatalf("IntegrateString(%q) used a heavy/internal fallback instead of affine-trig substitution: %q", tc.expr, got)
			}
			if !trigFDmatchesAtPoints(t, got, tc.expr, tc.points) {
				t.Fatalf("primitive for %q does not differentiate back numerically on the regular branch: %q", tc.expr, got)
			}
		})
	}
}

func TestTryIntegrateAffineTrigDerivativeSubstitution(t *testing.T) {
	parsed, errs := parser.Parse("cos(x)*(-cos(x)^2+2*(1+2*sin(x))^(1/4))/(1+2*sin(x))^(3/2)")
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse failed: %v", errs)
	}
	got, ok := tryIntegrateAffineTrigDerivativeSubstitution(parsed, "x")
	if !ok {
		t.Fatalf("tryIntegrateAffineTrigDerivativeSubstitution did not match reported family")
	}
	for _, want := range []string{"sin(x)", "sqrt(1 + 2*sin(x))", "^(1/4)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("primitive %q missing %q", got, want)
		}
	}

	parsed, errs = parser.Parse("(1+2*cos(x)^2)^(5/2)*sin(x)")
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse failed: %v", errs)
	}
	got, ok = tryIntegrateAffineTrigDerivativeSubstitution(parsed, "x")
	if !ok {
		t.Fatalf("tryIntegrateAffineTrigDerivativeSubstitution did not match plain-base Chebyshev binomial family")
	}
	if !trigFDmatchesAtPoints(t, got, "(1+2*cos(x)^2)^(5/2)*sin(x)", []float64{-0.4, -0.2, 0.2, 0.4}) {
		t.Fatalf("primitive does not differentiate back numerically on the regular branch: %q", got)
	}

	parsed, errs = parser.Parse("cos(x)*(5*cos(x)^2+sin(x)^2)^(5/2)")
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse failed: %v", errs)
	}
	got, ok = tryIntegrateAffineTrigDerivativeSubstitution(parsed, "x")
	if !ok {
		t.Fatalf("tryIntegrateAffineTrigDerivativeSubstitution did not match negative-quadratic Chebyshev binomial family")
	}
	if !strings.Contains(got, "arcsin") {
		t.Fatalf("primitive %q should use the circular inverse-trig base for a-b*u^2", got)
	}
	if !trigFDmatchesAtPoints(t, got, "cos(x)*(5*cos(x)^2+sin(x)^2)^(5/2)", []float64{-0.4, -0.2, 0.2, 0.4}) {
		t.Fatalf("primitive does not differentiate back numerically on the regular branch: %q", got)
	}
}

func TestAffineTanDerivativeSubstitution(t *testing.T) {
	cases := []struct {
		expr   string
		points []float64
	}{
		{
			"(-sqrt(4-3*tan(x))+3*tan(x))/(cos(x)^2*(4-3*tan(x))^(3/2))",
			[]float64{-0.2, -0.1, 0.1, 0.2},
		},
		{
			"(4-3*tan(x))^(1/4)/cos(x)^2",
			[]float64{-0.2, -0.1, 0.1, 0.2},
		},
		{
			"(2+tan(x))^(1/3)/cos(x)^2",
			[]float64{-0.2, -0.1, 0.1, 0.2},
		},
		{
			"(5+2*tan(2*x))^(1/4)/cos(2*x)^2",
			[]float64{-0.2, -0.1, 0.1, 0.2},
		},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			got := integrateOrTimeout(t, tc.expr, "x", parallelLoadTimeout(3*time.Second))
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) = %q, want elementary affine-tan substitution primitive", tc.expr, got)
			}
			if strings.Contains(got, "tan((1/2)") || containsExposedInternalVar(got, "x") {
				t.Fatalf("IntegrateString(%q) used a heavy/internal fallback instead of affine-tan substitution: %q", tc.expr, got)
			}
			if !trigFDmatchesAtPoints(t, got, tc.expr, tc.points) {
				t.Fatalf("primitive for %q does not differentiate back numerically on the regular branch: %q", tc.expr, got)
			}
		})
	}
}

func TestTryIntegrateAffineTanDerivativeSubstitution(t *testing.T) {
	parsed, errs := parser.Parse("(-sqrt(4-3*tan(x))+3*tan(x))/(cos(x)^2*(4-3*tan(x))^(3/2))")
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse failed: %v", errs)
	}
	got, ok := tryIntegrateAffineTanDerivativeSubstitution(parsed, "x")
	if !ok {
		t.Fatalf("tryIntegrateAffineTanDerivativeSubstitution did not match reported tangent-derivative family")
	}
	if !trigFDmatchesAtPoints(t, got, "(-sqrt(4-3*tan(x))+3*tan(x))/(cos(x)^2*(4-3*tan(x))^(3/2))", []float64{-0.2, -0.1, 0.1, 0.2}) {
		t.Fatalf("primitive does not differentiate back numerically on the regular branch: %q", got)
	}
	for _, want := range []string{"tan(x)", "sqrt", "log"} {
		if !strings.Contains(got, want) {
			t.Fatalf("primitive %q missing %q", got, want)
		}
	}
}

func TestTryIntegrateAffineTanDerivativeSubstitutionSecSpelling(t *testing.T) {
	parsed, errs := parser.Parse("sec(x)^2*(2+tan(x))^(1/3)")
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse failed: %v", errs)
	}
	got, ok := tryIntegrateAffineTanDerivativeSubstitution(parsed, "x")
	if !ok {
		t.Fatalf("tryIntegrateAffineTanDerivativeSubstitution did not match explicit sec^2 tangent-derivative carrier")
	}
	for _, want := range []string{"tan(x)", "cbrt"} {
		if !strings.Contains(got, want) {
			t.Fatalf("primitive %q missing %q", got, want)
		}
	}
}

func TestAffineTanLinearRadicalPower(t *testing.T) {
	cases := []struct {
		name     string
		expr     string
		points   []float64
		verifyFD bool
	}{
		{
			name:     "reported-negative-three-halves",
			expr:     "1/(4+3*tan(2*x))^(3/2)",
			points:   []float64{-0.25, -0.1, 0.05, 0.2},
			verifyFD: true,
		},
		{
			name:     "negative-one-half",
			expr:     "1/sqrt(4+3*tan(2*x))",
			points:   nil, // existing rational integrator returns a complex-log splitting-field form.
			verifyFD: false,
		},
		{
			name:     "positive-three-halves",
			expr:     "(4+3*tan(2*x))^(3/2)",
			points:   nil, // existing rational integrator returns a complex-log splitting-field form.
			verifyFD: false,
		},
		{
			name:     "negative-tangent-scale",
			expr:     "2/(5-2*tan(x))^(3/2)",
			points:   []float64{-0.3, -0.1, 0.1, 0.3},
			verifyFD: true,
		},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got := integrateOrTimeout(t, tc.expr, "x", parallelLoadTimeout(5*time.Second))
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) = %q, want elementary affine-tan radical-power primitive", tc.expr, got)
			}
			if strings.Contains(got, "∫") || strings.Contains(got, "Integral") || containsExposedInternalVar(got, "x") {
				t.Fatalf("IntegrateString(%q) returned an unresolved/internal primitive: %q", tc.expr, got)
			}
			if !strings.Contains(got, "tan(") || !strings.Contains(got, "sqrt") {
				t.Fatalf("primitive for %q = %q, want back-substitution in sqrt(a+b*tan(theta))", tc.expr, got)
			}
			if tc.verifyFD && !trigFDmatchesAtPoints(t, got, tc.expr, tc.points) {
				t.Fatalf("primitive for %q does not differentiate back numerically on the regular branch: %q", tc.expr, got)
			}
		})
	}
}

func TestTryIntegrateAffineTanLinearRadicalPower(t *testing.T) {
	parsed, errs := parser.Parse("1/(4+3*tan(2*x))^(3/2)")
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse failed: %v", errs)
	}
	got, ok := tryIntegrateAffineTanLinearRadicalPower(parsed, "x")
	if !ok {
		t.Fatalf("tryIntegrateAffineTanLinearRadicalPower did not match reported affine-tan half-power family")
	}
	for _, want := range []string{"tan(2*x)", "sqrt", "arctan"} {
		if !strings.Contains(got, want) {
			t.Fatalf("primitive %q missing %q", got, want)
		}
	}
	if !trigFDmatchesAtPoints(t, got, "1/(4+3*tan(2*x))^(3/2)", []float64{-0.25, -0.1, 0.05, 0.2}) {
		t.Fatalf("primitive does not differentiate back numerically on the regular branch: %q", got)
	}
}

func TestResidualTrigAlgebraicSubstitutionFamilies(t *testing.T) {
	cases := []struct {
		name      string
		expr      string
		points    []float64
		verifyFD  bool
		wantParts []string
	}{
		{
			name:     "cyclotomic-cos-quartic",
			expr:     "cos(x)^2/sqrt(1+cos(x)^2+cos(x)^4)",
			points:   []float64{-0.4, -0.2, 0.2, 0.4},
			verifyFD: true,
			wantParts: []string{
				"arctan",
				"sqrt(1 + cos(x)^2 + cos(x)^4)",
			},
		},
		{
			name:     "tan-square-carrier",
			expr:     "sqrt(1+tan(x)^4)*tan(x)",
			points:   []float64{0.1, 0.2, 0.35, 0.5},
			verifyFD: true,
			wantParts: []string{
				"tan(x)^2",
				"sqrt",
			},
		},
		{
			name:     "sec-derivative-carrier",
			expr:     "tan(x)/sqrt(1+sec(x)^3)",
			points:   []float64{0.1, 0.2, 0.35, 0.5},
			verifyFD: true,
			wantParts: []string{
				"sec(x)",
				"log",
			},
		},
		{
			name:     "tan-quadratic-radical",
			expr:     "sqrt(2+2*tan(x)+tan(x)^2)",
			points:   nil, // current exact Euler output is a complex-log splitting-field form.
			verifyFD: false,
			wantParts: []string{
				"tan(x)",
				"sqrt(tan(x)^2 + 2*tan(x) + 2)",
			},
		},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got := integrateOrTimeout(t, tc.expr, "x", parallelLoadTimeout(5*time.Second))
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) = %q, want elementary trig-algebraic substitution primitive", tc.expr, got)
			}
			if strings.Contains(got, "∫") || strings.Contains(got, "Integral") || containsExposedInternalVar(got, "x") {
				t.Fatalf("IntegrateString(%q) returned an unresolved/internal primitive: %q", tc.expr, got)
			}
			for _, want := range tc.wantParts {
				if !strings.Contains(got, want) {
					t.Fatalf("primitive for %q = %q, missing %q", tc.expr, got, want)
				}
			}
			if tc.verifyFD && !trigFDmatchesAtPoints(t, got, tc.expr, tc.points) {
				t.Fatalf("primitive for %q does not differentiate back numerically on the regular branch: %q", tc.expr, got)
			}
		})
	}
}

func trigFDmatchesAtPoints(t *testing.T, answer, integrand string, points []float64) bool {
	t.Helper()
	fa, e1 := parser.Parse(answer)
	ga, e2 := parser.Parse(integrand)
	if len(e1) > 0 || len(e2) > 0 || fa == nil || ga == nil {
		return false
	}
	const h = 1e-6
	checked := 0
	for _, x0 := range points {
		fp, ep := evalNumericExprFloat64(fa, map[string]float64{"x": x0 + h})
		fm, em := evalNumericExprFloat64(fa, map[string]float64{"x": x0 - h})
		g, eg := evalNumericExprFloat64(ga, map[string]float64{"x": x0})
		if ep != nil || em != nil || eg != nil {
			continue
		}
		d := (fp - fm) / (2 * h)
		if math.IsNaN(d) || math.IsNaN(g) {
			continue
		}
		if math.Abs(d-g) > 1e-4*(1+math.Abs(g)) {
			return false
		}
		checked++
	}
	return checked == len(points)
}
