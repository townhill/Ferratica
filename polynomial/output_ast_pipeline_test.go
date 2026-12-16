package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

func TestOutputAST_Phase0_TokenCollisionBoundaries(t *testing.T) {
	got := ApplyVarSubstitutions(
		"t1+t10+y1+y10+arctan(t1)",
		map[string]string{
			"t1": "exp(v)",
			"y1": "sqrt(v)",
		},
	)
	want := "exp(v)+t10+sqrt(v)+y10+arctan(exp(v))"
	if got != want {
		t.Fatalf("ApplyVarSubstitutions collision mismatch: got %q want %q", got, want)
	}
}

func TestOutputAST_Phase0_UnusualVariableNames(t *testing.T) {
	// Ensure user variable names like x1 do not get flagged as internal yN/tN artifacts.
	if containsExposedInternalVar("x1 + x1^2", "x1") {
		t.Fatalf("containsExposedInternalVar incorrectly flagged variable x1")
	}
	if !containsExposedInternalVar("x1 + y2", "x1") {
		t.Fatalf("containsExposedInternalVar should flag y2 as internal variable")
	}
}

func TestOutputAST_Phase0_FormatWithSubstitutionTokenSafety(t *testing.T) {
	builder := NewFieldBuilder("x")
	builder.VarToExpr["t1"] = ExtensionInfo{FuncName: "exp", ArgStr: "x"}
	builder.VarToExpr["y1"] = ExtensionInfo{FuncName: "sqrt", ArgStr: "x"}

	got := builder.FormatWithSubstitution("t1+t10+y1+y10+t1^2")
	want := "exp(x)+t10+sqrt(x)+y10+(exp(x))^2"
	if got != want {
		t.Fatalf("FormatWithSubstitution token mismatch: got %q want %q", got, want)
	}
}

func TestOutputAST_Phase0_5_CentralizedFinalizeMatchesParallel(t *testing.T) {
	builder := NewFieldBuilder("x")
	parsed, errs := parser.Parse("x")
	if len(errs) > 0 {
		t.Fatalf("parse error: %v", errs[0])
	}
	if _, _, err := builder.BuildFraction(parsed); err != nil {
		t.Fatalf("BuildFraction error: %v", err)
	}

	res := &parallelRischPipelineResult{
		Method:  parallelRischPipelineCandidates,
		Builder: builder,
		AntiRF:  NewRationalFunc(NewPolyVar("x"), polyOne),
	}
	got, ok := formatParallelRischPipelineResult(res, "x")
	if !ok {
		t.Fatalf("formatParallelRischPipelineResult returned !ok")
	}

	want := FinalizeOutput("x", OutputFinalizeOptions{
		Variable:                      "x",
		Builder:                       builder,
		ApplyLegacyTrigSimplification: true,
	})
	if got != want {
		t.Fatalf("centralized finalize mismatch: got %q want %q", got, want)
	}
}

func TestOutputAST_Phase2_3_WeierstrassSimplify(t *testing.T) {
	cases := []struct {
		in   string
		want string
	}{
		{"(2*tan(x/2))/(1+tan(x/2)^2)", "sin(x)"},
		{"(1-tan(x/2)^2)/(1+tan(x/2)^2)", "cos(x)"},
		{"(2*tan(x/2))/(1-tan(x/2)^2)", "tan(x)"},
	}

	for _, tc := range cases {
		parsed, errs := parser.Parse(tc.in)
		if len(errs) > 0 {
			t.Fatalf("parse error for %q: %v", tc.in, errs[0])
		}
		got := formatExpr(simplifyOutputAST(parsed, "x"))
		if got != tc.want {
			t.Fatalf("simplifyOutputAST(%q) = %q, want %q", tc.in, got, tc.want)
		}
	}
}

func TestOutputAST_Phase3_PowerSimplifyPass(t *testing.T) {
	cases := []struct {
		in   string
		want string
	}{
		{"(x^2)*(x^3)", "x^5"},
		{"(x^5)/(x^2)", "x^3"},
		{"(x^2)^3", "x^6"},
	}

	for _, tc := range cases {
		parsed, errs := parser.Parse(tc.in)
		if len(errs) > 0 {
			t.Fatalf("parse error for %q: %v", tc.in, errs[0])
		}
		got := formatExpr(simplifyOutputAST(parsed, "x"))
		if got != tc.want {
			t.Fatalf("simplifyOutputAST(%q) = %q, want %q", tc.in, got, tc.want)
		}
	}
}

func TestOutputAST_Phase5_GuardUnsafeArctanTanCollapse(t *testing.T) {
	t.Setenv("BL_UNSAFE_ARCTAN_TAN_COLLAPSE", "0")
	in := "arctan(tan(x/2))"
	got := FinalizeOutput(in, OutputFinalizeOptions{
		Variable:                      "x",
		ApplyLegacyTrigSimplification: true,
	})
	if got != in {
		t.Fatalf("expected guarded arctan(tan(.)) to remain unchanged, got %q", got)
	}
}

func TestOutputAST_Phase5_LegacyStringSimplifiersGatedByDefault(t *testing.T) {
	// BL_LEGACY_STRING_SIMPLIFIERS is not set (default = off).
	// Verify that the regex-based simplifyExpPowers, simplifySqrtPowers, and
	// simplifyFuncPowerParens are NOT invoked; the AST pipeline handles them.
	if allowLegacyStringSimplifiers() {
		t.Fatalf("legacy string simplifiers should be off by default")
	}
}

func TestOutputAST_Phase5_LegacyStringSimplifiersOptIn(t *testing.T) {
	t.Setenv("BL_LEGACY_STRING_SIMPLIFIERS", "1")
	if !allowLegacyStringSimplifiers() {
		t.Fatalf("expected BL_LEGACY_STRING_SIMPLIFIERS=1 to enable legacy simplifiers")
	}
}

func TestOutputAST_Phase5_ExpPowerAST(t *testing.T) {
	// exp(a)^n → exp(n*a) handled by AST pipeline.
	cases := []struct {
		in   string
		want string
	}{
		{"exp(x)^2", "exp(2*x)"},
		{"exp(x)^3", "exp(3*x)"},
	}
	for _, tc := range cases {
		parsed, errs := parser.Parse(tc.in)
		if len(errs) > 0 {
			t.Fatalf("parse error for %q: %v", tc.in, errs[0])
		}
		got := formatExpr(simplifyOutputAST(parsed, "x"))
		if got != tc.want {
			t.Fatalf("simplifyOutputAST(%q) = %q, want %q", tc.in, got, tc.want)
		}
	}
}

func TestOutputAST_Phase5_SqrtPowerAST(t *testing.T) {
	// sqrt(f)^n → f^(n/2) handled by AST pipeline.
	cases := []struct {
		in   string
		want string
	}{
		{"sqrt(x)^2", "x"},
		{"sqrt(x)^4", "x^2"},
	}
	for _, tc := range cases {
		parsed, errs := parser.Parse(tc.in)
		if len(errs) > 0 {
			t.Fatalf("parse error for %q: %v", tc.in, errs[0])
		}
		got := formatExpr(simplifyOutputAST(parsed, "x"))
		if got != tc.want {
			t.Fatalf("simplifyOutputAST(%q) = %q, want %q", tc.in, got, tc.want)
		}
	}
}

func TestOutputAST_Phase5_SecantSquaredAST(t *testing.T) {
	// 1/(1+tan(u)^2) → cos(u)^2 handled by AST pipeline.
	in := "1/(1+tan(x)^2)"
	parsed, errs := parser.Parse(in)
	if len(errs) > 0 {
		t.Fatalf("parse error for %q: %v", in, errs[0])
	}
	got := formatExpr(simplifyOutputAST(parsed, "x"))
	if got != "cos(x)^2" {
		t.Fatalf("simplifyOutputAST(%q) = %q, want %q", in, got, "cos(x)^2")
	}
}

func TestOutputAST_Phase5_WeierstrassCommutedForm(t *testing.T) {
	// (-tan(x/2)^2 + 1)/(1+tan(x/2)^2) → cos(x)
	// Tests the commuted Add(Neg(tan^2), 1) form.
	in := "(-tan(x/2)^2+1)/(1+tan(x/2)^2)"
	parsed, errs := parser.Parse(in)
	if len(errs) > 0 {
		t.Fatalf("parse error for %q: %v", in, errs[0])
	}
	got := formatExpr(simplifyOutputAST(parsed, "x"))
	if got != "cos(x)" {
		t.Fatalf("simplifyOutputAST(%q) = %q, want %q", in, got, "cos(x)")
	}
}

func TestOutputAST_Phase5_AddNegToSub(t *testing.T) {
	// a + (-b) → a - b canonicalization in AST pipeline.
	in := "x + (-1)*y"
	parsed, errs := parser.Parse(in)
	if len(errs) > 0 {
		t.Fatalf("parse error for %q: %v", in, errs[0])
	}
	got := formatExpr(simplifyOutputAST(parsed, "x"))
	if got != "x - y" {
		t.Fatalf("simplifyOutputAST(%q) = %q, want %q", in, got, "x - y")
	}
}

func TestOutputAST_Phase5_FormatExprPrecedence(t *testing.T) {
	// Verify formatExpr produces clean precedence-based output without
	// redundant parens inside function calls.
	cases := []struct {
		in   string
		want string
	}{
		// Function args should not get extra parens.
		{"sqrt(x^2+1)", "sqrt(x^2 + 1)"},
		// Rational coefficients get parens in mul context for clarity.
		{"(1/2)*x", "(1/2)*x"},
	}
	for _, tc := range cases {
		parsed, errs := parser.Parse(tc.in)
		if len(errs) > 0 {
			t.Fatalf("parse error for %q: %v", tc.in, errs[0])
		}
		got := formatExpr(simplifyOutputAST(parsed, "x"))
		if got != tc.want {
			t.Fatalf("formatExpr/simplify(%q) = %q, want %q", tc.in, got, tc.want)
		}
	}
}

func TestOutputAST_Phase8_SpecialFunctionCanonicalNames(t *testing.T) {
	cases := []struct {
		in   string
		want string
	}{
		{"ei(x)", "Ei(x)"},
		{"dilog(x)", "Li_2(x)"},
		{"elliptic_f(arcsin(x),-1)", "EllipticF(arcsin(x), -1)"},
		{"elliptic_e(x,1/2)", "EllipticE(x, 1/2)"},
		{"fresnel_s(x)", "FresnelS(x)"},
		{"fresnelc(x)", "FresnelC(x)"},
		{"incompletegamma(1/2,x)", "GammaInc(1/2, x)"},
		{"lowergamma(1/2,x)", "gamma(1/2, x)"},
		{"digamma(x)", "Digamma(x)"},
		{"psi(x)", "Digamma(x)"},
		{"polygamma(2,x)", "PolyGamma(2, x)"},
		{"trigamma(x)", "PolyGamma(1, x)"},
		{"psi(3,x)", "PolyGamma(3, x)"},
		{"betainc(1/2,2/3,x)", "IncompleteBeta(1/2, 2/3, x)"},
		{"ERFC(x)", "erfc(x)"},
		{"hyp2f1(a,b,c,x)", "Hypergeometric2F1(a, b, c, x)"},
		{"kummeru(a,b,x)", "HypergeometricU(a, b, x)"},
	}

	for _, tc := range cases {
		parsed, errs := parser.Parse(tc.in)
		if len(errs) > 0 {
			t.Fatalf("parse error for %q: %v", tc.in, errs[0])
		}
		got := formatExpr(simplifyOutputAST(parsed, "x"))
		if got != tc.want {
			t.Fatalf("simplifyOutputAST(%q) = %q, want %q", tc.in, got, tc.want)
		}
	}
}

func TestOutputAST_Phase8_OddSpecialFunctionSimplify(t *testing.T) {
	cases := []struct {
		in   string
		want string
	}{
		{"erf(-x)", "-erf(x)"},
		{"si(-x)", "-Si(x)"},
		{"Si(-x)", "-Si(x)"},
		{"fresnel_s(-x)", "-FresnelS(x)"},
		{"FresnelC(-x)", "-FresnelC(x)"},
		{"erfc(-x)", "2 - erfc(x)"},
	}

	for _, tc := range cases {
		parsed, errs := parser.Parse(tc.in)
		if len(errs) > 0 {
			t.Fatalf("parse error for %q: %v", tc.in, errs[0])
		}
		got := formatExpr(simplifyOutputAST(parsed, "x"))
		if got != tc.want {
			t.Fatalf("simplifyOutputAST(%q) = %q, want %q", tc.in, got, tc.want)
		}
	}
}

func TestOutputAST_Phase8_GammaIncSpecialOrderNormalize(t *testing.T) {
	cases := []struct {
		in   string
		want string
	}{
		{"GammaInc(0, x)", "-Ei(-x)"},
		{"-GammaInc(0, x)", "Ei(-x)"},
		{"GammaInc(0, x) + Ei(-x)", "0"},
		{"GammaInc(0, x + 1)", "-Ei(-((x + 1)))"},
	}

	for _, tc := range cases {
		parsed, errs := parser.Parse(tc.in)
		if len(errs) > 0 {
			t.Fatalf("parse error for %q: %v", tc.in, errs[0])
		}
		got := formatExpr(simplifyOutputAST(parsed, "x"))
		if got != tc.want {
			t.Fatalf("simplifyOutputAST(%q) = %q, want %q", tc.in, got, tc.want)
		}
	}
}

func TestOutputAST_Phase8_SlaterCanonicalReductions(t *testing.T) {
	testCases := []struct {
		in         string
		wantTokens []string
	}{
		{in: "Hypergeometric1F1(1/2,3/2,-x^2)", wantTokens: []string{"erf(x)", "/x"}},
		{in: "HypergeometricU(1/2,1/2,x^2)", wantTokens: []string{"exp(x^2)", "erfc(x)"}},
		{in: "Hypergeometric1F1(-2,a+1,x)", wantTokens: []string{"LaguerreL(2, a, x)"}},
		{in: "HypergeometricU(-2,a+1,x)", wantTokens: []string{"LaguerreL(2, a, x)"}},
		{in: "WhittakerW((a-1)/2,a/2,x)", wantTokens: []string{"GammaInc(", "exp(x/2)"}},
	}

	for _, tc := range testCases {
		parsed, errs := parser.Parse(tc.in)
		if len(errs) > 0 {
			t.Fatalf("parse error for %q: %v", tc.in, errs[0])
		}
		got := formatExpr(simplifyOutputAST(parsed, "x"))
		for _, token := range tc.wantTokens {
			if !strings.Contains(got, token) {
				t.Fatalf("simplifyOutputAST(%q) = %q, want token %q", tc.in, got, token)
			}
		}
	}
}

func TestOutputAST_Phase8_DigammaPolyGammaIdentities(t *testing.T) {
	cases := []struct {
		in   string
		want string
	}{
		{"Digamma(x + 1)", "Digamma(x) + 1/x"},
		{"PolyGamma(0, x)", "Digamma(x)"},
		{"PolyGamma(1, x + 1)", "PolyGamma(1, x) - x^(-2)"},
		{"Digamma(1 - x) - Digamma(x)", "pi*cot(pi*x)"},
	}

	for _, tc := range cases {
		parsed, errs := parser.Parse(tc.in)
		if len(errs) > 0 {
			t.Fatalf("parse error for %q: %v", tc.in, errs[0])
		}
		got := formatExpr(simplifyOutputAST(parsed, "x"))
		if got != tc.want {
			t.Fatalf("simplifyOutputAST(%q) = %q, want %q", tc.in, got, tc.want)
		}
	}
}

func TestOutputAST_Phase8_HypergeometricNormalization(t *testing.T) {
	cases := []struct {
		in   string
		want string
	}{
		{"hyp2f1(b,a,c,x)", "Hypergeometric2F1(a, b, c, x)"},
		{"hyp2f1(2,3,3,x)", "(1 - x)^(-2)"},
		{"hypergeometric1f1(1,1,x)", "exp(x)"},
		{"kummerm(a,a,x)", "exp(x)"},
	}

	for _, tc := range cases {
		parsed, errs := parser.Parse(tc.in)
		if len(errs) > 0 {
			t.Fatalf("parse error for %q: %v", tc.in, errs[0])
		}
		got := formatExpr(simplifyOutputAST(parsed, "x"))
		if got != tc.want {
			t.Fatalf("simplifyOutputAST(%q) = %q, want %q", tc.in, got, tc.want)
		}
	}
}

func TestOutputAST_Phase8_HypergeometricElementaryReductionsVerify(t *testing.T) {
	cases := []struct {
		in            string
		wantIntegrand string
	}{
		{in: "hypergeometric1f1(1,1,x)", wantIntegrand: "exp(x)"},
		{in: "hyp2f1(2,3,3,x)", wantIntegrand: "2*(1-x)^(-3)"},
	}

	for _, tc := range cases {
		parsed, errs := parser.Parse(tc.in)
		if len(errs) > 0 {
			t.Fatalf("parse error for %q: %v", tc.in, errs[0])
		}
		normalizedIntegral := formatExpr(simplifyOutputAST(parsed, "x"))
		ver := VerifyByDifferentiation(tc.wantIntegrand, normalizedIntegral, "x")
		if ver == nil || !ver.Valid {
			t.Fatalf("verification failed for normalized %q (from %q): %+v", normalizedIntegral, tc.in, ver)
		}
	}
}
