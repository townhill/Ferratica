package polynomial

import (
	"ferratica/parser"
	"math/big"
	"strings"
	"testing"
)

func buildInBuilder(t *testing.T, builder *FieldBuilder, expr string) *RationalFunc {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse %q error: %v", expr, errs[0])
	}
	res, err := builder.Build(parsed)
	if err != nil {
		t.Fatalf("Build(%q) error: %v", expr, err)
	}
	return res.Simplify()
}

func countExtensionsByType(field *DifferentialField) (logCount, expCount int) {
	for _, ext := range field.Extensions {
		if ext == nil {
			continue
		}
		switch ext.Type {
		case ExtensionLog:
			logCount++
		case ExtensionExp:
			expCount++
		}
	}
	return logCount, expCount
}

func countExtensionsOf(field *DifferentialField, typ ExtensionType) int {
	count := 0
	for _, ext := range field.Extensions {
		if ext != nil && ext.Type == typ {
			count++
		}
	}
	return count
}

func TestFieldBuilder_CanonicalizesDependentExp(t *testing.T) {
	const expr = "exp(x) + exp(log(x) + x)"

	builder := NewFieldBuilder("x")
	_ = buildInBuilder(t, builder, expr)

	logCount, expCount := countExtensionsByType(builder.Field)
	if logCount != 1 || expCount != 1 {
		t.Fatalf("expected 1 log and 1 exp extension, got log=%d exp=%d", logCount, expCount)
	}
}

func TestFieldBuilder_CanonicalizesDependentLog(t *testing.T) {
	const expr = "log(x) + exp(x) + log(x*exp(x))"

	builder := NewFieldBuilder("x")
	_ = buildInBuilder(t, builder, expr)

	logCount, expCount := countExtensionsByType(builder.Field)
	if logCount != 1 || expCount != 1 {
		t.Fatalf("expected 1 log and 1 exp extension, got log=%d exp=%d", logCount, expCount)
	}
}

func TestFieldBuilder_SemanticCache_ExpCommutativity(t *testing.T) {
	const expr = "exp(x+1) + exp(1+x)"

	builder := NewFieldBuilder("x")
	_ = buildInBuilder(t, builder, expr)

	_, expCount := countExtensionsByType(builder.Field)
	if expCount != 1 {
		t.Fatalf("expected 1 exp extension, got exp=%d", expCount)
	}
}

func TestFieldBuilder_CanonicalizesDependentExp_WithConstantShift(t *testing.T) {
	const expr = "exp(x) + exp(1+x) + exp(x+1)"

	builder := NewFieldBuilder("x")
	_ = buildInBuilder(t, builder, expr)

	logCount, expCount := countExtensionsByType(builder.Field)
	if logCount != 0 || expCount != 1 {
		t.Fatalf("expected 0 log and 1 exp extension, got log=%d exp=%d", logCount, expCount)
	}
}

func TestFieldBuilder_CanonicalizesDependentLog_WithNonRationalConstantMultiple(t *testing.T) {
	const expr = "log(exp(1)*x) + log(x*exp(1))"

	builder := NewFieldBuilder("x")
	_ = buildInBuilder(t, builder, expr)

	logCount, expCount := countExtensionsByType(builder.Field)
	if logCount != 1 || expCount != 0 {
		t.Fatalf("expected 1 log and 0 exp extension, got log=%d exp=%d", logCount, expCount)
	}
}

func TestFieldBuilder_RewritesExpLogInverse_NoExtensions(t *testing.T) {
	builder := NewFieldBuilder("x")
	res := buildInBuilder(t, builder, "exp(log(x)) - x")
	if !IsZeroInField(res, builder.Field) {
		t.Fatalf("expected exp(log(x)) - x == 0, got %s", res.String())
	}
	logCount, expCount := countExtensionsByType(builder.Field)
	if logCount != 0 || expCount != 0 {
		t.Fatalf("expected 0 log and 0 exp extension, got log=%d exp=%d", logCount, expCount)
	}
}

func TestFieldBuilder_RewritesLogExpInverse_OnlyExpExtension(t *testing.T) {
	builder := NewFieldBuilder("x")
	res := buildInBuilder(t, builder, "log(exp(x)) - x")
	if !IsZeroInField(res, builder.Field) {
		t.Fatalf("expected log(exp(x)) - x == 0, got %s", res.String())
	}
	logCount, expCount := countExtensionsByType(builder.Field)
	if logCount != 0 || expCount != 1 {
		t.Fatalf("expected 0 log and 1 exp extension, got log=%d exp=%d", logCount, expCount)
	}
}

// The pin used to require TWO log extensions here, i.e. log(x^2) adjoined over log(x) as if it
// were a monomial. That tower is not monomial (log(x^2) - 2*log(x) is a constant, Bronstein
// Cor 9.3.1(i), printed p.284) and it is what left 1/(x*(1-3*log(x)+log(x^3))) Undecided
// (review finding C3, Ferratica-0y53q.1). The branch-unsafe identity is still not
// applied: log(x^2) = 2*log(x) + c with c a locally constant symbol (nonzero for Re x < 0,
// Corless-Jeffrey p.31 Thm 5(a)).
func TestFieldBuilder_CanonicalizesDependentLog_Power(t *testing.T) {
	builder := NewFieldBuilder("x")
	got := buildInBuilder(t, builder, "log(x) + log(x^2)")
	logCount, expCount := countExtensionsByType(builder.Field)
	if logCount != 1 || expCount != 0 {
		t.Fatalf("expected one log monomial and the power as 2*log(x) + c, got log=%d exp=%d", logCount, expCount)
	}
	requireDependentLogConstantRemainder(t, builder, got, "3*log(x)", "(log(x^2) - 2*log(x))")
}

// requireDependentLogConstantRemainder checks got = Build(generatorsExpr) + c for exactly one
// locally constant symbol c displayed as display.
func requireDependentLogConstantRemainder(t *testing.T, builder *FieldBuilder, got *RationalFunc, generatorsExpr, display string) {
	t.Helper()
	base := buildInBuilder(t, builder, generatorsExpr)
	rest := got.Sub(base).Simplify()
	vars := append(collectPolyVariables(rest.Num), collectPolyVariables(rest.Den)...)
	if len(vars) != 1 || !rest.Den.IsOne() || !builder.Field.DerivOp.ConstantVars[vars[0]] {
		t.Fatalf("expected %s + c with one locally constant symbol c, remainder is %s", generatorsExpr, rest.String())
	}
	if !rest.Sub(NewRationalFunc(NewPolyVar(vars[0]), polyOne)).Simplify().IsZero() {
		t.Fatalf("expected remainder to be exactly c, got %s", rest.String())
	}
	if d := builder.Field.DerivOp.DerivRationalFunc(rest); d == nil || !d.IsZero() {
		t.Fatalf("expected D(c)=0, got %v", d)
	}
	if shown := builder.FormatWithSubstitution(vars[0]); shown != display {
		t.Fatalf("constant displays as %q, want %q", shown, display)
	}
}

func TestFieldBuilder_RewritesLogConstantMultiple_UsesConstantSymbol(t *testing.T) {
	builder := NewFieldBuilder("x")
	got := buildInBuilder(t, builder, "log(x) + log(exp(1)*x)")
	want := buildInBuilder(t, builder, "2*log(x)")

	diff := got.Sub(want).Simplify()
	if !IsConstantInField(diff, builder.Field) {
		t.Fatalf("expected difference to be constant, got %s", diff.String())
	}
	dDiff := builder.Field.DerivOp.DerivRationalFunc(diff).Simplify()
	if !IsZeroInField(dDiff, builder.Field) {
		t.Fatalf("expected D(diff)=0, got %s", dDiff.String())
	}

	logCount, expCount := countExtensionsByType(builder.Field)
	if logCount != 1 || expCount != 0 {
		t.Fatalf("expected 1 log and 0 exp extension, got log=%d exp=%d", logCount, expCount)
	}
}

func TestFieldBuilder_CanonicalizesDependentExp_MultipleAndShift(t *testing.T) {
	builder := NewFieldBuilder("x")
	_ = buildInBuilder(t, builder, "exp(x) + exp(2*x+1) + exp(x+1)")
	logCount, expCount := countExtensionsByType(builder.Field)
	if logCount != 0 || expCount != 1 {
		t.Fatalf("expected 0 log and 1 exp extension, got log=%d exp=%d", logCount, expCount)
	}
}

func TestFieldBuilder_CanonicalizesDependentLog_CommutativeArg(t *testing.T) {
	builder := NewFieldBuilder("x")
	_ = buildInBuilder(t, builder, "log(x) + exp(x) + log(exp(x)*x) + log(x*exp(x))")
	logCount, expCount := countExtensionsByType(builder.Field)
	if logCount != 1 || expCount != 1 {
		t.Fatalf("expected branch-safe positive-real product rewrite to canonicalize (1 log, 1 exp), got log=%d exp=%d", logCount, expCount)
	}
}

func TestFieldBuilder_RewriteBeforeExprMapLookup_ExpIgnoresStaleSyntacticKey(t *testing.T) {
	builder := NewFieldBuilder("x")
	_ = buildInBuilder(t, builder, "exp(x)")

	// Simulate stale syntactic cache data: this key must not bypass canonicalization.
	const stale = "stale_exp"
	builder.ExprMap["exp(1+x)"] = stale

	got := buildInBuilder(t, builder, "exp(1+x)")
	if strings.Contains(got.String(), stale) {
		t.Fatalf("expected stale expr-map key to be ignored, got %s", got.String())
	}

	_, expCount := countExtensionsByType(builder.Field)
	if expCount != 1 {
		t.Fatalf("expected 1 exp extension after rewrite, got exp=%d", expCount)
	}
}

func TestFieldBuilder_RewriteBeforeExprMapLookup_LogIgnoresStaleSyntacticKey(t *testing.T) {
	builder := NewFieldBuilder("x")
	_ = buildInBuilder(t, builder, "log(x) + exp(x)")

	// Simulate stale syntactic cache data: this key must not bypass canonicalization.
	const stale = "stale_log"
	builder.ExprMap["log(x*exp(x))"] = stale

	got := buildInBuilder(t, builder, "log(x*exp(x))")
	if strings.Contains(got.String(), stale) {
		t.Fatalf("expected stale expr-map key to be ignored, got %s", got.String())
	}

	logCount, expCount := countExtensionsByType(builder.Field)
	if logCount != 1 || expCount != 1 {
		t.Fatalf("expected stale expr-map key to be ignored while branch-safe product rewrite still canonicalizes, got log=%d exp=%d", logCount, expCount)
	}
}

// Log(1/z) = -Log(z) fails on the negative real axis, so the reciprocal identity is not applied
// outright; but log(1/x) is not a new monomial either (Ferratica-0y53q.1, see
// TestFieldBuilder_CanonicalizesDependentLog_Power): it is -log(x) + c with c locally constant.
func TestFieldBuilder_PrincipalLogRejectsReciprocalIdentityAtBranchCut(t *testing.T) {
	builder := NewFieldBuilder("x")
	got := buildInBuilder(t, builder, "log(x) + log(1/x)")
	logCount, expCount := countExtensionsByType(builder.Field)
	if logCount != 1 || expCount != 0 {
		t.Fatalf("expected one log monomial and log(1/x) = -log(x) + c, got log=%d exp=%d", logCount, expCount)
	}
	requireDependentLogConstantRemainder(t, builder, got, "0", "(log(1 / x) + log(x))")
}

func TestFieldBuilder_LogRewrite_RationalCoefficient_NoAdditiveConstant(t *testing.T) {
	builder := NewFieldBuilder("x")
	got := buildInBuilder(t, builder, "log(x) + log(sqrt(x))")
	want := buildInBuilder(t, builder, "3/2*log(x)")

	diff := got.Sub(want).Simplify()
	if !IsConstantInField(diff, builder.Field) {
		t.Fatalf("expected difference to be constant, got %s", diff.String())
	}
	dDiff := builder.Field.DerivOp.DerivRationalFunc(diff).Simplify()
	if !IsZeroInField(dDiff, builder.Field) {
		t.Fatalf("expected D(diff)=0, got %s", dDiff.String())
	}

	logCount, expCount := countExtensionsByType(builder.Field)
	if logCount != 1 || expCount != 0 {
		t.Fatalf("expected 1 log and 0 exp extension, got log=%d exp=%d", logCount, expCount)
	}

	for name := range builder.Field.DerivOp.ConstantVars {
		if strings.HasPrefix(name, "C") {
			t.Fatalf("unexpected additive constant variable created: %s", name)
		}
	}
}

func TestFieldBuilder_ExpRewrite_IntegerMultipleExistingOperand_NonBaseVar(t *testing.T) {
	builder := NewFieldBuilder("x")
	_ = buildInBuilder(t, builder, "exp((x+1)^2) + exp(2*(x+1)^2+3)")

	logCount, expCount := countExtensionsByType(builder.Field)
	if logCount != 0 || expCount != 1 {
		t.Fatalf("expected 0 log and 1 exp extension, got log=%d exp=%d", logCount, expCount)
	}
}

func TestFieldBuilder_ExpLogRationalPower_AddsAlgebraicWhenNotRepresentable(t *testing.T) {
	builder := NewFieldBuilder("x")
	_ = buildInBuilder(t, builder, "exp(log(x)/2)")

	logCount, expCount := countExtensionsByType(builder.Field)
	if logCount != 0 || expCount != 0 {
		t.Fatalf("expected 0 log and 0 exp extensions, got log=%d exp=%d", logCount, expCount)
	}
	algCount := countExtensionsOf(builder.Field, ExtensionAlgebraic)
	if algCount != 1 {
		t.Fatalf("expected 1 algebraic extension, got %d", algCount)
	}
}

func TestFieldBuilder_ExpLogRationalPower_ReusesRepresentableRoot(t *testing.T) {
	builder := NewFieldBuilder("x")
	got := buildInBuilder(t, builder, "sqrt(x) + exp(log(x)/2)")
	want := buildInBuilder(t, builder, "2*sqrt(x)")
	if !IsZeroInField(got.Sub(want).Simplify(), builder.Field) {
		t.Fatalf("expected sqrt(x)+exp(log(x)/2) = 2*sqrt(x), got %s", got.String())
	}

	expCount := countExtensionsOf(builder.Field, ExtensionExp)
	if expCount != 0 {
		t.Fatalf("expected 0 exp extensions, got %d", expCount)
	}
	algCount := countExtensionsOf(builder.Field, ExtensionAlgebraic)
	if algCount != 1 {
		t.Fatalf("expected 1 algebraic extension, got %d", algCount)
	}
}

func TestFieldBuilder_RationalPower_PerfectOddPowerStaysInField(t *testing.T) {
	builder := NewFieldBuilder("x")
	got := buildInBuilder(t, builder, "(x^3/(x+1)^3)^(1/3)")
	want := buildInBuilder(t, builder, "x/(x+1)")
	if !IsZeroInField(got.Sub(want).Simplify(), builder.Field) {
		t.Fatalf("expected exact in-field cube-root reuse, got %s want %s", got.String(), want.String())
	}

	if algCount := countExtensionsOf(builder.Field, ExtensionAlgebraic); algCount != 0 {
		t.Fatalf("expected 0 algebraic extensions, got %d", algCount)
	}
}

func TestFieldBuilder_RationalPower_PerfectPolynomialPowerStaysInField(t *testing.T) {
	builder := NewFieldBuilder("x")
	got := buildInBuilder(t, builder, "((x+1)^6)^(1/3)")
	want := buildInBuilder(t, builder, "(x+1)^2")
	if !IsZeroInField(got.Sub(want).Simplify(), builder.Field) {
		t.Fatalf("expected exact polynomial cube-root reuse, got %s want %s", got.String(), want.String())
	}

	if algCount := countExtensionsOf(builder.Field, ExtensionAlgebraic); algCount != 0 {
		t.Fatalf("expected 0 algebraic extensions, got %d", algCount)
	}
}

func TestFieldBuilder_RationalPower_PerfectSquareViaPowSyntaxStaysInField(t *testing.T) {
	builder := NewFieldBuilder("x")
	got := buildInBuilder(t, builder, "((x^2-1)^2)^(1/2)")
	want := buildInBuilder(t, builder, "x^2-1")
	if !IsZeroInField(got.Sub(want).Simplify(), builder.Field) {
		t.Fatalf("expected exact polynomial square-root reuse, got %s want %s", got.String(), want.String())
	}

	if algCount := countExtensionsOf(builder.Field, ExtensionAlgebraic); algCount != 0 {
		t.Fatalf("expected 0 algebraic extensions, got %d", algCount)
	}
}

func TestFieldBuilder_GuardedFallback_IntegratesInFieldAndVerifiesDerivative(t *testing.T) {
	builder := NewFieldBuilder("x")
	target := buildInBuilder(t, builder, "2*x")

	got, ok, err := builder.tryGuardedIntegrateInField(target)
	if err != nil {
		t.Fatalf("fallback returned error: %v", err)
	}
	if !ok || got == nil {
		t.Fatalf("expected guarded fallback to succeed")
	}
	if !builder.rationalFuncInCurrentField(got) {
		t.Fatalf("expected fallback antiderivative in current field, got %s", got.String())
	}

	dGot := builder.Field.DerivOp.DerivRationalFunc(got).Simplify()
	if !IsZeroInField(dGot.Sub(target).Simplify(), builder.Field) {
		t.Fatalf("expected exact derivative verification, got D(v)=%s target=%s", dGot.String(), target.String())
	}
}

func TestFieldBuilder_GuardedFallback_RejectsNonRationalIntegrals(t *testing.T) {
	builder := NewFieldBuilder("x")
	u := NewRationalFunc(NewPolyVar("u"), polyOne)
	x := NewRationalFunc(NewPolyVar("x"), polyOne)

	// D(u)/u = 1/x, so log(u) would require log(x), not a rational in-field antiderivative.
	builder.Field.DerivOp.VarDeriv["u"] = u.Div(x)

	got, ok, err := builder.tryRewriteLogWithStructure(u)
	if err != nil {
		t.Fatalf("unexpected rewrite error: %v", err)
	}
	if ok || got != nil {
		t.Fatalf("expected guarded fallback rejection, got ok=%v value=%v", ok, got)
	}
}

func TestFieldBuilder_GuardedFallback_UsedWhenStructureInconclusive(t *testing.T) {
	builder := NewFieldBuilder("x")
	u := NewRationalFunc(NewPolyVar("u"), polyOne)
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	two := NewRationalConst(big.NewRat(2, 1))

	// No structure basis terms; solve is inconclusive.
	// D(u)/u = 2*x has in-field antiderivative x^2.
	builder.Field.DerivOp.VarDeriv["u"] = two.Mul(x).Mul(u)

	got, ok, err := builder.tryRewriteLogWithStructure(u)
	if err != nil {
		t.Fatalf("unexpected rewrite error: %v", err)
	}
	if !ok || got == nil {
		t.Fatalf("expected guarded fallback rewrite to succeed")
	}

	dGot := builder.Field.DerivOp.DerivRationalFunc(got).Simplify()
	target := two.Mul(x)
	if !IsZeroInField(dGot.Sub(target).Simplify(), builder.Field) {
		t.Fatalf("expected D(rewrite)=2*x, got %s", dGot.String())
	}

	logCount, expCount := countExtensionsByType(builder.Field)
	if logCount != 0 || expCount != 0 {
		t.Fatalf("expected no new log/exp extensions, got log=%d exp=%d", logCount, expCount)
	}
}

func TestFieldBuilder_SemanticEquivalentArguments_MixedCommutativity_NoExtraExtensions(t *testing.T) {
	builder := NewFieldBuilder("x")
	_ = buildInBuilder(t, builder, "log(x) + exp(x) + log(exp(x)*x) + log(x*exp(x)) + exp(1+x) + exp(x+1)")

	logCount, expCount := countExtensionsByType(builder.Field)
	if logCount != 1 || expCount != 1 {
		t.Fatalf("expected canonicalized mixed tower with 1 log and 1 exp extension, got log=%d exp=%d", logCount, expCount)
	}
}

func TestFieldBuilder_LogAliasUsesSemanticCache(t *testing.T) {
	builder := NewFieldBuilder("x")
	_ = buildInBuilder(t, builder, "log(x) + ln(x)")

	logCount, expCount := countExtensionsByType(builder.Field)
	if logCount != 1 || expCount != 0 {
		t.Fatalf("expected log/ln aliases to share one log extension, got log=%d exp=%d", logCount, expCount)
	}
}

func TestFieldBuilder_SqrtAndHalfPowerShareSemanticRoot(t *testing.T) {
	for _, expr := range []string{
		"sqrt(x) + x^(1/2)",
		"x^(1/2) + sqrt(x)",
	} {
		builder := NewFieldBuilder("x")
		_ = buildInBuilder(t, builder, expr)

		if algCount := countExtensionsOf(builder.Field, ExtensionAlgebraic); algCount != 1 {
			t.Fatalf("%s: expected sqrt and half-power to share one algebraic extension, got %d", expr, algCount)
		}
	}
}

func TestFieldBuilder_TangentSemanticCache_CommutativeArgument(t *testing.T) {
	builder := NewFieldBuilder("x")
	_ = buildInBuilder(t, builder, "tan(x+1) + tan(1+x)")

	if tanCount := countExtensionsOf(builder.Field, ExtensionTan); tanCount != 1 {
		t.Fatalf("expected semantically equal tangent arguments to share one extension, got %d", tanCount)
	}
}

func TestFieldBuilder_TokenSafety_SubstringVariableNames(t *testing.T) {
	builder := NewFieldBuilder("x")
	_ = buildInBuilder(t, builder, "exp(x)")
	const stale = "stale_exp_token"
	builder.ExprMap["exp(x)"] = stale

	got := buildInBuilder(t, builder, "exp(x1)")
	if strings.Contains(got.String(), stale) {
		t.Fatalf("expected exact-key matching with no substring-token collision, got %s", got.String())
	}
}

func TestFieldBuilder_DependencyRejection_DoesNotAddExtension(t *testing.T) {
	builder := NewFieldBuilder("x")
	_ = buildInBuilder(t, builder, "exp(x)")
	beforeExp := countExtensionsOf(builder.Field, ExtensionExp)

	if err := builder.Field.AddExpExtension(buildInBuilder(t, builder, "2*x"), "t_dep"); err == nil {
		t.Fatalf("expected AddExpExtension to reject dependent exp(2*x)")
	}

	afterExp := countExtensionsOf(builder.Field, ExtensionExp)
	if beforeExp != afterExp {
		t.Fatalf("expected no new exp extension after dependency rejection, before=%d after=%d", beforeExp, afterExp)
	}
}

func TestFieldBuilder_CanonicalizesAlgebraicallyDependentPowerTowers(t *testing.T) {
	builder := NewFieldBuilderWithParams("x", []string{"a"})
	_ = buildInBuilder(t, builder, "x^(3*a)*sin(x^(2*a))")

	logCount, expCount := countExtensionsByType(builder.Field)
	if logCount != 1 || expCount != 1 {
		t.Fatalf("expected shared log(x) and exp(a*log(x)) generators, got log=%d exp=%d", logCount, expCount)
	}
}

func TestFieldBuilder_CanonicalizesRationallyScaledPowerTowers(t *testing.T) {
	builder := NewFieldBuilderWithParams("x", []string{"a"})
	_ = buildInBuilder(t, builder, "x^(a/2) + x^(3*a/2)")

	logCount, expCount := countExtensionsByType(builder.Field)
	if logCount != 1 || expCount != 1 {
		t.Fatalf("expected shared log(x) and exp((a*log(x))/2) generators, got log=%d exp=%d", logCount, expCount)
	}
}

func TestFieldBuilder_ImaginaryUnitComplexLiteralBuildsAlgebraicConstant(t *testing.T) {
	builder := NewFieldBuilderWithParams("x", []string{"a", "eps"})
	_ = buildInBuilder(t, builder, "(-1+i*eps*sinh(x))/(i*a-x+i*eps*cosh(x))")

	if !builder.Field.HasAlgebraicConstants() {
		t.Fatalf("expected i to be represented in the algebraic constant field")
	}
	if algCount := countExtensionsOf(builder.Field, ExtensionAlgebraic); algCount != 0 {
		t.Fatalf("expected i in Const(Q(i)), not as a function-field algebraic tower extension; got %d algebraic tower extensions", algCount)
	}

	got := buildInBuilder(t, builder, "i^2 + 1")
	if !IsZeroInField(got, builder.Field) {
		t.Fatalf("expected i^2+1 to reduce to zero in the integration field, got %s", got.String())
	}
}

func TestFieldBuilder_ParametricRadicalRetainsRelativeConstantRelation(t *testing.T) {
	builder := NewFieldBuilderWithParams("x", []string{"a"})
	builder.SetPromoteParametricRadicalsToConstantField(true)
	got := buildInBuilder(t, builder, "sqrt(1+a^2)*x + sqrt((x-a)*(1+x^2))")

	if builder.Field.ConstField == nil || len(builder.Field.ConstField.AlgebraicConstants) != 1 {
		t.Fatalf("expected one relative algebraic constant, got %#v", builder.Field.ConstField)
	}
	if count := countExtensionsOf(builder.Field, ExtensionAlgebraic); count != 1 {
		t.Fatalf("expected only the x-dependent radical in the function tower, got %d", count)
	}
	constant := builder.Field.ConstField.AlgebraicConstants[0]
	if constant == nil || constant.Rep == nil || constant.Rep.Var == "" {
		t.Fatalf("relative algebraic constant has no generator: %#v", constant)
	}
	relation := buildInBuilder(t, builder, constant.Rep.Var+"^2-(1+a^2)")
	if !IsZeroInField(relation, builder.Field) {
		t.Fatalf("expected %s^2-(1+a^2) to vanish in the relative constant field, got %s", constant.Rep.Var, relation)
	}

	cloned := cloneDifferentialField(builder.Field)
	if !cloned.UseCanonicalConstantArithmetic() || !IsZeroInField(relation, cloned) {
		t.Fatalf("cloned integration field lost relative constant arithmetic")
	}
	formatted := builder.FormatWithSubstitution(got.String())
	if !strings.Contains(formatted, "sqrt(1 + a^2)") && !strings.Contains(formatted, "sqrt(a^2 + 1)") {
		t.Fatalf("relative constant did not back-substitute to its radical: %s", formatted)
	}
}

func TestFieldBuilder_ParametricRadicalTowerRetainsEveryRelativeRelation(t *testing.T) {
	builder := NewFieldBuilderWithParams("x", []string{"a", "b"})
	builder.SetPromoteParametricRadicalsToConstantField(true)
	_ = buildInBuilder(t, builder, "sqrt(1+sqrt(1+a^2)) + x*sqrt(1+b^2)")

	if builder.Field.ConstField == nil || len(builder.Field.ConstField.AlgebraicConstants) != 3 {
		t.Fatalf("expected a three-step relative constant tower, got %#v", builder.Field.ConstField)
	}
	if count := countExtensionsOf(builder.Field, ExtensionAlgebraic); count != 0 {
		t.Fatalf("parameter-only radical tower leaked into the function field: %d extensions", count)
	}
	for i, constant := range builder.Field.ConstField.AlgebraicConstants {
		if constant == nil || constant.MinimalPoly == nil {
			t.Fatalf("relative constant %d has no defining polynomial", i)
		}
		relation := NewRationalFunc(constant.MinimalPoly, polyOne)
		if !IsZeroInField(relation, builder.Field) {
			t.Fatalf("relative constant %d lost its defining relation: %s", i, constant.MinimalPoly)
		}
	}
}

func TestFinalizeOutput_NormalizesRubiDifferenceNoise(t *testing.T) {
	for _, raw := range []string{
		"sin(2*(x)) + x^1 + ((1+x)^(1/2))^3",
		"(1/2)*x + (sin(2*(x)))/4",
	} {
		got := FinalizeOutput(raw, OutputFinalizeOptions{
			Variable:                  "x",
			PreserveAdditiveConstants: true,
		})

		if strings.Contains(got, "2*(x)") {
			t.Fatalf("expected redundant function-argument parentheses to be removed from %q, got %s", raw, got)
		}
		if strings.Contains(got, "x^1") {
			t.Fatalf("expected x^1 to be canonicalized from %q, got %s", raw, got)
		}
		if strings.Contains(got, "^(1/2))^3") {
			t.Fatalf("expected nested rational powers to be combined from %q, got %s", raw, got)
		}
	}
}

func TestIntegrateString_NormalizesTrigSquareOutput(t *testing.T) {
	got, err := IntegrateString("cos(x)^2", "x")
	if err != nil {
		t.Fatalf("IntegrateString(cos(x)^2) failed: %v", err)
	}
	if strings.Contains(got, "2*(x)") {
		t.Fatalf("expected redundant function-argument parentheses to be removed, got %s", got)
	}
}
