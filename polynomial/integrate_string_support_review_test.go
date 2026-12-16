package polynomial

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

func TestTryIntegrateInvXSqrtPosQuadratic_ScalesBySqrtC(t *testing.T) {
	expr, errs := parser.Parse("1/(x*sqrt(x^2-4))")
	if len(errs) > 0 {
		t.Fatalf("parse failed: %v", errs)
	}

	result, ok := tryIntegrateInvXSqrtPosQuadratic(expr, "x")
	if !ok {
		t.Fatalf("expected helper to match pattern")
	}

	if !strings.Contains(result, "/sqrt(x^2 - 4)") || !strings.Contains(result, "arctan(") {
		t.Fatalf("expected arctan argument to include sqrt(x^2-c) denominator, got %q", result)
	}
	if !strings.Contains(result, "sqrt(4)/") && !strings.Contains(result, "2/") {
		t.Fatalf("expected arctan argument numerator to include sqrt(c), got %q", result)
	}

	verification := VerifyByDifferentiation("1/(x*sqrt(x^2-4))", result, "x")
	if !verification.Valid {
		t.Fatalf("verification failed: %s (result=%s)", verification.Details, result)
	}
}

func TestCoefficientContainsTranscendental_VariableTokenAware(t *testing.T) {
	makeCoeff := func(sym string) *PolyOverField {
		return NewPolyOverFieldMonomial("z", NewRationalFunc(NewPolyVar(sym), polyOne), 1)
	}
	if !coefficientContainsTranscendental(makeCoeff("tan(x)"), "x") {
		t.Fatalf("expected tan(x) coefficient to depend on x")
	}
	if !coefficientContainsTranscendental(makeCoeff("log(x)"), "x") {
		t.Fatalf("expected log(x) coefficient to depend on x")
	}
	if coefficientContainsTranscendental(makeCoeff("tan(x0)"), "x") {
		t.Fatalf("x0 should not be treated as variable x dependence")
	}
	if coefficientContainsTranscendental(makeCoeff("exp(alpha_x)"), "x") {
		t.Fatalf("alpha_x should not be treated as variable x dependence")
	}
	if !coefficientContainsTranscendental(makeCoeff("t1"), "x") {
		t.Fatalf("internal extension variable t1 should be treated as x-dependent")
	}
	if !coefficientContainsTranscendental(makeCoeff("y1"), "x") {
		t.Fatalf("internal extension variable y1 should be treated as x-dependent")
	}
}

func TestFormatLogPartSimple_DoesNotRewriteUnsafeArcsin(t *testing.T) {
	coeffPoly := NewPolyOverFieldMonomial("z", rationalOne, 2).Add(NewPolyOverFieldConst(rationalOne))
	argRF := NewRationalFunc(NewPolyVar("sqrt(1-x^2)"), polyOne)
	argPoly := NewPolyOverFieldConst(argRF)

	got := formatLogPartSimple(LogPart{
		CoeffPoly: coeffPoly,
		ArgPoly:   argPoly,
	}, "x")

	if strings.Contains(got, "arcsin(") {
		t.Fatalf("unsafe arcsin rewrite should not occur, got %q", got)
	}
	if !strings.Contains(got, "Σ_{") {
		t.Fatalf("expected symbolic root-sum fallback, got %q", got)
	}
}

func TestChooseFreshAuxVar_AvoidsCapture(t *testing.T) {
	expr, errs := parser.Parse("u + u1 + sqrt(x)*x^(1/3)")
	if len(errs) > 0 {
		t.Fatalf("parse failed: %v", errs)
	}

	got := chooseFreshAuxVar(expr, "u")
	if got != "u2" {
		t.Fatalf("expected fresh variable u2, got %q", got)
	}
}

func TestFormatLogPartSimple_NoPanicWhenArgHasNoZFreePart(t *testing.T) {
	coeffPoly := NewPolyOverFieldMonomial("z", rationalOne, 2).Add(NewPolyOverFieldConst(rationalOne))
	argPoly := NewPolyOverFieldMonomial("x", NewRationalFunc(NewPolyVar("z"), polyOne), 1)

	defer func() {
		if r := recover(); r != nil {
			t.Fatalf("formatLogPartSimple panicked for arg=x*z: %v", r)
		}
	}()

	got := formatLogPartSimple(LogPart{CoeffPoly: coeffPoly, ArgPoly: argPoly}, "x")
	if got == "" {
		t.Fatalf("expected non-empty symbolic fallback")
	}
}

func TestExtractZLinearParts_RejectsNonlinearZ(t *testing.T) {
	z := NewPolyVar("z")
	argRF := NewRationalFunc(z.Mul(z).Add(z).Add(polyOne), polyOne)
	argPoly := NewPolyOverFieldConst(argRF)

	P, Q := extractZLinearParts(argPoly)
	if P != nil || Q != nil {
		t.Fatalf("expected nonlinear z argument to be rejected, got P=%v Q=%v", P, Q)
	}
}

func TestFormatLogPartSimple_ReducesZ2WithQuadraticResidue(t *testing.T) {
	coeffPoly := NewPolyOverFieldMonomial("z", NewRationalConst(big.NewRat(-8, 1)), 2).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-1, 1))))

	z := NewPolyVar("z")
	xCoeff := NewRationalFunc(z.Mul(NewPolyConst(big.NewRat(4, 1))), polyOne) // 4*z
	constRF := NewRationalFunc(
		z.Mul(z).Mul(NewPolyConst(big.NewRat(16, 1))).Add(NewPolyConst(big.NewRat(1, 1))), // 16*z^2 + 1
		polyOne,
	)
	argPoly := NewPolyOverFieldMonomial("x", rationalOne, 2).
		Add(NewPolyOverFieldMonomial("x", xCoeff, 1)).
		Add(NewPolyOverFieldConst(constRF))

	got := formatLogPartSimple(LogPart{CoeffPoly: coeffPoly, ArgPoly: argPoly}, "x")
	if !strings.Contains(got, "arctan(") {
		t.Fatalf("expected Rioboo arctan conversion, got %q", got)
	}
}

func TestFormatArgPoly_SubstitutesUnsimplifiedConstantRoot(t *testing.T) {
	argPoly := NewPolyOverFieldMonomial("x", rationalOne, 1).
		Add(NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("z"), polyOne)))

	rootValue := NewRationalFunc(NewPolyVar("a"), NewPolyVar("a"))
	got := formatArgPoly(argPoly, rootValue)
	if got != "x + 1" {
		t.Fatalf("expected z-free substituted argument, got %q", got)
	}
}

func TestExtractZLinearPartsWithZ2_ReducesHigherPowers(t *testing.T) {
	z := NewPolyVar("z")
	argRF := NewRationalFunc(
		z.Mul(z).Mul(z).Add( // z^3
			z.Mul(z).Mul(NewPolyConst(big.NewRat(2, 1))), // +2 z^2
		).Add(NewPolyConst(big.NewRat(5, 1))), // +5
		polyOne,
	)
	argPoly := NewPolyOverFieldConst(argRF)
	z2Const := NewRationalConst(big.NewRat(3, 1)) // z^2 = 3

	P, Q := extractZLinearPartsWithZ2(argPoly, z2Const)
	if P == nil || Q == nil {
		t.Fatalf("expected successful reduction, got P=%v Q=%v", P, Q)
	}

	if got := P.String(); got != "3" {
		t.Fatalf("expected linear coefficient P=3, got %q", got)
	}
	if got := Q.String(); got != "11" {
		t.Fatalf("expected constant term Q=11, got %q", got)
	}
}

func TestExtractZLinearPartsWithZ2_PreservesRationalDenominator(t *testing.T) {
	z := NewPolyVar("z")
	x := NewPolyVar("x")
	argRF := NewRationalFunc(
		z.Add(NewPolyConst(big.NewRat(3, 1))), // z + 3
		x.Mul(x),                              // x^2
	)
	argPoly := NewPolyOverFieldConst(argRF)

	P, Q := extractZLinearPartsWithZ2(argPoly, nil)
	if P == nil || Q == nil {
		t.Fatalf("expected successful split, got P=%v Q=%v", P, Q)
	}
	if got := P.String(); got != "1 / x^2" {
		t.Fatalf("expected P=1/x^2, got %q", got)
	}
	if got := Q.String(); got != "3 / x^2" {
		t.Fatalf("expected Q=3/x^2, got %q", got)
	}
}

func TestIntegrateString_ArctanSqrt1MinusX2_DoesNotPanic(t *testing.T) {
	defer func() {
		if r := recover(); r != nil {
			t.Fatalf("integration panicked: %v", r)
		}
	}()

	out, err := IntegrateString("arctan(sqrt(1-x^2))", "x", nil)
	if err != nil {
		t.Fatalf("unexpected integration error: %v", err)
	}
	if out == "" {
		t.Fatalf("expected non-empty result")
	}
	if !strings.Contains(out, "arctan(") {
		t.Fatalf("expected arctan-based closed form, got %q", out)
	}
}

func TestIntegrateLCMRadicalBaseVar_MixedIndices(t *testing.T) {
	tests := []struct {
		name string
		expr string
	}{
		{"HalfThirdSum", "1/(sqrt(x)+x^(1/3))"},
		{"HalfThirdDifference", "1/(sqrt(x)-x^(1/3))"},
		{"HalfThirdScaled", "1/(sqrt(x)+2*x^(1/3))"},
		{"QuarterThirdHalfWeighted", "x/(1+x^(1/2)+x^(1/3)+x^(1/4))"},
		{"QuarterThirdHalfWeightedWithX6", "x/(1+x^(1/2)+x^(1/3)+x^(1/4)+x^6)"},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			out, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("unexpected integration error: %v", err)
			}
			if out == "" || IsNoElementaryAnswerOutput(out) {
				t.Fatalf("expected elementary closed form, got %q", out)
			}
			ver := VerifyByDifferentiation(tc.expr, out, "x")
			if tc.name == "QuarterThirdHalfWeighted" || tc.name == "QuarterThirdHalfWeightedWithX6" {
				if !strings.Contains(out, "Σ_{") {
					t.Fatalf("expected symbolic root-sum back-substitution for %q, got %q", tc.expr, out)
				}
				if ver != nil && ver.IsSkipped() {
					return
				}
			}
			if !ver.Valid {
				t.Fatalf("verification failed: %s (result=%q)", ver.Details, out)
			}
		})
	}
}

func TestIntegrateLCMRadicalBaseVar_TraceCompletesOnRootSumBackSubstitution(t *testing.T) {
	tracer := &captureTracer{}
	out, err := IntegrateString("x/(1+x^(1/2)+x^(1/3)+x^(1/4))", "x", tracer)
	if err != nil {
		t.Fatalf("unexpected integration error: %v", err)
	}
	if !strings.Contains(out, "Σ_{") {
		t.Fatalf("expected symbolic root-sum back-substitution, got %q", out)
	}
	if !tracer.hasSection("Structured Pre-Exact Candidate") {
		t.Fatalf("expected pre-exact trace section for LCM-radical substitution")
	}
	if !tracer.hasStepPrefix("Method") {
		t.Fatalf("expected traced method description for LCM-radical substitution")
	}
}

func TestIntegrateLCMRadicalBaseVar_HighDegreeSquarefreeSymbolicSum(t *testing.T) {
	tracer := &captureTracer{}
	out, err := IntegrateString("x/(1+x^(1/2)+x^(1/3)+x^(1/4)+x^6)", "x", tracer)
	if err != nil {
		t.Fatalf("unexpected integration error: %v", err)
	}
	if !strings.Contains(out, "Σ_{") {
		t.Fatalf("expected symbolic root-sum back-substitution, got %q", out)
	}
	if !strings.Contains(out, "x^(1/12)") {
		t.Fatalf("expected LCM back-substitution to use x^(1/12), got %q", out)
	}
	if !tracer.hasSection("Structured Pre-Exact Candidate") {
		t.Fatalf("expected pre-exact trace section for high-degree LCM-radical substitution")
	}
}

func TestFormatIntegrationResult_CubicRationalAvoidsSymbolicZSum(t *testing.T) {
	parsed, errs := parser.Parse("1/(x^3+x+2)")
	if len(errs) > 0 {
		t.Fatalf("parse failed: %v", errs)
	}

	builder := NewFieldBuilder("x")
	fNum, fDen, err := builder.BuildFraction(parsed)
	if err != nil {
		t.Fatalf("build failed: %v", err)
	}

	result, err := Integrate(fNum, fDen, builder.Field)
	if err != nil {
		t.Fatalf("integrate failed: %v", err)
	}
	if result == nil || !result.IsElementary {
		t.Fatalf("expected elementary result, got %#v", result)
	}

	formatted := FormatIntegrationResult(result, "x")
	if strings.Contains(formatted, "Σ_{z:") || strings.Contains(formatted, "Σ_{z") {
		t.Fatalf("expected explicit real logs/arctan instead of symbolic z-sum, got %q", formatted)
	}
}

func TestSplitByRationalRoot_CubicResiduePoly(t *testing.T) {
	z := NewPolyOverFieldVar("z")
	p := z.Mul(z).Mul(z).Mul(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-112, 1)))).
		Add(z.Mul(NewPolyOverFieldConst(NewRationalConst(big.NewRat(3, 1))))).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1))))

	root, rok := findRationalRootPolyOverField(p)
	if !rok || root == nil {
		t.Fatalf("expected a rational root for %s", p.String())
	}
	if root.Cmp(big.NewRat(1, 4)) != 0 {
		t.Fatalf("expected root 1/4, got %s", root.RatString())
	}
	pc := canonicalDisplayFactor(p)
	linear := NewPolyOverFieldMonomial(pc.Var, rationalOne, 1).Add(
		NewPolyOverFieldConst(NewRationalConst(new(big.Rat).Neg(root))),
	)
	q, r, err := PolyDivide(pc, linear)
	if err != nil {
		t.Fatalf("manual divide failed: %v", err)
	}
	if r == nil || !r.IsZero() {
		t.Fatalf("expected zero remainder; r=%v", r)
	}
	if q == nil || q.Degree() <= 0 {
		t.Fatalf("unexpected quotient: %v", q)
	}

	factors, ok := splitByRationalRoot(p)
	if !ok {
		t.Fatalf("expected rational-root split for %s", p.String())
	}
	if len(factors) != 2 {
		t.Fatalf("expected 2 factors, got %d", len(factors))
	}
}

func TestExtractRationalLiteralExponent_RejectsOverflow(t *testing.T) {
	tooLarge := new(big.Int).Add(big.NewInt(0).SetUint64(^uint64(0)>>1), big.NewInt(2))
	lit := &ast.NumberLiteral{Value: new(big.Rat).SetInt(tooLarge)}

	if _, _, ok := extractRationalLiteralExponent(lit); ok {
		t.Fatalf("expected overflow to be rejected for exponent %s", tooLarge.String())
	}
}

func TestExtractTermCoeffPow_RejectsOverflowExponent(t *testing.T) {
	tooLarge := new(big.Int).Add(big.NewInt(0).SetUint64(^uint64(0)>>1), big.NewInt(2))
	term := ast.NewPower(
		&ast.Symbol{Name: "x"},
		&ast.NumberLiteral{Value: new(big.Rat).SetInt(tooLarge)},
	)

	coeff, _ := extractTermCoeffPow(term, "x")
	if coeff != nil {
		t.Fatalf("expected overflow exponent to be rejected, got coeff=%s", coeff.RatString())
	}
}
