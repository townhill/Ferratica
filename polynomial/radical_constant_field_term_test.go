package polynomial

// Ferratica-feyj, constant-field terms (Trager App. A.1, printed pp.289-290): a
// product of radicals that is a CONSTANT of the tower, sqrt(2x)*sqrt(x) = sqrt(2)*x, must
// be integrated with the original generators and printed through them. Five separate
// defects stood between these integrands and a correct answer:
//
//  1. rewriteSqrtProduct merged sqrt(2x)*sqrt(x) into sqrt(2x^2) (= sqrt(2)*|x|, wrong for
//     x < 0), and with a parameter (sqrt(a*x)*sqrt(x)) the variable-blind guard could not
//     tell which symbol was the variable;
//  2. the separable-radical-sum candidate re-formed every cross term ∏y_i^{k_i} into one
//     merged radical M^{1/D} and certified the pieces against that merged radical;
//  3. the two-affine Mobius candidate tested its determinant with a literal "== 0" string
//     comparison, so the proportional bases a*x and x (determinant ((a)*(0)-(0)*(1)))
//     passed as independent and ∫sqrt(a*x)*sqrt(x)/(1+x) dx printed 0;
//  4. a log coefficient written through the generators (-sqrt(2x)*sqrt(x)/x) was printed as
//     "Non-elementary integral" by the formatter's non-constant-residue guard;
//  5. a constant times a RootSum had no representation the verifier or formatter accepted.

import (
	"math/big"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

func TestRadicalCompositum_ConstantFieldFamilyEndToEnd(t *testing.T) {
	for _, expr := range []string{
		"sqrt(2*x)*sqrt(x)/(1+x)",
		"sqrt(3*x+1)*sqrt(12*x+4)/(x-2)", // R2 = 4*R1: v^2 = 4, v lies in Q itself
		"sqrt(-2*x)*sqrt(x)/(1+x)",       // v = ±i*sqrt(2) depending on the half-plane
		"sqrt(2*x)*sqrt(x)/(x^2+1)",
		"sqrt(2*x)*sqrt(x)/(x^2+x+1)",     // v times a log and an arctangent
		"(sqrt(2*x)*sqrt(x)+1)/(x^2+x+1)", // g_0 beside the constant-field term
		"sqrt(2*x)/sqrt(x)",               // the quotient spelling: printed sqrt(2*x^2) before
		"sqrt(2*x)*sqrt(3*x)/(x^2+1)",
		"sqrt(2*x)*sqrt(x)*(x+1)/(x^2+1)", // explicit log + arctangent, two generators
	} {
		res := sqrtCompositumIntegrateOrFail(t, expr, "x", 120*time.Second)
		if res == "" || IsNoElementaryAnswerOutput(res) || strings.Contains(res, "Undecided") {
			t.Fatalf("%s: expected an elementary answer, got %q", expr, res)
		}
		// The sample set includes x = -0.6+0.1i, where a merged sqrt(c*x^2) has the opposite
		// sign to the original product.
		sqrtCompositumRequireVerifiesNoParams(t, res, expr)
	}
}

// v times a cubic RootSum. The explicit rendering uses Cardano with REAL cube roots, which the
// principal-branch complex AD verifier cannot evaluate (the same holds for the plain
// ∫x/(x^3+x+1)), so the result is certified exactly in the tower instead, where the scale v
// sits in RootCoeffPoly = v·z and VerifyIntegrationResult must prove D(v) = 0.
func TestRadicalCompositum_ConstantFieldTimesCubicRootSum(t *testing.T) {
	for _, expr := range []string{
		"sqrt(2*x)*sqrt(x)/(x^3+x+1)",
		"(2*x)^(1/2)*x^(1/2)/(x^3+x+1)", // power spelling: the exact core used to error here
	} {
		fNum, fDen, field := buildIsotypicTestTower(t, expr, nil)
		type directOutcome struct {
			res     *IntegrationResult
			handled bool
		}
		direct := sqrtCompositumWithTimeout(t, 60*time.Second, func() directOutcome {
			r, h, _ := integrateRadicalCompositumByIsotypicComponents(fNum, fDen, field, NoOpTracer{})
			return directOutcome{r, h}
		})
		if !direct.handled || direct.res == nil || !direct.res.IsElementary {
			t.Fatalf("%s: the constant-field route must integrate it", expr)
		}
		scaled := false
		for _, lp := range direct.res.LogParts {
			if _, ok := rootCoeffConstantMultiple(lp.RootCoeffPoly); ok {
				scaled = true
			}
		}
		if !scaled {
			t.Fatalf("%s: expected the cubic RootSum to carry the constant as RootCoeffPoly = v·z", expr)
		}
		ver := VerifyIntegrationResult(direct.res, fNum, fDen, field, &VerificationOptions{SkipNonElementary: true, SkipAlgebraic: false})
		if ver == nil || !ver.Valid || ver.IsSkipped() {
			t.Fatalf("%s: exact verification failed: %+v", expr, ver)
		}
		res := sqrtCompositumIntegrateOrFail(t, expr, "x", 120*time.Second)
		if res == "" || IsNoElementaryAnswerOutput(res) || strings.Contains(res, "Undecided") {
			t.Fatalf("%s: expected an elementary answer, got %q", expr, res)
		}
		if !strings.Contains(res, "sqrt(x)*sqrt(2*x)") && !strings.Contains(res, "sqrt(2*x)*sqrt(x)") {
			t.Fatalf("%s: the constant must be printed through the original radicals, got %q", expr, res)
		}
	}
}

func TestRadicalCompositum_ParametricConstantFieldTerm(t *testing.T) {
	for _, expr := range []string{
		"sqrt(a*x)*sqrt(x)/(1+x)", // printed 0 (defect 3)
		"sqrt(a*x)*sqrt(x)/(x^2+1)",
		"sqrt(a*x)/sqrt(x)",
	} {
		res := sqrtCompositumIntegrateOrFail(t, expr, "x", 120*time.Second)
		if res == "" || res == "0" || IsNoElementaryAnswerOutput(res) || strings.Contains(res, "Undecided") {
			t.Fatalf("%s: expected an elementary answer, got %q", expr, res)
		}
		sqrtCompositumRequireVerifies(t, res, expr)
	}
}

func TestSqrtProductCollapseGuardInVar(t *testing.T) {
	collapses := sqrtProductCollapsesInVar("x")
	for _, tc := range []struct {
		a, b string
		want bool
	}{
		{"2*x", "x", true},
		{"3*x+1", "12*x+4", true},
		{"a*x", "x", true},     // a*x^2: a constant times a square in x
		{"a*x+a", "x+1", true}, // a*(x+1)^2
		{"x", "x+1", false},    // a genuine radical survives
		{"a", "a*x", false},    // a^2*x: odd multiplicity in x
		{"a*x+b", "c*x+d", false},
	} {
		a, errA := parser.Parse(tc.a)
		b, errB := parser.Parse(tc.b)
		if len(errA) > 0 || len(errB) > 0 {
			t.Fatalf("parse %q / %q", tc.a, tc.b)
		}
		if got := collapses(a, b); got != tc.want {
			t.Fatalf("sqrt(%s)*sqrt(%s): collapses = %v, want %v", tc.a, tc.b, got, tc.want)
		}
	}
	// End to end: the variable-aware rewrite keeps the two radicals, the blind one does not
	// know a is a parameter.
	parsed, _ := parser.Parse("sqrt(a*x)*sqrt(x)")
	if out := formatExpr(rewriteSqrtProductForVar(parsed, "x")); strings.Count(out, "sqrt") != 2 {
		t.Fatalf("rewriteSqrtProductForVar merged a collapsing product: %s", out)
	}
}

func TestRadicalStringIsZeroProvesTextualZeros(t *testing.T) {
	for _, tc := range []struct {
		s    string
		want bool
	}{
		{"0", true},
		{"", true},
		{"((a)*(0)-(0)*(1))", true},
		{"((a)*(1)-(1)*(a))", true},
		{"(sqrt(2))^2-2", true},
		{"a-b", false},
		{"((a)*(1)-(0)*(1))", false},
		{"sqrt(2)-1", false},
	} {
		if got := radicalStringIsZero(tc.s); got != tc.want {
			t.Fatalf("radicalStringIsZero(%q) = %v, want %v", tc.s, got, tc.want)
		}
	}
}

func TestTwoAffineMobiusDeclinesProportionalBases(t *testing.T) {
	for _, expr := range []string{
		"sqrt(a*x)*sqrt(x)/(1+x)",
		"sqrt(a*x+a)*sqrt(x+1)/x",
		"sqrt(a*x)/(sqrt(x)*(x^2+1))",
	} {
		parsed, errs := parser.Parse(expr)
		if len(errs) > 0 {
			t.Fatalf("parse %q: %v", expr, errs)
		}
		if out, ok := tryIntegrateTwoAffinePowerMobiusSymbolic(parsed, "x"); ok {
			t.Fatalf("%s: proportional affine bases make u = l1/l2 constant; the Mobius route must decline, got %q", expr, out)
		}
	}
}

// A RootSum scaled by κ (RootCoeffPoly = κ·z) differentiates as κ times the bare sum only
// when D(κ) = 0; the verifier must prove that rather than assume it.
func TestVerifyIntegrationResultConstantScaledRootSum(t *testing.T) {
	field := NewDifferentialField("x")
	build := func(expr string) (*PolyOverField, *PolyOverField) {
		t.Helper()
		parsed, errs := parser.Parse(expr)
		if len(errs) > 0 {
			t.Fatalf("parse %q: %v", expr, errs)
		}
		rf, err := NewFieldBuilder("x").BuildNormalized(parsed)
		if err != nil {
			t.Fatal(err)
		}
		num, err := PolyMVToPolyOverFieldSafe(rf.Num, "x")
		if err != nil {
			t.Fatal(err)
		}
		den, err := PolyMVToPolyOverFieldSafe(rf.Den, "x")
		if err != nil {
			t.Fatal(err)
		}
		return num, den
	}
	num, den := build("1/(x^3+x+1)")
	base, err := Integrate(num, den, field, NoOpTracer{})
	if err != nil || base == nil || !base.IsElementary {
		t.Fatalf("∫1/(x^3+x+1): %v %+v", err, base)
	}
	opts := &VerificationOptions{SkipNonElementary: true, SkipAlgebraic: false}

	two := NewRationalConst(big.NewRat(2, 1))
	scaled, err := radicalCompositumScaleByConstant(base, two, "x")
	if err != nil {
		t.Fatal(err)
	}
	hasScaledRootSum := false
	for _, lp := range scaled.LogParts {
		if _, ok := rootCoeffConstantMultiple(lp.RootCoeffPoly); ok {
			hasScaledRootSum = true
		}
	}
	if !hasScaledRootSum {
		t.Fatalf("expected the cubic RootSum to carry the scale as RootCoeffPoly = 2z: %+v", scaled.LogParts)
	}
	n2, d2 := build("2/(x^3+x+1)")
	if ver := VerifyIntegrationResult(scaled, n2, d2, field, opts); ver == nil || !ver.Valid || ver.IsSkipped() {
		t.Fatalf("2·∫1/(x^3+x+1) must verify against 2/(x^3+x+1): %+v", ver)
	}
	if ver := VerifyIntegrationResult(scaled, num, den, field, opts); ver != nil && ver.Valid {
		t.Fatal("2·∫1/(x^3+x+1) verified against 1/(x^3+x+1)")
	}

	// κ = x is not a constant: x·Σ z·log(A) is not an antiderivative of x/(x^3+x+1).
	byX, err := radicalCompositumScaleByConstant(base, NewRationalFunc(NewPolyVar("x"), polyOne), "x")
	if err != nil {
		t.Fatal(err)
	}
	nx, dx := build("x/(x^3+x+1)")
	if ver := VerifyIntegrationResult(byX, nx, dx, field, opts); ver != nil && ver.Valid {
		t.Fatal("a RootSum scaled by the non-constant x was certified")
	}
}

func TestSeparableRadicalSumDeclinesCrossTerms(t *testing.T) {
	for _, expr := range []string{"sqrt(x)*sqrt(x+1)/x", "sqrt(2*x)/sqrt(x)", "x^(1/3)*sqrt(x+1)"} {
		parsed, _ := parser.Parse(expr)
		if out, ok := tryIntegrateSeparableRadicalSum(parsed, "x"); ok {
			t.Fatalf("%s: a cross term must not be re-formed into a merged radical, got %q", expr, out)
		}
	}
	// A genuinely separable sum is still this candidate's to answer.
	parsed, _ := parser.Parse("sqrt(x)+sqrt(x+1)")
	if _, ok := tryIntegrateSeparableRadicalSum(parsed, "x"); !ok {
		t.Fatal("sqrt(x)+sqrt(x+1): the separable candidate should integrate a sum without cross terms")
	}
}

// Ferratica-feyw: ONE radical whose radicand is a constant times a perfect power,
// y^n = c*S^n, hides the constant y/S = c^(1/n). K is then not the constant field of F(y), the
// single-radical machinery declined or errored, and the two-generator route above required two
// generators. The Euler quadratic route also accepted the degenerate conic y^2 = a*(x-r)^2 and
// returned 0 for sqrt(2*x*x)/(x^3+x+1).
func TestSingleRadicalConstantFieldTerm(t *testing.T) {
	for _, expr := range []string{
		"sqrt(2*x^2)/(1+x)",
		"sqrt(8*x^2+8*x+2)/(x-3)", // 2*(2x+1)^2
		"(2*x^3)^(1/3)/(1+x)",
		"sqrt(2*x^2)/(x^2+x+1)",
		"sqrt(3*(x+1)^2)/(x^2+2)",
		"1/(x*sqrt(2*x^2))",
		// v times an explicit c*log(a) plus an arctangent (the K(x) integral of (x+1)/(x^2+1)
		// is (1/2)*log(x^2+1) + arctan(x)); the scaling declined this form before (PR #117 review)
		"sqrt(2*(x+1)^2)/(x^2+1)",
		"sqrt(18*x^2+12*x+2)/(x^2+1)",
	} {
		res := sqrtCompositumIntegrateOrFail(t, expr, "x", 120*time.Second)
		if res == "" || IsNoElementaryAnswerOutput(res) || strings.Contains(res, "Undecided") {
			t.Fatalf("%s: expected an elementary answer, got %q", expr, res)
		}
		sqrtCompositumRequireVerifiesNoParams(t, res, expr)
	}
	for _, expr := range []string{"sqrt(a*x^2)/(1+x)", "sqrt(a*(x+b)^2)/(x^2+1)"} {
		res := sqrtCompositumIntegrateOrFail(t, expr, "x", 120*time.Second)
		if res == "" || IsNoElementaryAnswerOutput(res) || strings.Contains(res, "Undecided") {
			t.Fatalf("%s: expected an elementary answer, got %q", expr, res)
		}
		sqrtCompositumRequireVerifies(t, res, expr)
	}
}

func TestSingleRadicalConstantFieldTimesCubicRootSum(t *testing.T) {
	const expr = "sqrt(2*x*x)/(x^3+x+1)"
	fNum, fDen, field := buildIsotypicTestTower(t, expr, nil)
	r, handled, _ := integrateRadicalCompositumByIsotypicComponents(fNum, fDen, field, NoOpTracer{})
	if !handled || r == nil || !r.IsElementary {
		t.Fatalf("%s: the constant-field route must integrate the single radical", expr)
	}
	ver := VerifyIntegrationResult(r, fNum, fDen, field, &VerificationOptions{SkipNonElementary: true, SkipAlgebraic: false})
	if ver == nil || !ver.Valid || ver.IsSkipped() {
		t.Fatalf("%s: exact verification failed: %+v", expr, ver)
	}
	res := sqrtCompositumIntegrateOrFail(t, expr, "x", 120*time.Second)
	if res == "" || res == "0" || IsNoElementaryAnswerOutput(res) || !strings.Contains(res, "sqrt(2*x^2)") {
		t.Fatalf("%s: expected v times the cubic RootSum, printed through sqrt(2*x^2), got %q", expr, res)
	}
}

func TestSingleRadicalWithoutHiddenConstantKeepsItsRoute(t *testing.T) {
	// y^2 = x^3 (odd multiplicity) and y^3 = x^2*(x+1): genuine radicals, left to the
	// single-radical machinery.
	for _, expr := range []string{"sqrt(x^3)/(1+x)", "(x^2*(x+1))^(1/3)/x"} {
		fNum, fDen, field := buildIsotypicTestTower(t, expr, nil)
		if _, handled, _ := integrateRadicalCompositumByIsotypicComponents(fNum, fDen, field, NoOpTracer{}); handled {
			t.Fatalf("%s: a single radical without a constant-field power must be declined", expr)
		}
	}
}

func TestEulerQuadraticRouteDeclinesDegenerateConic(t *testing.T) {
	for _, expr := range []string{"sqrt(2*x*x)/(x^3+x+1)", "sqrt(2*x^2)/(1+x)", "sqrt(3*(x+1)^2)/(x^2+2)"} {
		parsed, _ := parser.Parse(expr)
		if out, ok := tryIntegrateRationalOfSqrtQuadraticImpl(parsed, "x", true, nil, false); ok {
			t.Fatalf("%s: zero discriminant is not a conic; the Euler route must decline, got %q", expr, out)
		}
	}
}
