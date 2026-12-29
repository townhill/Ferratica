package polynomial

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-g9bqr: a radical of an element of the numeric constant field, such as sqrt(2+sqrt(2)), is itself a
// constant. The builder put it into the function-field tower, where the core could not print its answer, printed the
// sentinel text under a "success" verdict, or divided by zero.

func g9bqrBuild(t *testing.T, expr string) (*FieldBuilder, *RationalFunc) {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse %s: %v", expr, errs[0])
	}
	fb := NewFieldBuilder("x")
	fb.SetPromoteNumericRadicalsToConstantField(true)
	r, err := fb.Build(parsed)
	if err != nil {
		t.Fatalf("build %s: %v", expr, err)
	}
	return fb, r
}

func g9bqrConstants(fb *FieldBuilder) int {
	if fb.Field.ConstField == nil {
		return 0
	}
	return len(fb.Field.ConstField.AlgebraicConstants)
}

func TestNestedNumericRadicalsAreConstants(t *testing.T) {
	for _, tc := range []struct {
		expr      string
		constants int
	}{
		{"x+sqrt(2+sqrt(2))", 2},
		{"x+sqrt(2)+sqrt(2+sqrt(2))", 2},
		{"x+sqrt(2+sqrt(2)+sqrt(3))", 3},
		{"x+(1+2^(1/3))^(1/3)", 2},
		{"x+(1+2^(1/3))^(2/3)", 2},
		{"x+sqrt(1+sqrt(2+sqrt(5)))", 3},
		{"x+sqrt(sqrt(2))", 1},
		{"x+sqrt(2-sqrt(2))", 2},
		// The conjugate radical lies in the field: sqrt(2+sqrt(2))*sqrt(2-sqrt(2)) = sqrt(2).
		{"x+sqrt(2+sqrt(2))+sqrt(2-sqrt(2))", 2},
		// sqrt(3+2*sqrt(2)) = 1+sqrt(2), sqrt(3-2*sqrt(2)) = sqrt(2)-1, (7+5*sqrt(2))^(1/3) = 1+sqrt(2).
		{"x+sqrt(3+2*sqrt(2))", 1},
		{"x+sqrt(3-2*sqrt(2))", 1},
		{"x+(7+5*sqrt(2))^(1/3)", 1},
		// sqrt(2+sqrt(3)) = (sqrt(6)+sqrt(2))/2 generates Q(sqrt(2), sqrt(3)), which then contains sqrt(2) and sqrt(6).
		{"x+sqrt(2+sqrt(3))+sqrt(2)", 2},
		{"x+sqrt(2+sqrt(3))+sqrt(6)", 2},
		// 4^(1/4) = sqrt(2), and 2^(1/4) is a square root of it.
		{"x+4^(1/4)+sqrt(2)", 1},
		{"x+sqrt(2)+2^(1/4)", 2},
		{"x+sqrt(2)+(3+2*sqrt(2))^(1/4)", 2}, // sqrt(1+sqrt(2))
	} {
		t.Run(tc.expr, func(t *testing.T) {
			fb, _ := g9bqrBuild(t, tc.expr)
			if n := len(fb.Field.Extensions); n != 0 {
				t.Errorf("%d function-field extensions, want 0", n)
			}
			if n := g9bqrConstants(fb); n != tc.constants {
				t.Errorf("%d algebraic constants, want %d", n, tc.constants)
			}
		})
	}
}

// The relations that hold between the radicals must hold in the constant field.
func TestNestedNumericRadicalRelationsReduceToZero(t *testing.T) {
	for _, expr := range []string{
		"sqrt(2+sqrt(2))^2-2-sqrt(2)",
		"sqrt(2+sqrt(2))*sqrt(2-sqrt(2))-sqrt(2)",
		"sqrt(3+2*sqrt(2))-1-sqrt(2)",
		"sqrt(3-2*sqrt(2))-sqrt(2)+1",
		"(7+5*sqrt(2))^(1/3)-1-sqrt(2)",
		"sqrt(2+sqrt(3))-(sqrt(6)+sqrt(2))/2",
		"sqrt(2+sqrt(3))*(sqrt(3)-1)-sqrt(2)",
		"sqrt(sqrt(2))^4-2",
		"(1+2^(1/3))^(2/3)-((1+2^(1/3))^(1/3))^2",
		"sqrt(2)+2*4^(1/4)-3*sqrt(2)",
		"sqrt(2)-(2^(1/4))^2",
		"sqrt(2)+1-((3+2*sqrt(2))^(1/4))^2",
	} {
		t.Run(expr, func(t *testing.T) {
			fb, r := g9bqrBuild(t, expr)
			if !IsZeroInField(r, fb.Field) {
				t.Errorf("%s = %s, want 0", expr, r.String())
			}
		})
	}
	for _, expr := range []string{
		"sqrt(2+sqrt(2))*sqrt(2-sqrt(2))+sqrt(2)",
		"sqrt(3-2*sqrt(2))-1+sqrt(2)",
		"sqrt(2+sqrt(2))-sqrt(2-sqrt(2))",
	} {
		t.Run("nonzero "+expr, func(t *testing.T) {
			fb, r := g9bqrBuild(t, expr)
			if IsZeroInField(r, fb.Field) {
				t.Errorf("%s = 0, want a nonzero constant", expr)
			}
		})
	}
}

// A negative radicand is an imaginary constant and stays where it was; so does a radical that contains a parameter or x.
func TestOtherRadicalsAreNotNumericConstants(t *testing.T) {
	for _, expr := range []string{
		"x+sqrt(1-sqrt(2))",
		"sqrt(x+sqrt(2))",
		"x+sqrt(a+sqrt(2))",
	} {
		t.Run(expr, func(t *testing.T) {
			fb, _ := g9bqrBuild(t, expr)
			if n := len(fb.Field.Extensions); n != 1 {
				t.Errorf("%d function-field extensions, want 1", n)
			}
		})
	}
}

func g9bqrIntegrate(t *testing.T, expr string, heuristics bool) *IntegrationOutcome {
	t.Helper()
	out, err := IntegrateExpr(expr, "x", &IntegrateOptions{AllowSplit: true, AllowHeuristics: heuristics, Verify: true})
	if err != nil || out == nil {
		t.Fatalf("integrate %s: %v", expr, err)
	}
	return out
}

// No outcome may call itself a success while its text says that there is no elementary integral.
func TestSuccessNeverCarriesTheNonElementaryText(t *testing.T) {
	for _, expr := range []string{
		"1/((x-sqrt(2+sqrt(2)))*(x-1))",
		"1/((x-sqrt(3+2*sqrt(2)))*(x-1))",
		"1/((x-sqrt(1-sqrt(2)))*(x-1))",
		"1/((x-sqrt(-2))*(x-1))",
	} {
		for _, heuristics := range []bool{false, true} {
			out := g9bqrIntegrate(t, expr, heuristics)
			if out.Status == IntegrationStatusSuccess && strings.Contains(out.Formatted, "Non-elementary") {
				t.Errorf("%s (heuristics=%v): status %s, semantics %v, text %q", expr, heuristics, out.Status, out.Semantics, out.Formatted)
			}
		}
	}
}

// Rows the core now integrates over K = Q(sqrt(2), sqrt(2+sqrt(2))): the answer is a sum over the roots of the residue
// polynomial. Over Q(sqrt(2)) the same integrands already had one.
func TestNestedRadicalCoefficientsGiveAnAnswer(t *testing.T) {
	for _, expr := range []string{
		"1/(x^2+x+sqrt(2+sqrt(2)))",
		"1/(x^3+x+sqrt(2+sqrt(2)))",
		"x/(x^3+sqrt(2+sqrt(2))*x+1)",
		"1/((x-sqrt(2+sqrt(2)))*(x^2+x+1))",
	} {
		out := g9bqrIntegrate(t, expr, true)
		if out.Formatted == "" || strings.Contains(out.Formatted, "Non-elementary") {
			t.Errorf("%s: no antiderivative (status %s)", expr, out.Status)
		}
	}
}

// A tower generator that is a constant made the divisor of an exact division reduce to zero after its zero test:
// "panic: rational: division by zero".
func TestConstantRadicalBesideAnAlgebraicFunctionDoesNotPanic(t *testing.T) {
	for _, expr := range []string{
		"1/((x-sqrt(2+sqrt(2)))*sqrt(x^2+1))",
		"1/((x-sqrt(1-sqrt(2)))*sqrt(x^2+1))",
		"1/((x-sqrt(-2))*sqrt(x^2+1))",
	} {
		out := g9bqrIntegrate(t, expr, true)
		if out.Status == IntegrationStatusSuccess && strings.Contains(out.Formatted, "Non-elementary") {
			t.Errorf("%s: success with text %q", expr, out.Formatted)
		}
	}
}

// A radicand x^2+c with c in K has an elementary integral. The quadratic routes of the core refused an algebraic constant,
// so these rows ended as 2F1 or AppellF1 answers, or as a correct answer reported as unsupported.
func TestRadicandsOverNumericConstantsStayElementary(t *testing.T) {
	for _, expr := range []string{
		"sqrt(x^2+sqrt(2))",
		"sqrt(x^2+2^(1/3))",
		"sqrt(x^2+sqrt(2+sqrt(2)))",
		"sqrt(x^2+x+sqrt(2))",
		"x^2*sqrt(x^2+sqrt(2))",
		"(x+sqrt(3))*sqrt(x^2+sqrt(2)*x+sqrt(3))",
		"sqrt(x^2+i)",
		"x*sqrt(x+sqrt(2))",
		"1/(x*sqrt(x+sqrt(2+sqrt(2))))",
		"sqrt(-2)*sqrt(-3)*sqrt(x^2+1)+sqrt(6)*x",
	} {
		t.Run(expr, func(t *testing.T) {
			out := g9bqrIntegrate(t, expr, true)
			if out.Status != IntegrationStatusSuccess {
				t.Errorf("status %s, semantics %v: %s", out.Status, out.Semantics, out.Formatted)
			}
			if strings.Contains(out.Formatted, "Hypergeometric") || strings.Contains(out.Formatted, "Appell") {
				t.Errorf("not elementary: %s", out.Formatted)
			}
			if refuted, detail := preExactIndependentRefutation(expr, out.Formatted, "x", nil); refuted {
				t.Errorf("%s refuted: %s", out.Formatted, detail)
			}
		})
	}
}

// A coefficient of the radicand that is zero only by an identity: the degree is 2, not 3.
func TestRadicandIsReducedModuloTheConstants(t *testing.T) {
	for _, expr := range []string{
		"sqrt((2*sqrt(2)*sqrt(2)-4)*x^3+x^2+1)",
		"sqrt((sqrt(2+sqrt(2))*sqrt(2-sqrt(2))-sqrt(2))*x^3+x^2+1)",
		"((sqrt(2+sqrt(2))*sqrt(2-sqrt(2))-sqrt(2))*x^3+x^2+1)^(1/2)",
	} {
		t.Run(expr, func(t *testing.T) {
			out := g9bqrIntegrate(t, expr, true)
			if out.Status != IntegrationStatusSuccess || strings.Contains(out.Formatted, "Appell") {
				t.Errorf("status %s: %s", out.Status, out.Formatted)
			}
			if refuted, detail := preExactIndependentRefutation("sqrt(x^2+1)", out.Formatted, "x", nil); refuted {
				t.Errorf("%s refuted: %s", out.Formatted, detail)
			}
		})
	}
}

// A radicand whose degree does not drop keeps its spelling. Reduced modulo sqrt(2)^2 = 2, the square in (x+sqrt(2))^2*(x-1)
// was invisible to the core: the elementary answers became AppellF1 functions, and the perfect powers ran for minutes.
func TestRepeatedRadicandFactorsOverNumericConstantsStayVisible(t *testing.T) {
	for _, expr := range []string{
		"1/sqrt((x+sqrt(2))^2*(x-1))",
		"1/sqrt((x+sqrt(2))^4*(x-1))",
		"1/sqrt((x+sqrt(2))^2*(x^2+1))",
		"1/((x+3)*sqrt((x+sqrt(2))^2*(x^2+1)))",
		"1/sqrt((x+sqrt(2+sqrt(2)))^2*(x-1))",
	} {
		out := g9bqrIntegrate(t, expr, true)
		if verdict := verifyRenderedRootSumNumeric(expr, out.Formatted, "x"); verdict != renderedMatch {
			t.Errorf("%s: verdict %v for %s", expr, verdict, out.Formatted)
		}
	}
	for _, expr := range []string{
		"1/sqrt((x+sqrt(2))^24)",
		"1/sqrt((x+sqrt(2)+sqrt(3))^12)",
		"1/sqrt((x+sqrt(2)+sqrt(3)+sqrt(5))^6)",
	} {
		g9bqrCheckElementary(t, expr)
	}
}

func TestRadicandModuloConstants(t *testing.T) {
	for radicand, reduces := range map[string]bool{
		"(sqrt(2)*sqrt(2)-2)*x^3+x^2+1": true,
		"x+1/((2-sqrt(2)*sqrt(2))*x+1)": true,
		"x^4+(sqrt(2)*sqrt(2)-2)*x+1":   true, // a middle coefficient
		"x^3+(sqrt(2)*sqrt(2)-2)":       true, // the constant one
		"sqrt(2)*sqrt(2)*sqrt(2)+1":     true, // a constant
		"(x+sqrt(2))^2*(x-1)":           false,
		"(x+sqrt(2))^2/(x+sqrt(3))^2":   false,
		// The coefficient of x^3 is zero, but the spelling shows the square and the reduced form does not.
		"(x+sqrt(2))^2*(x^2-2*sqrt(2)*x+6)": false,
		"x^2+1":                             false,
	} {
		fb, r := g9bqrBuild(t, radicand)
		got, err := radicandModuloConstants(r, fb.Field)
		if err != nil {
			t.Fatal(err)
		}
		if reduced := got.String() != r.String(); reduced != reduces {
			t.Errorf("%s: %s -> %s, want reduced=%v", radicand, r, got, reduces)
		}
		if !IsZeroInField(got.Sub(r), fb.Field) {
			t.Errorf("%s: %s is another element", radicand, got)
		}
	}
}

// A coefficient that is zero by the relations of the constants hid the elementary integral from the core.
func TestRadicandWithAHiddenZeroCoefficientIsReduced(t *testing.T) {
	for expr, want := range map[string]IntegrationStatus{
		"x/sqrt(x^4+(sqrt(2)*sqrt(2)-2)*x+1)":       IntegrationStatusSuccess,
		"x/sqrt(x^4+(sqrt(2)*sqrt(3)-sqrt(6))*x+1)": IntegrationStatusSuccess,
		// The hidden zero nests radicals; its minimal polynomial proves it (rationalValueOfConstant).
		"x/sqrt(x^4+(sqrt(2+sqrt(2))*sqrt(2+sqrt(2))-2-sqrt(2))*x+1)": IntegrationStatusSuccess,
	} {
		out := g9bqrIntegrateWithParams(t, expr, nil)
		if out.Status != want || containsNamedSpecialFunction(out.Formatted) || !radicalTransportVerifies(out.Formatted, expr, "x", radicalTransportBindings(nil)) {
			t.Errorf("%s: %s: %s", expr, out.Status, out.Formatted)
		}
	}
}

// A quotient as radicand: the core changes to the squarefree model y^2 = a*b and lost the constants on the way, and the
// search for specials in parallel Risch read sqrt(2) as a transcendental and did not end.
func TestQuotientRadicandsOverNumericConstants(t *testing.T) {
	for _, expr := range []string{
		"sqrt((x+sqrt(2))/(x-1))",
		"sqrt((x+sqrt(2))/(x-1))/(x+sqrt(2))",
		"1/(sqrt(x+sqrt(2))*sqrt(x-1))",
		"sqrt(x+sqrt(2))/sqrt(x-1)",
	} {
		t.Run(expr, func(t *testing.T) { g9bqrCheckElementary(t, expr) })
	}
}

// Poles at a branch point. Hermite reduction found the answer, and its own check compared without the relation c1^2 = 2.
func TestBranchPointPolesOverNumericConstants(t *testing.T) {
	for _, expr := range []string{
		"1/((x-1)*sqrt((x+sqrt(2))*(x-1)))",
		"1/(x*sqrt(x^2+sqrt(2)*x))",
		"1/((x+sqrt(2))*sqrt(x^2-2))",
		"1/((x-1)^2*sqrt(x+sqrt(2)))",
	} {
		t.Run(expr, func(t *testing.T) { g9bqrCheckElementary(t, expr) })
	}
}

func g9bqrCheckElementary(t *testing.T, expr string) {
	t.Helper()
	out := g9bqrIntegrate(t, expr, true)
	if out.Status != IntegrationStatusSuccess || out.Semantics != IntegrationSemanticProvedElementary {
		t.Errorf("status %s, semantics %v: %s", out.Status, out.Semantics, out.Formatted)
	}
	if refuted, detail := preExactIndependentRefutation(expr, out.Formatted, "x", nil); refuted {
		t.Errorf("%s refuted: %s", out.Formatted, detail)
	}
}

// The RootSum of a quadratic over K is checked exactly. A constant of K counted as a free parameter, and the check was skipped.
func TestQuadraticRootSumsOverNumericConstantsAreVerified(t *testing.T) {
	for _, expr := range []string{
		"1/(x^2-sqrt(2))",
		"1/(x^2+sqrt(2-sqrt(2)))",
		"(x+sqrt(3))/(x^2+sqrt(2+sqrt(2))*x+2^(1/3))",
		"1/(x^2+x+i)",
	} {
		t.Run(expr, func(t *testing.T) {
			out := g9bqrIntegrate(t, expr, true)
			if out.Status != IntegrationStatusSuccess || out.Semantics != IntegrationSemanticProvedElementary ||
				!out.Certificate.Verification.Certifies() {
				t.Errorf("status %s, semantics %v: %s", out.Status, out.Semantics, out.Formatted)
			}
		})
	}
}

// The trace check of a cubic over K swells (14 s for this one), so it stays off; the answer itself does not change.
func TestHigherRootSumsOverNumericConstantsAreNotTraced(t *testing.T) {
	field := NewDifferentialField("x")
	c1 := NewPolyVar("c1")
	if err := field.AddAlgebraicConstant(c1.Mul(c1).Sub(NewPolyConst(big.NewRat(2, 1))), "c1", 0); err != nil {
		t.Fatal(err)
	}
	z, coefficient := NewPolyVar("z"), NewRationalFunc(c1, polyOne)
	argument := NewPolyOverFieldMonomial("x", NewRationalFunc(z, polyOne), 1).Add(NewPolyOverFieldConst(coefficient))
	for degree, wantSkip := range map[int]bool{2: false, 3: true} {
		residues := NewPolyOverFieldMonomial("z", coefficient, degree).Add(NewPolyOverFieldConst(rationalOne))
		result := &IntegrationResult{IsElementary: true, LogParts: []LogPart{{CoeffPoly: residues, ArgPoly: argument}}}
		if skip, reason := shouldSkipStringResultVerification(result, field); skip != wantSkip {
			t.Errorf("degree %d: skip %v (%s), want %v", degree, skip, reason, wantSkip)
		}
	}
	// A parameter is no constant of K, in whatever degree.
	withParameter := NewPolyOverFieldMonomial("z", NewRationalFunc(NewPolyVar("a"), polyOne), 2).Add(NewPolyOverFieldConst(rationalOne))
	result := &IntegrationResult{IsElementary: true, LogParts: []LogPart{{CoeffPoly: withParameter, ArgPoly: argument}}}
	if skip, _ := shouldSkipStringResultVerification(result, field); !skip {
		t.Error("a quadratic with a parameter must keep its skip")
	}
}

// sqrt(5-2*sqrt(6)) = sqrt(3)-sqrt(2): the answer names other radicals than the integrand, and the verifier has to see that
// they agree.
func TestDenestedRadicalsAreVerified(t *testing.T) {
	for _, expr := range []string{
		"1/(x-sqrt(5-2*sqrt(6)))+1/(x-sqrt(2))+1/(x-sqrt(3))",
		"1/(x-sqrt(5+2*sqrt(6)))+1/(x-sqrt(2))+1/(x-sqrt(3))",
	} {
		out := g9bqrIntegrate(t, expr, true)
		if out.Status != IntegrationStatusSuccess || !out.Certificate.Verification.Certifies() {
			t.Errorf("%s: status %s, %+v", expr, out.Status, out.Certificate.Verification)
		}
	}
	for expr, want := range map[string]bool{
		"sqrt(5-2*sqrt(6))+x":    true,
		"(1+2^(1/3))^(1/3)*x":    true,
		"sqrt(x+sqrt(2))":        false,
		"sqrt(2)+x*sqrt(3)":      false,
		"sqrt(2+3*x)":            false,
		"log(x+sqrt(2+sqrt(2)))": true,
	} {
		parsed, errs := parser.Parse(expr)
		if len(errs) > 0 {
			t.Fatal(errs[0])
		}
		if got := exprHasNestedNumericRadical(parsed, "x"); got != want {
			t.Errorf("exprHasNestedNumericRadical(%s) = %v, want %v", expr, got, want)
		}
	}
}

// TestPerfectPowerRadicandsOverNumericConstants: a radicand that is c*Q^q over K, but over no field in which its constants
// are independent symbols, makes the radical a locally constant multiple of Q.
func TestPerfectPowerRadicandsOverNumericConstants(t *testing.T) {
	for _, expr := range []string{
		"1/sqrt(x^2+2*sqrt(2)*x+2)",
		"x/sqrt(x^2+2*sqrt(2)*x+2)",
		"1/sqrt(2*x^2+2*sqrt(2)*x+1)",
		"1/((x-1)*sqrt(x^2+2*sqrt(2)*x+2))",
		"1/sqrt(-x^2-2*sqrt(2)*x-2)",
		"1/(x^2+2*sqrt(2)*x+2)^(3/2)",
		"1/(x^3+3*sqrt(2)*x^2+6*x+2*sqrt(2))^(1/3)",
		"1/(x^3+3*2^(1/3)*x^2+3*4^(1/3)*x+2)^(1/3)",
		"1/sqrt(x^2+2*sqrt(2+sqrt(2))*x+2+sqrt(2))",
	} {
		t.Run(expr, func(t *testing.T) { g9bqrCheckElementary(t, expr) })
	}
}

func TestPerfectPowerOverNumericConstants(t *testing.T) {
	for _, c := range []struct {
		radicand string
		q        int64
		want     string // "" when the radicand is no q-th power times a constant, or not over K
	}{
		{"x^2+2*sqrt(2)*x+2", 2, "x+sqrt(2)"},
		{"sqrt(2)*x^2+4*x+2*sqrt(2)", 2, "x+sqrt(2)"},
		{"x^4+2*sqrt(2)*x^2+2", 2, "x^2+sqrt(2)"},
		{"(x^2+sqrt(3)*x+sqrt(2))^2", 2, "x^2+sqrt(3)*x+sqrt(2)"},
		{"x^3+3*sqrt(2)*x^2+6*x+2*sqrt(2)", 3, "x+sqrt(2)"},
		{"x^2+sqrt(2)*x+1/2", 2, "x+sqrt(2)/2"},
		{"(2*x^2+4*sqrt(2)*x+4)/2", 2, "x+sqrt(2)"},
		{"x^2/sqrt(3)+2*sqrt(2)*x/sqrt(3)+2/sqrt(3)", 2, "x+sqrt(2)"},
		{"x^2+2*sqrt(2)*x+3", 2, ""},
		{"x^4+2*sqrt(2)*x^3+2*x^2+x+1", 2, ""},
		{"x^3+3*sqrt(2)*x^2+6*x+2*sqrt(2)", 2, ""}, // odd degree
		{"x^2+2*sqrt(2)*x+2", 3, ""},
		{"x^2+2*x+1", 2, ""},         // no algebraic constant: the routes over Q(params)(x) decide it
		{"(x+sqrt(2))^2/x", 2, ""},   // not a polynomial
		{"exp(x)^2+sqrt(2)", 2, ""},  // not a polynomial in x
		{"sqrt(2)", 2, ""},           // free of x
		{"(x+sqrt(2))^26", 2, ""},    // above maxPerfectPowerRadicandDegree
		{"x^2+2*a*x+a^2+0*x", 2, ""}, // a parameter is no algebraic constant
	} {
		radicand, errs := parser.Parse(c.radicand)
		if len(errs) > 0 {
			t.Fatal(errs[0])
		}
		root, ok := perfectPowerOverNumericConstants(radicand, "x", nil, c.q)
		if ok != (c.want != "") {
			t.Errorf("%s, q=%d: root %v, want %q", c.radicand, c.q, root, c.want)
			continue
		}
		if !ok {
			continue
		}
		if _, difference := g9bqrBuild(t, "("+formatExpr(root)+")-("+c.want+")"); !difference.IsZero() {
			t.Errorf("%s, q=%d: root %s, want %s", c.radicand, c.q, formatExpr(root), c.want)
		}
	}
}
