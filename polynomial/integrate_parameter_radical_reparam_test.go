package polynomial

import (
	"errors"
	"math/big"
	"strings"
	"testing"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

// Ferratica-nsczg: radicals of bare parameter symbols are reparametrized before the
// exact core (integrate_parameter_radical_reparam.go), the numeric root constant of 2^(2/3) is
// shared by every occurrence (builder.go, buildRationalPower), and the budgeted residue
// resultant meters the work of its field canonicalizations (field_work_meter.go).

const nsczgRow46 = "(2^(2/3)*a^(1/3)-2*b^(1/3)*x)/((2^(2/3)*a^(1/3)+b^(1/3)*x)*sqrt(a+b*x^3))"

// RUBI 1.3.2 rows 46-49 (parametric) and 42-45 (numeric): the integrands and reference answers
// of test_suites/rubi_generated/rubi_1_algebraic_functions_1_3_miscellaneous_1_3_2_algebraic_functions_test.go.
var nsczgRubiRows = []struct {
	name, integrand, expected string
	params                    []string
}{
	{"row46", nsczgRow46,
		"2*2^(2/3)*arctan(a^(1/6)*(a^(1/3)+2^(1/3)*b^(1/3)*x)*sqrt(3)/sqrt(a+b*x^3))/(a^(1/6)*b^(1/3)*sqrt(3))", []string{"a", "b"}},
	{"row47", "(2^(2/3)*a^(1/3)+2*b^(1/3)*x)/((2^(2/3)*a^(1/3)-b^(1/3)*x)*sqrt(a-b*x^3))",
		"-2*2^(2/3)*arctan(a^(1/6)*(a^(1/3)-2^(1/3)*b^(1/3)*x)*sqrt(3)/sqrt(a-b*x^3))/(a^(1/6)*b^(1/3)*sqrt(3))", []string{"a", "b"}},
	{"row48", "(2^(2/3)*a^(1/3)+2*b^(1/3)*x)/((2^(2/3)*a^(1/3)-b^(1/3)*x)*sqrt(-a+b*x^3))",
		"-2*2^(2/3)*atanh(a^(1/6)*(a^(1/3)-2^(1/3)*b^(1/3)*x)*sqrt(3)/sqrt(-a+b*x^3))/(a^(1/6)*b^(1/3)*sqrt(3))", []string{"a", "b"}},
	{"row49", "(2^(2/3)*a^(1/3)-2*b^(1/3)*x)/((2^(2/3)*a^(1/3)+b^(1/3)*x)*sqrt(-a-b*x^3))",
		"2*2^(2/3)*atanh(a^(1/6)*(a^(1/3)+2^(1/3)*b^(1/3)*x)*sqrt(3)/sqrt(-a-b*x^3))/(a^(1/6)*b^(1/3)*sqrt(3))", []string{"a", "b"}},
	// Family variations: one parametric cube root at a time (both hung before the fix).
	{"aOnly", "(2^(2/3)*a^(1/3)-2*x)/((2^(2/3)*a^(1/3)+x)*sqrt(a+x^3))",
		"2*2^(2/3)*arctan(a^(1/6)*(a^(1/3)+2^(1/3)*x)*sqrt(3)/sqrt(a+x^3))/(a^(1/6)*sqrt(3))", []string{"a"}},
	{"bOnly", "(2^(2/3)-2*b^(1/3)*x)/((2^(2/3)+b^(1/3)*x)*sqrt(1+b*x^3))",
		"2*2^(2/3)*arctan((1+2^(1/3)*b^(1/3)*x)*sqrt(3)/sqrt(1+b*x^3))/(b^(1/3)*sqrt(3))", []string{"b"}},
	// Rows 104 and 108-111 carry sqrt(3) as a genuine numeric constant next to the parametric
	// radicals; 108-111 take the root of the composite radicand b/a, solved as b = a*s^3. All
	// five timed out before the fix.
	{"row104", "(b^(1/3)*x+a^(1/3)*(1+sqrt(3)))/((b^(1/3)*x+a^(1/3)*(1-sqrt(3)))*sqrt(a+b*x^3))",
		"-2*atanh(a^(1/6)*(a^(1/3)+b^(1/3)*x)*sqrt(-3+2*sqrt(3))/sqrt(a+b*x^3))/(a^(1/6)*b^(1/3)*sqrt(-3+2*sqrt(3)))", []string{"a", "b"}},
	{"row108", "(1+(b/a)^(1/3)*x+sqrt(3))/((1+(b/a)^(1/3)*x-sqrt(3))*sqrt(a+b*x^3))",
		"-2*atanh((1+(b/a)^(1/3)*x)*sqrt(a)*sqrt(-3+2*sqrt(3))/sqrt(a+b*x^3))/((b/a)^(1/3)*sqrt(a)*sqrt(-3+2*sqrt(3)))", []string{"a", "b"}},
	{"row109", "(1-(b/a)^(1/3)*x+sqrt(3))/((1-(b/a)^(1/3)*x-sqrt(3))*sqrt(a-b*x^3))",
		"2*atanh((1-(b/a)^(1/3)*x)*sqrt(a)*sqrt(-3+2*sqrt(3))/sqrt(a-b*x^3))/((b/a)^(1/3)*sqrt(a)*sqrt(-3+2*sqrt(3)))", []string{"a", "b"}},
	{"row110", "(1-(b/a)^(1/3)*x+sqrt(3))/((1-(b/a)^(1/3)*x-sqrt(3))*sqrt(-a+b*x^3))",
		"2*arctan((1-(b/a)^(1/3)*x)*sqrt(a)*sqrt(-3+2*sqrt(3))/sqrt(-a+b*x^3))/((b/a)^(1/3)*sqrt(a)*sqrt(-3+2*sqrt(3)))", []string{"a", "b"}},
	{"row111", "(1+(b/a)^(1/3)*x+sqrt(3))/((1+(b/a)^(1/3)*x-sqrt(3))*sqrt(-a-b*x^3))",
		"-2*arctan((1+(b/a)^(1/3)*x)*sqrt(a)*sqrt(-3+2*sqrt(3))/sqrt(-a-b*x^3))/((b/a)^(1/3)*sqrt(a)*sqrt(-3+2*sqrt(3)))", []string{"a", "b"}},
	// The numeric siblings declined before the shared-constant fix (two 2^(2/3) occurrences became
	// two unrelated symbols).
	{"row42", "(2^(2/3)-2*x)/((2^(2/3)+x)*sqrt(1+x^3))",
		"2*2^(2/3)*arctan((1+2^(1/3)*x)*sqrt(3)/sqrt(1+x^3))/sqrt(3)", nil},
	{"row43", "(2^(2/3)+2*x)/((2^(2/3)-x)*sqrt(1-x^3))",
		"-2*2^(2/3)*arctan((1-2^(1/3)*x)*sqrt(3)/sqrt(1-x^3))/sqrt(3)", nil},
	{"row44", "(2^(2/3)+2*x)/((2^(2/3)-x)*sqrt(-1+x^3))",
		"-2*2^(2/3)*atanh((1-2^(1/3)*x)*sqrt(3)/sqrt(-1+x^3))/sqrt(3)", nil},
	{"row45", "(2^(2/3)-2*x)/((2^(2/3)+x)*sqrt(-1-x^3))",
		"2*2^(2/3)*atanh((1+2^(1/3)*x)*sqrt(3)/sqrt(-1-x^3))/sqrt(3)", nil},
}

func init() {
	for _, row := range nsczgRubiRows {
		row := row
		BLRegisterSubprocCase(blPolySubprocKey("nsczg-rubi-132", row.integrand), func(t *testing.T) {
			var (
				got string
				err error
			)
			if len(row.params) > 0 {
				got, err = IntegrateStringWithParams(row.integrand, "x", row.params)
			} else {
				got, err = IntegrateString(row.integrand, "x")
			}
			if err != nil {
				t.Fatalf("%s: %v", row.integrand, err)
			}
			if IsNoElementaryAnswerOutput(got) || strings.TrimSpace(got) == "" {
				t.Fatalf("%s: declined: %q", row.integrand, got)
			}
			if !RubiResultEquivalent(row.integrand, "x", got, row.expected) {
				t.Fatalf("%s: answer %q is not RUBI-equivalent to %q", row.integrand, got, row.expected)
			}
		})
	}
}

// TestParameterRadicalReparametrizationRubi132Rows runs the RUBI 1.3.2 rows 42-49 and two
// family variations end to end. Each took 0.1-0.3 s when this was written; the bound is a HANG
// bound (BLRunBounded), not a performance assertion: before the fix row 46 ran for 150 s and
// 163 GB without returning.
func TestParameterRadicalReparametrizationRubi132Rows(t *testing.T) {
	for _, row := range nsczgRubiRows {
		row := row
		t.Run(row.name, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("nsczg-rubi-132", row.integrand), 4*time.Minute)
		})
	}
}

func TestParameterRadicalReparametrizationPlan(t *testing.T) {
	plan, ok := planParameterRadicalReparametrization(nsczgRow46, "x", []string{"a", "b"})
	if !ok || plan == nil {
		t.Fatal("row 46 must be reparametrized")
	}
	if got := len(plan.groups); got != 2 {
		t.Fatalf("groups: got %d, want 2 (%s)", got, plan.describe())
	}
	byPivot := func(plan *parameterRadicalReparametrization) map[string]*parameterRadicalGroup {
		out := map[string]*parameterRadicalGroup{}
		for _, g := range plan.groups {
			out[g.pivot] = g
		}
		return out
	}
	groups := byPivot(plan)
	for _, p := range []string{"a", "b"} {
		g := groups[p]
		if g == nil || g.q != 3 {
			t.Fatalf("%s: group %+v, want Q = 3", p, g)
		}
		if strings.Contains(plan.rewritten, p+"^(1/3)") {
			t.Fatalf("rewritten still carries %s^(1/3): %s", p, plan.rewritten)
		}
		if !strings.Contains(plan.rewritten, g.sym+"^3") {
			t.Fatalf("rewritten must substitute %s = %s^3: %s", p, g.sym, plan.rewritten)
		}
	}
	if want := []string{groups["a"].sym, groups["b"].sym}; strings.Join(plan.params, ",") != strings.Join(want, ",") {
		t.Fatalf("params: got %v, want %v", plan.params, want)
	}
	// The rewritten integrand is a rational function of the fresh parameters times one radical
	// in x: re-planning finds nothing to do (the route cannot recurse into itself).
	if _, again := planParameterRadicalReparametrization(plan.rewritten, "x", plan.params); again {
		t.Fatalf("rewritten integrand must not be reparametrized again: %s", plan.rewritten)
	}

	// Q is the lcm over every radical of the same parameter: sqrt(a) and a^(1/3) give 6, and
	// a^(5/6) then becomes an integer power.
	plan, ok = planParameterRadicalReparametrization("sqrt(a)*x+a^(1/3)/(x+a^(5/6))", "x", []string{"a"})
	if !ok || byPivot(plan)["a"] == nil || byPivot(plan)["a"].q != 6 {
		t.Fatalf("lcm plan: %+v", plan)
	}
	if !strings.Contains(plan.rewritten, byPivot(plan)["a"].sym+"^5") || strings.Contains(plan.rewritten, "sqrt(") {
		t.Fatalf("lcm rewrite: %s", plan.rewritten)
	}

	// A MONOMIAL radicand is solved for a pivot parameter of exponent +-1: (b/a)^(1/3) = s gives
	// b = a*s^3, and the radical is never split into b^(1/3)/a^(1/3).
	plan, ok = planParameterRadicalReparametrization("(1+(b/a)^(1/3)*x)/sqrt(a+b*x^3)", "x", []string{"a", "b"})
	if !ok || len(plan.groups) != 1 {
		t.Fatalf("monomial plan: %+v", plan)
	}
	g := byPivot(plan)["b"]
	if g == nil || g.q != 3 || formatExpr(g.solvedPivotExpr()) != "a*"+g.sym+"^3" {
		t.Fatalf("monomial pivot: %+v (%s)", g, plan.describe())
	}
	if strings.Contains(plan.rewritten, "(1/3)") || !strings.Contains(plan.rewritten, "a*"+g.sym+"^3") {
		t.Fatalf("monomial rewrite: %s", plan.rewritten)
	}
	if want := []string{"a", g.sym}; strings.Join(plan.params, ",") != strings.Join(want, ",") {
		t.Fatalf("monomial params: got %v, want %v", plan.params, want)
	}
	// A rational coefficient and a negative pivot exponent: sqrt(2*a) = s gives a = s^2/2, and
	// (a^2/b)^(1/3) = s gives b = a^2/s^3.
	plan, ok = planParameterRadicalReparametrization("x/(sqrt(2*a)+x)", "x", []string{"a"})
	if !ok || formatExpr(byPivot(plan)["a"].solvedPivotExpr()) != byPivot(plan)["a"].sym+"^2/2" {
		t.Fatalf("coefficient pivot: %+v", plan)
	}
	plan, ok = planParameterRadicalReparametrization("x/((a^2/b)^(1/3)+x)", "x", []string{"a", "b"})
	if !ok || byPivot(plan)["b"] == nil || formatExpr(byPivot(plan)["b"].solvedPivotExpr()) != "a^2/"+byPivot(plan)["b"].sym+"^3" {
		t.Fatalf("negative-exponent pivot: %+v", plan)
	}
	// No admissible pivot (every exponent is 2) and a non-monomial radicand (sqrt(1+a^2), a
	// genuine algebraic constant) are left alone.
	for _, expr := range []string{"x/(sqrt(a^2)+x)", "x/(sqrt(1+a^2)+x)", "x/(sqrt(a*b^2)^3+sqrt(a)+x)"} {
		if _, ok := planParameterRadicalReparametrization(expr, "x", []string{"a", "b"}); ok {
			t.Fatalf("%s: must not be reparametrized", expr)
		}
	}
	// A DECLARED e is a parameter (RUBI's d+e*x) and is reparametrized: the rewrite replaces every
	// occurrence of the pivot, so the builder never reads it as Euler's number, and Q(params, e) is
	// purely transcendental under either reading (Ferratica-egnyy: x*arctan(x*sqrt(-e)/
	// sqrt(d+e*x^2)) declined where the f spelling answered). Undeclared, e stays reserved, and pi
	// stays reserved even when declared.
	if _, ok := planParameterRadicalReparametrization("x^5*atanh(x*sqrt(e)/sqrt(d+e*x^2))", "x", []string{"d", "e"}); !ok {
		t.Fatal("sqrt(e) of a declared e must be reparametrized")
	}
	if _, ok := planParameterRadicalReparametrization("x^5*atanh(x*sqrt(e)/sqrt(d+e*x^2))", "x", nil); ok {
		t.Fatal("sqrt(e) of an undeclared e must not be reparametrized")
	}
	if _, ok := planParameterRadicalReparametrization("x/(sqrt(pi)+x)", "x", []string{"pi"}); ok {
		t.Fatal("sqrt(pi) must not be reparametrized")
	}
	// Undeclared free symbols are parameters (the builder treats them as constants).
	plan, ok = planParameterRadicalReparametrization("x/(a^(1/3)+x)", "x", nil)
	if !ok || byPivot(plan)["a"] == nil || len(plan.params) != 0 {
		t.Fatalf("undeclared plan: %+v", plan)
	}
}

func TestParameterRadicalBackSubstitution(t *testing.T) {
	bare := func(p string, q int, sym string) *parameterRadicalGroup {
		return &parameterRadicalGroup{key: "1*" + p + "^1", radicand: &ast.Symbol{Name: p}, coeff: big.NewRat(1, 1), exps: map[string]int{p: 1}, pivot: p, q: q, sym: sym}
	}
	groups := map[string]*parameterRadicalGroup{
		"1*a^1": bare("a", 6, "aRoot6"),
		"1*b^1": bare("b", 3, "bRoot3"),
	}
	canon := func(s string) string {
		e, errs := parser.Parse(s)
		if len(errs) > 0 || e == nil {
			t.Fatalf("parse %q: %v", s, errs)
		}
		return formatExpr(rewriteNeutralElements(e))
	}
	cases := []struct{ in, want string }{
		{"aRoot6^2*x + sqrt(aRoot6) + aRoot6^6 + bRoot3^4", "a^(1/3)*x + a^(1/12) + a + b^(4/3)"},
		{"aRoot6^3", "sqrt(a)"},
		{"(aRoot6^3)^2", "a"},
		{"log(bRoot3^2*x+aRoot6)", "log(b^(2/3)*x+a^(1/6))"},
	}
	for _, c := range cases {
		got, ok := backSubstituteParameterRadicals(c.in, groups)
		if !ok {
			t.Fatalf("%s: back-substitution declined", c.in)
		}
		if canon(got) != canon(c.want) {
			t.Fatalf("%s: got %q, want %q", c.in, got, c.want)
		}
	}
	// A rendered root sum is not parser syntax: the standalone identifier is replaced lexically
	// and the powers of the inserted radical are folded.
	sum := "Σ_{z: z^2 + 6*bRoot3^2*aRoot6 = 0} ((1/3)*z)*log(x + bRoot3^3 + aRoot6^3)"
	got, ok := backSubstituteParameterRadicals(sum, groups)
	if want := "Σ_{z: z^2 + 6*b^(2/3)*a^(1/6) = 0} ((1/3)*z)*log(x + b + sqrt(a))"; !ok || got != want {
		t.Fatalf("root sum: got %q, want %q", got, want)
	}
	// A string that mentions no reparametrized symbol (the decline sentinel) is left alone.
	if got, ok := backSubstituteParameterRadicals("Non-elementary integral", groups); !ok || got != "Non-elementary integral" {
		t.Fatalf("sentinel: got %q", got)
	}
	// A composite radicand is written back as the radicand it was taken of, on both paths.
	radicand, errs := parser.Parse("b/a")
	if len(errs) > 0 {
		t.Fatal(errs)
	}
	composite := map[string]*parameterRadicalGroup{
		"1*a^-1*b^1": {key: "1*a^-1*b^1", radicand: radicand, coeff: big.NewRat(1, 1), exps: map[string]int{"a": -1, "b": 1}, pivot: "b", q: 3, sym: "bRoot3"},
	}
	got, ok = backSubstituteParameterRadicals("bRoot3^2*x + bRoot3^3", composite)
	if !ok || canon(got) != canon("(b/a)^(2/3)*x + b/a") {
		t.Fatalf("composite: got %q", got)
	}
	got, ok = backSubstituteParameterRadicals("Σ_{z: z^2 + bRoot3^2 = 0} z*log(x + bRoot3)", composite)
	if want := "Σ_{z: z^2 + (b/a)^(2/3) = 0} z*log(x + (b/a)^(1/3))"; !ok || got != want {
		t.Fatalf("composite root sum: got %q, want %q", got, want)
	}
}

// TestNumericRootConstantSharedAcrossOccurrences pins the buildRationalPower fix: every
// occurrence of 2^(2/3) is the same power c1^2 of the one adjoined constant, never a fresh symbol
// named "c1^2".
func TestNumericRootConstantSharedAcrossOccurrences(t *testing.T) {
	for _, expr := range []string{
		"(2^(2/3)-x)/(2^(2/3)+x)",
		"(3^(3/4)-x)/(3^(3/4)+x)",
		"(2^(1/3)-x)/(2^(2/3)+x)",
	} {
		parsed, errs := parser.Parse(expr)
		if len(errs) > 0 {
			t.Fatalf("parse %s: %v", expr, errs)
		}
		fb := NewFieldBuilder("x")
		fb.SetPromoteNumericRadicalsToConstantField(true)
		rf, err := fb.BuildNormalized(parsed)
		if err != nil {
			t.Fatalf("build %s: %v", expr, err)
		}
		for _, v := range collectRationalFuncVariables(rf) {
			if strings.Contains(v, "^") {
				t.Fatalf("%s: built with a symbol named %q: %s", expr, v, rf)
			}
		}
		if fb.Field.ConstField == nil || len(fb.Field.ConstField.AlgebraicConstants) != 1 {
			t.Fatalf("%s: want exactly one algebraic constant, field %+v", expr, fb.Field.ConstField)
		}
	}
}

func TestFieldWorkMeter(t *testing.T) {
	var nilMeter *fieldWorkMeter
	if err := nilMeter.charge(1 << 30); err != nil || nilMeter.spentWork() != 0 {
		t.Fatal("a nil meter must only account nothing and never decline")
	}
	m := newFieldWorkMeter(0)
	if err := m.charge(1 << 30); err != nil || m.spentWork() != 1<<30 {
		t.Fatalf("limit 0 must account without declining: %v, spent %d", err, m.spentWork())
	}
	m = newFieldWorkMeter(10)
	if err := m.charge(10); err != nil {
		t.Fatalf("at the limit is not over it: %v", err)
	}
	err := m.charge(1)
	if !errors.Is(err, errPolynomialCoefficientWorkBudget) {
		t.Fatalf("over the limit must be the budget error, got %v", err)
	}
	if err := m.err(); !errors.Is(err, errPolynomialCoefficientWorkBudget) {
		t.Fatalf("a tripped meter stays tripped: %v", err)
	}
}

// TestFieldPRSMeterDeclinesCanonicalization: the field PRS declines through the meter on its
// FIRST canonicalization when the budget is below the work it needs, and returns the budget error
// (not handled), while the unmetered call succeeds on the same operands.
func TestFieldPRSMeterDeclinesCanonicalization(t *testing.T) {
	field := NewDifferentialField("x")
	if err := field.AddAlgebraicConstant(NewPolyVar("c").Mul(NewPolyVar("c")).Sub(NewPolyConst(bigRatFromInt(2))), "c", 0); err != nil {
		t.Fatal(err)
	}
	field.CanonicalConstantArithmetic = true
	coeff := func(num, den string) *RationalFunc {
		n, errs := parser.Parse(num)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		d, errs := parser.Parse(den)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		fb := NewFieldBuilderWithParams("x", []string{"a", "c"})
		nr, err := fb.Build(n)
		if err != nil {
			t.Fatal(err)
		}
		dr, err := fb.Build(d)
		if err != nil {
			t.Fatal(err)
		}
		return nr.Div(dr)
	}
	A := NewPolyOverFieldMonomial("x", coeff("c+1", "c+3"), 2).
		Add(NewPolyOverFieldMonomial("x", coeff("a*c-1", "a+c"), 1)).
		Add(NewPolyOverFieldConst(coeff("3*c+a", "1")))
	B := NewPolyOverFieldMonomial("x", coeff("c", "a*c+2"), 1).Add(NewPolyOverFieldConst(coeff("a", "c+1")))

	if _, err := subresultantPRSWithFieldBudgets(A, B, field, 0, 0, 0, nil, nil, nil); err != nil {
		t.Fatalf("unmetered PRS must succeed: %v", err)
	}
	accounting := newFieldWorkMeter(0)
	if _, err := subresultantPRSWithFieldBudgets(A, B, field, 0, 0, 0, nil, nil, accounting); err != nil {
		t.Fatalf("accounting-only meter must not decline: %v", err)
	}
	if accounting.spentWork() == 0 {
		t.Fatal("the canonicalizations must be accounted")
	}
	tight := newFieldWorkMeter(1)
	_, err := subresultantPRSWithFieldBudgets(A, B, field, 0, 0, 0, nil, nil, tight)
	if !errors.Is(err, errPolynomialCoefficientWorkBudget) {
		t.Fatalf("a budget below the first canonicalization must decline with the budget error, got %v", err)
	}
	// The budgeted resultant wrapper surfaces the same decline, as "not decided here".
	t.Setenv("BL_RESIDUE_CANON_CAP", "1")
	if _, err := ResultantWithFieldBudgets(A, B, field, 0, 1); !errors.Is(err, errPolynomialCoefficientWorkBudget) {
		t.Fatalf("ResultantWithFieldBudgets must decline through the meter, got %v", err)
	}
}

// TestFieldWorkMeterTripIsNotAVerdict: with the canonicalization budget forced below any real
// resultant (BL_RESIDUE_CANON_CAP=1), the exact core's residue resultants all decline through the
// meter. Whatever the pipeline then returns, it must not be a non-elementary verdict: a budget
// overrun is "not decided here" (CLAUDE.md: declining is not a proof).
func TestFieldWorkMeterTripIsNotAVerdict(t *testing.T) {
	t.Setenv("BL_RESIDUE_CANON_CAP", "1")
	for _, row := range nsczgRubiRows[:1] {
		opts := DefaultIntegrateOptions()
		opts.Params = row.params
		outcome, err := IntegrateExpr(row.integrand, "x", opts)
		if err != nil {
			t.Fatalf("%s: %v", row.integrand, err)
		}
		if outcome.Status == IntegrationStatusNonElementary {
			t.Fatalf("%s: a meter decline became a non-elementary verdict: %+v", row.integrand, outcome.Certificate)
		}
		if outcome.Semantics == IntegrationSemanticProvedNonElementary {
			t.Fatalf("%s: a meter decline became a proved non-elementary semantics", row.integrand)
		}
	}
}
