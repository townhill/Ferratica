package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

// Ferratica-0y53q.1 (review findings S3 and C3): a logarithm that depends on an
// existing generator is written over that generator PLUS a locally constant symbol,
// c = log(a) − Σ r_i t_i (Bronstein Cor 9.3.1(i), printed p.284; the algorithm on p.285 adjoins
// c = t − v as a constant), never as the half-plane-only Σ r_i t_i and never as a new
// "monomial". On principal branches log(x) = ½·log(x²) + iπ for Re x < 0 (Corless-Jeffrey,
// The Unwinding Number, p.31), so the constant is genuinely nonzero there.

// dependentLogComplexSamples straddle the cut of log(x) on both sides and sit off the real axis
// (see verifyByComplexADAt): Re x < 0 is where the dropped constant used to matter.
var dependentLogComplexSamples = []complex128{
	complex(-1.3, 0.23), complex(-0.45, -0.62), complex(-2.1, 0.4), complex(-0.7, -0.15),
	complex(0.8, 0.3), complex(1.7, -0.45), complex(0.35, 0.1),
}

func requireVerifiedDependentLogAnswer(t *testing.T, integrand string) string {
	t.Helper()
	outcome, err := IntegrateExpr(integrand, "x", DefaultIntegrateOptions())
	if err != nil {
		t.Fatalf("∫ %s dx: error %v", integrand, err)
	}
	if outcome == nil || outcome.Status != IntegrationStatusSuccess {
		status := IntegrationStatus("")
		formatted := ""
		if outcome != nil {
			status, formatted = outcome.Status, outcome.Formatted
		}
		t.Fatalf("∫ %s dx: status %q, answer %q; want a verified success", integrand, status, formatted)
	}
	answer := strings.TrimSpace(outcome.Formatted)
	if answer == "" || isNonElementaryOutputString(answer) {
		t.Fatalf("∫ %s dx: no antiderivative, got %q", integrand, answer)
	}
	// Exact differentiation: the locally constant terms differentiate to 0.
	if ver := VerifyByDifferentiation(integrand, answer, "x"); !ver.Certifies() {
		t.Fatalf("∫ %s dx = %s: exact differentiation did not certify (%s)", integrand, answer, ver.Details)
	}
	// Principal branches on both sides of the cut of log(x).
	verdict, err := verifyByComplexADAt(answer, integrand, "x", nil, dependentLogComplexSamples)
	if err != nil {
		t.Fatalf("∫ %s dx = %s: complex AD failed: %v", integrand, answer, err)
	}
	if verdict.checked != len(dependentLogComplexSamples) || verdict.worst > 1e-8 {
		t.Fatalf("∫ %s dx = %s: complex AD checked %d/%d points, worst relative error %.3g (excluded %v)",
			integrand, answer, verdict.checked, len(dependentLogComplexSamples), verdict.worst, verdict.excluded)
	}
	return answer
}

// TestDependentLogsVerifiedInBothOrders covers the S3 rows (Undecided in one argument order on
// origin/main) and their variations: the answer must be verified whichever log is built first.
func TestDependentLogsVerifiedInBothOrders(t *testing.T) {
	pairs := [][2]string{
		{"log(x^2)*log(x)", "log(x)*log(x^2)"},
		{"log(x^3)+log(x)^2", "log(x)^2+log(x^3)"},
		{"log(x^2)+log(x)", "log(x)+log(x^2)"},
		{"log(x^2)-2*log(x)", "(-2)*log(x)+log(x^2)"},
		{"log(x^3)*log(x)", "log(x)*log(x^3)"},
		{"log(1/x)*log(x)", "log(x)*log(1/x)"},
		{"log(x^(-1))+log(x)^2", "log(x)^2+log(x^(-1))"},
		{"log(2*x)*log(x)", "log(x)*log(2*x)"},
		{"log(x^2+2*x+1)*log(x+1)", "log(x+1)*log(x^2+2*x+1)"},
		{"log(x^2)*log(x)^2", "log(x)^2*log(x^2)"},
		{"log(x^3)/x+log(x)/x", "log(x)/x+log(x^3)/x"},
		{"log(x^2)*log(x)/x", "log(x)*log(x^2)/x"},
	}
	for _, pair := range pairs {
		for _, integrand := range pair {
			integrand := integrand
			t.Run(integrand, func(t *testing.T) {
				requireVerifiedDependentLogAnswer(t, integrand)
			})
		}
	}
}

// TestDependentLogConstantInDenominator is finding C3: log(x^3) − 3·log(x) is a constant, so
// ∫ dx/(x(1 − 3·log x + log x³)) = log x/(log x³ − 3·log x + 1). It was Undecided because
// log(x³) was adjoined unchecked as if it were a monomial.
func TestDependentLogConstantInDenominator(t *testing.T) {
	cases := []string{
		"1/(x*(1-3*log(x)+log(x^3)))",
		"1/(x*(1+log(x^3)-3*log(x)))",
		"1/(x*(log(x^3)+1-3*log(x)))",
		"1/(x*(2+log(x^2)-2*log(x)))",
		"1/(x*(5-log(1/x)-log(x)))",
		"1/(x*(1-3*log(x)+log(x^3))^2)",
		"log(x)/(x*(1+log(x^2)-2*log(x)))",
		"1/((x+1)*(3+log(x^2+2*x+1)-2*log(x+1)))",
	}
	for _, integrand := range cases {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			answer := requireVerifiedDependentLogAnswer(t, integrand)
			if strings.Contains(integrand, "1-3*log(x)+log(x^3)))") && !strings.Contains(integrand, "^2") {
				if !strings.Contains(answer, "log(x^3) - 3*log(x)") {
					t.Fatalf("∫ %s dx = %s: want the constant log(x^3) - 3*log(x) in the answer", integrand, answer)
				}
			}
		})
	}
}

func countLogExtensions(field *DifferentialField) int {
	n := 0
	for _, ext := range field.Extensions {
		if ext.Type == ExtensionLog {
			n++
		}
	}
	return n
}

// constantSymbolsIn returns the variables of r that the derivation treats as constants and
// that are not builder-level rational-log constants (clog_*), i.e. the dependent-log constants.
func dependentLogConstantsIn(b *FieldBuilder, r *RationalFunc) []string {
	var out []string
	seen := map[string]bool{}
	for _, v := range append(collectPolyVariables(r.Num), collectPolyVariables(r.Den)...) {
		if seen[v] || !b.Field.DerivOp.ConstantVars[v] || !strings.HasPrefix(v, "clogd") {
			continue
		}
		seen[v] = true
		out = append(out, v)
	}
	return out
}

// TestBuilderWritesDependentLogOverGeneratorPlusConstant checks the representation directly:
// one log generator, the dependent log rewritten as r·t + c with D(c) = 0, and the display of c
// is the exact locally constant expression.
func TestBuilderWritesDependentLogOverGeneratorPlusConstant(t *testing.T) {
	cases := []struct {
		first, second string
		coeff         *big.Rat
		display       string
	}{
		{"log(x)", "log(x^3)", big.NewRat(3, 1), "(log(x^3) - 3*log(x))"},
		{"log(x)", "log(x^2)", big.NewRat(2, 1), "(log(x^2) - 2*log(x))"},
		{"log(x^2)", "log(x)", big.NewRat(1, 2), "(log(x) - (1/2)*log(x^2))"},
		{"log(x)", "log(1/x)", big.NewRat(-1, 1), ""},
		{"log(x^3)", "log(x)", big.NewRat(1, 3), ""},
		{"log(x+1)", "log(x^2+2*x+1)", big.NewRat(2, 1), ""},
	}
	for _, tc := range cases {
		b := NewFieldBuilder("x")
		gen := buildInBuilder(t, b, tc.first)
		genVar, ok := rationalFuncAsSingleGeneratorVar(gen)
		if !ok {
			t.Fatalf("%s: expected a single generator, got %s", tc.first, gen)
		}
		dep := buildInBuilder(t, b, tc.second)
		if got := countLogExtensions(b.Field); got != 1 {
			t.Fatalf("%s after %s: want exactly one log generator, tower has %d (%s)", tc.second, tc.first, got, b.Field)
		}
		consts := dependentLogConstantsIn(b, dep)
		if len(consts) != 1 {
			t.Fatalf("%s after %s = %s: want exactly one locally constant symbol, got %v", tc.second, tc.first, dep, consts)
		}
		c := NewRationalFunc(NewPolyVar(consts[0]), polyOne)
		rest := dep.Sub(c).Simplify()
		want := gen.Mul(NewRationalConst(tc.coeff)).Simplify()
		if !rest.Sub(want).Simplify().IsZero() {
			t.Fatalf("%s after %s = %s: want %s·%s + c", tc.second, tc.first, dep, tc.coeff.RatString(), genVar)
		}
		if d := b.Field.DerivOp.DerivRationalFunc(c); d == nil || !d.IsZero() {
			t.Fatalf("constant %s has nonzero derivative %v", consts[0], d)
		}
		if tc.display != "" {
			if got := b.FormatWithSubstitution(consts[0]); got != tc.display {
				t.Fatalf("%s after %s: constant displays as %q, want %q", tc.second, tc.first, got, tc.display)
			}
		}
		// Building the dependent log again reuses the same constant.
		again := buildInBuilder(t, b, tc.second)
		if !again.Sub(dep).Simplify().IsZero() {
			t.Fatalf("%s rebuilt as %s, first build %s", tc.second, again, dep)
		}
	}
}

// TestBuilderKeepsPrincipalBranchSafeLogRewritesExact: identities that DO hold on the principal
// branch keep their exact form without a constant.
func TestBuilderKeepsPrincipalBranchSafeLogRewritesExact(t *testing.T) {
	// log(sqrt(x)) = ½·log(x) and log(x) = 2·log(sqrt(x)) hold for the principal sqrt.
	for _, order := range [][2]string{{"log(x)", "log(sqrt(x))"}, {"log(sqrt(x))", "log(x)"}} {
		b := NewFieldBuilder("x")
		gen := buildInBuilder(t, b, order[0])
		dep := buildInBuilder(t, b, order[1])
		if consts := dependentLogConstantsIn(b, dep); len(consts) != 0 {
			t.Fatalf("%s after %s = %s: principal-branch identity should not carry a constant", order[1], order[0], dep)
		}
		ratio := dep.Div(gen).Simplify()
		if _, ok := rationalFuncAsRat(ratio); !ok {
			t.Fatalf("%s after %s = %s: want a rational multiple of %s", order[1], order[0], dep, gen)
		}
	}
	// log(2*(x+1)) = log(2) + log(x+1): a positive real factor does not move the argument.
	b := NewFieldBuilder("x")
	buildInBuilder(t, b, "log(x+1)")
	dep := buildInBuilder(t, b, "log(2*x+2)")
	if consts := dependentLogConstantsIn(b, dep); len(consts) != 0 {
		t.Fatalf("log(2*x+2) after log(x+1) = %s: want log(2) + log(x+1)", dep)
	}
	if got := b.FormatWithSubstitution(dep.String()); !strings.Contains(got, "log(2)") {
		t.Fatalf("log(2*x+2) after log(x+1) displays as %q, want a log(2) term", got)
	}
	// A negative factor is not branch-safe and keeps a constant.
	b = NewFieldBuilder("x")
	buildInBuilder(t, b, "log(x+1)")
	dep = buildInBuilder(t, b, "log(-x-1)")
	if consts := dependentLogConstantsIn(b, dep); len(consts) != 1 {
		t.Fatalf("log(-x-1) after log(x+1) = %s: want log(x+1) + c", dep)
	}
}

// TestBuilderKeepsIndependentLogsAsMonomials: log(x) and log(x+1) are independent (no r_i in Q
// solves (9.8)), so both stay monomials and no constant is introduced.
func TestBuilderKeepsIndependentLogsAsMonomials(t *testing.T) {
	b := NewFieldBuilder("x")
	l1 := buildInBuilder(t, b, "log(x)")
	l2 := buildInBuilder(t, b, "log(x+1)")
	if got := countLogExtensions(b.Field); got != 2 {
		t.Fatalf("want two log monomials, tower is %s", b.Field)
	}
	if len(dependentLogConstantsIn(b, l1)) != 0 || len(dependentLogConstantsIn(b, l2)) != 0 {
		t.Fatalf("independent logs should not carry constants: %s, %s", l1, l2)
	}
	// log(x^2+x) = log(x) + log(x+1) + c: x is not known positive, so the constant stays.
	dep := buildInBuilder(t, b, "log(x^2+x)")
	if got := countLogExtensions(b.Field); got != 2 {
		t.Fatalf("log(x^2+x) must not be adjoined as a third monomial, tower is %s", b.Field)
	}
	if consts := dependentLogConstantsIn(b, dep); len(consts) != 1 {
		t.Fatalf("log(x^2+x) = %s: want log(x) + log(x+1) + c", dep)
	}
}

// TestAdjoinCertifiedLogMonomialRequiresCurrentCertificate: a log can only be adjoined with a
// structure-theorem certificate for the field at its current height.
func TestAdjoinCertifiedLogMonomialRequiresCurrentCertificate(t *testing.T) {
	b := NewFieldBuilder("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := b.Field.adjoinCertifiedLogMonomial(nil, "tz"); err == nil {
		t.Fatalf("adjoining without a certificate must fail")
	}
	_, cert, err := b.rewriteOrCertifyLog(x)
	if err != nil || cert == nil {
		t.Fatalf("log(x) over Q(x) should be certified a monomial, got cert=%v err=%v", cert, err)
	}
	buildInBuilder(t, b, "log(x+1)") // the field grows; the certificate is stale
	if err := b.Field.adjoinCertifiedLogMonomial(cert, "tz"); err == nil {
		t.Fatalf("a certificate computed for a lower tower must be rejected")
	}
	// log(x^3) over Q(x)(log x) is dependent: no certificate, a rewrite instead.
	b = NewFieldBuilder("x")
	buildInBuilder(t, b, "log(x)")
	x3 := x.Mul(x).Mul(x)
	replacement, cert, err := b.rewriteOrCertifyLog(x3)
	if err != nil || cert != nil || replacement == nil {
		t.Fatalf("log(x^3) over Q(x)(log x): want a rewrite and no certificate, got %v, %v, %v", replacement, cert, err)
	}
}

// TestRichTraceLabelsOnlyTheFinalOutcome: a result section requested by an intermediate stage is
// printed once, for the final outcome, so a rejected candidate is never "found".
func TestRichTraceLabelsOnlyTheFinalOutcome(t *testing.T) {
	tr := NewConsoleTracer()
	out := captureStdout(t, func() {
		tr.beginResultDeferral("f(x)", "x")
		tr.PrintResult("f(x)", "x", "rejected candidate")
		tr.endResultDeferral(UndecidedIntegralText, IntegrationSemanticUnsupported)
	})
	if strings.Contains(out, "Elementary antiderivative found") || strings.Contains(out, "rejected candidate") {
		t.Fatalf("rejected candidate labelled as found:\n%s", out)
	}
	if !strings.Contains(out, "No verified antiderivative was returned") || strings.Count(out, "[Interpretation]") != 1 {
		t.Fatalf("want exactly one undecided interpretation:\n%s", out)
	}

	out = captureStdout(t, func() {
		tr.beginResultDeferral("f(x)", "x")
		tr.beginResultDeferral("g(x)", "x")
		tr.PrintResult("f(x)", "x", "inner candidate")
		tr.endResultDeferral("ignored at inner level", "")
		tr.PrintResult("f(x)", "x", "outer candidate")
		tr.endResultDeferral("x^2/2", IntegrationSemanticProvedElementary)
	})
	if strings.Count(out, "[Interpretation]") != 1 || !strings.Contains(out, "= x^2/2 + C") || !strings.Contains(out, "Elementary antiderivative found") {
		t.Fatalf("want one result section for the final answer:\n%s", out)
	}

	// End to end: the trace of a dependent-log integrand prints one result, the returned one.
	var answer string
	out = captureStdout(t, func() {
		var err error
		answer, err = IntegrateString("log(x^2)*log(x)", "x", NewConsoleTracer())
		if err != nil {
			t.Errorf("IntegrateString: %v", err)
		}
	})
	if strings.Count(out, "[Interpretation]") != 1 || !strings.Contains(out, answer+" + C") {
		t.Fatalf("trace result section does not match the returned answer %q:\n%s", answer, out)
	}
}

// TestDependentLogComplexSamplesDetectDroppedConstant is the negative control for the complex
// AD samples above: the half-plane-only candidate origin/main produced for log(x^2)*log(x)
// (log(x) rewritten as ½·log(x²) with the constant dropped) must FAIL at Re x < 0, and pass at
// Re x > 0 where the dropped constant is zero.
func TestDependentLogComplexSamplesDetectDroppedConstant(t *testing.T) {
	const integrand = "log(x^2)*log(x)"
	const halfPlaneCandidate = "(1/2)*x*log(x^2)^2 - 2*x*log(x^2) + 4*x"
	left, err := verifyByComplexADAt(halfPlaneCandidate, integrand, "x", nil, []complex128{complex(-1.3, 0.23), complex(-0.45, -0.62)})
	if err != nil {
		t.Fatalf("complex AD: %v", err)
	}
	if left.checked != 2 || left.worst < 0.1 {
		t.Fatalf("half-plane candidate should fail at Re x < 0, worst relative error %.3g", left.worst)
	}
	right, err := verifyByComplexADAt(halfPlaneCandidate, integrand, "x", nil, []complex128{complex(0.8, 0.3), complex(1.7, -0.45)})
	if err != nil {
		t.Fatalf("complex AD: %v", err)
	}
	if right.checked != 2 || right.worst > 1e-8 {
		t.Fatalf("half-plane candidate should pass at Re x > 0, worst relative error %.3g", right.worst)
	}
}

// TestDependentLogAnswerMustSpecializeWhereTheConstantVanishes: integrating over Q(c) with the
// dependent-log constant c generic can divide by c. For c = log(x^2) - 2*log(x), which is 0 for
// Re x > 0, such an answer is undefined on a whole region and must not ship
// (dependent_log_specialization.go). For c = log(-x) - log(x) = ±iπ, which never vanishes, the same
// shape of answer is valid everywhere and ships.
func TestDependentLogAnswerMustSpecializeWhereTheConstantVanishes(t *testing.T) {
	for _, integrand := range []string{"1/(x*log(x)*log(x^2))", "1/(x*log(x^2)*log(x))", "1/(x*log(x)*log(x^3))"} {
		outcome, err := IntegrateExpr(integrand, "x", DefaultIntegrateOptions())
		if err != nil {
			t.Fatalf("∫ %s dx: %v", integrand, err)
		}
		if outcome.Status == IntegrationStatusSuccess {
			t.Fatalf("∫ %s dx = %s shipped, but it is undefined where the dependent-log constant vanishes", integrand, outcome.Formatted)
		}
		if got := publicIntegrationText(outcome); got != UndecidedIntegralText {
			t.Fatalf("∫ %s dx: want Undecided (no proof either way), got %q", integrand, got)
		}
	}
	for _, integrand := range []string{"1/(x*log(x)*log(-x))", "1/(x*log(-x)*log(x))"} {
		requireVerifiedDependentLogAnswer(t, integrand)
	}

	singular := "(-1)/(log(x^2) - 2*log(x))*log((1/2)*(log(x^2) - 2*log(x)) + log(x)) + 1/(log(x^2) - 2*log(x))*log(log(x))"
	if _, bad := dependentLogSpecializationDefect(singular, "x", nil); !bad {
		t.Fatalf("expected a specialization defect for %s", singular)
	}
	for _, fine := range []string{
		"1/(log(x^3) - 3*log(x) + 1)*log(x)",
		"(x*log(x) - x)*(log(x^2) - 2*log(x)) + 2*x*log(x)^2 - 4*x*log(x) + 4*x",
		"log(x)*log(x+1)",
	} {
		if defect, bad := dependentLogSpecializationDefect(fine, "x", nil); bad {
			t.Fatalf("unexpected specialization defect for %s: %s", fine, defect)
		}
	}
}

// TestDependentLogSpecializationSkipsPolylogAnswers pins the cost bound of
// dependentLogSpecializationDefect: an answer with polylogarithms is not rebuilt. Rebuilding the
// first one (RUBI 3.3 row 94, the answer of log(g*(a+b*x+c*x^2)^n)/(d+e*x+f*x^2)) does not return,
// so before the bound this test ran into the suite timeout.
func TestDependentLogSpecializationSkipsPolylogAnswers(t *testing.T) {
	answers := []string{
		"1/sqrt((-4)*f*d + e^2)*log((2*f*x + e - sqrt((-4)*f*d + e^2))/(2*f*x + e + sqrt((-4)*f*d + e^2)))*log(g*(a + b*x + c*x^2)^n) - (((-log((b + c*sqrt((b^2 - 4*a*c)/c^2) + 2*x*c)/(2*c)))*log((c*e - c*sqrt((-4)*f*d + e^2) + 2*x*c*f)/(c*e - c*sqrt((-4)*f*d + e^2) + (-b - c*sqrt((b^2 - 4*a*c)/c^2))*f)) - polylog(2, (f*b + f*c*sqrt((b^2 - 4*a*c)/c^2) + 2*x*f*c)/(f*b + f*c*sqrt((b^2 - 4*a*c)/c^2) + (-e + sqrt((-4)*f*d + e^2))*c)) + log((b + c*sqrt((b^2 - 4*a*c)/c^2) + 2*x*c)/(2*c))*log((c*e + c*sqrt((-4)*f*d + e^2) + 2*x*c*f)/(c*e + c*sqrt((-4)*f*d + e^2) + (-b - c*sqrt((b^2 - 4*a*c)/c^2))*f)) + polylog(2, (f*b + f*c*sqrt((b^2 - 4*a*c)/c^2) + 2*x*f*c)/(f*b + f*c*sqrt((b^2 - 4*a*c)/c^2) + (-e - sqrt((-4)*f*d + e^2))*c)) + (log((b - c*sqrt((b^2 - 4*a*c)/c^2) + 2*x*c)/(2*c)) + log((b + c*sqrt((b^2 - 4*a*c)/c^2) + 2*x*c)/(2*c)))*log((2*x*f + e - sqrt((-4)*f*d + e^2))/(2*x*f + e + sqrt((-4)*f*d + e^2))) + (-log((c*e - c*sqrt((-4)*f*d + e^2) + 2*x*c*f)/(c*e - c*sqrt((-4)*f*d + e^2) + (-b + c*sqrt((b^2 - 4*a*c)/c^2))*f)) + log((c*e + c*sqrt((-4)*f*d + e^2) + 2*x*c*f)/(c*e + c*sqrt((-4)*f*d + e^2) + (-b + c*sqrt((b^2 - 4*a*c)/c^2))*f)))*log((b - c*sqrt((b^2 - 4*a*c)/c^2) + 2*x*c)/(2*c)) - polylog(2, (f*b - f*c*sqrt((b^2 - 4*a*c)/c^2) + 2*x*f*c)/(f*b - f*c*sqrt((b^2 - 4*a*c)/c^2) + (-e + sqrt((-4)*f*d + e^2))*c)) + polylog(2, (f*b - f*c*sqrt((b^2 - 4*a*c)/c^2) + 2*x*f*c)/(f*b - f*c*sqrt((b^2 - 4*a*c)/c^2) + (-e - sqrt((-4)*f*d + e^2))*c)))*n)/sqrt((-4)*f*d + e^2)",
		"log(1 + x)*log(x) + polylog(2, -x)",
		"log(x)*log(1 - a*x) + log(a*x)*log(2) + polylog(2, a*x)",
	}
	// The other spelling, which most routes print, went past the guard (RUBI 3 row 615, Ferratica-2j83o).
	for _, answer := range answers {
		answers = append(answers, strings.ReplaceAll(answer, "polylog(", "PolyLog("))
	}
	for _, answer := range answers {
		if defect, bad := dependentLogSpecializationDefect(answer, "x", []string{"a", "b", "c", "d", "e", "f", "g", "n"}); bad {
			t.Fatalf("polylog answer %.60s... reported a specialization defect: %s", answer, defect)
		}
	}
}
