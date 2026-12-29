package polynomial

import (
	"fmt"
	"math/big"
	"strings"
	"testing"
)

// Tests for the Phase 0 trace defects of the steps-mode spec (docs/teaching_trace_report.md, Part C;
// Ferratica-ducgu). Each defect has a targeted case and variations over its family.

// richTrace integrates expr through the public string API with a console tracer at the given level
// and returns the trace and the returned answer.
func richTrace(t *testing.T, expr string, debug bool) (trace, answer string) {
	t.Helper()
	tr := NewConsoleTracer()
	if debug {
		tr = NewDebugConsoleTracer()
	}
	trace = captureStdout(t, func() {
		var err error
		answer, err = IntegrateStringWithRenderMode(expr, "x", AlgebraicLogDisplayExplicit, OutputSyntaxText, tr)
		if err != nil {
			t.Errorf("%s: %v", expr, err)
		}
	})
	return trace, answer
}

// resultLine is the line after "[Result]".
func resultLine(trace string) string {
	lines := strings.Split(trace, "\n")
	for i, l := range lines {
		if strings.TrimSpace(l) == "[Result]" && i+1 < len(lines) {
			return strings.TrimSpace(lines[i+1])
		}
	}
	return ""
}

// F1: a certifying record is traced as the certificate it is, never as a differentiation it was not.
func TestVerificationCertificateStepNamesTheCertificateDucgu(t *testing.T) {
	for _, tc := range []struct {
		details, title, contains string
	}{
		{theoremCertificatePrefix + "hyperexp-rational-linear-pole-ei): K_1 = Ei(x).; independent verification inconclusive: none", "Theorem certificate", "Not a differentiation: the reviewed route hyperexp-rational-linear-pole-ei"},
		{theoremCertificatePrefix + "m): T; independent verification inconclusive: r", "Theorem certificate", "ships on its source theorem. T; independent"},
		{"D(result) = integrand ✓", "Passed", "D(result) = integrand ✓"},
		{"✓ verified by branch-aware complex AD: 8 of 8 points", "Passed", "complex AD"},
		{"", "Passed", "no description of its check"},
	} {
		title, line := verificationCertificateStep(newVerified(tc.details))
		if title != tc.title || !strings.Contains(line, tc.contains) || strings.Contains(line, "Differentiated") {
			t.Errorf("details %q: got (%q, %q), want title %q and %q", tc.details, title, line, tc.title, tc.contains)
		}
	}
	// Every verdict through appendServiceVerificationTrace: none claims a differentiation.
	for _, v := range []*VerificationResult{
		newVerified(theoremCertificatePrefix + "m): T; independent verification inconclusive: r"),
		newVerified("D(result) = integrand ✓"),
		pendingReviewRecord("legacy theorem text accepted pending review"),
		newRouteRecomputation("route recomputation"),
		newSkipped("skipped: algebraic extension"),
		newInconclusive(nil, "inconclusive"),
	} {
		tracer := NewStructuredTracer("x")
		appendServiceVerificationTrace(tracer, v)
		for _, e := range tracer.Entries() {
			if strings.Contains(e.Description, "Differentiated candidate") {
				t.Errorf("verdict %v traced as a differentiation: %+v", v.Kind(), e)
			}
			if e.Title == "Passed" && !v.Certifies() {
				t.Errorf("non-certifying verdict %v traced as Passed", v.Kind())
			}
		}
	}
}

// F1 end to end: the theorem-certified Ei routes say so.
func TestTheoremCertifiedEiTraceIsNotADifferentiationDucgu(t *testing.T) {
	for _, expr := range []string{"exp(x)/x", "exp(2*x)/x", "exp(x)/(x+1)"} {
		trace, answer := richTrace(t, expr, false)
		if !strings.Contains(answer, "Ei(") {
			t.Fatalf("%s: want an Ei answer, got %q", expr, answer)
		}
		if strings.Contains(trace, "Differentiated candidate") {
			t.Errorf("%s: trace claims a differentiation:\n%s", expr, trace)
		}
		if strings.Contains(trace, "no verification was produced") && !strings.Contains(trace, "Theorem certificate:") {
			t.Errorf("%s: an unverified theorem acceptance must be traced as a theorem certificate:\n%s", expr, trace)
		}
	}
}

// F2: the Candidate line is worded by the class of the accepted answer.
func TestPreExactCandidateClassLineDucgu(t *testing.T) {
	special := []string{"x*Hypergeometric2F1(1/2, 1/3, 4/3, -(x^3))", "x*erf(x) + exp(-x^2)/sqrt(pi)", "Ei(x) - exp(x)/x", "AppellF1(1, 1/2, 1/2, 2, x, -x)"}
	elementary := []string{"log(x)", "(1/2)*x*sqrt(1 - x^2) + (1/2)*arcsin(x)", "-(1/3)*(1 - x^2)^(3/2)", "x*arctan(x) - (1/2)*log(1 + x^2)"}
	for _, f := range special {
		if line := preExactCandidateClassLine(f); strings.Contains(line, "elementary") {
			t.Errorf("%s: special-function answer worded %q", f, line)
		}
	}
	for _, f := range elementary {
		if line := preExactCandidateClassLine(f); !strings.Contains(line, "direct elementary closed form") {
			t.Errorf("%s: elementary answer worded %q", f, line)
		}
	}
	trace, answer := richTrace(t, "1/sqrt(x^3+1)", false)
	if !strings.Contains(answer, "Hypergeometric2F1(") {
		t.Fatalf("want the Chebyshev 2F1 answer, got %q", answer)
	}
	if strings.Contains(trace, "direct elementary closed form") || !strings.Contains(trace, "closed form in named special functions") {
		t.Errorf("2F1 answer announced as elementary:\n%s", trace)
	}
}

// F3: the interpretation is read from the outcome's semantics, not from special-function names.
func TestInterpretationFollowsSemanticsDucgu(t *testing.T) {
	for _, tc := range []struct {
		result    string
		semantics IntegrationSemanticStatus
		want      string
		forbid    string
	}{
		{"(1/2)*x^2*Ei(x) + ((-1/2)*x + 1/2)*exp(x)", IntegrationSemanticCertifiedSpecialFunction, "does not by itself prove", "non-elementary antiderivative"},
		{"x*erf(x) + exp(-x^2)/sqrt(pi)", "", "does not by itself prove", "Certified"},
		{"log(x)", IntegrationSemanticElementaryPendingReview, "PENDING REVIEW", "Elementary antiderivative found"},
		{"log(x)", IntegrationSemanticUnsupported, "no verification record accepts it", "Elementary antiderivative found"},
		{"log(x)", IntegrationSemanticProvedElementary, "Elementary antiderivative found", "PENDING"},
		{"Non-elementary integral", IntegrationSemanticProvedNonElementary, "Proved non-elementary", "unsupported residual"},
		{"Non-elementary integral", "", "only when a structured", "Proved non-elementary"},
	} {
		tr := NewConsoleTracer()
		out := captureStdout(t, func() { tr.printResultNow("f(x)", "x", tc.result, tc.semantics) })
		if !strings.Contains(out, tc.want) || strings.Contains(out, tc.forbid) {
			t.Errorf("%q / %q: want %q and not %q, got:\n%s", tc.result, tc.semantics, tc.want, tc.forbid, out)
		}
	}
	for _, expr := range []string{"x*Ei(x)", "Ei(x)", "x^2*Ei(x)"} {
		trace, _ := richTrace(t, expr, false)
		if strings.Contains(trace, "Certified non-elementary") || strings.Contains(trace, "outside the elementary class") {
			t.Errorf("%s: interpretation claims non-elementarity from the answer's names:\n%s", expr, trace)
		}
	}
}

// F4: the core's Bronstein citations are the theorem map's (docs/steps_mode/bronstein_theorem_map.md
// entries R2, R5/T5, T7, T8, T9), and the old wrong ones are gone.
func TestCoreTraceCitationsMatchTheoremMapDucgu(t *testing.T) {
	wrong := []string{"Hermite reduction + Rothstein-Trager", "p.116-125", "p.126-155", "p.156-174", "p.175-190", "p.191-200", "§5.6-5.7", "Bronstein §5.5,", "Bronstein §5.8, p.191"}
	for _, tc := range []struct{ expr, want string }{
		{"1/(x^3-1)", "HermiteReduce, quadratic version (Bronstein §2.2, pp.39-41; box p.41)"},
		{"1/(x^3-1)", "IntegrateRationalFunction: HermiteReduce, then the Lazard-Rioboo-Trager log part (Bronstein §2.2 and §2.5; box p.52)"},
		{"1/(x^3-1)", "Lazard-Rioboo-Trager subresultant method (Bronstein Thm 2.5.1, p.49; box p.51)"},
		{"1/(x^2*(x+1)^3)", "Bronstein §2.2, pp.39-41"},
		{"x*Ei(x)", "IntegratePrimitive: HermiteReduce, ResidueReduce, then IntegratePrimitivePolynomial with limited integration (Bronstein §5.8, Thm 5.8.1-5.8.2, pp.157-160; box p.160)"},
		{"x*exp(2*x)+exp(x)*log(x)", "IntegrateHyperexponential: HermiteReduce, ResidueReduce, then one Risch differential equation per power of the monomial (Bronstein §5.9, Thm 5.9.1-5.9.2, pp.160-163; box p.163)"},
		{"x*tan(x)", "(Bronstein §5.10, Thm 5.10.2-5.10.4, pp.164-172; box p.172)"},
	} {
		trace, _ := richTrace(t, tc.expr, false)
		if !strings.Contains(trace, tc.want) {
			t.Errorf("%s: trace lacks %q:\n%s", tc.expr, tc.want, trace)
		}
		for _, w := range wrong {
			if strings.Contains(trace, w) {
				t.Errorf("%s: trace still cites %q", tc.expr, w)
			}
		}
	}
}

// F4: the hypertangent method line names IntegrateHypertangent only when it runs. x*sin(x)/2 is
// answered inside the exact core by the Trig Polynomial Match shortcut (spec §3.2).
func TestHypertangentShortcutIsNotAnnouncedAsTheAlgorithmDucgu(t *testing.T) {
	for _, expr := range []string{"x*sin(x)/2", "x^2*cos(x)", "x*cos(2*x)"} {
		tr := &captureTracer{}
		core, err := integrateExprExactCore(expr, "x", &IntegrateOptions{AllowSplit: true, AllowHeuristics: true, Verify: true}, tr)
		if err != nil || core == nil {
			t.Fatalf("%s: core failed: %v", expr, err)
		}
		shortcut, announced := -1, -1
		for i, s := range tr.steps {
			if strings.HasPrefix(s, "Trig Polynomial Match|") {
				shortcut = i
				if !strings.Contains(s, "Shortcut, not a step of Bronstein's algorithm") {
					t.Errorf("%s: shortcut not labelled: %q", expr, s)
				}
			}
			if strings.HasPrefix(s, "Method Selection|") && strings.Contains(s, "Using IntegrateHypertangent") {
				announced = i
			}
		}
		if shortcut >= 0 && announced >= 0 {
			t.Errorf("%s: trace announces IntegrateHypertangent and then answers by the shortcut: %v", expr, tr.steps)
		}
	}
}

// F5: generators are printed with their real arguments and the field title names generators.
func TestTowerPrintsRealGeneratorArgumentsDucgu(t *testing.T) {
	x := NewPolyVar("x")
	two := NewPolyConst(big.NewRat(2, 1))
	t1 := NewPolyVar("t1")
	expExt := &Extension{Var: "t1", Type: ExtensionExp, Operand: NewRationalFunc(two.Mul(x), polyOne), Deriv: NewRationalFunc(two.Mul(t1), polyOne)}
	logExt := &Extension{Var: "t2", Type: ExtensionLog, Operand: NewRationalFunc(x.Add(polyOne), polyOne), Deriv: NewRationalFunc(polyOne, x.Add(polyOne))}
	if got := describeExtension(expExt); !strings.Contains(got, "t1 = exp(2*x)") || !strings.Contains(got, "D(t1) = 2*t1") {
		t.Errorf("exp extension: %q", got)
	}
	if got := describeExtension(logExt); !strings.Contains(got, "t2 = log(x + 1)") || strings.Contains(got, "(...)") || strings.Contains(got, "∈ K") {
		t.Errorf("log extension: %q", got)
	}
	field := &DifferentialField{BaseVar: "x", Extensions: []*Extension{logExt, expExt}}
	if got := field.displayTower(); got != "ℚ(x)(t2)(t1)" {
		t.Errorf("displayTower = %q", got)
	}
	tr := &captureTracer{}
	describeFieldTower(field, tr)
	joined := strings.Join(tr.steps, "\n")
	if strings.Contains(joined, "(...)") || !strings.Contains(joined, "t1 = exp(2*x)") || !strings.Contains(joined, "t2 = log(x + 1)") {
		t.Errorf("describeFieldTower:\n%s", joined)
	}
	for _, expr := range []string{"x*exp(2*x)+exp(x)*log(x)", "x*Ei(x)"} {
		trace, _ := richTrace(t, expr, false)
		if strings.Contains(trace, "exp(...)") || strings.Contains(trace, "log(...)") || strings.Contains(trace, "(ln ") || strings.Contains(trace, "(exp t") {
			t.Errorf("%s: placeholder generators in trace:\n%s", expr, trace)
		}
	}
}

// F6: labels say what the value is, and an undecided decomposition is not called non-elementary.
func TestTraceLabelsAreNotOverclaimsDucgu(t *testing.T) {
	x := NewPolyVar("x")
	tr := &captureTracer{}
	SimplifyCASRationalWithTracer(NewRationalFunc(x, x.Add(polyOne)), nil, tr, "")
	if !tr.hasStepPrefix("Input|Rational function entering the pipeline|") || tr.hasStepPrefix("Input|Initial rational integrand") {
		t.Errorf("pipeline input label: %v", tr.steps)
	}
	trace, answer := richTrace(t, "x*exp(2*x)+x^x*(log(x^2)/2+1)", false)
	if answer != UndecidedIntegralText {
		t.Skipf("the additive-decomposition case now has an answer (%q); pick another undecided integrand", answer)
	}
	if strings.Contains(trace, "non-elementary under current rules") || strings.Contains(trace, "currently non-elementary") {
		t.Errorf("undecided path labelled non-elementary:\n%s", trace)
	}
	if !strings.Contains(trace, "This is not a proof") {
		t.Errorf("undecided decomposition lacks the not-a-proof statement:\n%s", trace)
	}
}

// F7: the trace opens with the request's integrand and its result section is the request's answer,
// even when a route integrates a transformed integrand. One header, one interpretation.
func TestTraceResultIsTheRequestsAnswerDucgu(t *testing.T) {
	for _, expr := range []string{"exp(sqrt(x))", "x^2", "1/(x^3-1)", "x*sqrt(1-x^2)", "sqrt(x^2+2*x+5)", "exp(x)/x", "x*exp(2*x)+exp(x)*log(x)"} {
		trace, answer := richTrace(t, expr, false)
		want := fmt.Sprintf("∫ %s dx = %s", expr, answer)
		if !IsNoElementaryAnswerOutput(answer) {
			want += " + C"
		}
		if got := resultLine(trace); got != want {
			t.Errorf("%s: result line %q, want %q", expr, got, want)
		}
		if n := strings.Count(trace, "[Interpretation]"); n != 1 {
			t.Errorf("%s: %d interpretation sections", expr, n)
		}
		if n := strings.Count(trace, "Risch Algorithm Trace"); n != 1 {
			t.Errorf("%s: %d headers", expr, n)
		}
		if !strings.Contains(trace, "f(x) := "+expr) {
			t.Errorf("%s: header does not name the request:\n%s", expr, trace)
		}
	}
	trace, _ := richTrace(t, "exp(sqrt(x))", false)
	if !strings.Contains(trace, "Sub-integration") || !strings.Contains(trace, "→ exp(x)*2*x") {
		t.Errorf("the transformed integrand is not shown as a sub-integration:\n%s", trace)
	}
}

// F8: a route that records no step is still named, with its verification.
func TestSilentRouteGetsARouteSummaryDucgu(t *testing.T) {
	for _, expr := range []string{"x^2", "x^5", "(3*x-2)^4", "(2*x+1)^5"} {
		trace, _ := richTrace(t, expr, false)
		if !strings.Contains(trace, "Route Summary") || !strings.Contains(trace, "This route recorded no intermediate steps.") {
			t.Errorf("%s: no route summary:\n%s", expr, trace)
		}
	}
	trace, _ := richTrace(t, "1/(x^3-1)", false)
	if strings.Contains(trace, "Route Summary") {
		t.Errorf("a traced route must not also get a summary:\n%s", trace)
	}
}

// F9: progress lines and unchanged pipeline stages are debug-level.
func TestDebugLevelOwnsProgressAndNoOpStagesDucgu(t *testing.T) {
	out := captureStdout(t, func() { NewConsoleTracer().Progress("factoring") })
	if out != "" {
		t.Errorf("default level printed progress %q", out)
	}
	out = captureStdout(t, func() { NewDebugConsoleTracer().Progress("factoring") })
	if !strings.Contains(out, "⏳ factoring") {
		t.Errorf("debug level dropped progress %q", out)
	}
	x := NewPolyVar("x")
	noop := NewRationalFunc(x, x.Add(polyOne))
	two := NewPolyConst(big.NewRat(2, 1))
	changing := &RationalFunc{Num: two.Mul(x), Den: two.Mul(x.Add(polyOne))}
	for _, tc := range []struct {
		r             *RationalFunc
		debug         bool
		wantUnchanged bool
		maxStages     int
	}{
		{noop, false, true, 3},
		{changing, false, false, 5},
		{noop, true, false, 8},
	} {
		tr := NewConsoleTracer()
		tr.debug = tc.debug
		out := captureStdout(t, func() { SimplifyCASRationalWithTracer(tc.r, nil, tr, "") })
		stages := strings.Count(out, ":\n")
		if tc.wantUnchanged != strings.Contains(out, "Unchanged by every stage") || stages > tc.maxStages {
			t.Errorf("%v debug=%v: %d stages, output:\n%s", tc.r, tc.debug, stages, out)
		}
	}
	if out := captureStdout(t, func() { SimplifyCASRationalWithTracer(rationalZero, nil, NewConsoleTracer(), "") }); out != "" {
		t.Errorf("an empty pipeline printed:\n%s", out)
	}
	trace, _ := richTrace(t, "1/(x^3-1)", false)
	if strings.Contains(trace, "⏳") {
		t.Errorf("default trace has progress lines:\n%s", trace)
	}
	debugTrace, _ := richTrace(t, "1/(x^3-1)", true)
	if !strings.Contains(debugTrace, "⏳") {
		t.Errorf("debug trace lost progress lines:\n%s", debugTrace)
	}
	for _, tc := range []struct{ expr, answer, want string }{
		{"1/x", "log(x)", "a radical-free tower"},
		{"x/(x^2+1)", "(1/2)*log(x^2+1)", "a radical-free tower"},
		{"1/sqrt(x)", "2*sqrt(x)", "Kummer-independent square-root tower"},
		{"x^(1/4)", "(4/5)*x^(5/4)", "a radical extension tower"},
		{"x", "(x^2)^(1/2)*x/2", "Kummer-independent square-root tower"},
	} {
		if got := exactFieldCertificateTower(tc.expr, tc.answer); got != tc.want {
			t.Errorf("%s / %s: tower %q, want %q", tc.expr, tc.answer, got, tc.want)
		}
	}
}
