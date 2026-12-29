package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// Ferratica-i4zj5: the failed residue criterion of the primitive case (Bronstein Thm 5.6.1(ii),
// printed p.149; ResidueReduce, p.153) is shipped as the verdict when it holds at the values of the
// integrand's constants (residue_criterion_verdict.go). Before, it was shown by steps mode only, and
// RUBI 3.2.1 lines 75-86 printed "Undecided" although steps mode printed "Proved not elementary".

const nonElementaryText = "Non-elementary integral"

type residueVerdictCase struct {
	integrand string
	params    []string
	note      string
}

// The criterion fails and the proof holds: no constant, a constant whose values are transcendental
// (log 2, log h), and a may-vanish constant where the criterion fails at 0 as well. Every one printed
// "Undecided" before this bead.
var residueVerdictProved = []residueVerdictCase{
	{"1/((x+1)*log(x))", nil, "purely logarithmic fast path, no constant"},
	{"x/((x^2+1)*log(x))", nil, "irreducible quadratic cofactor"},
	{"1/((x+1)*log(x)^2)", nil, "Hermite reduction first"},
	{"(x+2)/((x+1)*log(x+3))", nil, "shifted log argument"},
	{"(x*log(x)+1)/((x+1)*log(x))", nil, "not proper in log(x): IntegratePrimitive (integratePrimitiveWrapper)"},
	{"1/((x+1)*log(log(x)))", nil, "two-level tower"},
	{"1/((x+h)*log(k*x))", []string{"h", "k"}, "parameters"},
	{"1/((x+1)*log(x))+1/((x+1)*log(2*x^2))", nil, "c = log(2*x^2) - 2*log(x), transcendental (K = 2)"},
	{"log(x)/((x+1)*log(h*x^2))", []string{"h"}, "c = log(h*x^2) - 2*log(x), transcendental (K = h, a parameter)"},
	{"1/((x+1)*log(x))+1/((x+1)*log(x^2))", nil, "c = log(x^2) - 2*log(x) may vanish; the criterion fails at c = 0 too"},
}

func TestResidueCriterionVerdictShippedI4zj5(t *testing.T) {
	for _, tc := range residueVerdictProved {
		got, err := IntegrateStringWithParams(tc.integrand, "x", tc.params)
		if err != nil {
			t.Errorf("%s (%s): %v", tc.integrand, tc.note, err)
			continue
		}
		if got != nonElementaryText {
			t.Errorf("%s (%s): got %q, want the proved verdict", tc.integrand, tc.note, got)
			continue
		}
		opts := DefaultIntegrateOptions()
		opts.Params = tc.params
		outcome, err := IntegrateExpr(tc.integrand, "x", opts)
		if err != nil || outcome == nil || outcome.Certificate == nil || outcome.ExactResult == nil {
			t.Errorf("%s (%s): outcome %+v, err %v", tc.integrand, tc.note, outcome, err)
			continue
		}
		if !strings.Contains(outcome.Certificate.Reason, "Theorem 5.6.1(ii)") ||
			outcome.ExactResult.NonElementaryReason != outcome.Certificate.Reason {
			t.Errorf("%s (%s): certificate reason %q, exact reason %q; want the residue criterion's proof",
				tc.integrand, tc.note, outcome.Certificate.Reason, outcome.ExactResult.NonElementaryReason)
		}
		if strings.Contains(tc.note, "may vanish") && !strings.Contains(outcome.Certificate.Reason, "fails also where") {
			t.Errorf("%s: the may-vanish proof must say it was checked at c = 0: %q", tc.integrand, outcome.Certificate.Reason)
		}
	}
}

// The exact core finds the criterion failed but the proof is not known to hold, so nothing is shipped.
// (1 + x*log(x^2))/(x*log(x)) builds as (1 + x*t)/(x*(t/2 + c)): for generic c the criterion fails, but
// at c = 0 (Re x > 0) the integral is log(log(x)) + 2*x, so a proof would be false there. Two
// dependent-log constants may be related (log 6 = log 2 + log 3), so they decline too, unless a pole
// free of the constants proves the verdict (residue_criterion_pole_witness.go, Ferratica-91xpl).
func TestResidueCriterionVerdictDeclinesI4zj5(t *testing.T) {
	for _, tc := range []residueVerdictCase{
		{"(1+x*log(x^2))/(x*log(x))", nil, "may-vanish constant, elementary at c = 0"},
		{"1/(x*log(x))+1/((x+1)*log(2*x^2))+1/((x+1)*log(3*x^3))", nil, "two dependent-log constants, no constant-free pole with a varying residue (91xpl)"},
	} {
		opts := DefaultIntegrateOptions()
		opts.Params = tc.params
		core, err := integrateExprExactCore(tc.integrand, "x", opts, nil)
		if err != nil || core == nil || core.Result == nil {
			t.Fatalf("%s: exact core %v", tc.integrand, err)
		}
		if core.Result.IsElementary || core.Result.NonElementaryCertificate == nil {
			t.Fatalf("%s (%s): the residue criterion must fail here (the case is about declining its proof)", tc.integrand, tc.note)
		}
		if core.Result.residueCriterionProof != "" {
			t.Errorf("%s (%s): proof %q kept for constants whose values are not known", tc.integrand, tc.note, core.Result.residueCriterionProof)
		}
		got, err := IntegrateStringWithParams(tc.integrand, "x", tc.params)
		if err != nil {
			t.Fatalf("%s: %v", tc.integrand, err)
		}
		if got == nonElementaryText {
			t.Errorf("%s (%s): printed the proved verdict", tc.integrand, tc.note)
		}
	}
}

// The proof is shipped only at the end of the request. The derivative-divides and exp-Gamma routes
// decline over a proved verdict on purpose, so a proof shipped by the core itself replaced their
// certified answers with the verdict text.
func TestResidueCriterionVerdictKeepsSpecialAnswersI4zj5(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		params    []string
		want      string
	}{
		{"x/log(x)", nil, "Ei("},
		{"1/(a+b*log(c*x^n))", []string{"a", "b", "c", "n"}, "Ei("},
		{"1/(2+3*log(5*x))", nil, "Ei("},
		{"x^2/log(x)", nil, "Ei("},
		{"1/log(x)", nil, "li("},
	} {
		got, err := IntegrateStringWithParams(tc.integrand, "x", tc.params)
		if err != nil {
			t.Errorf("%s: %v", tc.integrand, err)
			continue
		}
		if !strings.Contains(got, tc.want) || isNonElementaryOutputString(got) {
			t.Errorf("%s: got %q, want the certified %s...) answer", tc.integrand, got, tc.want)
		}
	}
}

func TestRecordedResidueCriterionVerdictOnlyReplacesUndecidedI4zj5(t *testing.T) {
	const expr, integrand, proof = "1/((x+1)*log(x))", "1/((x+1)*log(x))", "ResidueReduce: r_n is not a constant (Theorem 5.6.1(ii))"
	withRecord := func(params []string, alias string) *IntegrateOptions {
		opts := DefaultIntegrateOptions()
		opts.Params = params
		opts.eulerAlias = alias
		return opts
	}
	core := &IntegrationResult{IsElementary: false, residueCriterionProof: proof}
	undecided := func() *IntegrationOutcome {
		return &IntegrationOutcome{Expr: expr, Variable: "x", Formatted: nonElementaryText, Status: IntegrationStatusUnsupported,
			Semantics: IntegrationSemanticUnsupported, ExactResult: &IntegrationResult{}}
	}

	opts := withRecord([]string{"b", "a"}, "")
	opts.routeWorkContext().recordResidueCriterionProof(residueCriterionProofKey(integrand, "x", opts), core, "primitive-risch")

	in := undecided()
	out := withRecordedResidueCriterionVerdict(expr, integrand, "x", opts, in)
	if out == in || out.Formatted != nonElementaryText || out.Status != IntegrationStatusNonElementary ||
		out.Semantics != IntegrationSemanticProvedNonElementary || out.ExactResult.NonElementaryReason != proof ||
		out.Certificate == nil || out.Certificate.Engine != "exact-core" || out.Certificate.Reason != proof {
		t.Fatalf("undecided outcome with a recorded proof: got %+v", out)
	}
	if in.Status != IntegrationStatusUnsupported || in.ExactResult.NonElementaryReason != "" || in.Certificate != nil {
		t.Fatal("the input outcome was modified")
	}
	if core.NonElementaryReason != "" {
		t.Fatal("the recorded core result was modified")
	}
	if got := withRecordedResidueCriterionVerdict(expr, integrand, "x", opts, nil); got == nil || got.Expr != expr ||
		got.Semantics != IntegrationSemanticProvedNonElementary {
		t.Fatalf("no outcome at all with a recorded proof: got %+v", got)
	}

	// Outcomes that are left as they are.
	answer := &IntegrationOutcome{Formatted: "Ei(2*log(x))", Status: IntegrationStatusSuccess}
	proved := &IntegrationOutcome{Formatted: nonElementaryText, Status: IntegrationStatusNonElementary,
		Semantics: IntegrationSemanticProvedNonElementary, ExactResult: &IntegrationResult{NonElementaryReason: "another proof"}}
	abelian := &IntegrationOutcome{Formatted: nonElementaryText, Status: IntegrationStatusNonElementary,
		Semantics: IntegrationSemanticCertifiedAbelianIntegral, ExactResult: &IntegrationResult{}}
	for name, o := range map[string]*IntegrationOutcome{"an answer": answer, "another proof": proved, "an abelian integral": abelian} {
		if got := withRecordedResidueCriterionVerdict(expr, integrand, "x", opts, o); got != o {
			t.Errorf("%s was replaced: %+v", name, got)
		}
	}

	// The record names one integrand: another text, variable, set of declared parameters or reading of e
	// finds nothing. The order of the parameters does not matter.
	for name, o := range map[string]*IntegrateOptions{
		"other parameters": withRecord([]string{"a"}, ""),
		"an e alias":       withRecord([]string{"a", "b"}, "ee"),
	} {
		o.routeWork = opts.routeWork
		in := undecided()
		if got := withRecordedResidueCriterionVerdict(expr, integrand, "x", o, in); got != in {
			t.Errorf("%s: the recorded proof was used", name)
		}
	}
	in = undecided()
	if got := withRecordedResidueCriterionVerdict(expr, "1/((x+2)*log(x))", "x", opts, in); got != in {
		t.Error("another integrand: the recorded proof was used")
	}
	if got := withRecordedResidueCriterionVerdict(expr, integrand, "y", opts, in); got != in {
		t.Error("another variable: the recorded proof was used")
	}
	sameParams := withRecord([]string{"a", "b"}, "")
	sameParams.routeWork = opts.routeWork
	if got := withRecordedResidueCriterionVerdict(expr, integrand, "x", sameParams, undecided()); got.Semantics != IntegrationSemanticProvedNonElementary {
		t.Error("the same parameters in another order: the recorded proof was not found")
	}

	// Nothing is recorded for an elementary result or a result without a proof.
	fresh := DefaultIntegrateOptions()
	key := residueCriterionProofKey(integrand, "x", fresh)
	fresh.routeWorkContext().recordResidueCriterionProof(key, &IntegrationResult{IsElementary: true, residueCriterionProof: proof}, "m")
	fresh.routeWorkContext().recordResidueCriterionProof(key, &IntegrationResult{}, "m")
	if _, ok := fresh.routeWorkContext().residueCriterionProofRecordFor(key); ok {
		t.Error("recorded a result that proves nothing")
	}
}

// The purely logarithmic fast path is HermiteReduce + ResidueReduce, taken by non-faithful runs; it must
// keep the certificate and the proof as integratePrimitiveWrapper does (before this bead it called the
// uncertified ResidueReduce, and the core's verdict never reached the request).
func TestPurelyLogarithmicFastPathKeepsTheProofI4zj5(t *testing.T) {
	field := NewDifferentialField("x")
	if err := field.AddLogExtension(mustParseRational(t, "x"), "t1"); err != nil {
		t.Fatal(err)
	}
	field.SyncDerivationFromExtensions()
	field.FreeParameters = NewParameterRegistry()
	num := NewPolyOverFieldConst(rationalOne)
	den := NewPolyOverFieldMonomial("t1", mustParseRational(t, "x + 1"), 1)
	result, err := IntegratePurelyLogarithmic(num, den, field, "t1")
	if err != nil || result == nil {
		t.Fatalf("IntegratePurelyLogarithmic: %v", err)
	}
	if result.IsElementary || result.NonElementaryCertificate == nil ||
		!strings.Contains(result.residueCriterionProof, "Theorem 5.6.1(ii)") {
		t.Fatalf("1/((x+1)*log(x)): elementary %v, certificate %v, proof %q", result.IsElementary, result.NonElementaryCertificate, result.residueCriterionProof)
	}
}

// residueCriterionProofFor declines a field it cannot decide: no certificate, no parameter registry, an
// unknown symbol, or radicals that are not proved to define a field. Over a certified radical tower the
// certificate stands (Ferratica-uj1wd): there it reaches this function only from the exact reduction
// modulo the radicals (functionResidueReduce) or for an h no radical reaches (residueCertificateInField).
func TestResidueCriterionProofForDeclinesI4zj5(t *testing.T) {
	cert := &NoSolutionCertificate{Step: "ResidueReduce (Bronstein p.153)", Theorem: "Theorem 5.6.1(ii), p.149", Statement: "r_n is not a constant"}
	num := NewPolyOverFieldConst(rationalOne)
	logField := NewDifferentialField("x")
	if err := logField.AddLogExtension(mustParseRational(t, "x"), "t1"); err != nil {
		t.Fatal(err)
	}
	logField.SyncDerivationFromExtensions()
	den := NewPolyOverFieldMonomial("t1", mustParseRational(t, "x + 1"), 1)
	if got := residueCriterionProofFor(num, den, logField.DerivOp, logField, cert); got != "" {
		t.Errorf("no parameter registry: got %q", got)
	}
	logField.FreeParameters = NewParameterRegistry()
	if got := residueCriterionProofFor(num, den, logField.DerivOp, logField, nil); got != "" {
		t.Errorf("no certificate: got %q", got)
	}
	if got := residueCriterionProofFor(num, den, logField.DerivOp, logField, cert); got != cert.String() {
		t.Errorf("a purely transcendental tower with no constant: got %q, want the certificate", got)
	}
	unknown := NewPolyOverFieldMonomial("t1", mustParseRational(t, "x + w"), 1)
	if got := residueCriterionProofFor(num, unknown, logField.DerivOp, logField, cert); got != "" {
		t.Errorf("a symbol that is no parameter and no registered constant: got %q", got)
	}

	algebraic := tower8rv3v(t, towerStep8rv3v{name: "y1", relation: "x + 1", degree: 2}, towerStep8rv3v{name: "t2", deriv: "1/(x*y1)"})
	algebraic.FreeParameters = NewParameterRegistry()
	algDen := NewPolyOverFieldMonomial("t2", mustParseRational(t, "x + 1"), 1)
	// 1/((x+1)*t2) has the residue x*y1/(x+1)^2 at t2 = 0, which is not a constant.
	if got := residueCriterionProofFor(num, algDen, algebraic.DerivOp, algebraic, cert); got != cert.String() {
		t.Errorf("a certified radical tower: got %q, want the certificate", got)
	}
	// y1^2 = x and y2^2 = 4*x: y2 = 2*y1 or -2*y1, so the two relations do not define a field.
	dependent := tower8rv3v(t, towerStep8rv3v{name: "y1", relation: "x", degree: 2}, towerStep8rv3v{name: "y2", relation: "4*x", degree: 2},
		towerStep8rv3v{name: "t3", deriv: "1/(x*y1*y2)"})
	dependent.FreeParameters = NewParameterRegistry()
	depDen := NewPolyOverFieldMonomial("t3", mustParseRational(t, "x + 1"), 1)
	if RadicalTowerIsCertifiedField(dependent) {
		t.Fatal("y1^2 = x, y2^2 = 4*x was certified as a field")
	}
	if got := residueCriterionProofFor(num, depDen, dependent.DerivOp, dependent, cert); got != "" {
		t.Errorf("radicals that do not define a field: got %q", got)
	}
}

// The class of a dependent-log constant c = log(a) - sum r_i t_i, from exp(c) = K: K = 1 may vanish, K in
// Q\{1} or a non-constant rational function of the declared parameters is transcendental, anything else
// is unknown (builder.go, classifyDependentLogConstant).
func TestDependentLogConstantClassesI4zj5(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		params    []string
		want      dependentLogConstantClass
	}{
		{"log(x)+log(x^2)", nil, dependentLogConstantMayVanish},
		{"log(x)+log(2*x^2)", nil, dependentLogConstantTranscendental},
		{"log(x)+log(h*x^2)", []string{"h"}, dependentLogConstantTranscendental},
		{"log(x)+log((h+k)/k*x^3)", []string{"h", "k"}, dependentLogConstantTranscendental},
		{"log(x)+log(pi*x^2)", nil, dependentLogConstantUnknown},
	} {
		parsed, errs := parser.Parse(tc.integrand)
		if len(errs) > 0 {
			t.Fatalf("parse %s: %v", tc.integrand, errs)
		}
		builder := newIntegrationServiceBuilder(parsed, "x", tc.params)
		if _, err := builder.BuildNormalized(parsed); err != nil {
			t.Fatalf("%s: build: %v", tc.integrand, err)
		}
		reg := builder.Field.FreeParameters
		var classes []dependentLogConstantClass
		for name := range reg.builder {
			if class, ok := reg.dependentLogConstantClassOf(name); ok {
				classes = append(classes, class)
			}
		}
		if len(classes) != 1 || classes[0] != tc.want {
			t.Errorf("%s: dependent-log constant classes %v, want exactly [%v]", tc.integrand, classes, tc.want)
		}
	}
}

// RUBI 3.2.1 (RUBI: Unintegrable): one row of each shape of lines 75-83, the fastest; 84-86 are
// TestLogQuotientPowerRowsFinish90ddx. All twelve lines 75-86 printed "Undecided" before this bead and
// print the verdict after it (family screen, 1-12 s per row).
func TestRubi321LogQuotientRowsProvedI4zj5(t *testing.T) {
	params := []string{"A", "B", "a", "b", "c", "d", "e", "f", "g", "n"}
	for _, integrand := range []string{
		"(f+g*x)^2/(A+B*log(e*((a+b*x)/(c+d*x))^n))",   // line 75
		"1/(A+B*log(e*((a+b*x)/(c+d*x))^n))",           // line 77
		"1/((f+g*x)*(A+B*log(e*((a+b*x)/(c+d*x))^n)))", // line 78
		"1/(A+B*log(e*((a+b*x)/(c+d*x))^n))^2",         // line 83
	} {
		start := time.Now()
		got, err := IntegrateStringWithParams(integrand, "x", params)
		t.Logf("%s: %v", integrand, time.Since(start).Round(time.Millisecond))
		if err != nil {
			t.Errorf("%s: %v", integrand, err)
			continue
		}
		if got != nonElementaryText {
			t.Errorf("%s: got %q, want the proved verdict (RUBI: Unintegrable)", integrand, got)
		}
	}
}
