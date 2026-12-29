package polynomial

import (
	"errors"
	"fmt"
	"strings"
	"testing"
)

// docs/risch_implementation_gaps_report.md: proofs the exact core already had, or declines it
// already knew, that the public result did not carry.
//   - Ferratica-5dyme: the residue criterion of the hyperexponential case (Theorem 5.6.1(ii)).
//   - Ferratica-37wae: the certified Theorem 5.9.1 obstruction over a conic.
//   - Ferratica-91xpl: a residue witness at a pole free of the builder's constants.
//   - Ferratica-uyrl1: a residue PRS that stops at its work budget is a decline.

type gapVerdictCase struct {
	integrand string
	reason    []string // substrings of the published proof
	note      string
}

func requireProvedVerdict(t *testing.T, cases []gapVerdictCase) {
	t.Helper()
	for _, tc := range cases {
		got, err := IntegrateString(tc.integrand, "x")
		if err != nil {
			t.Errorf("%s (%s): %v", tc.integrand, tc.note, err)
			continue
		}
		if got != nonElementaryText {
			t.Errorf("%s (%s): got %q, want the proved verdict", tc.integrand, tc.note, got)
			continue
		}
		outcome, err := IntegrateExpr(tc.integrand, "x", DefaultIntegrateOptions())
		if err != nil || outcome == nil || outcome.Certificate == nil || outcome.ExactResult == nil {
			t.Errorf("%s (%s): outcome %+v, err %v", tc.integrand, tc.note, outcome, err)
			continue
		}
		if outcome.Status != IntegrationStatusNonElementary || outcome.Semantics != IntegrationSemanticProvedNonElementary {
			t.Errorf("%s (%s): status %s, semantics %s", tc.integrand, tc.note, outcome.Status, outcome.Semantics)
		}
		for _, want := range tc.reason {
			if !strings.Contains(outcome.Certificate.Reason, want) {
				t.Errorf("%s (%s): published reason %q lacks %q", tc.integrand, tc.note, outcome.Certificate.Reason, want)
			}
		}
		if outcome.ExactResult.NonElementaryReason != outcome.Certificate.Reason {
			t.Errorf("%s (%s): exact reason %q differs from the certificate's", tc.integrand, tc.note, outcome.ExactResult.NonElementaryReason)
		}
	}
}

func TestHyperexpResidueCriterionVerdictShipped5dyme(t *testing.T) {
	residue := []string{"Theorem 5.6.1(ii)"}
	requireProvedVerdict(t, []gapVerdictCase{
		{"2*exp(x)/((1+x)*(exp(x)^2+4*exp(x)-1))", residue, "the reported case: residues 1/((1+x)*(r+2))"},
		{"exp(x)/((x+1)*(exp(x)+1))", residue, "one normal pole, residue 1/(x+1)"},
		{"1/((x+1)*(exp(x)+1))", residue, "residue -1/(x+1)"},
		{"exp(x)/((x^2+1)*(exp(2*x)+3))", residue, "quadratic pole in exp(x)"},
		{"exp(x)/((x+1)*exp(x)+1)^2", residue, "Hermite reduction first"},
		{"1/((x+1)*(exp(x)+1))+1/x", residue, "an elementary summand beside it"},
		{"exp(x)*log(x)/(exp(x)+x)", residue, "exponential over a logarithm"},
	})
}

// The verdict replaces only "Undecided": elementary integrals and certified special-function
// answers of the same shapes are unchanged.
func TestHyperexpVerdictsKeepAnswers5dyme37wae(t *testing.T) {
	for _, tc := range []struct{ integrand, want string }{
		{"exp(x)/(exp(x)+1)", "log("},
		{"x*exp(x)/(exp(x)+1)^2", "log("},
		{"exp(x)/x", "Ei("},
		{"exp(x)/(x+1)^2", "Ei("},
		{"exp(x)*sqrt(x)", "Hypergeometric1F1("},
		{"x*exp(x)*sqrt(1+x^2)+exp(x)*(1+2*x^2)/sqrt(1+x^2)", "sqrt(x^2 + 1)*x*exp(x)"},
	} {
		got, err := IntegrateString(tc.integrand, "x")
		if err != nil {
			t.Errorf("%s: %v", tc.integrand, err)
			continue
		}
		if !strings.Contains(got, tc.want) || isNonElementaryOutputString(got) {
			t.Errorf("%s: got %q, want an answer containing %q", tc.integrand, got, tc.want)
		}
	}
}

// Theorem 5.6.1 is about a SIMPLE fraction. A denominator that keeps the special factor t (the
// special-pole split failed) carries no proof.
func TestResidueCriterionCertNeedsNormalDenominator5dyme(t *testing.T) {
	cert := newNoSolution("ResidueReduce", "Theorem 5.6.1(ii)", "r_n is not a constant")
	tVar := NewPolyOverFieldVar("t")
	normal := tVar.Add(NewPolyOverFieldConst(rationalOne))
	if residueCriterionCertOnNormalPart(cert, normal) != cert {
		t.Error("t + 1 is normal: the certificate must be kept")
	}
	if residueCriterionCertOnNormalPart(cert, tVar.Mul(normal)) != nil {
		t.Error("t*(t + 1) keeps the special factor t: the certificate must be dropped")
	}
	if residueCriterionCertOnNormalPart(nil, normal) != nil || residueCriterionCertOnNormalPart(cert, nil) != nil {
		t.Error("a missing certificate or denominator proves nothing")
	}
}

func TestHyperexpConicObstructionShipped37wae(t *testing.T) {
	proof := []string{"Theorem 5.9.1", quadraticSplitNoSolutionStep}
	requireProvedVerdict(t, []gapVerdictCase{
		{"exp(x)/sqrt(1-x^2)", proof, "the reported case: Dv + v = 1/s over s^2 = 1 - x^2"},
		{"exp(x)*sqrt(1+x^2)", proof, "radicand of even degree"},
		{"exp(2*x)/sqrt(x^2+4)", proof, "another rate and conic"},
	})
}

func TestConstantFreePoleWitnessShipped91xpl(t *testing.T) {
	witness := []string{"Theorem 5.6.1(ii)", "does not involve the locally constant terms"}
	requireProvedVerdict(t, []gapVerdictCase{
		{"1/((x+1)*log(x))+1/((x+1)*log(2*x^2))+1/((x+1)*log(3*x^3))", witness, "the reported case: residue x/(x+1) at log(x) = 0"},
		{"1/((x+2)*log(x))+1/(x*log(5*x^2))+1/((x+1)*log(7*x^3))", witness, "other constants and cofactors"},
		{"x/((x^2+1)*log(x))+1/((x+1)*log(2*x^2))+1/((x+1)*log(3*x^3))", witness, "quadratic cofactor at the witness pole"},
	})
}

// No witness: the constant-free pole has a constant residue, or a pole could meet it at a value the
// constant may take (log(x^2) - 2*log(x) may vanish), or there is no constant-free pole.
func TestConstantFreePoleWitnessDeclines91xpl(t *testing.T) {
	for _, tc := range []struct{ integrand, note string }{
		{"1/(x*log(x))+1/((x+1)*log(2*x^2))+1/((x+1)*log(3*x^3))", "residue 1 at log(x) = 0"},
		{"1/((x+1)*log(x))+1/((x+1)*log(x^2))+1/((x+1)*log(3*x^3))", "a may-vanish constant in the coprimality condition"},
		{"(1+x*log(x^2))/(x*log(x))", "elementary where the constant is 0"},
	} {
		opts := DefaultIntegrateOptions()
		core, err := integrateExprExactCore(tc.integrand, "x", opts, nil)
		if err != nil || core == nil || core.Result == nil {
			t.Fatalf("%s: exact core %v", tc.integrand, err)
		}
		if core.Result.residueCriterionProof != "" {
			t.Errorf("%s (%s): proof %q", tc.integrand, tc.note, core.Result.residueCriterionProof)
		}
		outcome, err := IntegrateExpr(tc.integrand, "x", DefaultIntegrateOptions())
		if err != nil || outcome == nil {
			t.Fatalf("%s: %v", tc.integrand, err)
		}
		if outcome.Semantics == IntegrationSemanticProvedNonElementary {
			t.Errorf("%s (%s): shipped a proved verdict", tc.integrand, tc.note)
		}
	}
}

func TestProvablyNonzeroAtConstantValues91xpl(t *testing.T) {
	reg := NewParameterRegistry()
	reg.builder = map[string]bool{"c1": true, "c2": true, "c0": true}
	reg.values = map[string]dependentLogConstantClass{
		"c1": dependentLogConstantTranscendental,
		"c2": dependentLogConstantTranscendental,
		"c0": dependentLogConstantMayVanish,
	}
	constants := []string{"c0", "c1", "c2"}
	v := func(name string) *PolyMV { return NewPolyVar(name) }
	one := polyOne
	for _, tc := range []struct {
		p    *PolyMV
		want bool
		note string
	}{
		{v("c1").Mul(v("c2")), true, "a power product of transcendental constants"},
		{v("x").Add(one).Mul(v("c1")).Mul(v("c2")), true, "times a nonzero element free of constants"},
		{v("c1").Mul(v("c1")).Add(one), true, "a polynomial in one transcendental constant"},
		{v("x").Mul(v("c1").Sub(v("c2"))).Add(v("c1")), true, "one coefficient in x is decided"},
		{v("c1").Sub(v("c2")), false, "two constants may be equal"},
		{v("c1").Mul(v("c2")).Add(one), false, "two constants may be related"},
		{v("c0"), false, "a may-vanish constant"},
		{v("c1").Mul(v("c0")), false, "a may-vanish factor"},
		{v("q"), true, "free of constants and nonzero"},
	} {
		if got := provablyNonzeroAtConstantValues(tc.p, constants, reg); got != tc.want {
			t.Errorf("%v (%s): got %v, want %v", tc.p, tc.note, got, tc.want)
		}
	}
	if provablyNonzeroAtConstantValues(nil, constants, reg) {
		t.Error("nil is not nonzero")
	}
}

// RUBI 6.1.1 line 176 and its cosine sibling: both subresultant presentations of the residue box
// stop at the coefficient-work guard. That is a decline, so the request ends "Undecided" with no
// error (before: "integration error: ... ResidueReduce failed").
func TestResidueBudgetOverrunIsUndecidedUyrl1(t *testing.T) {
	params := []string{"a", "b", "c", "d", "e", "f"}
	for _, integrand := range []string{
		"1/((c+d*x)^2*(a+b*sinh(e+f*x))^2)",
		"1/((c+d*x)^2*(a+b*cosh(e+f*x))^2)",
	} {
		got, err := IntegrateStringWithParams(integrand, "x", params)
		if err != nil {
			t.Errorf("%s: %v", integrand, err)
			continue
		}
		if got != UndecidedIntegralText {
			t.Errorf("%s: got %q, want %q", integrand, got, UndecidedIntegralText)
		}
	}
}

// Only a work-budget overrun is a decline. Any other failure of the residue box stays a hard error.
func TestResidueReduceFailureClassesUyrl1(t *testing.T) {
	old := residueReduceHyperexpFn
	defer func() { residueReduceHyperexpFn = old }()
	run := func(cause error) error {
		residueReduceHyperexpFn = func(a, d *PolyOverField, D *DiffOperator, tracers ...Tracer) ([]LogPart, bool, *NoSolutionCertificate, error) {
			return nil, false, nil, cause
		}
		field := createTestHyperexpField("t")
		fDen := NewPolyOverFieldMonomial("t", rationalOne, 2).Add(NewPolyOverFieldConst(rationalOne))
		_, err := IntegrateHyperexponential(NewPolyOverFieldConst(rationalOne), fDen, field, "t")
		return err
	}
	budget := residueReducePRSFailure(
		fmt.Errorf("field: %w", errPolynomialCoefficientWorkBudget),
		fmt.Errorf("domain: %w", errPolynomialCoefficientWorkBudget))
	err := run(budget)
	if err == nil || !errors.Is(err, ErrRischDEUndecided) || !errors.Is(err, errPolynomialCoefficientWorkBudget) {
		t.Errorf("budget overrun: %v; want a decline that keeps its cause", err)
	}
	if _, ok := undecidedTopLevelResult(err); !ok {
		t.Error("budget overrun: the top-level call must read it as undecided")
	}
	err = run(errors.New("forced arithmetic failure"))
	if err == nil || errors.Is(err, ErrRischDEUndecided) {
		t.Errorf("arithmetic failure: %v; want a hard error", err)
	}
}

// With a logarithm or another exponential below t the core's Theorem 5.9.1 certificate is shipped only
// when the tower has no builder constant (hyperexpPolynomialProofFor): log(x^2) - 2*log(x) is one, locally
// constant and 0 for Re x > 0, and there the first two integrands have the antiderivatives x^x and
// exp(x)*log(x).
func TestHyperexpObstructionOverABuilderConstantNotShipped37wae(t *testing.T) {
	for _, integrand := range []string{
		"x^x*(log(x^2)/2+1)",
		"exp(x)*log(x^2)/2+exp(x)/x+(log(x^2)-2*log(x))*exp(x)/x",
	} {
		core, err := integrateExprExactCore(integrand, "x", DefaultIntegrateOptions(), nil)
		if err != nil || core == nil || core.Result == nil {
			t.Fatalf("%s: exact core %v", integrand, err)
		}
		if core.Result.residueCriterionProof != "" {
			t.Errorf("%s: proof recorded over a builder constant: %q", integrand, core.Result.residueCriterionProof)
		}
	}
}

// Without a builder constant the certificate is a statement about the tower itself
// (Ferratica-zm7jq). By hand: x^x*log(x) = D(x^x) - x^x, and x^x has no elementary integral (Dv +
// (log(x)+1)*v = 1 has no solution); D(v) + exp(x)*v = 1 has none either; D(v) + v = sqrt(1+log(x)^2)
// needs v = w*sqrt(1+log(x)^2) with (1+t^2)*(Dw+w) + t*w/x = 1+t^2, t = log(x), impossible by degree in t; and
// exp(x)*log(x) = D(exp(x)*log(x)) - exp(x)/x, the exponential integral.
func TestHyperexpObstructionOverIndependentMonomialsIsShipped(t *testing.T) {
	for _, integrand := range []string{
		"x^x*log(x)",
		"exp(exp(x))+log(x)",
		"exp(x)*sqrt(1+log(x)^2)",
		"x*exp(2*x)+exp(x)*log(x)",
	} {
		core, err := integrateExprExactCore(integrand, "x", DefaultIntegrateOptions(), nil)
		if err != nil || core == nil || core.Result == nil {
			t.Fatalf("%s: exact core %v", integrand, err)
		}
		if core.Result.residueCriterionProof == "" {
			t.Errorf("%s: the core's proof was not recorded", integrand)
		}
	}
}
