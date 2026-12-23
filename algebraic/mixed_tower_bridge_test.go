package algebraic

import (
	"errors"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-6nbz4. These tests replace the registered mixed-tower integrator for their
// duration, which only a test inside the package can undo; they do not run in parallel.

// withDecliningMixedTowerIntegrator makes the curve stage decline every integrand, counting the calls.
func withDecliningMixedTowerIntegrator(t *testing.T) *int {
	t.Helper()
	calls := new(int)
	polynomial.RegisterMixedTowerIntegrator(func(_, _, _ *polynomial.PolyOverField, _, _ string, _ *polynomial.DiffOperator,
		_ *polynomial.DifferentialField, _ polynomial.Tracer) (*polynomial.IntegrationResult, bool) {
		*calls++
		return nil, false
	})
	t.Cleanup(func() { polynomial.RegisterMixedTowerIntegrator(integrateMixedTowerFromPolynomial) })
	return calls
}

// When the curve stage declines, the existing algebraic call answers the reducible control
// (y2^2 = log(x), y3^2 = (x + y2)^2) as it did before, and that answer is now certified by exact
// differentiation in the tower ring: on both components, with the factorization of F as the witness
// that the tower is not a field. Before this check the public result was "unverified: skipped".
func TestNestedTowerLegacyAnswerIsCertifiedInTowerRing6nbz4(t *testing.T) {
	const (
		integrand = "sqrt(x^2+log(x)+2*x*sqrt(log(x)))/x"
		want      = "(((2/3)*log(x)^2 + (-2/3)*sqrt(log(x))*x*log(x) - x^2 + sqrt(log(x))*x)*sqrt(log(x) + x^2 + 2*sqrt(log(x))*x))/(log(x) - x^2)"
	)
	calls := withDecliningMixedTowerIntegrator(t)
	out, err := polynomial.IntegrateExpr(integrand, "x", polynomial.DefaultIntegrateOptions())
	if err != nil || out == nil {
		t.Fatalf("outcome %v, error %v", out, err)
	}
	if *calls == 0 {
		t.Fatalf("the curve stage was not asked first")
	}
	if out.Semantics != polynomial.IntegrationSemanticProvedElementary || !polynomial.AnswerVerified(out) {
		t.Fatalf("want a verified elementary answer, got status %v, semantics %v: %q", out.Status, out.Semantics, out.Formatted)
	}
	certified := false
	for _, e := range out.Trace {
		if e.Title == "Tower-ring certificate" && strings.Contains(e.Description, "REDUCIBLE") &&
			strings.Contains(e.Description, "checked by multiplying the factors out") {
			certified = true
		}
	}
	if !certified {
		t.Fatalf("no tower-ring certificate with the reducibility witness in the trace")
	}
	text, err := polynomial.IntegrateString(integrand, "x")
	if err != nil || text != want {
		t.Fatalf("answer changed: %q (err %v), want %q", text, err, want)
	}
}

// One request poses several integrands over the same tower (the whole integrand, then the summands of
// the routes around the core). After the first undecided curve call the stage is not asked again in
// that request, and the verdict the existing routes reach is unchanged.
func TestNestedTowerStageIsAskedOncePerUndecidedRequest6nbz4(t *testing.T) {
	primitive := "log((sqrt(x+sqrt(x+exp(x)))-x)/(sqrt(x+sqrt(x+exp(x)))+x))"
	d, err := polynomial.DiffPartialString(primitive, []string{"x"})
	if err != nil || d.Text == "" {
		t.Fatalf("d/dx %s: %q, error %v", primitive, d.Text, err)
	}
	calls := withDecliningMixedTowerIntegrator(t)
	out, err := polynomial.IntegrateExpr(d.Text, "x", polynomial.DefaultIntegrateOptions())
	if err != nil || out == nil {
		t.Fatalf("outcome %v, error %v", out, err)
	}
	if *calls != 1 {
		t.Fatalf("the curve stage was asked %d time(s) in one request, want 1", *calls)
	}
	if out.Semantics != polynomial.IntegrationSemanticProvedElementary || !polynomial.AnswerVerified(out) {
		t.Fatalf("the verdict changed: status %v, semantics %v: %q", out.Status, out.Semantics, out.Formatted)
	}
}

// Calls the bridge cannot use are declines: no panic, no result, and nothing that reads as a verdict.
// The curve's monomial must be a generator of the tower it is given; a name that is not one is named
// in the decline note.
// algebraicResultToPolynomial skips an arctan term it cannot convert, cuts an arcsin argument to its
// constant coefficient and reads a logarithm's argument unchecked, while the result keeps the
// certificate of the check made before the conversion. The bridge declines such a result.
func TestMixedTowerBridgeDeclinesResultsTheConversionWouldCut6nbz4(t *testing.T) {
	s := mgcNestedCurve(t, mgcLog, 1)
	y := s.el(nil, polynomial.NewRationalOne())
	half := mrRat(1, 2)
	for _, tc := range []struct {
		name string
		res  *IntegrationResult
		want string
	}{
		{"no result", nil, ""},
		{"a verdict has no terms to convert", &IntegrationResult{LogTerms: []LogTerm{{Coeff: half, IsArcsin: true}}}, ""},
		{"logarithm with its argument", &IntegrationResult{IsElementary: true, LogTerms: []LogTerm{{Coeff: half, Argument: y}}}, ""},
		{"arctan with its argument", &IntegrationResult{IsElementary: true, LogTerms: []LogTerm{{Coeff: half, Argument: y, IsArctan: true}}}, ""},
		{"arcsin", &IntegrationResult{IsElementary: true, LogTerms: []LogTerm{{Coeff: half, Argument: y}, {Coeff: half, Argument: y, IsArcsin: true}}},
			"term 2 is an arcsin"},
		{"arctan without an argument", &IntegrationResult{IsElementary: true, LogTerms: []LogTerm{{Coeff: half, IsArctan: true}}},
			"arctan term 1 has no argument"},
		{"logarithm without an argument", &IntegrationResult{IsElementary: true, LogTerms: []LogTerm{{Coeff: half}}},
			"logarithm 1 has no argument"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got := mixedTowerResultNotConvertedWhole(tc.res)
			if tc.want == "" && got != "" {
				t.Fatalf("a result the conversion carries whole was declined: %q", got)
			}
			if tc.want != "" && !strings.Contains(got, tc.want) {
				t.Fatalf("reason %q, want it to contain %q", got, tc.want)
			}
		})
	}
}

// On a general curve the Prop 2.9 verdict is drawn only by mixedGeneralCurveResultantVerdict, which
// re-checks f = g' + h first. IntegrateLogPart sees whatever its caller's reduction left, so on the
// quartic of sqrt(x + sqrt(x + log(x))) it must not return the typed proof, although the same
// integrand is proved non-elementary through the entry (TestMixedGeneralCurveOutcome_NonElementaryControls).
func TestIntegrateLogPartDrawsNoProp29VerdictOnGeneralCurve6nbz4(t *testing.T) {
	s := mgcNestedCurve(t, mgcLog, 1)
	_, err := IntegrateLogPart(mgcControl(s), s.basis(), s.D, s.field, nil)
	var nonElem *NonElementaryLogPartError
	if errors.As(err, &nonElem) && nonElem.MixedResultantCertificate != nil {
		t.Fatalf("IntegrateLogPart returned the Prop 2.9 proof on a general curve: %v", err)
	}
	res, ok := mixedGeneralCurveOutcome(mgcControl(s), s.basis(), s.D, s.field, nil)
	s.requireProp29("the entry still proves it", res, ok)
}

func TestMixedTowerBridgeDeclinesUnusableCalls6nbz4(t *testing.T) {
	if res, ok := integrateMixedTowerFromPolynomial(nil, nil, nil, "t1", "y9", nil, nil, nil); ok || res != nil {
		t.Fatalf("a call without a curve came back as (%v, %v)", res, ok)
	}
	if res, ok := mixedTowerOutcome(nil, nil, nil, nil, polynomial.NoOpTracer{}); ok || res != nil {
		t.Fatalf("an outcome without an integrand came back as (%v, %v)", res, ok)
	}
	y := polynomial.NewPolyVar("y9")
	minimal, err := polynomial.PolyMVToPolyOverFieldSafe(y.Mul(y).Sub(polynomial.NewPolyVar("x")), "y9")
	if err != nil {
		t.Fatalf("minimal polynomial: %v", err)
	}
	ext := NewAlgebraicExtension(minimal, "t1", "y9")
	basis := &IntegralBasis{Extension: ext}
	field := polynomial.NewDifferentialField("x") // has no generator t1
	D := field.DerivOp
	f := NewAlgebraicFunction(minimal, ext)
	if res, ok := mixedTowerOutcome(f, basis, D, field, polynomial.NoOpTracer{}); ok || res != nil {
		t.Fatalf("a curve over a monomial the tower does not have came back as (%v, %v)", res, ok)
	}
	if note := mixedTowerDeclineNote(basis, D, field); !strings.Contains(note, "t1 is not a generator of the curve's tower") {
		t.Fatalf("decline note: %q", note)
	}
}
