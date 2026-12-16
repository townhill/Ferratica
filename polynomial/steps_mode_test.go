package polynomial

import (
	"strings"
	"testing"
)

// Steps mode surface and text renderer (Ferratica-2tlmv). The checks read recorded
// values (the report's fields, the certificate) rather than pinning rendered text.

// The ship run is the public API: steps mode prints exactly the answer the API prints, and the
// ship outcome carries no derivation.
func TestIntegrateStepsShipsThePublicAnswer2tlmv(t *testing.T) {
	for _, expr := range []string{"x^2", "1/(x^3-1)", "x*exp(x)", "log(x^2)+log(x)", "sin(x)/x", "cos(x)/x", "1/(x^2+1)"} {
		rep, err := IntegrateSteps(expr, "x", AlgebraicLogDisplayExplicit)
		if err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		want, err := IntegrateStringWithRenderMode(expr, "x", AlgebraicLogDisplayExplicit, OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		if rep.ShipText != want {
			t.Fatalf("%s: steps printed %q, the public API prints %q", expr, rep.ShipText, want)
		}
		if rep.Ship == nil || rep.Ship.Derivation != nil {
			t.Fatalf("%s: the ship run must be the plain public run (outcome %v)", expr, rep.Ship)
		}
		if rep.Derivation == nil {
			t.Fatalf("%s: no derivation", expr)
		}
	}
}

func TestIntegrateStepsVerdicts2tlmv(t *testing.T) {
	for _, tc := range []struct {
		expr string
		want DerivationVerdict
	}{
		{"x^2", DerivationElementary},
		{"1/(x^3-1)", DerivationElementary},
		{"x*exp(x)", DerivationElementary},
		{"x*log(x)", DerivationElementary},
		{"sin(x)/x", DerivationProvedNotElementary},
		{"cos(x)/x", DerivationProvedNotElementary},
		{"sin(2*x)/x", DerivationProvedNotElementary},
	} {
		rep, err := IntegrateSteps(tc.expr, "x", AlgebraicLogDisplayExplicit)
		if err != nil {
			t.Fatalf("%s: %v", tc.expr, err)
		}
		d := rep.Derivation
		if d.Verdict != tc.want {
			t.Fatalf("%s: verdict %s, want %s (stopped at %q)", tc.expr, d.Verdict, tc.want, d.StoppedAt)
		}
		text := RenderStepsText(rep)
		switch d.Verdict {
		case DerivationElementary:
			if rep.CoreAnswer.Tower == "" || rep.CoreAnswer.Values == "" || rep.CoreVerified == "" {
				t.Fatalf("%s: an elementary derivation must carry its answer and check: %+v", tc.expr, rep)
			}
			for _, v := range []string{rep.CoreAnswer.Tower, rep.CoreAnswer.Values, rep.CoreVerified} {
				if !strings.Contains(text, v) {
					t.Fatalf("%s: rendering omits the recorded %q:\n%s", tc.expr, v, text)
				}
			}
		case DerivationProvedNotElementary:
			if d.Certificate == nil {
				t.Fatalf("%s: proved not elementary without a certificate", tc.expr)
			}
			// Every link of the recorded chain is printed, with its theorem.
			for c := d.Certificate; c != nil; c = c.Inner {
				if !strings.Contains(text, c.Theorem) || !strings.Contains(text, c.Statement) {
					t.Fatalf("%s: rendering omits certificate link %+v:\n%s", tc.expr, c, text)
				}
			}
			if rep.CoreAnswer.Tower != "" {
				t.Fatalf("%s: a non-elementary derivation printed an antiderivative %q", tc.expr, rep.CoreAnswer.Tower)
			}
		}
	}
}

// The tower lists each generator with its real expression and kind, and the builder's constants.
func TestIntegrateStepsTower2tlmv(t *testing.T) {
	for _, tc := range []struct {
		expr, kind, generator string
	}{
		{"x*exp(x)", "hyperexponential monomial", "exp(x)"},
		{"exp(2*x)*x^2", "hyperexponential monomial", "exp(x)"},
		{"x*log(x)", "primitive monomial", "log(x)"},
		{"sin(x)/x", "hypertangent monomial", "tan((1/2)*x)"},
	} {
		rep, err := IntegrateSteps(tc.expr, "x", AlgebraicLogDisplayExplicit)
		if err != nil {
			t.Fatalf("%s: %v", tc.expr, err)
		}
		found := false
		for _, line := range rep.Tower {
			if line.Kind == tc.kind && line.Expression == tc.generator && line.Derivative != "" {
				found = true
			}
		}
		if !found {
			t.Fatalf("%s: tower %+v has no %s %s", tc.expr, rep.Tower, tc.kind, tc.generator)
		}
	}
	for _, expr := range []string{"x^2", "1/(x^3-1)"} {
		rep, err := IntegrateSteps(expr, "x", AlgebraicLogDisplayExplicit)
		if err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		if len(rep.Tower) != 0 {
			t.Fatalf("%s: a rational integrand has tower %+v", expr, rep.Tower)
		}
	}
}

// A dependent logarithm's constant c = log(u) - v is explained as a branch constant.
func TestIntegrateStepsDependentLogConstant2tlmv(t *testing.T) {
	for _, expr := range []string{"log(x^2)+log(x)", "log(x^3)-log(x)"} {
		rep, err := IntegrateSteps(expr, "x", AlgebraicLogDisplayExplicit)
		if err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		var c *StepsConstant
		for i := range rep.Constants {
			if strings.HasPrefix(rep.Constants[i].Var, "clogd") {
				c = &rep.Constants[i]
			}
		}
		if c == nil {
			t.Fatalf("%s: no dependent-log constant in %+v", expr, rep.Constants)
		}
		if !strings.Contains(c.Note, "Bronstein p.285") || !strings.Contains(c.Note, "Corless-Jeffrey") {
			t.Fatalf("%s: constant note %q", expr, c.Note)
		}
		reconciled := false
		for _, l := range rep.Reconcile {
			if strings.HasPrefix(l, c.Var+" = "+c.Denotes) {
				reconciled = true
			}
		}
		if !reconciled {
			t.Fatalf("%s: reconcile %q does not explain %s", expr, rep.Reconcile, c.Var)
		}
	}
}

// A non-elementarity claim that contradicts a verified elementary shipped answer is reported and
// withheld, never printed as a verdict.
func TestStepsReconcileWithholdsAContradiction2tlmv(t *testing.T) {
	cert := &NoSolutionCertificate{Step: "S", Theorem: "T", Statement: "no solution"}
	for _, ship := range []string{"(1/3)*x^3", "x*log(x) - x"} {
		rep := &StepsReport{
			Expr: "f", Variable: "x",
			Ship:       &IntegrationOutcome{Status: IntegrationStatusSuccess},
			ShipText:   ship,
			Derivation: &Derivation{Verdict: DerivationProvedNotElementary, Certificate: cert},
		}
		rep.Reconcile = stepsReconcile(rep)
		if len(rep.Reconcile) == 0 || !strings.HasPrefix(rep.Reconcile[0], "INCONSISTENCY") {
			t.Fatalf("%s: reconcile %q", ship, rep.Reconcile)
		}
		text := RenderStepsText(rep)
		if strings.Contains(text, "Proved not elementary") || !strings.Contains(text, "Withheld") {
			t.Fatalf("%s: rendering:\n%s", ship, text)
		}
	}
	// A special-function shipped answer does not contradict the proof.
	rep := &StepsReport{
		Expr: "sin(x)/x", Variable: "x",
		Ship:       &IntegrationOutcome{Status: IntegrationStatusSuccess},
		ShipText:   "Si(x)",
		Derivation: &Derivation{Verdict: DerivationProvedNotElementary, Certificate: cert},
	}
	rep.Reconcile = stepsReconcile(rep)
	if text := RenderStepsText(rep); !strings.Contains(text, "Proved not elementary") || strings.Contains(text, "INCONSISTENCY") {
		t.Fatalf("special-function answer:\n%s", text)
	}
}

// "Undecided" is never a verdict: the rendering says where the run stopped.
func TestStepsUndecidedIsNotAProof2tlmv(t *testing.T) {
	for _, d := range []*Derivation{
		nil,
		{Verdict: DerivationUndecided, StoppedAt: "the algorithm declined without a certificate; this is not a proof"},
		{Verdict: DerivationUndecided, StoppedAt: "the exact core stopped: the derivation run reached its 1m0s limit. This is not a proof."},
	} {
		rep := &StepsReport{Expr: "f", Variable: "x", Derivation: d}
		text := RenderStepsText(rep)
		if !strings.Contains(text, "Not decided") || strings.Contains(text, "Proved not elementary") || strings.Contains(text, "Elementary;") {
			t.Fatalf("rendering:\n%s", text)
		}
		if d != nil && !strings.Contains(text, d.StoppedAt) {
			t.Fatalf("rendering omits where it stopped:\n%s", text)
		}
	}
}

// An antiderivative the core found but did not verify is shown as a candidate, never as the
// derivation's result.
func TestStepsUnverifiedCandidateIsNotAResult2tlmv(t *testing.T) {
	for _, expr := range []string{"x/sqrt(x^4+1)", "1/(x*sqrt(x^2+1))"} {
		rep, err := IntegrateSteps(expr, "x", AlgebraicLogDisplayExplicit)
		if err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		if rep.Derivation.Verdict == DerivationElementary {
			// The verifier certified it on this build: then the candidate rules do not apply.
			if rep.CoreVerified == "" {
				t.Fatalf("%s: elementary verdict without a certifying check", expr)
			}
			continue
		}
		if rep.CoreAnswer.Tower == "" || rep.CoreVerified != "" {
			t.Fatalf("%s: expected an unverified candidate, got %+v", expr, rep)
		}
		text := RenderStepsText(rep)
		if !strings.Contains(text, "a candidate, not verified") || !strings.Contains(text, "Not verified in the field") ||
			strings.Contains(text, "Elementary;") {
			t.Fatalf("%s: rendering:\n%s", expr, text)
		}
	}
}
