package polynomial

import (
	"math"
	"strconv"
	"strings"
	"testing"

	"ferratica/parser"
)

// The faithful switch and the reconciliation of steps mode (spec §4.1; Ferratica-l49qj).

func l49Report(t *testing.T, expr string) *StepsReport {
	t.Helper()
	rep, err := IntegrateSteps(expr, "x", AlgebraicLogDisplayExplicit)
	if err != nil {
		t.Fatalf("%s: %v", expr, err)
	}
	return rep
}

// With the core's shortcuts off, the derivation run reaches the book's algorithms: Bronstein's
// hypertangent algorithm for x*sin(x)/2 (spec §2.1's g, §3.2) and sin(x)^2 (a term in x, no
// arctan(tan(x/2))), the rational case for x/(x^4+1), IntegratePrimitive for log(x).
func TestFaithfulDerivationFollowsTheBookL49qj(t *testing.T) {
	rep := l49Report(t, "x*sin(x)/2")
	if rep.Derivation.Verdict != DerivationElementary {
		t.Fatalf("x*sin(x)/2: %+v", rep.Derivation)
	}
	k3Equal(t, "§2.1's g", rep.CoreAnswer.Tower, "(x*u1^2 + 2*u1 - x)/(2*u1^2 + 2)")

	rep = l49Report(t, "sin(x)^2")
	if rep.Derivation.Verdict != DerivationElementary || strings.Contains(rep.CoreAnswer.Tower, "arctan") {
		t.Fatalf("sin(x)^2: the faithful answer must not contain arctan(tan(x/2)): %q", rep.CoreAnswer.Tower)
	}

	rep = l49Report(t, "x/(x^4+1)")
	if len(k3Steps(rep.Derivation.Steps, "rat.logpart")) == 0 {
		t.Fatalf("x/(x^4+1) must go through the rational case, not the hard-coded formula")
	}

	rep = l49Report(t, "log(x)")
	if rep.Derivation.Verdict != DerivationElementary {
		t.Fatalf("log(x): %+v", rep.Derivation)
	}
	k3Equal(t, "∫log(x)", rep.CoreAnswer.Tower, "x*t1 - x")
}

// Faithful is never set by the public API; a Faithful run without steps works and is verified.
func TestFaithfulOnlyWhenAskedL49qj(t *testing.T) {
	if DefaultIntegrateOptions().Faithful {
		t.Fatalf("the shipped run must not be faithful")
	}
	for _, expr := range []string{"x*sin(x)/2", "x^2*cos(x)", "1/(x^3-1)", "x/(x^4+1)", "x*log(x)"} {
		core, err := integrateExprExactCore(expr, "x", &IntegrateOptions{AllowSplit: true, AllowHeuristics: true, Verify: true, Faithful: true}, nil)
		if err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		if core.Result == nil || !core.Result.IsElementary || !core.Verification.Certifies() {
			t.Fatalf("%s: faithful run without steps: %+v", expr, core.Verification)
		}
		if core.Derivation != nil {
			t.Fatalf("%s: a run without steps attached a derivation", expr)
		}
	}
}

func l49Eval(t *testing.T, expr string, x float64) complex128 {
	t.Helper()
	e, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", expr, errs)
	}
	v, err := cdEval(e, "x", map[string]complex128{"x": complex(x, 0)})
	if err != nil {
		t.Fatalf("eval %q: %v", expr, err)
	}
	return v.v
}

// TRANSLATE writes the core's answer once: it evaluates to the shipped answer (these differ by 0),
// not to twice it (the Weierstrass rational part used to be printed a second time).
func TestStepsTranslateWritesTheAnswerOnceL49qj(t *testing.T) {
	for _, expr := range []string{"x*sin(x)/2", "x^2*cos(x)", "x*cos(x)"} {
		rep := l49Report(t, expr)
		for _, x := range []float64{1.3, 2.5} {
			if d := l49Eval(t, rep.CoreAnswer.Values, x) - l49Eval(t, rep.ShipText, x); math.Abs(real(d)) > 1e-9 || math.Abs(imag(d)) > 1e-9 {
				t.Fatalf("%s: translated %q differs from shipped %q by %v at x = %v", expr, rep.CoreAnswer.Values, rep.ShipText, d, x)
			}
		}
	}
}

// The numerical constant between two verified answers (spec §4.1 "compute the constant if cheap").
func TestStepsNumericConstantL49qj(t *testing.T) {
	line := stepsNumericConstant("x^2 + 1", "x^2", "x")
	if !strings.Contains(line, "= 1 at x = 5/2") {
		t.Fatalf("constant 1: %q", line)
	}
	line = stepsNumericConstant("log(x)", "log(2*x)", "x")
	fields := strings.Fields(strings.SplitN(line, "= ", 2)[1])
	if c, err := strconv.ParseFloat(fields[0], 64); err != nil || math.Abs(c+math.Log(2)) > 1e-9 {
		t.Fatalf("constant -log 2: %q", line)
	}
	if line := stepsNumericConstant("x/2", "x/2", "x"); !strings.Contains(line, "agree") {
		t.Fatalf("equal answers: %q", line)
	}
	// arctan(tan(x/2)) = x/2 - pi on (pi, 3*pi): the difference is not one constant at 5/2 and 7/2.
	if line := stepsNumericConstant("arctan(tan(x/2))", "x/2", "x"); line != "" {
		t.Fatalf("a piecewise difference must not be reported as a constant: %q", line)
	}
	if line := stepsNumericConstant("x^2", "x", "x"); line != "" {
		t.Fatalf("a non-constant difference must not be reported: %q", line)
	}
	// 1/(x^3-1): the shipped -(1/6)log(3x^2+3x+3) and the derivation's -(1/6)log(x^2+x+1).
	rep := l49Report(t, "1/(x^3-1)")
	found := false
	for _, l := range rep.Reconcile {
		if strings.HasPrefix(l, "Numerically") {
			found = true
			c, err := strconv.ParseFloat(strings.Fields(strings.SplitN(l, "= ", 2)[1])[0], 64)
			if err != nil || math.Abs(c+math.Log(3)/6) > 1e-9 {
				t.Fatalf("constant -(1/6)log 3: %q", l)
			}
		}
	}
	if !found {
		t.Fatalf("no numerical constant in %q", rep.Reconcile)
	}
}
