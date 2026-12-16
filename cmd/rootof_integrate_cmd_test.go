package cmd

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

// End-to-end tests of the RootOf generator through the integrate command and the REPL
// (Ferratica-mjcof). Every answer re-parses to the integrand's generator; every rejection is
// an explicit error naming the reason.

func runIntegrateCommandForRootOfTest(t *testing.T, expr string) (string, error) {
	t.Helper()
	origSyntax, origMode, origTrace, origSteps := outputSyntaxFlag, algebraicLogDisplayFlag, traceFlag, stepsFlag
	defer func() {
		outputSyntaxFlag, algebraicLogDisplayFlag, traceFlag, stepsFlag = origSyntax, origMode, origTrace, origSteps
	}()
	outputSyntaxFlag, algebraicLogDisplayFlag, traceFlag, stepsFlag = "text", "explicit", "", false
	var runErr error
	out := captureStdoutRepl(t, func() {
		runErr = integrateCmd.RunE(integrateCmd, []string{expr, "x"})
	})
	return out, runErr
}

func TestIntegrateCommandRootOf(t *testing.T) {
	cases := []struct {
		expr, want string
	}{
		{"RootOf(y^5+y-x,y)", "∫ RootOf(y^5+y-x,y) dx = (-1/3)*RootOf(y^5 + y - x, y)^2 + (5/6)*x*RootOf(y^5 + y - x, y)"},
		{"RootOf(y^5+y-x,y,0,-1/2,1/2)", "∫ RootOf(y^5+y-x,y,0,-1/2,1/2) dx = (-1/3)*RootOf(y^5 + y - x, y, 0, -1/2, 1/2)^2 + (5/6)*x*RootOf(y^5 + y - x, y, 0, -1/2, 1/2)"},
		{"RootOf(y^3-y-x,y,0,-3/2,-1/2)", "∫ RootOf(y^3-y-x,y,0,-3/2,-1/2) dx = (1/4)*RootOf(y^3 - y - x, y, 0, -3/2, -1/2)^2 + (3/4)*x*RootOf(y^3 - y - x, y, 0, -3/2, -1/2)"},
		{"RootOf(y^3-y-x,y,0,1/2,3/2)", "∫ RootOf(y^3-y-x,y,0,1/2,3/2) dx = (1/4)*RootOf(y^3 - y - x, y, 0, 1/2, 3/2)^2 + (3/4)*x*RootOf(y^3 - y - x, y, 0, 1/2, 3/2)"},
		{"1/RootOf(y^5+y-x,y)", "∫ 1/RootOf(y^5+y-x,y) dx = (5/4)*RootOf(y^5 + y - x, y)^4 + log(RootOf(y^5 + y - x, y))"},
		{"RootOf(y^2-x^2,y,1,1/2,3/2)", "∫ RootOf(y^2-x^2,y,1,1/2,3/2) dx = (1/2)*x^2"},
		{"RootOf(y^2-x^3-1,y)", "∫ RootOf(y^2-x^3-1,y) dx = Non-elementary integral"},
	}
	for _, tc := range cases {
		out, err := runIntegrateCommandForRootOfTest(t, tc.expr)
		if err != nil {
			t.Errorf("%s: %v", tc.expr, err)
			continue
		}
		if strings.TrimSpace(out) != tc.want {
			t.Errorf("%s: got %q, want %q", tc.expr, strings.TrimSpace(out), tc.want)
		}
	}
}

func TestIntegrateCommandRootOfRejections(t *testing.T) {
	cases := []struct {
		expr, want string
	}{
		{"RootOf(y^3-y-x,y,0,-2,2)", "RootOf: P(0, y) has 3 distinct real roots in (-2, 2): the interval must isolate exactly one"},
		{"RootOf(y^3-y-x,y,0,2,3)", "RootOf: P(0, y) has no real root in (2, 3): the selector picks no branch"},
		{"RootOf(y^2-x,y,0,-1,1)", "RootOf: the root of P(0, y) in (-1, 1) is a multiple root"},
		{"RootOf(y^2-x^2,y)", "RootOf: y^2-x^2 is reducible over Q(x): y^2-x^2 = (y+x)*(y-x)"},
		{"RootOf(x,y)", "RootOf: x does not involve the bound symbol y, so it defines no algebraic function"},
	}
	for _, tc := range cases {
		_, err := runIntegrateCommandForRootOfTest(t, tc.expr)
		if err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("%s: got error %v, want one containing %q", tc.expr, err, tc.want)
		}
	}
}

func TestReplDiffRootOf(t *testing.T) {
	out := runReplInputs(t, "diff(RootOf(y^5+y-x,y), x)")
	if want := "diff(RootOf(y^5+y-x,y), x) = 1/(5*RootOf(y^5 + y - x, y)^4 + 1)"; strings.TrimSpace(out) != want {
		t.Fatalf("got %q, want %q", strings.TrimSpace(out), want)
	}
}

// A bare RootOf expression in the REPL is integrated, not sent to the numeric evaluator (which reads
// every call as a one-argument function).
func TestReplBareRootOfIsIntegrated(t *testing.T) {
	out := runReplInputs(t, "RootOf(y^3-y-x,y,0,1/2,3/2)")
	want := "∫ RootOf(y^3-y-x,y,0,1/2,3/2) dx = (1/4)*RootOf(y^3 - y - x, y, 0, 1/2, 3/2)^2 + (3/4)*x*RootOf(y^3 - y - x, y, 0, 1/2, 3/2)"
	if strings.TrimSpace(out) != want {
		t.Fatalf("got %q, want %q", strings.TrimSpace(out), want)
	}
}

// Answers that need algebraic numbers beside the generator (Ferratica-10zte): the residues of
// y/x on y^5 + y = x are the roots of z^4 + 1, and those of y/(x^2+1) on y^2 = x involve sqrt(2).
// Both were Undecided while the read-back refused any second algebraic generator.
func TestIntegrateCommandRootOfWithNumericConstants(t *testing.T) {
	cases := []struct {
		expr, want string
	}{
		{"RootOf(y^5+y-x,y)/x", "∫ RootOf(y^5+y-x,y)/x dx = 5*RootOf(y^5 + y - x, y) + (-1)^(1/4)*log(RootOf(y^5 + y - x, y) - (-1)^(1/4)) + (-((-1)^(1/4)))*log(RootOf(y^5 + y - x, y) - (-((-1)^(1/4)))) + sqrt(-1)*(-1)^(1/4)*log(RootOf(y^5 + y - x, y) - sqrt(-1)*(-1)^(1/4)) + (-sqrt(-1))*(-1)^(1/4)*log(RootOf(y^5 + y - x, y) - (-sqrt(-1))*(-1)^(1/4))"},
		{"RootOf(y^2-x,y)/(x^2+1)", "∫ RootOf(y^2-x,y)/(x^2+1) dx = 1/(2*sqrt(2))*log((RootOf(y^2 - x, y)^2 - sqrt(2)*RootOf(y^2 - x, y) + 1)/(RootOf(y^2 - x, y)^2 + sqrt(2)*RootOf(y^2 - x, y) + 1)) + sqrt(2)/2*arctan(sqrt(2)*RootOf(y^2 - x, y) - 1) + sqrt(2)/2*arctan(sqrt(2)*RootOf(y^2 - x, y) + 1)"},
	}
	for _, tc := range cases {
		out, err := runIntegrateCommandForRootOfTest(t, tc.expr)
		if err != nil {
			t.Errorf("%s: %v", tc.expr, err)
			continue
		}
		if strings.TrimSpace(out) != tc.want {
			t.Errorf("%s: got %q, want %q", tc.expr, strings.TrimSpace(out), tc.want)
		}
	}
	// A curve that splits over the number field of a constant is refused with the reason.
	_, err := runIntegrateCommandForRootOfTest(t, "sqrt(2)*RootOf(y^2-2*x^2,y)")
	if err == nil || !strings.Contains(err.Error(), "absolutely irreducible") {
		t.Fatalf("sqrt(2)*RootOf(y^2-2*x^2,y): want the absolute-irreducibility refusal, got %v", err)
	}
}

// A definite integral of a RootOf expression is refused with its reason, not as a symbolic parameter.
func TestReplDefiniteRootOfRefusal(t *testing.T) {
	out := runReplInputs(t, "int(RootOf(y^2-x,y), x, 0, 1)")
	if !strings.Contains(out, "definite integration of a RootOf expression is not supported yet") || strings.Contains(out, "symbolic parameters") {
		t.Fatalf("got %q, want the RootOf refusal", strings.TrimSpace(out))
	}
}

func TestRootOfDifferentialDescent(t *testing.T) {
	for _, tc := range []struct{ expr, want string }{
		{"sqrt(2)*RootOf(y^3+y-x,y)/x", "RootOf(y^3 + y - x, y)"},
		{"sqrt(3)*RootOf(y^5+y-x,y)/x", "RootOf(y^5 + y - x, y)"},
		{"RootOf(y^5+y-log(x),y)/x", "(5/6)*log(x)*RootOf(y^5 + y - log(x), y)"},
		{"(1+1/x)*RootOf(y^3+y-x-log(x),y)", "RootOf(y^3 + y - x - log(x), y)"},
		{"(1+exp(x))*RootOf(y^3+y-x-exp(x),y)", "RootOf(y^3 + y - x - exp(x), y)"},
		{"(2*x+1/x)*RootOf(z^5+z-x^2-log(x),z)", "RootOf(z^5 + z - x^2 - log(x), z)"},
		{"(1+1/x)*(x+log(x))*RootOf(y^3+y-x-log(x),y)", "RootOf(y^3 + y - x - log(x), y)"},
		{"exp(x)*RootOf(y^3+y-exp(x),y)", "(3/4)*exp(x)*RootOf(y^3 + y - exp(x), y)"},
	} {
		out, err := runIntegrateCommandForRootOfTest(t, tc.expr)
		_, answer, found := strings.Cut(out, " dx = ")
		if err != nil || !found || !strings.Contains(answer, tc.want) || strings.Contains(answer, "pullback") {
			t.Errorf("%s: %s, %v", tc.expr, out, err)
		}
	}
	for _, expr := range []string{
		"RootOf(y^3+y-log(x),y)",
		"RootOf(y^3+y-x-log(x),y)",
		"(1+2/x)*(x+2*log(x))*RootOf(y^3+y-x-log(x^2),y)",
		"(1+1/x)*RootOf(y^3+y-x-log(x),y,1,-1,1)",
		"(1+1/x)*RootOf(y^2-x-log(x),y)/(RootOf(y^2-x-log(x),y)^2-(x+log(x)))",
		"RootOf(y^3+y-log(x),y,1,-1,1)/x",
		"RootOf(y^2-log(x),y)*(RootOf(y^2-log(x),y)^2-log(x))/(RootOf(y^2-log(x),y)^2-log(x))/x",
	} {
		if out, err := runIntegrateCommandForRootOfTest(t, expr); err == nil {
			t.Errorf("invalid descent %s produced %s", expr, out)
		}
	}
}

// Primitive forms can change when the curve solver factors the log part
// over a larger constant field. The certificate must check the actual text.
func TestRootOfAlgebraicScalarCertificates(t *testing.T) {
	for _, expr := range []string{"sqrt(2)*RootOf(y^3+y-x,y)/x", "sqrt(2)*RootOf(y^5+y-x,y)/x", "sqrt(-2)*sqrt(-3)*RootOf(y^5+y-x,y)/x", "RootOf(y^5+y-log(x),y)/x"} {
		got, err := polynomial.IntegrateExpr(expr, "x", nil)
		if err != nil || got == nil || got.Semantics != polynomial.IntegrationSemanticProvedElementary || got.Certificate == nil || !got.Certificate.Verified || got.Certificate.Verification == nil || !got.Certificate.Verification.Certifies() {
			t.Errorf("%s: %v %+v", expr, err, got)
		}
	}
}

func TestRootOfRelativeGraph(t *testing.T) {
	for _, tc := range []struct{ expr, want string }{
		{"(-1)*(RootOf(y^3+x*y+log(x),y)+1/x)/(3*RootOf(y^3+x*y+log(x),y)^2+x)", "RootOf(y^3 + x*y + log(x), y)"},
		{"(-1)*(RootOf(z^5+x*z+exp(x),z)+exp(x))/(5*RootOf(z^5+x*z+exp(x),z)^4+x)", "RootOf(z^5 + x*z + exp(x), z)"},
		{"(-1)*(RootOf(y^3+x*y+(y+1)*log(x),y)+(RootOf(y^3+x*y+(y+1)*log(x),y)+1)/x)/(3*RootOf(y^3+x*y+(y+1)*log(x),y)^2+x+log(x))", "RootOf(y^3 + x*y + (y + 1)*log(x), y)"},
		{"(-2)*RootOf(y^3+x*y+log(x),y)*(RootOf(y^3+x*y+log(x),y)+1/x)/(3*RootOf(y^3+x*y+log(x),y)^2+x)", "RootOf(y^3 + x*y + log(x), y)^2"},
		{"(-1)*(RootOf(y^3+x*y+log(x),y)+1/x)/((3*RootOf(y^3+x*y+log(x),y)^2+x)*RootOf(y^3+x*y+log(x),y))", "log(RootOf(y^3 + x*y + log(x), y))"},
	} {
		out, err := runIntegrateCommandForRootOfTest(t, tc.expr)
		_, answer, ok := strings.Cut(out, " dx = ")
		if err != nil || !ok || strings.TrimSpace(answer) != tc.want {
			t.Errorf("%s: %s, %v", tc.expr, out, err)
		}
	}
	const onCurve = "(RootOf(y^3+x*y+log(x),y)^3+x*RootOf(y^3+x*y+log(x),y)+log(x))"
	const derivative = "(-1)*(RootOf(y^3+x*y+log(x),y)+1/x)/(3*RootOf(y^3+x*y+log(x),y)^2+x)"
	for _, expr := range []string{
		derivative + "*" + onCurve + "/" + onCurve,
		derivative + "*" + onCurve + "*" + onCurve + "^(-1)",
		derivative + "*y",
		"(-1)*(RootOf(y^3+x*y+log(x),y)+2/x)/(3*RootOf(y^3+x*y+log(x),y)^2+x)",
		"(-1)*(RootOf(y^3+x*y+log(x),y,1,-1,1)+1/x)/(3*RootOf(y^3+x*y+log(x),y,1,-1,1)^2+x)",
		"(-1)*(RootOf(y*(y^3+x*y+log(x)),y)+1/x)/(3*RootOf(y*(y^3+x*y+log(x)),y)^2+x)",
	} {
		if out, err := runIntegrateCommandForRootOfTest(t, expr); err == nil {
			t.Errorf("unexpected pullback %s: %s", expr, out)
		}
	}
}
