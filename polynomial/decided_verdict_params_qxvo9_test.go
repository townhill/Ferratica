package polynomial

// Ferratica-qxvo9: a decided non-elementarity verdict must survive a nonzero constant
// factor, an additive term of K(x) and declared parameters, K = Q(params).
//   - power towers: every p in K(x)[t, 1/t] \ K(x), t = b^g with b, g ∈ K(x) nonconstant, is
//     decided by power_tower_rde.go (Bronstein Thm 5.9.1 eqs. 5.16-5.17, Lemma 6.1.1);
//   - the other decided pre-exact kernels G are carried through c*G + r by linearity after every
//     route has failed (decided_verdict_linear_transport.go, Bronstein Thm 2.4.1).
// Before qxvo9, x^x/a, x^x+a, 2*x^x, sqrt(log(x))/a, 5*log(x)/sqrt(x^2-1), ... were Undecided.

import (
	"strings"
	"testing"

	"ferratica/parser"
)

func qxvo9Outcome(t *testing.T, expr string, params []string) *IntegrationOutcome {
	t.Helper()
	out, err := IntegrateExpr(expr, "x", &IntegrateOptions{
		Params:          append([]string(nil), params...),
		AllowSplit:      true,
		AllowHeuristics: true,
		Verify:          true,
		DisplayMode:     AlgebraicLogDisplayExplicit,
	})
	if err != nil {
		t.Fatalf("IntegrateExpr(%q, params %v): %v", expr, params, err)
	}
	if out == nil {
		t.Fatalf("IntegrateExpr(%q, params %v): nil outcome", expr, params)
	}
	return out
}

var qxvo9A = []string{"a"}

// Power towers with a constant factor, an additive term, a coefficient of K(x), a Laurent term,
// or a declared parameter in the base or exponent: PROVED by the decided RDE.
func TestPowerTowerVerdictSurvivesFactorsTermsAndParamsQxvo9(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params []string
	}{
		// the reported family
		{"x^x/a", qxvo9A},
		{"x^x+a", qxvo9A},
		// constant factors over K
		{"2*x^x/a", qxvo9A},
		{"a*x^x", qxvo9A},
		{"x^x/(a+1)", qxvo9A},
		{"-x^x/(a^2+1)", qxvo9A},
		// additive terms of K(x)
		{"(a+1)*x^x+3", qxvo9A},
		{"x^x-a*x", qxvo9A},
		{"a*x^x+x^2", qxvo9A},
		{"x^x+1/(x+a)", qxvo9A},
		{"exp(x*log(x))/a+a", qxvo9A},
		// Laurent terms
		{"(x^x)^2/a", qxvo9A},
		// a declared parameter in the base or exponent (generic verdict)
		{"x^(a*x)", qxvo9A},
		{"(a*x)^x", qxvo9A},
		{"x^(x+a)", qxvo9A},
		{"(x+a)^(x/a)", qxvo9A},
		// the same restrictions were lost without parameters
		{"2*x^x", nil},
		{"x^x+1", nil},
		{"x^x*x", nil},
		{"1/x^x", nil},
		{"x^x+1/x^x", nil},
		{"-x^x/3+x/(x+1)", nil},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			out := qxvo9Outcome(t, tc.expr, tc.params)
			if out.Status != IntegrationStatusNonElementary || out.Semantics != IntegrationSemanticProvedNonElementary {
				t.Fatalf("%s (params %v): status %q semantics %q formatted %q, want the proved verdict",
					tc.expr, tc.params, out.Status, out.Semantics, out.Formatted)
			}
			c := out.Certificate
			if c == nil || c.Method != "rational-power-tower-hyperexponential-rde" {
				t.Fatalf("%s: certificate %#v, want the decided power-tower RDE", tc.expr, c)
			}
			needles := []string{"Thm 5.9.1", "Lemma 6.1.1", "decided: no solution"}
			if len(tc.params) > 0 {
				needles = append(needles, "K=Q(a)", "generic values")
			}
			for _, needle := range needles {
				if !strings.Contains(c.Reason, needle) {
					t.Fatalf("%s: certificate reason lacks %q: %q", tc.expr, needle, c.Reason)
				}
			}
			got, err := IntegrateStringWithParams(tc.expr, "x", tc.params)
			if err != nil || strings.TrimSpace(got) != "Non-elementary integral" {
				t.Fatalf("%s: IntegrateStringWithParams = %q (%v), want the proved verdict", tc.expr, got, err)
			}
		})
	}
}

// The decider itself: membership in K(x)[t, 1/t] \ K(x) is decided exactly, and the reported
// index is a nonzero exponent with a nonzero coefficient.
func TestDecideRationalPowerTowerLaurentClassQxvo9(t *testing.T) {
	for _, tc := range []struct {
		expr    string
		params  []string
		decided bool
		index   int
	}{
		{"x^x", nil, true, 1},
		{"x^x/a", qxvo9A, true, 1},
		{"1/x^x", nil, true, -1},
		{"(x^x)^2/a", qxvo9A, true, 2},
		{"x^x+1/x^x", nil, true, 1},
		{"(x^x)^3-x^x*(x^x)^2+1/x^x", nil, true, -1},
		{"x^(a*x)", qxvo9A, true, 1},
		// the coefficients cancel: p ∈ K(x) (elementary), or p = 0
		{"x^x-x^x+1", nil, false, 0},
		{"(a-a)*x^x", qxvo9A, false, 0},
		{"x^x/x^x", nil, false, 0},
		{"(x^x)^3-x^x*(x^x)^2", nil, false, 0},
		// b or g constant in x after exact simplification, also over K
		{"x^(x+1-x)/a", qxvo9A, false, 0},
		{"x^(a*x/x)", qxvo9A, false, 0},
		{"(a*x/x)^x", qxvo9A, false, 0},
		// coefficients outside K(x): not this class (Thm 5.9.1 alone does not decide them). Since
		// Ferratica-mz37d a_0 may involve theta = log(b) (x^x+a*log(x) is decided, see
		// decided_verdict_mz37d_test.go); a_1 may not, and log(x+1) is not a multiple of theta.
		{"x^x*log(x)", nil, false, 0},
		{"x^x+a*log(x)", qxvo9A, true, 1},
		{"x^x+a*log(x+1)", qxvo9A, false, 0},
		{"x^x*sin(x)", nil, false, 0},
		{"x^x/sqrt(2)", nil, false, 0},
		// not a Laurent polynomial in t
		{"x^x/(1+x^x)", nil, false, 0},
		{"(x^x)^(1/2)", nil, false, 0},
		// two different towers, a nested tower
		{"x^x+x^(x+1)", nil, false, 0},
		{"x^(x^x)", nil, false, 0},
		// undeclared symbols and the (algebraic) imaginary unit are not constants of K
		{"x^(a*x)", nil, false, 0},
		{"x^x/a", nil, false, 0},
		{"x^(i*x)", []string{"i"}, false, 0},
		{"x^x*(i^2+1)", []string{"i"}, false, 0},
	} {
		parsed, errs := parser.Parse(tc.expr)
		if len(errs) > 0 {
			t.Fatalf("parse %q: %v", tc.expr, errs[0].Message)
		}
		verdict, decided := decideRationalPowerTowerNonElementary(parsed, "x", tc.params)
		if decided != tc.decided {
			t.Fatalf("%s (params %v): decided=%v (%+v), want %v", tc.expr, tc.params, decided, verdict, tc.decided)
		}
		if decided && verdict.Index != tc.index {
			t.Fatalf("%s: index %d, want %d", tc.expr, verdict.Index, tc.index)
		}
	}
}

// Degenerate and out-of-class towers: never a proof.
func TestPowerTowerDegenerateInputsAreNeverAProofQxvo9(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params []string
	}{
		{"(a-a)*x^x", qxvo9A},
		{"x^x-x^x+1", nil},
		{"x^(x+1-x)/a", qxvo9A},
		{"x^x*(1+log(x))", nil},
		{"x^x*(1+log(x))/a", qxvo9A},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			out := qxvo9Outcome(t, tc.expr, tc.params)
			if out.Status == IntegrationStatusNonElementary || out.Semantics == IntegrationSemanticProvedNonElementary {
				t.Fatalf("%s: elementary input reported as a verdict: %#v", tc.expr, out.Certificate)
			}
			if out.Status != IntegrationStatusSuccess {
				t.Fatalf("%s: status %q (formatted %q), want an elementary answer", tc.expr, out.Status, out.Formatted)
			}
		})
	}
}

// The other decided kernels under a constant factor and an additive term of K(x). A closed
// special-function answer from a later route is worth more than the verdict and is accepted;
// an Undecided outcome is not.
func TestDecidedKernelVerdictSurvivesFactorsAndTermsQxvo9(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params []string
	}{
		{"sqrt(log(x))/a", qxvo9A},
		{"2*sqrt(log(x))", nil},
		{"sqrt(log(x))+1", nil},
		{"-sqrt(log(x))/(a^2+1)+x/(x+a)", qxvo9A},
		{"a*exp(sqrt(log(x)))", qxvo9A},
		{"exp(sqrt(log(x)))/3", nil},
		{"5*log(x)/sqrt(x^2-1)", nil},
		{"log(x)/sqrt(x^2-1)*a+a", qxvo9A},
		{"log(log(x))+1/x", nil},
		{"log(log(x))*a+x", qxvo9A},
		{"log(log(log(x)))*a", qxvo9A},
		{"x^3/(log(x)+1)^2/a", qxvo9A},
		{"x/(log(x)+1)^2*(a+1)", qxvo9A},
		{"x/(log(x)+1)^2+a", qxvo9A},
		// already answered with Ei before qxvo9; must stay answered or proved
		{"log(log(x))/a", qxvo9A},
		{"log(log(x))*(a+1)", qxvo9A},
		{"log(log(x))+a", qxvo9A},
		{"exp(exp(x))/a", qxvo9A},
		{"exp(a*exp(x))", qxvo9A},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			out := qxvo9Outcome(t, tc.expr, tc.params)
			switch out.Semantics {
			case IntegrationSemanticProvedNonElementary:
				if out.Status != IntegrationStatusNonElementary || out.Certificate == nil || strings.TrimSpace(out.Certificate.Reason) == "" {
					t.Fatalf("%s: proved verdict without a certificate: %#v", tc.expr, out.Certificate)
				}
			case IntegrationSemanticCertifiedSpecialFunction:
				if out.Status != IntegrationStatusSuccess || IsNoElementaryAnswerOutput(out.Formatted) {
					t.Fatalf("%s: special-function semantics without an answer: status %q formatted %q", tc.expr, out.Status, out.Formatted)
				}
			default:
				t.Fatalf("%s (params %v): status %q semantics %q formatted %q, want a proof or a certified special-function answer",
					tc.expr, tc.params, out.Status, out.Semantics, out.Formatted)
			}
		})
	}
}

// The transport itself: c*G + r with G decided, c ∈ K* and r ∈ K(x); nothing else.
func TestDecideNonElementaryByLinearTransportQxvo9(t *testing.T) {
	for _, tc := range []struct {
		expr    string
		params  []string
		decided bool
		kernel  string // a substring of the reason naming G
	}{
		{"sqrt(log(x))/a", qxvo9A, true, "G=sqrt(log(x))"},
		{"2*sqrt(log(x))", nil, true, "G=sqrt(log(x))"},
		{"sqrt(log(x))+1", nil, true, "G=sqrt(log(x))"},
		{"-sqrt(log(x))/(a^2+1)+x/(x+a)", qxvo9A, true, "G=sqrt(log(x))"},
		{"a*exp(sqrt(log(x)))", qxvo9A, true, "G=exp(sqrt(log(x)))"},
		{"5*log(x)/sqrt(x^2-1)", nil, true, "G=log(x)/sqrt(x^2 - 1)"},
		{"log(log(x))/a", qxvo9A, true, "G=log(log(x))"},
		{"(a+1)*log(log(x))-1/x^2", qxvo9A, true, "G=log(log(x))"},
		{"x^3/(log(x)+1)^2/a", qxvo9A, true, "G=x^3/(log(x) + 1)^2"},
		{"3*log(x)^2*arctan(x)/(1+x^2)/a", qxvo9A, true, "arctan"},
		// the coefficient vanishes
		{"(a-a)*sqrt(log(x))", qxvo9A, false, ""},
		{"0*log(log(x))+x", nil, false, ""},
		// two kernel terms: their sum can be elementary
		{"sqrt(log(x))+log(log(x))", nil, false, ""},
		{"log(log(x))+2*log(log(x))", nil, false, ""},
		// a non-constant coefficient: ∫log(log(x))/x dx is elementary
		{"log(log(x))/x", nil, false, ""},
		{"x*sqrt(log(x))", nil, false, ""},
		// an additive term outside K(x), or a constant outside K
		{"sqrt(log(x))+log(x)", nil, false, ""},
		{"sqrt(log(x))+sqrt(2)", nil, false, ""},
		{"sqrt(2)*sqrt(log(x))", nil, false, ""},
		// undeclared symbols and the imaginary unit are not constants of K
		{"sqrt(log(x))/a", nil, false, ""},
		{"i*sqrt(log(x))", []string{"i"}, false, ""},
		// a parameter inside the kernel is not a decided class
		{"log(log(a*x))", qxvo9A, false, ""},
		// kernels outside the decided classes
		{"2*log(log(2*x))", nil, false, ""},
		{"x/(log(x)+1)^2+x^2/(log(x)+1)", nil, false, ""},
	} {
		parsed, errs := parser.Parse(tc.expr)
		if len(errs) > 0 {
			t.Fatalf("parse %q: %v", tc.expr, errs[0].Message)
		}
		verdict, decided := decideNonElementaryByLinearTransport(parsed, "x", tc.params)
		if decided != tc.decided {
			t.Fatalf("%s (params %v): decided=%v (%+v), want %v", tc.expr, tc.params, decided, verdict, tc.decided)
		}
		if !decided {
			continue
		}
		if verdict.Method != decidedVerdictLinearTransportMethod {
			t.Fatalf("%s: method %q", tc.expr, verdict.Method)
		}
		for _, needle := range []string{tc.kernel, "Thm 2.4.1", "G is decided:"} {
			if !strings.Contains(verdict.Reason, needle) {
				t.Fatalf("%s: reason lacks %q: %q", tc.expr, needle, verdict.Reason)
			}
		}
	}
}

// A transported verdict is reported only when no route found an antiderivative: the step never
// replaces an answer, and an undeclared symbol is not a constant.
func TestDecidedVerdictLinearTransportRunsOnlyAfterFailureQxvo9(t *testing.T) {
	answered := &IntegrationOutcome{Formatted: "a^(-1)*x*log(log(x)) - a^(-1)*Ei(log(x))", Status: IntegrationStatusSuccess}
	if _, ok := decidedVerdictLinearTransportOutcome("log(log(x))/a", "x", &IntegrateOptions{Params: qxvo9A}, answered); ok {
		t.Fatalf("the transport replaced an answer")
	}
	undecided := &IntegrationOutcome{Formatted: "Non-elementary integral", Status: IntegrationStatusUnsupported}
	out, ok := decidedVerdictLinearTransportOutcome("log(log(x))/a", "x", &IntegrateOptions{Params: qxvo9A}, undecided)
	if !ok || out.Status != IntegrationStatusNonElementary || out.Semantics != IntegrationSemanticProvedNonElementary {
		t.Fatalf("the transport did not upgrade an Undecided outcome: %#v, %v", out, ok)
	}
	if _, ok := decidedVerdictLinearTransportOutcome("log(log(x))/a", "x", nil, undecided); ok {
		t.Fatalf("an undeclared a was treated as a constant")
	}
}
