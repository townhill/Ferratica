package polynomial

import "testing"

// Ferratica-s180n: the field element can hold a root of the wrong sign, and then a proof is about another function.
// Each term beside x*log(x) is 0 at the principal values, for every real x or for an open set of a, and
// 1/(x*log(x)) has the integral log(log(x)).
func TestNoProofAboutAnotherBranch(t *testing.T) {
	for _, zero := range []struct {
		text   string
		params []string
	}{
		{"sqrt(cos(1)^2)-cos(1)", nil},
		{"sqrt(tan(2)^2)+tan(2)", nil},
		{"sqrt(1-sin(1)^2)-cos(1)", nil},
		{"sqrt((tan(1)-2)^2)+tan(1)-2", nil},
		{"sqrt((arctan(2)-2)^2)+arctan(2)-2", nil},
		{"sqrt(cos(1)^2)/cos(1)-1", nil},
		{"sqrt(cos(a)^2)-cos(a)", []string{"a"}},
		{"sqrt(1-sin(a)^2)-cos(a)", []string{"a"}},
		{"sqrt(1+tan(a)^2)-sec(a)", []string{"a"}},
		{"cbrt(-1)-cbrt(-1)^2-1", nil},
		{"(-1)^(1/3)-(-1)^(2/3)-1", nil},
		{"sqrt((x^2+1)^2)-x^2-1", nil},
		{"sqrt(x^4)-x^2", nil},
		{"sqrt((x^2+x+1)^2)-x^2-x-1", nil},
		{"sqrt(exp(x)^2)-exp(x)", nil},
	} {
		expr := "1/(" + zero.text + "+x*log(x))"
		t.Run(expr, func(t *testing.T) {
			outcome := s180nOutcome(t, expr, zero.params...)
			if outcome.Status == IntegrationStatusNonElementary || outcomeProvesNonElementary(outcome) {
				t.Fatalf("reported non-elementary; it is 1/(x*log(x)) on the real line")
			}
		})
	}
}

func TestProofStandsWhereTheBranchOccurs(t *testing.T) {
	for _, expr := range []string{
		"1/(sqrt((x^2+1)^2)+x^2+1+x*log(x))",
		"1/(sqrt(1+tan(x)^2)-sec(x)+x*log(x))", // -2*sec(x) where cos(x) < 0
		"1/(sqrt(cos(1)^2)+x*log(x))",
		"1/(sqrt(tan(2)^2)-tan(2)+x*log(x))", // -2*tan(2), and tan(2) < 0
		"sqrt(x)*exp(x^2)*sqrt(x+1)",
		"1/((a+b*e^(c+d*x))*x)", // e is Euler's number, also in a list of parameters that names it
		"e^(a+b*x-c*x^2)/x",
	} {
		t.Run(expr, func(t *testing.T) {
			if outcome := s180nOutcome(t, expr); outcome.Status != IntegrationStatusNonElementary {
				t.Fatalf("got %s %q, want non-elementary", outcome.Status, outcome.Formatted)
			}
		})
	}
}

func TestAgreeOnPartOfRealLine(t *testing.T) {
	for _, c := range []struct {
		f, g string
		want bool
	}{
		{"sqrt(x^2)", "x", true},
		{"sqrt(x^2)", "-x", true},
		{"sqrt((x^2+1)^2)", "-(x^2+1)", false},
		{"sqrt(x)*sqrt(x+1)", "sqrt(x^2+x)", true},
		{"sqrt(a^2)*x", "a*x", false}, // not for a < 0
		{"sqrt(a^2+1)*x", "sqrt(1+a^2)*x", true},
		{"cbrt(-1)*x", "-x", false},
		{"a*e^x/x", "a*exp(x)/x", true},
		{"unknownfunction(x)", "x", true}, // no value to compare
		{"10^12+x/10^6", "10^12", false},  // equal at float64 (Ferratica-06h36)
		{"10^12+x*(sqrt(2)*sqrt(3)-sqrt(6))", "10^12", true},
		{"10^12+x*(sqrt(x^2)-x)/10^6", "10^12", true}, // equal for x > 0
	} {
		if got := agreeOnPartOfRealLine(parse55txl(t, c.f), parse55txl(t, c.g), "x"); got != c.want {
			t.Errorf("%s and %s: got %v", c.f, c.g, got)
		}
	}
}

// TestPrincipalSignOfNumber: the builder takes the principal root of a square of a number, so these get their answers.
func TestPrincipalSignOfNumber(t *testing.T) {
	for _, zero := range []string{
		"sqrt(cos(1)^2)-cos(1)", "sqrt(tan(2)^2)+tan(2)", "sqrt(1-sin(1)^2)-cos(1)", "sqrt((tan(1)-2)^2)+tan(1)-2",
		"(cos(1)^2)^(3/2)-cos(1)^3",
	} {
		expr := "1/(" + zero + "+x*log(x))"
		outcome := s180nOutcome(t, expr)
		if outcome.Status != IntegrationStatusSuccess {
			t.Errorf("%s: got %s %q", expr, outcome.Status, outcome.Formatted)
			continue
		}
		if ok, why := ihRealAxisAccept(expr, outcome.Formatted, "x", nil); !ok {
			t.Errorf("%s: the answer %s: %s", expr, outcome.Formatted, why)
		}
	}
}

// TestDeclaredParameterEIsNotEulersNumber: e is a parameter where the request declares it, as many RUBI rows do, and
// Euler's number where it does not. cos(2.718...) is negative; for a parameter e the sign of cos(e) is open.
func TestDeclaredParameterEIsNotEulersNumber(t *testing.T) {
	const expr = "1/(sqrt(cos(e)^2)+cos(e)+x*log(x))"
	if outcome := s180nOutcome(t, expr); outcome.Status != IntegrationStatusSuccess {
		t.Errorf("Euler's number: got %s %q, want the integral of 1/(x*log(x))", outcome.Status, outcome.Formatted)
	}
	if outcome := s180nOutcome(t, expr, "e"); outcome.Status == IntegrationStatusSuccess || outcome.Status == IntegrationStatusNonElementary {
		t.Errorf("parameter e: got %s %q, but the integrand depends on the sign of cos(e)", outcome.Status, outcome.Formatted)
	}
	for _, params := range [][]string{nil, {"a", "b", "c", "d", "e", "m"}} {
		for _, proved := range []string{"e^(e*(c+d*x)^3)/(a+b*x)", "(e*x)^m/sinh(a+b/x)"} {
			if outcome := s180nOutcome(t, proved, params...); outcome.Status != IntegrationStatusNonElementary {
				t.Errorf("%s with parameters %v: got %s, want non-elementary", proved, params, outcome.Status)
			}
		}
	}
}
