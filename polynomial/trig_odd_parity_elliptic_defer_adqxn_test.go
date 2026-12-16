package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
	"ferratica/parser"
)

// RUBI 4.2.3.1 rows 322, 323, 329, 341 (Ferratica-adqxn): the odd-parity chain's kappa chart
// sent a genus-1 image to the exact core, whose parametric torsion decision ran past ten minutes, before
// the elliptic reduction that answers these rows in seconds could run.
func TestCosineRadicalSecantRowsReachEllipticReductionAdqxn(t *testing.T) {
	for _, tc := range []struct{ expr, rubi string }{
		{"(A+B*cos(c+d*x))*sec(c+d*x)/(a+b*cos(c+d*x))^(1/2)", "2*B*elliptic_f(1/2*(c+d*x),2*b/(a+b))*sqrt((a+b*cos(c+d*x))/(a+b))/(d*sqrt(a+b*cos(c+d*x)))+2*A*elliptic_pi(2,1/2*(c+d*x),2*b/(a+b))*sqrt((a+b*cos(c+d*x))/(a+b))/(d*sqrt(a+b*cos(c+d*x)))"},
		{"(A+B*cos(c+d*x))*sec(c+d*x)^2/(a+b*cos(c+d*x))^(1/2)", "-A*elliptic_e(1/2*(c+d*x),2*b/(a+b))*sqrt(a+b*cos(c+d*x))/(a*d*sqrt((a+b*cos(c+d*x))/(a+b)))+A*elliptic_f(1/2*(c+d*x),2*b/(a+b))*sqrt((a+b*cos(c+d*x))/(a+b))/(d*sqrt(a+b*cos(c+d*x)))-(A*b-2*a*B)*elliptic_pi(2,1/2*(c+d*x),2*b/(a+b))*sqrt((a+b*cos(c+d*x))/(a+b))/(a*d*sqrt(a+b*cos(c+d*x)))+A*sqrt(a+b*cos(c+d*x))*tan(c+d*x)/(a*d)"},
		{"(A+B*cos(c+d*x))*sec(c+d*x)/(a+b*cos(c+d*x))^(3/2)", "2*b*(A*b-a*B)*sin(c+d*x)/(a*(a^2-b^2)*d*sqrt(a+b*cos(c+d*x)))-2*(A*b-a*B)*elliptic_e(1/2*(c+d*x),2*b/(a+b))*sqrt(a+b*cos(c+d*x))/(a*(a^2-b^2)*d*sqrt((a+b*cos(c+d*x))/(a+b)))+2*A*elliptic_pi(2,1/2*(c+d*x),2*b/(a+b))*sqrt((a+b*cos(c+d*x))/(a+b))/(a*d*sqrt(a+b*cos(c+d*x)))"},
		{"(a*B+b*B*cos(c+d*x))*sec(c+d*x)/(a+b*cos(c+d*x))^(3/2)", "2*B*elliptic_pi(2,1/2*(c+d*x),2*b/(a+b))*sqrt((a+b*cos(c+d*x))/(a+b))/(d*sqrt(a+b*cos(c+d*x)))"},
	} {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			done := make(chan string, 1)
			go func() {
				got, _ := IntegrateStringWithParams(tc.expr, "x", []string{"A", "B", "a", "b", "c", "d"})
				done <- got
			}()
			select {
			case got := <-done:
				if strings.TrimSpace(got) == "" || isNonElementaryOutputString(got) {
					t.Fatalf("%s: expected an elliptic answer, got %q", tc.expr, got)
				}
				if !RubiResultEquivalent(tc.expr, "x", got, tc.rubi) {
					t.Fatalf("%s: answer %q is not equivalent to RUBI's %q", tc.expr, got, tc.rubi)
				}
			case <-time.After(loadbudget.Scale(120 * time.Second)):
				t.Fatalf("%s: no answer within the bound", tc.expr)
			}
		})
	}
}

func TestOddParityEllipticOwnedAdqxn(t *testing.T) {
	for _, tc := range []struct {
		expr string
		want bool
	}{
		{"(A+B*cos(c+d*x))*sec(c+d*x)/sqrt(a+b*cos(c+d*x))", true},
		{"sec(c+d*x)^2*(a+b*cos(c+d*x))^(3/2)", true},
		{"csc(x)^2/sqrt(a+b*sin(x))", true},
		{"sec(x)/(2+b*cos(x))^(5/2)", true},
		{"sec(x)*sqrt(b*cos(x))", true},
		// Numeric radicands keep their route order.
		{"sec(x)/sqrt(2+3*cos(x))", false},
		// Degenerate: A = B or A = -B makes the half-angle radical a perfect square.
		{"sec(x)/sqrt(a+a*cos(x))", false},
		{"sec(x)/sqrt(a-a*cos(x))", false},
		// Not linear in one sin or cos call.
		{"sec(x)/sqrt(a+b*sec(x))", false},
		{"sec(x)/sqrt(a+b*cos(x)^2)", false},
		{"sec(x)/sqrt(a+b*cos(x)+c*sin(x))", false},
		{"sec(x)/sqrt(a+b*cos(x)+x)", false},
		// Two radicals, and a symbolic exponent.
		{"sec(x)/(sqrt(a+b*cos(x))*sqrt(c+d*cos(x)))", false},
		{"sec(x)*(a+b*cos(x))^p", false},
		// No radical at all.
		{"sec(x)*(a+b*cos(x))", false},
	} {
		parsed, errs := parser.Parse(tc.expr)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("%s: parse failed: %v", tc.expr, errs)
		}
		if got := oddParityEllipticOwned(parsed, "x"); got != tc.want {
			t.Fatalf("%s: oddParityEllipticOwned = %v, want %v", tc.expr, got, tc.want)
		}
	}
}
