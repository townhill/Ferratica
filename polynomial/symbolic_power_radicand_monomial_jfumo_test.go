package polynomial

import (
	"math/big"
	"strings"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
	"ferratica/parser"
)

// Ferratica-jfumo: the symbolic-power substitution U = x^m reaches a radicand that is a sum
// of monomials in x with two different exponents, a*x^j + b*x^n = x^j*(a + b*x^(n-j)), by moving
// x^(p*j) into the prefactor (RUBI 1.1.4.2, (c*x)^m*(a*x^j+b*x^n)^p).

// jfumoFamily are RUBI 1.1.4.2 rows whose radicand has two powers of x. Before jfumo they were
// answered in 2F1 after 1-530 s or ran past 120 s; RUBI's answers are elementary.
var jfumoFamily = []string{
	"(c*x)^(1/2)*sqrt(a/x^3+b*x^n)",      // line 510, 8m47s in the corpus run
	"sqrt(a/x+b*x^n)/(c*x)^(1/2)",        // two radicals of x in the prefactor and the integrand
	"x^(-1-1/2*j)*sqrt(a*x^j+b*x^n)",     // both exponents symbolic
	"(c*x)^(-1+1/2*j)/sqrt(a*x^j+b*x^n)", // the radical in the denominator
	"sqrt(a*x^3+b*x^n)/(c*x)^(5/2)",      // a positive rational exponent
	"sqrt((a+b*x^n)/x^2)",                // a monomial outside the sum, inside the radicand
	"1/((c*x)^(5/2)*sqrt(a/x^3+b*x^n))",  // ran past 120 s
	"(c*x)^(7/2)*(a/x^3+b*x^n)^(3/2)",    // ran past 120 s; power 3/2
	"(c*x)^(1/2)/(a*x+b*x^n)^(3/2)",      // ran past 120 s; power -3/2
	"1/(c^4*x^4*(a/x^2+b*x^n)^(3/2))",    // a constant power of c in the prefactor
	"c^5*x^5*(a/x^4+b*x^n)^(3/2)",        // even power of x pulled out
	"x^(-1-3/2*j)*(a*x^j+b*x^n)^(3/2)",   // symbolic j, power 3/2
	// Variations off the RUBI rows: signs and exponents the rows above do not reach.
	"x^(1/2)*sqrt(a/x^3-b*x^n)",    // a subtracted term
	"x^(1/2)*sqrt(-(a/x^3+b*x^n))", // mu = -1 outside the sum
	"(a/x^3+b*x^n)^(1/3)",          // p = 1/3, no prefactor: the rewrite moves x^(-1)
	"x^(1/2)/(a/x^3+b*x^n)^(-1/2)", // a negative p, in the denominator
}

func jfumoParams(in string) []string {
	var out []string
	for _, p := range []string{"a", "b", "c", "j", "n"} {
		if strings.Contains(in, p) {
			out = append(out, p)
		}
	}
	return out
}

func TestJfumoSymbolicPowerRadicandMonomial(t *testing.T) {
	for _, in := range jfumoFamily {
		t.Run(in, func(t *testing.T) {
			out, ok := symbolicPowerSubstitutionFallbackOutcome(in, "x", nil,
				&IntegrateOptions{AllowHeuristics: true, Params: jfumoParams(in)}, nil)
			if !ok {
				t.Fatalf("declined")
			}
			t.Logf("%s", out.Formatted)
			if strings.Contains(out.Formatted, "Hypergeometric") || strings.Contains(out.Formatted, "AppellF1") {
				t.Errorf("special-function answer where an elementary one exists: %s", out.Formatted)
			}
			b24MustCertify(t, in, out.Formatted)
		})
	}
}

// The plan of line 510: U = x^(n+3), prefactor exponent Q = 1/2 - 3/2 = -1, so j = 0.
func TestJfumoDecomposeLine510(t *testing.T) {
	parsed, errs := parser.Parse("(c*x)^(1/2)*sqrt(a/x^3+b*x^n)")
	if len(errs) > 0 {
		t.Fatalf("parse: %v", errs)
	}
	plan, ok := spsDecompose(parsed, "x")
	if !ok {
		t.Fatalf("declined")
	}
	if plan.j != 0 {
		t.Errorf("j = %d, want 0", plan.j)
	}
	rest := plan.n.plusConst(big.NewRat(-3, 1))
	if rest.c.Sign() != 0 || len(rest.coef) != 1 || rest.coef["n"] == nil || rest.coef["n"].Cmp(big.NewRat(1, 1)) != 0 {
		t.Errorf("U = x^(%s), want x^(n+3)", formatExpr(plan.n.expr()))
	}
}

// Declines: no exponent leaves a single power of x, a term that is not a monomial, a prefactor whose
// exponent is not an integer multiple of the remaining power minus one, and a radical with no
// prefactor that moves no power of x (outside the route's class before jfumo too).
func TestJfumoSymbolicPowerRadicandDeclines(t *testing.T) {
	for _, in := range []string{
		"1/sqrt(1+x^(1/3))",
		"sqrt(a+b*x^n)",
		"sqrt(a*x^n+b*x^m+c)/x",
		"sqrt(a/x^3+b*x^n+c*x^(2*n))/x",
		"(c*x)^(1/2)*sqrt(a/x^3+sin(x)*x^n)",
		"x^m*sqrt(a/x^3+b*x^n)",
	} {
		parsed, errs := parser.Parse(in)
		if len(errs) > 0 {
			t.Fatalf("%s: parse: %v", in, errs)
		}
		if plan, ok := spsDecompose(parsed, "x"); ok {
			t.Errorf("%s: decomposed with U = x^(%s), j = %d", in, formatExpr(plan.n.expr()), plan.j)
		}
	}
}

// End to end: line 510 and line 535 (1/((c*x)^(5/2)*sqrt(a/x^3+b*x^n))) took 8m47s and more than
// 120 s, all of it in parallel-Risch phase 4 under the merged-radical route, which now never runs.
func TestJfumoEndToEndElementary(t *testing.T) {
	for _, in := range []string{
		"(c*x)^(1/2)*sqrt(a/x^3+b*x^n)",
		"1/((c*x)^(5/2)*sqrt(a/x^3+b*x^n))",
	} {
		t.Run(in, func(t *testing.T) {
			type result struct {
				ans string
				err error
			}
			done := make(chan result, 1)
			start := time.Now()
			go func() {
				ans, err := IntegrateStringWithParams(in, "x", []string{"a", "b", "c", "n"})
				done <- result{ans, err}
			}()
			var r result
			select {
			case r = <-done:
			case <-time.After(loadbudget.Scale(60 * time.Second)):
				t.Fatalf("integrate %s did not finish in 60 s", in)
			}
			if r.err != nil {
				t.Fatalf("integrate %s: %v", in, r.err)
			}
			t.Logf("%s: %v: %s", in, time.Since(start).Round(time.Millisecond), r.ans)
			if strings.Contains(r.ans, "Hypergeometric") {
				t.Errorf("special-function answer where an elementary one exists: %s", r.ans)
			}
			b24MustCertify(t, in, r.ans)
		})
	}
}
