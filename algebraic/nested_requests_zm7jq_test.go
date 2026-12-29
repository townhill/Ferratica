package algebraic

import (
	"strings"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
	"ferratica/polynomial"
)

// Ferratica-zm7jq: derivatives of nested functions that ran into their time limit or came back
// undecided. Each family names the cause it guards.

func provedElementary(t *testing.T, antiderivative string, limit time.Duration) {
	t.Helper()
	integrand, err := polynomial.DifferentiateString(antiderivative, "x")
	if err != nil {
		t.Errorf("D(%s): %v", antiderivative, err)
		return
	}
	start := time.Now()
	outcome, err := polynomial.IntegrateExpr(integrand, "x", nil)
	if err != nil || outcome == nil {
		t.Errorf("D(%s): %v", antiderivative, err)
		return
	}
	if outcome.Semantics != polynomial.IntegrationSemanticProvedElementary {
		t.Errorf("D(%s): %s, answer %s", antiderivative, outcome.Semantics, outcome.Formatted)
	}
	if spent := time.Since(start); spent > loadbudget.Scale(limit) {
		t.Errorf("D(%s): %v, the limit is %v", antiderivative, spent, loadbudget.Scale(limit))
	}
}

func provedFamily(t *testing.T, limit time.Duration, antiderivatives ...string) {
	t.Helper()
	for _, f := range antiderivatives {
		name := strings.NewReplacer("/", ":", " ", "").Replace(f)
		t.Run(name, func(t *testing.T) { provedElementary(t, f, limit) })
	}
}

// The searches that follow the core do not run once it has certified an answer.
func TestCertifiedCoreAnswerEndsTheSearch(t *testing.T) {
	provedFamily(t, 20*time.Second,
		"(log(tan(x)+2))/(1+log(log(x+1)+2))",
		"(log(log(log(x+1)+3)+3))/(1+1/(exp(-x^2)+x))",
		"(log(exp(exp(-x^2))+3))/(1+log(exp(-x^2)+3))",
		"(1/(exp(x)+x))^2+1/(3+(atan(x))*(log(x)))",
	)
}

// y^2 = x + 5 was used to rewrite x as y^2 (substituteInPolyOverField).
func TestRadicandWithAConstantTermKeepsTheVariable(t *testing.T) {
	provedFamily(t, 20*time.Second,
		"sqrt(x+6)+log(3+sqrt(log(x)+5))",
		"sqrt(x+6)+log(3+sqrt(exp(x)+5))",
		"sqrt(x+6)+log(b+sqrt(tan(x)+5))",
		"sqrt(x+1)+log(2+sqrt(x+5))",
	)
}

// sqrt(u) and u^(3/2) for a quotient u gave two dependent radicals.
func TestHalfPowersOfAQuotientShareOneRadical(t *testing.T) {
	provedFamily(t, 20*time.Second,
		"exp(x)/(1+sqrt((5*x+1)/x))",
		"log(1+sqrt((x+1)/x))",
		"((exp(exp(x))+x)^2)/(1+sqrt(1/x+5))",
	)
	for _, integrand := range []string{
		"sqrt((x+1)/x)/(1+((x+1)/x)^(3/2))",
		"exp(x)*sqrt((x+1)/x)+exp(x)*((x+1)/x)^(3/2)",
	} {
		outcome, err := polynomial.IntegrateExpr(integrand, "x", nil)
		if err != nil || outcome == nil {
			t.Errorf("%s: %v", integrand, err)
			continue
		}
		if s := outcome.Semantics; s != polynomial.IntegrationSemanticProvedElementary && s != polynomial.IntegrationSemanticProvedNonElementary {
			t.Errorf("%s: undecided (%s): %s", integrand, s, outcome.Formatted)
		}
	}
}

// Correct answers in towers with radicals had no certificate (tower_ring_check.go).
func TestAnswersInMixedTowersAreCertified(t *testing.T) {
	provedFamily(t, 20*time.Second,
		"sqrt(x^2+1)*x^(1/3)*log(x^2+1)",
		"(exp(2*x)*atan(x))/(1+log(sqrt(x^2+1)+2))",
		"(atan(x)*exp(x))^2+1/(3+log(x+1)*sqrt(x^2+1))",
		"a*(1/(tan(x)+x)+x)^2+log(b+sqrt(exp(-x^2)+5))",
	)
}

// Residues that are free parameters, over a radical.
func TestParametricResiduesOverARadical(t *testing.T) {
	provedFamily(t, 20*time.Second,
		"log(x)*exp(2*x)-c*log(2+sqrt(x^2+1)*exp(x))",
		"c*log(2+sqrt(x^2+1)*exp(x))",
		"a*log(2+sqrt(x^2+1)*exp(x))+b*log(3+sqrt(x^2+1)*exp(x))",
		"a*log(2+sqrt(x+1)*log(x))",
	)
}

// The Weierstrass form of 1/(sin(x)+x) was printed as 1/x (DetectOnePlusT2Power).
func TestSineDenominatorsKeepTheirSine(t *testing.T) {
	provedFamily(t, 20*time.Second,
		"1/(sin(x)+x)",
		"1/(sin(x)+x)-c*log(2+(sin(x)-x)^2)",
		"x/(2*sin(x)+x^2)",
		"exp(x)/(sin(x)+x)",
		"1/(sin(x)-cos(x)+x)",
	)
}

// A pole that Hermite reduction had removed stayed in the denominator that ResidueReduce was given.
func TestTwoPolesOverARadical(t *testing.T) {
	provedFamily(t, 30*time.Second,
		"(1/(exp(x)+x))^2+log(3+sqrt(x)*exp(x))",
		"(log(exp(2*x)^2+1))^2+1/(3+exp(x)*sqrt(x))",
	)
}
