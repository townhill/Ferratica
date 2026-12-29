package polynomial

import (
	"math"
	"strings"
	"testing"

	"ferratica/ast"
)

// Ferratica-06h36: a constant that is 0 only for a non-principal root was lost, and the answer passed the final
// check when the lost part was small.

// derivativeError06h36 is the largest relative difference between the derivative of answer and the integrand, at 256 bits
// at points on both sides of 0 and off the real line. It does not use the refuter.
func derivativeError06h36(t *testing.T, integrand, answer string) float64 {
	t.Helper()
	return derivativeErrorAt06h36(t, integrand, answer, -1.3, 0.7, complex(1.1, 0.4))
}

func derivativeErrorAt06h36(t *testing.T, integrand, answer string, points ...complex128) float64 {
	t.Helper()
	right := parse55txl(t, integrand)
	sum := answerHasRootSum(answer)
	var left ast.Expr
	var blocks []numericRootSumBlock
	var roots []rsBlockRoots
	if sum {
		var err error
		if left, blocks, err = rsBuildEnvExpr(answer); err != nil {
			t.Fatalf("%s: %v", answer, err)
		}
		var ok bool
		if roots, ok = rsRecoverBindingRoots(blocks, nil, "x"); !ok {
			t.Fatalf("%s: no roots", answer)
		}
	} else {
		left = parse55txl(t, answer)
	}
	worst := 0.0
	for _, x := range points {
		diff, den, ok := rsBigDiffWith(left, right, blocks, roots, nil, "x", x, func(env *rsBigEnv) {
			env.extended, env.realAxis = true, imag(x) == 0
		})
		if !ok {
			t.Fatalf("%s: no value of %s at %v", integrand, answer, x)
		}
		rel, _ := rsBFloat().Quo(rsBigAbs(diff), den).Float64()
		worst = math.Max(worst, rel)
	}
	return worst
}

// TestSmallConstantsAreKept: the antiderivative contains the constant, whatever its size, and a division by it is not one
// by 0.
func TestSmallConstantsAreKept(t *testing.T) {
	integrands := []string{
		"x+(sqrt(sin(x)^2)-sin(x))/1000",
		"x+(cbrt(x^3)-x)/1000", "x+(cbrt(x^3)-x)/10^12", "x+(x^4)^(1/4)/1000", "x+(exp(log(x^3)/3)-x)/1000",
		"1/(x+1+(cbrt(x^3)-x)/1000)", "sqrt(x+4+(cbrt(x^3)-x)/1000)",
		"log(1+(x^3/(x+1)^3)^(1/3)/1000)",
		"(x+1)/(x^3+(x^6)^(1/3)/1000)^2",
		"10^12+exp(x)/x*(cbrt(x^3)-x)",
		"1/(x^5-x-1+(cbrt(-1)+1)/10^9)",
		"exp(x)/(exp(5*x)-exp(x)-1+(cbrt(-1)+1)/10^9)",
		"exp(x^2)*(1+(cbrt(-1)+1)*(3-i*sqrt(3))/3*x^2)",
		"10^12+1/log(x)*(1-(cbrt(-1)+1)*(3-i*sqrt(3))/6)", // the coefficient of 1/log(x) is 0
	}
	for _, c := range []string{"cbrt(-1)+1", "cbrt(-8)+2", "(-1)^(2/3)-1", "(-1)^(1/5)+1", "exp(log(-8)/3)+2", "sqrt(-2)*sqrt(-3)-sqrt(6)"} {
		for _, form := range []string{
			"x+(C)/1000", "x+(C)/10^12", "x+(C)*10^20", "1/(x+(C)/10^9)", "exp(x)+x*(C)/10^9",
			"x/(C)", "1/((C)*x)", "1/(x*(C)+(C)^2)", "exp(x/(C))",
		} {
			integrands = append(integrands, strings.ReplaceAll(form, "C", c))
		}
	}
	for _, integrand := range integrands {
		t.Run(integrand, func(t *testing.T) {
			t.Parallel()
			outcome, err := IntegrateExpr(integrand, "x", nil)
			// A root sum with i in its polynomial is returned without a certificate.
			if err != nil || outcome.Status != IntegrationStatusSuccess && !answerHasRootSum(outcome.Formatted) {
				t.Fatalf("got %+v, %v", outcome, err)
			}
			if worst := derivativeError06h36(t, integrand, outcome.Formatted); worst > 1e-30 {
				t.Errorf("the derivative of %s differs by %g", outcome.Formatted, worst)
			}
		})
	}
}

// TestSmallPartOfAPiecewiseIntegrand: the piece for x > 0 is an integral of its own, whose answer must be right for every x.
func TestSmallPartOfAPiecewiseIntegrand(t *testing.T) {
	for _, scale := range []string{"1000", "10^9"} {
		small := "(cbrt(x^3)-x)/" + scale
		outcome, err := integrateStringOutcome("max(x,0)+"+small, "x", nil, AlgebraicLogDisplayExplicit)
		if err != nil || outcome.Status != IntegrationStatusSuccess {
			t.Fatalf("got %+v, %v", outcome, err)
		}
		pieces := strings.Split(strings.TrimSuffix(strings.TrimPrefix(outcome.Formatted, "piecewise("), ")"), ", ")
		if len(pieces) != 3 || pieces[1] != "x <= 0" {
			t.Fatalf("got %s", outcome.Formatted)
		}
		if worst := derivativeErrorAt06h36(t, small, pieces[0], -1.3); worst > 1e-30 {
			t.Errorf("the derivative of %s differs from %s by %g", pieces[0], small, worst)
		}
		if worst := derivativeError06h36(t, "x+"+small, pieces[2]); worst > 1e-30 {
			t.Errorf("the derivative of %s differs from x+%s by %g", pieces[2], small, worst)
		}
	}
}

// TestSmallLostPartIsNoAnswer: these have no antiderivative that the engine finds. It gave one for the integrand without
// the small part.
func TestSmallLostPartIsNoAnswer(t *testing.T) {
	for _, integrand := range []string{
		"x^x*(cbrt(-1)+1)/10^12+x", "log(x+(x^3)^(2/3)/10^9)", "sin(x)*(x^3+cbrt(8*x^3)/10^9)",
	} {
		t.Run(integrand, func(t *testing.T) {
			t.Parallel()
			outcome, err := IntegrateExpr(integrand, "x", nil)
			if err != nil || outcome.Status == IntegrationStatusNonElementary {
				t.Fatalf("got %+v, %v", outcome, err)
			}
			if outcome.Status != IntegrationStatusSuccess {
				return
			}
			if worst := derivativeError06h36(t, integrand, outcome.Formatted); worst > 1e-30 {
				t.Errorf("the derivative of %s differs by %g", outcome.Formatted, worst)
			}
		})
	}
}

// TestAnswerWithoutValueOnARealInterval: a component's answer that divides by a constant which is 0 for some real x.
func TestAnswerWithoutValueOnARealInterval(t *testing.T) {
	for _, c := range []struct {
		answer, factor string
		want           bool
	}{
		{"x*(1-(x^3)^(1/3)/x)/(1-(x^3)^(1/3)/x)", "x", true},                             // no value for x > 0
		{"x*(1-((x^2+1)^3)^(1/3)/(x^2+1))/(1-((x^2+1)^3)^(1/3)/(x^2+1))", "x^2+1", true}, // none for real x
		{"x*(2-(x^3)^(1/3)/x)/(2-(x^3)^(1/3)/x)", "x", false},
		{"x+log(x)/log(x)", "x", false},
	} {
		if got := noValueOnRealInterval(c.answer, "1", parse55txl(t, "1"), "x", []ast.Expr{parse55txl(t, c.factor)}); got != c.want {
			t.Errorf("%s as an antiderivative of 1: got %v", c.answer, got)
		}
	}
}

// TestRoundingHidesNoZeroDivisor: ((x-c)^3)^(1/3)/(x-c) is 1 for x > c, and at some sample points beyond each of these c
// its float64 value is not.
func TestRoundingHidesNoZeroDivisor(t *testing.T) {
	const kappa = "((x-c)^3)^(1/3)/(x-c)"
	for _, c := range []struct {
		shift, answer string
		want          bool
	}{
		{"20", "x*(1-kappa)/(1-kappa)", true},
		{"13", "x*(1-kappa)/(1-kappa)", true},
		{"(41/10)", "x*(1-kappa)/(1-kappa)", true},
		{"a", "x*(1-kappa)/(1-kappa)", true}, // for every binding of the parameter
		{"20", "x+(1-kappa)*log(1-kappa)", true},
		{"20", "x*(2-kappa)/(2-kappa)", false},
		{"20", "x+1/log(x-29)", false}, // no value at x = 30, which is one point of the interval
	} {
		answer := strings.ReplaceAll(strings.ReplaceAll(c.answer, "kappa", kappa), "c", c.shift)
		parsed := parse55txl(t, "1/(1+a^2)")
		if got := noValueOnRealInterval(answer, "1/(1+a^2)", parsed, "x", []ast.Expr{parse55txl(t, "x-"+c.shift)}); got != c.want {
			t.Errorf("%s: got %v", answer, got)
		}
	}
}

// TestAnswerUndefinedBeyondAKinkIsWithheld: the answer for a generic kappa divides by kappa-1, which is 0 for x > c.
func TestAnswerUndefinedBeyondAKinkIsWithheld(t *testing.T) {
	for _, c := range []string{"3", "8", "13", "20", "33", "41/10"} {
		integrand := "1/(x-((x-" + c + ")^3)^(1/3))"
		outcome, err := IntegrateExpr(integrand, "x", nil)
		if err != nil {
			t.Fatal(err)
		}
		if outcome.Status != IntegrationStatusUnsupported {
			t.Errorf("%s: %s: %s", integrand, outcome.Status, outcome.Formatted)
		}
	}
}
