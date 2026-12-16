package polynomial

// RUBI 3.3 line 292 (Ferratica-xmt6s): (1+x)/(log(x)*(x+log(x))) = li(x) + log(log(x)) - log(x+log(x)),
// by partial fractions in the logarithm over the coprime factors of the denominator (integrate_log_pole_split.go).

import (
	"math"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
)

// The split is an identity: the pieces add up to the integrand at real points, for each shape of denominator.
func TestLogPoleSplitPiecesAddUpToTheIntegrand_q83jk(t *testing.T) {
	values := map[string]float64{"a": 0.7, "b": 1.3, "c": -0.6}
	for _, c := range []struct {
		integrand string
		params    []string
		pieces    int
	}{
		{"(1+x)/(log(x)*(x+log(x)))", nil, 2},
		{"(1+x)/(ln(x)*(x+ln(x)))", nil, 2},
		{"(1+x)/(log(x)^2*(x+log(x)))", nil, 2},
		{"(1+x)/(log(x)*(x+log(x))^2)", nil, 2},
		{"(a+b*x)/(x*log(x)*(a+b*log(x)))", []string{"a", "b"}, 2},
		{"(1+3*x)/(log(3*x)*(3*x+log(3*x)))", nil, 2},
		{"(c+x^2)*log(x)^3/(log(x)*(x+c*log(x))*(1+log(x)))", []string{"c"}, 3},
		{"x/((1+log(x))*(2+log(x))*(3+x*log(x)))", nil, 3},
		// written factors with a common divisor: the squarefree split log(x)^2, 1+log(x) (inverseCallPartialFraction)
		{"1/(log(x)*(log(x)+log(x)^2))", nil, 2},
	} {
		parsed := ve7d1Parse(t, c.integrand)
		pieces, why := logPoleSplitPieces(parsed, "x", c.params)
		if why != "" || len(pieces) != c.pieces {
			t.Errorf("%s: %d pieces (%s), want %d", c.integrand, len(pieces), why, c.pieces)
			continue
		}
		var sum ast.Expr
		for _, p := range pieces {
			sum = egAdd(sum, p)
		}
		for _, x := range []float64{0.37, 1.9, 4.3} {
			got, want := pfgoMustEval(t, sum, x, values), pfgoMustEval(t, parsed, x, values)
			if cmplx.Abs(got-want) > 1e-10*math.Max(1, cmplx.Abs(want)) {
				t.Errorf("%s at x=%g: pieces sum to %v, integrand %v", c.integrand, x, got, want)
			}
		}
	}
}

func TestLogPoleSplitDeclinesOutsideItsShape_q83jk(t *testing.T) {
	for _, integrand := range []string{
		"1/log(x)",                          // one factor
		"(1+x)/(x*log(x))",                  // one factor containing the logarithm
		"1/(log(x)*log(x+1))",               // two logarithms
		"1/(log(x)*(x+sqrt(log(x))))",       // not rational in the logarithm
		"1/(log(x)*(sqrt(x)+log(x)))",       // not rational in x
		"exp(x)/(log(x)*(x+log(x)))",        // not rational in x
		"1/(log(x)^(1/2)*(x+log(x)))",       // a fractional power of the logarithm
		"(1+x)*log(x)*(x+log(x))",           // no denominator
		"1/(log(a)*(x+log(a)))",             // the logarithm does not contain the variable
		"1/(x*(1+x))",                       // no logarithm
		"1/(log(x)*(x+log(x)))*sin(log(x))", // the logarithm inside another function as well
		// i is an indeterminate of the coefficient field here: the factors are i times each other, not coprime.
		"(1+x)/((x-i*log(x))*(i*x+log(x)))",
		"(1+x)/(log(x)^2*(a+b*x+c*log(x))^4*(d+x*log(x))^3)", // degree 9 in the logarithm: the hang guard
	} {
		if pieces, why := logPoleSplitPieces(ve7d1Parse(t, integrand), "x", []string{"a"}); why == "" {
			t.Errorf("%s: split into %d pieces, want a decline", integrand, len(pieces))
		}
	}
}

func TestIntegrateLogPoleSplit_q83jk(t *testing.T) {
	for _, c := range []struct {
		integrand string
		params    []string
	}{
		{"(1+x)/(log(x)*(x+log(x)))", nil}, // the reported row
		{"(1+x)/(ln(x)*(x+ln(x)))", nil},
		{"(1+3*x)/(log(3*x)*(3*x+log(3*x)))", nil},
		{"(c+x)/(log(x)*(x+c*log(x)))", []string{"c"}},
		{"(a+b*x)/(x*log(x)*(a+b*log(x)))", []string{"a", "b"}},
	} {
		t.Run(c.integrand, func(t *testing.T) {
			answer := q83jkIntegrate(t, c.integrand, c.params)
			if !q83jkHasAnswer(answer) {
				t.Fatalf("no answer: %s", answer)
			}
			if ver := verifyHypergeometricAnswerByComplexAD(c.integrand, answer, "x"); !ver.Certifies() {
				t.Errorf("the answer does not certify (%+v): %s", ver, answer)
			}
			if ver := verifyHypergeometricAnswerByComplexAD(c.integrand, "(11/10)*("+answer+")", "x"); ver.Certifies() {
				t.Errorf("an 11/10 copy of the answer certifies: %+v", ver)
			}
		})
	}
}

// The reported answer against RUBI's, on the real line x > 1: both are antiderivatives, so their difference is
// constant.
func TestLogPoleSplitAgreesWithTheReferenceAnswer_q83jk(t *testing.T) {
	answer := ve7d1Parse(t, q83jkIntegrate(t, "(1+x)/(log(x)*(x+log(x)))", nil))
	reference := ve7d1Parse(t, "Ei(log(x))+log(log(x))-log(x+log(x))")
	base := pfgoMustEval(t, answer, 1.5, nil) - pfgoMustEval(t, reference, 1.5, nil)
	for _, x := range []float64{2.2, 3.7, 9.1} {
		if d := pfgoMustEval(t, answer, x, nil) - pfgoMustEval(t, reference, x, nil); cmplx.Abs(d-base) > 1e-9 {
			t.Errorf("x=%g: answer - reference = %v, at 1.5 it is %v", x, d, base)
		}
	}
}

// An unanswered piece is a decline, never a verdict; a proof by an earlier stage is kept; elementary siblings keep
// their elementary answers (the route is a last resort and does not run for them).
//
// The first two integrands have a piece over x+log(x) that the route cannot answer, so the route declines. They are
// not elementary, and the core proves it: with t = log(x), the residue at t = -x is -1/(1+x) for 1/(t*(x+t)), and
// it is 1/x for (1+x)/(t^2*(x+t)) after Hermite reduction. Neither is constant (Bronstein Theorem 5.6.1(ii), p.149).
// Since Ferratica-i4zj5 the public result is that proof; it must stay the core's certificate, not the route's.
func TestLogPoleSplitNeverReplacesAnAnswerOrAVerdict_q83jk(t *testing.T) {
	for _, integrand := range []string{"1/(log(x)*(x+log(x)))", "(1+x)/(log(x)^2*(x+log(x)))"} {
		outcome, err := IntegrateExpr(integrand, "x", &IntegrateOptions{AllowSplit: true, AllowHeuristics: true, Verify: true})
		if err != nil {
			t.Fatalf("%s: %v", integrand, err)
		}
		// The core's result keeps its elementary pieces (Hermite's rational part, the logs ResidueReduce found), so
		// the proof is a partial result with a certified reason, which prints as the verdict.
		if got := publicIntegrationText(outcome); got != "Non-elementary integral" {
			t.Errorf("%s: want the core's proof (the piece over x+log(x) has no answer), got %q (%s)", integrand, got, outcome.Status)
			continue
		}
		if er := outcome.ExactResult; er == nil || !strings.Contains(er.NonElementaryReason, "Theorem 5.6.1(ii)") {
			t.Errorf("%s: the verdict carries no residue-criterion reason: %+v", integrand, er)
		}
		if c := outcome.Certificate; c == nil || c.Method == logPoleSplitMethod || !strings.Contains(c.Reason, "Theorem 5.6.1(ii)") {
			t.Errorf("%s: the verdict is not the residue criterion's: %+v", integrand, c)
		}
	}
	if answer := q83jkIntegrate(t, "x/(log(x)*(1+log(x)))", nil); !isNonElementaryOutputString(answer) {
		t.Errorf("x/(log(x)*(1+log(x))): the proof of an earlier stage was replaced by %s", answer)
	}
	for _, c := range []struct {
		integrand string
		params    []string
	}{
		{"1/(x*log(x)*(1+log(x)))", nil},
		{"1/(x*log(x)*(a+b*log(x)))", []string{"a", "b"}},
		{"1/(x*(1+log(x))*(2+log(x)))", nil},
		{"(1+x)/(x*(x+log(x)))", nil},
	} {
		answer := q83jkIntegrate(t, c.integrand, c.params)
		if !q83jkHasAnswer(answer) || containsNamedSpecialFunction(answer) {
			t.Errorf("%s: want the elementary answer, got %s", c.integrand, answer)
		}
	}
}
