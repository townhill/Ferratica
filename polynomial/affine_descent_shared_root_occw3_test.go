package polynomial

import (
	"os"
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-occw3. The affine descent's compressed image treats the radicand's coefficients
// as independent of another linear factor's; when the radicand vanishes at that factor's root (b*x^2
// + a*x at x = 0), the generic answer's log term for the factor divides by an expression that is 0
// after specialisation, and the route shipped that 0/0 "answer" (Abbasi rows 26744, 26752, 27000 of
// RUBI 1.1.6.5 and 1.1.6.7; Bronstein §2.8 p.68: a generic formula is valid only where it
// specializes well). Every member must now get a CORRECT answer, checked here independently of the
// route that produced it: no divisor identically 0, numeric differentiation, principal-branch
// complex differentiation at parameter bindings of both signs, and a tampered copy that must fail.
// A rendered root sum is checked by the rendered evaluator against the integrand.
var occw3Params = []string{"a", "b", "c", "d", "e", "f", "A", "B"}

// The three RUBI rows, and members with other powers of the shared factor, both signs of the
// parameters, the radical in the denominator and a further linear factor.
var occw3SharedRootFamily = []string{
	"(b*x^2+a*x)^(1/2)/x^2/(d*x+c)",         // Abbasi 26744 (RUBI 1.1.6.5)
	"(b*x^2+a*x)^(1/2)/x^2/(d*x+c)^2",       // Abbasi 26752 (RUBI 1.1.6.5)
	"(B*x+A)*(b*x^2+a*x)^(1/2)/x^2/(d*x+c)", // Abbasi 27000 (RUBI 1.1.6.7)
	"sqrt(b*x^2+a*x)/(x*(d*x+c))",           // the descent's sqrt(0)*log(.../0) passed float checks; now declined
	"sqrt(b*x^2+a*x)/(x^3*(d*x+c))",
	"sqrt(b*x^2-a*x)/(x^2*(d*x-c))",
	"sqrt(a*x-b*x^2)/(x^2*(c-d*x))",
	"1/(x^2*(d*x+c)*sqrt(b*x^2+a*x))",
	"(b*x^2+a*x)^(3/2)/(x^2*(d*x+c))",
	"sqrt(b*x^2+a*x)/(x^2*(d*x+c)*(e*x+f))",
}

// Members that take tens of seconds: the shared root is not at the origin, so the image keeps a
// parametric or shifted factor.
var occw3SharedRootFamilySlow = []string{
	"sqrt((x-1)*(b*x+a))/((x-1)^2*(d*x+c))",
}

func TestAffineDescentSharedRootFamilyAnswersAreCorrect(t *testing.T) {
	family := occw3SharedRootFamily
	if os.Getenv("BL_SLOW_TESTS") == "1" {
		family = append(append([]string{}, family...), occw3SharedRootFamilySlow...)
	}
	for _, expr := range family {
		t.Run(expr, func(t *testing.T) {
			out, err := IntegrateExpr(expr, "x", &IntegrateOptions{Params: occw3Params, AllowSplit: true, AllowHeuristics: true, Verify: true})
			if err != nil || out == nil {
				t.Fatalf("no outcome: %v", err)
			}
			answer := strings.TrimSpace(out.Formatted)
			if answer == "" || IsNoElementaryAnswerOutput(answer) {
				t.Fatalf("no answer (status %s): the integral is elementary", out.Status)
			}
			assertOccw3AnswerIsAnAntiderivative(t, expr, answer)
		})
	}
}

// assertOccw3AnswerIsAnAntiderivative checks answer against expr without trusting any route.
func assertOccw3AnswerIsAnAntiderivative(t *testing.T, expr, answer string) {
	t.Helper()
	if answerHasRootSum(answer) {
		if why := rootSumDividesByHiddenZero(answer, occw3Params); why != "" {
			t.Fatalf("the answer is undefined: %s\n%s", why, answer)
		}
		if verifyRenderedRootSumNumeric(expr, answer, "x") != renderedMatch {
			t.Fatalf("rendered root sum does not differentiate to the integrand:\n%s", answer)
		}
		return
	}
	parsed, errs := parser.Parse(answer)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("unparseable answer %q", answer)
	}
	if why := answerDividesByIdenticalZero(parsed); why != "" {
		t.Fatalf("the answer is undefined: %s\n%s", why, answer)
	}
	if verifyAntiderivativeNumericVerdict(expr, answer, "x", occw3Params) != numericDerivativePass {
		t.Fatalf("answer failed the independent derivative check:\n%s", answer)
	}
	if !radicalTransportVerifies(answer, expr, "x", radicalTransportBindings(radicalTransportParams("x", mustParseForTest(t, expr), parsed))) {
		t.Fatalf("answer failed the complex derivative checks with both signs of parameters:\n%s", answer)
	}
	if verifyAntiderivativeNumericVerdict(expr, "(101/100)*("+answer+")", "x", occw3Params) != numericDerivativeFail {
		t.Fatalf("a tampered answer must not certify")
	}
}

// The route itself, not only the gate behind it: on row 26744 the descent declines, or answers
// correctly. Its specialised answer used to divide by an identically zero expression.
func TestAffineDescentDeclinesSpecialisationThatDividesByZero(t *testing.T) {
	expr := "(b*x^2+a*x)^(1/2)/x^2/(d*x+c)"
	opts := &IntegrateOptions{Params: []string{"a", "b", "c", "d"}, AllowSplit: true, AllowHeuristics: true, Verify: true}
	res, _, ok := tryIntegrateParameterAffineDescentDetailed(mustParseForTest(t, expr), "x", opts, true)
	if !ok {
		return
	}
	assertOccw3AnswerIsAnAntiderivative(t, expr, res)
}
