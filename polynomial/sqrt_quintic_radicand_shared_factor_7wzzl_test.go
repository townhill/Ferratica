package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Ferratica-7wzzl. RUBI 1.2.4.2 row 107, sqrt(a*x+b*x^3+c*x^5)/x^(3/2), never finished
// through IntegrateStringWithParams (60 s timeouts on 230b6a073 and 37c2f06be). The SIGQUIT dump put
// it in the exact core's log part (algebraic/log_part.go:2125 -> :2473, the norm-interpolation
// resultant) on the tower Q(a,b,c)(x)(y1)(y2), y1^2 = x*q, y2^2 = x, q = a+b*x^2+c*x^4, with the
// curve y2^2 = x handed to Trager and y1 left in its coefficient field. Both Trager App. A.1 splits
// had descended the single term to its own field u^2 = q first and returned undecided there, and the
// dispatcher then fell through to that call, outside Trager's setting (Ch.1 printed p.237).
//
// The fix has two parts, and every case below needs both:
//   - integrate_radical_compositum_isotypic.go claims a single-term compositum whose descended verdict
//     is undecided, so the core returns at once instead of running the out-of-scope call;
//   - the post-failure radicand-square-factor route merges square roots whose radicands share a factor
//     (radical_chain_shared_factor.go): sqrt(x*q)/x^(3/2) -> x*sqrt(q)/x^2 up to a locally constant
//     unit, integrates sqrt(q)/x through the pipeline (u = x^2) and writes the answer back through the
//     integrand's own radicals.
//
// Mutation-checked: without the first part the first, third and fourth cases hit the 60 s bound (the
// second takes about 40 s) and TestRadicalCompositumSingleTermUndecidedIsClaimed fails; without the
// second every answer case ends undecided.
// The variations change the pole order, the sign of b, the shared factor (x^3 instead of x), and the
// exponents of the two radicals (rows 108, 110 and 112, undecided before).
var sqrtQuinticSharedFactorCases = []string{
	"sqrt(a*x+b*x^3+c*x^5)/x^(3/2)", // RUBI 1.2.4.2 row 107
	"sqrt(a*x+b*x^3+c*x^5)/x^(7/2)",
	"sqrt(a*x-b*x^3+c*x^5)/x^(3/2)",
	"sqrt(a*x^3+b*x^5+c*x^7)/x^(5/2)",
	"x^(3/2)/sqrt(a*x+b*x^3+c*x^5)",   // RUBI 1.2.4.2 row 112
	"x^(3/2)*(a*x+b*x^3+c*x^5)^(3/2)", // RUBI 1.2.4.2 row 108
	"(a*x+b*x^3+c*x^5)^(3/2)/sqrt(x)", // RUBI 1.2.4.2 row 110
}

var sqrtQuinticSharedFactorParams = []string{"a", "b", "c"}

func sqrtQuinticSharedFactorKey(integrand string) string {
	return blPolySubprocKey("sqrt-quintic-shared-factor-7wzzl", integrand)
}

// sqrtQuinticCertifiedVerdictCase is a sibling whose descended field carries Trager's hyperelliptic
// infinity certificate. The shared-factor merge must not run over it: its inner request would answer the
// merged image in AppellF1, which is not a disproof of the verdict (outcomeCarriesNonElementaryCertificate).
const sqrtQuinticCertifiedVerdictCase = "sqrt(a*x+b*x^3+c*x^5)/x^(5/2)"

func init() {
	for _, in := range sqrtQuinticSharedFactorCases {
		BLRegisterSubprocCase(sqrtQuinticSharedFactorKey(in), func(t *testing.T) {
			got, err := IntegrateStringWithParams(in, "x", sqrtQuinticSharedFactorParams)
			if err != nil {
				t.Fatalf("%s: %v", in, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("%s: no elementary answer for an elementary integrand: %s", in, got)
			}
			if v := verifyAntiderivativeNumericVerdict(in, got, "x", sqrtQuinticSharedFactorParams); v != numericDerivativePass {
				t.Fatalf("%s: answer failed the real derivative check (verdict %d): %s", in, v, got)
			}
			if !radicalTransportVerifies(got, in, "x", radicalTransportBindings(sqrtQuinticSharedFactorParams)) {
				t.Fatalf("%s: answer failed the complex derivative checks with both signs of the parameters: %s", in, got)
			}
			if v := verifyAntiderivativeNumericVerdict(in, "(101/100)*("+got+")", "x", sqrtQuinticSharedFactorParams); v != numericDerivativeFail {
				t.Fatalf("%s: a tampered answer was not refuted (verdict %d)", in, v)
			}
		})
	}
	BLRegisterSubprocCase(sqrtQuinticSharedFactorKey(sqrtQuinticCertifiedVerdictCase), func(t *testing.T) {
		got, err := IntegrateStringWithParams(sqrtQuinticCertifiedVerdictCase, "x", sqrtQuinticSharedFactorParams)
		if err != nil {
			t.Fatalf("%s: %v", sqrtQuinticCertifiedVerdictCase, err)
		}
		// RUBI batch 20 (Ferratica-khymv): a certified Appell F1 / 2F1 answer after the verdict agrees with it (a
		// special-function antiderivative, not an elementary one); an elementary or uncertified answer still fails.
		if strings.TrimSpace(got) != "Non-elementary integral" && !specialAnswerCertifies(sqrtQuinticCertifiedVerdictCase, got) {
			t.Fatalf("%s: the certified verdict was replaced: %s", sqrtQuinticCertifiedVerdictCase, got)
		}
	})
}

// TestSqrtQuinticSharedFactorRowsTerminate integrates each case in a child process. The bound is a hang
// guard, about ten times the slowest case run alone (6.5 s); the answer is checked in the child.
func TestSqrtQuinticSharedFactorRowsTerminate(t *testing.T) {
	for _, in := range append(append([]string(nil), sqrtQuinticSharedFactorCases...), sqrtQuinticCertifiedVerdictCase) {
		t.Run(in, func(t *testing.T) {
			BLRunBounded(t, sqrtQuinticSharedFactorKey(in), parallelLoadTimeout(60*time.Second))
		})
	}
}

// TestRadicalCompositumSingleTermIsClaimed pins the core half of the fix directly. On the row-107
// tower the general-index App. A.1 split must claim the integrand instead of declining into the
// ordinary algebraic route. Before Ferratica-umy91 the descended term sqrt(q)/x on u^2 = q
// was undecided and the claim was a reasonless non-elementary result; the core now decides that term
// (the infinite-place reduction on degree 2, the order-2 torsion generator at the places over x = 0
// and the Pell block at infinity), so the claim is an elementary result, and so is the whole core's.
func TestRadicalCompositumSingleTermIsClaimed(t *testing.T) {
	expr := "sqrt(a*x+b*x^3+c*x^5)/x^(3/2)"
	fNum, fDen, field := buildIsotypicTestTower(t, expr, sqrtQuinticSharedFactorParams)
	if len(field.Extensions) < 2 {
		t.Fatalf("expected a compositum tower for %s, got %d extension(s)", expr, len(field.Extensions))
	}
	type outcome struct {
		res     *IntegrationResult
		handled bool
		err     error
	}
	got := sqrtCompositumWithTimeout(t, parallelLoadTimeout(30*time.Second), func() outcome {
		r, h, e := integrateRadicalCompositumByIsotypicComponents(fNum, fDen, field, NoOpTracer{})
		return outcome{r, h, e}
	})
	if got.err != nil {
		t.Fatalf("%s: unexpected error: %v", expr, got.err)
	}
	if !got.handled || got.res == nil {
		t.Fatalf("%s: the single-term compositum was declined (handled=%v); the ordinary algebraic route would run outside Trager's setting", expr, got.handled)
	}
	if !got.res.IsElementary {
		t.Fatalf("%s: expected the claim to carry the decided elementary result, got elementary=false reason=%q",
			expr, got.res.NonElementaryReason)
	}

	// The whole core returns that elementary result in bounded time (it used to run for good).
	core := sqrtCompositumWithTimeout(t, parallelLoadTimeout(30*time.Second), func() outcome {
		r, e := Integrate(fNum, fDen, cloneDifferentialField(field), NoOpTracer{})
		return outcome{r, true, e}
	})
	if core.err != nil || core.res == nil || !core.res.IsElementary {
		t.Fatalf("%s: expected the core to decide the integrand as elementary, got err=%v res=%v", expr, core.err, core.res)
	}
}

// TestRadicalChainSharedFactorScope pins the scope of rewriteRadicalChainSharedFactor: chains whose odd
// radicands share a factor are merged into one sqrt, everything else is returned unchanged, including the
// counterexamples of the genus-0 path that this mode must also leave alone.
func TestRadicalChainSharedFactorScope(t *testing.T) {
	merged := []string{
		"sqrt(a*x+b*x^3+c*x^5)/x^(3/2)",
		"x^(3/2)*(a*x+b*x^3+c*x^5)^(3/2)",
		"sqrt(1+x)*sqrt(x+x^2)/x^2",
		"sqrt(x-x^5)/x^(3/2)",
		"(1-x)^(3/2)*sqrt(1-x^2)/(2+x)",
	}
	unchanged := []string{
		"sqrt(1+x)*sqrt(1-x)",                               // coprime radicands: squarefree product
		"sqrt(1+x^2)*sqrt(1-x)/x",                           // coprime, degree 3
		"sqrt(2*x+2)*sqrt(x+1)",                             // collapses to c*s^2 (constant-field case)
		"x^(3/2)*sqrt(x)*sqrt(1+x)",                         // the two x factors add to an even power: one odd radicand left
		"sqrt(1+x)/(sqrt(1-x)*(sqrt(1-x)-sqrt(1+x)))",       // a radical inside an ordinary factor (rule R6)
		"sqrt(x)*sin(x)*sqrt(x+x^2)/(1+x)^(1/3)",            // a cube root of the variable in an ordinary factor
		"sqrt(a*x+b*x^3+c*x^5)/(x*sqrt(x^2+1)*sqrt(x^2+2))", // three radicals, no shared factor
		"sqrt(x+exp(x))*sqrt(x)",                            // a radicand that is not a polynomial
	}
	countSqrt := func(s string) int { return strings.Count(s, "sqrt(") }
	for _, in := range merged {
		parsed := mustParse(t, in)
		before := formatExpr(parsed)
		out := formatExpr(rewriteRadicalChainSharedFactor(parsed, "x"))
		if out == before {
			t.Errorf("%s: expected the shared-factor merge, got it unchanged", in)
			continue
		}
		if n := countSqrt(out); n != 1 || strings.Contains(out, "/2)") {
			t.Errorf("%s: expected exactly one merged sqrt and no half-integer power, got %s", in, out)
		}
	}
	for _, in := range unchanged {
		parsed := mustParse(t, in)
		before := formatExpr(parsed)
		if out := formatExpr(rewriteRadicalChainSharedFactor(parsed, "x")); out != before {
			t.Errorf("%s: expected no merge, got %s", in, out)
		}
	}
}
