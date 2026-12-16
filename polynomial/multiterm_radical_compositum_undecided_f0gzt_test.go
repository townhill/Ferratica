package polynomial

import (
	"regexp"
	"strings"
	"testing"
	"time"
)

// Ferratica-f0gzt. (sqrt(a*x+b*x^3+c*x^5)+x)/x^(3/2) is elementary (RUBI 1.2.4.2 row 107's
// answer plus 2*sqrt(x)) but never finished on c96ba583f: the SIGQUIT dump put it in the resultant at
// algebraic/log_part.go:2473, reached from Integrate through integrateAlgebraicWrapper with the lower
// radical left in the coefficient field. That call is outside Trager's setting, whose coefficients must
// lie in K(x) with K the constants (Trager Ch.1, printed p.237). PR #303 (Ferratica-7wzzl) stopped
// the call for a SINGLE monomial term whose descended verdict is undecided; with two terms (here 1/sqrt(x),
// elementary, and the sqrt(x*q) term, undecided in its own field u^2 = q) the general-index App. A.1
// route still declined into it.
//
// Since Ferratica-umy91 the exact core decides the descended term sqrt(q)/x itself (the
// infinite-place reduction on degree 2 plus the Pell block at infinity), so these composita are now
// ANSWERED by the App. A.1 route. The undecided-claim path keeps its own integrand below, one whose
// descended term the core still leaves undecided.

// multiTermCompositumCases are elementary two-term composita that reached the out-of-scope call through
// the public entry point. The first is the bead's case; the variations change the sign of b, the pole
// order, the shared factor (x^3 instead of x) and the coefficient of the rational term. Each must be
// answered (each takes under a second alone), and the answer must pass the derivative checks. Before
// umy91 they ended Undecided: the additive split integrates sqrt(x*q)/x^(3/2) as a nested request, and
// the shared-factor merge of Ferratica-7wzzl that answers it is a post-failure route of the
// outermost request only.
var multiTermCompositumCases = []string{
	"(sqrt(a*x+b*x^3+c*x^5)+x)/x^(3/2)",
	"(sqrt(a*x-b*x^3+c*x^5)+x)/x^(3/2)",
	"(sqrt(a*x+b*x^3+c*x^5)+x^3)/x^(7/2)",
	"(sqrt(a*x^3+b*x^5+c*x^7)+x^2)/x^(5/2)",
	"(sqrt(a*x+b*x^3+c*x^5)-2*x^2)/x^(3/2)",
}

// multiTermCompositumAnsweredCase is the same integrand written as a sum. It is answered, and on c96ba583f
// it took 79 s (RUBI row 107 alone takes 0.4 s) before the answer arrived.
const multiTermCompositumAnsweredCase = "sqrt(a*x+b*x^3+c*x^5)/x^(3/2)+1/sqrt(x)"

var multiTermCompositumParams = []string{"a", "b", "c"}

func multiTermCompositumKey(integrand string) string {
	return blPolySubprocKey("multiterm-compositum-f0gzt", integrand)
}

// checkMultiTermCompositumAnswer runs the derivative checks of the 7wzzl pin on an answer.
func checkMultiTermCompositumAnswer(t *testing.T, in, got string) {
	t.Helper()
	if v := verifyAntiderivativeNumericVerdict(in, got, "x", multiTermCompositumParams); v != numericDerivativePass {
		t.Fatalf("%s: answer failed the real derivative check (verdict %d): %s", in, v, got)
	}
	if !radicalTransportVerifies(got, in, "x", radicalTransportBindings(multiTermCompositumParams)) {
		t.Fatalf("%s: answer failed the complex derivative checks with both signs of the parameters: %s", in, got)
	}
	if v := verifyAntiderivativeNumericVerdict(in, "(101/100)*("+got+")", "x", multiTermCompositumParams); v != numericDerivativeFail {
		t.Fatalf("%s: a tampered answer was not refuted (verdict %d)", in, v)
	}
}

func init() {
	for _, in := range multiTermCompositumCases {
		BLRegisterSubprocCase(multiTermCompositumKey(in), func(t *testing.T) {
			got, err := IntegrateStringWithParams(in, "x", multiTermCompositumParams)
			if err != nil {
				t.Fatalf("%s: %v", in, err)
			}
			if strings.TrimSpace(got) == "Non-elementary integral" {
				t.Fatalf("%s: non-elementary verdict for an elementary integrand", in)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("%s: no elementary answer for an elementary integrand: %s", in, got)
			}
			checkMultiTermCompositumAnswer(t, in, got)
		})
	}
	BLRegisterSubprocCase(multiTermCompositumKey(multiTermCompositumAnsweredCase), func(t *testing.T) {
		in := multiTermCompositumAnsweredCase
		got, err := IntegrateStringWithParams(in, "x", multiTermCompositumParams)
		if err != nil {
			t.Fatalf("%s: %v", in, err)
		}
		if IsNoElementaryAnswerOutput(got) {
			t.Fatalf("%s: no elementary answer for an elementary integrand: %s", in, got)
		}
		checkMultiTermCompositumAnswer(t, in, got)
	})
}

// TestMultiTermCompositumRowsTerminate integrates each case in a child process. The bound is a hang guard;
// every case finishes in under 5 s alone on the fix.
func TestMultiTermCompositumRowsTerminate(t *testing.T) {
	for _, in := range append(append([]string(nil), multiTermCompositumCases...), multiTermCompositumAnsweredCase) {
		t.Run(in, func(t *testing.T) {
			BLRunBounded(t, multiTermCompositumKey(in), parallelLoadTimeout(60*time.Second))
		})
	}
}

// multiTermCompositumUndecidedCase is 1/sqrt(x) + sqrt(q)/(x-1) over the same two-radical tower: the
// second term descends to y4/(x-1) on y4^2 = q, whose residues +-sqrt(a+b+c) at x = 1 need a torsion
// decision on a parametric genus-1 curve that the core does not make (it ends undecided at the
// branch-blind norm-gcd argument). It keeps the multi-term undecided claim covered now that the bead's
// own integrand is answered.
const multiTermCompositumUndecidedCase = "(x-1+sqrt(a*x+b*x^3+c*x^5))/(sqrt(x)*(x-1))"

type multiTermCompositumOutcome struct {
	res     *IntegrationResult
	handled bool
	err     error
}

// runMultiTermCompositumRoute builds the two-radical tower of expr and runs the general-index App. A.1
// route on it under a hang guard, failing unless the route claims the integrand without an error.
func runMultiTermCompositumRoute(t *testing.T, expr string) (got multiTermCompositumOutcome, fNum, fDen *PolyOverField, field *DifferentialField, steps string) {
	t.Helper()
	fNum, fDen, field = buildIsotypicTestTower(t, expr, multiTermCompositumParams)
	if len(field.Extensions) < 2 {
		t.Fatalf("expected a compositum tower for %s, got %d extension(s)", expr, len(field.Extensions))
	}
	tr := &stepCollectTracer{}
	got = sqrtCompositumWithTimeout(t, parallelLoadTimeout(30*time.Second), func() multiTermCompositumOutcome {
		r, h, e := integrateRadicalCompositumByIsotypicComponents(fNum, fDen, field, tr)
		return multiTermCompositumOutcome{r, h, e}
	})
	steps = strings.Join(tr.steps, "\n  ")
	if got.err != nil {
		t.Fatalf("%s: unexpected error: %v\nsteps:\n  %s", expr, got.err, steps)
	}
	if !got.handled || got.res == nil {
		t.Fatalf("%s: the two-term compositum was declined (handled=%v); the ordinary algebraic route would run outside Trager's setting\nsteps:\n  %s",
			expr, got.handled, steps)
	}
	return got, fNum, fDen, field, steps
}

// TestMultiTermRadicalCompositumUndecidedIsClaimed pins the core half directly: on the two-term tower
// the general-index App. A.1 split must claim an integrand with an undecided term as undecided (a
// reasonless non-elementary result, classified Unsupported) instead of declining into the ordinary
// algebraic route.
func TestMultiTermRadicalCompositumUndecidedIsClaimed(t *testing.T) {
	expr := multiTermCompositumUndecidedCase
	got, fNum, fDen, field, steps := runMultiTermCompositumRoute(t, expr)
	if got.res.IsElementary || strings.TrimSpace(got.res.NonElementaryReason) != "" {
		t.Fatalf("%s: expected an undecided (reasonless non-elementary) claim, got elementary=%v reason=%q\nsteps:\n  %s",
			expr, got.res.IsElementary, got.res.NonElementaryReason, steps)
	}

	// The whole core returns in bounded time (the out-of-scope call used to run for good). No verdict is
	// asserted: the term sqrt(q)/(x-1) is not known here to be elementary or not.
	sqrtCompositumWithTimeout(t, parallelLoadTimeout(30*time.Second), func() multiTermCompositumOutcome {
		r, e := Integrate(fNum, fDen, cloneDifferentialField(field), NoOpTracer{})
		return multiTermCompositumOutcome{r, true, e}
	})
}

var (
	multiTermCompositumY1 = regexp.MustCompile(`\by1\b`)
	multiTermCompositumY2 = regexp.MustCompile(`\by2\b`)
)

// TestMultiTermRadicalCompositumAnsweredByCore pins the bead's integrand at the core level: with the
// descended term sqrt(q)/x decided by the core (Ferratica-umy91), the route must return the
// elementary answer. The core verifies it exactly in the function field; the printed form, with
// y1 = sqrt(x*q) and y2 = sqrt(x) written back as principal roots, must pass the derivative checks too.
func TestMultiTermRadicalCompositumAnsweredByCore(t *testing.T) {
	expr := multiTermCompositumCases[0]
	got, _, _, _, steps := runMultiTermCompositumRoute(t, expr)
	if !got.res.IsElementary {
		t.Fatalf("%s: expected an elementary answer, got reason=%q\nsteps:\n  %s", expr, got.res.NonElementaryReason, steps)
	}
	out := FormatIntegrationResult(got.res, "x")
	out = multiTermCompositumY1.ReplaceAllString(out, "sqrt(a*x+b*x^3+c*x^5)")
	out = multiTermCompositumY2.ReplaceAllString(out, "sqrt(x)")
	if strings.Contains(out, "Σ") {
		t.Fatalf("%s: the answer is not in a parseable closed form: %s", expr, out)
	}
	checkMultiTermCompositumAnswer(t, expr, out)
}
