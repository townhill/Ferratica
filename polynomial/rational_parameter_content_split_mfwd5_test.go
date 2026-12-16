package polynomial

import (
	"errors"
	"strings"
	"testing"
	"time"
)

// Ferratica-mfwd5: when one summand of the parameter-content split exceeds the residue elimination's budget, its
// log part is the pole-root sum of Bronstein Thm 2.7.1 (pp.54-55) for that summand alone. Before, the split failed and
// the base case ran the pole-root sum for the WHOLE denominator, whose extended Euclid over Q(a,b,c,d,e) took minutes.

// mfwd5Image is the u = t^2 image of the Euler chart of RUBI 1.2.2.4's x^6/((d+e*x^2)^(3/2)*(a+b*x^2+c*x^4)), as the
// log-power substitution hands it to the core (with e renamed e1): its squarefree part is u*(u+d)*Q(u), Q the image of
// the quartic.
const mfwd5Image = "-(d-u)^6/(2*e1^2*u*(d+u)^2*(c*(d-u)^4+4*e1*b*u*(d-u)^2+16*e1^2*a*u^2))"

// mfwd5Rows are the RUBI 1.2.2.4 rows of mfwd5 whose Euler image reaches the split with a quartic summand over the
// budget: the even powers of x against sqrt(d+e*x^2) and its cube, in the numerator and in the denominator.
var mfwd5Rows = []string{
	"x^6/((d+e*x^2)^(3/2)*(a+b*x^2+c*x^4))", // the server's report
	"x^6/((a+b*x^2+c*x^4)*sqrt(d+e*x^2))",
	"x^4*sqrt(d+e*x^2)/(a+b*x^2+c*x^4)",
	"1/(x^2*(d+e*x^2)^(3/2)*(a+b*x^2+c*x^4))",
}

var mfwd5SplitKey = blPolySubprocKey("mfwd5", "split pole-root summand")

func init() {
	// Every computation runs in a child process that BLRunBounded kills at its bound; a goroutine abandoned at a
	// time.After would go on integrating beside every later test.
	BLRegisterSubprocCase(mfwd5SplitKey, checkParameterContentSplitPoleRootSummand)
	for _, integrand := range mfwd5Rows {
		BLRegisterSubprocCase(blPolySubprocKey("mfwd5", integrand), func(t *testing.T) { checkMfwd5Row(t, integrand) })
	}
}

func TestParameterContentSplitPoleRootSummand(t *testing.T) {
	// A hang bound, not a time limit: about 6 s alone, and the gate runs eight shards at once.
	BLRunBounded(t, mfwd5SplitKey, 3*time.Minute)
}

func checkParameterContentSplitPoleRootSummand(t *testing.T) {
	builder := NewFieldBuilderWithParams("u", []string{"a", "b", "c", "d", "e1"})
	fNum, fDen, err := builder.BuildFraction(mustParseExpr(t, mfwd5Image))
	if err != nil {
		t.Fatal(err)
	}
	field := builder.Field
	_, _, hNum, hDen, err := HermiteReduce(fNum, fDen, field.DerivOp)
	if err != nil {
		t.Fatal(err)
	}
	parts, ok := splitByParameterContent(hDen, "u")
	if !ok || len(parts) != 3 || hDen.Degree() != 6 {
		t.Fatalf("the squarefree denominator %s no longer splits into u, u+d and the quartic, so this test shows nothing", hDen)
	}
	quartic := parts[0]
	for _, part := range parts[1:] {
		if part.Degree() > quartic.Degree() {
			quartic = part
		}
	}

	start := time.Now()
	// The premise: the elimination for the whole D exceeds the budget, which is when the base case tries the split.
	if _, _, err := ResidueReduceWithField(hNum, hDen, field.DerivOp, field); !errors.Is(err, errPolynomialCoefficientWorkBudget) {
		t.Fatalf("the elimination for the whole denominator no longer exceeds its budget (%v), so this test shows nothing", err)
	}
	tracer := &klwpdTracer{}
	logs, err := logPartByParameterContentSplit(hNum, hDen, field, tracer)
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("%v", time.Since(start))
	if !tracer.saw("Pole-root Logarithms for a Summand|") {
		t.Fatalf("the log part did not come from a summand's pole-root sum: %d steps", len(tracer.steps))
	}
	// The quartic's part is Σ_{Q(z)=0} H(z)*log(u-z) with deg H < 4.
	found := false
	for _, lp := range logs {
		if lp.RootCoeffPoly == nil || lp.CoeffPoly == nil || lp.CoeffPoly.Degree() != quartic.Degree() {
			continue
		}
		if lp.RootCoeffPoly.Degree() >= quartic.Degree() || lp.ArgPoly == nil || lp.ArgPoly.Degree() != 1 {
			t.Fatalf("pole-root part has the wrong shape: %+v", lp)
		}
		found = true
	}
	if !found {
		t.Fatalf("no pole-root part over the quartic among %d log parts", len(logs))
	}
}

// The answer of the harness's own call for each of mfwd5Rows is differentiated in 256-bit arithmetic with its root sums
// evaluated.
func TestRubiQuarticOverRadicalSplitPoleRootsFinish(t *testing.T) {
	for _, integrand := range mfwd5Rows {
		t.Run(integrand, func(t *testing.T) {
			// A hang bound, not a time limit: 17-27 s alone, where main took over 7 minutes on the first row.
			BLRunBounded(t, blPolySubprocKey("mfwd5", integrand), 5*time.Minute)
		})
	}
}

func checkMfwd5Row(t *testing.T, integrand string) {
	xs := []complex128{complex(0.37, 0.21), complex(0.83, -0.16), complex(1.4, 0.3)}
	start := time.Now()
	answer, err := IntegrateStringWithParams(integrand, "x", []string{"a", "b", "c", "d", "e"})
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(answer, UndecidedIntegralText) || strings.Contains(answer, "Non-elementary") {
		t.Fatalf("no answer: %s", answer)
	}
	worst, checked := rootSumBigAgreement(t, integrand, answer, xs)
	if checked < 3 || worst > 1e-12 {
		t.Fatalf("relative error %g over %d samples: %s", worst, checked, answer)
	}
	t.Logf("%v, worst relative error %g over %d samples", time.Since(start), worst, checked)
}
