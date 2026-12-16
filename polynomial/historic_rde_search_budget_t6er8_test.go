package polynomial

import (
	"errors"
	"math/big"
	"os"
	"strings"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

// Ferratica-t6er8: RUBI 2.2 line 542 (RUBI's answer: Unintegrable) did not return. With a symbolic
// exponent n the Chapter 6 driver cannot decide the Risch DE over t = F^(c*sqrt(d+e*x)/sqrt(f+g*x)), and the
// historic polynomial search that follows ran Rothstein's SPDE on equations whose coefficients grew from tens
// of terms to over 10^4 and 10^5 terms. That search proves nothing when it fails, so its SPDE now carries a
// coefficient-weight bound (historicSearchSPDEWeightLimit); the request ends undecided.

type t6er8Row struct {
	integrand string
	answered  bool // a verified answer; otherwise the undecided text
	slow      bool // opt-in: BL_SLOW_TESTS=1
}

var t6er8Params = []string{"F", "a", "b", "c", "d", "e", "f", "g", "n"}

// Last-resort hang bound, not a speed assertion: the rows take 1-40 s, the two with a symbolic n did not
// return in 300 s (line 542) or took 299 s (line 549) before. Those two are opt-in for their cost; the gate
// keeps the bound itself (TestSPDEWeightBudgetT6er8) and the numeric-exponent siblings.
const t6er8Bound = 120 * time.Second

var t6er8Rows = []t6er8Row{
	// Lines 542 and 549, exactly as RUBI spells them.
	{integrand: "(a+b*F^(c*sqrt(d+e*x)/sqrt(f+g*x)))^n/(d*f+(e*f+d*g)*x+e*g*x^2)", slow: true},
	{integrand: "(a+b*F^(c*sqrt(d+e*x)/sqrt(d*f-e*f*x)))^n/(d^2-e^2*x^2)", slow: true},
	// Numeric exponents (lines 543-545, 550): answered before, answered now.
	{integrand: "(a+b*F^(c*sqrt(d+e*x)/sqrt(f+g*x)))^3/(d*f+(e*f+d*g)*x+e*g*x^2)", answered: true},
	{integrand: "(a+b*F^(c*sqrt(d+e*x)/sqrt(f+g*x)))^2/(d*f+(e*f+d*g)*x+e*g*x^2)", answered: true},
	{integrand: "(a+b*F^(c*sqrt(d+e*x)/sqrt(f+g*x)))/(d*f+(e*f+d*g)*x+e*g*x^2)", answered: true},
	{integrand: "(a+b*F^(c*sqrt(d+e*x)/sqrt(d*f-e*f*x)))^3/(d^2-e^2*x^2)", answered: true},
	// Negative exponent (line 547): undecided before and now.
	{integrand: "1/((a+b*F^(c*sqrt(d+e*x)/sqrt(f+g*x)))*(d*f+(e*f+d*g)*x+e*g*x^2))"},
}

func init() {
	for _, row := range t6er8Rows {
		BLRegisterSubprocCase(blPolySubprocKey("t6er8", row.integrand), func(t *testing.T) { checkT6er8Row(t, row) })
	}
}

func checkT6er8Row(t *testing.T, row t6er8Row) {
	t.Helper()
	start := time.Now()
	out, err := IntegrateExpr(row.integrand, "x", &IntegrateOptions{Params: t6er8Params, AllowSplit: true, AllowHeuristics: true, Verify: true})
	if err != nil || out == nil {
		t.Fatalf("%s: %v", row.integrand, err)
	}
	t.Logf("%s: status %v in %.1f s: %.120s", row.integrand, out.Status, time.Since(start).Seconds(), out.Formatted)
	if outcomeProvesNonElementary(out) {
		t.Fatalf("%s: a non-elementary verdict without a proof: %q", row.integrand, out.Formatted)
	}
	if !row.answered {
		if text := publicIntegrationText(out); !strings.Contains(text, UndecidedIntegralText) {
			t.Errorf("%s: got %q, want the undecided text (a budget decline is neither an answer nor a proof)", row.integrand, text)
		}
		return
	}
	if out.Status != IntegrationStatusSuccess || IsNoElementaryAnswerOutput(out.Formatted) {
		t.Errorf("%s lost its answer: status %v, %q", row.integrand, out.Status, out.Formatted)
	}
}

func TestHistoricRDESearchBudgetRowsT6er8(t *testing.T) {
	for _, row := range t6er8Rows {
		t.Run(row.integrand, func(t *testing.T) {
			if row.slow && os.Getenv("BL_SLOW_TESTS") != "1" {
				t.Skip("set BL_SLOW_TESTS=1: this row takes 20-40 s (the search is entered by several stages)")
			}
			BLRunBounded(t, blPolySubprocKey("t6er8", row.integrand), loadbudget.Scale(t6er8Bound))
		})
	}
}

// t*Dq + q = (1 + 2/x)*t^2 over Q(x)(t), t = log(x), with the solution q = t^2: the reduction recurses down to
// the degree bound -1. Unbounded, and with a bound above every equation's weight, SPDE gives the same reduction;
// with a bound below the first equation's weight, an error that says "undecided" and "budget", never "no solution".
func TestSPDEWeightBudgetT6er8(t *testing.T) {
	xPoly := NewPolyVar("x")
	eta := NewRationalFunc(polyOne, xPoly)
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{"t": eta, "x": rationalOne}}
	a := NewPolyOverFieldMonomial("t", rationalOne, 1)
	b := NewPolyOverFieldConst(rationalOne)
	c := NewPolyOverFieldMonomial("t", NewRationalFunc(xPoly.Add(NewPolyConst(big.NewRat(2, 1))), xPoly), 2)

	want, err := SPDEWithField(a, b, c, D, "t", 3, nil)
	if err != nil || want == nil || !want.HasSolution {
		t.Fatalf("unbounded SPDE: %v, %+v", err, want)
	}
	got, err := spdeWithFieldWeightBudget(a, b, c, D, "t", 3, nil, 1000)
	if err != nil || got == nil || !got.HasSolution {
		t.Fatalf("SPDE within the bound: %v, %+v", err, got)
	}
	if got.M != want.M || got.BBar.String() != want.BBar.String() || got.CBar.String() != want.CBar.String() ||
		got.Alpha.String() != want.Alpha.String() || got.Beta.String() != want.Beta.String() {
		t.Errorf("the bounded reduction differs: got %+v, want %+v", got, want)
	}

	for _, limit := range []int{1, 2, 3} {
		res, err := spdeWithFieldWeightBudget(a, b, c, D, "t", 3, nil, limit)
		if err == nil {
			t.Fatalf("limit %d: no error, result %+v", limit, res)
		}
		if res != nil {
			t.Errorf("limit %d: a result came with the decline: %+v", limit, res)
		}
		if !errors.Is(err, ErrRischDEUndecided) || !errors.Is(err, errPolynomialCoefficientWorkBudget) {
			t.Errorf("limit %d: error %v does not wrap both ErrRischDEUndecided and the work-budget error", limit, err)
		}
	}
}

// The weight test adds the three polynomials and compares with the limit.
func TestSPDEInputWeightExceedsT6er8(t *testing.T) {
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	one := NewPolyOverFieldConst(rationalOne)
	lin := NewPolyOverFieldMonomial("t", x, 1).Add(NewPolyOverFieldConst(x))
	total := 2*polyOverFieldCoefficientWeight(one, 0) + polyOverFieldCoefficientWeight(lin, 0)
	if total < 3 {
		t.Fatalf("total weight %d of three nonzero polynomials", total)
	}
	cases := []struct {
		limit int
		want  bool
	}{{1, true}, {total - 1, true}, {total, false}, {total + 1, false}}
	for _, tc := range cases {
		if got := spdeInputWeightExceeds(one, lin, one, tc.limit); got != tc.want {
			t.Errorf("total weight %d against the limit %d: exceeds = %v, want %v", total, tc.limit, got, tc.want)
		}
	}
	if spdeInputWeightExceeds(nil, nil, nil, 1) {
		t.Errorf("three zero polynomials exceed the limit 1")
	}
}
