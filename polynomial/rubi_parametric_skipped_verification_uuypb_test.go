package polynomial

// Ferratica-uuypb. RubiResultEquivalent refused CORRECT parametric elementary answers
// unseen: when the symbolic verification SKIPPED (a Σ root-sum block, or a formatted answer longer
// than serviceVerificationComplexityLimit) and the both-sign rendered sweep DECLINED, the row read
// DIFFER although nothing had refuted the answer. RUBI 1.2.1.2 (the parametric file
// test_suites/rubi_generated/rubi_1_algebraic_functions_1_2_trinomial_products_1_2_1_quadratic_
// 1_2_1_2_d_e_x_m_a_b_x_c_x_2_p_test.go), lines 1306, 2340, 2341 and 2380. Each answer below is
// OUR integration result for the row (a verbatim record of the harness run, testdata JSON).
//
// The policy that now decides them is rubiParametricDeclineNumericEquivalent: the both-sign
// branch-aware complex-AD certificate is equality and a decisive refutation is final; rows 2340,
// 2341 and 2380 are certified that way. A Σ root-sum answer (row 1306) has no complex-AD evaluation,
// so the real-sample derivative check decides it. A positive-parameter real pass is NOT evidence
// by itself for any other answer: a parameter radical has no sign (Corless-Jeffrey 1996, Thm 5(c)
// p.31), which is what TestRubiSkipReasonNumericParametricDeclineStaysUnequalMdz9k pins (pdx05).
// A symbolic REFUTATION stays final.
//
// Every row is paired with a tampered copy, (101/100)*(answer): a harness that accepted everything
// would otherwise look like a fix.

import (
	"encoding/json"
	"os"
	"testing"
)

type uuypbRow struct {
	Line      int    `json:"line"`
	Integrand string `json:"integrand"`
	Result    string `json:"result"`
	Expected  string `json:"expected"`
	Slow      bool   `json:"slow"`
}

func loadUuypbRows(t *testing.T) []uuypbRow {
	t.Helper()
	raw, err := os.ReadFile("testdata/rubi_parametric_skipped_verification_uuypb.json")
	if err != nil {
		t.Fatalf("reading the recorded answers: %v", err)
	}
	var rows []uuypbRow
	if err := json.Unmarshal(raw, &rows); err != nil {
		t.Fatalf("decoding the recorded answers: %v", err)
	}
	if len(rows) != 4 {
		t.Fatalf("expected 4 recorded rows, got %d", len(rows))
	}
	return rows
}

// TestRubiHarnessDecidesSkippedParametricAnswers pins the four rows. Row 1306 reaches the Σ
// root-sum skip, rows 2340/2341/2380 the complexity-limit skip, so both decline sites are covered.
// The 100 kB answer of row 2341 takes about 25 s to decide, so that row is opt-in.
func TestRubiHarnessDecidesSkippedParametricAnswers(t *testing.T) {
	for _, row := range loadUuypbRows(t) {
		row := row
		t.Run(row.Integrand, func(t *testing.T) {
			if row.Slow && os.Getenv("BL_SLOW_TESTS") == "" {
				t.Skip("set BL_SLOW_TESTS=1: the 100 kB answer of this row takes about 25 s to decide")
			}
			if !RubiResultEquivalent(row.Integrand, "x", row.Result, row.Expected) {
				t.Errorf("line %d: a correct parametric answer must be accepted", row.Line)
			}
			tampered := "(101/100)*(" + row.Result + ")"
			if RubiResultEquivalent(row.Integrand, "x", tampered, row.Expected) {
				t.Errorf("line %d: the 1.01x copy of the answer must NOT be equivalent", row.Line)
			}
		})
	}
}

// TestRubiParametricDeclineIsNumericAndNeverARefutation covers the third decline site (the
// verdict of the symbolic candidate verification itself) with small parametric answers, by
// stubbing rubiVerifyCandidate with every non-certifying record. A skip, an inconclusive and a
// route recomputation are not refutations: the numeric derivative check decides, and it accepts
// the correct answer and rejects the tampered one. A symbolic REFUTATION stays final even for a
// numerically correct answer.
func TestRubiParametricDeclineIsNumericAndNeverARefutation(t *testing.T) {
	pairs := []struct{ integrand, result string }{
		{"x/(a+b*x)", "x/b - a*log(a+b*x)/b^2"},
		{"x*exp(a*x)", "(x/a - 1/a^2)*exp(a*x)"},
		{"log(a*x+b)", "(a*x+b)*log(a*x+b)/a - x"},
		{"1/(a^2+b^2*x^2)", "arctan(b*x/a)/(a*b)"},
		{"x^2/(a+b*x)", "(a+b*x)^2/(2*b^3) - 2*a*(a+b*x)/b^3 + a^2*log(a+b*x)/b^3"},
	}
	declines := []struct {
		name string
		rec  *VerificationResult
	}{
		{"skipped", newSkipped("skipped: stub")},
		{"inconclusive", newInconclusive(nil, "undecided")},
		{"route recomputation", newRouteRecomputation("route recomputation: stub")},
	}
	for _, d := range declines {
		for _, p := range pairs {
			restore := stubRubiVerifyCandidate(d.rec)
			ok := RubiResultEquivalent(p.integrand, "x", p.result, "unrelated-expected")
			tamperedOK := RubiResultEquivalent(p.integrand, "x", "(101/100)*("+p.result+")", "unrelated-expected")
			restore()
			if !ok {
				t.Errorf("%s record, %s: a numerically correct parametric answer must be accepted", d.name, p.integrand)
			}
			if tamperedOK {
				t.Errorf("%s record, %s: the 1.01x copy must be rejected", d.name, p.integrand)
			}
		}
	}

	// A symbolic refutation is final, even for a numerically correct answer.
	restore := stubRubiVerifyCandidate(newRefuted(nil, "witness"))
	defer restore()
	for _, p := range pairs {
		if RubiResultEquivalent(p.integrand, "x", p.result, "unrelated-expected") {
			t.Errorf("refuted record, %s: a symbolic refutation must stay final", p.integrand)
		}
	}
}

// TestRubiParametricRealPassDoesNotStandAlone: arcsin(x/a) is the answer to 1/sqrt(a^2-x^2) only
// for a > 0 (its derivative is sign(a)/sqrt(a^2-x^2) for real a). The real derivative check binds
// every parameter to a POSITIVE value and passes it; the both-sign complex-AD certificate refutes it
// at a < 0 (Corless-Jeffrey 1996, Thm 5(c) p.31: sqrt(a^2) = a only on a clearcut region), so a real
// pass alone must not decide a parametric answer. The arctan form is right for every a.
func TestRubiParametricRealPassDoesNotStandAlone(t *testing.T) {
	const integrand = "1/sqrt(a^2-x^2)"
	if got := verifyAntiderivativeNumericVerdict(integrand, "arcsin(x/a)", "x", []string{"a"}); got != numericDerivativePass {
		t.Fatalf("premise: the positive-parameter real check should pass arcsin(x/a), got %v", got)
	}
	if rubiParametricDeclineNumericEquivalent(integrand, "arcsin(x/a)", "x", false) {
		t.Errorf("arcsin(x/a) is wrong for a < 0 and must be refused")
	}
	if !rubiParametricDeclineNumericEquivalent(integrand, "arctan(x/sqrt(a^2-x^2))", "x", false) {
		t.Errorf("arctan(x/sqrt(a^2-x^2)) is right for every a and must be accepted")
	}
	// Parameter-free rows are not this helper's business: it must decline them rather than
	// shadow the existing parameter-free checks.
	if rubiParametricDeclineNumericEquivalent("1/sqrt(1-x^2)", "arcsin(x)", "x", false) {
		t.Errorf("a parameter-free row must be left to the existing checks")
	}
}
