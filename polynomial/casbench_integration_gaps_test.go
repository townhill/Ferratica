package polynomial

import (
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

// casbench (benches F and H) cases that other systems solved and Ferratica did not
// (ferratica-integration-gaps-prompt.md, 2026-12-18), each checked as the bench checks it (benchStyleVerified):
// central differences of the answer's own values against the integrand at both parameter sets, the integrand
// spelled as the CLI adapter sends it (e as par_e, i as par_i). The bench gives each request 20 s at GOMAXPROCS=1.
//
// Not covered, with the reason:
//   - H rubi_1_2_2_3_r47, r48 (1/(sqrt(d+e*x^2)*sqrt(a+b*x^2+c*x^4)) and its b = 0 case): proved non-elementary, and a
//     special-function answer is never returned over a proved verdict (outcomeProofBlocksSpecialAnswers).
//   - H rubi_1_2_2_8_r1 (1/((d+e*x)*sqrt(a+b*x^2+c*x^4))): a third-kind quartic integral, undecided.
//   - H rubi_1_2_2_4_r70 (x^m/((d+e*x^2)*sqrt(a+c*x^4))): the rule holds for m/2 a negative integer and the bench
//     samples m = -2, where the answer for generic m (two AppellF1 per root of d+e*x^2, terms x^(m+j)/(m+j),
//     j = 1..4) has a genuine pole.
//   - F 383 (sqrt(a+a*csc(c+d*x))/csc(c+d*x)^(2/3)): answered by trig-linear-chart in a 2F1, but after 42 s of
//     nested substitutions in the exact core.

type casbenchGapCase struct {
	name, integrand string
	set1, set2      map[string]float64
}

func runCasbenchGapCases(t *testing.T, cases []casbenchGapCase) {
	t.Helper()
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			start := time.Now()
			benchStyleVerified(t, tc.integrand, tc.set1, tc.set2)
			if elapsed := time.Since(start); elapsed > loadbudget.Scale(20*time.Second) {
				t.Errorf("%s took %v; the bench allows 20 s", tc.integrand, elapsed)
			}
		})
	}
}

// TestCasbenchGapsEllipticPi: group G1, elliptic integrals of the third kind evaluated on the strip edge past their branch point and pole.
func TestCasbenchGapsEllipticPi(t *testing.T) {
	runCasbenchGapCases(t, []casbenchGapCase{
		{"rubi_1_1_1_4_r33", "((((a+(b*x)))^(1/2)*((c+(d*x)))^(1/2))*((((par_e+(f*x)))^(1/2)*((g+(h*x)))^(1/2)))^((-1)))", map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "f": 1.3, "g": 0.9, "h": 1.9}, map[string]float64{"a": 0.9, "b": 2.3, "c": 0.6, "d": 1.3, "par_e": 1.9, "f": 1.1, "g": 1.7, "h": 0.7}},
		{"rubi_1_1_1_4_r35", "(((c+(d*x)))^(1/2)*((((a+(b*x))*((par_e+(f*x)))^(1/2))*((g+(h*x)))^(1/2)))^((-1)))", map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "f": 1.3, "g": 0.9, "h": 1.9}, map[string]float64{"a": 0.9, "b": 2.3, "c": 0.6, "d": 1.3, "par_e": 1.9, "f": 1.1, "g": 1.7, "h": 0.7}},
		{"rubi_1_1_1_7_r12", "((A+(B*x))*((((((a+(b*x)))^(1/2)*((c+(d*x)))^(1/2))*((par_e+(f*x)))^(1/2))*((g+(h*x)))^(1/2)))^((-1)))", map[string]float64{"A": 1.4, "B": 0.9, "a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "f": 1.3, "g": 0.9, "h": 1.9}, map[string]float64{"A": 0.9, "B": 1.7, "a": 0.9, "b": 2.3, "c": 0.6, "d": 1.3, "par_e": 1.9, "f": 1.1, "g": 1.4, "h": 0.7}},
		{"rubi_1_1_1_7_r10", "((((a+(b*x)))^(1/2)*(A+(B*x)))*(((((c+(d*x)))^(1/2)*((par_e+(f*x)))^(1/2))*((g+(h*x)))^(1/2)))^((-1)))", map[string]float64{"A": 1.4, "B": 0.9, "a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "f": 1.3, "g": 0.9, "h": 1.9}, map[string]float64{"A": 0.9, "B": 1.7, "a": 0.9, "b": 2.3, "c": 0.6, "d": 1.3, "par_e": 1.9, "f": 1.1, "g": 1.4, "h": 0.7}},
		{"rubi_1_1_1_7_r16", "(((A+(B*x))+(C*(x)^(2)))*((((((a+(b*x)))^(1/2)*((c+(d*x)))^(1/2))*((par_e+(f*x)))^(1/2))*((g+(h*x)))^(1/2)))^((-1)))", map[string]float64{"A": 1.4, "B": 0.9, "C": 2.2, "a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "f": 1.3, "g": 0.9, "h": 1.9}, map[string]float64{"A": 1.1, "B": 1.9, "C": 0.7, "a": 0.9, "b": 2.3, "c": 0.6, "d": 1.4, "par_e": 2.2, "f": 1.3, "g": 1.7, "h": 0.9}},
		{"rubi_1_1_1_7_r17", "((A+(C*(x)^(2)))*((((((a+(b*x)))^(1/2)*((c+(d*x)))^(1/2))*((par_e+(f*x)))^(1/2))*((g+(h*x)))^(1/2)))^((-1)))", map[string]float64{"A": 1.4, "C": 2.2, "a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "f": 1.3, "g": 0.9, "h": 1.9}, map[string]float64{"A": 1.3, "C": 0.7, "a": 1.1, "b": 2.3, "c": 0.6, "d": 1.7, "par_e": 2.2, "f": 1.4, "g": 1.9, "h": 0.9}},
		{"F363", "(c+d*sec(par_e+f*x))^(1/2)/(a+a*sec(par_e+f*x))", map[string]float64{"a": 1.7, "c": 2.3, "d": 1.1, "par_e": 0.7, "f": 1.3}, map[string]float64{"a": 0.9, "c": 0.5, "d": 1.5, "par_e": 2, "f": 1.3}},
	})
}

// TestCasbenchGapsQuarticElliptic: group G2, quartic radicals answered in elliptic integrals.
func TestCasbenchGapsQuarticElliptic(t *testing.T) {
	runCasbenchGapCases(t, []casbenchGapCase{
		{"rubi_1_1_3_5_r29", "(1*(((((a+(b*(x)^(2))))^(2)*((c+(d*(x)^(2))))^(1/2))*((par_e+(f*(x)^(2))))^(1/2)))^((-1)))", map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "f": 1.3}, map[string]float64{"a": 0.7, "b": 2.3, "c": 0.6, "d": 1.3, "par_e": 1.7, "f": 1.1}},
		{"rubi_1_2_2_8_r2", "(1*(((d+(par_e*x))*((a+(c*(x)^(4))))^(1/2)))^((-1)))", map[string]float64{"a": 1.7, "c": 2.3, "d": 1.1, "par_e": 0.7}, map[string]float64{"a": 1.1, "c": 0.7, "d": 1.7, "par_e": 2.3}},
	})
}

// TestCasbenchGapsDilogarithm: group G3, logarithms over linear forms answered in polylogarithms; the integrands write ln.
func TestCasbenchGapsDilogarithm(t *testing.T) {
	runCasbenchGapCases(t, []casbenchGapCase{
		{"log_monomial_log_linear_over_x", "((ln((f*(x)^(m)))*(a+(b*ln((c*((d+(par_e*x)))^(n))))))*(x)^((-1)))", map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "f": 1.3, "m": 2.5, "n": 1.5}, map[string]float64{"a": 1.1, "b": 2.5, "c": 0.7, "d": 1.7, "par_e": 2.3, "f": 1.5, "m": 0.6, "n": 1.3}},
		{"two_log_linear_over_x", "(((a+(b*ln((c*((d+(par_e*x)))^(n)))))*(f+(g*ln((c*((d+(par_e*x)))^(n))))))*(x)^((-1)))", map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "f": 1.3, "g": 0.9, "n": 1.5}, map[string]float64{"a": 0.7, "b": 2.3, "c": 0.6, "d": 1.3, "par_e": 1.7, "f": 1.1, "g": 1.5, "n": 0.9}},
		{"log_monomial_log_linear", "(ln((f*(x)^(m)))*(a+(b*ln((c*((d+(par_e*x)))^(n))))))", map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "f": 1.3, "m": 2.5, "n": 1.5}, map[string]float64{"a": 1.1, "b": 2.5, "c": 0.7, "d": 1.7, "par_e": 2.3, "f": 1.5, "m": 0.6, "n": 1.3}},
		{"log_product_over_linear", "(ln((par_e*(((f*((a+(b*x)))^(p))*((c+(d*x)))^(q)))^(r)))*((g+(h*x)))^((-1)))", map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "f": 1.3, "g": 0.9, "h": 1.9, "p": 0.8, "q": 1.2, "r": 2.1}, map[string]float64{"a": 0.9, "b": 2.3, "c": 0.6, "d": 1.3, "par_e": 2.1, "f": 1.1, "g": 1.7, "h": 0.8, "p": 1.9, "q": 1.2, "r": 0.7}},
		{"log_square_product_over_linear", "((ln((par_e*(((f*((a+(b*x)))^(p))*((c+(d*x)))^(q)))^(r))))^(2)*((g+(h*x)))^((-1)))", map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "f": 1.3, "g": 0.9, "h": 1.9, "p": 0.8, "q": 1.2, "r": 2.1}, map[string]float64{"a": 0.9, "b": 2.3, "c": 0.6, "d": 1.3, "par_e": 2.1, "f": 1.1, "g": 1.7, "h": 0.8, "p": 1.9, "q": 1.2, "r": 0.7}},
		{"log_ratio_over_linear", "((A+(B*ln((par_e*(((a+(b*x))*((c+(d*x)))^((-1))))^(n)))))*((f+(g*x)))^((-1)))", map[string]float64{"A": 1.4, "B": 0.9, "a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "f": 1.3, "g": 0.9, "n": 1.5}, map[string]float64{"A": 0.9, "B": 1.5, "a": 0.7, "b": 2.3, "c": 0.6, "d": 1.3, "par_e": 1.7, "f": 1.1, "g": 1.4, "n": 0.9}},
		{"log_linear_over_linear", "((a+(b*ln((c*((d+(par_e*x)))^(n)))))*((f+(g*x)))^((-1)))", map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "f": 1.3, "g": 0.9, "n": 1.5}, map[string]float64{"a": 0.7, "b": 2.3, "c": 0.6, "d": 1.3, "par_e": 1.7, "f": 1.1, "g": 1.5, "n": 0.9}},
		{"split_log_linear_factor", "(((a+(b*ln((c*((d+(par_e*x)))^(n)))))*(f+(g*ln((h*((par_i+(j*x)))^(m))))))*(x)^((-1)))", map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "f": 1.3, "g": 0.9, "h": 1.9, "par_i": 0.65, "j": 0.35, "m": 2.5, "n": 1.5}, map[string]float64{"a": 0.7, "b": 2.3, "c": 0.6, "d": 1.3, "par_e": 1.7, "f": 1.1, "g": 1.5, "h": 0.65, "par_i": 1.9, "j": 2.5, "m": 0.35, "n": 0.9}},
		{"log_linear_over_x_split", "((a+(b*ln((c*(d+(par_e*x))))))*(x)^((-1)))", map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7}, map[string]float64{"a": 0.7, "b": 2.3, "c": 0.6, "d": 1.1, "par_e": 1.7}},
		{"log_monomial_log_linear_over_x_nondegenerate", "((ln((f*(x)^(m)))*(a+(b*ln((c*((d+(par_e*x)))^(n))))))*(x)^((-1)))", map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "f": 1.3, "m": 2.5, "n": 1.5}, map[string]float64{"a": 1.1, "b": 2.5, "c": 0.7, "d": 1.7, "par_e": 2.3, "f": 1.5, "m": 0.6, "n": 1.3}},
		{"rubi_7_3_4_r132", "((ln((d*(x)^(m)))*(a+(b*arctanh((c*(x)^(n))))))*(x)^((-1)))", map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "m": 2.5, "n": 1.5}, map[string]float64{"a": 1.5, "b": 2.5, "c": 1.1, "d": 2.3, "m": 0.6, "n": 1.7}},
		{"rubi_5_3_4_r132", "((ln((d*(x)^(m)))*(a+(b*arctan((c*(x)^(n))))))*(x)^((-1)))", map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "m": 2.5, "n": 1.5}, map[string]float64{"a": 1.5, "b": 2.5, "c": 1.1, "d": 2.3, "m": 0.6, "n": 1.7}},
		{"rubi_7_3_1_r152", "((ln((d*(x)^(m)))*(a+(b*arctanh((c*(x)^(n))))))*(x)^((-1)))", map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "m": 2.5, "n": 1.5}, map[string]float64{"a": 1.5, "b": 2.5, "c": 1.1, "d": 2.3, "m": 0.6, "n": 1.7}},
		{"rubi_7_3_4_r130", "((ln((d*(x)^(m)))*arctanh((c*(x)^(n))))*(x)^((-1)))", map[string]float64{"c": 2.3, "d": 1.1, "m": 2.5, "n": 1.5}, map[string]float64{"c": 1.5, "d": 2.5, "m": 1.1, "n": 2.3}},
		{"rubi_7_3_1_r150", "((ln((d*(x)^(m)))*arctanh((c*(x)^(n))))*(x)^((-1)))", map[string]float64{"c": 2.3, "d": 1.1, "m": 2.5, "n": 1.5}, map[string]float64{"c": 1.5, "d": 2.5, "m": 1.1, "n": 2.3}},
		{"rubi_3_2_3_r9", "(((s+(t*ln((par_i*((g+(h*x)))^(n)))))*ln((par_e*(((f*((a+(b*x)))^(p))*((c+(d*x)))^(q)))^(r))))*((j+(k*x)))^((-1)))", map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "f": 1.3, "g": 0.9, "h": 1.9, "par_i": 0.65, "j": 0.35, "k": 2, "n": 1.5, "p": 0.8, "q": 1.2, "r": 2.1, "s": 1.9, "t": 0.75}, map[string]float64{"a": 0.8, "b": 2.1, "c": 0.35, "d": 1.3, "par_e": 1.9, "f": 1.1, "g": 1.5, "h": 0.75, "par_i": 2, "j": 2.3, "k": 0.65, "n": 0.9, "p": 1.7, "q": 1.2, "r": 0.6, "s": 0.7, "t": 1.9}},
	})
}

// TestCasbenchGapsHypergeometric: group G4, Gauss 2F1 answers; arctan(a+b*x^n) by parts over the roots of 1+g^2.
func TestCasbenchGapsHypergeometric(t *testing.T) {
	runCasbenchGapCases(t, []casbenchGapCase{
		{"log_power_binomial", "ln((c*((d+(par_e*(x)^(n))))^(p)))", map[string]float64{"c": 2.3, "d": 1.1, "par_e": 0.7, "n": 1.5, "p": 0.8}, map[string]float64{"c": 0.7, "d": 1.1, "par_e": 2.3, "n": 0.8, "p": 1.5}},
		{"power_log_binomial", "(((f*x))^(m)*(a+(b*ln((c*((d+(par_e*(x)^(n))))^(p))))))", map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "f": 1.3, "m": 2.5, "n": 1.5, "p": 0.8}, map[string]float64{"a": 0.8, "b": 2.5, "c": 0.7, "d": 1.5, "par_e": 2.3, "f": 1.3, "m": 0.6, "n": 1.1, "p": 1.7}},
		{"power_log_ratio", "(((f+(g*x)))^(m)*(A+(B*ln((par_e*(((a+(b*x))*((c+(d*x)))^((-1))))^(n))))))", map[string]float64{"A": 1.4, "B": 0.9, "a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "f": 1.3, "g": 0.9, "m": 2.5, "n": 1.5}, map[string]float64{"A": 1.1, "B": 1.7, "a": 0.9, "b": 2.5, "c": 0.7, "d": 1.4, "par_e": 2.3, "f": 1.3, "g": 1.5, "m": 0.6, "n": 0.9}},
		{"power_log_product", "(((g+(h*x)))^(m)*ln((par_e*(((f*((a+(b*x)))^(p))*((c+(d*x)))^(q)))^(r))))", map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "f": 1.3, "g": 0.9, "h": 1.9, "m": 2.5, "p": 0.8, "q": 1.2, "r": 2.1}, map[string]float64{"a": 1.1, "b": 2.5, "c": 0.7, "d": 1.7, "par_e": 2.3, "f": 1.2, "g": 1.9, "h": 0.9, "m": 0.6, "p": 2.1, "q": 1.3, "r": 0.8}},
		{"linear_power_log_linear", "(((f+(g*x)))^(q)*(a+(b*ln((c*((d+(par_e*x)))^(n))))))", map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "f": 1.3, "g": 0.9, "n": 1.5, "q": 1.2}, map[string]float64{"a": 0.7, "b": 2.3, "c": 0.6, "d": 1.3, "par_e": 1.7, "f": 1.1, "g": 1.5, "n": 0.9, "q": 1.2}},
		{"linear_power_log_linear_nondegenerate", "(((f+(g*x)))^(q)*(a+(b*ln((c*((d+(par_e*x)))^(n))))))", map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "f": 1.3, "g": 0.9, "n": 1.5, "q": 1.2}, map[string]float64{"a": 0.7, "b": 2.3, "c": 0.6, "d": 1.3, "par_e": 1.7, "f": 1.1, "g": 1.5, "n": 0.9, "q": 1.2}},
		{"power_log_ratio_nondegenerate", "(((f+(g*x)))^(m)*(A+(B*ln((par_e*(((a+(b*x))*((c+(d*x)))^((-1))))^(n))))))", map[string]float64{"A": 1.4, "B": 0.9, "a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "f": 1.3, "g": 0.9, "m": 2.5, "n": 1.5}, map[string]float64{"A": 1.1, "B": 1.7, "a": 0.9, "b": 2.5, "c": 0.7, "d": 1.4, "par_e": 2.3, "f": 1.3, "g": 1.5, "m": 0.6, "n": 0.9}},
		{"power_log_product_nondegenerate", "(((g+(h*x)))^(m)*ln((par_e*(((f*((a+(b*x)))^(p))*((c+(d*x)))^(q)))^(r))))", map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "f": 1.3, "g": 0.9, "h": 1.9, "m": 2.5, "p": 0.8, "q": 1.2, "r": 2.1}, map[string]float64{"a": 1.1, "b": 2.5, "c": 0.7, "d": 1.7, "par_e": 2.3, "f": 1.2, "g": 1.9, "h": 0.9, "m": 0.6, "p": 2.1, "q": 1.3, "r": 0.8}},
		{"power_log_binomial_nondegenerate", "(((f*x))^(m)*(a+(b*ln((c*((d+(par_e*(x)^(n))))^(p))))))", map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "f": 1.3, "m": 2.5, "n": 1.5, "p": 0.8}, map[string]float64{"a": 0.8, "b": 2.5, "c": 0.7, "d": 1.5, "par_e": 2.3, "f": 1.3, "m": 0.6, "n": 1.1, "p": 1.7}},
		{"rubi_5_3_7_r1", "arctan((a+(b*(x)^(n))))", map[string]float64{"a": 1.7, "b": 0.6, "n": 1.5}, map[string]float64{"a": 0.6, "b": 1.7, "n": 1.5}},
		{"rubi_3_4_r1", "ln((c*((d+(par_e*(x)^(n))))^(p)))", map[string]float64{"c": 2.3, "d": 1.1, "par_e": 0.7, "n": 1.5, "p": 0.8}, map[string]float64{"c": 0.7, "d": 1.1, "par_e": 2.3, "n": 0.8, "p": 1.5}},
	})
}

// TestCasbenchGapsErrorFunction: group G5, sinh and cosh of d*(a+b*ln(c*x^n))^2, erf and erfi through the logarithmic chart.
func TestCasbenchGapsErrorFunction(t *testing.T) {
	runCasbenchGapCases(t, []casbenchGapCase{
		{"rubi_6_7_9_r91", "sinh((d*((a+(b*ln((c*(x)^(n))))))^(2)))", map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "n": 1.5}, map[string]float64{"a": 1.1, "b": 2.3, "c": 0.6, "d": 1.7, "n": 1.5}},
		{"rubi_6_7_9_r92", "cosh((d*((a+(b*ln((c*(x)^(n))))))^(2)))", map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "n": 1.5}, map[string]float64{"a": 1.1, "b": 2.3, "c": 0.6, "d": 1.7, "n": 1.5}},
		{"rubi_6_7_9_r93", "(((par_e*x))^(m)*sinh((d*((a+(b*ln((c*(x)^(n))))))^(2))))", map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "m": 2.5, "n": 1.5}, map[string]float64{"a": 1.1, "b": 2.5, "c": 0.7, "d": 1.7, "par_e": 2.3, "m": 0.6, "n": 1.5}},
		{"rubi_6_7_9_r94", "(((par_e*x))^(m)*cosh((d*((a+(b*ln((c*(x)^(n))))))^(2))))", map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "m": 2.5, "n": 1.5}, map[string]float64{"a": 1.1, "b": 2.5, "c": 0.7, "d": 1.7, "par_e": 2.3, "m": 0.6, "n": 1.5}},
	})
}

// TestCasbenchGapsElementary: group G6, elementary answers: arcsec by parts, a negative-power quotient, a linear trig quotient.
func TestCasbenchGapsElementary(t *testing.T) {
	runCasbenchGapCases(t, []casbenchGapCase{
		{"rubi_4_1_4_2_r29", "(((A+(B*sin((par_e+(f*x)))))+(C*(sin((par_e+(f*x))))^(2)))*(((a+(b*sin((par_e+(f*x)))))*(c+(d*sin((par_e+(f*x)))))))^((-1)))", map[string]float64{"A": 1.4, "B": 0.9, "C": 2.2, "a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "par_e": 0.7, "f": 1.3}, map[string]float64{"A": 1.1, "B": 1.7, "C": 0.7, "a": 0.9, "b": 2.3, "c": 0.6, "d": 1.4, "par_e": 2.2, "f": 1.3}},
		{"rubi_4_1_6_r18", "(((A+(B*cos((d+(par_e*x)))))+(C*sin((d+(par_e*x)))))*(((a+(b*cos((d+(par_e*x)))))+(c*sin((d+(par_e*x))))))^((-1)))", map[string]float64{"A": 2, "B": 3, "C": 5, "a": 2, "b": 3, "c": 5, "d": 7, "par_e": 1}, map[string]float64{"A": 2, "B": 3, "C": 5, "a": 2, "b": 3, "c": 5, "d": 7, "par_e": 1}},
		{"F468", "arcsec(a+b*x)/x^4", map[string]float64{"a": 1.7, "b": 0.6}, map[string]float64{"a": 0.9, "b": 2.2}},
	})
}

// TestCasbenchGapsHurwitzZeta: group G7, Maple's Zeta(0, s, a).
func TestCasbenchGapsHurwitzZeta(t *testing.T) {
	runCasbenchGapCases(t, []casbenchGapCase{
		{"F630", "x^2*Zeta(0,s,a+b*x)", map[string]float64{"a": 1.7, "b": 0.6, "s": 1.9}, map[string]float64{"a": 0.9, "b": 2.2, "s": 0.75}},
	})
}
