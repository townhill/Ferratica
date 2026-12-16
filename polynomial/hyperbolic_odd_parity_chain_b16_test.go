package polynomial

import (
	"math"
	"math/big"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// RUBI batch 16 (6.1.7 / 6.2.7): the hyperbolic odd-parity chain-rule substitution
// (integrate_hyperbolic_odd_parity_chain.go, the sibling of tryIntegrateTrigOddParityChain). The
// theorem (Bronstein, Symbolic Integration I, Lemma 3.2.2 and the identity cosh^2 - sinh^2 = 1) is
// stated in that file's header comment.

// hyperbolicOddParityRubiRow is one RUBI integrand with its expected antiderivative and the declared
// parameters of its test (e is a DECLARED parameter, so IntegrateStringWithParams aliases it).
type hyperbolicOddParityRubiRow struct {
	integrand, expected string
	params              []string
}

// hyperbolicOddParityRubiRows are the RUBI 6.1.7 / 6.2.7 rows that returned "Undecided" before the
// route existed (TestRubiHyperbolicFunctions61HyperbolicSine613Parametric / ...614Parametric /
// ...614Numeric).
func hyperbolicOddParityRubiRows() []hyperbolicOddParityRubiRow {
	return []hyperbolicOddParityRubiRow{
		{`sinh(e+f*x)*sqrt(a+b*sinh(e+f*x)^2)`, `1/2*(a-b)*atanh(cosh(e+f*x)*sqrt(b)/sqrt(a-b+b*cosh(e+f*x)^2))/(f*sqrt(b))+1/2*cosh(e+f*x)*sqrt(a-b+b*cosh(e+f*x)^2)/f`, []string{"a", "b", "e", "f"}},
		{`sinh(e+f*x)^3*sqrt(a+b*sinh(e+f*x)^2)`, `-1/8*(a-b)*(a+3*b)*atanh(cosh(e+f*x)*sqrt(b)/sqrt(a-b+b*cosh(e+f*x)^2))/(b^(3/2)*f)+1/4*cosh(e+f*x)*(a-b+b*cosh(e+f*x)^2)^(3/2)/(b*f)-1/8*(a+3*b)*cosh(e+f*x)*sqrt(a-b+b*cosh(e+f*x)^2)/(b*f)`, []string{"a", "b", "e", "f"}},
		{`csch(e+f*x)*sqrt(a+b*sinh(e+f*x)^2)`, `-atanh(cosh(e+f*x)*sqrt(a)/sqrt(a-b+b*cosh(e+f*x)^2))*sqrt(a)/f+atanh(cosh(e+f*x)*sqrt(b)/sqrt(a-b+b*cosh(e+f*x)^2))*sqrt(b)/f`, []string{"a", "b", "e", "f"}},
		{`sinh(e+f*x)/sqrt(a+b*sinh(e+f*x)^2)`, `atanh(cosh(e+f*x)*sqrt(b)/sqrt(a-b+b*cosh(e+f*x)^2))/(f*sqrt(b))`, []string{"a", "b", "e", "f"}},
		{`sinh(e+f*x)^3/(a+b*sinh(e+f*x)^2)^(3/2)`, `atanh(cosh(e+f*x)*sqrt(b)/sqrt(a-b+b*cosh(e+f*x)^2))/(b^(3/2)*f)-a*cosh(e+f*x)/((a-b)*b*f*sqrt(a-b+b*cosh(e+f*x)^2))`, []string{"a", "b", "e", "f"}},
		{`cosh(e+f*x)^3*sqrt(a+b*sinh(e+f*x)^2)`, `-1/8*a*(a-4*b)*atanh(sinh(e+f*x)*sqrt(b)/sqrt(a+b*sinh(e+f*x)^2))/(b^(3/2)*f)+1/4*sinh(e+f*x)*(a+b*sinh(e+f*x)^2)^(3/2)/(b*f)-1/8*(a-4*b)*sinh(e+f*x)*sqrt(a+b*sinh(e+f*x)^2)/(b*f)`, []string{"a", "b", "e", "f"}},
		{`sech(e+f*x)*sqrt(a+b*sinh(e+f*x)^2)`, `arctan(sinh(e+f*x)*sqrt(a-b)/sqrt(a+b*sinh(e+f*x)^2))*sqrt(a-b)/f+atanh(sinh(e+f*x)*sqrt(b)/sqrt(a+b*sinh(e+f*x)^2))*sqrt(b)/f`, []string{"a", "b", "e", "f"}},
		{`cosh(e+f*x)^3/sqrt(a+b*sinh(e+f*x)^2)`, `-1/2*(a-2*b)*atanh(sinh(e+f*x)*sqrt(b)/sqrt(a+b*sinh(e+f*x)^2))/(b^(3/2)*f)+1/2*sinh(e+f*x)*sqrt(a+b*sinh(e+f*x)^2)/(b*f)`, []string{"a", "b", "e", "f"}},
		{`coth(e+f*x)*sqrt(a+a*sinh(e+f*x)^2)`, `-atanh(sqrt(a*cosh(e+f*x)^2)/sqrt(a))*sqrt(a)/f+sqrt(a*cosh(e+f*x)^2)/f`, []string{"a", "e", "f"}},
		{`coth(e+f*x)^3*sqrt(a+a*sinh(e+f*x)^2)`, `-1/2*(a*cosh(e+f*x)^2)^(3/2)*csch(e+f*x)^2/(a*f)-3/2*atanh(sqrt(a*cosh(e+f*x)^2)/sqrt(a))*sqrt(a)/f+3/2*sqrt(a*cosh(e+f*x)^2)/f`, []string{"a", "e", "f"}},
		{`sqrt(a+a*sinh(e+f*x)^2)*tanh(e+f*x)^2`, `-arctan(sinh(e+f*x))*sech(e+f*x)*sqrt(a*cosh(e+f*x)^2)/f+sqrt(a*cosh(e+f*x)^2)*tanh(e+f*x)/f`, []string{"a", "e", "f"}},
		{`coth(e+f*x)/sqrt(a+a*sinh(e+f*x)^2)`, `-atanh(sqrt(a*cosh(e+f*x)^2)/sqrt(a))/(f*sqrt(a))`, []string{"a", "e", "f"}},
		{`tanh(e+f*x)^2/sqrt(a+a*sinh(e+f*x)^2)`, `1/2*arctan(sinh(e+f*x))*cosh(e+f*x)/(f*sqrt(a*cosh(e+f*x)^2))-1/2*tanh(e+f*x)/(f*sqrt(a*cosh(e+f*x)^2))`, []string{"a", "e", "f"}},
		{`coth(e+f*x)*sqrt(a+b*sinh(e+f*x)^2)`, `-atanh(sqrt(a+b*sinh(e+f*x)^2)/sqrt(a))*sqrt(a)/f+sqrt(a+b*sinh(e+f*x)^2)/f`, []string{"a", "b", "e", "f"}},
		{`sqrt(a+b*sinh(e+f*x)^2)*tanh(e+f*x)`, `-atanh(sqrt(a+b*sinh(e+f*x)^2)/sqrt(a-b))*sqrt(a-b)/f+sqrt(a+b*sinh(e+f*x)^2)/f`, []string{"a", "b", "e", "f"}},
		{`cosh(c+d*x)^3/(a+b*sqrt(sinh(c+d*x)))`, `-2*a*(a^4+b^4)*log(a+b*sqrt(sinh(c+d*x)))/(b^6*d)-a^3*sinh(c+d*x)/(b^4*d)+2/3*a^2*sinh(c+d*x)^(3/2)/(b^3*d)-1/2*a*sinh(c+d*x)^2/(b^2*d)+2/5*sinh(c+d*x)^(5/2)/(b*d)+2*(a^4+b^4)*sqrt(sinh(c+d*x))/(b^5*d)`, []string{"a", "b", "c", "d"}},
		{`sech(c+d*x)/(a+b*sqrt(sinh(c+d*x)))`, `a^3*arctan(sinh(c+d*x))/((a^4+b^4)*d)+a*b^2*log(cosh(c+d*x))/((a^4+b^4)*d)-2*a*b^2*log(a+b*sqrt(sinh(c+d*x)))/((a^4+b^4)*d)+b*(a^2-b^2)*arctan(1-sqrt(2)*sqrt(sinh(c+d*x)))/((a^4+b^4)*d*sqrt(2))-b*(a^2-b^2)*arctan(1+sqrt(2)*sqrt(sinh(c+d*x)))/((a^4+b^4)*d*sqrt(2))-1/2*b*(a^2+b^2)*log(1+sinh(c+d*x)-sqrt(2)*sqrt(sinh(c+d*x)))/((a^4+b^4)*d*sqrt(2))+1/2*b*(a^2+b^2)*log(1+sinh(c+d*x)+sqrt(2)*sqrt(sinh(c+d*x)))/((a^4+b^4)*d*sqrt(2))`, []string{"a", "b", "c", "d"}},
		{`(a+b*sinh(e+f*x)^2)^p`, `AppellF1(1/2,1/2,-p,3/2,-sinh(e+f*x)^2,-b*sinh(e+f*x)^2/a)*(a+b*sinh(e+f*x)^2)^p*sqrt(cosh(e+f*x)^2)*tanh(e+f*x)/(f*(1+b*sinh(e+f*x)^2/a)^p)`, []string{"a", "b", "e", "f", "p"}},
		{`sinh(e+f*x)^2*(a+b*sinh(e+f*x)^2)^p`, `1/3*AppellF1(3/2,2+p,-p,5/2,tanh(e+f*x)^2,(a-b)*tanh(e+f*x)^2/a)*(sech(e+f*x)^2)^p*(a+b*sinh(e+f*x)^2)^p*tanh(e+f*x)^3/(f*(1-(a-b)*tanh(e+f*x)^2/a)^p)`, []string{"a", "b", "e", "f", "p"}},
		{`csch(e+f*x)*(a+b*sinh(e+f*x)^2)^p`, `-AppellF1(1/2,1,-p,3/2,cosh(e+f*x)^2,-b*cosh(e+f*x)^2/(a-b))*cosh(e+f*x)*(a-b+b*cosh(e+f*x)^2)^p/(f*(1+b*cosh(e+f*x)^2/(a-b))^p)`, []string{"a", "b", "e", "f", "p"}},
		{`coth(x)*sqrt(a+b*sinh(x))`, `-2*atanh(sqrt(a+b*sinh(x))/sqrt(a))*sqrt(a)+2*sqrt(a+b*sinh(x))`, []string{"a", "b"}},
		{`coth(x)/sqrt(a+b*sinh(x))`, `-2*atanh(sqrt(a+b*sinh(x))/sqrt(a))/sqrt(a)`, []string{"a", "b"}},
		{`(1+sinh(x)^2)^(3/2)`, `1/3*(cosh(x)^2)^(3/2)*tanh(x)+2/3*sqrt(cosh(x)^2)*tanh(x)`, nil},
		{`(-1-sinh(x)^2)^(3/2)`, `1/3*(-cosh(x)^2)^(3/2)*tanh(x)-2/3*sqrt(-cosh(x)^2)*tanh(x)`, nil},
	}
}

// extraHyperbolicOddParityIdentityRows are variations on the RUBI families: numeric arguments, a
// constant factor and a sign, the other radicand function, higher powers, tanh/coth/sech/csch
// spellings and the even-parity kappa charts of both kept functions.
var extraHyperbolicOddParityIdentityRows = []string{
	"sinh(2*x+1)^3*sqrt(3+5*sinh(2*x+1)^2)",
	"-3*cosh(e+f*x)^3*sqrt(a+b*sinh(e+f*x)^2)/c",
	"5*sinh(2*x+1)^3/(7*sqrt(3+5*sinh(2*x+1)^2))",
	"sinh(e+f*x)*sqrt(a+b*cosh(e+f*x)^2)",
	"sinh(e+f*x)^5/(a+b*sinh(e+f*x)^2)^(5/2)",
	"csch(e+f*x)^3*(a+b*sinh(e+f*x)^2)^(3/2)",
	"csch(e+f*x)^3/(a+b*sinh(e+f*x)^2)^(3/2)",
	"cosh(e+f*x)*(a+b*sinh(e+f*x)^2)^(3/2)",
	"cosh(e+f*x)^5*sqrt(a+b*sinh(e+f*x)^2)",
	"sech(e+f*x)^3/sqrt(a+b*sinh(e+f*x)^2)",
	"sech(e+f*x)^5*sqrt(a+b*sinh(e+f*x)^2)",
	"coth(e+f*x)^3*sqrt(a+b*sinh(e+f*x)^2)",
	"tanh(e+f*x)*sqrt(a+b*cosh(e+f*x)^2)",
	"cosh(e+f*x)*sqrt(a+b*csch(e+f*x)^2)",
	"sinh(e+f*x)*sqrt(a+b*sech(e+f*x)^2)",
	"sinh(e+f*x)^3*sqrt(a+b*cosh(e+f*x)^2+c*sinh(e+f*x)^4)",
	"cosh(e+f*x)*(a+b*sinh(e+f*x)^2)^(p+1/3)",
	"sech(e+f*x)^2*cosh(e+f*x)*(a+b*sinh(e+f*x)^2)^(p+1/3)",
	// even-parity kappa charts
	"sinh(e+f*x)^4*(a+b*sinh(e+f*x)^2)^p",
	"cosh(e+f*x)^2*(a+b*sinh(e+f*x)^2)^p",
	"cosh(e+f*x)^4*(a+b*sinh(e+f*x)^2)^p",
	"csch(e+f*x)^2*(a+b*sinh(e+f*x)^2)^p",
	"csch(e+f*x)^4*(a+b*sinh(e+f*x)^2)^p",
	"sech(e+f*x)^2*(a+b*sinh(e+f*x)^2)^p",
	"sech(e+f*x)^4*(a+b*sinh(e+f*x)^2)^p",
	"(a+b*cosh(e+f*x)^2)^p",
	"(a+b*sinh(c+d*x)^2)^p*tanh(c+d*x)^2",
	"coth(c+d*x)^2*(a+b*sinh(c+d*x)^2)^p",
	"-7*coth(e+f*x)^6*sqrt(a+b*sinh(e+f*x)^2)/(3*c)",
	"sqrt(a+b*sinh(e+f*x)^2)",
	"sinh(e+f*x)^2*sqrt(a+b*cosh(e+f*x)^2+c*sinh(e+f*x)^4)",
	"cosh(e+f*x)^2*sqrt(1+sinh(e+f*x)^2)",
}

// TestHyperbolicOddParityChainImageIdentity checks, at complex points and for parameters of both
// signs, that the planned image is an identity of VALUES: F(x) = h(u(x)) * D(u)(x) for a plain chart
// and F(x) = kappa(x) * h(u(x)) * D(u)(x) for a kappa chart, where kappa = even/sqrt(even^2) must be
// locally constant of modulus one (D kappa = 0). It mirrors TestOddParityChainImageIdentity.
func TestHyperbolicOddParityChainImageIdentity(t *testing.T) {
	var rows []string
	for _, row := range hyperbolicOddParityRubiRows() {
		rows = append(rows, row.integrand)
	}
	rows = append(rows, extraHyperbolicOddParityIdentityRows...)
	xs := []complex128{complex(0.31, 0.17), complex(-0.52, 0.23), complex(0.9, -0.41), complex(-1.3, -0.29)}
	bindings := []map[string]complex128{
		{"a": 2.5, "b": 1.5, "c": 0.7, "d": 1.1, "e": 0.4, "f": 1.3, "p": 0.35},
		{"a": -1.7, "b": 2.2, "c": -0.9, "d": -0.7, "e": -0.6, "f": -0.8, "p": 1.6},
		{"a": 1.9, "b": -2.3, "c": 1.1, "d": 2.4, "e": 0.9, "f": 2.1, "p": -0.45},
	}
	for _, integrand := range rows {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(integrand)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse: %v", errs)
			}
			theta, uVar, cands, ok := oddParityPlanHyperbolic(parsed, "x")
			if !ok || len(cands) == 0 {
				t.Fatalf("plan declined %q", integrand)
			}
			for _, cand := range cands {
				if !cand.chart.hyperbolic || cand.chart.jacobianNegative {
					t.Fatalf("chart %s: not a positive-Jacobian hyperbolic chart: %+v", cand.chart.kept, cand.chart)
				}
				checked := 0
				for _, binding := range bindings {
					for _, x := range xs {
						env := map[string]complex128{"x": x}
						for k, v := range binding {
							env[k] = v
						}
						lhs, err := cdEval(parsed, "x", env)
						if err != nil {
							continue
						}
						u, err := cdEval(ast.NewCall(cand.chart.kept, cloneExprAST(theta)), "x", env)
						if err != nil {
							continue
						}
						env2 := map[string]complex128{strings.ToLower(uVar): u.v}
						for k, v := range binding {
							env2[k] = v
						}
						hv, err := cdEval(cand.image, "\x00none", env2)
						if err != nil {
							continue
						}
						total := hv.v * u.d
						if cand.chart.kappa {
							kappa := ast.NewDiv(ast.NewCall(cand.chart.even, cloneExprAST(theta)),
								ast.NewCall("sqrt", ast.NewPower(ast.NewCall(cand.chart.even, cloneExprAST(theta)),
									ast.NewNumberLiteral(big.NewRat(2, 1)))))
							kv, err := cdEval(kappa, "x", env)
							if err != nil {
								continue
							}
							// a locally constant factor: derivative zero (off the cut), modulus one
							if cmplx.Abs(kv.d) > 1e-8 {
								t.Fatalf("chart %s: D(kappa) = %v at x=%v, want 0", cand.chart.kept, kv.d, x)
							}
							if math.Abs(cmplx.Abs(kv.v)-1) > 1e-9 {
								t.Fatalf("chart %s: |kappa| = %v at x=%v, want 1", cand.chart.kept, cmplx.Abs(kv.v), x)
							}
							total *= kv.v
						}
						// A tangent chart (tanh / coth) carries locally constant factors of its own
						// (the kappa of a normalized radical, cand.extra): F = prod(extra) * h(u) * D(u).
						for _, extra := range cand.extra {
							ev, err := cdEval(extra, "x", env)
							if err != nil {
								total = cmplx.NaN()
								break
							}
							if cmplx.Abs(ev.d) > 1e-8*(1+cmplx.Abs(ev.v)) {
								t.Fatalf("chart %s: an extra factor has D = %v at x=%v, want 0", cand.chart.kept, ev.d, x)
							}
							total *= ev.v
						}
						if cmplx.IsNaN(total) {
							continue
						}
						if cmplx.Abs(lhs.v-total) > 1e-9*(1+cmplx.Abs(lhs.v)) {
							t.Fatalf("chart %s: F(x)=%v but the substitution gives %v at x=%v params=%v",
								cand.chart.kept, lhs.v, total, x, binding)
						}
						checked++
					}
				}
				if checked < 6 {
					t.Fatalf("chart %s: only %d sample points evaluated", cand.chart.kept, checked)
				}
			}
		})
	}
}

// TestHyperbolicOddParityChartSelection pins which charts apply, in order (a quote marks a kappa
// chart): the plain charts need an odd exponent of the differential-absorbing function, the kappa
// charts an even one and an even image.
func TestHyperbolicOddParityChartSelection(t *testing.T) {
	cases := []struct {
		integrand string
		want      []string
	}{
		{"sinh(e+f*x)^3*sqrt(a+b*sinh(e+f*x)^2)", []string{"cosh"}},
		{"cosh(e+f*x)^3*sqrt(a+b*sinh(e+f*x)^2)", []string{"sinh"}},
		{"sinh(e+f*x)*sqrt(a+b*cosh(e+f*x)^2)", []string{"cosh"}},
		{"coth(e+f*x)*sqrt(a+b*sinh(e+f*x)^2)", []string{"cosh", "sinh"}},
		{"coth(x)*sqrt(a+b*sinh(x))", []string{"sinh"}},
		{"sinh(e+f*x)^2*(a+b*sinh(e+f*x)^2)^p", []string{"sinh'", "cosh'"}},
		{"(a+b*sinh(e+f*x)^2)^p", []string{"sinh'", "cosh'"}},
		// the tangent charts are offered after the odd and kappa charts and tried first only when their image
		// has strictly fewer radicals: here a single sqrt(a*(1-u^2)) against two radicals
		{"sqrt(a+a*sinh(e+f*x)^2)*tanh(e+f*x)^2", []string{"tanh", "coth", "sinh'", "cosh'"}},
		// a radical of a linear function of u is not even in u: no kappa chart
		{"cosh(e+f*x)^2*sqrt(a+b*sinh(e+f*x))", nil},
	}
	for _, tc := range cases {
		parsed, errs := parser.Parse(tc.integrand)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("parse %q: %v", tc.integrand, errs)
		}
		_, _, cands, ok := oddParityPlanHyperbolic(parsed, "x")
		var got []string
		if ok {
			for _, c := range cands {
				name := c.chart.kept
				if c.chart.kappa {
					name += "'"
				}
				got = append(got, name)
			}
		}
		if strings.Join(got, ",") != strings.Join(tc.want, ",") {
			t.Errorf("%s: charts %v, want %v", tc.integrand, got, tc.want)
		}
	}
}

// TestHyperbolicOddParityDeclines: shapes the route must not take (a decline is "not handled").
func TestHyperbolicOddParityDeclines(t *testing.T) {
	rows := []struct{ integrand, reason string }{
		{"sin(x)^3*sqrt(a+sinh(x)^2)", "mixed circular and hyperbolic families"},
		{"sinh(x)^3*sqrt(a+sin(x)^2)", "a circular call at the variable has no hyperbolic image"},
		{"sinh(x)^3*cosh(x)^2", "no radical or symbolic power"},
		{"sinh(x)*sqrt(a+b*sinh(2*x)^2)", "two different arguments"},
		{"sinh(x)^2*sqrt(a+b*sinh(x))", "the kappa image is not even in u"},
		{"sinh(x)*sqrt(a+b*tan(x))", "a circular function of the variable inside the radical"},
		{"sinh(x)*sqrt(a+x)", "the variable outside the hyperbolic argument"},
	}
	for _, tc := range rows {
		parsed, errs := parser.Parse(tc.integrand)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("parse %q: %v", tc.integrand, errs)
		}
		if _, _, cands, ok := oddParityPlanHyperbolic(parsed, "x"); ok {
			t.Errorf("%s (%s): plan produced %d candidate(s), want a decline", tc.integrand, tc.reason, len(cands))
		}
	}
}

// TestHyperbolicOddParityRubiRows: every RUBI row of the family must now return an answer that is
// equivalent to RUBI's expected antiderivative.
func TestHyperbolicOddParityRubiRows(t *testing.T) {
	for _, row := range hyperbolicOddParityRubiRows() {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			answer, err := IntegrateStringWithParams(row.integrand, "x", row.params)
			if err != nil {
				t.Fatalf("error: %v", err)
			}
			if IsNoElementaryAnswerOutput(answer) {
				t.Fatalf("no answer for %q: %s", row.integrand, answer)
			}
			t.Logf("answer: %s", answer)
			if !RubiResultEquivalent(row.integrand, "x", answer, row.expected) {
				t.Fatalf("answer for %q is not equivalent to RUBI's\nanswer:   %s\nexpected: %s", row.integrand, answer, row.expected)
			}
		})
	}
}

// TestHyperbolicOddParityRubiRowsReachRoute: reachability. A row of each chart (C_h, S_h, both plain
// charts, the kappa charts) must be answered by hyperbolic-odd-parity-chain-substitution itself with
// a verified outcome, so a stage test of the plan cannot pass while the pipeline never calls the
// route. Rows whose radicand is a hyperbolic Pythagorean square (a+a*sinh^2 = a*cosh^2) belong to
// the earlier constant-ratio-square-radicand route and are not pinned here.
func TestHyperbolicOddParityRubiRowsReachRoute(t *testing.T) {
	rows := map[string][]string{
		"sinh(e+f*x)^3*sqrt(a+b*sinh(e+f*x)^2)": {"a", "b", "e", "f"},
		"cosh(e+f*x)^3*sqrt(a+b*sinh(e+f*x)^2)": {"a", "b", "e", "f"},
		"coth(e+f*x)*sqrt(a+b*sinh(e+f*x)^2)":   {"a", "b", "e", "f"},
		"sinh(e+f*x)^2*(a+b*sinh(e+f*x)^2)^p":   {"a", "b", "e", "f", "p"},
		"(a+b*sinh(e+f*x)^2)^p":                 {"a", "b", "e", "f", "p"},
		"coth(x)*sqrt(a+b*sinh(x))":             {"a", "b"},
		"cosh(c+d*x)^3/(a+b*sqrt(sinh(c+d*x)))": {"a", "b", "c", "d"},
	}
	for integrand, params := range rows {
		integrand, params := integrand, params
		t.Run(integrand, func(t *testing.T) {
			outcome, err := integrateStringOutcome(integrand, "x", params, AlgebraicLogDisplayExplicit)
			if err != nil || outcome == nil || outcome.Certificate == nil {
				t.Fatalf("no outcome for %q: %v", integrand, err)
			}
			if got := outcome.Certificate.Method; got != "hyperbolic-odd-parity-chain-substitution" {
				t.Fatalf("%q answered by %q, want hyperbolic-odd-parity-chain-substitution", integrand, got)
			}
			if !outcome.Certificate.Verified {
				t.Fatalf("%q: the route's outcome is not verified: %+v", integrand, outcome.Certificate)
			}
		})
	}
}

// TestHyperbolicOddParityRouteAnswersVerify calls the route directly (no e parameter, so the CLI
// aliasing is not involved) and checks the FINAL answer against the ORIGINAL integrand with the
// both-sign numeric verifier, plus the negative control that a wrong copy is not accepted.
func TestHyperbolicOddParityRouteAnswersVerify(t *testing.T) {
	rows := []string{
		"sinh(c+d*x)*sqrt(a+b*sinh(c+d*x)^2)",
		"sinh(c+d*x)^3*sqrt(a+b*sinh(c+d*x)^2)",
		"cosh(c+d*x)^3*sqrt(a+b*sinh(c+d*x)^2)",
		"coth(c+d*x)*sqrt(a+b*sinh(c+d*x)^2)",
		"sech(c+d*x)*sqrt(a+b*sinh(c+d*x)^2)",
		"sinh(2*x+1)^3*sqrt(3+5*sinh(2*x+1)^2)",
		"-3*cosh(c+d*x)^3*sqrt(a+b*sinh(c+d*x)^2)/g",
		"coth(x)*sqrt(a+b*sinh(x))",
	}
	for _, integrand := range rows {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(integrand)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse: %v", errs)
			}
			var proof bool
			answer, ok := tryIntegrateHyperbolicOddParityChain(parsed, "x", &proof, nil)
			if !ok {
				t.Fatalf("route declined %q", integrand)
			}
			if got := verifyRenderedAnswerNumeric(integrand, answer, "x"); got != renderedMatch {
				t.Fatalf("answer for %q: numeric verdict %v, want Match\nanswer: %s", integrand, got, answer)
			}
			oddParityRenderedNegativeControl(t, integrand, answer)
		})
	}
}
