package polynomial

import (
	"math/big"
	"math/cmplx"
	"strings"
	"testing"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

// RUBI batch 13 (4.3.3, 4.3.4, 4.4.2, 4.4.9): odd powers of sin/csc/tan/cot times radicals of
// tan^2 or cot^2. The odd charts u = cos / u = sin leave radicands that are LAURENT polynomials in u
// (a + b (1-u^2) u^(-2)); the reciprocal charts v = sec / v = csc (integrate_trig_reciprocal_chart.go)
// make them polynomials (a - b + b v^2), and an even quartic radicand of an odd image is pulled back
// by w = v^2. Every answer is checked against the ORIGINAL integrand, with a negative control.

// TestReciprocalChartImageIdentity checks the substitution with no inner integration: for every
// candidate chart, F(x) = h(v(x)) * v'(x) at complex points and parameters of both signs, with
// v = sec(theta), csc(theta), or their squares for the square pullback.
func TestReciprocalChartImageIdentity(t *testing.T) {
	rows := []struct {
		integrand string
		chart     string // kept function of the FIRST candidate, "^2" marks the square pullback
	}{
		{"sin(e+f*x)*sqrt(a+b*tan(e+f*x)^2)", "sec"},
		{"sin(e+f*x)^5*sqrt(a+b*tan(e+f*x)^2)", "sec"},
		{"csc(e+f*x)*sqrt(a+b*tan(e+f*x)^2)", "sec"},
		{"csc(e+f*x)^3/(a+b*tan(e+f*x)^2)^(5/2)", "sec"},
		{"sin(e+f*x)^3*(a+b*tan(e+f*x)^2)^(3/2)", "sec"},
		{"csc(e+f*x)*(a+b*tan(e+f*x)^2)^p", "sec"},
		{"-3*sin(2*x+1)^3*sqrt(2+5*tan(2*x+1)^2)/7", "sec"},
		// cot^2 radicals go through u = sin and v = csc
		{"cos(e+f*x)*sqrt(a+b*cot(e+f*x)^2)", "csc"},
		{"sec(e+f*x)^3/sqrt(a+b*cot(e+f*x)^2)", "csc"},
		// even quartic radicands: square pullback w = sec^2 / csc^2
		{"tan(d+e*x)/sqrt(a+b*tan(d+e*x)^2+c*tan(d+e*x)^4)", "sec^2"},
		{"tan(d+e*x)^5*sqrt(a+b*tan(d+e*x)^2+c*tan(d+e*x)^4)", "sec^2"},
		{"cot(d+e*x)^3*sqrt(a+b*tan(d+e*x)^2+c*tan(d+e*x)^4)", "sec^2"},
		{"tan(d+e*x)^5/(a+b*tan(d+e*x)^2+c*tan(d+e*x)^4)^(3/2)", "sec^2"},
		{"cot(x)*sqrt(a+b*cot(x)^4)", "csc^2"},
		{"cot(d+e*x)^3/(a+b*cot(d+e*x)^2+c*cot(d+e*x)^4)^(3/2)", "csc^2"},
	}
	xs := []complex128{complex(0.31, 0.17), complex(-0.52, 0.23), complex(0.9, -0.41), complex(-1.3, -0.29)}
	bindings := []map[string]complex128{
		{"a": 2.5, "b": 1.5, "c": 0.7, "d": 0.3, "e": 1.1, "f": 1.3, "p": 0.35},
		{"a": -1.7, "b": 2.2, "c": -0.9, "d": -0.7, "e": -0.6, "f": -0.8, "p": 1.6},
		{"a": 1.9, "b": -2.3, "c": 1.1, "d": 2.4, "e": 0.9, "f": 2.1, "p": -0.45},
	}
	for _, row := range rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(row.integrand)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse: %v", errs)
			}
			theta, uVar, cands, ok := oddParityPlan(parsed, "x")
			if !ok || len(cands) == 0 {
				t.Fatalf("plan declined %q", row.integrand)
			}
			first := cands[0].chart
			got := first.kept
			if first.squared {
				got += "^2"
			}
			if !first.reciprocal || got != row.chart {
				t.Fatalf("first chart = %+v, want reciprocal %s", first, row.chart)
			}
			for _, cand := range cands {
				if !cand.chart.reciprocal {
					continue
				}
				var v ast.Expr = ast.NewCall(cand.chart.kept, cloneExprAST(theta))
				if cand.chart.squared {
					v = ast.NewPower(v, ast.NewNumberLiteral(big.NewRat(2, 1)))
				}
				checked := 0
				for _, binding := range bindings {
					for _, x := range xs {
						env := map[string]complex128{"x": x}
						for k, val := range binding {
							env[k] = val
						}
						lhs, err := cdEval(parsed, "x", env)
						if err != nil {
							continue
						}
						vv, err := cdEval(v, "x", env)
						if err != nil {
							continue
						}
						env2 := map[string]complex128{strings.ToLower(uVar): vv.v}
						for k, val := range binding {
							env2[k] = val
						}
						h, err := cdEval(cand.image, "\x00none", env2)
						if err != nil {
							continue
						}
						if rhs := h.v * vv.d; cmplx.Abs(lhs.v-rhs) > 1e-9*(1+cmplx.Abs(lhs.v)) {
							t.Fatalf("chart %+v: F(x)=%v but h(v) v' = %v at x=%v params=%v\nimage: %s",
								cand.chart, lhs.v, rhs, x, binding, formatExpr(cand.image))
						}
						checked++
					}
				}
				if checked < 6 {
					t.Fatalf("chart %+v: only %d sample points evaluated", cand.chart, checked)
				}
			}
		})
	}
}

// The reciprocal chart must not be offered when the plain chart already has polynomial radicands
// (inputs the odd charts handled before keep their chart), nor for even-parity inputs, which keep
// the kappa / tangent charts.
func TestReciprocalChartNotOffered(t *testing.T) {
	rows := []string{
		"sin(e+f*x)^3*sqrt(a+b*sin(e+f*x)^2)",
		"csc(e+f*x)*sqrt(a+b*sin(e+f*x)^2)",
		"tan(e+f*x)*sqrt(a+b*cos(e+f*x)^2)",
		"tan(e+f*x)^2*(a+b*tan(e+f*x)^2)^p",
		"cot(e+f*x)^2*(a+b*tan(e+f*x)^2)^p",
		"sqrt(a+b*tan(e+f*x)^2)",
	}
	for _, integrand := range rows {
		parsed, errs := parser.Parse(integrand)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("parse %q: %v", integrand, errs)
		}
		_, _, cands, _ := oddParityPlan(parsed, "x")
		for _, cand := range cands {
			if cand.chart.reciprocal {
				t.Fatalf("%q: reciprocal chart %+v offered", integrand, cand.chart)
			}
		}
	}
}

// End to end through the route: elementary answers are checked by the rendered both-sign numeric
// verifier against the original integrand (with the 11/10 negative control), AppellF1 answers by the
// branch-aware complex-AD certificate.
func TestReciprocalChartRouteRows(t *testing.T) {
	rows := []string{
		// 4.3.3: odd sin / csc times radicals of a + b tan^2 (both residue orbits sqrt(a), sqrt(b))
		"sin(e+f*x)*sqrt(a+b*tan(e+f*x)^2)",
		"sin(e+f*x)^3*sqrt(a+b*tan(e+f*x)^2)",
		"csc(e+f*x)*sqrt(a+b*tan(e+f*x)^2)",
		"csc(e+f*x)^3*(a+b*tan(e+f*x)^2)^(3/2)",
		"csc(e+f*x)/sqrt(a+b*tan(e+f*x)^2)",
		"csc(e+f*x)^3/(a+b*tan(e+f*x)^2)^(5/2)",
		"sin(e+f*x)*(a+b*tan(e+f*x)^2)^(3/2)",
		// variations: numeric slope and offset, numeric coefficients, a constant factor
		"sin(2*x+1)^3*sqrt(3+5*tan(2*x+1)^2)",
		"-2*csc(3*x)*sqrt(a+b*tan(3*x)^2)/c",
		"cos(e+f*x)*sqrt(a+b*cot(e+f*x)^2)",
		// 4.3.4 / 4.4.2: even quartic radicands, square pullback
		"tan(d+e*x)/sqrt(a+b*tan(d+e*x)^2+c*tan(d+e*x)^4)",
		"cot(x)/sqrt(a+b*cot(x)^4)",
		"cot(x)*sqrt(a+b*cot(x)^4)",
	}
	for _, integrand := range rows {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			answer, ok, proof, elapsed := oddParityRun(t, integrand)
			if !ok {
				t.Fatalf("route declined %q after %v", integrand, elapsed)
			}
			t.Logf("%v exactProof=%v", elapsed.Round(time.Millisecond), proof)
			if got := verifyRenderedAnswerNumeric(integrand, answer, "x"); got != renderedMatch {
				t.Fatalf("answer for %q: numeric verdict %v, want Match\nanswer: %s", integrand, got, answer)
			}
			oddParityRenderedNegativeControl(t, integrand, answer)
		})
	}
}

func TestReciprocalChartAppellF1Rows(t *testing.T) {
	rows := []string{
		"csc(e+f*x)*(a+b*tan(e+f*x)^2)^p",
		"csc(e+f*x)^3*(a+b*tan(e+f*x)^2)^p",
		// even parity: the tangent chart with u^(-2k) (tcPow writes (1/u)^k as 1/u^k)
		"cot(e+f*x)^2*(a+b*tan(e+f*x)^2)^p",
		"cot(e+f*x)^4*(a+b*tan(e+f*x)^2)^p",
	}
	for _, integrand := range rows {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			answer, ok, _, elapsed := oddParityRun(t, integrand)
			if !ok {
				t.Fatalf("route declined %q after %v", integrand, elapsed)
			}
			if !strings.Contains(answer, "AppellF1") {
				t.Fatalf("answer does not contain AppellF1: %s", answer)
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !v.Certifies() {
				t.Fatalf("complex-AD verification does not certify the answer: %+v\nanswer: %s", v, answer)
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, "(101/100)*("+answer+")", "x"); v.Certifies() {
				t.Fatalf("negative control: complex AD certified a scaled (wrong) answer")
			}
		})
	}
}

// oddParityToLaurent inverts monomials only: a sum in a denominator is not a Laurent polynomial.
func TestOddParityToLaurent(t *testing.T) {
	cases := []struct {
		src     string
		ok      bool
		minDeg  int
		polyStr string
	}{
		{"a+b*(1-u^(-2))*u^2", true, 0, "a - b + b*u^2"},
		{"a+b*(1-u^2)*u^(-2)", true, -2, ""},
		{"a+b*(1-(u^(-1))^2)*(u^(-1))^(-2)", true, 0, "a - b + b*u^2"},
		{"(a+b*u^2)/u^2", true, -2, ""},
		{"a/(1+u^2)", false, 0, ""},
	}
	for _, c := range cases {
		e, err := parseStandaloneExpr(c.src)
		if err != nil {
			t.Fatalf("parse %q: %v", c.src, err)
		}
		p, ok := oddParityToLaurent(e, "u")
		if ok != c.ok {
			t.Fatalf("%q: ok=%v, want %v", c.src, ok, c.ok)
		}
		if !ok {
			continue
		}
		if d := oddParityMinDegree(p, "u"); d != c.minDeg {
			t.Fatalf("%q: min degree %d, want %d", c.src, d, c.minDeg)
		}
		if c.polyStr != "" {
			if got := formatExpr(oddParityPolyToAST(p, "u")); got != c.polyStr {
				t.Fatalf("%q: polynomial %q, want %q", c.src, got, c.polyStr)
			}
		}
	}
}
