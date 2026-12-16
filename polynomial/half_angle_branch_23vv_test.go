package polynomial

import (
	"fmt"
	"math"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// Ferratica-23vv: branch correctness of the half-angle half-integer trig power route
// (tryIntegrateHalfAngleSinCosHalfIntegerPower, method "half-angle-half-integer-trig-power").
//
// THEOREM UNDER TEST (full derivation beside the allowlist entry in preexact_acceptance.go and
// in the route's doc comment). With base = 2*h^2 (h = cos(u/2) for 1+cos u, sin(u/2) for 1-cos u,
// sin(pi/4+u/2) for 1+sin u, sin(pi/4-u/2) for 1-sin u) and eps := sqrt(base)/(sqrt(2)*h), the
// principal root gives eps^2 = 1, so eps is a locally constant +-1, and for odd n
// base^(n/2) = sqrt(base)^n = 2^(n/2)*eps*h^n. The antiderivative that is correct on every region is
// eps*G with G the eps = +1 antiderivative of 2^(n/2)*h^n. The route used to ship G whenever G
// happened to differentiate correctly on the sampled real points, which is wrong (relative error 2)
// wherever h < 0 (Corless-Jeffrey, The Unwinding Number, 1996, p.28 and the sqrt(z^2) test p.32).

type halfAngleCase23vv struct {
	expr string
	fn   string  // "cos" or "sin"
	sign int     // base = 1 + sign*fn(u)
	a, b float64 // u = a*x + b
	n    int     // base^(n/2); n odd
}

// h is the half-angle factor with base = 2*h^2.
func (c halfAngleCase23vv) h(x float64) float64 {
	u := c.a*x + c.b
	switch {
	case c.fn == "cos" && c.sign > 0:
		return math.Cos(u / 2)
	case c.fn == "cos":
		return math.Sin(u / 2)
	case c.sign > 0:
		return math.Sin(math.Pi/4 + u/2)
	default:
		return math.Sin(math.Pi/4 - u/2)
	}
}

// hString spells h in the parser's syntax for the same u as the integrand's.
func (c halfAngleCase23vv) hString(uStr string) string {
	switch {
	case c.fn == "cos" && c.sign > 0:
		return "cos((" + uStr + ")/2)"
	case c.fn == "cos":
		return "sin((" + uStr + ")/2)"
	case c.sign > 0:
		return "sin(pi/4+(" + uStr + ")/2)"
	default:
		return "sin(pi/4-(" + uStr + ")/2)"
	}
}

// zeros returns the zeros of h in [-9, 9] (a sign change of h on a 0.01 grid, refined by bisection).
func (c halfAngleCase23vv) zeros() []float64 {
	var out []float64
	prevX, prev := -9.0, c.h(-9.0)
	for x := -9.0 + 0.01; x <= 9.0; x += 0.01 {
		cur := c.h(x)
		if prev*cur < 0 {
			lo, hi := prevX, x
			for i := 0; i < 60; i++ {
				mid := (lo + hi) / 2
				if c.h(lo)*c.h(mid) <= 0 {
					hi = mid
				} else {
					lo = mid
				}
			}
			out = append(out, (lo+hi)/2)
		}
		prevX, prev = x, cur
	}
	return out
}

// straddlePoints are real points on BOTH sides of every zero of h: where eps flips sign.
func (c halfAngleCase23vv) straddlePoints() []complex128 {
	var pts []complex128
	for _, z := range c.zeros() {
		for _, d := range []float64{-0.9, -0.3, 0.3, 0.9} {
			pts = append(pts, complex(z+d, 0))
		}
	}
	return pts
}

// halfAngleFamily23vv is the odd-power family the route recognises, with u = a*x + b.
func halfAngleFamily23vv() []halfAngleCase23vv {
	return []halfAngleCase23vv{
		{"sqrt(1+cos(x))", "cos", 1, 1, 0, 1},
		{"sqrt(1-cos(x))", "cos", -1, 1, 0, 1},
		{"sqrt(1+sin(x))", "sin", 1, 1, 0, 1},
		{"sqrt(1-sin(x))", "sin", -1, 1, 0, 1},
		{"sqrt(1+cos(2*x+1))", "cos", 1, 2, 1, 1},
		{"sqrt(1-cos(3*x+1/3))", "cos", -1, 3, 1.0 / 3, 1},
		{"sqrt(1+sin(2*x+1))", "sin", 1, 2, 1, 1},
		{"sqrt(1-sin(x/3+1/2))", "sin", -1, 1.0 / 3, 0.5, 1},
		{"(1+cos(x))^(3/2)", "cos", 1, 1, 0, 3},
		{"(1-cos(x))^(3/2)", "cos", -1, 1, 0, 3},
		{"(1+cos(x))^(5/2)", "cos", 1, 1, 0, 5},
		{"(1+cos(x))^(7/2)", "cos", 1, 1, 0, 7},
		{"(1-sin(2/3*x))^(5/2)", "sin", -1, 2.0 / 3, 0, 5},
		{"(1+sin(3*x))^(3/2)", "sin", 1, 3, 0, 3},
		{"(1-cos(5/2*x))^(3/2)", "cos", -1, 2.5, 0, 3},
	}
}

func halfAngleRoute23vv(t *testing.T, expr string) (string, bool) {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse %q failed: %v", expr, errs)
	}
	return tryIntegrateHalfAngleSinCosHalfIntegerPower(parsed, "x")
}

// uStringOf extracts the text of u from the integrand (the argument of the single sin/cos call).
func uStringOf23vv(t *testing.T, expr string) string {
	t.Helper()
	i := strings.Index(expr, "cos(")
	if j := strings.Index(expr, "sin("); i < 0 || (j >= 0 && j < i) {
		i = j
	}
	if i < 0 {
		t.Fatalf("no sin/cos call in %q", expr)
	}
	start := i + 4
	depth := 1
	for k := start; k < len(expr); k++ {
		switch expr[k] {
		case '(':
			depth++
		case ')':
			depth--
			if depth == 0 {
				return expr[start:k]
			}
		}
	}
	t.Fatalf("unbalanced call in %q", expr)
	return ""
}

// Every answer of the route differentiates back to the integrand on the principal branch at the
// radicalTransportSamples (both half-planes, both signs of x) AND at real points on both sides of
// every zero of h, where the sign eps of the half-angle factor flips.
func TestHalfAngleBranch23vv_RouteAnswersAreBranchCorrect(t *testing.T) {
	for _, c := range halfAngleFamily23vv() {
		c := c
		t.Run(c.expr, func(t *testing.T) {
			got, ok := halfAngleRoute23vv(t, c.expr)
			if !ok {
				t.Fatalf("the route declined %q", c.expr)
			}
			if !strings.Contains(got, "sqrt(") {
				t.Errorf("%q: the answer %q does not carry the integrand's own radical", c.expr, got)
			}
			if good, why := pin23vvAnswerChecks(c.expr, got, "x"); !good {
				t.Fatalf("%q: answer %q fails at radicalTransportSamples: %s", c.expr, got, why)
			}
			pts := c.straddlePoints()
			if len(pts) < 4 { // at least one zero of h, with points on both sides of it
				t.Fatalf("%q: found only %d straddle points (zeros of h: %v)", c.expr, len(pts), c.zeros())
			}
			v, err := verifyByComplexADAt(got, c.expr, "x", nil, pts)
			if err != nil {
				t.Fatalf("%q: %v", c.expr, err)
			}
			if v.checked != len(pts) {
				t.Fatalf("%q: only %d of %d real straddle points evaluated (%v)", c.expr, v.checked, len(pts), v.excluded)
			}
			if v.worst > 1e-6 {
				t.Fatalf("%q: answer %q has worst relative error %.3g across zeros of h", c.expr, got, v.worst)
			}
			if refuted, why := preExactIndependentRefutation(c.expr, got, "x", nil); refuted {
				t.Fatalf("%q: the independent refuter rejects %q: %s", c.expr, got, why)
			}
		})
	}
}

// The OLD eps = +1 answer G is refuted, so the pin cannot pass by accident. G is rebuilt from the
// route's own answer F = eps*G as G = F*sqrt(base)/(sqrt(2)*h) (= sqrt(2)*P, eps^2 = 1), and the
// three strings the route actually shipped before 23vv are pinned verbatim as well.
func TestHalfAngleBranch23vv_OldEpsilonPlusOneAnswerIsRefuted(t *testing.T) {
	for _, c := range halfAngleFamily23vv() {
		c := c
		t.Run(c.expr, func(t *testing.T) {
			got, ok := halfAngleRoute23vv(t, c.expr)
			if !ok {
				t.Fatalf("the route declined %q", c.expr)
			}
			u := uStringOf23vv(t, c.expr)
			baseStr := c.expr
			if strings.HasPrefix(baseStr, "sqrt(") {
				baseStr = strings.TrimSuffix(strings.TrimPrefix(baseStr, "sqrt("), ")")
			} else {
				baseStr = baseStr[:strings.Index(baseStr, ")^")+1]
			}
			old := "(" + got + ")*sqrt(" + baseStr + ")/(sqrt(2)*" + c.hString(u) + ")"
			if good, _ := pin23vvAnswerChecks(c.expr, old, "x"); good {
				t.Errorf("%q: the eps = +1 answer %q passes the complex AD check; the pin has no teeth", c.expr, old)
			}
			if refuted, _ := preExactIndependentRefutation(c.expr, old, "x", nil); !refuted {
				t.Errorf("%q: the independent refuter does not reject the eps = +1 answer %q", c.expr, old)
			}
			// Real points on both sides of a zero of h: the eps = +1 answer is right on one side and
			// off by exactly 2 (relative) on the other.
			v, err := verifyByComplexADAt(old, c.expr, "x", nil, c.straddlePoints())
			if err != nil {
				t.Fatalf("%q: %v", c.expr, err)
			}
			if v.checked == 0 || v.worst < 1.9 || v.worst > 2.1 {
				t.Errorf("%q: the eps = +1 answer should be off by a relative 2 across a zero of h, got worst %.3g over %d points",
					c.expr, v.worst, v.checked)
			}
		})
	}

	// The strings shipped on the base tree (taken from the failing run recorded in the bead).
	shipped := []struct{ expr, answer string }{
		{"sqrt(1+cos(x))", "2*sqrt(2)*sin(x/2)"},
		{"(1+cos(x))^(5/2)", "sqrt(2)*(8*sin(x/2) - (16/3)*sin(x/2)^3 + (8/5)*sin(x/2)^5)"},
		{"(1-sin(2/3*x))^(5/2)", "sqrt(2)*(12*cos(pi/4 - ((2/3)*x)/2) - 8*cos(pi/4 - ((2/3)*x)/2)^3 + (12/5)*cos(pi/4 - ((2/3)*x)/2)^5)"},
	}
	for _, s := range shipped {
		s := s
		t.Run("base-tree "+s.expr, func(t *testing.T) {
			if refuted, why := preExactIndependentRefutation(s.expr, s.answer, "x", nil); !refuted {
				t.Fatalf("the base-tree answer %q for %q is not refuted", s.answer, s.expr)
			} else {
				t.Logf("refuted: %s", why)
			}
		})
	}
}

// A scale in the radicand (2 + 2*cos x = 2*(1 + cos x)) is not recognised: the route declines, it
// never ships a half-recognised form. Documents the recogniser's hypothesis (radicand literally 1 +- sin/cos).
func TestHalfAngleBranch23vv_ScaledRadicandDeclines(t *testing.T) {
	for _, expr := range []string{"(2+2*cos(x))^(3/2)", "sqrt(2+2*cos(x))", "(3-3*sin(x))^(3/2)"} {
		if got, ok := halfAngleRoute23vv(t, expr); ok {
			t.Errorf("%q: expected the route to decline a scaled radicand, got %q", expr, got)
		}
	}
	// Even n has no radical and is not this route's.
	for _, expr := range []string{"(1+cos(x))^2", "(1-sin(x))^(4/2)"} {
		if got, ok := halfAngleRoute23vv(t, expr); ok {
			t.Errorf("%q: expected the route to decline an even power, got %q", expr, got)
		}
	}
}

// Negative odd exponents carry the same factor (the m = -n branch): 1/sqrt(base), base^(-3/2).
func TestHalfAngleBranch23vv_NegativeOddExponentsKeepTheBranchFactor(t *testing.T) {
	cases := []halfAngleCase23vv{
		{"1/sqrt(1+cos(x))", "cos", 1, 1, 0, -1},
		{"1/sqrt(1-cos(2*x))", "cos", -1, 2, 0, -1},
		{"(1+sin(x))^(-3/2)", "sin", 1, 1, 0, -3},
		{"1/(1-cos(x))^(3/2)", "cos", -1, 1, 0, -3},
	}
	for _, c := range cases {
		c := c
		t.Run(c.expr, func(t *testing.T) {
			got, ok := halfAngleRoute23vv(t, c.expr)
			if !ok {
				t.Skipf("the route declines %q (not handled is allowed)", c.expr)
			}
			if good, why := pin23vvAnswerChecks(c.expr, got, "x"); !good {
				t.Fatalf("%q: answer %q fails at radicalTransportSamples: %s", c.expr, got, why)
			}
			pts := c.straddlePoints()
			v, err := verifyByComplexADAt(got, c.expr, "x", nil, pts)
			if err != nil {
				t.Fatalf("%q: %v", c.expr, err)
			}
			if v.checked == 0 || v.worst > 1e-6 {
				t.Fatalf("%q: answer %q has worst relative error %.3g over %d straddle points (%v)", c.expr, got, v.worst, v.checked, v.excluded)
			}
		})
	}
}

// End to end through the acceptance gate: the route's answer is ACCEPTED (an allowlisted theorem
// certificate or a genuine verification), shipped as a Success by the route itself, and checks
// out on the principal branch. Before the fix the refuter declined the eps = +1 form and the
// integrand fell into the exact core ((1+cos x)^(5/2) timed out; (1-sin(2/3 x))^(5/2) hit a core
// HermiteReduce error, Ferratica-zd7a7).
func TestHalfAngleBranch23vv_ShipsThroughTheAcceptanceGate(t *testing.T) {
	if !soundPreExactTheorems["half-angle-half-integer-trig-power"] {
		t.Fatalf("the route must be on the reviewed allowlist (its review is beside the entry)")
	}
	for _, expr := range []string{
		"sqrt(1+cos(x))", "sqrt(1-sin(x))", "(1+cos(x))^(3/2)", "(1-cos(x))^(3/2)",
		"(1+cos(x))^(5/2)", "(1-sin(2/3*x))^(5/2)", "(1+sin(3*x))^(3/2)",
	} {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			type res struct {
				o         *IntegrationOutcome
				err       error
				decisions []decision23vv
			}
			ch := make(chan res, 1)
			go func() {
				var r res
				r.decisions = observe23vv(func() { r.o, r.err = integrate23vv(expr, nil) })
				ch <- r
			}()
			var r res
			select {
			case r = <-ch:
			case <-time.After(parallelLoadTimeout(60 * time.Second)):
				t.Fatalf("%s: timed out", expr)
			}
			if r.err != nil || r.o == nil {
				t.Fatalf("%s: err %v", expr, r.err)
			}
			if r.o.Status != IntegrationStatusSuccess || r.o.Certificate == nil ||
				r.o.Certificate.Method != "half-angle-half-integer-trig-power" {
				t.Fatalf("%s: expected a Success from the half-angle route, got status %v (%s): %q",
					expr, r.o.Status, engineOf23vv(r.o), r.o.Formatted)
			}
			if v := r.o.Certificate.Verification; v == nil || !v.Valid || v.IsSkipped() || strings.Contains(v.Details, "refuted:") {
				t.Errorf("%s: the shipped record is not a clean certificate: %+v", expr, v)
			}
			accepted := false
			for _, d := range r.decisions {
				if d.method == "half-angle-half-integer-trig-power" && d.d.Accepted {
					accepted = true
				}
				if d.method == "half-angle-half-integer-trig-power" && d.d.Refuted {
					t.Errorf("%s: the refuter rejected the route's answer %q: %s", expr, d.formatted, d.d.RefuterDetail)
				}
			}
			if !accepted {
				t.Errorf("%s: no accepted half-angle decision recorded: %v", expr, fmt.Sprint(r.decisions))
			}
			if good, why := pin23vvAnswerChecks(expr, r.o.Formatted, "x"); !good {
				t.Fatalf("%s: shipped %q does not check out: %s", expr, r.o.Formatted, why)
			}
		})
	}
}
