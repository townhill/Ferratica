package polynomial

import (
	"math"
	"math/cmplx"
	"testing"

	"ferratica/parser"
)

// The 256-bit extended evaluator reads the logarithmic integral (follow-up to Ferratica-vw8l4).
// Before it did, the final-answer veto could not refute any answer containing li: the float64 screen
// (cdEval) evaluates li, but the 256-bit confirmation declined, so every li answer was "inconclusive".
// RUBI batch 09 shipped R(x)*li(u) with R zero modulo y^2 = 1 - c^2*x^2, an answer whose derivative is 0.
//
// li(z) = Ei(Log z) (NIST 6.2.8, continued with the principal Log as cdLogIntegralOf does), li'(z) = 1/Log z.

// liBigEval evaluates src at x in the 256-bit environment, extended or plain.
func liBigEval(t *testing.T, src string, x complex128, extended bool) (rsBigDual, bool) {
	t.Helper()
	e, errs := parser.Parse(src)
	if len(errs) > 0 || e == nil {
		t.Fatalf("parse %q: %v", src, errs)
	}
	env, ok := newRsBigEnv(nil)
	if !ok {
		t.Fatal("newRsBigEnv")
	}
	xb, _ := rsBigFromComplex(x)
	env.syms["x"] = rsBigDual{xb, rsBigOne()}
	env.extended = extended
	return env.evalTop(e)
}

func TestBigEvaluatorLogIntegralVw8l4(t *testing.T) {
	points := []complex128{2, 10, 0.5 + 0.3i, -1.5 + 0.2i, -1.5 - 0.2i, 3 - 2i, 0.2 - 0.7i, 1e3 + 5i}
	for _, x := range points {
		if _, ok := liBigEval(t, "li(x)", x, false); ok {
			t.Fatalf("the plain evaluator admitted li at %v", x)
		}
		got, ok := liBigEval(t, "li(x)", x, true)
		if !ok {
			t.Fatalf("li(%v) declined", x)
		}
		// The value is cdEval's (the float64 screen's), so both evaluators read the same branch.
		want, err := cdLogIntegralOf(cdual{x, 1})
		if err != nil {
			t.Fatalf("cdLogIntegralOf(%v): %v", x, err)
		}
		gv, _ := got.v.c128()
		if d := cmplx.Abs(gv - want.v); d > 1e-13*math.Max(1, cmplx.Abs(want.v)) {
			t.Errorf("li(%v) = %v, cdEval has %v", x, gv, want.v)
		}
		// The derivative is 1/Log x exactly, at 256 bits.
		inv, ok := liBigEval(t, "1/log(x)", x, true)
		if !ok {
			t.Fatalf("1/log(%v) declined", x)
		}
		if d, scale := mdz9kDist(got.d, inv.v), mdz9kMag(inv.v); d > 1e-70*math.Max(1, scale) {
			t.Errorf("d/dx li(x) at %v is %v away from 1/log(x)", x, d)
		}
	}
	// li(2) = 1.04516378011749278484... (its zero is Soldner's constant 1.4513692346...).
	got, _ := liBigEval(t, "li(x)", 2, true)
	if v, _ := got.v.c128(); math.Abs(real(v)-1.0451637801174927848) > 1e-14 || imag(v) != 0 {
		t.Errorf("li(2) = %v", v)
	}
	// li has a logarithmic singularity at 1 and is undefined at 0: declines, never a value.
	for _, x := range []complex128{1, 0} {
		if _, ok := liBigEval(t, "li(x)", x, true); ok {
			t.Errorf("li(%v) must decline", x)
		}
	}
}

// liVw8l4WrongAnswer is the answer RUBI batch 09 shipped (before PR #421) for
// 1/((1-c^2*x^2)*(a+b*log(sqrt(1-c*x)/sqrt(1+c*x)))^2): R(x)*li(u), R zero modulo y^2 = 1 - c^2*x^2.
const liVw8l4WrongAnswer = "((-2)*((-(x^2))*c^2 + 1)^(3/2)*x^4*log(((-x)*c + 1)/sqrt((-(x^2))*c^2 + 1))*c^4 + ((-3)*((-(x^2))*c^2 + 1)^(5/2) + 2*((-(x^2))*c^2 + 1)^(3/2))*x^2*log(((-x)*c + 1)/sqrt((-(x^2))*c^2 + 1))*c^2 + (((-(x^2))*c^2 + 1)^(5/2) - ((-(x^2))*c^2 + 1)^(7/2))*log(((-x)*c + 1)/sqrt((-(x^2))*c^2 + 1)))/((x^8*c^9 - x^7*c^8 + (3*((-(x^2))*c^2 + 1) - 2)*x^6*c^7 + 2*x^5*c^6 + (3*((-(x^2))*c^2 + 1)^2 - 6*((-(x^2))*c^2 + 1) + 1)*x^4*c^5 + (3*((-(x^2))*c^2 + 1)^2 - 1)*x^3*c^4 + (((-(x^2))*c^2 + 1)^3 - 3*((-(x^2))*c^2 + 1)^2 + 3*((-(x^2))*c^2 + 1))*x^2*c^3 + (2*((-(x^2))*c^2 + 1)^3 - 3*((-(x^2))*c^2 + 1)^2)*x*c^2 + ((-(x^2))*c^2 + 1)^3*c)*b*a + (x^8*log(((-x)*c + 1)/sqrt((-(x^2))*c^2 + 1))*c^9 - x^7*log(((-x)*c + 1)/sqrt((-(x^2))*c^2 + 1))*c^8 + (3*((-(x^2))*c^2 + 1) - 2)*x^6*log(((-x)*c + 1)/sqrt((-(x^2))*c^2 + 1))*c^7 + 2*x^5*log(((-x)*c + 1)/sqrt((-(x^2))*c^2 + 1))*c^6 + (3*((-(x^2))*c^2 + 1)^2 - 6*((-(x^2))*c^2 + 1) + 1)*x^4*log(((-x)*c + 1)/sqrt((-(x^2))*c^2 + 1))*c^5 + (3*((-(x^2))*c^2 + 1)^2 - 1)*x^3*log(((-x)*c + 1)/sqrt((-(x^2))*c^2 + 1))*c^4 + (((-(x^2))*c^2 + 1)^3 - 3*((-(x^2))*c^2 + 1)^2 + 3*((-(x^2))*c^2 + 1))*x^2*log(((-x)*c + 1)/sqrt((-(x^2))*c^2 + 1))*c^3 + (2*((-(x^2))*c^2 + 1)^3 - 3*((-(x^2))*c^2 + 1)^2)*x*log(((-x)*c + 1)/sqrt((-(x^2))*c^2 + 1))*c^2 + ((-(x^2))*c^2 + 1)^3*log(((-x)*c + 1)/sqrt((-(x^2))*c^2 + 1))*c)*b^2)*li((1 - c*x)/sqrt((1 - c*x)*(1 + c*x)))"

func TestVetoRefutesWrongLogIntegralAnswersVw8l4(t *testing.T) {
	const batch09 = "1/((1-c^2*x^2)*(a+b*log(sqrt(1-c*x)/sqrt(1+c*x)))^2)"
	const u = "(1 - c*x)/sqrt((1 - c*x)*(1 + c*x))"
	cases := []struct {
		expr, answer string
		params       []string
		wrong        bool
	}{
		// The shipped answer, and the same family: li(u) times a coefficient that is zero in the field.
		{batch09, liVw8l4WrongAnswer, []string{"a", "b", "c"}, true},
		{batch09, "0*li(" + u + ")", []string{"a", "b", "c"}, true},
		{batch09, "(sqrt(1-c^2*x^2)^2 - (1-c^2*x^2))*li(" + u + ")", []string{"a", "b", "c"}, true},
		{"1/((1-c^2*x^2)*(a+b*log(sqrt(1-c*x)/sqrt(1+c*x)))^3)", "(sqrt(1-c^2*x^2)^2 - (1-c^2*x^2))*x*li(" + u + ")", []string{"a", "b", "c"}, true},
		// Wrong li answers whose derivative is nonzero: a missing chain factor, a wrong argument, and one
		// where the li VALUE enters the derivative (a non-constant coefficient).
		{"1/log(a*x+b)", "li(a*x+b)", []string{"a", "b"}, true},
		{"1/log(x)", "li(x^2)", nil, true},
		{"li(x) + x/log(x)", "(x+1)*li(x)", nil, true},
		// By parts with the wrong power of c: d/dx Ei(2*log(c*x)) = c^2*x/log(c*x), so the right term is /c.
		{"li(c*x)", "x*li(c*x) - Ei(2*log(c*x))/c^2", []string{"c"}, true},
		// Right answers stay, including ones whose derivative reads the li VALUE (x*li(x)).
		{"1/log(x)", "li(x)", nil, false},
		{"1/log(x)", "li(x)+1", nil, false},
		{"1/log(a*x+b)", "li(a*x+b)/a", []string{"a", "b"}, false},
		{"2*x/log(x^2)", "li(x^2)", nil, false},
		{"li(x) + x/log(x)", "x*li(x)", nil, false},
		{"li(c*x)", "x*li(c*x) - Ei(2*log(c*x))/c", []string{"c"}, false},
	}
	for _, c := range cases {
		refuted, detail := preExactIndependentRefutationLimits(c.expr, c.answer, "x", c.params, preExactVetoLimits)
		if refuted != c.wrong {
			t.Errorf("%s: answer %.80q refuted=%v (want %v) %s", c.expr, c.answer, refuted, c.wrong, detail)
		}
		// The same verdict through the final-answer veto itself.
		outcome := &IntegrationOutcome{Expr: c.expr, Variable: "x", Status: IntegrationStatusSuccess, Formatted: c.answer,
			Certificate: &IntegrationCertificate{Engine: "special-functions", Method: "li"}}
		got := vetoRefutedFinalOutcome(c.expr, "x", &IntegrateOptions{Params: c.params}, outcome)
		if withheld := got.Status != IntegrationStatusSuccess; withheld != c.wrong {
			t.Errorf("%s: answer %.80q withheld=%v (want %v)", c.expr, c.answer, withheld, c.wrong)
		}
	}
}
