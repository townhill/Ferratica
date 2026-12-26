package polynomial

import (
	"math"
	"testing"
)

// Ferratica-n07sz. An integrand that is identically 0 evaluates to rounding noise where large
// terms cancel, and |0 - noise|/|noise| is 1 at every precision. The refuter withheld the correct
// answer 0 for it.

// cancelledIntegrands are identically 0.
var cancelledIntegrands = []string{
	"(exp(3*x)*exp(2*x) - exp(5*x))/x",
	"exp(2*x)*(exp(x)+exp(-x))/(2*x) - (exp(3*x)+exp(x))/(2*x)",
	"exp(2*x)*cosh(x)/x - (exp(3*x)+exp(x))/(2*x)",
	"(exp(x)^4*x - x*exp(4*x))/(x^2+1)",
	"cosh(5*x)^2 - sinh(5*x)^2 - 1", // its float64 value is 1 where cosh(5*x)^2 = sinh(5*x)^2 in float64
	"(exp(x)+1)^12 - (exp(2*x)+2*exp(x)+1)^6",
	"exp(6*x)*((x^2+1)^(1/3)*(x^2+1)^(2/3) - x^2 - 1)",
}

// piIntegrands are identically 0 too. The float64 value of pi is off by 1.2e-16, so their float64 value is
// in the range the refuter examines at every sample, on every platform.
var piIntegrands = []string{"10^12*x*sin(pi)", "10^15*x*cos(pi/2)", "10^13*exp(x)*sin(2*pi)"}

// Which of the refuter's samples show the rounding noise of a cancelledIntegrand in float64 depends on the
// platform (its exp, and fused multiply-adds), down to none at all. passesFloatScreen reports whether one
// does, so that the refuter reaches its 256-bit comparison.
func passesFloatScreen(t *testing.T, integrand, answer string) bool {
	t.Helper()
	for _, x := range radicalTransportSamples {
		if rel, ok := preExactFloatRel(mustParse(t, answer), mustParse(t, integrand), "x", nil, x); ok && rel > preExactRefuterFloatTol {
			return true
		}
	}
	return false
}

// disagreements calls f with every sample where the answer disagrees with the integrand at 256 bits. These
// comparisons are the same on every platform.
func disagreements(t *testing.T, integrand, answer string, f func(x complex128, s preExactBigSample)) {
	t.Helper()
	seen := 0
	for _, x := range radicalTransportSamples {
		s, ok := preExactBigCompare(mustParse(t, answer), mustParse(t, integrand), "x", nil, x)
		if !ok {
			continue
		}
		if rel, ok := s.rel(); ok && rel > preExactRefuterBigTol {
			seen++
			f(x, s)
		}
	}
	if seen == 0 {
		t.Errorf("%s with the answer %s: no sample disagrees, so the row tests nothing", integrand, answer)
	}
}

func TestDisagreementOfACancelledIntegrandIsNoise(t *testing.T) {
	roots := []string{ // the noise grows more slowly than the perturbation, or faster
		"10^10*sqrt(cosh(5*x)^2 - sinh(5*x)^2 - 1)",
		"10^10*(exp(3*x)*exp(2*x) - exp(5*x))^(1/3)",
		"10^30*(exp(3*x)*exp(2*x) - exp(5*x))^2",
	}
	for _, expr := range append(append(roots, cancelledIntegrands...), piIntegrands...) {
		disagreements(t, expr, "0", func(x complex128, s preExactBigSample) {
			if !s.isRoundingNoise() {
				t.Errorf("%s at %v: the noise is taken for a disagreement", expr, x)
			}
		})
	}
}

func TestVisibleDisagreementIsNoNoise(t *testing.T) {
	const zero = "(exp(3*x)*exp(2*x) - exp(5*x))/x"
	rows := []struct{ integrand, answer string }{
		{"exp(5*x)", "0"},
		{"sqrt(x^2+1)*log(x)", "0"},
		{"x^(1/3)*sin(x)/(1/3+2/3)", "0"},
		{zero + " + 1/x^2", "0"},
		{zero + " + x/10^30", "0"},
		{zero + " + x/10^55", "0"},
		// The answer divides by 0 written as a difference (it is undefined everywhere), or its logarithm lies on
		// the cut and changes sheet. A perturbation moves these by their own size, however small it is.
		{"1/(x+20)", "log(x+20) + x/(cosh(x)^2 - sinh(x)^2 - 1)"},
		{"1/(x+20)", "log(x+20) + x/(sqrt(x^2+2)^2 - x^2 - 2)"},
		{"1/(x+20)", "log(x+20) + x^2/(exp(2*x)*exp(3*x) - exp(5*x))"},
		{"1/(x+20)", "log(x+20) + x*log(-sin(x)^2 - cos(x)^2)"},
		{"1/(x+20)", "log(x+20) + x*sqrt(-sin(x)^2 - cos(x)^2)"},
		// A steep function of the noise: a pass larger than the rounding errors moves it by a factor exp(2^12).
		{"x*exp(10^120*(exp(2)*exp(3) - exp(5))^2)", "2"},
		{"x*cosh(10^60*(cosh(x)^2 - sinh(x)^2 - 1))", "2"},
	}
	for _, expr := range cancelledIntegrands {
		for _, answer := range []string{"x", "exp(x)", "log(x)", "x/10^20", "exp(x)/10^10"} {
			rows = append(rows, struct{ integrand, answer string }{expr, answer})
		}
	}
	for _, row := range rows {
		disagreements(t, row.integrand, row.answer, func(x complex128, s preExactBigSample) {
			if s.isRoundingNoise() {
				t.Errorf("%s with the answer %s at %v: the disagreement is taken for noise", row.integrand, row.answer, x)
			}
		})
	}
}

func TestRefuterAcceptsZeroForACancelledIntegrand(t *testing.T) {
	for _, expr := range append(append([]string{}, cancelledIntegrands...), piIntegrands...) {
		for _, answer := range []string{"0", "3", "exp(2*x)*exp(3*x) - exp(5*x)"} {
			if refuted, detail := preExactIndependentRefutation(expr, answer, "x", nil); refuted {
				t.Errorf("%s: the correct answer %s was refuted: %s", expr, answer, detail)
			}
		}
	}
	for _, expr := range piIntegrands {
		if !passesFloatScreen(t, expr, "0") {
			t.Errorf("%s: no sample passes the float64 screen, so the row tests nothing", expr)
		}
	}
}

func TestRefuterStillRefutesUnderCancellation(t *testing.T) {
	for _, expr := range append(append([]string{}, cancelledIntegrands...), piIntegrands...) {
		for _, answer := range []string{"x", "exp(x)", "log(x)", "x/10^20", "exp(x)/10^10", "exp(2*x)*exp(3*x) - (1 + 1/10^6)*exp(5*x)"} {
			if !passesFloatScreen(t, expr, answer) {
				continue // nothing to examine on this platform; piIntegrands always pass, see above
			}
			if refuted, _ := preExactIndependentRefutation(expr, answer, "x", nil); !refuted {
				t.Errorf("%s: the wrong answer %s was not refuted", expr, answer)
			}
		}
	}
	// The noise cancels and something is left: 0 is wrong, the integral of the rest is right.
	for _, row := range []struct{ rest, integral string }{
		{"1/x^2", "-1/x"},
		{"x/10^30", "x^2/(2*10^30)"},
		{"x/10^55", "x^2/(2*10^55)"},
	} {
		expr := "10^12*x*sin(pi) + " + row.rest
		if refuted, _ := preExactIndependentRefutation(expr, "0", "x", nil); !refuted {
			t.Errorf("%s: the wrong answer 0 was not refuted", expr)
		}
		if refuted, detail := preExactIndependentRefutation(expr, row.integral, "x", nil); refuted {
			t.Errorf("%s: the correct answer %s was refuted: %s", expr, row.integral, detail)
		}
	}
}

// The weights of a rounding pass must not cancel each other in a sum of a few of them: a cancelled integrand
// would hold still and its noise would pass for a disagreement.
func TestRoundWeightsDoNotCancel(t *testing.T) {
	const n = 400
	for k := 0; k < n; k++ {
		if w := rsRoundWeight(k); math.Abs(w) >= 1 || w == 0 {
			t.Fatalf("weight %d is %g", k, w)
		}
		for step := 1; k+3*step < n; step++ {
			a, b, c, d := rsRoundWeight(k), rsRoundWeight(k+step), rsRoundWeight(k+2*step), rsRoundWeight(k+3*step)
			if math.Abs(a-2*b+c) < 1e-7 || math.Abs(a-b-c+d) < 1e-7 {
				t.Errorf("the weights %d, %d, ... cancel", k, k+step)
			}
		}
	}
	const noisy = "(10^9+tanh(x)+asin(x/3))^2 - (10^9)^2 - 2*(tanh(x)+asin(x/3))*10^9 - (tanh(x)+asin(x/3))^2"
	disagreements(t, noisy, "0", func(x complex128, s preExactBigSample) {
		if !s.isRoundingNoise() {
			t.Errorf("%s at %v: the noise is taken for a disagreement", noisy, x)
		}
	})
}

// A rounding pass moves the value and the derivative of every rounded node, by no more than the jitter and
// its propagation, and two equal terms by different amounts.
func TestRoundingPassPerturbsEveryRoundedNode(t *testing.T) {
	const size = rsRoundWideExp
	eval := func(expr string, jitterExp int) rsBigDual {
		env, _ := newRsBigEnv(nil)
		env.extended, env.roundJitterExp = true, jitterExp
		x, _ := rsBigFromComplex(complex(0.35, 0.1))
		env.syms["x"] = rsBigDual{x, rsBigOne()}
		out, ok := env.evalTop(mustParse(t, expr))
		if !ok {
			t.Fatalf("%s: no value", expr)
		}
		return out
	}
	moved := func(plain, jittered rsBigComplex) int {
		return rsBigAbs(rsBigSub(jittered, plain)).MantExp(nil)
	}
	for _, expr := range []string{"x*x", "x/(1+x)", "x^2", "x^(1/3)", "sin(x)", "exp(x)", "erf(x)", "x^x"} {
		plain, jittered := eval(expr, 0), eval(expr, size)
		for name, bits := range map[string]int{"value": moved(plain.v, jittered.v), "derivative": moved(plain.d, jittered.d)} {
			if bits < size-12 || bits > size+6 {
				t.Errorf("%s: the pass moved the %s by 2^%d, want about 2^%d", expr, name, bits, size)
			}
		}
	}
	for _, expr := range []string{"pi", "e", "x*x - x*x", "sin(x) - sin(x)"} {
		if bits := moved(eval(expr, 0).v, eval(expr, size).v); bits < size-12 || bits > size+6 {
			t.Errorf("%s: the pass moved the value by 2^%d, want about 2^%d", expr, bits, size)
		}
	}
	for _, expr := range []string{"x", "-x", "7"} {
		if !rsBigSub(eval(expr, size).v, eval(expr, 0).v).isZero() {
			t.Errorf("%s: the pass moved a value that is not rounded", expr)
		}
	}
}

func TestZeroIntegrandWithCancellationIsAnswered(t *testing.T) {
	for _, expr := range cancelledIntegrands {
		out, err := IntegrateExpr(expr, "x", nil)
		if err != nil {
			t.Errorf("%s: %v", expr, err)
			continue
		}
		if out.Formatted != "0" || out.Certificate == nil || !out.Certificate.Verified {
			t.Errorf("%s: got %q, status %s, certificate %+v, want a verified 0", expr, out.Formatted, out.Status, out.Certificate)
		}
	}
}

// The veto re-examines a bounded number of samples. The ones that show rounding noise must not use the
// bound up before a sample that shows the disagreement. Here the noise, about 10^14*|x|^8*2^-240 at most,
// hides the wrong derivative 10^-59 at the first samples, where |x| >= 1.7, and not where |x| < 1.
func TestVetoLooksPastNoisySamples(t *testing.T) {
	const integrand, wrong = "10^14*x^8*sin(pi)", "x/10^59"
	noisy, first := 0, true
	disagreements(t, integrand, wrong, func(x complex128, s preExactBigSample) {
		if first = first && s.isRoundingNoise(); first {
			noisy++
		}
	})
	if noisy < preExactVetoLimits.bigSamples || noisy >= 2*preExactVetoLimits.bigSamples {
		t.Fatalf("%d noisy samples come first, want at least %d and fewer than twice as many", noisy, preExactVetoLimits.bigSamples)
	}
	if refuted, _ := preExactIndependentRefutationLimits(integrand, wrong, "x", nil, preExactVetoLimits); !refuted {
		t.Errorf("%s: the veto did not refute the wrong answer %s", integrand, wrong)
	}
	if refuted, detail := preExactIndependentRefutationLimits(integrand, "0", "x", nil, preExactVetoLimits); refuted {
		t.Errorf("%s: the veto refuted the correct answer 0: %s", integrand, detail)
	}
}
