package polynomial

// Ferratica-2j83o, second part: the 256-bit evaluator that confirms a refutation declined Gamma, lnGamma,
// digamma, polygamma, factorial, zeta(s, z), E_s(z), Li_s(z) of an order other than 1, 2, ..., Kummer's M(a, b, z), 2F1,
// AppellF1 and the gammainc spelling of the upper incomplete gamma function, so the final check could not reject a wrong answer containing one of them.

import (
	"math"
	"math/big"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

func parse2j83o(t *testing.T, text string) ast.Expr {
	t.Helper()
	e, errs := parser.Parse(text)
	if len(errs) > 0 || e == nil {
		t.Fatalf("parse %q: %v", text, errs)
	}
	return e
}

// extendedDual2j83o is the value and the derivative of text at x = z in the refuter's 256-bit environment.
func extendedDual2j83o(t *testing.T, text string, z rsBigComplex) (rsBigDual, bool) {
	t.Helper()
	env, ok := newRsBigEnv(nil)
	if !ok {
		t.Fatal("no 256-bit environment")
	}
	env.extended = true
	env.syms["x"] = rsBigDual{z, rsBigOne()}
	return env.evalTop(parse2j83o(t, text))
}

// relativeGap2j83o is the binary exponent of |a - b|/|b|.
func relativeGap2j83o(a, b rsBigComplex) int {
	gap := rsBigAbs(rsBigSub(a, b))
	if gap.Sign() == 0 {
		return math.MinInt32
	}
	return gap.MantExp(nil) - rsBigAbs(b).MantExp(nil)
}

// ballKernelCalls2j83o are the functions of this part, every spelling at least once.
var ballKernelCalls2j83o = []string{
	"gamma(x)", "factorial(x)", "lngamma(x)", "loggamma(x)", "digamma(x)", "psi(x)",
	"psi(0, x)", "psi(1, x)", "polygamma(2, x)", "psi(-1, x)",
	"zeta(2, x)", "zeta(5/2, x)", "zeta(-1/2, x)", "zeta(1/3 + i, x)",
	"hyp1f1(1/3, 9/4, x)", "kummerm(1/2 + i, 5/3, x)", "hypergeometric1f1(1/2, 3/2, x)", "hypergeometric1f1(-2, 7/3, x)",
	"hypergeometricpfq([1/3], [9/4], x)", "hypergeometricpfq([1/3, 1/2], [5/4], x)", "hypergeometricpfq([1/2, 1/2], [3/2, 3/2], x)",
	"hypergeometricpfq([1/2, 1/2, 1/3], [3/2, 4/3], x)",
	"hyp2f1(1/3, 1/2, 5/4, x)", "hypergeometric2f1(1/4, 1/2, 5/4, -x^2)",
	"AppellF1(1/3, 1/2, 1/3, 4/3, x, 2*x)", "AppellF1(1/3, 1/2, 1/3, 4/3, -x^2, x)",
	"gammainc(5/2, x)", "GAMMA(5/2, x)",
	"Ei(1, x)", "Ei(2, x)", "Ei(5/2, x)", "Ei(-3/4, x)", "Ei(-1, x)",
	"polylog(5/2, x)", "polylog(-1/3, x)", "polylog(-2, x)", "polylog(0, x)", "polylogarithm(3, x)",
}

// TestBallKernelsAgreeWithFloatEvaluator2j83o: the 256-bit value and derivative of each function agree with cdEval's
// at complex points off every cut, in both half-planes and on both sides of 0. They are the conventions of the
// float64 screen that this evaluator confirms.
func TestBallKernelsAgreeWithFloatEvaluator2j83o(t *testing.T) {
	points := []complex128{complex(0.375, 0.25), complex(-1.75, 0.5), complex(2.25, -0.625), complex(-0.5, -1.25), complex(4.125, 0.375), complex(-6.25, -0.125)}
	for _, text := range ballKernelCalls2j83o {
		call := parse2j83o(t, text)
		for _, z := range points {
			want, err := cdEval(call, "x", map[string]complex128{"x": z, "i": 1i})
			if err != nil {
				t.Fatalf("cdEval %s at %v: %v", text, z, err)
			}
			zb, _ := rsBigFromComplex(z)
			got, ok := extendedDual2j83o(t, text, zb)
			if !ok {
				t.Errorf("256-bit %s at %v declined", text, z)
				continue
			}
			gv, _ := got.v.c128()
			gd, _ := got.d.c128()
			if cmplx.Abs(gv-want.v) > 1e-11*math.Max(1, cmplx.Abs(want.v)) || cmplx.Abs(gd-want.d) > 1e-9*math.Max(1, cmplx.Abs(want.d)) {
				t.Errorf("%s at %v: 256-bit (%v, %v), float64 (%v, %v)", text, z, gv, gd, want.v, want.d)
			}
		}
	}
}

// TestBallKernelDerivatives2j83o: the derivative of each function is the derivative of its value, by a central
// difference taken at 256 bits. With h = 2^-60 its error is about h^2 = 2^-120 and its rounding 2^-196, so an
// agreement to 2^-90 checks the derivative formula without the float64 evaluator.
func TestBallKernelDerivatives2j83o(t *testing.T) {
	step := rsBFloat().SetMantExp(rsBFloat().SetInt64(1), -60)
	calls := append([]string{"psi(-2, x)", "psi(-3, x)", "polygamma(12, x)", "zeta(0, x)", "zeta(-2, x)", "gamma(2*x + 1)^2"}, ballKernelCalls2j83o...)
	for _, text := range calls {
		if strings.EqualFold(text, "GAMMA(5/2, x)") || text == "gammainc(5/2, x)" || text == "hypergeometric1f1(1/2, 3/2, x)" {
			continue // the values are lifted from float64 (evalGammaUpper, evalKummerMShifted): no 256-bit difference
		}
		for _, z := range []complex128{complex(0.75, -0.5), complex(-2.625, 0.375)} {
			zb, _ := rsBigFromComplex(z)
			at := func(sign int64) rsBigComplex {
				h := rsBFloat().Mul(step, rsBFloat().SetInt64(sign))
				out, ok := extendedDual2j83o(t, text, rsBigComplex{rsBFloat().Add(zb.re, h), zb.im})
				if !ok {
					t.Fatalf("%s near %v declined", text, z)
				}
				return out.v
			}
			center, ok := extendedDual2j83o(t, text, zb)
			if !ok {
				t.Fatalf("%s at %v declined", text, z)
			}
			quotient, _ := rsBigDiv(rsBigSub(at(1), at(-1)), rsBigReal(rsBFloat().Mul(step, rsBFloat().SetInt64(2))))
			if gap := relativeGap2j83o(quotient, center.d); gap > -90 {
				t.Errorf("%s at %v: the derivative is off by 2^%d from the central difference", text, z, gap)
			}
		}
	}
}

// ballKernelOracle2j83o was computed with mpmath 1.x at 50 digits: gamma, loggamma, digamma, hyp1f1, hyp2f1 and gammainc
// E_s and Li_s directly; polygamma and the Hurwitz zeta function as 60 (300) terms of their series plus mpmath's zeta at the
// shifted argument; psi(-2, z) and psi(-3, z) as the integrals of loggamma along the segment from 0; AppellF1 by its
// Euler integral (NIST 16.15.1).
var ballKernelOracle2j83o = []struct{ call, re, im string }{
	{"gamma(-13/4+i/8)", "0.40443400931735814900072588421889", "0.23329869041556580204641083719473"},
	{"lngamma(-13/4+i/8)", "-0.76164123931645708385446514561213", "-12.043145392580737627635923987111"},
	{"psi(-13/4+i/8)", "3.6969420300130865228060580511125", "2.0271097064803397294397050266922"},
	{"factorial(-13/4+i/8)", "-1.3435728665833597095081604783607", "-0.70766649268591908802574448535551"},
	{"psi(2, -13/4+i/8)", "13.026368779217252652403816239222", "92.706524263221741749976687968032"},
	{"polygamma(30, -13/4+i/8)", "-8.9975278567197961851207804013212e+48", "3.7429663046207467828173378475963e+49"},
	{"psi(-2, -13/4+i/8)", "-2.6549642123898224076923058477182", "21.907270790467496596319036587666"},
	{"psi(-3, -13/4+i/8)", "5.8651741885621102035820117408208", "-27.523488072635640671654811083362"},
	{"zeta(5/2, -13/4+i/8)", "24.600046164136248099230428046624", "-11.27272996101444832553306840685"},
	{"zeta(-1/2, -13/4+i/8)", "0.21275653090331603130541347408964", "4.8688921478287628167693846917243"},
	{"hyp1f1(1/3, 9/4, -13/4+i/8)", "0.71553694807693066859588403926869", "0.0063867566080102861014947055486877"},
	{"kummerm(1/2+i, 5/3, -13/4+i/8)", "0.14868423290012018748342989070396", "-0.6201631807503447161885731513561"},
	{"hyp2f1(1/3, 1/2, 5/4, -13/4+i/8)", "0.79682351112006700168840801652178", "0.0042201962674536828066850428650101"},
	{"AppellF1(1/3, 1/2, 1/3, 4/3, -13/4+i/8, 2*(-13/4+i/8))", "0.67220820265148799308141618604886", "0.0054400997634375299172422853700447"},
	{"gamma(5/4-3/2*i)", "0.32501131644348029781700096845311", "-0.041888886474009789835205714583002"},
	{"lngamma(5/4-3/2*i)", "-1.1156579123098275716069582951012", "-0.12817778214354480592687989336465"},
	{"psi(5/4-3/2*i)", "0.50859393421711078842568864094454", "-1.0944155127173114733805397922794"},
	{"psi(2, 5/4-3/2*i)", "0.19734083618863740558731111488603", "-0.31457007459480715691296765090973"},
	{"psi(-2, 5/4-3/2*i)", "0.95996491119297407406931018212767", "0.70734470420858630957323947306672"},
	{"psi(-3, 5/4-3/2*i)", "1.2686757040840182914059390439674", "-1.4198729031411711281997096642659"},
	{"zeta(5/2, 5/4-3/2*i)", "-0.012274319817051175537849106655729", "0.31561479124993534666295635301213"},
	{"zeta(-1/2, 5/4-3/2*i)", "0.14382815233994969764958077932393", "1.4504157779605944055282420157248"},
	{"hyp1f1(1/3, 9/4, 5/4-3/2*i)", "1.1157317539636042136363235977445", "-0.34797141472249521501505923600729"},
	{"hyp2f1(1/3, 1/2, 5/4, 5/4-3/2*i)", "0.95975824038829900030489439022973", "-0.25070398057439831243536887065788"},
	{"AppellF1(1/3, 1/2, 1/3, 4/3, 5/4-3/2*i, 2*(5/4-3/2*i))", "0.80757216201504036708205905214542", "-0.38180903860774037786890532302515"},
	{"lngamma(-45/8-i/8)", "-4.749830440059306554259064653791", "18.776428387078233825916866097595"},
	{"psi(-2, -45/8-i/8)", "3.2990003890039487544764287191614", "-58.318227356868733031760627717043"},
	{"zeta(5/2, -45/8-i/8)", "9.2756458532707038683152599501575", "10.625419030085929461588360496929"},
	{"Ei(2, -13/4+i/8)", "-12.751646798314236931708367599883", "-8.7423005478100243616591079383175"},
	{"Ei(5/2, -13/4+i/8)", "-11.224369458478584488961571392963", "-12.242997864061670415445652082447"},
	{"Ei(-3/4, -13/4+i/8)", "-5.8589149321527360517235663850905", "0.6771096460763829915122449245364"},
	{"polylog(5/2, -13/4+i/8)", "-2.301056437530348657814019712906", "0.067926405276634728067123975875052"},
	{"polylog(-1/3, -13/4+i/8)", "-0.54802343171122332232890946333708", "0.0017452407116895779728136603774353"},
	{"polylog(-2, -13/4+i/8)", "0.09534959017263249852737756780136", "-0.00054647647751347195565486384451516"},
	{"Ei(2, 5/4-3/2*i)", "-0.038260471209077862948097074332936", "0.077720168861540530106901683673458"},
	{"Ei(5/2, 5/4-3/2*i)", "-0.030310399094730737298243258651621", "0.071398031669196720608550170175599"},
	{"Ei(-3/4, 5/4-3/2*i)", "-0.15805278968092473874164405824402", "0.098908252021600288528475138117925"},
	{"polylog(5/2, 5/4-3/2*i)", "0.68282204061111457966020811966771", "-1.9404273969641084860138249944999"},
	{"polylog(-1/3, 5/4-3/2*i)", "-1.0781948495509029283078097875387", "-0.10804647917758300886003235195458"},
	{"polylog(-2, 5/4-3/2*i)", "1.3894537342309438730183799577518", "-0.56904823011470199198468007817898"},
}

// TestBallKernelsAgreeWithMpmath2j83o checks the values to 30 digits against another implementation. cdEval itself is
// off by about 1e-3 at psi(-2, -13/4+i/8), so this is also the only check of the orders below -1 left of 0.
func TestBallKernelsAgreeWithMpmath2j83o(t *testing.T) {
	for _, c := range ballKernelOracle2j83o {
		got, ok := extendedDual2j83o(t, c.call, rsBigZero())
		if !ok {
			t.Errorf("%s declined", c.call)
			continue
		}
		read := func(s string) *big.Float {
			v, _, err := big.ParseFloat(s, 10, rsBigPrec, big.ToNearestEven)
			if err != nil {
				t.Fatal(err)
			}
			return v
		}
		if gap := relativeGap2j83o(got.v, rsBigComplex{read(c.re), read(c.im)}); gap > -96 {
			t.Errorf("%s = %s + %s*i is off by 2^%d from mpmath", c.call, got.v.re.Text('g', 30), got.v.im.Text('g', 30), gap)
		}
	}
}

// TestBallKernelsDecline2j83o: no value where the function has none, where the convention on a cut is not the refuter's
// to choose, where the order depends on the variable (its derivative is not computed), or where the work is bounded.
// A decline is never a mismatch, so none of these can refute.
func TestBallKernelsDecline2j83o(t *testing.T) {
	for _, c := range []struct{ call, at string }{
		{"gamma(x)", "-3"}, {"lngamma(x)", "0"}, {"psi(x)", "-1"}, {"psi(2, x)", "-4"}, {"factorial(x)", "-2"},
		{"zeta(1, x)", "1/2"}, {"zeta(3, x)", "-2"},
		{"psi(1/2, x)", "1/2"}, {"psi(x, 2)", "1"}, {"zeta(x, 2)", "3"}, {"hyp1f1(x, 5/3, 1/2)", "1/3"},
		{"hyp1f1(1/2, -2, x)", "1/3"},
		{"hyp2f1(1/2, 1/3, 5/4, x)", "3"}, {"hypergeometricpfq([1/2, 1/3], [5/4], x)", "3"}, {"hypergeometricpfq([1/2, 1/2, 1/3], [3/2, 4/3], x)", "3"},
		{"AppellF1(1/3, 1/2, 1/3, 4/3, x, -x)", "3"},
		{"polylog(5/2, x)", "3"}, {"polylog(x, 1/2)", "2"}, {"Ei(x, 2)", "3"}, {"Ei(1, x)", "0"},
		{"hyp1f1(1/3, 9/4, x)", "40000"},
	} {
		q, _ := new(big.Rat).SetString(c.at)
		if got, ok := extendedDual2j83o(t, c.call, rsBigReal(rsBFloat().SetRat(q))); ok {
			v, _ := got.v.c128()
			t.Errorf("%s at x = %s has the value %v, want a decline", c.call, c.at, v)
		}
	}
	// The root-sum callers' environment is unchanged: it admits none of these.
	for _, text := range ballKernelCalls2j83o {
		env, _ := newRsBigEnv(nil)
		zb, _ := rsBigFromComplex(complex(0.375, 0.25))
		env.syms["x"] = rsBigDual{zb, rsBigOne()}
		if _, ok := env.evalTop(parse2j83o(t, text)); ok {
			t.Errorf("the plain evaluator admitted %s", text)
		}
	}
}

// TestVetoRefutesWrongAnswersWithBallKernels2j83o: the final check refutes answers wrong everywhere, and leaves the
// right ones alone (the tamper pairs), with and without parameters.
func TestVetoRefutesWrongAnswersWithBallKernels2j83o(t *testing.T) {
	for _, c := range []struct {
		integrand, answer string
		params            []string
		right             bool
	}{
		{"gamma(x)*psi(x)", "gamma(x)", nil, true},
		{"gamma(x)", "gamma(x)", nil, false},
		{"factorial(x)*digamma(x+1)", "factorial(x)", nil, true},
		{"factorial(x)*digamma(x)", "factorial(x)", nil, false},
		{"psi(x)", "loggamma(x)", nil, true},
		{"psi(x)", "loggamma(x) + x/10", nil, false},
		{"psi(1, a+b*x)", "digamma(a+b*x)/b", []string{"a", "b"}, true},
		{"psi(1, a+b*x)", "digamma(a+b*x)", []string{"a", "b"}, false},
		{"x*polygamma(2, x)", "x*psi(1, x) - psi(x)", nil, true},
		{"x*polygamma(2, x)", "x*psi(1, x) + psi(x)", nil, false},
		{"lngamma(x)", "psi(-2, x)", nil, true},
		{"x*lngamma(x)", "x*psi(-2, x) - psi(-3, x)", nil, true},
		{"x*lngamma(x)", "x*psi(-2, x) - 2*psi(-3, x)", nil, false},
		{"zeta(5/2, x)", "-2/3*zeta(3/2, x)", nil, true},
		{"zeta(5/2, x)", "2/3*zeta(3/2, x)", nil, false},
		{"zeta(s, a+b*x)", "zeta(s-1, a+b*x)/(b*(1-s))", []string{"a", "b", "s"}, true},
		{"zeta(s, a+b*x)", "zeta(s-1, a+b*x)/(1-s)", []string{"a", "b", "s"}, false},
		{"hyp1f1(4/3, 13/4, x)", "27/4*hyp1f1(1/3, 9/4, x)", nil, true},
		{"hyp1f1(4/3, 13/4, x)", "27/5*hyp1f1(1/3, 9/4, x)", nil, false},
		{"x^m*exp(-b*x)", "x^(m+1)/(m+1)*hypergeometric1f1(m+1, m+2, -b*x)", []string{"b", "m"}, true},
		{"x^m*exp(-b*x)", "x^(m+1)*hypergeometric1f1(m+1, m+2, -b*x)", []string{"b", "m"}, false},
		{"1/sqrt(1+x^3)", "x*hypergeometric2f1(1/2, 1/3, 4/3, -x^3)", nil, true},
		{"1/sqrt(1+x^3)", "2*x*hypergeometric2f1(1/2, 1/3, 4/3, -x^3)", nil, false},
		{"1/sqrt(1+x^3)", "x*hypergeometricpfq([1/2, 1/3], [4/3], -x^3)", nil, true},
		{"1/sqrt(1+x^3)", "x*hypergeometricpfq([1/2, 1/3], [5/3], -x^3)", nil, false},
		{"1/(sqrt(1+x^3)*(1+2*x^3)^(1/3))", "x*AppellF1(1/3, 1/2, 1/3, 4/3, -x^3, -2*x^3)", nil, true},
		{"1/(sqrt(1+x^3)*(1+2*x^3)^(1/3))", "x*AppellF1(1/3, 1/3, 1/2, 4/3, -x^3, -2*x^3)", nil, false},
		{"x^(3/2)*exp(-x)", "-gammainc(5/2, x)", nil, true},
		{"x^(3/2)*exp(-x)", "gammainc(5/2, x)", nil, false},
		{"Ei(3/2, a+b*x)", "-Ei(5/2, a+b*x)/b", []string{"a", "b"}, true},
		{"Ei(3/2, a+b*x)", "Ei(5/2, a+b*x)/b", []string{"a", "b"}, false},
		{"polylog(3/2, a*x)/x", "polylog(5/2, a*x)", []string{"a"}, true},
		{"polylog(3/2, a*x)/x", "a*polylog(5/2, a*x)", []string{"a"}, false},
		{"polylog(n, a*x)/x", "polylog(n+1, a*x)", []string{"a", "n"}, true},
		{"polylog(n, a*x)/x", "polylog(n-1, a*x)", []string{"a", "n"}, false},
	} {
		refuted, detail := preExactIndependentRefutationLimits(c.integrand, c.answer, "x", c.params, preExactVetoLimits)
		if refuted == c.right {
			t.Errorf("%s <- %s: refuted=%v (%s), right=%v", c.integrand, c.answer, refuted, detail, c.right)
		}
	}
}

// TestRefuterPassesShareTheKernels2j83o: the comparison, the lift-sensitivity passes and the rounding passes evaluate
// the same functions. Where one of them lacked a function, isRoundingNoise and liftSensitivity would fail, and a
// rounding residue would count as a disagreement: here the integrand is 0 and only the noise of its terms is left.
func TestRefuterPassesShareTheKernels2j83o(t *testing.T) {
	for _, zero := range []string{
		"gamma(x+1) - x*gamma(x)",
		"psi(1, x) - psi(1, x+1) - 1/x^2",
		"zeta(5/2, x) - zeta(5/2, x+1) - x^(-5/2)",
		"hyp1f1(1/3, 9/4, x) - exp(x)*hyp1f1(23/12, 9/4, -x)",
		"hyp2f1(1/3, 1/2, 5/4, x) - (1-x)^(5/12)*hyp2f1(11/12, 3/4, 5/4, x)",
		"AppellF1(1/3, 1/2, 1/3, 4/3, x, x) - hyp2f1(1/3, 5/6, 4/3, x)",
	} {
		sample, ok := preExactBigCompare(parse2j83o(t, "0"), parse2j83o(t, zero), "x", nil, complex(0.35, 0.1))
		if !ok {
			// No comparison: right only when the 256-bit difference is exactly 0, not when a kernel declined.
			env, _ := newRsBigEnv(nil)
			env.extended = true
			at, _ := rsBigFromComplex(complex(0.35, 0.1))
			env.syms["x"] = rsBigDual{at, rsBigOne()}
			if v, evaluated := env.evalTop(parse2j83o(t, zero)); !evaluated || !v.v.isZero() {
				t.Errorf("%s: the evaluator declined it", zero)
			}
			continue
		}
		if !sample.isRoundingNoise() {
			t.Errorf("%s: a rounding residue is read as a disagreement", zero)
		}
		if _, ok := sample.liftSensitivity(); !ok {
			t.Errorf("%s: the sensitivity pass declines what the comparison evaluates", zero)
		}
	}
}
