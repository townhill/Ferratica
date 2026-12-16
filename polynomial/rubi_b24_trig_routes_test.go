package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// RUBI batch 24 (4.5 secant, 4.6 cosecant, 4.7 miscellaneous trig): each route is exercised directly on a
// family of integrands, and every answer must certify against the ORIGINAL integrand by branch-aware complex
// AD and pass the real-axis check (or have no real sample).

func b24MustCertify(t *testing.T, in, ans string) {
	t.Helper()
	if ver := verifyHypergeometricAnswerByComplexAD(in, ans, "x"); !ver.Certifies() {
		t.Errorf("%s: answer not certified: %s (%s)", in, ans, ver.Details)
		return
	}
	// "too many real critical points" is undecidable, not a refutation
	if ok, why := lpRealAxisAccept(in, ans, "x"); !ok && why != lpNoRealSample && why != "too many real critical points" {
		t.Errorf("%s: real-axis check refuted the answer (%s): %s", in, why, ans)
	}
}

// Laurent factors a+b*sec(u) in the cos chart (integrate_trig_linear_chart.go readLaurentFactor), the U-first
// base choice, U^k folded into the cofactor, and the partial fractions of negative powers of 1 +- U.
func TestB24TrigChartLaurentFactors(t *testing.T) {
	for _, in := range []string{
		"sec(e+f*x)^n*(1+sec(e+f*x))^(1/2)",
		"sec(e+f*x)^n/(a+a*sec(e+f*x))",
		"(d*cos(e+f*x))^n/(a+a*sec(e+f*x))^2",
		"sec(e+f*x)^4*(a+a*sec(e+f*x))^m",
		"csc(c+d*x)^3*(a+a*sec(c+d*x))^n",
		"(e*sin(c+d*x))^m/(a+b*sec(c+d*x))",
		"csc(c+d*x)*(a+b*sec(c+d*x))^n",
		"(e*tan(c+d*x))^m/(a+a*sec(c+d*x))",
		"(d*tan(e+f*x))^n/(a+b*sec(e+f*x))",
		"cos(c+d*x)^m/(a*sin(c+d*x)+b*tan(c+d*x))",
		"(a*cos(c+d*x)+b*sin(c+d*x))^n",
	} {
		out, ok := trigLinearChartFallbackOutcome(in, "x", nil, &IntegrateOptions{AllowHeuristics: true}, nil)
		if !ok {
			t.Errorf("%s: the chart declined", in)
			continue
		}
		b24MustCertify(t, in, out.Formatted)
	}
}

// The trig chart of a logarithm or an exponential (integrate_trig_log_chart.go), and the Euler split of a
// second argument (integrate_trig_euler_split.go).
func TestB24TrigLogAndExpChart(t *testing.T) {
	for _, in := range []string{
		"x^3*tan(d*(a+b*log(c*x^n)))",
		"x*tan(d*(a+b*log(c*x^n)))^2",
		"x*sec(a+b*log(c*x^n))",
		"sin(a+b*log(c*x^n))^p",
		"x^m/cos(a+b*log(c*x^n))^(1/2)",
		"F^(c*(a+b*x))*sec(d+f*x)^3",
		"F^(c*(a+b*x))*sin(d+f*x)^n",
		"exp(c*(a+b*x))*tan(d+f*x)^2",
		"exp(c*(a+b*x))*cot(d+f*x)^3",
		"sin(a+b*x)*tan(c+d*x)",
		"sin(a+b*x)*sin(c+d*x)^n",
		"F^(c*(a+b*x))/(f+f*sin(d+g*x))^2",
		"F^(a+b*x)*cos(c+d*x)/(g+g*sin(c+d*x))",
		"F^(a+b*x)*sin(c+d*x)/(g-g*cos(c+d*x))",
	} {
		parsed, errs := parser.Parse(in)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		params := extractSymbolicParams(parsed, "x")
		ans, ok := trigLogChartAnswer(parsed, "x", params)
		if !ok {
			ans, ok = trigEulerSplitAnswer(parsed, "x", params)
		}
		if !ok {
			ans, ok = trigHalfAngleShiftAnswer(parsed, "x", params)
		}
		if !ok {
			t.Errorf("%s: declined", in)
			continue
		}
		b24MustCertify(t, in, ans)
	}
	// outside the class: an affine argument without an exponential or a power prefactor, a non-affine argument
	for _, in := range []string{"tan(a+b*x)^2", "x*tan(a+b*x^2)"} {
		parsed, _ := parser.Parse(in)
		if ans, ok := trigLogChartAnswer(parsed, "x", extractSymbolicParams(parsed, "x")); ok {
			t.Errorf("%s: the chart answered outside its class: %s", in, ans)
		}
	}
}

// The double-angle retry of the exponential polylogarithm route (exp_polylog_double_angle.go).
func TestB24ExpPolylogDoubleAngle(t *testing.T) {
	for _, in := range []string{
		"x/(a+b*sin(x)^2)",
		"x^2/(a+b*cos(x)^2)",
		"x/(a+b*cos(x)*sin(x))",
		"x*sec(c+d*x)^2/(a+b*tan(c+d*x)^2)",
		"x/(a+b*cos(x)^2+c*sin(x)^2)",
	} {
		parsed, errs := parser.Parse(in)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		rewritten, ok := trigDoubleAngleRewrite(parsed, "x")
		if !ok {
			t.Errorf("%s: no double-angle rewrite", in)
			continue
		}
		ans, ok := expPolylogAnswer(rewritten, "x")
		if !ok {
			t.Errorf("%s: the polylog route declined the rewritten form %s", in, formatExpr(rewritten))
			continue
		}
		b24MustCertify(t, in, ans)
	}
	// odd trig content is not a function of 2u
	for _, in := range []string{"x/(a+b*sin(x))", "x/(a+b*sin(x)+c*sin(2*x))"} {
		parsed, _ := parser.Parse(in)
		if r, ok := trigDoubleAngleRewrite(parsed, "x"); ok {
			t.Errorf("%s: rewritten although odd: %s", in, formatExpr(r))
		}
	}
}

// Radical splits feeding the elliptic engines (integrate_trig_elliptic_radical_split.go), the cos mode of the
// two-radical route, and the phase-shift flattening.
func TestB24EllipticSplits(t *testing.T) {
	for _, tc := range []struct {
		in    string
		route func(string) (string, bool)
	}{
		{"sqrt(e*tan(c+d*x))/(a+b*sec(c+d*x))", b24OneRadical},
		{"1/(sqrt(3-2*sec(c+d*x))*sqrt(sec(c+d*x)))", b24OneRadical},
		{"sqrt(a+b*sec(c+d*x))", b24TwoRadicals},
		{"sec(c+d*x)*(a+b*sec(c+d*x))^(3/2)", b24TwoRadicals},
		{"csc(e+f*x)^2*sqrt(a+b*sec(e+f*x))", b24TwoRadicals},
		{"sqrt(a+b*cos(d+f*x)+c*sin(d+f*x))", b24PhaseShift},
		{"(a+b*sec(d+f*x)+c*tan(d+f*x))^(1/2)/sec(d+f*x)^(1/2)", b24PhaseShift},
		{"(a+b*cos(x)+c*sin(x))^(1/2)*(g+b*h*cos(x)+c*h*sin(x))", b24PhaseShift},
		{"1/(a+b*cos(c+d*x)*sin(c+d*x))^(5/2)", b24OneRadical},
		{"sec(f*x)/(sqrt(2+3*sec(f*x))*sqrt(-4+5*sec(f*x)))", b24TwoRadicals},
		{"(a+b*sec(c+d*x))^4*(A+B*sec(c+d*x)+C*sec(c+d*x)^2)/sec(c+d*x)^(13/2)", b24OneRadical},
		{"sec(c+d*x)^2*(a+b*sec(c+d*x))^(3/2)*(A+B*sec(c+d*x)+C*sec(c+d*x)^2)", b24TwoRadicals},
	} {
		ans, ok := tc.route(tc.in)
		if !ok {
			t.Errorf("%s: declined", tc.in)
			continue
		}
		b24MustCertify(t, tc.in, ans)
	}
}

func b24OneRadical(in string) (string, bool) {
	out, ok := trigEllipticFallbackOutcome(in, "x", nil, &IntegrateOptions{AllowHeuristics: true}, nil)
	if !ok {
		return "", false
	}
	return out.Formatted, true
}

func b24TwoRadicals(in string) (string, bool) {
	out, ok := trigEllipticTwoRadicalFallbackOutcome(in, "x", nil, &IntegrateOptions{AllowHeuristics: true}, nil)
	if !ok {
		return "", false
	}
	return out.Formatted, true
}

func b24PhaseShift(in string) (string, bool) {
	out, ok := trigPhaseShiftFallbackOutcome(in, "x", nil, &IntegrateOptions{AllowHeuristics: true}, nil)
	if !ok {
		return "", false
	}
	return out.Formatted, true
}

// The split units are built from the rewritten radicals only, so no factor of the variable enters them.
func TestB24SplitUnitsOnlyRadicals(t *testing.T) {
	parsed, _ := parser.Parse("x*sin(a+b*x)*sqrt(sec(a+b*x))")
	_, unit, changed := tworadSplitReciprocalRadicals(parsed, "x", "cos")
	if !changed || unit == nil {
		t.Fatal("no split")
	}
	if u := formatExpr(unit); strings.Contains(u, "x*sin") {
		t.Errorf("unit carries non-radical factors: %s", u)
	}
}

// The substitution U = x^n with a symbolic n (integrate_symbolic_power_substitution.go), j = 1, 2, 0.
func TestB24SymbolicPowerSubstitution(t *testing.T) {
	for _, in := range []string{
		"(e*x)^(-1+2*n)*(a+b*csc(c+d*x^n))",
		"x^(-1+3*n)/(a+b*csc(c+d*x^n))^2",
		"(a+b*x^n)^p/x",
	} {
		out, ok := symbolicPowerSubstitutionFallbackOutcome(in, "x", nil, &IntegrateOptions{AllowHeuristics: true}, nil)
		if !ok {
			t.Errorf("%s: declined", in)
			continue
		}
		b24MustCertify(t, in, out.Formatted)
	}
	// q + 1 not an integer multiple of n
	if out, ok := symbolicPowerSubstitutionFallbackOutcome("x^m*csc(c+d*x^n)", "x", nil, &IntegrateOptions{AllowHeuristics: true}, nil); ok {
		t.Errorf("x^m*csc(c+d*x^n) answered: %s", out.Formatted)
	}
}

// log(p + q x^2) split into two linear logarithms inside the arctan -> atanh rewrite (inverse_trig_atanh_rewrite.go).
func TestB24ArctanLogSquareSplit(t *testing.T) {
	for _, in := range []string{"arctan(x)*log(1+x^2)/x^2", "arctan(x)*log(1+x^2)/x^3"} {
		out, ok := arctanAtanhRewriteFallbackOutcome(in, "x", nil, &IntegrateOptions{AllowHeuristics: true}, nil)
		if !ok {
			t.Errorf("%s: declined", in)
			continue
		}
		b24MustCertify(t, in, out.Formatted)
	}
	// the split is exact only for positive p, q: a symbolic coefficient is left alone
	parsed, _ := parser.Parse("log(1+c*x^2)")
	if _, changed := itaSplitLogSquares(parsed, "x"); changed {
		t.Error("log(1+c*x^2) split with a symbolic c")
	}
}

// d + e*cos(theta)^2 in the arccos image is split like the arcsin mirror (integrate_inverse_trig_polylog_b24.go).
func TestB24ArccosEvenQuadraticDenominator(t *testing.T) {
	for _, in := range []string{"arccos(a*x)/(c+d*x^2)", "arccos(a*x)/(c+d*x^2)^2"} {
		got, err := IntegrateStringWithParams(in, "x", []string{"a", "c", "d"})
		if err != nil || IsNoElementaryAnswerOutput(got) {
			t.Errorf("%s: no answer (%v): %s", in, err, got)
			continue
		}
		b24MustCertify(t, in, got)
	}
}

// g = sec(u) in derivative-divides: D sec = beta sec tan in factor form (integrate_derivative_divides.go).
func TestB24DerivativeDividesSecant(t *testing.T) {
	for _, in := range []string{"sec(x)^2*tan(x)*(a+b*sec(x)^n)^p", "(a+b*(c*sec(e+f*x))^n)^p*tan(e+f*x)"} {
		out, ok := derivativeDividesFallbackOutcome(in, "x", nil, &IntegrateOptions{AllowHeuristics: true}, nil)
		if !ok {
			t.Errorf("%s: declined", in)
			continue
		}
		b24MustCertify(t, in, out.Formatted)
	}
}
