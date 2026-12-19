package polynomial

import (
	"fmt"
	"math/big"
	"strings"
	"testing"
)

// Regression tests for the CLI correctness audit of 2026-12-19, second report: definite
// integration across a pole of coth or csch (Ferratica-8w343), hyperbolic limits at
// infinity (x6un5), finite limits at poles of Gamma, coth and csch (plumu), and series, residues
// and pole orders of hyperbolic functions (tssux).

func auditCompact(s string) string { return strings.ReplaceAll(s, " ", "") }

func TestDefiniteIntegralAcrossHyperbolicPoleDeclines(t *testing.T) {
	// Each integrand is non-negative with a double pole inside the interval, so the integral
	// diverges to +infinity. A finite value is wrong; a decline is the safe answer.
	diverging := []struct{ expr, lower, upper string }{
		{"coth(x)^2", "-1", "1"},
		{"coth(2*x)^2", "-2", "2"},
		{"coth(x-1)^2", "-2", "2"},
		{"csch(x)^2", "-1", "1"},
		{"csch(3*x)^2", "-1", "2"},
		{"coth(x)^2", "0", "1"},
		{"coth(x)", "-1", "1"},
		{"digamma(x)", "-1/2", "1/2"},
		{"gamma(x)", "-1/2", "1/2"},
	}
	for _, tc := range diverging {
		if got, err := DefiniteIntegrateAliasString(tc.expr, "x", tc.lower, tc.upper); err == nil {
			t.Errorf("int(%s, x, %s, %s) = %q, want a decline", tc.expr, tc.lower, tc.upper, got)
		}
	}
	// Controls on intervals free of poles.
	exact := []struct{ expr, lower, upper, want string }{
		{"coth(x)^2", "1", "2", "coth(1)-coth(2)+1"},
		{"coth(x-1)^2", "2", "3", "coth(1)-coth(2)+1"},
		{"coth(x)^2", "-2", "-1", "coth(1)-coth(2)+1"},
		// exp and cosh of a real argument are positive: log(cosh(x)) and a divisor exp(2*x) + 1
		// are not singular (the audit's capability gaps).
		{"tanh(x)", "-1", "1", "0"},
		{"tanh(x)", "0", "2", "log(cosh(2))"},
		{"cosh(x)", "-1", "1", "2*sinh(1)"},
	}
	for _, tc := range exact {
		got, err := DefiniteIntegrateAliasString(tc.expr, "x", tc.lower, tc.upper)
		if err != nil {
			t.Errorf("int(%s, x, %s, %s): %v", tc.expr, tc.lower, tc.upper, err)
			continue
		}
		if auditCompact(got) != auditCompact(tc.want) {
			t.Errorf("int(%s, x, %s, %s) = %q, want %q", tc.expr, tc.lower, tc.upper, got, tc.want)
		}
	}
	// int_{-1}^{1} sech(x)^2 = 2*tanh(1), whatever form it is printed in.
	got, err := DefiniteIntegrateAliasString("sech(x)^2", "x", "-1", "1")
	if err != nil {
		t.Fatalf("int(sech(x)^2, x, -1, 1): %v", err)
	}
	if !definiteValueAgreesWithQuadrature("sech(x)^2", "x", big.NewRat(-1, 1), big.NewRat(1, 1), got) {
		t.Errorf("int(sech(x)^2, x, -1, 1) = %q, want 2*tanh(1)", got)
	}
}

func TestHyperbolicLimitsAtInfinity(t *testing.T) {
	cases := []struct{ expr, point, want string }{
		{"sinh(x)/x", "inf", limitPositiveInfinity},
		{"cosh(x)/x", "inf", limitPositiveInfinity},
		{"cosh(x)/x", "-inf", limitNegativeInfinity},
		{"x-cosh(x)", "inf", limitNegativeInfinity},
		{"x^2-sinh(x)", "inf", limitNegativeInfinity},
		{"x^2-sinh(x)", "-inf", limitPositiveInfinity},
		{"tanh(x)", "inf", "1"},
		{"tanh(x)", "-inf", "-1"},
		{"coth(2*x)", "inf", "1"},
		{"coth(2*x)", "-inf", "-1"},
		{"sech(x)", "inf", "0"},
		{"x^5*sech(x)", "inf", "0"},
		{"csch(x)*x^3", "-inf", "0"},
		{"sinh(x)/cosh(2*x)", "inf", "0"},
		{"sinh(2*x)/cosh(x)^2", "inf", "2"},
		{"sinh(x)/exp(x)", "inf", "1/2"},
		{"sinh(x)-cosh(x)", "inf", "0"},
		{"cosh(x/2)-exp(x/3)", "inf", limitPositiveInfinity},
		{"(exp(x)+x)/(exp(x)-x^2)", "inf", "1"},
		{"(3*exp(2*x)+x^7)/(exp(2*x)+exp(x))", "inf", "3"},
		{"x*exp(x)/(exp(x)+1)", "inf", limitPositiveInfinity},
		{"(1-x)*exp(x)/(exp(x)+1)", "inf", limitNegativeInfinity},
		// Controls the degree rule and the growth hierarchy already decided.
		{"(2*x^2+1)/(x^2-3)", "inf", "2"},
		{"exp(x)/x", "inf", limitPositiveInfinity},
		{"atan(x)", "inf", "pi/2"},
		{"atan(x)", "-inf", "-pi/2"},
		{"atan(x^3)", "-inf", "-pi/2"},
	}
	for _, tc := range cases {
		got, err := LimitString(tc.expr, "x", tc.point)
		if err != nil {
			t.Errorf("limit(%s, x, %s): %v", tc.expr, tc.point, err)
			continue
		}
		if auditCompact(got) != auditCompact(tc.want) {
			t.Errorf("limit(%s, x, %s) = %q, want %q", tc.expr, tc.point, got, tc.want)
		}
	}
	// sinh(x)/x^n and cosh(x)/x^n: +infinity at +infinity; at -infinity the signs are
	// (-1)^(n+1) and (-1)^n.
	for n := 1; n <= 5; n++ {
		for _, f := range []string{"sinh", "cosh"} {
			expr := fmt.Sprintf("%s(x)/x^%d", f, n)
			negWant := limitPositiveInfinity
			if (f == "sinh") == (n%2 == 0) {
				negWant = limitNegativeInfinity
			}
			for point, want := range map[string]string{"inf": limitPositiveInfinity, "-inf": negWant} {
				if got, err := LimitString(expr, "x", point); err != nil || got != want {
					t.Errorf("limit(%s, x, %s) = %q, %v; want %q", expr, point, got, err, want)
				}
			}
		}
	}
	// A symbolic coefficient has no known sign: declined, not guessed.
	if got, err := LimitString("a*sinh(x)/x", "x", "inf"); err == nil && got != limitDoesNotExist && !strings.Contains(got, "a") {
		t.Errorf("limit(a*sinh(x)/x, x, inf) = %q, want a decline or an answer that depends on a", got)
	}
}

func TestFiniteLimitsAtPoles(t *testing.T) {
	cases := []struct{ expr, point, dir, want string }{
		{"x*gamma(x)", "0", "", "1"},
		{"(x+1)*gamma(x)", "-1", "", "-1"},
		{"(x+2)*gamma(x)", "-2", "", "1/2"},
		{"(x+3)*gamma(x)", "-3", "", "-1/6"},
		{"(x+4)*gamma(x)", "-4", "", "1/24"},
		{"x*gamma(2*x)", "0", "", "1/2"},
		{"gamma(x)/gamma(2*x)", "0", "", "2"},
		{"x^2*gamma(x)^2", "0", "", "1"},
		{"gamma(x)", "0", "", limitDoesNotExist},
		{"gamma(x)", "0", "+", limitPositiveInfinity},
		{"gamma(x)", "0", "-", limitNegativeInfinity},
		{"gamma(x)", "-1", "+", limitNegativeInfinity},
		{"gamma(x)^2", "0", "", limitPositiveInfinity},
		{"x*digamma(x)", "0", "", "-1"},
		{"x*psi(x)", "0", "", "-1"},
		{"(x+1)*digamma(x)", "-1", "", "-1"},
		{"x^2*polygamma(1,x)", "0", "", "1"},
		{"x^3*polygamma(2,x)", "0", "", "-2"},
		{"(x+2)^3*polygamma(2,x)", "-2", "", "-2"},
		{"x*coth(x)", "0", "", "1"},
		{"x*coth(2*x)", "0", "", "1/2"},
		{"x*csch(3*x)", "0", "", "1/3"},
		{"x*cosh(x)/sinh(x)", "0", "", "1"},
		{"sinh(x)/x", "0", "", "1"},
		{"tanh(x)/x", "0", "", "1"},
		{"(cosh(x)-1)/x^2", "0", "", "1/2"},
		{"coth(x)", "0", "", limitDoesNotExist},
		{"coth(x)", "0", "+", limitPositiveInfinity},
		{"csch(x)", "0", "-", limitNegativeInfinity},
		{"coth(x)^2", "0", "", limitPositiveInfinity},
		// A regular point is still read by substitution.
		{"sinh(x)", "1", "", "sinh(1)"},
	}
	for _, tc := range cases {
		var got string
		var err error
		if tc.dir == "" {
			got, err = LimitString(tc.expr, "x", tc.point)
		} else {
			got, err = LimitString(tc.expr, "x", tc.point, tc.dir)
		}
		if err != nil {
			t.Errorf("limit(%s, x, %s, %q): %v", tc.expr, tc.point, tc.dir, err)
			continue
		}
		if auditCompact(got) != auditCompact(tc.want) {
			t.Errorf("limit(%s, x, %s, %q) = %q, want %q", tc.expr, tc.point, tc.dir, got, tc.want)
		}
	}
	// x*coth(a*x) and x*csch(a*x) tend to 1/a.
	for a := 1; a <= 5; a++ {
		want := "1"
		if a > 1 {
			want = fmt.Sprintf("1/%d", a)
		}
		for _, f := range []string{"coth", "csch"} {
			expr := fmt.Sprintf("x*%s(%d*x)", f, a)
			if got, err := LimitString(expr, "x", "0"); err != nil || got != want {
				t.Errorf("limit(%s, x, 0) = %q, %v; want %q", expr, got, err, want)
			}
		}
	}
	// Sums that cancel the pole, by Gamma(x) = 1/x + psi(1) + ... and psi(x) = -1/x + psi(1) + ...
	// (NIST 5.7.1, 5.7.6 with 5.5.1, 5.5.2).
	for _, expr := range []string{"gamma(x)-1/x", "digamma(x)+1/x"} {
		if got, err := LimitString(expr, "x", "0"); err != nil || auditCompact(got) != "Digamma(1)" {
			t.Errorf("limit(%s, x, 0) = %q, %v; want Digamma(1)", expr, got, err)
		}
	}
	// Never the value of a pole: these may decline, and must not return a constant built from
	// gamma(0) or Digamma(0).
	for _, expr := range []string{"digamma(x)", "polygamma(1,x)", "gamma(x)*digamma(x)"} {
		got, err := LimitString(expr, "x", "0")
		if err == nil && (strings.Contains(strings.ToLower(got), "gamma(0") || strings.Contains(got, ", 0)")) {
			t.Errorf("limit(%s, x, 0) = %q reads a pole as a value", expr, got)
		}
	}
}

func TestHyperbolicSeriesResiduesAndPoleOrders(t *testing.T) {
	series := []struct{ expr, point, order, want string }{
		{"sinh(x)", "0", "5", "x+1/6*x^3+1/120*x^5"},
		{"cosh(x)", "0", "4", "1+1/2*x^2+1/24*x^4"},
		{"tanh(x)", "0", "5", "x-1/3*x^3+2/15*x^5"},
		{"coth(x)", "0", "3", "1/x+1/3*x-1/45*x^3"},
		{"sinh(2*x)/x", "0", "3", "2+4/3*x^2"},
	}
	for _, tc := range series {
		for name, f := range map[string]func(string, string, string, string) (string, error){"SeriesString": SeriesString, "SeriesExprString": SeriesExprString} {
			got, err := f(tc.expr, "x", tc.point, tc.order)
			if err != nil || auditCompact(got) != tc.want {
				t.Errorf("%s(%s, x, %s, %s) = %q, %v; want %q", name, tc.expr, tc.point, tc.order, got, err, tc.want)
			}
		}
	}
	if got, err := LaurentSeriesString("sinh(x)/x^2", "x", "0", "2", "3"); err != nil || auditCompact(got) != "1/x+1/6*x+1/120*x^3" {
		t.Errorf("laurent_series(sinh(x)/x^2) = %q, %v", got, err)
	}
	local := []struct{ expr, point, residue, order string }{
		{"sinh(x)/x^2", "0", "1", "1"},
		{"cosh(x)/x^3", "0", "1/2", "3"},
		{"tanh(x)/x^2", "0", "1", "1"},
		{"coth(x)", "0", "1", "1"},
		{"csch(x)", "0", "1", "1"},
		{"coth(2*x)", "0", "1/2", "1"},
		{"csch(x)^2", "0", "0", "2"},
		{"gamma(x)", "-1", "-1", "1"},
		{"gamma(x)", "-2", "1/2", "1"},
		{"gamma(x)", "0", "1", "1"},
		{"gamma(x)^2", "-1", "2*Digamma(1)+2", "2"},
		{"gamma(x)/(x+1)", "-1", "-Digamma(1)-1", "2"},
		{"digamma(x)", "-1", "-1", "1"},
		// Controls.
		{"exp(x)/x^2", "0", "1", "2"},
		{"(exp(x)-exp(-x))/(2*x^2)", "0", "1", "1"},
	}
	for _, tc := range local {
		if got, err := ResidueString(tc.expr, "x", tc.point); err != nil || auditCompact(got) != tc.residue {
			t.Errorf("residue(%s, x, %s) = %q, %v; want %q", tc.expr, tc.point, got, err, tc.residue)
		}
		if got, err := PoleOrderString(tc.expr, "x", tc.point); err != nil || got != tc.order {
			t.Errorf("pole_order(%s, x, %s) = %q, %v; want %q", tc.expr, tc.point, got, err, tc.order)
		}
	}
	// residue(f(x)/x^(n+1), 0) is the Taylor coefficient of x^n: 1/n! for odd n with sinh and
	// even n with cosh, and 0 otherwise.
	factorial := 1
	for n := 1; n <= 6; n++ {
		factorial *= n
		coefficient := fmt.Sprintf("1/%d", factorial)
		if factorial == 1 {
			coefficient = "1"
		}
		for _, f := range []string{"sinh", "cosh"} {
			want := "0"
			if (f == "sinh") == (n%2 == 1) {
				want = coefficient
			}
			expr := fmt.Sprintf("%s(x)/x^%d", f, n+1)
			if got, err := ResidueString(expr, "x", "0"); err != nil || auditCompact(got) != want {
				t.Errorf("residue(%s, x, 0) = %q, %v; want %q", expr, got, err, want)
			}
		}
	}
	// Gamma(x) = -1/(x+1) + (gamma_E - 1) + ... at -1 (NIST 5.5.1 with 5.7.1); Digamma(1) = -gamma_E.
	if got, err := SeriesString("gamma(x)", "x", "-1", "0"); err != nil || auditCompact(got) != "-1/((x-(-1)))-Digamma(1)-1" {
		t.Errorf("series(gamma(x), x, -1, 0) = %q, %v", got, err)
	}
	for _, tc := range []struct{ expr, point, order, want string }{
		{"gamma(x)", "0", "0", "1/x+Digamma(1)"},
		{"digamma(x)", "0", "1", "-1/x+Digamma(1)+(PolyGamma(1,1))*x"},
		{"x*gamma(x)", "0", "1", "1+Digamma(1)*x"},
	} {
		if got, err := SeriesString(tc.expr, "x", tc.point, tc.order); err != nil || auditCompact(got) != tc.want {
			t.Errorf("series(%s, x, %s, %s) = %q, %v; want %q", tc.expr, tc.point, tc.order, got, err, tc.want)
		}
	}
	// The deep coefficients stay cheap: each derivative is kept in lowest terms.
	if got, err := ResidueString("gamma(x)/(x+2)^3", "x", "-2"); err != nil || !strings.Contains(got, "PolyGamma(2, 1)") {
		t.Errorf("residue(gamma(x)/(x+2)^3, x, -2) = %q, %v", got, err)
	}
}

// A function composed over a pole, or multiplied by a zero at one, was read by substituting the
// point into the Taylor fallback: exp(tan(x)^2) at pi/2 came back as 1 (it is +infinity),
// atan(tan(x)^2) as 0 (it is pi/2), sin(x-1)*zeta(x) at 1 as 0 (it is 1). Found by the sweep that
// followed the audit. Each of these may decline; none may return the value below.
func TestLimitNeverSubstitutesIntoAPole(t *testing.T) {
	for _, tc := range []struct{ expr, point, wrong string }{
		{"atan(tan(x)^2)", "pi/2", "0"},
		{"sin(x-1)*zeta(x)", "1", "0"},
		{"zeta(x)*sinh(x-1)", "1", "0"},
		{"exp(-tan(x)^2)", "pi/2", "1"},
	} {
		if got, err := LimitString(tc.expr, "x", tc.point); err == nil && auditCompact(got) == tc.wrong {
			t.Errorf("limit(%s, x, %s) = %q: the point was substituted into a pole", tc.expr, tc.point, got)
		}
	}
	// No answer may contain a quotient by a constant that is 0.
	for _, tc := range []struct{ expr, point string }{
		{"exp(sec(x)^2)", "pi/2"},
		{"log(tan(x)^2)", "pi/2"},
		{"exp(csc(x)^2)", "pi"},
		{"atan(sec(x)^2)", "pi/2"},
	} {
		if got, err := LimitString(tc.expr, "x", tc.point); err == nil && (strings.Contains(got, "sin(") || strings.Contains(got, "cos(")) {
			t.Errorf("limit(%s, x, %s) = %q: an undefined constant", tc.expr, tc.point, got)
		}
	}
	// Controls: removable singularities and regular points are still decided.
	for _, tc := range []struct{ expr, point, want string }{
		{"sin(x)/x", "0", "1"},
		{"(1-cos(x))/x^2", "0", "1/2"},
		{"sec(x)^2-tan(x)^2", "pi/2", "1"},
		{"tan(x)/sec(x)", "pi/2", "1"},
		{"exp(x)*sec(x)", "0", "1"},
		{"tan(x)/x", "0", "1"},
	} {
		if got, err := LimitString(tc.expr, "x", tc.point); err != nil || auditCompact(got) != tc.want {
			t.Errorf("limit(%s, x, %s) = %q, %v; want %q", tc.expr, tc.point, got, err, tc.want)
		}
	}
	if got, err := SeriesString("exp(tan(x))", "x", "0", "2"); err != nil || auditCompact(got) != "1+x+1/2*x^2" {
		t.Errorf("series(exp(tan(x)), x, 0, 2) = %q, %v", got, err)
	}
}

// A coefficient that is a sum beginning and ending with a parenthesis was printed unwrapped, so
// "*(x-1)^3" applied to its last term only (found by the sweep that followed the audit).
func TestSeriesCoefficientSumIsParenthesized(t *testing.T) {
	for _, tc := range []struct{ coeff, want string }{
		{"(1/2)*a + (1/6)*f(2, 1)", "((1/2)*a + (1/6)*f(2, 1))*x^3"},
		{"(a + b)", "(a + b)*x^3"},
		{"(a + b)*(c + d)", "((a + b)*(c + d))*x^3"},
		{"a", "a*x^3"},
	} {
		if got := formatSeriesCoeffFactor(tc.coeff) + "*x^3"; got != tc.want {
			t.Errorf("coefficient %q printed as %q, want %q", tc.coeff, got, tc.want)
		}
	}
	got, err := SeriesString("gamma(x)", "x", "1", "3")
	want := "1+Digamma(1)*(x-1)+((1/2)*PolyGamma(1,1)+(1/2)*Digamma(1)^2)*(x-1)^2+((1/2)*Digamma(1)*PolyGamma(1,1)+(1/6)*Digamma(1)^3+(1/6)*PolyGamma(2,1))*(x-1)^3"
	if err != nil || auditCompact(got) != want {
		t.Errorf("series(gamma(x), x, 1, 3) = %q, %v; want %q", got, err, want)
	}
}

// Ei, Ci and li at their logarithmic singularity were returned as the "values" Ei(0), Ci(0), li(1).
func TestLimitAtLogarithmicSingularityOfExponentialIntegrals(t *testing.T) {
	for _, tc := range []struct{ expr, point, dir string }{
		{"Ei(x)", "0", "+"}, {"1/Ei(x)", "0", "+"}, {"Ci(x)", "0", "+"}, {"li(x)", "1", ""}, {"Ei(2*x)", "0", "+"},
	} {
		got, err := LimitString(tc.expr, "x", tc.point, tc.dir)
		if err == nil && (strings.Contains(got, "(0)") || strings.Contains(got, "li(1)")) {
			t.Errorf("limit(%s, x, %s, %q) = %q reads a singularity as a value", tc.expr, tc.point, tc.dir, got)
		}
	}
	for _, tc := range []struct{ expr, point, want string }{{"Ei(x)", "1", "Ei(1)"}, {"li(x)", "2", "li(2)"}} {
		if got, err := LimitString(tc.expr, "x", tc.point); err != nil || got != tc.want {
			t.Errorf("limit(%s, x, %s) = %q, %v; want %q", tc.expr, tc.point, got, err, tc.want)
		}
	}
}
