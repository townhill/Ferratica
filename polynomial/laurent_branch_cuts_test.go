package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"
)

// Ferratica-1kxx3: the principal value of sqrt(z-1) is not holomorphic near 0.
func TestSingularityTypeOnABranchCut(t *testing.T) {
	const undecided = "essential or unsupported"
	for _, c := range [][3]string{
		{"sqrt(z-1)", "0", branchCutSingularity},
		{"log(z-1)", "0", branchCutSingularity},
		{"sqrt(z^2-1)", "0", branchCutSingularity},
		{"log(exp(z))", "pi*i", branchCutSingularity},
		{"(z-1)^(1/3)", "0", branchCutSingularity},
		{"atan(z)", "2*i", undecided},
		{"asinh(z)", "-2*i", undecided},
		{"asin(z)", "2", undecided},
		{"acosh(z)", "1/2", undecided},
		{"acoth(z)", "1/2", undecided},
		{"asec(z)", "1/2", undecided},
		{"1/(z*sqrt(z-1))", "0", undecided},
		{"abs(z)", "1", undecided},
		// Off the cut.
		{"sqrt(1-z)", "0", "analytic"},
		{"atan(z)", "2", "analytic"},
		{"asin(z)", "1/2", "analytic"},
		{"acosh(z)", "2", "analytic"},
		{"acoth(z)", "2", "analytic"},
		{"asec(z)", "2", "analytic"},
		{"log(exp(z))", "0", "analytic"},
		{"1/(z*sqrt(1-z))", "0", "pole of order 1"},
		// On a cut that cancels.
		{"cos(sqrt(z))", "-1", "analytic"},
		{"exp(log(z))", "-1", "analytic"},
		{"sqrt(z-1)^2", "0", "analytic"},
		{"sin(sqrt(z))/sqrt(z)", "-1", "analytic"},
		{"sqrt(z-1)*sqrt(z-2)", "i", "analytic"},
	} {
		if got, err := SingularityTypeString(c[0], "z", c[1]); err != nil || got != c[2] {
			t.Errorf("singularity_type(%s) at %s = %s, %v, want %s", c[0], c[1], got, err, c[2])
		}
	}
}

func TestLaurentCommandsDeclineOnABranchCut(t *testing.T) {
	for name, call := range map[string]func() (string, error){
		"series":    func() (string, error) { return LaurentSeriesString("sqrt(z-1)*sqrt(z-2)", "z", "0", "0", "1") },
		"arcsin":    func() (string, error) { return LaurentSeriesString("arcsin(z)", "z", "2", "0", "2") },
		"residue":   func() (string, error) { return ResidueString("sqrt(z)/(z+1)", "z", "-1") },
		"log":       func() (string, error) { return ResidueString("log(z)/(z+1)", "z", "-1") },
		"pole":      func() (string, error) { return PoleOrderString("sqrt(z-1)/z", "z", "0") },
		"principal": func() (string, error) { return PrincipalPartString("sqrt(z-1)/z^2", "z", "0", "2") },
		"analytic":  func() (string, error) { return AnalyticPartString("sqrt(z-1)", "z", "0", "2") },
		"coeff":     func() (string, error) { return LaurentCoeffString("sqrt(z-1)", "z", "0", "1") },
		"zero":      func() (string, error) { return ZeroOrderString("sqrt(z-1)*z", "z", "0") },
	} {
		if got, err := call(); err == nil || !strings.Contains(err.Error(), "branch cut") {
			t.Errorf("%s: got %s, %v, want a decline that names the cut", name, got, err)
		}
	}
	// The real-line commands keep the one-sided reading.
	if got, err := SeriesCoeffString("sqrt(x-1)", "x", "0", "1"); err != nil || got == "" {
		t.Errorf("series_coeff = %s, %v", got, err)
	}
}

// The constant term is the principal value of the function at the point.
func TestLaurentConstantTermIsThePrincipalValue(t *testing.T) {
	for _, c := range []struct {
		expr, point string
		want        complex128
	}{
		{"sqrt(z-1)*sqrt(z-2)", "i", cmplx.Sqrt(1i-1) * cmplx.Sqrt(1i-2)},
		{"sqrt(1-z)*sqrt(2-z)", "i", cmplx.Sqrt(1-1i) * cmplx.Sqrt(2-1i)},
		{"sqrt(z)/sqrt(z+1)", "i", cmplx.Sqrt(1i) / cmplx.Sqrt(1i+1)},
		{"log(exp(z))", "4*i", cmplx.Log(cmplx.Exp(4i))},
		{"log(exp(z))", "-4*i", cmplx.Log(cmplx.Exp(-4i))},
		{"log(z^2)", "-1+i", cmplx.Log(-2i)},
	} {
		got, err := LaurentCoeffString(c.expr, "z", c.point, "0")
		if err != nil {
			t.Errorf("%s at %s: %v", c.expr, c.point, err)
			continue
		}
		parsed, err := parseStandaloneExpr(got)
		if err != nil {
			t.Fatal(err)
		}
		value, ok := principalValue256(parsed)
		if v, finite := value.c128(); !ok || !finite || cmplx.Abs(v-c.want) > 1e-12 {
			t.Errorf("%s at %s: constant term %s = %v, want %v", c.expr, c.point, got, v, c.want)
		}
	}
}

func TestLaurentSeriesRefutation(t *testing.T) {
	parse := func(s string) func(coeffs map[int]string, n int) bool {
		parsed, err := parseStandaloneExpr(s)
		if err != nil {
			t.Fatal(err)
		}
		origin, _ := parseStandaloneExpr("0")
		return func(coeffs map[int]string, n int) bool { return laurentSeriesRefuted(parsed, coeffs, "z", origin, n) }
	}
	f := parse("sqrt(1+z)/z")
	if f(map[int]string{-1: "1", 0: "1/2", 1: "-1/8"}, 1) {
		t.Error("the right expansion was refuted")
	}
	for _, wrong := range []map[int]string{{-1: "-1", 0: "1/2", 1: "-1/8"}, {-1: "1", 0: "-1/2", 1: "-1/8"}, {-1: "1", 0: "1/2", 1: "1/8"}, {-1: "1", 0: "1/2"}} {
		if !f(wrong, 1) {
			t.Errorf("the wrong expansion %v was not refuted", wrong)
		}
	}
	if parse("sqrt(a+z)")(map[int]string{0: "1"}, 0) {
		t.Error("an expression with a parameter cannot be refuted by a value")
	}
}

// A cut that contains the point for every real value of a parameter; log(z+a) stays generic.
func TestLaurentCutWithAParameter(t *testing.T) {
	for expr, analytic := range map[string]bool{
		"sqrt(z-a^2-1)": false, "log(z-a^2-1)": false, "asin(z+a^2+2)": false,
		"sqrt(z+a^2+1)": true, "log(z+a)": true, "log(z+a^2+b^4+1)": true, "atan(z+a)": true,
	} {
		if got, err := SingularityTypeString(expr, "z", "0"); err != nil || (got == "analytic") != analytic {
			t.Errorf("%s: got %q, %v, want analytic = %t", expr, got, err, analytic)
		}
	}
}

// log(exp(z)) is z near 0 only: on 1 < |z| < 5 it jumps at Im z = pi.
func TestLaurentAnnulusNeedsASingleSheet(t *testing.T) {
	if got, err := LaurentSeriesOnString("log(exp(z))/((z-1)*(z-5))", "z", "0", "1", "5", "1", "1"); err == nil {
		t.Errorf("got %q, want a decline", got)
	}
	if got, err := LaurentAnnuliString("log(exp(z))/(z-1)", "z", "0"); err == nil {
		t.Errorf("got %q, want a decline", got)
	}
	if got, err := LaurentSeriesString("log(1/z)+log(z)", "z", "-1+i", "0", "2"); err != nil {
		t.Errorf("a function that is 0 was refuted: %q, %v", got, err)
	}
}
