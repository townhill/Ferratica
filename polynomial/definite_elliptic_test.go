package polynomial

import (
	"math"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
)

func TestDefiniteElliptic(t *testing.T) {
	requireDefiniteValues(t, []definiteValueCase{
		{"1/sqrt(1-x^4)", "0", "1", "gamma(1/4)^2/(4*sqrt(2*pi))"},
		{"1/sqrt((1-x^2)*(1-x^2/4))", "0", "1", "EllipticF(pi/2,1/4)"},
		{"1/sqrt((1-x^2)*(1-x^2/4))", "0", "1/2", "EllipticF(pi/6,1/4)"},
		{"sqrt(1-sin(x)^2/4)", "0", "pi/2", "EllipticE(pi/2,1/4)"},
		{"1/sqrt(1-sin(x)^2/4)", "0", "pi/2", "EllipticF(pi/2,1/4)"},
	}, true)
	requireNoValue(t, [][3]string{{"1/((1-x^2)*sqrt(1-x^2/4))", "0", "1"}, {"1/(sqrt(1-x^2)*(1-x))", "0", "1"}})
	for _, f := range []string{"sqrt(1-sin(x)^2/4)", "1/sqrt(1-sin(x)^2/4)"} {
		report, err := DefiniteIntegrateReport(f, "x", "0", "pi/2")
		if err != nil {
			t.Errorf("%s: %v", f, err)
			continue
		}
		report.foldExactConstants()
		if strings.Contains(report.Value, "(0,") {
			t.Errorf("%s = %s holds the zero at the lower bound", f, report.Value)
		}
	}
}

// Legendre's form between the zeros of the quartic next to 0, up to the zeros and not beyond them.
func TestDefiniteLegendreFirstKind(t *testing.T) {
	requireDefiniteValues(t, []definiteValueCase{
		{"1/(sqrt(1-x^2)*sqrt(1-x^2/4))", "0", "1", "EllipticF(pi/2,1/4)"},
		{"3/sqrt((1-x^2)*(4-x^2))", "-1", "1", "3*EllipticF(pi/2,1/4)"},
		{"1/sqrt((1-2*x^2)*(1+3*x^2))", "0", "1/2", "EllipticF(pi/4,-3/2)/sqrt(2)"},
		{"1/sqrt((1-x^2)*(1-x^2/9))", "1/2", "0", "-EllipticF(pi/6,1/9)"},
	}, false)
	for _, c := range [][3]string{{"1/sqrt((1-x^2)*(1-x^2/4))", "0", "1"}, {"1/sqrt((1-x^2)*(1-x^2/4))", "0", "1/2"}} {
		report, err := DefiniteIntegrateReport(c[0], "x", c[1], c[2])
		if err != nil || strings.Contains(report.Value, "i*") || !strings.Contains(report.Value, "1/4)") {
			t.Errorf("%s on [%s, %s]: %+v, %v, want one real integral of the parameter 1/4", c[0], c[1], c[2], report, err)
		}
	}
	for _, c := range [][3]string{
		{"1/sqrt((1-x^2)*(1-x^2/4))", "0", "3/2"},     // beyond a zero
		{"1/(sqrt(x^2-1)*sqrt(x^2/4-1))", "0", "1"},   // sqrt(u)*sqrt(w) = -sqrt(u*w) there
		{"1/sqrt((1-x^2)*(1-x^2/4)*(x+3))", "0", "1"}, // not a quartic
	} {
		r := newDtReader(dfTestParse(t, c[0]), "x", c[1], c[2], nil)
		var answer *dtAnswer
		if _, ok := dfTry(func() { answer = r.legendreFirstKind() }); ok && answer != nil {
			t.Errorf("%s on [%s, %s]: %s", c[0], c[1], c[2], r.v.format(answer.value))
		}
	}
}

func dfTestParse(t *testing.T, text string) ast.Expr {
	t.Helper()
	e, err := parseStandaloneExpr(text)
	if err != nil {
		t.Fatalf("%q: %v", text, err)
	}
	return e
}

// F and E with a parameter above 1 against the integrals that define them.
func TestReciprocalModulus(t *testing.T) {
	for _, tc := range []struct{ phi, m string }{{"arcsin(1/2)", "4"}, {"arcsin(1/3)", "4"}, {"1/4", "2"}, {"arcsin(1/2)", "3/2"}} {
		v := newDfEnv()
		phi, m := dfTestForm(t, v, tc.phi, "x"), dfTestForm(t, v, tc.m, "x")
		p, q := real(dfTestValue(t, tc.phi, nil)), real(dfTestValue(t, tc.m, nil))
		for name, power := range map[string]float64{dfEllipticF: -0.5, dfEllipticE: 0.5} {
			u, ok := v.reciprocalModulus(name, phi, m)
			if !ok {
				t.Errorf("%s(%s, %s) is not transformed", name, tc.phi, tc.m)
				continue
			}
			want, _, ok := dfDoubleExponential(func(x float64) (complex128, bool) {
				s := math.Sin(x)
				z := math.Pow(1-q*s*s, power)
				return complex(z, 0), z > 0 && !math.IsInf(z, 0)
			}, 0, p)
			if got := dfTestValue(t, v.format(u), nil); !ok || cmplx.Abs(got-want) > 1e-6 {
				t.Errorf("%s(%s, %s) = %s = %v, want %v", name, tc.phi, tc.m, v.format(u), got, want)
			}
		}
	}
	v := newDfEnv()
	// Beyond the branch point the integral is not real, and the formula is not used.
	if u, ok := v.reciprocalModulus(dfEllipticF, dfTestForm(t, v, "1", "x"), dfIntForm(4)); ok {
		t.Errorf("elliptic_f(1, 4) = %s", v.format(u))
	}
}

func TestDropZeroAmplitudes(t *testing.T) {
	for _, tc := range []struct{ in, want string }{
		{"EllipticE(pi/2,1/4) - EllipticE(0,1/4)", "EllipticE(pi/2, 1/4)"},
		{"2*(EllipticF(1,1/4) - EllipticF(0,1/4))", "2*EllipticF(1, 1/4)"},
		{"EllipticF(0,1/4)/3 + x", "x"},
	} {
		e, err := parseStandaloneExpr(tc.in)
		if err != nil {
			t.Fatal(err)
		}
		out, changed := dropZeroAmplitudes(e)
		want, _ := parseStandaloneExpr(tc.want)
		if !changed || ast.Format(out) != ast.Format(want) {
			t.Errorf("%s becomes %s, want %s", tc.in, ast.Format(out), tc.want)
		}
	}
	e, _ := parseStandaloneExpr("EllipticF(x,1/4) + EllipticK(0)")
	if _, changed := dropZeroAmplitudes(e); changed {
		t.Error("an elliptic integral with an amplitude other than 0 was dropped")
	}
}
