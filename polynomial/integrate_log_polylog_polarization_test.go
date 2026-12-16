package polynomial

import "testing"

// Two one-letter symbols over a third pole (rule (e)), and two symbols of the SAME letter.
var lpPolarizedCases = []struct {
	expr   string
	params []string
}{
	{"log(x)*log(x+1)/(x-5)", nil},
	{"log(a+b*x)*log(c+d*x)/x", []string{"a", "b", "c", "d"}},
	{"log(x)*log(1-c*(a+b*x))/(a+b*x)", []string{"a", "b", "c"}},
	{"log(2*x+1)*log(c*(3-x)^n)/(x+2)", []string{"c", "n"}},
	{"log(x)*log(x+1)/((x-5)*(x+3)^2)", nil},
	{"log(x-1)*log(1-x)/x", nil},
	{"log(c+d*x)*log(a+x)/(a+b*x^3)", []string{"a", "b", "c", "d"}},
	{"log(2-2*x)*log(c*(x-1)^n)/(x+3)", []string{"c", "n"}},
}

func TestLogPolylogPolarizedCertified(t *testing.T) {
	for _, c := range lpPolarizedCases {
		answer, ok := lpRun(t, c.expr, c.params)
		if !ok {
			t.Errorf("%s: declined", c.expr)
			continue
		}
		if ver := verifyHypergeometricAnswerByComplexAD(c.expr, answer, "x"); !ver.Certifies() {
			t.Errorf("%s: not certified: %s (%s)", c.expr, answer, ver.Details)
			continue
		}
		tampered := "(11/10)*(" + answer + ")"
		if ver := verifyHypergeometricAnswerByComplexAD(c.expr, tampered, "x"); ver.Certifies() {
			t.Errorf("%s: tampered answer certified", c.expr)
		}
	}
}

// The polarization identity itself, as a certificate on explicit strings: with v = log(x) - log(x+1),
// D v = Dt/t for t = x/(x+1), and F_s = v^2*log(1-t/s) + 2*v*Li_2(t/s) - 2*Li_3(t/s) has D F_s = v^2*Dt/(t-s).
func TestLogPolylogPolarizationLadderIdentity(t *testing.T) {
	v := "(log(x)-log(x+1))"
	z := "(x/(x+1)/s)"
	answer := v + "^2*log(1-" + z + ")+2*" + v + "*polylog(2," + z + ")-2*polylog(3," + z + ")"
	integrand := v + "^2*(1/(x+1)^2)/(x/(x+1)-s)"
	if ver := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !ver.Certifies() {
		t.Errorf("ladder identity not certified: %s", ver.Details)
	}
}

// Outside the rule: a pole at one of the letters is rule (c), three symbols and higher weights decline.
func TestLogPolylogPolarizationDeclines(t *testing.T) {
	for _, expr := range []string{
		"log(x)^2*log(x+1)/(x-5)",
		"log(x)*log(x+1)*log(x+2)/(x-5)",
		"log(x)*log(1-x^2)/(x-5)",
	} {
		if answer, ok := lpRun(t, expr, nil); ok {
			t.Errorf("%s: expected decline, got %s", expr, answer)
		}
	}
}
