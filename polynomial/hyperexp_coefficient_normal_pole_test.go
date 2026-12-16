package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-s8fvi: the Theorem 5.9.1 obstruction over a logarithm or exponential below the
// top exponential is published after an independent recheck of one Laurent coefficient equation
// (hyperexp_coefficient_normal_pole.go).
func TestHyperexpCoefficientNormalPoleShippeds8fvi(t *testing.T) {
	proof := []string{"Theorem 5.9.1", "Theorem 4.4.2(i)", "simple pole at the normal factor"}
	requireProvedVerdict(t, []gapVerdictCase{
		{"exp(exp(x))/log(x)", proof, "normal pole below exp(x)"},
		{"exp(exp(x))/(x+log(x))", proof, "translated pole below exp(x)"},
		{"exp(x)/log(x)", proof, "the reported case: Dv + v = 1/log(x)"},
		{"exp(x)/(log(x)-1)", proof, "shifted normal pole log(x) = 1"},
		{"exp(x)/(1+log(x)^2)", proof, "irreducible quadratic pole in log(x)"},
		{"exp(2*x)/log(x)", proof, "another rate"},
		{"exp(x)/(x*log(x))", proof, "a cofactor in x at the pole"},
		{"exp(2*x)/log(x)+exp(x)/log(x)", proof, "two Laurent coefficients"},
		{"exp(x)/(log(x)+x)", proof, "a pole log(x) + x that also involves x"},
	})
}

// The recheck replaces only "Undecided": elementary integrals of the same shape keep their answers,
// and an integrand that is elementary at a value of a locally constant log difference never gets a
// negative verdict.
func TestHyperexpCoefficientNormalPoleKeepsAnswerss8fvi(t *testing.T) {
	for _, tc := range []struct{ integrand, want string }{
		{"(x*log(x)-1)*exp(x)/(x*log(x)^2)", "exp(x) / log(x)"},
		{"exp(x)*(1/log(x) - 1/(x*log(x)^2))", "exp(x) / log(x)"},
		{"exp(exp(x))*(exp(x)*log(x)-1/x)/log(x)^2", "exp(exp(x))"},
		{"x^x*(log(x)+1)", "x^x"},
	} {
		got, err := IntegrateString(tc.integrand, "x")
		if err != nil {
			t.Errorf("%s: %v", tc.integrand, err)
			continue
		}
		if !strings.Contains(got, tc.want) || isNonElementaryOutputString(got) {
			t.Errorf("%s: got %q, want an answer containing %q", tc.integrand, got, tc.want)
		}
	}
	got, err := IntegrateString("x^x*(log(x^2)/2+1)", "x")
	if err != nil {
		t.Fatalf("x^x*(log(x^2)/2+1): %v", err)
	}
	if got == nonElementaryText {
		t.Errorf("x^x*(log(x^2)/2+1): got %q; it has the primitive x^x where log(x^2) = 2*log(x), so no negative verdict", got)
	}
}

// The local obstruction needs a SIMPLE pole at a NORMAL factor where f is regular. A double pole, a
// special factor or a pole of f decline.
func TestSimpleNormalPoleWhereRegulars8fvi(t *testing.T) {
	poly := func(text string) *PolyMV {
		t.Helper()
		p, err := parseStandalonePolyMV(text, "x")
		if err != nil {
			t.Fatalf("parse %q: %v", text, err)
		}
		return p
	}
	logField := NewDifferentialField("x")
	if err := logField.AddLogExtension(NewRationalFunc(NewPolyVar("x"), polyOne), "t1"); err != nil {
		t.Fatalf("log extension: %v", err)
	}
	expField := NewDifferentialField("x")
	if err := expField.AddExpExtension(NewRationalFunc(NewPolyVar("x"), polyOne), "t1"); err != nil {
		t.Fatalf("exp extension: %v", err)
	}
	for _, tc := range []struct {
		field          *DifferentialField
		num, den, fDen string
		want           bool
		note           string
	}{
		{logField, "1", "t1", "1", true, "simple pole at log(x) = 0"},
		{logField, "1", "t1^2", "1", false, "double pole: orders <= -2 are reachable"},
		{logField, "1", "t1^2*(t1-1)", "1", true, "a simple pole beside a double one"},
		{logField, "t1", "t1-2", "1", true, "a pole with a nonzero numerator"},
		{logField, "1", "t1", "t1", false, "f has a pole at the same factor"},
		{logField, "1", "x*t1+1", "1", true, "a normal pole whose coefficients involve x"},
		{logField, "x", "1", "1", false, "no pole in t1"},
		{expField, "1", "t1", "1", false, "t1 = exp(x) is special: t1 | D(t1)"},
		{expField, "1", "t1+1", "1", true, "exp(x) + 1 is normal"},
		{expField, "1", "t1*(t1+1)", "1", true, "the normal factor beside the special one"},
	} {
		a := NewRationalFunc(poly(tc.num), poly(tc.den))
		f := NewRationalFunc(polyOne, poly(tc.fDen))
		_, got := simpleNormalPoleWhereRegular(a, f, "t1", tc.field.DerivOp)
		if got != tc.want {
			t.Errorf("%s/(%s) with f = 1/(%s) (%s): got %v, want %v", tc.num, tc.den, tc.fDen, tc.note, got, tc.want)
		}
	}
}
