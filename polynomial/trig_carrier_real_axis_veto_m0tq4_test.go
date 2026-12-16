package polynomial

import (
	"testing"

	"ferratica/parser"
)

// Ferratica-m0tq4 (RUBI 4.6.7): a radicand negative for every real x puts the whole real line
// on the branch cut of the radical. The trig carrier route's u = tan image of sqrt(-1-csc(x)^2),
// sqrt(-(2u^2+1)/u^2)/(1+u^2) normalized to sqrt(-(2u^2+1))/u, gave an answer that is right on the
// open region its off-axis complex-AD samples lie in and exactly NEGATED on the real line; the
// service's final guard discarded it and printed Undecided, so the odd-parity chain never ran.

// m0tq4RealLineRows are integrands whose radicand is negative on the whole real line.
var m0tq4RealLineRows = []string{
	// the three RUBI rows
	"sqrt(-1-csc(x)^2)",
	"1/sqrt(-1-csc(x)^2)",
	"(-1-csc(x)^2)^(3/2)",
	// variations: coefficients, affine argument, cofactors, the sec/tan/cot mirrors
	"sqrt(-2-3*csc(2*x+1)^2)",
	"cot(x)^2*sqrt(-1-csc(x)^2)",
	"sqrt(-1-csc(x)^2)/sin(x)^2",
	"sqrt(-1-sec(x)^2)",
	"(-1-sec(x)^2)^(3/2)",
	"1/sqrt(-3-2*sec(x)^2)",
	"sqrt(-2-cot(x)^2)",
	"sqrt(-2-tan(x)^2)",
}

func TestCarrierRouteNeverShipsRealLineRefutedAnswer(t *testing.T) {
	rows := append([]string{"sqrt(1+csc(x)^2)", "sqrt(1-cot(x)^2)"}, m0tq4RealLineRows...)
	for _, integrand := range rows {
		t.Run(integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(integrand)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse: %v", errs)
			}
			answer, ok := tryIntegrateTrigOddCofactorSubstitution(parsed, "x")
			if !ok {
				return // a decline is fine: later routes answer
			}
			if realAxisRefutes(answer, integrand, "x", radicalTransportBindings(nil)) {
				t.Fatalf("carrier route shipped an answer refuted on the real line: %s", answer)
			}
		})
	}
}

func TestNegativeRadicandTrigRowsIntegrateOnTheRealLine(t *testing.T) {
	for _, integrand := range m0tq4RealLineRows {
		t.Run(integrand, func(t *testing.T) {
			answer, err := IntegrateString(integrand, "x")
			if err != nil {
				t.Fatalf("IntegrateString: %v", err)
			}
			if isNonElementaryOutputString(answer) || answer == UndecidedIntegralText {
				t.Fatalf("no answer: %q", answer)
			}
			if realAxisRefutes(answer, integrand, "x", radicalTransportBindings(nil)) {
				t.Fatalf("answer refuted on the real line: %s", answer)
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !v.Certifies() {
				t.Fatalf("complex AD does not certify the answer (%s): %s", v.Details, answer)
			}
			// Negative control: the real-axis oracle must see a sign error.
			if !realAxisRefutes("-("+answer+")", integrand, "x", radicalTransportBindings(nil)) {
				t.Fatalf("real-axis oracle did not refute the negated answer")
			}
		})
	}
}

// The known real-line-negated answer of the carrier route's tan chart: the oracle must refute it
// although the off-axis complex-AD check certifies it.
func TestRealAxisOracleRefutesOffAxisCertifiedNegation(t *testing.T) {
	integrand := "1/sqrt(-1-csc(x)^2)"
	wrong := "(-(((-1)/2)))/(1/2)*atanh((1*sqrt(tan(x)^2*((-1)/2*tan(x)^2 + 0*tan(x) + (-1)/4))/tan(x))/(1/2))"
	if !verifyHypergeometricAnswerByComplexAD(integrand, wrong, "x").Certifies() {
		t.Skip("complex AD no longer certifies the off-axis form; the control has lost its point")
	}
	if !realAxisRefutes(wrong, integrand, "x", radicalTransportBindings(nil)) {
		t.Fatalf("real-axis oracle accepts an answer negated on the whole real line")
	}
}

func TestCscRadicandOrdersCotChartFirst(t *testing.T) {
	cases := []struct {
		integrand string
		wantCot   bool
	}{
		{"sqrt(-1-csc(x)^2)", true},
		{"sqrt(a+b*csc(c+d*x)^2)", true},
		{"cot(x)^2*(a+b*csc(x)^2)^(3/2)", true},
		{"sqrt(a+b*sec(e+f*x)^2)", false},
		{"sqrt(a+b*sec(x)^2+c*csc(x)^2)", false},
		{"sqrt(tan(x)+csc(x)^2)", false},
	}
	for _, c := range cases {
		parsed, errs := parser.Parse(c.integrand)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("parse %q: %v", c.integrand, errs)
		}
		if got := oddParityPrefersCot(parsed, "x"); got != c.wantCot {
			t.Errorf("oddParityPrefersCot(%q) = %v, want %v", c.integrand, got, c.wantCot)
		}
	}
	parsed, _ := parser.Parse("sqrt(a+b*csch(x)^2)")
	if !oddParityPrefersCoth(parsed, "x") {
		t.Errorf("csch radicand does not order the coth chart first")
	}
}
