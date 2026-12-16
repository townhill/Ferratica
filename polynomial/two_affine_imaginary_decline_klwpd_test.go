package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-klwpd: the affine-sqrt-product and two-affine Mobius rationalizations integrate their
// rational image with i as a free symbol; on sqrt(x)*sqrt(a+i*a*x)/(1+x^2) they shipped a root sum whose
// constant term -i^3-i vanishes at i^2 = -1 (RUBI 4.3.2.1 rows 187, 211, 771 read DIFFER through the
// tangent chart). Both now decline on integrands that mention i, and the exact core (lowest terms and
// squarefree partial fractions over Q(i)) answers.
func TestTwoAffineRationalizationsDeclineImaginaryUnitKlwpd(t *testing.T) {
	for _, integrand := range []string{"sqrt(x)*sqrt(a+i*a*x)/(1+x^2)", "sqrt(x)*sqrt(1+i*x)", "sqrt(2+i*x)/sqrt(x)"} {
		parsed, _ := parser.Parse(integrand)
		// The Mobius rationalization now integrates its image over Q(i) (integrateRationalImageOverConstantField):
		// when it answers, the answer must verify with i = sqrt(-1).
		if got, ok := tryIntegrateTwoAffinePowerMobius(parsed, "x", false); ok {
			if v := verifyRenderedAnswerNumeric(integrand, got, "x"); v != renderedMatch {
				t.Fatalf("%s: Mobius answer %q does not verify (%v)", integrand, got, v)
			}
		}
		if _, ok := tryIntegrateAffineSqrtProductSymbolic(parsed, "x"); ok {
			t.Fatalf("%s: the affine sqrt product rationalization must decline on an integrand with i", integrand)
		}
	}
	for _, tc := range []struct{ expr, rubi string }{
		{"sqrt(tan(c+d*x))*sqrt(a+i*a*tan(c+d*x))", "-2*(-1)^(3/4)*arctan((-1)^(3/4)*sqrt(a)*sqrt(tan(c+d*x))/sqrt(a+i*a*tan(c+d*x)))*sqrt(a)/d+(-1-i)*atanh((1+i)*sqrt(a)*sqrt(tan(c+d*x))/sqrt(a+i*a*tan(c+d*x)))*sqrt(a)/d"},
		{"tan(c+d*x)^(3/2)/sqrt(a+i*a*tan(c+d*x))", "-2*(-1)^(1/4)*arctan((-1)^(3/4)*sqrt(a)*sqrt(tan(c+d*x))/sqrt(a+i*a*tan(c+d*x)))/(d*sqrt(a))+(-1/2+1/2*i)*atanh((1+i)*sqrt(a)*sqrt(tan(c+d*x))/sqrt(a+i*a*tan(c+d*x)))/(d*sqrt(a))-sqrt(tan(c+d*x))/(d*sqrt(a+i*a*tan(c+d*x)))"},
		{"1/(cot(c+d*x)^(3/2)*sqrt(a+i*a*tan(c+d*x)))", "-2*(-1)^(1/4)*arctan((-1)^(3/4)*sqrt(a)*sqrt(tan(c+d*x))/sqrt(a+i*a*tan(c+d*x)))*sqrt(cot(c+d*x))*sqrt(tan(c+d*x))/(d*sqrt(a))+(-1/2+1/2*i)*atanh((1+i)*sqrt(a)*sqrt(tan(c+d*x))/sqrt(a+i*a*tan(c+d*x)))*sqrt(cot(c+d*x))*sqrt(tan(c+d*x))/(d*sqrt(a))+(-1)/(d*sqrt(cot(c+d*x))*sqrt(a+i*a*tan(c+d*x)))"},
	} {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateStringWithParams(tc.expr, "x", []string{"a", "c", "d"})
			if err != nil || strings.TrimSpace(got) == "" || isNonElementaryOutputString(got) {
				t.Fatalf("%s: expected an elementary answer, got %q (err %v)", tc.expr, got, err)
			}
			if !RubiResultEquivalent(tc.expr, "x", got, tc.rubi) {
				t.Fatalf("%s: answer %q is not equivalent to RUBI's %q", tc.expr, got, tc.rubi)
			}
		})
	}
}

// The Mobius image of sqrt(u)/((a+i*a*u)^(5/2)*(1+u^2)) has a denominator whose leading coefficient
// (i^2+1)*a^2*D vanishes modulo i^2+1; the base case now takes the K-presentation when reduction changes a
// degree (imaginaryDecompositionNeeded). RUBI 4.3.3.1 rows 191, 562 and 4.3.2.1 rows 1145, 1158 timed out.
func TestTwoAffineMobiusOverImaginaryUnitRowsKlwpd(t *testing.T) {
	for _, tc := range []struct {
		expr, rubi string
		params     []string
	}{
		{"(c+d*tan(e+f*x))^(3/2)/sqrt(a+i*a*tan(e+f*x))", "2*(-1)^(3/4)*d^(3/2)*atanh((-1)^(3/4)*sqrt(d)*sqrt(a+i*a*tan(e+f*x))/(sqrt(a)*sqrt(c+d*tan(e+f*x))))/(f*sqrt(a))-i*(c-i*d)^(3/2)*atanh(sqrt(2)*sqrt(a)*sqrt(c+d*tan(e+f*x))/(sqrt(c-i*d)*sqrt(a+i*a*tan(e+f*x))))/(f*sqrt(2)*sqrt(a))+(i*c-d)*sqrt(c+d*tan(e+f*x))/(f*sqrt(a+i*a*tan(e+f*x)))", []string{"a", "c", "d", "e", "f"}},
		{"1/(sqrt(c+d*tan(e+f*x))*(a+i*a*tan(e+f*x))^(3/2))", "-1/2*i*atanh(sqrt(2)*sqrt(a)*sqrt(c+d*tan(e+f*x))/(sqrt(c-i*d)*sqrt(a+i*a*tan(e+f*x))))/(a^(3/2)*f*sqrt(2)*sqrt(c-i*d))+1/6*(3*i*c-7*d)*sqrt(c+d*tan(e+f*x))/(a*(c+i*d)^2*f*sqrt(a+i*a*tan(e+f*x)))-1/3*sqrt(c+d*tan(e+f*x))/((i*c-d)*f*(a+i*a*tan(e+f*x))^(3/2))", []string{"a", "c", "d", "e", "f"}},
		{"sqrt(tan(c+d*x))*(A+B*tan(c+d*x))/(a+i*a*tan(c+d*x))^(5/2)", "(-1/8-1/8*i)*(A-i*B)*atanh((1+i)*sqrt(a)*sqrt(tan(c+d*x))/sqrt(a+i*a*tan(c+d*x)))/(a^(5/2)*d)-1/60*(3*i*A-13*B)*sqrt(tan(c+d*x))/(a^2*d*sqrt(a+i*a*tan(c+d*x)))+1/5*(i*A-B)*sqrt(tan(c+d*x))/(d*(a+i*a*tan(c+d*x))^(5/2))+1/30*(3*i*A+7*B)*sqrt(tan(c+d*x))/(a*d*(a+i*a*tan(c+d*x))^(3/2))", []string{"A", "B", "a", "c", "d"}},
		{"sqrt(cot(c+d*x))*(A+B*tan(c+d*x))/(a+i*a*tan(c+d*x))^(5/2)", "(1/8-1/8*i)*(A-i*B)*atanh((1+i)*sqrt(a)*sqrt(tan(c+d*x))/sqrt(a+i*a*tan(c+d*x)))*sqrt(cot(c+d*x))*sqrt(tan(c+d*x))/(a^(5/2)*d)+1/60*(67*A-3*i*B)/(a^2*d*sqrt(cot(c+d*x))*sqrt(a+i*a*tan(c+d*x)))+1/5*(A+i*B)/(d*sqrt(cot(c+d*x))*(a+i*a*tan(c+d*x))^(5/2))+1/30*(13*A+3*i*B)/(a*d*sqrt(cot(c+d*x))*(a+i*a*tan(c+d*x))^(3/2))", []string{"A", "B", "a", "c", "d"}},
	} {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateStringWithParams(tc.expr, "x", tc.params)
			if err != nil || strings.TrimSpace(got) == "" || isNonElementaryOutputString(got) {
				t.Fatalf("%s: expected an elementary answer, got %q (err %v)", tc.expr, got, err)
			}
			if !RubiResultEquivalent(tc.expr, "x", got, tc.rubi) {
				t.Fatalf("%s: answer %q is not equivalent to RUBI's %q", tc.expr, got, tc.rubi)
			}
		})
	}
}

// The Mobius image over Q(i) is integrated piece by piece in the parameters that enter it linearly
// (integrateRationalImageOverConstantField): row 161 took 105 s whole, rows 169, 191 and 192 ran into the
// 120 s screen cap; split, each takes about half a second (RUBI 4.3.3.1; Ferratica-klwpd).
func TestTwoAffineMobiusParameterSplitKlwpd(t *testing.T) {
	abacd := []string{"A", "B", "a", "c", "d"}
	runTangentChartMergeRows(t, []tangentChartRow{
		{expr: "sqrt(tan(c+d*x))*(a+i*a*tan(c+d*x))^(3/2)*(A+B*tan(c+d*x))", params: abacd,
			rubi: "-1/4*(-1)^(3/4)*a^(3/2)*(12*A-11*i*B)*arctan((-1)^(3/4)*sqrt(a)*sqrt(tan(c+d*x))/sqrt(a+i*a*tan(c+d*x)))/d+(-2-2*i)*a^(3/2)*(A-i*B)*atanh((1+i)*sqrt(a)*sqrt(tan(c+d*x))/sqrt(a+i*a*tan(c+d*x)))/d+1/4*a*(4*i*A+5*B)*sqrt(tan(c+d*x))*sqrt(a+i*a*tan(c+d*x))/d+1/2*i*a*B*sqrt(a+i*a*tan(c+d*x))*tan(c+d*x)^(3/2)/d"},
		{expr: "sqrt(tan(c+d*x))*(a+i*a*tan(c+d*x))^(5/2)*(A+B*tan(c+d*x))", params: abacd,
			rubi: "-1/8*(-1)^(3/4)*a^(5/2)*(46*A-45*i*B)*arctan((-1)^(3/4)*sqrt(a)*sqrt(tan(c+d*x))/sqrt(a+i*a*tan(c+d*x)))/d+(-4-4*i)*a^(5/2)*(A-i*B)*atanh((1+i)*sqrt(a)*sqrt(tan(c+d*x))/sqrt(a+i*a*tan(c+d*x)))/d+1/8*a^2*(18*i*A+19*B)*sqrt(tan(c+d*x))*sqrt(a+i*a*tan(c+d*x))/d-1/4*a^2*(2*A-3*i*B)*sqrt(a+i*a*tan(c+d*x))*tan(c+d*x)^(3/2)/d+1/3*i*a*B*tan(c+d*x)^(3/2)*(a+i*a*tan(c+d*x))^(3/2)/d"},
		// Variations: numeric slopes.
		{expr: "(A+B*tan(3*x))*sqrt(tan(3*x))/sqrt(a+i*a*tan(3*x))", params: []string{"A", "B", "a"}},
		{expr: "sqrt(tan(x))*(A+B*tan(x))/(a+i*a*tan(x))^(3/2)", params: []string{"A", "B", "a"}},
	})
}

func TestRationalImageOverConstantFieldParameterSplitKlwpd(t *testing.T) {
	for _, image := range []string{
		"(A+B*u)/((u-i)^2*(u^2+2))",
		"(A*u^2+B)/((1+i*u)^3*(u+3))",
	} {
		got, ok := integrateRationalImageOverConstantField(image, "u")
		if !ok || !strings.Contains(got, "A") || !strings.Contains(got, "B") {
			t.Fatalf("%s: expected an answer in A and B, got %q (ok %v)", image, got, ok)
		}
		if v := verifyRenderedAnswerNumeric(image, got, "u"); v != renderedMatch {
			t.Fatalf("%s: numeric verification gave %v for %q", image, v, got)
		}
	}
}
