package polynomial

import (
	"strings"
	"testing"
)

// RUBI 7.1.5 line 49: (d+e*x)^m*(a+b*asinh(c*x)) with a symbolic m was undecided (~20 s). The by-parts engine
// works in t = c*x, where the primitive of the power comes back as (c*d+t*e)*((d*c+t*e)/c)^m, and the binomial
// special-function builders refused the remainder (c*d+t*e)*((d*c+t*e)/c)^m/sqrt(1+t^2): a linear factor apart
// from the power, and a quotient base. sfbpMergeAffinePowers merges them exactly into (d + (e/c)*t)^(m+1)
// (integrate_affine_power_merge.go, Ferratica-69lb9), the linear-quadratic Appell F1.

const rubiB17AsinhAffinePowerRow = "(d+e*x)^m*(a+b*asinh(c*x))"

const rubiB17AsinhAffinePowerAnswer = "(d+e*x)^(1+m)*(a+b*asinh(c*x))/(e*(1+m))-b*c*(d+e*x)^(2+m)*AppellF1(2+m,1/2,1/2,3+m,(d+e*x)/(d-e/sqrt(-c^2)),(d+e*x)/(d+e/sqrt(-c^2)))*sqrt(1+(-d-e*x)/(d-e/sqrt(-c^2)))*sqrt(1+(-d-e*x)/(d+e/sqrt(-c^2)))/(e^2*(1+m)*(2+m)*sqrt(1+c^2*x^2))"

func TestRubiB17AsinhAffinePowerRow69lb9(t *testing.T) {
	params := []string{"a", "b", "c", "d", "e", "m"}
	answer, err := IntegrateStringWithParams(rubiB17AsinhAffinePowerRow, "x", params)
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(answer, "AppellF1(") {
		t.Fatalf("no Appell F1 function in %q", answer)
	}
	if ver := verifyHypergeometricAnswerByComplexAD(rubiB17AsinhAffinePowerRow, answer, "x"); !ver.Certifies() {
		t.Errorf("answer is not certified (%s): %s", ver.Details, answer)
	}
	// RubiResultEquivalent certifies the answer against the integrand; RUBI's own expression is certified too, so
	// the two differ by a locally constant function.
	if !RubiResultEquivalent(rubiB17AsinhAffinePowerRow, "x", answer, rubiB17AsinhAffinePowerAnswer) {
		t.Errorf("not equivalent to RUBI's answer: %s", answer)
	}
	if !verifyHypergeometricAnswerByComplexAD(rubiB17AsinhAffinePowerRow, rubiB17AsinhAffinePowerAnswer, "x").Certifies() {
		t.Errorf("RUBI's answer is not certified against the row")
	}
	if RubiResultEquivalent(rubiB17AsinhAffinePowerRow, "x", "(11/10)*("+answer+")", rubiB17AsinhAffinePowerAnswer) {
		t.Errorf("an 11/10 copy was accepted as equivalent to RUBI's answer")
	}
}

// The family: asinh and acosh, a shifted argument, numeric coefficients, the power in a denominator, and a
// rational multiple of m. Each answer is certified against its integrand, and an 11/10 copy is not.
func TestAsinhAcoshAffinePowerByParts69lb9(t *testing.T) {
	for _, row := range []struct {
		integrand string
		params    []string
	}{
		{"(d+e*x)^m*asinh(c*x)", []string{"c", "d", "e", "m"}},
		{"(d+e*x)^m*acosh(c*x)", []string{"c", "d", "e", "m"}},
		{"(d+e*x)^m*(a+b*acosh(c*x))", []string{"a", "b", "c", "d", "e", "m"}},
		{"(d+e*x)^m*(a+b*asinh(c*x+f))", []string{"a", "b", "c", "d", "e", "f", "m"}},
		{"(d+e*x)^m*(a+b*acosh(c*x+f))", []string{"a", "b", "c", "d", "e", "f", "m"}},
		{"(2+3*x)^m*asinh(5*x)", []string{"m"}},
		{"asinh(c*x)/(d+e*x)^m", []string{"c", "d", "e", "m"}},
		{"(d+e*x)^(m/2)*acosh(c*x)", []string{"c", "d", "e", "m"}},
	} {
		t.Run(row.integrand, func(t *testing.T) {
			answer, err := IntegrateStringWithParams(row.integrand, "x", row.params)
			if err != nil {
				t.Fatal(err)
			}
			if !strings.Contains(answer, "AppellF1(") {
				t.Fatalf("no Appell F1 function in %q", answer)
			}
			if ver := verifyHypergeometricAnswerByComplexAD(row.integrand, answer, "x"); !ver.Certifies() {
				t.Errorf("answer is not certified (%s): %s", ver.Details, answer)
			}
			if verifyHypergeometricAnswerByComplexAD(row.integrand, "(11/10)*("+answer+")", "x").Certifies() {
				t.Errorf("an 11/10 copy of the answer was certified")
			}
		})
	}
}

// Rows that must keep their old outcome: a natural power keeps its elementary answer, and the squared call, which
// RUBI leaves unintegrated (RUBI 7.1.5 line 29), declines instead of grinding on the Appell F1 remainder.
func TestAsinhAffinePowerControls69lb9(t *testing.T) {
	answer, err := IntegrateStringWithParams("(d+e*x)^2*asinh(c*x)", "x", []string{"c", "d", "e"})
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(answer, "AppellF1(") || strings.Contains(answer, "Hypergeometric") || !strings.Contains(answer, "log(") {
		t.Errorf("(d+e*x)^2*asinh(c*x): expected the elementary answer, got %s", answer)
	}
	squared, err := IntegrateStringWithParams("(d+e*x)^m*(a+b*asinh(c*x))^2", "x", []string{"a", "b", "c", "d", "e", "m"})
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(squared, "AppellF1(") {
		t.Errorf("(d+e*x)^m*(a+b*asinh(c*x))^2: unexpected answer %s", squared)
	}
}

// The merge itself: an integer power of a proportional linear factor goes into the symbolic power, and the base is
// respelled A + D*t; anything else is left alone.
func TestSfbpMergeAffinePowers69lb9(t *testing.T) {
	for _, row := range []struct {
		in, want string
	}{
		{"(((-c)*d - t*ee)*((d*c + t*ee)/c)^m)/sqrt(1 + 1*t^2)", "(-c)*(d + ee/c*t)^(m + 1)*(1 + 1*t^2)^(-1/2)"},
		{"((d*c + t*ee)/c)^(m+1)/(sqrt(t-1)*sqrt(t+1))", "(d + ee/c*t)^(m + 1)*(t - 1)^(-1/2)*(t + 1)^(-1/2)"},
		{"(2*d + 2*t*e)^3*(d + e*t)^m", "2^3*(d + e*t)^(m + 3)"},
		{"(d + e*t)^m/(3*d + 3*e*t)", "3^(-1)*(d + e*t)^(m - 1)"},
	} {
		e, ok := sfbpParse(row.in)
		if !ok {
			t.Fatalf("parse %s", row.in)
		}
		merged, okM := sfbpMergeAffinePowers(e, "t")
		if !okM {
			t.Errorf("%s: no merge", row.in)
			continue
		}
		if got := sfbpKey(merged); got != row.want {
			t.Errorf("%s: got %s, want %s", row.in, got, row.want)
		}
	}
	for _, in := range []string{
		"(d + e*t)^m/sqrt(1 + t^2)",           // already merged and spelled A + D*t
		"(d + e*t)^3*(f + e*t)/sqrt(1 + t^2)", // numeric power only
		"(f + g*t)*(d + e*t)^m",               // not proportional
		"sqrt(d + e*t)*(d + e*t)^m",           // a non-integer power of the linear factor
		"(d + e*t^2)^m*(d + e*t^2)",           // a quadratic base
		"(c*t)^m*t",                           // a scaled power, sfbpScaledPowerUnits's
	} {
		e, ok := sfbpParse(in)
		if !ok {
			t.Fatalf("parse %s", in)
		}
		if merged, okM := sfbpMergeAffinePowers(e, "t"); okM {
			t.Errorf("%s: merged to %s", in, sfbpKey(merged))
		}
	}
}

// The by-parts remainder of the row in t is answered by the binomial special-function builders after the merge,
// and the answer is certified against the remainder as written.
func TestSfbpSymbolicBinomialSpecialMergedRemainder69lb9(t *testing.T) {
	for _, in := range []string{
		"(((-c)*d - t*ee)*((d*c + t*ee)/c)^m)/sqrt(1 + 1*t^2)",
		"(((-c)*d - t*ee)*((d*c + t*ee)/c)^m)/(sqrt(t-1)*sqrt(t+1))",
	} {
		e, ok := sfbpParse(in)
		if !ok {
			t.Fatalf("parse %s", in)
		}
		answer, okA := sfbpSymbolicBinomialSpecial(e, "t")
		if !okA {
			t.Errorf("%s: declined", in)
			continue
		}
		if ver := verifyHypergeometricAnswerByComplexAD(in, answer, "t"); !ver.Certifies() {
			t.Errorf("%s: not certified (%s): %s", in, ver.Details, answer)
		}
		if verifyHypergeometricAnswerByComplexAD(in, "(11/10)*("+answer+")", "t").Certifies() {
			t.Errorf("%s: an 11/10 copy was certified", in)
		}
	}
}
