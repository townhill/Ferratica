package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

// Ferratica-2w6kl: the derivative of a product of radicals written over one denominator
// is a single monomial term g_e*y^e of the compositum, and B*y^e is its antiderivative when
// D(B) + f_e*B = g_e has a solution B in the field below the radicals (Trager App. A.1 with
// RischDE). The combined fraction returned Undecided while the same derivative written as a sum
// was integrated.

// wantSuccess is false for the parametric row: its answer is the same exact term, but the public
// status of a parametric radical answer is decided by the rendered sweep, not by this step.
func check2w6klAnswer(t *testing.T, expr string, params []string, wantSuccess bool) {
	t.Helper()
	outcome, err := integrateStringOutcome(expr, "x", params, AlgebraicLogDisplayExplicit)
	if err != nil {
		t.Errorf("%s: %v", expr, err)
		return
	}
	if (wantSuccess && outcome.Status != IntegrationStatusSuccess) || outcome.Formatted == UndecidedIntegralText || isNonElementaryOutputString(outcome.Formatted) {
		t.Errorf("%s: status %s, answer %q; want the antiderivative", expr, outcome.Status, outcome.Formatted)
		return
	}
	env := map[string]complex128{"a": 1.3, "b": 0.6}
	var xs []complex128
	for k := 1; k <= 9; k++ {
		xs = append(xs, complex(float64(k)*0.31+0.207, 0))
	}
	v, err := verifyByComplexADAtRealAxis(outcome.Formatted, expr, "x", env, xs)
	if err != nil || v.checked < len(xs)/2 || v.worst > 1e-7 {
		t.Errorf("%s: answer %s: real-axis check err=%v checked=%d worst=%.3g", expr, outcome.Formatted, err, v.checked, v.worst)
	}
}

// Radicands in K(x): the general-index compositum split takes the exact term before it descends
// to the degree-L radical field.
func TestTwoRadicalExactDifferentialOverRationalBase2w6kl(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params []string
	}{
		// D(sqrt(x^2+1)*cbrt(x^3+x+1)), the reported fraction, and the same as a sum.
		{"((3*x^2+1)*(1+x^2)+3*x*(x^3+x+1))/(3*sqrt(x^2+1)*(x^3+x+1)^(2/3))", nil},
		{"x*(x^3+x+1)^(1/3)/sqrt(x^2+1) + (3*x^2+1)*sqrt(x^2+1)/(3*(x^3+x+1)^(2/3))", nil},
		// With a rational term alongside (the g_0 component).
		{"((3*x^2+1)*(1+x^2)+3*x*(x^3+x+1))/(3*sqrt(x^2+1)*(x^3+x+1)^(2/3)) + 1/x", nil},
		// D(sqrt(x+1)*cbrt(x^2+2)).
		{"(3*(x^2+2)+4*x*(x+1))/(6*sqrt(x+1)*(x^2+2)^(2/3))", nil},
		// D(x*sqrt(x+2)*cbrt(x^2+x+3)): a nonconstant B.
		{"sqrt(x+2)*(x^2+x+3)^(1/3) + x*(x^2+x+3)^(1/3)/(2*sqrt(x+2)) + x*(2*x+1)*sqrt(x+2)/(3*(x^2+x+3)^(2/3))", nil},
		// D(cbrt(x+1)*(x^2+3)^(1/4)): indices 3 and 4.
		{"(4*(x^2+3)+6*x*(x+1))/(12*(x+1)^(2/3)*(x^2+3)^(3/4))", nil},
		// A parameter in a radicand: D(sqrt(x^2+a)*cbrt(x^3+x+1)).
		{"(3*x*(x^3+x+1)+(3*x^2+1)*(x^2+a))/(3*sqrt(x^2+a)*(x^3+x+1)^(2/3))", []string{"a"}},
	} {
		check2w6klAnswer(t, tc.expr, tc.params, len(tc.params) == 0)
	}
}

// Radicands in a transcendental tower (exp, log, tan): integrate_radical_tower_exact_terms.go.
func TestTwoRadicalExactDifferentialOverTower2w6kl(t *testing.T) {
	for _, expr := range []string{
		// The report's example: A = 1+x+exp(x), B = x^2+log(x), D(sqrt(A)*B^(1/3)).
		"(3*(1+exp(x))*(x^2+log(x))+2*(1+x+exp(x))*(2*x+1/x))/(6*sqrt(1+x+exp(x))*(x^2+log(x))^(2/3))",
		// With a term of the field below the radicals.
		"(3*(1+exp(x))*(x^2+log(x))+2*(1+x+exp(x))*(2*x+1/x))/(6*sqrt(1+x+exp(x))*(x^2+log(x))^(2/3)) + log(x)",
		// D(sqrt(1+x^2)*sqrt(1+log(x))).
		"(x*(1+log(x))+(1+x^2)/(2*x))/(sqrt(1+x^2)*sqrt(1+log(x)))",
		// D(sqrt(2+sin(x))*sqrt(1+log(x))).
		"(cos(x)*(1+log(x))+(2+sin(x))/x)/(2*sqrt(2+sin(x))*sqrt(1+log(x)))",
		// D((1+exp(x))^(1/3)*(x+log(x))^(1/3)).
		"(exp(x)*(x+log(x))+(1+exp(x))*(1+1/x))/(3*(1+exp(x))^(2/3)*(x+log(x))^(2/3))",
	} {
		check2w6klAnswer(t, expr, nil, true)
	}
}

// A monomial term with no B decides nothing: no answer, and never a verdict from this step.
func TestTwoRadicalNonExactTermsStayUndecided2w6kl(t *testing.T) {
	for _, expr := range []string{
		"sqrt(x^2+1)*(x^3+x+1)^(1/3)",
		"(x^3+x+1)^(1/3)/sqrt(x^2+1)",
		"sqrt(1+x+exp(x))*(x^2+log(x))^(1/3)",
		// One wrong coefficient in the exact differential of sqrt(2+sin(x))*sqrt(1+log(x)).
		"(cos(x)*(1+log(x))+2*(2+sin(x))/x)/(2*sqrt(2+sin(x))*sqrt(1+log(x)))",
	} {
		outcome, err := integrateStringOutcome(expr, "x", nil, AlgebraicLogDisplayExplicit)
		if err != nil {
			continue // a decline
		}
		if outcome.Semantics == IntegrationSemanticProvedNonElementary {
			t.Errorf("%s: proved non-elementary; the exact-term step proves nothing", expr)
		}
		if outcome.Status == IntegrationStatusSuccess && !strings.Contains(outcome.Formatted, "Appell") && !strings.Contains(outcome.Formatted, "Hypergeometric") {
			t.Errorf("%s: unexpected elementary answer %q", expr, outcome.Formatted)
		}
	}
}

// The step itself: B' + (Q'/(L*Q))*B = C over K(x).
func TestRadicalCompositumExactTerm2w6kl(t *testing.T) {
	x := NewPolyOverFieldVar("x")
	one := NewPolyOverFieldConst(rationalOne)
	Q := x.Mul(x).Add(one) // v^3 = x^2 + 1
	xRF := NewRationalFunc(NewPolyVar("x"), polyOne)
	q := xRF.Mul(xRF).Add(rationalOne)
	// D(x*v) = (1 + 2*x^2/(3*(x^2+1)))*v.
	C := rationalOne.Add(xRF.Mul(xRF).Mul(NewRationalConst(big.NewRat(2, 3))).Div(q)).Simplify()
	res := radicalCompositumExactTerm(C, Q, 3, "v", "x", nil, false, NoOpTracer{})
	if res == nil || !res.IsElementary {
		t.Fatalf("D(x*v) was not recognised as an exact term")
	}
	if got := coeffAtPolyOverField(res.RationalPartNum, 1); got == nil || !got.Sub(xRF).Simplify().IsZero() {
		t.Errorf("B = %v, want x", got)
	}
	// INT v dx with v^3 = x^2+1 has no B in K(x).
	if res := radicalCompositumExactTerm(rationalOne, Q, 3, "v", "x", nil, false, NoOpTracer{}); res != nil {
		t.Errorf("INT (x^2+1)^(1/3) dx: got an exact term, want a decline")
	}
}
