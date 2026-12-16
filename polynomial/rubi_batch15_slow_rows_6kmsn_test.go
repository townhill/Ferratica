package polynomial

// RUBI batch 15 rows that ran past 150 s (Ferratica-6kmsn), end to end, with their
// neighbours. x^m*(a+i*a*sinh(c+d*x))^(5/2): phase 4's field-path solve over Q(a, d)(i) swelled
// without bound (parallel_risch_field_solve_budget_6kmsn_test.go pins the solve). The arcsin row:
// the residue orbit kept a parametric content, and every quotient after it swelled
// (algebraic/residue_factor_content_6kmsn_test.go pins the content removal). Each row takes tens of
// seconds, so they are opt-in.

import (
	"os"
	"testing"
)

func TestRubiBatch15SlowRows6kmsn(t *testing.T) {
	if os.Getenv("BL_SLOW_TESTS") != "1" {
		t.Skip("slow; set BL_SLOW_TESTS=1")
	}
	rows := []struct {
		integrand, expected string
		params              []string
	}{
		{"x^3*(a+i*a*sinh(c+d*x))^(5/2)", "-265216/1125*a^2*sqrt(a+i*a*sinh(c+d*x))/d^4-128/5*a^2*x^2*sqrt(a+i*a*sinh(c+d*x))/d^2-17408/3375*a^2*cosh(1/4*i*pi+1/2*c+1/2*d*x)^2*sqrt(a+i*a*sinh(c+d*x))/d^4-64/15*a^2*x^2*cosh(1/4*i*pi+1/2*c+1/2*d*x)^2*sqrt(a+i*a*sinh(c+d*x))/d^2-384/625*a^2*cosh(1/4*i*pi+1/2*c+1/2*d*x)^4*sqrt(a+i*a*sinh(c+d*x))/d^4-48/25*a^2*x^2*cosh(1/4*i*pi+1/2*c+1/2*d*x)^4*sqrt(a+i*a*sinh(c+d*x))/d^2+8704/1125*a^2*x*cosh(1/4*i*pi+1/2*c+1/2*d*x)*sinh(1/4*i*pi+1/2*c+1/2*d*x)*sqrt(a+i*a*sinh(c+d*x))/d^3+32/15*a^2*x^3*cosh(1/4*i*pi+1/2*c+1/2*d*x)*sinh(1/4*i*pi+1/2*c+1/2*d*x)*sqrt(a+i*a*sinh(c+d*x))/d+192/125*a^2*x*cosh(1/4*i*pi+1/2*c+1/2*d*x)^3*sinh(1/4*i*pi+1/2*c+1/2*d*x)*sqrt(a+i*a*sinh(c+d*x))/d^3+8/5*a^2*x^3*cosh(1/4*i*pi+1/2*c+1/2*d*x)^3*sinh(1/4*i*pi+1/2*c+1/2*d*x)*sqrt(a+i*a*sinh(c+d*x))/d+132608/1125*a^2*x*sqrt(a+i*a*sinh(c+d*x))*tanh(1/4*i*pi+1/2*c+1/2*d*x)/d^3+64/15*a^2*x^3*sqrt(a+i*a*sinh(c+d*x))*tanh(1/4*i*pi+1/2*c+1/2*d*x)/d", []string{"a", "c", "d"}},
		{"x^2*(a+i*a*sinh(c+d*x))^(5/2)", "-256/15*a^2*x*sqrt(a+i*a*sinh(c+d*x))/d^2-128/45*a^2*x*cosh(1/4*i*pi+1/2*c+1/2*d*x)^2*sqrt(a+i*a*sinh(c+d*x))/d^2-32/25*a^2*x*cosh(1/4*i*pi+1/2*c+1/2*d*x)^4*sqrt(a+i*a*sinh(c+d*x))/d^2+32/15*a^2*x^2*cosh(1/4*i*pi+1/2*c+1/2*d*x)*sinh(1/4*i*pi+1/2*c+1/2*d*x)*sqrt(a+i*a*sinh(c+d*x))/d+8/5*a^2*x^2*cosh(1/4*i*pi+1/2*c+1/2*d*x)^3*sinh(1/4*i*pi+1/2*c+1/2*d*x)*sqrt(a+i*a*sinh(c+d*x))/d+9536/225*a^2*sqrt(a+i*a*sinh(c+d*x))*tanh(1/4*i*pi+1/2*c+1/2*d*x)/d^3+64/15*a^2*x^2*sqrt(a+i*a*sinh(c+d*x))*tanh(1/4*i*pi+1/2*c+1/2*d*x)/d+2432/675*a^2*sinh(1/4*i*pi+1/2*c+1/2*d*x)^2*sqrt(a+i*a*sinh(c+d*x))*tanh(1/4*i*pi+1/2*c+1/2*d*x)/d^3+64/125*a^2*sinh(1/4*i*pi+1/2*c+1/2*d*x)^4*sqrt(a+i*a*sinh(c+d*x))*tanh(1/4*i*pi+1/2*c+1/2*d*x)/d^3", []string{"a", "c", "d"}},
		{"(f+g*x)*(a+b*arcsin(c*x))/(d+e*x)^4", "-1/3*(e*f-d*g)*(a+b*arcsin(c*x))/(e^2*(d+e*x)^3)-1/2*g*(a+b*arcsin(c*x))/(e^2*(d+e*x)^2)+1/6*b*c^3*(e^2*(e*f-4*d*g)+c^2*d^2*(2*e*f+d*g))*arctan((e+c^2*d*x)/(sqrt(c^2*d^2-e^2)*sqrt(1-c^2*x^2)))/(e^2*(c^2*d^2-e^2)^(5/2))+1/6*b*c*(e*f-d*g)*sqrt(1-c^2*x^2)/(e*(c^2*d^2-e^2)*(d+e*x)^2)+1/2*b*c*(c^2*d*f-e*g)*sqrt(1-c^2*x^2)/((c^2*d^2-e^2)^2*(d+e*x))", []string{"a", "b", "c", "d", "e", "f", "g"}},
		{"(f+g*x)*(a+b*arcsin(c*x))/(d+e*x)^3", "1/2*b*g^2*arcsin(c*x)/(e^2*(e*f-d*g))-1/2*(f+g*x)^2*(a+b*arcsin(c*x))/((e*f-d*g)*(d+e*x)^2)-1/2*b*c*(2*e^2*g-c^2*d*(e*f+d*g))*arctan((e+c^2*d*x)/(sqrt(c^2*d^2-e^2)*sqrt(1-c^2*x^2)))/(e^2*(c^2*d^2-e^2)^(3/2))+1/2*b*c*(e*f-d*g)*sqrt(1-c^2*x^2)/(e*(c^2*d^2-e^2)*(d+e*x))", []string{"a", "b", "c", "d", "e", "f", "g"}},
		{"(f+g*x+h*x^2)*(a+b*arcsin(c*x))/(d+e*x)^4", "-1/3*(e^2*f-d*e*g+d^2*h)*(a+b*arcsin(c*x))/(e^3*(d+e*x)^3)-1/2*(e*g-2*d*h)*(a+b*arcsin(c*x))/(e^3*(d+e*x)^2)-h*(a+b*arcsin(c*x))/(e^3*(d+e*x))+1/6*b*c*(6*e^4*h+c^2*e^2*(e^2*f-4*d*e*g-5*d^2*h)+c^4*d^2*(2*e^2*f+d*e*g+2*d^2*h))*arctan((e+c^2*d*x)/(sqrt(c^2*d^2-e^2)*sqrt(1-c^2*x^2)))/(e^3*(c^2*d^2-e^2)^(5/2))+1/6*b*c*(e^2*f-d*e*g+d^2*h)*sqrt(1-c^2*x^2)/(e^2*(c^2*d^2-e^2)*(d+e*x)^2)-1/2*b*c*(e^2*(e*g-2*d*h)-c^2*(d*e^2*f-d^3*h))*sqrt(1-c^2*x^2)/(e^2*(c^2*d^2-e^2)^2*(d+e*x))", []string{"a", "b", "c", "d", "e", "f", "g", "h"}},
	}
	for _, r := range rows {
		r := r
		t.Run(r.integrand, func(t *testing.T) {
			rubiBatch15Row(t, r.integrand, r.expected, r.params)
		})
	}
}
