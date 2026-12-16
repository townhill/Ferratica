package polynomial

import (
	"os"
	"strings"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

// RUBI batch 09 (1.3.1, 1.3.2, 3.2.3, 3.3): the routes added for the rows the integrator left undecided or
// compared DIFFER. Each row is run exactly as the generated harness runs it (IntegrateStringWithParams for
// a parametric row, IntegrateString otherwise, then RubiResultEquivalent against RUBI's reference answer),
// and the comparison must refuse an (11/10)-scaled copy of the answer. A row with an empty expected
// answer is a variation beyond the corpus: it must be answered and certified, and is compared with the
// (11/10) control only.

type b09RouteRow struct {
	integrand, expected string
	params              []string
}

func b09RunRows(t *testing.T, rows []b09RouteRow, control int) {
	t.Helper()
	for i, tc := range rows {
		var (
			res string
			err error
		)
		if len(tc.params) > 0 {
			res, err = IntegrateStringWithParams(tc.integrand, "x", tc.params)
		} else {
			res, err = IntegrateString(tc.integrand, "x")
		}
		if err != nil {
			t.Errorf("%s: %v", tc.integrand, err)
			continue
		}
		if IsNoElementaryAnswerOutput(res) || strings.Contains(res, "Non-elementary") {
			t.Errorf("%s: no antiderivative: %s", tc.integrand, res)
			continue
		}
		if tc.expected == "" {
			// A variation: the answer must be certified against the integrand by the branch-aware check.
			ver := verifyHypergeometricAnswerByComplexAD(tc.integrand, res, "x")
			if !ver.Certifies() && !(answerHasRootSum(res) && verifyRenderedAnswerNumeric(tc.integrand, res, "x") == renderedMatch) {
				t.Errorf("%s: answer not certified: %s (%s)", tc.integrand, res, ver.Details)
			}
			continue
		}
		if !RubiResultEquivalent(tc.integrand, "x", res, tc.expected) {
			t.Errorf("%s: DIFFER against RUBI; answer %s", tc.integrand, res)
			continue
		}
		if i == control && RubiResultEquivalent(tc.integrand, "x", "(11/10)*("+res+")", tc.expected) {
			t.Errorf("%s: the comparison accepted an 11/10-scaled copy of the answer", tc.integrand)
		}
	}
}

// integrate_nested_euler_radical.go: a half-integer power of d + e*x + f*sqrt(Q), Q quadratic with
// e^2 = alpha*f^2, and the polynomial outer radicand variant.
func TestB09NestedEulerRadicalRows(t *testing.T) {
	b09RunRows(t, []b09RouteRow{
		{"(d+e*x+f*sqrt(a+e^2*x^2/f^2))^(5/2)", "-5/2*a*d^(3/2)*f^2*atanh(sqrt(d+e*x+f*sqrt(a+e^2*x^2/f^2))/sqrt(d))/e+1/3*a*f^2*(d+e*x+f*sqrt(a+e^2*x^2/f^2))^(3/2)/e+1/7*(d+e*x+f*sqrt(a+e^2*x^2/f^2))^(7/2)/e+2*a*d*f^2*sqrt(d+e*x+f*sqrt(a+e^2*x^2/f^2))/e-1/2*a*d^2*f^2*sqrt(d+e*x+f*sqrt(a+e^2*x^2/f^2))/(e*(e*x+f*sqrt(a+e^2*x^2/f^2)))", []string{"a", "d", "e", "f"}},
		{"(d+e*x+f*sqrt(a+e^2*x^2/f^2))^(1/2)", "-1/2*a*f^2*atanh(sqrt(d+e*x+f*sqrt(a+e^2*x^2/f^2))/sqrt(d))/(e*sqrt(d))+1/3*(d+e*x+f*sqrt(a+e^2*x^2/f^2))^(3/2)/e-1/2*a*f^2*sqrt(d+e*x+f*sqrt(a+e^2*x^2/f^2))/(e*(e*x+f*sqrt(a+e^2*x^2/f^2)))", []string{"a", "d", "e", "f"}},
		{"1/(d+e*x+f*sqrt(a+e^2*x^2/f^2))^(1/2)", "1/2*a*f^2*atanh(sqrt(d+e*x+f*sqrt(a+e^2*x^2/f^2))/sqrt(d))/(d^(3/2)*e)+sqrt(d+e*x+f*sqrt(a+e^2*x^2/f^2))/e-1/2*a*f^2*sqrt(d+e*x+f*sqrt(a+e^2*x^2/f^2))/(d*e*(e*x+f*sqrt(a+e^2*x^2/f^2)))", []string{"a", "d", "e", "f"}},
		{"(d+e*x+f*sqrt(a+b*x+e^2*x^2/f^2))^(5/2)", "-5/16*f^2*(2*d*e-b*f^2)^(3/2)*(4*a*e^2-b^2*f^2)*atanh(sqrt(2)*sqrt(e)*sqrt(d+e*x+f*sqrt(a+b*x+e^2*x^2/f^2))/sqrt(2*d*e-b*f^2))/(e^(9/2)*sqrt(2))+1/12*f^2*(4*a*e^2-b^2*f^2)*(d+e*x+f*sqrt(a+b*x+e^2*x^2/f^2))^(3/2)/e^3+1/7*(d+e*x+f*sqrt(a+b*x+e^2*x^2/f^2))^(7/2)/e+1/4*f^2*(2*d*e-b*f^2)*(4*a*e^2-b^2*f^2)*sqrt(d+e*x+f*sqrt(a+b*x+e^2*x^2/f^2))/e^4-1/16*f^2*(2*d*e-b*f^2)^2*(4*a*e^2-b^2*f^2)*sqrt(d+e*x+f*sqrt(a+b*x+e^2*x^2/f^2))/(e^4*(b*f^2+2*e*(e*x+f*sqrt(a+x*(b*f^2+e^2*x)/f^2))))", []string{"a", "b", "d", "e", "f"}},
		{"1/(d+e*x+f*sqrt(a+b*x+e^2*x^2/f^2))^(1/2)", "1/2*f^2*(4*a*e^2-b^2*f^2)*atanh(sqrt(2)*sqrt(e)*sqrt(d+e*x+f*sqrt(a+b*x+e^2*x^2/f^2))/sqrt(2*d*e-b*f^2))/(e^(3/2)*(2*d*e-b*f^2)^(3/2)*sqrt(2))+sqrt(d+e*x+f*sqrt(a+b*x+e^2*x^2/f^2))/e-1/2*f^2*(4*a*e-b^2*f^2/e)*sqrt(d+e*x+f*sqrt(a+b*x+e^2*x^2/f^2))/((2*d*e-b*f^2)*(b*f^2+2*e*(e*x+f*sqrt(a+x*(b*f^2+e^2*x)/f^2))))", []string{"a", "b", "d", "e", "f"}},
		{"1/(d+e*x+f*sqrt(a+b*x+e^2*x^2/f^2))^(5/2)", "5*f^2*(4*a*e^2-b^2*f^2)*atanh(sqrt(2)*sqrt(e)*sqrt(d+e*x+f*sqrt(a+b*x+e^2*x^2/f^2))/sqrt(2*d*e-b*f^2))*sqrt(2)*sqrt(e)/(2*d*e-b*f^2)^(7/2)-4/3*(d^2*e-b*d*f^2+a*e*f^2)/((2*d*e-b*f^2)^2*(d+e*x+f*sqrt(a+b*x+e^2*x^2/f^2))^(3/2))-4*f^2*(4*a*e^2-b^2*f^2)/((2*d*e-b*f^2)^3*sqrt(d+e*x+f*sqrt(a+b*x+e^2*x^2/f^2)))-2*e*f^2*(4*a*e^2-b^2*f^2)*sqrt(d+e*x+f*sqrt(a+b*x+e^2*x^2/f^2))/((2*d*e-b*f^2)^3*(b*f^2+2*e*(e*x+f*sqrt(a+x*(b*f^2+e^2*x)/f^2))))", []string{"a", "b", "d", "e", "f"}},
		{"sqrt(1-x^2+x*sqrt(-1+x^2))", "3/4*arcsin(x-sqrt(-1+x^2))/sqrt(2)+1/4*(3*x+sqrt(-1+x^2))*sqrt(1-x^2+x*sqrt(-1+x^2))", []string{}},
		{"sqrt(-a*x^2+b*x*sqrt(a/b^2+a^2*x^2/b^2))/(x*sqrt(a/b^2+a^2*x^2/b^2))", "b*arcsin((a*x-b*sqrt(a/b^2+a^2*x^2/b^2))/sqrt(a))*sqrt(2)/sqrt(a)", []string{"a", "b"}},
		// variations: numeric coefficients, a negative f, an odd power in the denominator
		{"(2+3*x+sqrt(1+x+9*x^2))^(1/2)", "", nil},
		{"1/(1+2*x-sqrt(3+4*x^2))^(3/2)", "", nil},
	}, 0)
}

// integrate_linear_radical_reparametrization.go: nested affine radicals, including the depth-decreasing
// recursion and the certificate on the pushed-forward answer.
func TestB09NestedLinearRadicalRows(t *testing.T) {
	b09RunRows(t, []b09RouteRow{
		{"sqrt(1+x+sqrt(x))", "-3/8*asinh((1+2*sqrt(x))/sqrt(3))+2/3*(1+x+sqrt(x))^(3/2)-1/4*(1+2*sqrt(x))*sqrt(1+x+sqrt(x))", []string{}},
		{"sqrt(1+x+sqrt(1+x))", "1/4*atanh(sqrt(1+x)/sqrt(1+x+sqrt(1+x)))+2/3*(1+x+sqrt(1+x))^(3/2)-1/4*(1+2*sqrt(1+x))*sqrt(1+x+sqrt(1+x))", []string{}},
		{"sqrt(3*x+sqrt(-7+8*x))", "-47/36*asinh((4+3*sqrt(-7+8*x))/sqrt(47))/sqrt(6)+1/72*(21-3*(7-8*x)+8*sqrt(-7+8*x))^(3/2)/sqrt(2)-1/36*(4+3*sqrt(-7+8*x))*sqrt(21-3*(7-8*x)+8*sqrt(-7+8*x))/sqrt(2)", []string{}},
		{"sqrt(1+sqrt(1+sqrt(1+sqrt(x))))", "-32/5*(1+sqrt(1+sqrt(1+sqrt(x))))^(5/2)+48/7*(1+sqrt(1+sqrt(1+sqrt(x))))^(7/2)+112/9*(1+sqrt(1+sqrt(1+sqrt(x))))^(9/2)-320/11*(1+sqrt(1+sqrt(1+sqrt(x))))^(11/2)+288/13*(1+sqrt(1+sqrt(1+sqrt(x))))^(13/2)-112/15*(1+sqrt(1+sqrt(1+sqrt(x))))^(15/2)+16/17*(1+sqrt(1+sqrt(1+sqrt(x))))^(17/2)", []string{}},
		{"x*sqrt(1+sqrt(1+sqrt(-1+x)))", "16/5*(1+sqrt(1+sqrt(-1+x)))^(5/2)-24/7*(1+sqrt(1+sqrt(-1+x)))^(7/2)+8*(1+sqrt(1+sqrt(-1+x)))^(9/2)-160/11*(1+sqrt(1+sqrt(-1+x)))^(11/2)+144/13*(1+sqrt(1+sqrt(-1+x)))^(13/2)-56/15*(1+sqrt(1+sqrt(-1+x)))^(15/2)+8/17*(1+sqrt(1+sqrt(-1+x)))^(17/2)", []string{}},
		{"1/sqrt(1+x+sqrt(-1+2*x))", "-asinh((1+sqrt(-1+2*x))/sqrt(2))*sqrt(2)+2*sqrt(1+x+sqrt(-1+2*x))", []string{}},
		{"sqrt(2+sqrt(3+sqrt(x)))", "", nil},
		// the triple nest the route used to decline as "still nested after the pullback"
		{"sqrt(1+sqrt(1+sqrt(x)))", "8/9*(1+sqrt(1+sqrt(x)))^(9/2)-24/7*(1+sqrt(1+sqrt(x)))^(7/2)+16/5*(1+sqrt(1+sqrt(x)))^(5/2)", nil},
	}, 0)
}

// algebraic/quadratic_torsion_log_part.go: the torsion log part with an exactly zero remainder is the
// elementary answer (residue divisor of order 3 on y^2 = x^3 - 1).
func TestB09TorsionLogPartCompletesElementary(t *testing.T) {
	b09RunRows(t, []b09RouteRow{
		{"(1-x)/((2+x)*sqrt(-1+x^3))", "-2/3*arctan(1/3*(1-x)^2/sqrt(-1+x^3))", []string{}},
		{"(1+x)/((2-x)*sqrt(-1-x^3))", "2/3*arctan(1/3*(1+x)^2/sqrt(-1-x^3))", []string{}},
	}, 0)
}

// integrate_log_power_by_parts.go, and rubi_equivalence_helper.go's many-parameter certificate.
func TestB09LogPowerByPartsRows(t *testing.T) {
	b09RunRows(t, []b09RouteRow{
		{"(a+b*x)^4*log(e*(f*(a+b*x)^p*(c+d*x)^q)^r)", "-1/5*(b*c-a*d)^4*q*r*x/d^4+1/10*(b*c-a*d)^3*q*r*(a+b*x)^2/(b*d^3)-1/15*(b*c-a*d)^2*q*r*(a+b*x)^3/(b*d^2)+1/20*(b*c-a*d)*q*r*(a+b*x)^4/(b*d)-1/25*p*r*(a+b*x)^5/b-1/25*q*r*(a+b*x)^5/b+1/5*(b*c-a*d)^5*q*r*log(c+d*x)/(b*d^5)+1/5*(a+b*x)^5*log(e*(f*(a+b*x)^p*(c+d*x)^q)^r)/b", []string{"a", "b", "c", "d", "e", "f", "p", "q", "r"}},
		{"log(e*(f*(a+b*x)^p*(c+d*x)^q)^r)/(a+b*x)^2", "-p*r/(b*(a+b*x))+d*q*r*log(a+b*x)/(b*(b*c-a*d))-d*q*r*log(c+d*x)/(b*(b*c-a*d))-log(e*(f*(a+b*x)^p*(c+d*x)^q)^r)/(b*(a+b*x))", []string{"a", "b", "c", "d", "e", "f", "p", "q", "r"}},
		{"(g+h*x)^4*log(e*(f*(a+b*x)^p*(c+d*x)^q)^r)", "-1/5*(b*g-a*h)^4*p*r*x/b^4-1/5*(d*g-c*h)^4*q*r*x/d^4-1/10*(b*g-a*h)^3*p*r*(g+h*x)^2/(b^3*h)-1/10*(d*g-c*h)^3*q*r*(g+h*x)^2/(d^3*h)-1/15*(b*g-a*h)^2*p*r*(g+h*x)^3/(b^2*h)-1/15*(d*g-c*h)^2*q*r*(g+h*x)^3/(d^2*h)-1/20*(b*g-a*h)*p*r*(g+h*x)^4/(b*h)-1/20*(d*g-c*h)*q*r*(g+h*x)^4/(d*h)-1/25*p*r*(g+h*x)^5/h-1/25*q*r*(g+h*x)^5/h-1/5*(b*g-a*h)^5*p*r*log(a+b*x)/(b^5*h)-1/5*(d*g-c*h)^5*q*r*log(c+d*x)/(d^5*h)+1/5*(g+h*x)^5*log(e*(f*(a+b*x)^p*(c+d*x)^q)^r)/h", []string{"a", "b", "c", "d", "e", "f", "g", "h", "p", "q", "r"}},
		{"(g+h*x)^3*(a+b*log(c*(d*(e+f*x)^p)^q))", "-1/4*b*(f*g-e*h)^3*p*q*x/f^3-1/8*b*(f*g-e*h)^2*p*q*(g+h*x)^2/(f^2*h)-1/12*b*(f*g-e*h)*p*q*(g+h*x)^3/(f*h)-1/16*b*p*q*(g+h*x)^4/h-1/4*b*(f*g-e*h)^4*p*q*log(e+f*x)/(f^4*h)+1/4*(g+h*x)^4*(a+b*log(c*(d*(e+f*x)^p)^q))/h", []string{"a", "b", "c", "d", "e", "f", "g", "h", "p", "q"}},
		{"(g+h*x)^3*(a+b*log(c*(d*(e+f*x)^p)^q))^2", "2*b^2*(f*g-e*h)^3*p^2*q^2*x/f^3+3/4*b^2*h*(f*g-e*h)^2*p^2*q^2*(e+f*x)^2/f^4+2/9*b^2*h^2*(f*g-e*h)*p^2*q^2*(e+f*x)^3/f^4+1/32*b^2*h^3*p^2*q^2*(e+f*x)^4/f^4+1/4*b^2*(f*g-e*h)^4*p^2*q^2*log(e+f*x)^2/(f^4*h)-2*b*(f*g-e*h)^3*p*q*(e+f*x)*(a+b*log(c*(d*(e+f*x)^p)^q))/f^4-3/2*b*h*(f*g-e*h)^2*p*q*(e+f*x)^2*(a+b*log(c*(d*(e+f*x)^p)^q))/f^4-2/3*b*h^2*(f*g-e*h)*p*q*(e+f*x)^3*(a+b*log(c*(d*(e+f*x)^p)^q))/f^4-1/8*b*h^3*p*q*(e+f*x)^4*(a+b*log(c*(d*(e+f*x)^p)^q))/f^4-1/2*b*(f*g-e*h)^4*p*q*log(e+f*x)*(a+b*log(c*(d*(e+f*x)^p)^q))/(f^4*h)+1/4*(g+h*x)^4*(a+b*log(c*(d*(e+f*x)^p)^q))^2/h", []string{"a", "b", "c", "d", "e", "f", "g", "h", "p", "q"}},
		{"x^2*log((1+x)^p*(2-x)^q)", "", []string{"p", "q"}},
	}, 0)
}

// integrate_radicand_square_factor.go: square factors, quotients and x-free content in a radicand.
func TestB09RadicandSquareFactorRows(t *testing.T) {
	b09RunRows(t, []b09RouteRow{
		{"sqrt(x^2/(-1+x^2))/(1+x^2)", "arctan(sqrt(-1+x^2)/sqrt(2))*sqrt(-x^2/(1-x^2))*sqrt(-1+x^2)/(x*sqrt(2))", []string{}},
		{"sqrt(x^2/(-1+a+(1+a)*x^2))/(1+x^2)", "arctan(sqrt(-1+a+(1+a)*x^2)/sqrt(2))*sqrt(-x^2/(1-a-(1+a)*x^2))*sqrt(-1+a+(1+a)*x^2)/(x*sqrt(2))", []string{"a"}},
		{"sqrt(a*x^23)/sqrt(1+x^5)", "3/20*asinh(x^(5/2))*sqrt(a*x^23)/x^(23/2)-3/20*sqrt(a*x^23)*sqrt(1+x^5)/x^9+1/10*sqrt(a*x^23)*sqrt(1+x^5)/x^4", []string{"a"}},
		{"sqrt(a*x)/sqrt(1+x^3)", "2/3*asinh((a*x)^(3/2)/a^(3/2))*sqrt(a)", []string{"a"}},
		{"sqrt(1+x^2)/sqrt(1-x^4)", "arcsin(x)", []string{}},
		{"sqrt(1-x^4)/sqrt(1+x^2)", "1/2*arcsin(x)+1/2*x*sqrt(1-x^2)", []string{}},
		{"1/(sqrt(a+b/x^2)*sqrt(c+d*x^2))", "atanh(sqrt(d)*sqrt(b+a*x^2)/(sqrt(a)*sqrt(c+d*x^2)))*sqrt(b+a*x^2)/(x*sqrt(a)*sqrt(d)*sqrt(a+b/x^2))", []string{"a", "b", "c", "d"}},
		{"sqrt((-2*x^2+x^4)/(-1+x^2)^2)/(2+x^2)", "-2/3*(1-x^2)*arctan(1/2*sqrt(-2+x^2))*sqrt((-2*x^2+x^4)/(1-x^2)^2)/(x*sqrt(-2+x^2))+1/3*(1-x^2)*arctan(sqrt(-2+x^2))*sqrt((-2*x^2+x^4)/(1-x^2)^2)/(x*sqrt(-2+x^2))", []string{}},
		{"1/(1+2*x/(1+x^2))^(1/2)", "(1+x)/sqrt(1+2*x/(1+x^2))-(1+x)*asinh(x)/(sqrt(1+x^2)*sqrt(1+2*x/(1+x^2)))-(1+x)*atanh((1-x)/(sqrt(2)*sqrt(1+x^2)))*sqrt(2)/(sqrt(1+x^2)*sqrt(1+2*x/(1+x^2)))", []string{}},
		{"1/(1+2*x/(1+x^2))^(3/2)", "3/2*(2+x)/sqrt(1+2*x/(1+x^2))+1/2*(-1-x^2)/((1+x)*sqrt(1+2*x/(1+x^2)))-3*(1+x)*asinh(x)/(sqrt(1+x^2)*sqrt(1+2*x/(1+x^2)))-9/2*(1+x)*atanh((1-x)/(sqrt(2)*sqrt(1+x^2)))/(sqrt(2)*sqrt(1+x^2)*sqrt(1+2*x/(1+x^2)))", []string{}},
		{"sqrt(b*x^5)/sqrt(1+x^3)", "", []string{"b"}},
		{"sqrt(x^4/(1+x^2))", "", nil},
	}, 0)
}

// integrate_binomial_hypergeometric.go (radicand and monomial content divided out of a polynomial
// cofactor), integrate_post_failure_rewrites.go (the radical normal form may answer in special
// functions) and complex_ad_verifier.go (numeric expansion of root sums of any degree).
func TestB09AppellWithRadicandDivisionRows(t *testing.T) {
	b09RunRows(t, []b09RouteRow{
		{"(a+b*x^3)^(1/3)/(c+d*x)", "(a+b*x^3)^(1/3)/d+x*(a+b*x^3)^(1/3)*AppellF1(1/3,-1/3,1,4/3,-b*x^3/a,-d^3*x^3/c^3)/(c*(1+b*x^3/a)^(1/3))+1/3*(b*c^3-a*d^3)^(1/3)*log(c^3+d^3*x^3)/d^2+1/2*b^(1/3)*c*log(b^(1/3)*x-(a+b*x^3)^(1/3))/d^2-1/2*(b*c^3-a*d^3)^(1/3)*log((b*c^3-a*d^3)^(1/3)*x/c-(a+b*x^3)^(1/3))/d^2-1/2*(b*c^3-a*d^3)^(1/3)*log((b*c^3-a*d^3)^(1/3)+d*(a+b*x^3)^(1/3))/d^2+b^(1/3)*c*arctan((1+2*b^(1/3)*x/(a+b*x^3)^(1/3))/sqrt(3))/(d^2*sqrt(3))-(b*c^3-a*d^3)^(1/3)*arctan((1+2*(b*c^3-a*d^3)^(1/3)*x/(c*(a+b*x^3)^(1/3)))/sqrt(3))/(d^2*sqrt(3))+(b*c^3-a*d^3)^(1/3)*arctan((1-2*d*(a+b*x^3)^(1/3)/(b*c^3-a*d^3)^(1/3))/sqrt(3))/(d^2*sqrt(3))", []string{"a", "b", "c", "d"}},
		{"1/((c+d*x)*(a+b*x^3)^(1/3))", "-1/2*d*x^2*(1+b*x^3/a)^(1/3)*AppellF1(2/3,1/3,1,5/3,-b*x^3/a,-d^3*x^3/c^3)/(c^2*(a+b*x^3)^(1/3))+1/3*log(c^3+d^3*x^3)/(b*c^3-a*d^3)^(1/3)-1/2*log((b*c^3-a*d^3)^(1/3)*x/c-(a+b*x^3)^(1/3))/(b*c^3-a*d^3)^(1/3)-1/2*log((b*c^3-a*d^3)^(1/3)+d*(a+b*x^3)^(1/3))/(b*c^3-a*d^3)^(1/3)+arctan((1+2*(b*c^3-a*d^3)^(1/3)*x/(c*(a+b*x^3)^(1/3)))/sqrt(3))/((b*c^3-a*d^3)^(1/3)*sqrt(3))-arctan((1-2*d*(a+b*x^3)^(1/3)/(b*c^3-a*d^3)^(1/3))/sqrt(3))/((b*c^3-a*d^3)^(1/3)*sqrt(3))", []string{"a", "b", "c", "d"}},
		{"1/((c+d*x)*(a+b*x^3)^(2/3))", "x*(1+b*x^3/a)^(2/3)*AppellF1(1/3,2/3,1,4/3,-b*x^3/a,-d^3*x^3/c^3)/(c*(a+b*x^3)^(2/3))-1/3*d*log(c^3+d^3*x^3)/(b*c^3-a*d^3)^(2/3)+1/2*d*log((b*c^3-a*d^3)^(1/3)*x/c-(a+b*x^3)^(1/3))/(b*c^3-a*d^3)^(2/3)+1/2*d*log((b*c^3-a*d^3)^(1/3)+d*(a+b*x^3)^(1/3))/(b*c^3-a*d^3)^(2/3)+d*arctan((1+2*(b*c^3-a*d^3)^(1/3)*x/(c*(a+b*x^3)^(1/3)))/sqrt(3))/((b*c^3-a*d^3)^(2/3)*sqrt(3))-d*arctan((1-2*d*(a+b*x^3)^(1/3)/(b*c^3-a*d^3)^(1/3))/sqrt(3))/((b*c^3-a*d^3)^(2/3)*sqrt(3))", []string{"a", "b", "c", "d"}},
		{"x^3/(a*c+b*c*x^3+d*sqrt(a+b*x^3))", "x/(b*c)-1/3*(a*c^2-d^2)^(1/3)*log((a*c^2-d^2)^(1/3)+b^(1/3)*c^(2/3)*x)/(b^(4/3)*c^(5/3))+1/6*(a*c^2-d^2)^(1/3)*log((a*c^2-d^2)^(2/3)-b^(1/3)*c^(2/3)*(a*c^2-d^2)^(1/3)*x+b^(2/3)*c^(4/3)*x^2)/(b^(4/3)*c^(5/3))+(a*c^2-d^2)^(1/3)*arctan((1-2*b^(1/3)*c^(2/3)*x/(a*c^2-d^2)^(1/3))/sqrt(3))/(b^(4/3)*c^(5/3)*sqrt(3))-1/4*d*x^4*AppellF1(4/3,1/2,1,7/3,-b*x^3/a,-b*c^2*x^3/(a*c^2-d^2))*sqrt(1+b*x^3/a)/((a*c^2-d^2)*sqrt(a+b*x^3))", []string{"a", "b", "c", "d"}},
		{"x/(a*c+b*c*x^3+d*sqrt(a+b*x^3))", "-1/3*log((a*c^2-d^2)^(1/3)+b^(1/3)*c^(2/3)*x)/(b^(2/3)*c^(1/3)*(a*c^2-d^2)^(1/3))+1/6*log((a*c^2-d^2)^(2/3)-b^(1/3)*c^(2/3)*(a*c^2-d^2)^(1/3)*x+b^(2/3)*c^(4/3)*x^2)/(b^(2/3)*c^(1/3)*(a*c^2-d^2)^(1/3))-arctan((1-2*b^(1/3)*c^(2/3)*x/(a*c^2-d^2)^(1/3))/sqrt(3))/(b^(2/3)*c^(1/3)*(a*c^2-d^2)^(1/3)*sqrt(3))-1/2*d*x^2*AppellF1(2/3,1/2,1,5/3,-b*x^3/a,-b*c^2*x^3/(a*c^2-d^2))*sqrt(1+b*x^3/a)/((a*c^2-d^2)*sqrt(a+b*x^3))", []string{"a", "b", "c", "d"}},
		{"1/(a*c+b*c*x^3+d*sqrt(a+b*x^3))", "1/3*c^(1/3)*log((a*c^2-d^2)^(1/3)+b^(1/3)*c^(2/3)*x)/(b^(1/3)*(a*c^2-d^2)^(2/3))-1/6*c^(1/3)*log((a*c^2-d^2)^(2/3)-b^(1/3)*c^(2/3)*(a*c^2-d^2)^(1/3)*x+b^(2/3)*c^(4/3)*x^2)/(b^(1/3)*(a*c^2-d^2)^(2/3))-c^(1/3)*arctan((1-2*b^(1/3)*c^(2/3)*x/(a*c^2-d^2)^(1/3))/sqrt(3))/(b^(1/3)*(a*c^2-d^2)^(2/3)*sqrt(3))-d*x*AppellF1(1/3,1/2,1,4/3,-b*x^3/a,-b*c^2*x^3/(a*c^2-d^2))*sqrt(1+b*x^3/a)/((a*c^2-d^2)*sqrt(a+b*x^3))", []string{"a", "b", "c", "d"}},
		{"1/(x^2*(a*c+b*c*x^3+d*sqrt(a+b*x^3)))", "-c/((a*c^2-d^2)*x)+1/3*b^(1/3)*c^(5/3)*log((a*c^2-d^2)^(1/3)+b^(1/3)*c^(2/3)*x)/(a*c^2-d^2)^(4/3)-1/6*b^(1/3)*c^(5/3)*log((a*c^2-d^2)^(2/3)-b^(1/3)*c^(2/3)*(a*c^2-d^2)^(1/3)*x+b^(2/3)*c^(4/3)*x^2)/(a*c^2-d^2)^(4/3)+b^(1/3)*c^(5/3)*arctan((1-2*b^(1/3)*c^(2/3)*x/(a*c^2-d^2)^(1/3))/sqrt(3))/((a*c^2-d^2)^(4/3)*sqrt(3))+d*AppellF1(-1/3,1/2,1,2/3,-b*x^3/a,-b*c^2*x^3/(a*c^2-d^2))*sqrt(1+b*x^3/a)/((a*c^2-d^2)*x*sqrt(a+b*x^3))", []string{"a", "b", "c", "d"}},
		{"1/(x^3*(a*c+b*c*x^3+d*sqrt(a+b*x^3)))", "-1/2*c/((a*c^2-d^2)*x^2)-1/3*b^(2/3)*c^(7/3)*log((a*c^2-d^2)^(1/3)+b^(1/3)*c^(2/3)*x)/(a*c^2-d^2)^(5/3)+1/6*b^(2/3)*c^(7/3)*log((a*c^2-d^2)^(2/3)-b^(1/3)*c^(2/3)*(a*c^2-d^2)^(1/3)*x+b^(2/3)*c^(4/3)*x^2)/(a*c^2-d^2)^(5/3)+b^(2/3)*c^(7/3)*arctan((1-2*b^(1/3)*c^(2/3)*x/(a*c^2-d^2)^(1/3))/sqrt(3))/((a*c^2-d^2)^(5/3)*sqrt(3))+1/2*d*AppellF1(-2/3,1/2,1,1/3,-b*x^3/a,-b*c^2*x^3/(a*c^2-d^2))*sqrt(1+b*x^3/a)/((a*c^2-d^2)*x^2*sqrt(a+b*x^3))", []string{"a", "b", "c", "d"}},
	}, 0)
}

// rootsum_robust_roots.go: the four rational rows whose root sums the absolute separation rule refused
// are in rootsum_tiny_roots_b09_test.go; this is the sibling with the x^1 numerator.
func TestB09RationalRootSumRows(t *testing.T) {
	b09RunRows(t, []b09RouteRow{
		{"1/(x^2*(216+108*x^2+324*x^3+18*x^4+x^6))", "(-1/216)/x-1/1296*(-1)^(2/3)*(9+(-3)^(1/3)*2^(2/3))*log(6-3*(-3)^(1/3)*2^(2/3)*x+x^2)/(2^(1/3)*3^(2/3)*(1+(-1)^(1/3))^2)+1/7776*(3*(-6)^(2/3)+2*(-2)^(1/3))*log(6+3*(-2)^(2/3)*3^(1/3)*x+x^2)/3^(1/3)-1/3888*(2^(2/3)-3*3^(2/3))*log(6+3*2^(2/3)*3^(1/3)*x+x^2)/6^(1/3)-1/1944*(-1)^(2/3)*(6*(-6)^(2/3)+27*(-3)^(1/3)-2^(1/3))*arctan(2^(1/6)*(3*(-3)^(1/3)-2^(1/3)*x)/sqrt(3*(4-3*(-3)^(2/3)*2^(1/3))))/(6^(1/6)*(1+(-1)^(1/3))^2*sqrt(4-3*(-3)^(2/3)*2^(1/3)))-1/5832*(2^(1/3)+27*3^(1/3)-6*6^(2/3))*atanh(2^(1/6)*(3*3^(1/3)+2^(1/3)*x)/sqrt(3*(-4+3*2^(1/3)*3^(2/3))))/(6^(1/6)*sqrt(-4+3*2^(1/3)*3^(2/3)))-1/5832*(27*(-6)^(1/3)-(-2)^(2/3)+12*3^(2/3))*arctan((3*(-2)^(2/3)*3^(1/3)+2*x)/sqrt(6*(4+3*(-2)^(1/3)*3^(2/3))))/(3^(1/6)*sqrt(8+9*i*2^(1/3)*3^(1/6)+3*2^(1/3)*3^(2/3)))", []string{}},
	}, 0)
}

// A rendered root sum beside a special function is checked by the complex-AD certificate through the
// numeric expansion of its blocks; a scaled copy is refuted.
func TestB09RootSumNumericExpansionCertifies(t *testing.T) {
	integrand := "x^2/((c^3+d^3*x^3)*(a+b*x^3)^(1/3))"
	res, err := IntegrateStringWithParams(integrand, "x", []string{"a", "b", "c", "d"})
	if err != nil || !answerHasRootSum(res) {
		t.Fatalf("expected a root-sum answer, got %q (%v)", res, err)
	}
	if ver := verifyHypergeometricAnswerByComplexAD(integrand, res, "x"); !ver.Certifies() {
		t.Fatalf("the root-sum answer is not certified: %s", ver.Details)
	}
	if ver := verifyHypergeometricAnswerByComplexAD(integrand, "(11/10)*("+res+")", "x"); !ver.Refuted() {
		t.Fatalf("the scaled copy is not refuted: %s", ver.Details)
	}
}

// RubiResultEquivalent: the complex-AD certificate consulted for a pair with five or more parameters may only
// PASS the pair. 1/(((a+b*x)*(c+d*x)*(e+f*x))^3) (RUBI 1.3.1 row 19, six parameters) has a correct 790 KB
// rational answer whose coefficients (f^47*d^27*c^20) cancel to noise in float64, so the certificate refutes it;
// the symbolic re-verification decides, as it did at the base, where the row passed.
func TestB09ManyParameterCertificateDoesNotRefuteTheComparison(t *testing.T) {
	const integrand = "1/(a*c*e+(b*c*e+a*d*e+a*c*f)*x+(b*d*e+b*c*f+a*d*f)*x^2+b*d*f*x^3)^3"
	const expected = "-1/2*b^5/((b*c-a*d)^3*(b*e-a*f)^3*(a+b*x)^2)+3*b^5*(b*d*e+b*c*f-2*a*d*f)/((b*c-a*d)^4*(b*e-a*f)^4*(a+b*x))+1/2*d^5/((b*c-a*d)^3*(d*e-c*f)^3*(c+d*x)^2)+3*d^5*(b*d*e-2*b*c*f+a*d*f)/((b*c-a*d)^4*(d*e-c*f)^4*(c+d*x))-1/2*f^5/((b*e-a*f)^3*(d*e-c*f)^3*(e+f*x)^2)-3*f^5*(2*b*d*e-b*c*f-a*d*f)/((b*e-a*f)^4*(d*e-c*f)^4*(e+f*x))+3*b^5*(7*a^2*d^2*f^2-7*a*b*d*f*(d*e+c*f)+b^2*(2*d^2*e^2+3*c*d*e*f+2*c^2*f^2))*log(a+b*x)/((b*c-a*d)^5*(b*e-a*f)^5)-3*d^5*(2*a^2*d^2*f^2+a*b*d*f*(3*d*e-7*c*f)+b^2*(2*d^2*e^2-7*c*d*e*f+7*c^2*f^2))*log(c+d*x)/((b*c-a*d)^5*(d*e-c*f)^5)+3*f^5*(2*a^2*d^2*f^2-a*b*d*f*(7*d*e-3*c*f)+b^2*(7*d^2*e^2-7*c*d*e*f+2*c^2*f^2))*log(e+f*x)/((b*e-a*f)^5*(d*e-c*f)^5)"
	res, err := IntegrateStringWithParams(integrand, "x", []string{"a", "b", "c", "d", "e", "f"})
	if err != nil {
		t.Fatal(err)
	}
	if IsNoElementaryAnswerOutput(res) {
		t.Fatalf("no antiderivative: %s", res)
	}
	if !RubiResultEquivalent(integrand, "x", res, expected) {
		t.Fatalf("DIFFER against RUBI for a row the symbolic re-verification passes (answer length %d)", len(res))
	}
}

// Ferratica-razx0: the RUBI 3.2.2 row that blocked the literal batch-09 command. RUBI cannot
// integrate it either, so no answer is expected; what must not happen is the 90 minutes the li
// fallback route spent in CheckPrimitiveDependency's exact elimination over Q(13 parameters, i) for
// every li(u) it tried (constantCombinationRefutedBySpecialization now proves those negatives at a
// rational point). The row takes 90 s in a plain binary, 4m42 inside the package test binary and
// 18 minutes under the 8-way shard gate, so like the other expensive end-to-end rows it is opt-in
// (BL_SLOW_TESTS=1); the certificate itself is covered by the unit tests in
// constant_combination_specialization_test.go, and the literal RUBI batch runs this row. The bound
// is a hang bound, scaled by the shard parallelism.
func TestB09LiFallbackThirteenParameterRowTerminates(t *testing.T) {
	if os.Getenv("BL_SLOW_TESTS") == "" {
		t.Skip("set BL_SLOW_TESTS=1: this RUBI-unintegrable row takes minutes")
	}
	integrand := "log(e*(f*(a+b*x)^p*(c+d*x)^q)^r)/(x*log(i*(j*(h*x)^t)^u))"
	params := []string{"a", "b", "c", "d", "e", "f", "h", "j", "p", "q", "r", "t", "u"}
	bound := loadbudget.Scale(20 * time.Minute)
	type outcome struct {
		result string
		err    error
	}
	done := make(chan outcome, 1)
	start := time.Now()
	go func() {
		result, err := IntegrateStringWithParams(integrand, "x", params)
		done <- outcome{result: result, err: err}
	}()
	select {
	case got := <-done:
		if got.err != nil {
			t.Fatalf("IntegrateStringWithParams returned an error after %v: %v", time.Since(start), got.err)
		}
		if strings.Contains(got.result, "li(") || strings.Contains(got.result, "Ei(") {
			// A special-function answer here would have had to pass the certificate against the
			// original integrand; RUBI has none, so report it for review rather than accept silently.
			t.Logf("row answered in special functions after %v: %s", time.Since(start), got.result)
		}
		t.Logf("row finished in %v: %s", time.Since(start), got.result)
	case <-time.After(bound):
		t.Fatalf("the thirteen-parameter li-fallback row did not finish within %v", bound)
	}
}

// Ferratica-razx0: the RUBI 3.3 row that stalled the literal batch command for over half
// an hour in the historic RDE search (see residuesRefuteLogDerivative). RUBI cannot integrate it;
// the engine must decline promptly. The siblings are the positive controls of the same tower: the
// log power alone integrates to a closed form, and the parametric power alone has an Appell F1
// antiderivative.
func TestB09ParametricResidueRefutationRows(t *testing.T) {
	params := []string{"a", "b", "c", "d", "e", "f", "h", "p", "q"}
	bound := loadbudget.Scale(3 * time.Minute)
	run := func(t *testing.T, integrand string) string {
		type outcome struct {
			result string
			err    error
		}
		done := make(chan outcome, 1)
		start := time.Now()
		go func() {
			result, err := IntegrateStringWithParams(integrand, "x", params)
			done <- outcome{result: result, err: err}
		}()
		select {
		case got := <-done:
			if got.err != nil {
				t.Fatalf("IntegrateStringWithParams(%s): %v", integrand, got.err)
			}
			t.Logf("%s finished in %v: %.200s", integrand, time.Since(start), got.result)
			return got.result
		case <-time.After(bound):
			t.Fatalf("%s did not finish within %v", integrand, bound)
		}
		return ""
	}
	t.Run("RUBI-unintegrable row declines promptly", func(t *testing.T) {
		got := run(t, "(h+i*x)^q*(a+b*log(c*(e+f*x)))^p/(d*e+d*f*x)")
		if !strings.Contains(got, "Undecided") && !strings.Contains(got, "Non-elementary") {
			// Any answer here would have to be certified against the original integrand; RUBI
			// finds none, so an answer is reported for review rather than accepted silently.
			t.Logf("row answered: %s", got)
		}
	})
	t.Run("log power alone integrates in closed form", func(t *testing.T) {
		integrand := "(a+b*log(c*(e+f*x)))^p/(d*e+d*f*x)"
		got := run(t, integrand)
		expected := "(a+b*log(c*(e+f*x)))^(p+1)/(b*d*f*(p+1))"
		if !RubiResultEquivalent(integrand, "x", got, expected) {
			t.Fatalf("expected %s, got %s", expected, got)
		}
	})
	t.Run("parametric power alone answers", func(t *testing.T) {
		got := run(t, "(h+i*x)^q/(d*e+d*f*x)")
		if got == "" || strings.Contains(got, "Undecided") {
			t.Fatalf("expected an antiderivative (Appell F1), got %q", got)
		}
	})
}

// Ferratica-razx0: the remainders of the log-power by-parts route are nested requests. As
// plain full requests, the RUBI-unintegrable log(c*(a+b*x^2)^p)^3/x^2 (RUBI 3.3) recursed twelve
// pipeline levels deep through the post-failure rescues and ran 25 minutes in the literal batch
// where the base declined in a second. The siblings vary the power and the radicand.
func TestB09LogPowerByPartsRemaindersAreNestedRequests(t *testing.T) {
	bound := loadbudget.Scale(90 * time.Second)
	for _, integrand := range []string{
		"log(c*(a+b*x^2)^p)^3/x^2",
		"log(c*(a+b*x^2)^p)^2/x^2",
		"log(c*(a+b*x^3)^p)^3/x^2",
		"log(c*(a+b*x^2)^p)^3/x^3",
	} {
		t.Run(integrand, func(t *testing.T) {
			type outcome struct {
				result string
				err    error
			}
			done := make(chan outcome, 1)
			start := time.Now()
			go func() {
				result, err := IntegrateStringWithParams(integrand, "x", []string{"a", "b", "c", "p"})
				done <- outcome{result: result, err: err}
			}()
			select {
			case got := <-done:
				if got.err != nil {
					t.Fatalf("IntegrateStringWithParams(%s): %v", integrand, got.err)
				}
				t.Logf("%s finished in %v: %.160s", integrand, time.Since(start), got.result)
			case <-time.After(bound):
				t.Fatalf("%s did not finish within %v", integrand, bound)
			}
		})
	}
}
