package polynomial

import "testing"

// Even powers of sinh and cosh (RUBI 6.1.7 and 6.2.7, batch 16): with t = exp(x) the integrand is a
// rational function of t^2, so ResidueReduce runs over k(t^2) (residue_power_descent.go) instead
// of an abnormal degree-2n PRS over k(t) whose resultant correction swells, and the log-part
// residual certifies the leading coefficient's invertibility by specialization
// (log_part_unit_certificate.go) instead of an extended Euclid over Q(a,b). Before:
// 1/(a+b*sinh(x)^8) and 1/(a+-b*cosh(x)^8) were SKIPs ("both field and integral-domain
// subresultant PRS failed"), 1/(a+b*sinh(x)^6) took 36 s; now every row below answers in about
// a second.
func TestHyperbolicEvenPowerResidueDescentRubiRowsB16(t *testing.T) {
	rows := []struct {
		integrand, expected string
		params              []string
	}{
		{"1/(a+b*sinh(x)^8)", "-1/4*atanh(sqrt((-a)^(1/4)-b^(1/4))*tanh(x)/(-a)^(1/8))/((-a)^(7/8)*sqrt((-a)^(1/4)-b^(1/4)))-1/4*atanh(sqrt((-a)^(1/4)-i*b^(1/4))*tanh(x)/(-a)^(1/8))/((-a)^(7/8)*sqrt((-a)^(1/4)-i*b^(1/4)))-1/4*atanh(sqrt((-a)^(1/4)+i*b^(1/4))*tanh(x)/(-a)^(1/8))/((-a)^(7/8)*sqrt((-a)^(1/4)+i*b^(1/4)))-1/4*atanh(sqrt((-a)^(1/4)+b^(1/4))*tanh(x)/(-a)^(1/8))/((-a)^(7/8)*sqrt((-a)^(1/4)+b^(1/4)))", []string{"a", "b"}},
		{"1/(a+b*cosh(x)^8)", "-1/4*atanh((-a)^(1/8)*tanh(x)/sqrt((-a)^(1/4)-b^(1/4)))/((-a)^(7/8)*sqrt((-a)^(1/4)-b^(1/4)))-1/4*atanh((-a)^(1/8)*tanh(x)/sqrt((-a)^(1/4)-i*b^(1/4)))/((-a)^(7/8)*sqrt((-a)^(1/4)-i*b^(1/4)))-1/4*atanh((-a)^(1/8)*tanh(x)/sqrt((-a)^(1/4)+i*b^(1/4)))/((-a)^(7/8)*sqrt((-a)^(1/4)+i*b^(1/4)))-1/4*atanh((-a)^(1/8)*tanh(x)/sqrt((-a)^(1/4)+b^(1/4)))/((-a)^(7/8)*sqrt((-a)^(1/4)+b^(1/4)))", []string{"a", "b"}},
		{"1/(a-b*cosh(x)^8)", "1/4*atanh(a^(1/8)*tanh(x)/sqrt(a^(1/4)-b^(1/4)))/(a^(7/8)*sqrt(a^(1/4)-b^(1/4)))+1/4*atanh(a^(1/8)*tanh(x)/sqrt(a^(1/4)-i*b^(1/4)))/(a^(7/8)*sqrt(a^(1/4)-i*b^(1/4)))+1/4*atanh(a^(1/8)*tanh(x)/sqrt(a^(1/4)+i*b^(1/4)))/(a^(7/8)*sqrt(a^(1/4)+i*b^(1/4)))+1/4*atanh(a^(1/8)*tanh(x)/sqrt(a^(1/4)+b^(1/4)))/(a^(7/8)*sqrt(a^(1/4)+b^(1/4)))", []string{"a", "b"}},
		{"1/(a+b*sinh(x)^6)", "1/3*atanh(sqrt(a^(1/3)-b^(1/3))*tanh(x)/a^(1/6))/(a^(5/6)*sqrt(a^(1/3)-b^(1/3)))+1/3*atanh(sqrt(a^(1/3)+(-1)^(1/3)*b^(1/3))*tanh(x)/a^(1/6))/(a^(5/6)*sqrt(a^(1/3)+(-1)^(1/3)*b^(1/3)))+1/3*atanh(sqrt(a^(1/3)-(-1)^(2/3)*b^(1/3))*tanh(x)/a^(1/6))/(a^(5/6)*sqrt(a^(1/3)-(-1)^(2/3)*b^(1/3)))", []string{"a", "b"}},
		{"1/(a-b*cosh(x)^6)", "1/3*atanh(a^(1/6)*tanh(x)/sqrt(a^(1/3)-b^(1/3)))/(a^(5/6)*sqrt(a^(1/3)-b^(1/3)))+1/3*atanh(a^(1/6)*tanh(x)/sqrt(a^(1/3)+(-1)^(1/3)*b^(1/3)))/(a^(5/6)*sqrt(a^(1/3)+(-1)^(1/3)*b^(1/3)))+1/3*atanh(a^(1/6)*tanh(x)/sqrt(a^(1/3)-(-1)^(2/3)*b^(1/3)))/(a^(5/6)*sqrt(a^(1/3)-(-1)^(2/3)*b^(1/3)))", []string{"a", "b"}},
		{"1/(a-b*cosh(x)^4)", "1/2*atanh(a^(1/4)*tanh(x)/sqrt(sqrt(a)-sqrt(b)))/(a^(3/4)*sqrt(sqrt(a)-sqrt(b)))+1/2*atanh(a^(1/4)*tanh(x)/sqrt(sqrt(a)+sqrt(b)))/(a^(3/4)*sqrt(sqrt(a)+sqrt(b)))", []string{"a", "b"}},
		{"1/(a+b*cosh(x)^2)", "atanh(sqrt(a)*tanh(x)/sqrt(a+b))/(sqrt(a)*sqrt(a+b))", []string{"a", "b"}},
		{"1/(1+sinh(x)^8)", "1/4*atanh(sqrt(1-(-1)^(1/4))*tanh(x))/sqrt(1-(-1)^(1/4))+1/4*atanh(sqrt(1+(-1)^(1/4))*tanh(x))/sqrt(1+(-1)^(1/4))+1/4*atanh(sqrt(1-(-1)^(3/4))*tanh(x))/sqrt(1-(-1)^(3/4))+1/4*atanh(sqrt(1+(-1)^(3/4))*tanh(x))/sqrt(1+(-1)^(3/4))", nil},
		{"1/(1-cosh(x)^8)", "1/4*coth(x)+1/4*atanh(tanh(x)/sqrt(1-i))/sqrt(1-i)+1/4*atanh(tanh(x)/sqrt(1+i))/sqrt(1+i)+1/4*atanh(tanh(x)/sqrt(2))/sqrt(2)", nil},
	}
	for _, row := range rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			var result string
			var err error
			if row.params == nil {
				result, err = IntegrateString(row.integrand, "x")
			} else {
				result, err = IntegrateStringWithParams(row.integrand, "x", row.params)
			}
			if err != nil {
				t.Fatalf("%q: %v", row.integrand, err)
			}
			if IsNoElementaryAnswerOutput(result) {
				t.Fatalf("%q: no antiderivative: %s", row.integrand, result)
			}
			if !RubiResultEquivalent(row.integrand, "x", result, row.expected) {
				t.Fatalf("%q:\n  got  %s\n  RUBI %s", row.integrand, result, row.expected)
			}
		})
	}
}
