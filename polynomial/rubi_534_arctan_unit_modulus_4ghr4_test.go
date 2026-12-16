package polynomial

// Regression tests for Ferratica-4ghr4: RUBI 5.3.4 (a+b*arctan(c*x))/(x^m*(d+i*c*d*x)^n) with
// m >= 3 printed Undecided. The inverse-trig substitution x = tan(t)/c maps 1 + i*c*x to exp(i*t)/cos(t),
// and the theta-image reaches the imaginary-unit conjugate split, whose conjugate denominator kept the
// factor cos(t)^2 + sin(t)^2 = 1 (DLMF 4.21.12). conjugateSplitCancelUnitModulus divides it out exactly,
// so the real and imaginary parts are (a+b*t) times powers of cot(t), which the pipeline integrates.

import (
	"math/big"
	"os"
	"strings"
	"testing"

	"ferratica/ast"
)

// TestConjugateSplitCancelUnitModulus pins the exact division: every power of cos(u)^2 + sin(u)^2 for a
// sin/cos atom pair of ONE argument is removed, a constant multiple included; anything else is unchanged.
func TestConjugateSplitCancelUnitModulus(t *testing.T) {
	val := map[string]ast.Expr{
		"Zc1": ast.NewCall("sin", ast.NewVar("t")),
		"Zc2": ast.NewCall("cos", ast.NewVar("t")),
		"Zc3": ast.NewCall("cos", ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), ast.NewVar("t"))),
		"Zc4": ast.NewVar("d"),
	}
	syms := []string{"Zc1", "Zc2", "Zc3", "Zc4"}
	s, c, c2, d := NewPolyVar("Zc1"), NewPolyVar("Zc2"), NewPolyVar("Zc3"), NewPolyVar("Zc4")
	pow := func(p *PolyMV, n int) *PolyMV {
		out := NewPolyConst(big.NewRat(1, 1))
		for k := 0; k < n; k++ {
			out = out.Mul(p)
		}
		return out
	}
	unit := c.Mul(c).Add(s.Mul(s))
	core := d.Mul(d).Mul(pow(s, 6))
	cases := []struct {
		name    string
		in, out *PolyMV
	}{
		{"one factor (m = 3 image)", core.Mul(unit), core},
		{"squared factor ((d+i*c*d*x)^2 image)", core.Mul(pow(unit, 2)), core},
		{"constant multiple", NewPolyConst(big.NewRat(3, 1)).Mul(unit), NewPolyConst(big.NewRat(3, 1))},
		{"no factor", s.Mul(s).Add(NewPolyConst(big.NewRat(2, 1)).Mul(c).Mul(c)), s.Mul(s).Add(NewPolyConst(big.NewRat(2, 1)).Mul(c).Mul(c))},
		{"different arguments", core.Mul(c2.Mul(c2).Add(s.Mul(s))), core.Mul(c2.Mul(c2).Add(s.Mul(s)))},
		{"hyperbolic-like difference", core.Mul(c.Mul(c).Sub(s.Mul(s))), core.Mul(c.Mul(c).Sub(s.Mul(s)))},
	}
	for _, tc := range cases {
		got := conjugateSplitCancelUnitModulus(tc.in, syms, val)
		if !got.Sub(tc.out).IsZero() {
			t.Errorf("%s: got %s, want %s", tc.name, got.String(), tc.out.String())
		}
	}
}

// TestConjugateSplitThetaImageParts: with the factor cos^2 + sin^2 divided out, the m = 3 theta-image
// splits into parts over d*sin(t)^3 and d*sin(t)^2, not over d*sin(t)^5 + d*cos(t)^2*sin(t)^3; an
// integrand without that factor is declined before anything is integrated.
func TestConjugateSplitThetaImageParts(t *testing.T) {
	params := []string{"a", "b", "c", "d"}
	img := "(c^3*(a + b*t))/((sin(t)^4/cos(t)^4*i + sin(t)^3/cos(t)^3)*d)*(1/cos(t)^2)/c"
	answer, line, ok := imaginaryUnitConjugateSplitUnitModulusAnswer(img, "t", params, nil)
	if !ok {
		t.Fatalf("unit-modulus conjugate split declined the m = 3 theta-image")
	}
	if _, _, again := imaginaryUnitConjugateSplitUnitModulusAnswer("t/(d+i*d*sinh(t))", "t", params, nil); again {
		t.Fatalf("unit-modulus split answered an integrand without a cos^2 + sin^2 factor")
	}
	if strings.Contains(line, "cos(t)^2*sin(t)^3") || strings.Contains(line, "sin(t)^5") {
		t.Fatalf("the factor cos^2 + sin^2 survived: %s", line)
	}
	if ver := verifyHypergeometricAnswerByComplexAD(img, answer, "t"); !ver.Certifies() {
		t.Fatalf("theta-image answer not certified: %s", answer)
	}
}

// rubi534UnitModulusSlow lists rows that take several seconds; they run only with BL_SLOW_TESTS=1.
var rubi534UnitModulusSlow = map[string]bool{
	"(a+b*arctan(c*x))/(x^3*(d+i*c*d*x)^3)": true,
}

// TestRubi534ArctanOverMonomialTimesImaginaryLinear: RUBI 5.3.4 rows 48, 49, 56 and 64 against RUBI's
// own answers under the harness's oracle.
func TestRubi534ArctanOverMonomialTimesImaginaryLinear(t *testing.T) {
	cases := []struct{ integrand, expected string }{
		{"(a+b*arctan(c*x))/(x^3*(d+i*c*d*x))", "-1/2*b*c/(d*x)-1/2*b*c^2*arctan(c*x)/d+1/2*(-a-b*arctan(c*x))/(d*x^2)+i*c*(a+b*arctan(c*x))/(d*x)-i*b*c^2*log(x)/d+1/2*i*b*c^2*log(1+c^2*x^2)/d-c^2*(a+b*arctan(c*x))*log(2+(-2)/(1+i*c*x))/d-1/2*i*b*c^2*polylog(2,-1+2/(1+i*c*x))/d"},
		{"(a+b*arctan(c*x))/(x^4*(d+i*c*d*x))", "-1/6*b*c/(d*x^2)+1/2*i*b*c^2/(d*x)+1/2*i*b*c^3*arctan(c*x)/d+1/3*(-a-b*arctan(c*x))/(d*x^3)+1/2*i*c*(a+b*arctan(c*x))/(d*x^2)+c^2*(a+b*arctan(c*x))/(d*x)-4/3*b*c^3*log(x)/d+2/3*b*c^3*log(1+c^2*x^2)/d+i*c^3*(a+b*arctan(c*x))*log(2+(-2)/(1+i*c*x))/d-1/2*b*c^3*polylog(2,-1+2/(1+i*c*x))/d"},
		{"(a+b*arctan(c*x))/(x^3*(d+i*c*d*x)^2)", "-1/2*b*c/(d^2*x)-1/2*b*c^2/(d^2*(i-c*x))+1/2*(-a-b*arctan(c*x))/(d^2*x^2)+2*i*c*(a+b*arctan(c*x))/(d^2*x)-i*c^2*(a+b*arctan(c*x))/(d^2*(i-c*x))-3*a*c^2*log(x)/d^2-2*i*b*c^2*log(x)/d^2-3*c^2*(a+b*arctan(c*x))*log(2/(1+i*c*x))/d^2+i*b*c^2*log(1+c^2*x^2)/d^2-3/2*i*b*c^2*polylog(2,-i*c*x)/d^2+3/2*i*b*c^2*polylog(2,i*c*x)/d^2-3/2*i*b*c^2*polylog(2,1+(-2)/(1+i*c*x))/d^2"},
		{"(a+b*arctan(c*x))/(x^3*(d+i*c*d*x)^3)", "-1/2*b*c/(d^3*x)-1/8*i*b*c^2/(d^3*(i-c*x)^2)-13/8*b*c^2/(d^3*(i-c*x))+9/8*b*c^2*arctan(c*x)/d^3+1/2*(-a-b*arctan(c*x))/(d^3*x^2)+3*i*c*(a+b*arctan(c*x))/(d^3*x)+1/2*c^2*(a+b*arctan(c*x))/(d^3*(i-c*x)^2)-3*i*c^2*(a+b*arctan(c*x))/(d^3*(i-c*x))-6*a*c^2*log(x)/d^3-3*i*b*c^2*log(x)/d^3-6*c^2*(a+b*arctan(c*x))*log(2/(1+i*c*x))/d^3+3/2*i*b*c^2*log(1+c^2*x^2)/d^3-3*i*b*c^2*polylog(2,-i*c*x)/d^3+3*i*b*c^2*polylog(2,i*c*x)/d^3-3*i*b*c^2*polylog(2,1+(-2)/(1+i*c*x))/d^3"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			if rubi534UnitModulusSlow[tc.integrand] && os.Getenv("BL_SLOW_TESTS") != "1" {
				t.Skip("slow row; set BL_SLOW_TESTS=1")
			}
			got, err := IntegrateStringWithParams(tc.integrand, "x", []string{"a", "b", "c", "d"})
			if err != nil {
				t.Fatalf("integrate %s: %v", tc.integrand, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("integrate %s: %s (RUBI: %s)", tc.integrand, got, tc.expected)
			}
			if !RubiResultEquivalent(tc.integrand, "x", got, tc.expected) {
				t.Fatalf("integrate %s = %s, not equivalent to RUBI's %s", tc.integrand, got, tc.expected)
			}
		})
	}
}

// TestArctanOverMonomialTimesImaginaryLinearFamily: members of the family outside RUBI's table (a higher
// power of x, the conjugate linear factor, a numeric instance, a squared arctan) are answered, certified
// by complex AD against the integrand, and a tampered copy is not certified.
func TestArctanOverMonomialTimesImaginaryLinearFamily(t *testing.T) {
	slow := map[string]bool{
		"(a+b*arctan(c*x))/(x^5*(d+i*c*d*x))":   true,
		"(a+b*arctan(c*x))/(x^4*(d+i*c*d*x)^2)": true,
	}
	for _, in := range []string{
		"(a+b*arctan(c*x))/(x^3*(d-i*c*d*x))",
		"arctan(x)/(x^3*(1+i*x))",
		"(a+b*arctan(c*x))^2/(x^3*(d+i*c*d*x))",
		"(a+b*arctan(c*x))/(x^5*(d+i*c*d*x))",
		"(a+b*arctan(c*x))/(x^4*(d+i*c*d*x)^2)",
	} {
		in := in
		t.Run(in, func(t *testing.T) {
			if slow[in] && os.Getenv("BL_SLOW_TESTS") != "1" {
				t.Skip("slow row; set BL_SLOW_TESTS=1")
			}
			opts := DefaultIntegrateOptions()
			opts.Params = extractSymbolicParams(mustParseOrNil(in), "x")
			out, err := IntegrateExpr(in, "x", opts)
			if err != nil || out == nil {
				t.Fatalf("%s: %v", in, err)
			}
			if out.Status != IntegrationStatusSuccess || outcomeHasNoAntiderivative(out) {
				t.Fatalf("%s: status %s, %s", in, out.Status, out.Formatted)
			}
			if !verifyHypergeometricAnswerByComplexAD(in, out.Formatted, "x").Certifies() {
				t.Fatalf("%s: answer not certified: %s", in, out.Formatted)
			}
			if verifyHypergeometricAnswerByComplexAD(in, "("+out.Formatted+")*11/10", "x").Certifies() {
				t.Fatalf("%s: tampered answer certified", in)
			}
		})
	}
}
