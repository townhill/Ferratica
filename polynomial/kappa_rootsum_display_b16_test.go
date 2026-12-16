package polynomial

import (
	"strings"
	"testing"

	"ferratica/ast"
)

// RUBI batch 16 rows that shipped a WRONG answer or an unverifiable one (6.4.2 rows 196-198, 6.3.2
// rows 199-200 and 6.2.5 / 6.3.2 e^x*sech(4*x), e^x*tanh(4*x) rows):
//   - e^(c*(a+b*x))*sqrt(coth(a*c+b*c*x)^2): the exact core reads sqrt(coth^2) as coth, which is wrong
//     where coth < 0; the constant-ratio square-radicand route carries the locally constant sign
//     sqrt(coth^2)/coth but declined because its inner answer is a root sum
//     (Σ_{z: c^2*b^2*z^2-1=0} ...) that parser.Parse cannot read. The root sum is now carried as text.
//   - e^(c*(a+b*x))*sqrt(sech(a*c+b*c*x)^2): the same route was never tried, because containsTrigCall
//     listed sec and csc but not sech and csch.
//   - e^x*sech(4*x): the eight roots of z^8 = -1/65536 printed as c^(1/8)*omega(8,k), which no evaluator
//     reads; the Σ root-sum form is kept for them.
//
// Each answer is compared with RUBI's reference exactly as the RUBI harness does.
func TestKappaAndRootSumDisplayRubiRowsB16(t *testing.T) {
	rows := []struct {
		integrand, expected string
		params              []string
	}{
		{"e^(c*(a+b*x))*sqrt(coth(a*c+b*c*x)^2)", "e^(c*(a+b*x))*sqrt(coth(a*c+b*c*x)^2)*tanh(a*c+b*c*x)/(b*c)-2*atanh(e^(c*(a+b*x)))*sqrt(coth(a*c+b*c*x)^2)*tanh(a*c+b*c*x)/(b*c)", []string{"a", "b", "c", "e"}},
		{"e^(c*(a+b*x))*(coth(a*c+b*c*x)^2)^(3/2)", "e^(c*(a+b*x))*sqrt(coth(a*c+b*c*x)^2)*tanh(a*c+b*c*x)/(b*c)-2*e^(c*(a+b*x))*sqrt(coth(a*c+b*c*x)^2)*tanh(a*c+b*c*x)/((1-e^(2*c*(a+b*x)))^2*b*c)+3*e^(c*(a+b*x))*sqrt(coth(a*c+b*c*x)^2)*tanh(a*c+b*c*x)/((1-e^(2*c*(a+b*x)))*b*c)-3*atanh(e^(c*(a+b*x)))*sqrt(coth(a*c+b*c*x)^2)*tanh(a*c+b*c*x)/(b*c)", []string{"a", "b", "c", "e"}},
		{"e^(c*(a+b*x))*(coth(a*c+b*c*x)^2)^(5/2)", "e^(c*(a+b*x))*sqrt(coth(a*c+b*c*x)^2)*tanh(a*c+b*c*x)/(b*c)-4*e^(c*(a+b*x))*sqrt(coth(a*c+b*c*x)^2)*tanh(a*c+b*c*x)/((1-e^(2*c*(a+b*x)))^4*b*c)+26/3*e^(c*(a+b*x))*sqrt(coth(a*c+b*c*x)^2)*tanh(a*c+b*c*x)/((1-e^(2*c*(a+b*x)))^3*b*c)-55/6*e^(c*(a+b*x))*sqrt(coth(a*c+b*c*x)^2)*tanh(a*c+b*c*x)/((1-e^(2*c*(a+b*x)))^2*b*c)+25/4*e^(c*(a+b*x))*sqrt(coth(a*c+b*c*x)^2)*tanh(a*c+b*c*x)/((1-e^(2*c*(a+b*x)))*b*c)-15/4*atanh(e^(c*(a+b*x)))*sqrt(coth(a*c+b*c*x)^2)*tanh(a*c+b*c*x)/(b*c)", []string{"a", "b", "c", "e"}},
		{"e^(c*(a+b*x))/sqrt(tanh(a*c+b*c*x)^2)", "e^(c*(a+b*x))*tanh(a*c+b*c*x)/(b*c*sqrt(tanh(a*c+b*c*x)^2))-2*atanh(e^(c*(a+b*x)))*tanh(a*c+b*c*x)/(b*c*sqrt(tanh(a*c+b*c*x)^2))", []string{"a", "b", "c", "e"}},
		{"e^(c*(a+b*x))/(tanh(a*c+b*c*x)^2)^(3/2)", "e^(c*(a+b*x))*tanh(a*c+b*c*x)/(b*c*sqrt(tanh(a*c+b*c*x)^2))-2*e^(c*(a+b*x))*tanh(a*c+b*c*x)/((1-e^(2*c*(a+b*x)))^2*b*c*sqrt(tanh(a*c+b*c*x)^2))+3*e^(c*(a+b*x))*tanh(a*c+b*c*x)/((1-e^(2*c*(a+b*x)))*b*c*sqrt(tanh(a*c+b*c*x)^2))-3*atanh(e^(c*(a+b*x)))*tanh(a*c+b*c*x)/(b*c*sqrt(tanh(a*c+b*c*x)^2))", []string{"a", "b", "c", "e"}},
		{"e^(c*(a+b*x))*sqrt(sech(a*c+b*c*x)^2)", "cosh(a*c+b*c*x)*log(1+e^(2*c*(a+b*x)))*sqrt(sech(a*c+b*c*x)^2)/(b*c)", []string{"a", "b", "c", "e"}},
		{"e^x*sech(4*x)", "-1/2*arctan((-2*e^x+sqrt(2+sqrt(2)))/sqrt(2-sqrt(2)))/sqrt(2*(2-sqrt(2)))+1/2*arctan((2*e^x+sqrt(2+sqrt(2)))/sqrt(2-sqrt(2)))/sqrt(2*(2-sqrt(2)))-1/4*log(1+e^(2*x)-e^x*sqrt(2-sqrt(2)))/sqrt(2*(2-sqrt(2)))+1/4*log(1+e^(2*x)+e^x*sqrt(2-sqrt(2)))/sqrt(2*(2-sqrt(2)))+1/2*arctan((-2*e^x+sqrt(2-sqrt(2)))/sqrt(2+sqrt(2)))/sqrt(2*(2+sqrt(2)))-1/2*arctan((2*e^x+sqrt(2-sqrt(2)))/sqrt(2+sqrt(2)))/sqrt(2*(2+sqrt(2)))+1/4*log(1+e^(2*x)-e^x*sqrt(2+sqrt(2)))/sqrt(2*(2+sqrt(2)))-1/4*log(1+e^(2*x)+e^x*sqrt(2+sqrt(2)))/sqrt(2*(2+sqrt(2)))", []string{"e"}},
		{"e^x*sech(4*x)^2", "-1/2*e^x/(1+e^(8*x))-1/32*log(1+e^(2*x)-e^x*sqrt(2-sqrt(2)))*sqrt(2-sqrt(2))+1/32*log(1+e^(2*x)+e^x*sqrt(2-sqrt(2)))*sqrt(2-sqrt(2))-1/8*arctan((-2*e^x+sqrt(2-sqrt(2)))/sqrt(2+sqrt(2)))/sqrt(2*(2-sqrt(2)))+1/8*arctan((2*e^x+sqrt(2-sqrt(2)))/sqrt(2+sqrt(2)))/sqrt(2*(2-sqrt(2)))-1/32*log(1+e^(2*x)-e^x*sqrt(2+sqrt(2)))*sqrt(2+sqrt(2))+1/32*log(1+e^(2*x)+e^x*sqrt(2+sqrt(2)))*sqrt(2+sqrt(2))-1/8*arctan((-2*e^x+sqrt(2+sqrt(2)))/sqrt(2-sqrt(2)))/sqrt(2*(2+sqrt(2)))+1/8*arctan((2*e^x+sqrt(2+sqrt(2)))/sqrt(2-sqrt(2)))/sqrt(2*(2+sqrt(2)))", []string{"e"}},
		{"e^x*tanh(4*x)", "e^x+1/8*log(1+e^(2*x)-e^x*sqrt(2-sqrt(2)))*sqrt(2-sqrt(2))-1/8*log(1+e^(2*x)+e^x*sqrt(2-sqrt(2)))*sqrt(2-sqrt(2))+1/2*arctan((-2*e^x+sqrt(2-sqrt(2)))/sqrt(2+sqrt(2)))/sqrt(2*(2-sqrt(2)))-1/2*arctan((2*e^x+sqrt(2-sqrt(2)))/sqrt(2+sqrt(2)))/sqrt(2*(2-sqrt(2)))+1/8*log(1+e^(2*x)-e^x*sqrt(2+sqrt(2)))*sqrt(2+sqrt(2))-1/8*log(1+e^(2*x)+e^x*sqrt(2+sqrt(2)))*sqrt(2+sqrt(2))+1/2*arctan((-2*e^x+sqrt(2+sqrt(2)))/sqrt(2-sqrt(2)))/sqrt(2*(2+sqrt(2)))-1/2*arctan((2*e^x+sqrt(2+sqrt(2)))/sqrt(2-sqrt(2)))/sqrt(2*(2+sqrt(2)))", []string{"e"}},
		{"e^x*tanh(4*x)^2", "e^x+1/2*e^x/(1+e^(8*x))+1/32*log(1+e^(2*x)-e^x*sqrt(2-sqrt(2)))*sqrt(2-sqrt(2))-1/32*log(1+e^(2*x)+e^x*sqrt(2-sqrt(2)))*sqrt(2-sqrt(2))+1/8*arctan((-2*e^x+sqrt(2-sqrt(2)))/sqrt(2+sqrt(2)))/sqrt(2*(2-sqrt(2)))-1/8*arctan((2*e^x+sqrt(2-sqrt(2)))/sqrt(2+sqrt(2)))/sqrt(2*(2-sqrt(2)))+1/32*log(1+e^(2*x)-e^x*sqrt(2+sqrt(2)))*sqrt(2+sqrt(2))-1/32*log(1+e^(2*x)+e^x*sqrt(2+sqrt(2)))*sqrt(2+sqrt(2))+1/8*arctan((-2*e^x+sqrt(2+sqrt(2)))/sqrt(2-sqrt(2)))/sqrt(2*(2+sqrt(2)))-1/8*arctan((2*e^x+sqrt(2+sqrt(2)))/sqrt(2-sqrt(2)))/sqrt(2*(2+sqrt(2)))", []string{"e"}},
	}
	for _, row := range rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			result, err := IntegrateStringWithParams(row.integrand, "x", row.params)
			if err != nil {
				t.Fatalf("%q: %v", row.integrand, err)
			}
			if IsNoElementaryAnswerOutput(result) {
				t.Fatalf("%q: no antiderivative: %s", row.integrand, result)
			}
			if strings.Contains(result, "omega(") {
				t.Fatalf("%q: answer spells roots of unity as omega(n,k), which no verifier evaluates: %s", row.integrand, result)
			}
			if !RubiResultEquivalent(row.integrand, "x", result, row.expected) {
				t.Fatalf("%q:\n  got  %s\n  RUBI %s", row.integrand, result, row.expected)
			}
		})
	}
}

// The sign factor must be present: sqrt(coth^2) is -coth where coth < 0, so an answer without the
// locally constant factor sqrt(coth(..)^2)/coth(..) is wrong on that component.
func TestKappaFactorKeptForSqrtOfSquaredHyperbolic(t *testing.T) {
	for _, src := range []string{
		"exp(c*(a+b*x))*sqrt(coth(a*c+b*c*x)^2)",
		"exp(c*(a+b*x))*sqrt(sech(a*c+b*c*x)^2)",
	} {
		result, err := IntegrateStringWithParams(src, "x", []string{"a", "b", "c"})
		if err != nil {
			t.Fatalf("%q: %v", src, err)
		}
		if IsNoElementaryAnswerOutput(result) {
			t.Fatalf("%q: no antiderivative: %s", src, result)
		}
		if !strings.Contains(result, "sqrt(coth(a*c + b*c*x)^2)/coth(a*c + b*c*x)") && !strings.Contains(result, "sqrt(sech(a*c + b*c*x)^2)/sech(a*c + b*c*x)") {
			t.Fatalf("%q: the locally constant sign factor is missing from %s", src, result)
		}
	}
}

// RUBI 6.2.1 rows sqrt(a+a*cosh(c+d*x))/x^k and (a+a*cosh(x))^(3/2)/x^k (batch 16): a + a*cosh(theta) is
// 2*a*cosh(theta/2)^2, a constant times a square, so the half-angle square-radicand route applies with
// Q = cosh(theta/2) and the locally constant factor sqrt(a+a*cosh(theta))/cosh(theta/2); the inner
// integrals cosh(theta/2)^k/x^m are Ei/Shi/Chi primitives. The route recognized the circular squares
// c0*(1 +- cos), c0*(1 +- sin) only.
func TestHalfAngleSquareCoshRubiRowsB16(t *testing.T) {
	rows := []struct {
		integrand, expected string
		params              []string
	}{
		{"sqrt(a+a*cosh(x))/x", "Chi(1/2*x)*sech(1/2*x)*sqrt(a+a*cosh(x))", []string{"a"}},
		{"sqrt(a+a*cosh(x))/x^2", "-sqrt(a+a*cosh(x))/x+1/2*sech(1/2*x)*Shi(1/2*x)*sqrt(a+a*cosh(x))", []string{"a"}},
		{"sqrt(a+a*cosh(c+d*x))/x", "Chi(1/2*d*x)*cosh(1/2*c)*sech(1/2*c+1/2*d*x)*sqrt(a+a*cosh(c+d*x))+sech(1/2*c+1/2*d*x)*Shi(1/2*d*x)*sinh(1/2*c)*sqrt(a+a*cosh(c+d*x))", []string{"a", "c", "d"}},
		{"sqrt(a+a*cosh(c+d*x))/x^3", "-1/2*sqrt(a+a*cosh(c+d*x))/x^2+1/8*d^2*Chi(1/2*d*x)*cosh(1/2*c)*sech(1/2*c+1/2*d*x)*sqrt(a+a*cosh(c+d*x))+1/8*d^2*sech(1/2*c+1/2*d*x)*Shi(1/2*d*x)*sinh(1/2*c)*sqrt(a+a*cosh(c+d*x))-1/4*d*sqrt(a+a*cosh(c+d*x))*tanh(1/2*c+1/2*d*x)/x", []string{"a", "c", "d"}},
		{"(a+a*cosh(x))^(3/2)/x", "3/2*a*Chi(1/2*x)*sech(1/2*x)*sqrt(a+a*cosh(x))+1/2*a*Chi(3/2*x)*sech(1/2*x)*sqrt(a+a*cosh(x))", []string{"a"}},
		{"(a+a*cosh(x))^(3/2)/x^2", "-2*a*cosh(1/2*x)^2*sqrt(a+a*cosh(x))/x+3/4*a*sech(1/2*x)*Shi(1/2*x)*sqrt(a+a*cosh(x))+3/4*a*sech(1/2*x)*Shi(3/2*x)*sqrt(a+a*cosh(x))", []string{"a"}},
		{"x*sqrt(a+a*cosh(c+d*x))", "-4*sqrt(a+a*cosh(c+d*x))/d^2+2*x*sqrt(a+a*cosh(c+d*x))*tanh(1/2*c+1/2*d*x)/d", []string{"a", "c", "d"}},
	}
	for _, row := range rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			result, err := IntegrateStringWithParams(row.integrand, "x", row.params)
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
	// The recognizer: a - a*cosh(theta) = -2*a*sinh(theta/2)^2; a + a*sinh(theta) is not a square.
	if q, ok := crsrHalfAngleSquare(mustParseExpr(t, "a-a*cosh(c+d*x)"), "x"); !ok || !strings.Contains(formatExpr(q), "sinh") {
		t.Fatalf("a-a*cosh(c+d*x): want Q = sinh((c+d*x)/2), got %v %v", q, ok)
	}
	if _, ok := crsrHalfAngleSquare(mustParseExpr(t, "a+a*sinh(c+d*x)"), "x"); ok {
		t.Fatalf("a+a*sinh(c+d*x) is not a constant times a square")
	}
	if _, ok := crsrHalfAngleSquare(mustParseExpr(t, "a+b*cosh(c+d*x)"), "x"); ok {
		t.Fatalf("a+b*cosh(c+d*x) with b != a is not a constant times a square")
	}
}

// Hyperbolic Pythagorean squares (RUBI 6.1.7 / 6.2.7 / 6.4.7 / 6.5.7 / 6.6.7 numeric rows, batch 16):
// (1+sinh^2)^(3/2) is (cosh^2)^(3/2), a constant times a square, so the constant-ratio route applies
// with the locally constant factor (1+sinh^2)^(3/2)/cosh^3; before, the exact core adjoined y^2 = cosh^2
// and failed on the reducible function algebra, or answered Undecided. The recognizer knew the
// circular identity only.
func TestPythagoreanSquareHyperbolicRubiRowsB16(t *testing.T) {
	rows := []struct {
		integrand, expected string
	}{
		{"(1+sinh(x)^2)^(3/2)", "1/3*(cosh(x)^2)^(3/2)*tanh(x)+2/3*sqrt(cosh(x)^2)*tanh(x)"},
		{"(-1-sinh(x)^2)^(3/2)", "1/3*(-cosh(x)^2)^(3/2)*tanh(x)-2/3*sqrt(-cosh(x)^2)*tanh(x)"},
		{"(-1+cosh(x)^2)^(3/2)", "1/3*coth(x)*(sinh(x)^2)^(3/2)-2/3*coth(x)*sqrt(sinh(x)^2)"},
		{"(-1+coth(x)^2)^(3/2)", "1/2*atanh(coth(x)/sqrt(csch(x)^2))-1/2*coth(x)*sqrt(csch(x)^2)"},
		{"(1-sech(x)^2)^(3/2)", "coth(x)*log(cosh(x))*sqrt(tanh(x)^2)-1/2*coth(x)*(tanh(x)^2)^(3/2)"},
		{"(-1+sech(x)^2)^(3/2)", "-coth(x)*log(cosh(x))*sqrt(-tanh(x)^2)+1/2*sqrt(-tanh(x)^2)*tanh(x)"},
		{"(1+csch(x)^2)^(3/2)", "-1/2*(coth(x)^2)^(3/2)*tanh(x)+log(sinh(x))*sqrt(coth(x)^2)*tanh(x)"},
	}
	for _, row := range rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			result, err := IntegrateString(row.integrand, "x")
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
	// The recognizer, with the sign relation each identity needs.
	for _, tc := range []struct{ sum, complement string }{
		{"1+sinh(c+d*x)^2", "cosh"}, {"a-a*cosh(c+d*x)^2", "sinh"}, {"3-3*tanh(x)^2", "sech"},
		{"1-sech(x)^2", "tanh"}, {"b*coth(x)^2-b", "csch"}, {"1+csch(x)^2", "coth"},
	} {
		c, ok := crsrPythagoreanComplement(mustParseExpr(t, tc.sum), "x")
		if !ok || !strings.HasPrefix(formatExpr(c), tc.complement+"(") {
			t.Fatalf("%s: want complement %s, got %v %v", tc.sum, tc.complement, c, ok)
		}
	}
	for _, sum := range []string{"1-sinh(x)^2", "1+cosh(x)^2", "1+tanh(x)^2", "1-csch(x)^2", "a+b*sinh(x)^2"} {
		if _, ok := crsrPythagoreanComplement(mustParseExpr(t, sum), "x"); ok {
			t.Fatalf("%s is not a constant times a square", sum)
		}
	}
}

// Radicals of a hyperbolic function of a logarithm (RUBI 6.5.3 / 6.6.3 rows x^m*sech(2*log(c*x))^(k/2),
// batch 16): sech(2*log(c*x)) = 2*(c*x)^2/((c*x)^4+1) exactly, a constant times the square (c*x)^2 times
// the squarefree rest 1/((c*x)^4+1), so the partial-square lemma of the constant-ratio route applies
// and the exact core integrates x^m*(c*x)^k*((c*x)^4+1)^(-k/2); the genus-1 model of the original
// radical was declined at a pole of order > 1 at infinity.
func TestPartialSquareHyperbolicOfLogRubiRowsB16(t *testing.T) {
	rows := []struct {
		integrand, expected string
		params              []string
	}{
		{"1/sech(2*log(c*x))^(1/2)", "1/2*x/sqrt(sech(2*log(c*x)))-1/2*acsch(c^2*x^2)/(c^2*x*sqrt(1+1/(c^4*x^4))*sqrt(sech(2*log(c*x))))", []string{"c"}},
		{"sech(2*log(c*x))^(1/2)/x^2", "-1/2*c^2*x*acsch(c^2*x^2)*sqrt(1+1/(c^4*x^4))*sqrt(sech(2*log(c*x)))", []string{"c"}},
		{"x^4/sech(2*log(c*x))^(3/2)", "3/16*x/((c^4+1/x^4)*sech(2*log(c*x))^(3/2))+1/8*x^5/sech(2*log(c*x))^(3/2)+3/16*atanh(sqrt(1+1/(c^4*x^4)))/(c^8*(1+1/(c^4*x^4))^(3/2)*x^3*sech(2*log(c*x))^(3/2))", []string{"c"}},
		{"sech(2*log(c*x))^(3/2)/x^4", "1/2*(c^4+1/x^4)*x*sech(2*log(c*x))^(3/2)-1/2*c^6*(1+1/(c^4*x^4))^(3/2)*x^3*acsch(c^2*x^2)*sech(2*log(c*x))^(3/2)", []string{"c"}},
		{"1/csch(2*log(c*x))^(1/2)", "1/2*x/sqrt(csch(2*log(c*x)))+1/2*acsc(c^2*x^2)/(c^2*x*sqrt(1+(-1)/(c^4*x^4))*sqrt(csch(2*log(c*x))))", []string{"c"}},
		{"x^2/csch(2*log(c*x))^(3/2)", "(-1/2)/((c^4+(-1)/x^4)*x*csch(2*log(c*x))^(3/2))+1/6*x^3/csch(2*log(c*x))^(3/2)-1/2*acsc(c^2*x^2)/(c^6*(1+(-1)/(c^4*x^4))^(3/2)*x^3*csch(2*log(c*x))^(3/2))", []string{"c"}},
	}
	for _, row := range rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			result, err := IntegrateStringWithParams(row.integrand, "x", row.params)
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
	// The rewrite T(k*log(U)) -> rational in U^k, and the partial split Q^2*R.
	for _, tc := range []struct{ call, want string }{
		{"sech(2*log(c*x))", "(2*(c*x)^2)/(((c*x)^2)^2 + 1)"},
		{"cosh(log(x))", "(x^2 + 1)/(2*x)"},
		{"tanh(3*log(x))", "((x^3)^2 - 1)/((x^3)^2 + 1)"},
	} {
		call := mustParseExpr(t, tc.call).(*ast.CallExpr)
		got, ok := crsrHyperbolicOfLogRational(call, "x")
		if !ok {
			t.Fatalf("%s: no rational form", tc.call)
		}
		if s := strings.TrimSpace(formatExpr(got)); s != tc.want {
			t.Fatalf("%s: rational form %s, want %s", tc.call, s, tc.want)
		}
	}
	for _, call := range []string{"sech(2*x)", "sinh(log(a))", "cosh(x*log(x))", "sech((1/2)*log(x))"} {
		if _, ok := crsrHyperbolicOfLogRational(mustParseExpr(t, call).(*ast.CallExpr), "x"); ok {
			t.Fatalf("%s must not be rewritten", call)
		}
	}
	if q, rest, ok := crsrSquareRootSplit(mustParseExpr(t, "sech(2*log(c*x))"), "x"); !ok || len(q) != 1 || len(rest) != 1 {
		t.Fatalf("sech(2*log(c*x)): want one square factor and one rest factor, got %v %v %v", q, rest, ok)
	}
	for _, p := range []string{"cosh(x)^2", "a+b*sinh(x)^2", "sinh(x)^3"} {
		if _, _, ok := crsrSquareRootSplit(mustParseExpr(t, p), "x"); ok {
			t.Fatalf("%s: a full square or no square must not split", p)
		}
	}
}

// Radicals of a + b*sech(theta) (RUBI 6.5.3 sqrt(3+-3*sech(x)), 6.5.7 1/(a+a*sech(c+d*x))^(3/2), batch 16):
// a + b*sech(theta) = (a*cosh(theta) + b)/cosh(theta) as values, so the quotient split of the
// constant-ratio route applies, and a*cosh(theta) + a is then the half-angle square 2*a*cosh(theta/2)^2.
func TestSumWithSechToQuotientRubiRowsB16(t *testing.T) {
	rows := []struct {
		integrand, expected string
		params              []string
	}{
		{"sqrt(3+3*sech(x))", "2*atanh(tanh(x)/sqrt(1+sech(x)))*sqrt(3)", []string{}},
		{"sqrt(3-3*sech(x))", "2*atanh(tanh(x)/sqrt(1-sech(x)))*sqrt(3)", []string{}},
		{"1/(a+a*sech(c+d*x))^(3/2)", "2*atanh(sqrt(a)*tanh(c+d*x)/sqrt(a+a*sech(c+d*x)))/(a^(3/2)*d)-5/2*atanh(sqrt(a)*tanh(c+d*x)/(sqrt(2)*sqrt(a+a*sech(c+d*x))))/(a^(3/2)*d*sqrt(2))-1/2*tanh(c+d*x)/(d*(a+a*sech(c+d*x))^(3/2))", []string{"a", "c", "d"}},
	}
	for _, row := range rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			result, err := IntegrateStringWithParams(row.integrand, "x", row.params)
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
	for _, tc := range []struct{ sum, want string }{
		{"3+3*sech(x)", "(3*cosh(x) + 3)/cosh(x)"},
		{"a-b*csch(c+d*x)", "(a*sinh(c + d*x) + -b)/sinh(c + d*x)"},
		{"1+2/cos(x)", "(1*cos(x) + 2)/cos(x)"},
	} {
		got, ok := crsrSumToQuotient(mustParseExpr(t, tc.sum), "x")
		if !ok {
			t.Fatalf("%s: not combined", tc.sum)
		}
		if s := strings.TrimSpace(formatExpr(got)); s != tc.want {
			t.Fatalf("%s: combined as %s, want %s", tc.sum, s, tc.want)
		}
	}
	for _, sum := range []string{"a+b*cosh(x)", "sech(x)+csch(x)", "a+b*sech(x)+c*sech(2*x)", "sech(x)"} {
		if _, ok := crsrSumToQuotient(mustParseExpr(t, sum), "x"); ok {
			t.Fatalf("%s must not be combined", sum)
		}
	}
}
