package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// Ferratica-mdz9k: radicands of the form kappa*Q^2 (kappa free of x). The route returns
// P^(k/2)/Q^k times an antiderivative of Q^k*rest; see integrate_constant_ratio_square_radicand.go.

func parseCRSR(t *testing.T, s string) (answer string, ok bool, exact bool, elapsed time.Duration) {
	t.Helper()
	expr, errs := parser.Parse(s)
	if len(errs) > 0 || expr == nil {
		t.Fatalf("parse %q: %v", s, errs)
	}
	start := time.Now()
	proof := false
	answer, ok = tryIntegrateConstantRatioSquareRadicand(expr, "x", &proof, nil)
	return answer, ok, proof, time.Since(start)
}

func TestConstantRatioSquareRadicandPositive(t *testing.T) {
	rows := []string{
		// product form
		"(a*sin(x)^2)^(1/2)",
		"(a*sin(x)^2)^(3/2)",
		"(a*sin(x)^2)^(5/2)",
		"1/(a*sin(x)^2)^(1/2)",
		"1/(a*sin(x)^2)^(3/2)",
		"1/(a*sin(x)^2)^(5/2)",
		"(a*sin(x)^4)^(1/2)",
		"(a*sin(x)^4)^(5/2)",
		"1/(a*sin(x)^4)^(3/2)",
		"(a*cos(x)^2)^(3/2)",
		"1/(a*cos(x)^4)^(1/2)",
		// Pythagorean form
		"(a-a*sin(x)^2)^(1/2)",
		"(a-a*sin(x)^2)^(5/2)",
		"1/(a-a*sin(x)^2)^(3/2)",
		"cot(e+f*x)^2*sqrt(a-a*sin(e+f*x)^2)",
		"cot(e+f*x)^8/(a-a*sin(e+f*x)^2)^(3/2)",
		"sqrt(a-a*sin(e+f*x)^2)*tan(e+f*x)^6",
		"tan(e+f*x)^4/sqrt(a-a*sin(e+f*x)^2)",
		// variations
		"sqrt(3*x^2)*x",
		"(b*sin(2*x+1)^2)^(3/2)*cos(2*x+1)",
		"sqrt(a-a*cos(x)^2)/sin(x)^2",
		"-sqrt(3*x^2)*x",
		"x/sqrt(a*x^2)",
		"sqrt(a*x^4)/x",
		"sqrt(4-4*sin(x)^2)*sin(x)",
		"sqrt(1-cos(x)^2)*cos(x)",
		"sqrt(a*sin(x)^2/cos(x)^2)*cos(x)",
		"sqrt(a*sin(x)^2)*sqrt(b*cos(x)^2)",
		"(a*sin(2*x)^2)^(3/2)/cos(2*x)",
	}
	for _, row := range rows {
		row := row
		t.Run(row, func(t *testing.T) {
			ans, ok, exact, elapsed := parseCRSR(t, row)
			if !ok {
				t.Fatalf("route declined %q", row)
			}
			t.Logf("%s => %s  [exact=%v, %v]", row, ans, exact, elapsed)
			if got := verifyRenderedAnswerNumeric(row, ans, "x"); got != renderedMatch {
				t.Fatalf("answer %q does not match integrand %q numerically (verdict %v)", ans, row, got)
			}
			tampered := "(101/100)*(" + ans + ")"
			switch got := verifyRenderedAnswerNumeric(row, tampered, "x"); got {
			case renderedMatch:
				t.Fatalf("tampered answer %q was accepted: the verifier has no power here", tampered)
			case renderedMismatch:
				t.Logf("tamper control: mismatch")
			default:
				t.Logf("tamper control: 1.01*ans declined")
				doubled := "2*(" + ans + ")"
				if v := verifyRenderedAnswerNumeric(row, doubled, "x"); v != renderedMismatch {
					t.Fatalf("tamper control: 1.01*ans declined and 2*ans is %v, want mismatch", v)
				}
			}
		})
	}
}

func TestConstantRatioSquareRadicandDeclines(t *testing.T) {
	rows := []string{
		"sqrt(a+b*sin(x)^2)",   // b != -a: not a square
		"sqrt(a*sin(x))",       // odd exponent of an x-dependent factor
		"sqrt(a*sin(x)^2+1)",   // 1 + a is not identically 0
		"(a*sin(x)^2)^(1/3)",   // denominator 3: not a square-root radical
		"cos(x)/(1+sin(x))",    // no radical at all
		"sqrt(a-a*sin(x)^3)",   // not quadratic in the trig function
		"sqrt(a-a*sin(x)^2*x)", // an extra x-dependent factor in the quadratic term
		"sqrt(a-a*sin(x)^2+x)", // an x-dependent coefficient
		"sqrt(a)*x",            // a radical free of x
		"sqrt(a-a*sin(x)*cos(x))",
	}
	for _, row := range rows {
		row := row
		t.Run(row, func(t *testing.T) {
			ans, ok, _, _ := parseCRSR(t, row)
			if ok {
				t.Fatalf("route should decline %q, returned %q", row, ans)
			}
		})
	}
}

// The mathematical content: for an odd k the principal power P^(k/2) over Q^k is a locally
// constant function, so the multiplier passes through D. Spot-check the shape of the answer: the
// radical keeps the integrand's own radicand text and the cofactor is an integer power.
func TestConstantRatioSquareRadicandAnswerShape(t *testing.T) {
	ans, ok, _, _ := parseCRSR(t, "(a*sin(x)^2)^(5/2)")
	if !ok {
		t.Fatal("declined")
	}
	for _, want := range []string{"(a*sin(x)^2)^(5/2)", "sin(x)^5"} {
		if !strings.Contains(ans, want) {
			t.Fatalf("answer %q lacks %q", ans, want)
		}
	}
}

// requireCRSRMatchAndTamper checks the answer numerically and that a 1% tamper is not accepted.
func requireCRSRMatchAndTamper(t *testing.T, row, ans string) {
	t.Helper()
	if got := verifyRenderedAnswerNumeric(row, ans, "x"); got != renderedMatch {
		t.Fatalf("answer %q does not match integrand %q numerically (verdict %v)", ans, row, got)
	}
	tampered := "(101/100)*(" + ans + ")"
	switch got := verifyRenderedAnswerNumeric(row, tampered, "x"); got {
	case renderedMatch:
		t.Fatalf("tampered answer %q was accepted: the verifier has no power here", tampered)
	case renderedMismatch:
		t.Logf("tamper control: mismatch")
	default:
		t.Logf("tamper control: 1.01*ans declined")
		doubled := "2*(" + ans + ")"
		if v := verifyRenderedAnswerNumeric(row, doubled, "x"); v != renderedMismatch {
			t.Fatalf("tamper control: 1.01*ans declined and 2*ans is %v, want mismatch", v)
		}
	}
}

// Radical PAIRS with a constant ratio or product (the lemma in the route's doc comment):
// P1 = kappa*P2*Q^2 or P1*P2 = kappa*Q^2, including the reciprocal pair sec/cos, csc/sin.
func TestConstantRatioSquareRadicandPairs(t *testing.T) {
	rows := []string{
		// ratio: b*cos(theta) against cos(theta)
		"(b*cos(c+d*x))^(1/2)/cos(c+d*x)^(3/2)",
		"(b*cos(c+d*x))^(5/2)/cos(c+d*x)^(15/2)",
		"1/(cos(c+d*x)^(1/2)*(b*cos(c+d*x))^(3/2))",
		"cos(c+d*x)^(3/2)/(b*cos(c+d*x))^(5/2)",
		"(A+B*cos(c+d*x))/(cos(c+d*x)^(3/2)*(b*cos(c+d*x))^(3/2))",
		"(A+B*cos(c+d*x)+C*cos(c+d*x)^2)*sqrt(b*cos(c+d*x))/cos(c+d*x)^(11/2)",
		// product / reciprocal: sec(theta) against cos(theta)
		"sec(c+d*x)^(3/2)/sqrt(1+cos(c+d*x))",
		"1/(sec(c+d*x)^(1/2)*sqrt(1+cos(c+d*x)))",
		"sec(c+d*x)^(5/2)/(a+a*cos(c+d*x))^(3/2)",
		"(A+B*cos(c+d*x))*sec(c+d*x)^(7/2)/sqrt(a+a*cos(c+d*x))",
		"(A+C*cos(c+d*x)^2)/((a+a*cos(c+d*x))^(5/2)*sec(c+d*x)^(3/2))",
		"csc(e+f*x)^(1/2)*sqrt(a+a*sin(e+f*x))/(c+d*sin(e+f*x))",
		// variations
		"(b*sin(x))^(1/2)/sin(x)^(3/2)",
		"sqrt(b*sin(x))*sqrt(csc(x))",
		"sqrt(sec(x))*sqrt(b*cos(x))",
		"sqrt(2*x)/sqrt(x)",
	}
	for _, row := range rows {
		row := row
		t.Run(row, func(t *testing.T) {
			ans, ok, exact, elapsed := parseCRSR(t, row)
			if !ok {
				t.Fatalf("route declined %q", row)
			}
			t.Logf("%s => %s  [exact=%v, %v]", row, ans, exact, elapsed)
			requireCRSRMatchAndTamper(t, row, ans)
		})
	}
}

func TestConstantRatioSquareRadicandPairDeclines(t *testing.T) {
	rows := []string{
		"sqrt(x)*sqrt(1+x)",             // radicands unrelated
		"sqrt(cos(x))*sqrt(1+cos(x))",   // cos/(1+cos) is not kappa*Q^2, cos*(1+cos) neither
		"sqrt(b*cos(x))/sqrt(sin(x))",   // cos/sin: not a square class
		"sqrt(sec(x))",                  // reciprocal reduction leaves cos^(-1/2): elliptic, no elementary answer
		"(b*cos(x))^(1/3)/cos(x)^(1/3)", // denominator 3: not a square-root radical
	}
	for _, row := range rows {
		row := row
		t.Run(row, func(t *testing.T) {
			ans, ok, _, _ := parseCRSR(t, row)
			if ok {
				t.Fatalf("route should decline %q, returned %q", row, ans)
			}
		})
	}
}
