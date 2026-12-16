package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
	"ferratica/parser"
)

// The integrands of RUBI batch 09 that the user's test server left unanswered on 2026-12-03 (Ferratica-c5vv0): each is a
// sum of functions of one logarithm times powers of the affine forms in its argument (integrate_log_chart.go).
var logChartReportedRows = []b09Case{
	{"e^(log((d+e*x)^n)^2)*(d+e*x)^m", "d,e,m,n"},                                                    // 2Exponentials22 585
	{"F^(f*(a+b*log(c*(d+e*x)^n)^2))*(d*g+e*g*x)^m", "F,a,b,c,d,e,f,g,m,n"},                          // 2Exponentials22 586
	{"F^(f*(a+b*log(c*(d+e*x)^n)^2))*(d*g+e*g*x)^2", "F,a,b,c,d,e,f,g,n"},                            // 2Exponentials22 587
	{"F^(f*(a+b*log(c*(d+e*x)^n)^2))*(d*g+e*g*x)", "F,a,b,c,d,e,f,g,n"},                              // 2Exponentials22 588
	{"F^(f*(a+b*log(c*(d+e*x)^n)^2))", "F,a,b,c,d,e,f,n"},                                            // 2Exponentials22 589
	{"F^(f*(a+b*log(c*(d+e*x)^n)^2))/(d*g+e*g*x)^2", "F,a,b,c,d,e,f,g,n"},                            // 2Exponentials22 591
	{"F^(f*(a+b*log(c*(d+e*x)^n)^2))/(d*g+e*g*x)^3", "F,a,b,c,d,e,f,g,n"},                            // 2Exponentials22 592
	{"F^(f*(a+b*log(c*(d+e*x)^n)^2))*(g+h*x)^3", "F,a,b,c,d,e,f,g,h,n"},                              // 2Exponentials22 594
	{"F^(f*(a+b*log(c*(d+e*x)^n)^2))*(g+h*x)^2", "F,a,b,c,d,e,f,g,h,n"},                              // 2Exponentials22 595
	{"F^(f*(a+b*log(c*(d+e*x)^n)^2))*(g+h*x)", "F,a,b,c,d,e,f,g,h,n"},                                // 2Exponentials22 596
	{"F^(f*(a+b*log(c*(d+e*x)^n))^2)*(d*g+e*g*x)^m", "F,a,b,c,d,e,f,g,m,n"},                          // 2Exponentials22 601
	{"F^(f*(a+b*log(c*(d+e*x)^n))^2)*(d*g+e*g*x)^2", "F,a,b,c,d,e,f,g,n"},                            // 2Exponentials22 602
	{"F^(f*(a+b*log(c*(d+e*x)^n))^2)*(d*g+e*g*x)", "F,a,b,c,d,e,f,g,n"},                              // 2Exponentials22 603
	{"F^(f*(a+b*log(c*(d+e*x)^n))^2)", "F,a,b,c,d,e,f,n"},                                            // 2Exponentials22 604
	{"F^(f*(a+b*log(c*(d+e*x)^n))^2)/(d*g+e*g*x)^2", "F,a,b,c,d,e,f,g,n"},                            // 2Exponentials22 606
	{"F^(f*(a+b*log(c*(d+e*x)^n))^2)/(d*g+e*g*x)^3", "F,a,b,c,d,e,f,g,n"},                            // 2Exponentials22 607
	{"F^(f*(a+b*log(c*(d+e*x)^n))^2)*(g+h*x)^3", "F,a,b,c,d,e,f,g,h,n"},                              // 2Exponentials22 609
	{"F^(f*(a+b*log(c*(d+e*x)^n))^2)*(g+h*x)^2", "F,a,b,c,d,e,f,g,h,n"},                              // 2Exponentials22 610
	{"F^(f*(a+b*log(c*(d+e*x)^n))^2)*(g+h*x)", "F,a,b,c,d,e,f,g,h,n"},                                // 2Exponentials22 611
	{"x^3*sqrt(log(a*x^n))", "a,n"},                                                                  // Logarithms31 113
	{"x^2*sqrt(log(a*x^n))", "a,n"},                                                                  // Logarithms31 114
	{"x*sqrt(log(a*x^n))", "a,n"},                                                                    // Logarithms31 115
	{"sqrt(log(a*x^n))", "a,n"},                                                                      // Logarithms31 116
	{"sqrt(log(a*x^n))/x^2", "a,n"},                                                                  // Logarithms31 118
	{"sqrt(log(a*x^n))/x^3", "a,n"},                                                                  // Logarithms31 119
	{"x^3/sqrt(log(a*x^n))", "a,n"},                                                                  // Logarithms31 127
	{"x^2/sqrt(log(a*x^n))", "a,n"},                                                                  // Logarithms31 128
	{"x/sqrt(log(a*x^n))", "a,n"},                                                                    // Logarithms31 129
	{"1/sqrt(log(a*x^n))", "a,n"},                                                                    // Logarithms31 130
	{"1/(x^2*sqrt(log(a*x^n)))", "a,n"},                                                              // Logarithms31 132
	{"1/(x^3*sqrt(log(a*x^n)))", "a,n"},                                                              // Logarithms31 133
	{"1/((a*g+b*g*x)^2*(A+B*log(e*((a+b*x)/(c+d*x))^n)))", "A,B,a,b,c,d,e,g,n"},                      // Logarithms32 21
	{"1/((a*g+b*g*x)^3*(A+B*log(e*((a+b*x)/(c+d*x))^n)))", "A,B,a,b,c,d,e,g,n"},                      // Logarithms32 22
	{"1/((a*g+b*g*x)^2*(A+B*log(e*((a+b*x)/(c+d*x))^n))^2)", "A,B,a,b,c,d,e,g,n"},                    // Logarithms32 26
	{"1/((a*g+b*g*x)^3*(A+B*log(e*((a+b*x)/(c+d*x))^n))^2)", "A,B,a,b,c,d,e,g,n"},                    // Logarithms32 27
	{"1/((c*g+d*g*x)^3*(A+B*log(e*((a+b*x)/(c+d*x))^n)))", "A,B,a,b,c,d,e,g,n"},                      // Logarithms32 50
	{"1/((c*g+d*g*x)^3*(A+B*log(e*((a+b*x)/(c+d*x))^n))^2)", "A,B,a,b,c,d,e,g,n"},                    // Logarithms32 55
	{"1/((a*g+b*g*x)^2*(A+B*log(e*(a+b*x)^n/(c+d*x)^n)))", "A,B,a,b,c,d,e,g,n"},                      // Logarithms32 171
	{"(A+B*log(e*((a+b*x)/(c+d*x))^n))/((a*g+b*g*x)^4*(c*i+d*i*x)^2)", "A,B,a,b,c,d,e,g,n"},          // 3Logarithms32 149
	{"(A+B*log(e*((a+b*x)/(c+d*x))^n))/((a*g+b*g*x)^3*(c*i+d*i*x)^3)", "A,B,a,b,c,d,e,g,n"},          // 3Logarithms32 156
	{"(a*g+b*g*x)^m*(c*i+d*i*x)^(-2-m)*(A+B*log(e*((a+b*x)/(c+d*x))^n))^p", "A,B,a,b,c,d,e,g,m,n,p"}, // 3Logarithms32 209
	{"(a*g+b*g*x)^(-2-m)*(c*i+d*i*x)^m*(A+B*log(e*((a+b*x)/(c+d*x))^n))^p", "A,B,a,b,c,d,e,g,m,n,p"}, // 3Logarithms32 210
	{"(a*g+b*g*x)^m*(c*i+d*i*x)^(-2-m)/(A+B*log(e*((a+b*x)/(c+d*x))^n))", "A,B,a,b,c,d,e,g,m,n"},     // 3Logarithms32 214
	{"(a*g+b*g*x)^m*(c*i+d*i*x)^(-2-m)/(A+B*log(e*((a+b*x)/(c+d*x))^n))^2", "A,B,a,b,c,d,e,g,m,n"},   // 3Logarithms32 215
	{"(a*g+b*g*x)^m*(c*i+d*i*x)^(-2-m)/(A+B*log(e*((a+b*x)/(c+d*x))^n))^3", "A,B,a,b,c,d,e,g,m,n"},   // 3Logarithms32 216
	{"(a*g+b*g*x)^(-2-m)*(c*i+d*i*x)^m/(A+B*log(e*((a+b*x)/(c+d*x))^n))", "A,B,a,b,c,d,e,g,m,n"},     // 3Logarithms32 220
	{"(a*g+b*g*x)^(-2-m)*(c*i+d*i*x)^m/(A+B*log(e*((a+b*x)/(c+d*x))^n))^2", "A,B,a,b,c,d,e,g,m,n"},   // 3Logarithms32 221
	{"(a*g+b*g*x)^(-2-m)*(c*i+d*i*x)^m/(A+B*log(e*((a+b*x)/(c+d*x))^n))^3", "A,B,a,b,c,d,e,g,m,n"},   // 3Logarithms32 222
	{"(a*g+b*g*x)^m*(c*i+d*i*x)^(-2-m)*(A+B*log(e*(a+b*x)^n/(c+d*x)^n))^p", "A,B,a,b,c,d,e,g,m,n,p"}, // 3Logarithms32 225
	{"(a*g+b*g*x)^(-2-m)*(c*i+d*i*x)^m*(A+B*log(e*(a+b*x)^n/(c+d*x)^n))^p", "A,B,a,b,c,d,e,g,m,n,p"}, // 3Logarithms32 226
	{"(a+b*x)^m*(c+d*x)^(-2-m)/log(e*(a+b*x)^n/(c+d*x)^n)", "a,b,c,d,e,m,n"},                         // 3Logarithms32 239
	{"(a+b*x)^3/((c+d*x)^5*log(e*((a+b*x)/(c+d*x))^n))", "a,b,c,d,e,n"},                              // 3Logarithms32 240
	{"(a+b*x)^2/((c+d*x)^4*log(e*((a+b*x)/(c+d*x))^n))", "a,b,c,d,e,n"},                              // 3Logarithms32 241
	{"(a+b*x)/((c+d*x)^3*log(e*((a+b*x)/(c+d*x))^n))", "a,b,c,d,e,n"},                                // 3Logarithms32 242
	{"1/((a+b*x)^2*log(e*((a+b*x)/(c+d*x))^n))", "a,b,c,d,e,n"},                                      // 3Logarithms32 245
	{"(c+d*x)/((a+b*x)^3*log(e*((a+b*x)/(c+d*x))^n))", "a,b,c,d,e,n"},                                // 3Logarithms32 246
	{"(c+d*x)^2/((a+b*x)^4*log(e*((a+b*x)/(c+d*x))^n))", "a,b,c,d,e,n"},                              // 3Logarithms32 247
	{"(f+g*x)^2*sqrt(a+b*log(c*(d+e*x)^n))", "a,b,c,d,e,f,g,n"},                                      // Logarithms3 104
	{"(f+g*x)*sqrt(a+b*log(c*(d+e*x)^n))", "a,b,c,d,e,f,g,n"},                                        // Logarithms3 105
	{"sqrt(a+b*log(c*(d+e*x)^n))", "a,b,c,d,e,n"},                                                    // Logarithms3 106
	{"(f+g*x)^3/sqrt(a+b*log(c*(d+e*x)^n))", "a,b,c,d,e,f,g,n"},                                      // Logarithms3 122
	{"(f+g*x)^2/sqrt(a+b*log(c*(d+e*x)^n))", "a,b,c,d,e,f,g,n"},                                      // Logarithms3 123
	{"(f+g*x)/sqrt(a+b*log(c*(d+e*x)^n))", "a,b,c,d,e,f,g,n"},                                        // Logarithms3 124
	{"1/sqrt(a+b*log(c*(d+e*x)^n))", "a,b,c,d,e,n"},                                                  // Logarithms3 125
	{"(g+h*x)^2*sqrt(a+b*log(c*(d*(e+f*x)^p)^q))", "a,b,c,d,e,f,g,h,p,q"},                            // Logarithms3 459
	{"(g+h*x)*sqrt(a+b*log(c*(d*(e+f*x)^p)^q))", "a,b,c,d,e,f,g,h,p,q"},                              // Logarithms3 460
	{"sqrt(a+b*log(c*(d*(e+f*x)^p)^q))", "a,b,c,d,e,f,p,q"},                                          // Logarithms3 461
	{"(g+h*x)^2/sqrt(a+b*log(c*(d*(e+f*x)^p)^q))", "a,b,c,d,e,f,g,h,p,q"},                            // Logarithms3 469
	{"(g+h*x)/sqrt(a+b*log(c*(d*(e+f*x)^p)^q))", "a,b,c,d,e,f,g,h,p,q"},                              // Logarithms3 470
	{"1/sqrt(a+b*log(c*(d*(e+f*x)^p)^q))", "a,b,c,d,e,f,p,q"},                                        // Logarithms3 471
	{"log(c*x^n)^(-1+q)*(a*x^m+b*log(c*x^n)^q)^3/x", "a,b,c,m,n,q"},                                  // 3Logarithms33 1
	{"log(c*x^n)^(-1+q)*(a*x^m+b*log(c*x^n)^q)^2/x", "a,b,c,m,n,q"},                                  // 3Logarithms33 2
	{"log(c*x^n)^(-1+q)*(a*x^m+b*log(c*x^n)^q)/x", "a,b,c,m,n,q"},                                    // 3Logarithms33 3
	{"(d*x^m+e*log(c*x^n)^(-1+q))*(a*x^m+b*log(c*x^n)^q)^3/x", "a,b,c,d,e,m,n,q"},                    // 3Logarithms33 30
	{"(d*x^m+e*log(c*x^n)^(-1+q))*(a*x^m+b*log(c*x^n)^q)^2/x", "a,b,c,d,e,m,n,q"},                    // 3Logarithms33 31
	{"(d*x^m+e*log(c*x^n)^(-1+q))*(a*x^m+b*log(c*x^n)^q)/x", "a,b,c,d,e,m,n,q"},                      // 3Logarithms33 32
	{"(e*x)^m*(a+b*log(c*log(d*x)^p))", "a,b,c,d,e,m,p"},                                             // 3Logarithms33 45
	{"(e*x)^m*(a+b*log(c*log(d*x^n)^p))", "a,b,c,d,e,m,n,p"},                                         // 3Logarithms33 46
	{"x^2*(a+b*log(c*log(d*x^n)^p))", "a,b,c,d,n,p"},                                                 // 3Logarithms33 47
	{"x*(a+b*log(c*log(d*x^n)^p))", "a,b,c,d,n,p"},                                                   // 3Logarithms33 48
	{"a+b*log(c*log(d*x^n)^p)", "a,b,c,d,n,p"},                                                       // 3Logarithms33 49
	{"(a+b*log(c*log(d*x^n)^p))/x^2", "a,b,c,d,n,p"},                                                 // 3Logarithms33 51
	{"(a+b*log(c*log(d*x^n)^p))/x^3", "a,b,c,d,n,p"},                                                 // 3Logarithms33 52
	{"(a+b*log(c*log(d*x^n)^p))/x^4", "a,b,c,d,n,p"},                                                 // 3Logarithms33 53
	{"log(c*log(d*x^n)^p)", "c,d,n,p"},                                                               // 3Logarithms33 56
	{"1/sqrt(-log(a*x^2))", "a"},                                                                     // 3Logarithms33 262
	{"1/sqrt(-log(a/x^2))", "a"},                                                                     // 3Logarithms33 263
	{"1/sqrt(-log(a*x^n))", "a,n"},                                                                   // 3Logarithms33 264
}

// logChartCheck requires a certified answer of the route, and that the certificate refuses 11/10 times the answer.
func logChartCheck(t *testing.T, c b09Case) string {
	t.Helper()
	out, ok := logChartLastResortOutcome(c.integrand, "x", nil, c.options(), nil, lastResortOutermost)
	if !ok {
		t.Fatalf("%s: the route declines", c.integrand)
	}
	if out.Certificate == nil || out.Certificate.Method != logChartMethod || !out.Certificate.Verified {
		t.Fatalf("%s: not a verified answer of the route: %+v", c.integrand, out.Certificate)
	}
	if ver := verifyHypergeometricAnswerByComplexAD(c.integrand, "(11/10)*("+out.Formatted+")", "x"); ver.Certifies() {
		t.Fatalf("%s: the derivative check accepts 11/10 times the answer", c.integrand)
	}
	return out.Formatted
}

func TestLogChartReportedRows(t *testing.T) {
	for _, c := range logChartReportedRows {
		t.Run(strings.ReplaceAll(c.integrand, "/", "|"), func(t *testing.T) { logChartCheck(t, c) })
	}
}

// Variations of each family: other exponents, signs, spellings of the argument, bases and parameter names. Every answer is
// also compared with the integrand by difference quotients of its value.
func TestLogChartVariations(t *testing.T) {
	b09RunRoute(t, logChartLastResortOutcome, logChartMethod, []b09Case{
		// a Gaussian in the logarithm
		{"exp(-log(a*x^3)^2)*x", "a"},
		{"2^(b*log(a*x)^2+d*log(a*x))*x^2", "a,b,d"},
		{"exp(-b*log(a*(c+d*x)^n)^2)/(c+d*x)^3", "a,b,c,d,n"},
		{"exp(b*log((a+b*x)/(c+d*x))^2)/(c+d*x)^2", "a,b,c,d"},
		// powers of a+b*log, half an odd integer, rational and symbolic
		{"x^2*log(a*x^n)^(5/2)", "a,n"},
		{"x/log(a*x^n)^(5/2)", "a,n"},
		{"x*(a+b*log(c*x^n))^(1/3)", "a,b,c,n"},
		{"(f+g*x)^2*(a+b*log(c*(d+k*x)^n))^(3/2)", "a,b,c,d,f,g,k,n"},
		{"(f+g*x)/(a+b*log(c*sqrt(d+k*x)))^(3/2)", "a,b,c,d,f,g,k"},
		{"(c+d*x)^r*sqrt(log(a*(c+d*x)^n))", "a,c,d,n,r"},
		{"1/(x*sqrt(a+b*log(c*x^n)))", "a,b,c,n"},
		// a Moebius argument
		{"1/((a+b*x)^2*sqrt(log(h*((a+b*x)/(c+d*x))^n)))", "a,b,c,d,h,n"},
		{"(a+b*x)^2/((c+d*x)^4*(A+B*log(h*((a+b*x)/(c+d*x))^n))^3)", "A,B,a,b,c,d,h,n"},
		{"1/((a*c+(a*d+b*c)*x+b*d*x^2)*(A+B*log(h*((a+b*x)/(c+d*x))^n))^2)", "A,B,a,b,c,d,h,n"},
		{"(a+b*x)^r*(c+d*x)^(-3-r)*log(h*((a+b*x)/(c+d*x))^n)", "a,b,c,d,h,n,r"},
		{"(c+d*x)/((a+b*x)^3*(A+B*log(h*((c+d*x)/(a+b*x))^n)))", "A,B,a,b,c,d,h,n"},
		// a logarithm of a power of a+b*log
		{"x^2*log(c*(a+b*log(d*x^n))^3)", "a,b,c,d,n"},
		{"log(c*log(d*x^n)^p)/x", "c,d,n,p"},
		{"(f+g*x)*log(c*sqrt(log(d*(f+g*x)^n)))", "c,d,f,g,n"},
		// two functions of one logarithm, one with a positive integer power
		{"x*(a+b*log(c*x^n))^2*sqrt(log(c*x^n))", "a,b,c,n"},
	})
}

// A cofactor that makes the integrand a derivative: the orders are reduced to one representative and its coefficient is
// exactly zero, so no special function appears.
func TestLogChartElementaryCases(t *testing.T) {
	for _, c := range []b09Case{
		{"x*log(c*x^n)^(q-1)*(2*log(c*x^n)+q*n)", "c,n,q"},                                        // (x^2*log^q)'
		{"x^2*(6*log(a*x^n)+n)/sqrt(log(a*x^n))", "a,n"},                                          // (2*x^3*sqrt(log))'
		{"1/log(a*x)-1/log(a*x)^2", "a"},                                                          // (x/log)'
		{"(A+B*log(h*((a+b*x)/(c+d*x))^n))/((a*g+b*g*x)^3*(c*k+d*k*x)^3)", "A,B,a,b,c,d,g,h,k,n"}, // a positive power
		{"log(c*x^n)^3*(d*x)^m", "c,d,m,n"},
	} {
		answer := logChartCheck(t, c)
		for _, special := range []string{"Ei(", "erf", "GAMMA("} {
			if strings.Contains(answer, special) {
				t.Errorf("%s: the answer %s has %s", c.integrand, answer, special)
			}
		}
	}
}

func TestLogChartDeclines(t *testing.T) {
	b09RouteDeclines(t, logChartLastResortOutcome, []b09Case{
		{"log(x)*log(1+x)", ""},                                   // two logarithms
		{"log(a+b*x^2)/x^2", "a,b"},                               // not an affine form
		{"log(c*(a+b*x)^n)/(d+f*x)", "a,b,c,d,f,n"},               // a pole away from the zero of the affine form (a dilogarithm)
		{"1/(log(x)*(1+log(x)))", ""},                             // two bindings without a positive power
		{"exp(x)*log(x)", ""},                                     // an exponential of x
		{"exp(log(a*x)^3)", "a"},                                  // not a Gaussian
		{"sqrt(log(a*x))*exp(log(a*x)^2)", "a"},                   // a power times a Gaussian
		{"(a+b*x)^r*(c+d*x)^r*log((a+b*x)/(c+d*x))", "a,b,c,d,r"}, // the exponents do not add up to an integer
		{"log(log(a*x)+x)", "a"},
		{"x^2", ""},
	})
	if _, ok := logChartLastResortOutcome("sqrt(log(a*x^n))", "x", nil, b09Case{"", "a,n"}.options(), nil, lastResortNone); ok {
		t.Error("the route runs inside another request")
	}
	answered := &IntegrationOutcome{Status: IntegrationStatusUnsupported, Formatted: "x"}
	if _, ok := logChartLastResortOutcome("sqrt(log(a*x^n))", "x", answered, b09Case{"", "a,n"}.options(), nil, lastResortOutermost); ok {
		t.Error("the route displaces a formula")
	}
}

// The early hook is restricted to a symbolic power of a Moebius function with many parameters.
func TestLogChartEarlyHookScope(t *testing.T) {
	const reported = "(A+B*log(e*((a+b*x)/(c+d*x))^n))/((a*g+b*g*x)^4*(c*i+d*i*x)^2)"
	if _, ok := logChartManyParametersOutcome(reported, "x", b09Case{"", "A,B,a,b,c,d,e,g,i,n"}.options(), nil); !ok {
		t.Errorf("%s: the early hook declines", reported)
	}
	for _, f := range []string{
		"(A+B*log(h*((a+b*x)/(c+d*x))^2))/(a*g+b*g*x)^4", // an integer power: the core's
		"(f+g*x)^2*sqrt(a+b*log(c*(d+h*x)^n))",           // an affine argument
		"1/((a+b*x)^2*log(((a+b*x)/(c+d*x))^n))",         // five parameters
	} {
		if out, ok := logChartManyParametersOutcome(f, "x", nil, nil); ok {
			t.Errorf("%s: the early hook answers %s", f, out.Formatted)
		}
	}
}

// The fast families through the pipeline (the nested logarithm takes 15 s in earlier routes), which reaches the route after every other one has declined.
func TestLogChartThroughThePipeline(t *testing.T) {
	for _, c := range []b09Case{
		{"F^(f*(a+log(c*x^n)^2))*x^2", "F,a,c,f,n"},
		{"x^3*sqrt(log(a*x^n))", "a,n"},
		{"(a+b*x)^m*(c+d*x)^(-2-m)/log(h*(a+b*x)^n/(c+d*x)^n)", "a,b,c,d,h,m,n"},
		{"(A+B*log(h*((a+b*x)/(c+d*x))^n))/((a*g+b*g*x)^3*(c*k+d*k*x)^3)", "A,B,a,b,c,d,g,h,k,n"},
		{"log(c*x^n)^(-1+q)*(a*x^m+b*log(c*x^n)^q)^2/x", "a,b,c,m,n,q"},
	} {
		t.Run(strings.ReplaceAll(c.integrand, "/", "|"), func(t *testing.T) {
			out, err := IntegrateExpr(c.integrand, "x", c.options())
			if err != nil {
				t.Fatal(err)
			}
			if out.Status != IntegrationStatusSuccess || out.Certificate == nil || out.Certificate.Method != logChartMethod || !out.Certificate.Verified {
				t.Fatalf("status %q, certificate %+v", out.Status, out.Certificate)
			}
		})
	}
}

// An elementary or older answer through the pipeline is not replaced.
func TestLogChartDisplacesNothing(t *testing.T) {
	for _, c := range []b09Case{
		{"x^2*log(a*x)^2", "a"},
		{"x/log(a*x)", "a"},
		{"x*(a+b*log(c*x))^p", "a,b,c,p"},
		{"(A+B*log(h*(a+b*x)/(c+d*x)))/(a+b*x)^2", "A,B,a,b,c,d,h"},
		{"exp(p*log(x)^2)", "p"},
	} {
		out, err := IntegrateExpr(c.integrand, "x", c.options())
		if err != nil || out.Status != IntegrationStatusSuccess {
			t.Fatalf("%s: %+v %v", c.integrand, out, err)
		}
		if out.Certificate != nil && out.Certificate.Method == logChartMethod {
			t.Errorf("%s: answered by the last-resort route", c.integrand)
		}
	}
}

// The certificate's reading of the chart: alpha through nested powers, and the Moebius orientation.
func TestLogChartReadsArguments(t *testing.T) {
	for _, tc := range []struct{ integrand, alpha, n, d string }{
		{"log(c*(d*(e1+f*x)^p)^q)", "q*p", "e1 + f*x", ""},
		{"log(a/x^2)", "-2", "x", ""},
		{"log(c*sqrt(d+f*x))", "1/2", "d + f*x", ""},
		{"log(h*((a+b*x)/(c+d*x))^n)", "n", "a + b*x", "c + d*x"},
		{"log(h*(a+b*x)^n/(c+d*x)^n)", "n", "a + b*x", "c + d*x"},
		{"log(h*(2*a+2*b*x)*(a+b*x)^2)", "3", "2*a + 2*b*x", ""},
	} {
		parsed, errs := parser.Parse(tc.integrand)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		c, ok := newLCChart(parsed, "x")
		if !ok {
			t.Fatalf("%s: no chart", tc.integrand)
		}
		alpha, _ := parser.Parse(tc.alpha)
		if !c.eg.isZero(egSub(c.alpha, alpha)) || sfbpKey(c.n.expr) != tc.n || (c.d == nil) != (tc.d == "") || c.d != nil && sfbpKey(c.d.expr) != tc.d {
			t.Errorf("%s: alpha %s, n %s", tc.integrand, sfbpKey(c.alpha), sfbpKey(c.n.expr))
		}
	}
	for _, f := range []string{"log(a*x)*log(b*x)", "log((a+b*x)^2/(c+d*x))", "log(x*(1+x)*(2+x))", "x"} {
		parsed, _ := parser.Parse(f)
		if _, ok := newLCChart(parsed, "x"); ok {
			t.Errorf("%s: a chart was read", f)
		}
	}
}

// logChartBuild is the candidate of the route before any certificate.
func logChartBuild(t *testing.T, integrand string, opts *IntegrateOptions) (string, *lcChart, bool) {
	t.Helper()
	parsed, errs := parser.Parse(integrand)
	if len(errs) > 0 {
		t.Fatal(errs)
	}
	answer, chart, ok := logChartAnswer(parsed, "x", opts)
	if !ok {
		return "", nil, false
	}
	return sfbpKey(answer), chart, true
}

// Two spellings of one binding or of one carrier are one: the special functions cancel and are not in the candidate.
func TestLogChartSpellingsCancel(t *testing.T) {
	const moebius = "(a+b*x)^m*(c+d*x)^(-2-m)*"
	for _, f := range []string{
		moebius + "(1/(A+B*log(k*((a+b*x)/(c+d*x))^n))^2-2*(m+1)/(n*B)/(2*A+2*B*log(k*((a+b*x)/(c+d*x))^n)))",
		moebius + "(1/(A+B*log(k*((a+b*x)/(c+d*x))^n))^2-(m+1)/(n*B)/(B*log(k*((a+b*x)/(c+d*x))^n)+A))",
		moebius + "(1/(A+B*log(k*((a+b*x)/(c+d*x))^n))^2+(m+1)/(n*B)/(-A-B*log(k*((a+b*x)/(c+d*x))^n)))",
		"((a+b*x)^m-(b*x+a)^m)*(c+d*x)^(-2-m)/log(k*((a+b*x)/(c+d*x))^n)",
		"((2*a+2*b*x)^m-2^m*(b*x+a)^m)*(c+d*x)^(-2-m)/log(k*((a+b*x)/(c+d*x))^n)",
		"((a+b*x)^m*(c+d*x)^(-2-m)-(c+d*x)^(-2-m)*(a+b*x)^m)/log(k*((a+b*x)/(c+d*x))^n)",
		"x*(1/sqrt(A+B*log(x))-2/sqrt(4*A+4*B*log(x)))",
		"x*(1/log(x)^2-2/(1*log(x)))",
		"x*(1/log(x)^2+2/(-log(x)))",
		"x*(log(2*log(x))-log(log(x)))", // log(2) times x^2/2
	} {
		answer, chart, ok := logChartBuild(t, f, nil)
		if !ok {
			t.Errorf("%s: declined", f)
			continue
		}
		for _, special := range []string{"Ei(", "erf", "GAMMA("} {
			if strings.Contains(answer, special) {
				t.Errorf("%s: the answer %s has %s", f, answer, special)
			}
		}
		if len(chart.specials) != 0 {
			t.Errorf("%s: %d special terms recorded", f, len(chart.specials))
		}
		if ver := verifyHypergeometricAnswerByComplexAD(f, answer, "x"); !ver.Certifies() && answer != "0" {
			t.Errorf("%s: %s is not certified: %s", f, answer, ver.Details)
		}
	}
}

// The early hook leaves an integrand to the core when its special functions are not shown to be independent: the two
// bindings u and -u have half-odd powers whose ratio is only locally constant, and the constant log(F^2)-2*log(F) is one
// the exact zero test does not see.
func TestLogChartEarlyHookNeedsIndependentTerms(t *testing.T) {
	const carrier = "(a+b*x)^m*(c+d*x)^(-2-m)*"
	const l = "log(k*((a+b*x)/(c+d*x))^n)"
	for _, tc := range []struct {
		integrand string
		want      bool
	}{
		{carrier + "(1/sqrt(A+B*" + l + ")+1/sqrt(-A-B*" + l + "))", false},
		{carrier + "(log(F^2)-2*log(F))/" + l, false},
		{carrier + "(1/(A+B*" + l + ")+1/sqrt(A+B*" + l + "))", true},
		{carrier + "1/" + l, true},
	} {
		integrand := tc.integrand
		answer, chart, ok := logChartBuild(t, integrand, nil)
		if !ok || len(chart.specials) == 0 {
			t.Fatalf("%s: no special-function candidate (%v, %s)", integrand, ok, answer)
		}
		if got := chart.independentSpecials(); got != tc.want {
			t.Errorf("%s: independent = %v, want %v (%s)", integrand, got, tc.want, answer)
		}
		if !tc.want {
			if out, ok := logChartManyParametersOutcome(integrand, "x", nil, nil); ok {
				t.Errorf("%s: the early hook answers %s", integrand, out.Formatted)
			}
		}
	}
}

// No candidate is built where the theorem does not apply: the certificate is not the only guard.
func TestLogChartBuildsNoWrongCandidate(t *testing.T) {
	for _, f := range []string{
		"exp(log(x)^2)+exp(log(x)^2)*log(x)", // a power of L times a Gaussian, after a plain one of the same key
		"exp(log(x)^2)+exp(log(x)^2)*log(log(x))",
		"exp(log(x)^2)*log(x)+exp(log(x)^2)",
		"x*log(x)^401", // the offset from the representative is past the bound
		"sqrt(log(x))*log(x)^400*x",
		"x*log(x)^1000000",
	} {
		if answer, _, ok := logChartBuild(t, f, nil); ok {
			t.Errorf("%s: candidate %s", f, answer)
		}
	}
}

// The size of the constants is bounded, not only the number of terms, and the request's deadline is kept inside the route.
func TestLogChartBoundsItsWork(t *testing.T) {
	start := time.Now()
	for _, f := range []string{
		"(a+b*log(k*x^n))^24*(c+d*log(k*x^n))^24*(f+g*x)^12",
		"(a+b*log(x))^24*(c+d*log(x))^24*x",
		"(a+b*log(x))^p*(c+d*log(x))^24*(f+g*x)^20",
	} {
		if answer, chart, ok := logChartBuild(t, f, nil); ok && chart.spent > lcMaxWork {
			t.Errorf("%s: %d work units, answer of %d characters", f, chart.spent, len(answer))
		}
	}
	t.Logf("three expansions in %v", time.Since(start))
	if limit := loadbudget.Scale(60 * time.Second); time.Since(start) > limit {
		t.Errorf("the expansions took %v", time.Since(start))
	}
	expired := &IntegrateOptions{deadlineNano: 1}
	if _, _, ok := logChartBuild(t, "x*sqrt(log(a*x^n))", expired); ok {
		t.Error("the route answers after the deadline")
	}
	// An exact power of the affine form is not an expansion. (From about x^26 on the certificate does not resolve erfi.)
	if _, _, ok := logChartBuild(t, "x^40*sqrt(log(a*x^n))", nil); !ok {
		t.Error("x^40*sqrt(log(a*x^n)): no candidate")
	}
	logChartCheck(t, b09Case{"x^20*sqrt(log(a*x^n))", "a,n"})
}
