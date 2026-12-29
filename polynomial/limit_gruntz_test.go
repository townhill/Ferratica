package polynomial

import (
	"math"
	"math/big"
	"strings"
	"testing"
	"time"

	"ferratica/ast"
)

// checkGruntz compares limits at oo, or at -oo for a leading "-:", with values. A want of "" is a decline.
func checkGruntz(t *testing.T, cases [][2]string) {
	t.Helper()
	for _, c := range cases {
		text, negative := strings.CutPrefix(c[0], "-:")
		parsed, err := parseStandaloneExpr(text)
		if err != nil {
			t.Errorf("%s: %v", text, err)
			continue
		}
		start := time.Now()
		got, err := limitByGruntz(parsed, "x", negative)
		spent := time.Since(start)
		switch {
		case c[1] == "":
			if err == nil {
				t.Errorf("limit of %s: %q, want a decline", c[0], got)
			}
		case err != nil:
			t.Errorf("limit of %s: %v (%s), want %q", c[0], err, gruntzReason(parsed, negative), c[1])
		case got != c[1] && !sameLimitValue(got, c[1]):
			t.Errorf("limit of %s: %q, want %q", c[0], got, c[1])
		}
		if testing.Verbose() && (err == nil || c[1] == "") {
			t.Logf("%6.2fs %s -> %q %v", spent.Seconds(), c[0], got, err)
		}
	}
}

// gruntzReason is why the algorithm declines.
func gruntzReason(e ast.Expr, negative bool) string {
	v := newDfEnv()
	v.until = time.Now().Add(gruntzBudget)
	v.know(v.sub(dfSymbolForm(dfVariableName), dfIntForm(3)), dfPos)
	direction := int64(1)
	if negative {
		direction = -1
	}
	why, _ := dfTry(func() {
		limitAlongGruntz(v, substituteSymbolAST(factorialsAsGamma(e, "x"), "x", &ast.Symbol{Name: dfVariableName}), nil, direction)
	})
	return why
}

func sameLimitValue(a, b string) bool {
	x, okX := dfEvaluate(a, nil)
	y, okY := dfEvaluate(b, nil)
	return okX && okY && real(x-y) < 1e-10 && real(x-y) > -1e-10 && imag(x) == 0 && imag(y) == 0
}

// The test set of Gruntz, Diss. ETH 11432 (1996), chapter 8 (pp. 121-127), and examples of the text.
func TestLimitGruntzExpLog(t *testing.T) {
	const h = "exp(-x/(1+exp(-x)))"
	checkGruntz(t, [][2]string{
		{"exp(x)*(exp(1/x-exp(-x))-exp(1/x))", "-1"},                                               // 8.1
		{"exp(x)*(exp(1/x+exp(-x)+exp(-x^2))-exp(1/x-exp(-exp(x))))", "1"},                         // 8.2
		{"exp(exp(x-exp(-x))/(1-1/x))-exp(exp(x))", "Infinity"},                                    // 8.3
		{"exp(exp(exp(x)/(1-1/x)))-exp(exp(exp(x)/(1-1/x-ln(x)^(-ln(x)))))", "-Infinity"},          // 8.4
		{"exp(exp(exp(x+exp(-x))))/exp(exp(exp(x)))", "Infinity"},                                  // 8.5
		{"exp(exp(exp(x)))/exp(exp(exp(x-exp(-exp(x)))))", "Infinity"},                             // 8.6
		{"exp(exp(exp(x)))/exp(exp(exp(x-exp(-exp(exp(x))))))", "1"},                               // 8.7
		{"exp(exp(x))/exp(exp(x-exp(-exp(exp(x)))))", "1"},                                         // 8.8
		{"ln(x)^2*exp(sqrt(ln(x))*ln(ln(x))^2*exp(sqrt(ln(ln(x)))*ln(ln(ln(x)))^3))/sqrt(x)", "0"}, // 8.9
		{"x*ln(x)*ln(x*exp(x)-x^2)^2/ln(ln(x^2+2*exp(exp(3*x^3*ln(x)))))", "1/3"},                  // 8.10
		{"(exp(x*exp(-x)/(exp(-x)+exp(-2*x^2/(x+1))))-exp(x))/x", "-exp(2)"},                       // 8.11
		{"(3^x+5^x)^(1/x)", "5"},                                                                  // 8.12
		{"x/ln(x^(ln(x)^(ln(2)/ln(x))))", "Infinity"},                                             // 8.13
		{"exp(exp(2*ln(x^5+x)*ln(ln(x))))/exp(exp(10*ln(x)*ln(ln(x))))", "Infinity"},              // 8.14
		{"(exp(4*x*exp(-x)/(1/exp(x)+1/exp(2*x^2/(x+1))))-exp(x))/exp(x)^4", "1"},                 // 8.16
		{"exp(x*exp(-x)/(exp(-x)+exp(-2*x^2/(x+1))))/exp(x)", "1"},                                // 8.17
		{"exp(" + h + ")*exp(-x/(1+" + h + "))*exp(exp(-x+" + h + "))/" + h + "^2-exp(x)+x", "2"}, // 8.18
		{"ln(x)*(ln(ln(x)+ln(ln(x)))-ln(ln(x)))/ln(ln(x)+ln(ln(ln(x))))", "1"},                    // 8.19
		{"exp(ln(ln(x+exp(ln(x)*ln(ln(x)))))/ln(ln(ln(exp(x)+x+ln(x)))))", "exp(1)"},              // 8.20
		{"exp(x)*(sin(1/x+exp(-x))-sin(1/x+exp(-x^2)))", "1"},                                     // 8.21
		{"exp(exp(x))*(exp(sin(1/x+exp(-exp(x))))-exp(sin(1/x)))", "1"},                           // 8.22
		{"max(x,exp(x))/ln(min(exp(-x),exp(-exp(x))))", "-1"},                                     // 8.37
		{"1/exp(-x+exp(-x))-exp(x)", "-1"},                                                        // Example 3.17
		{"exp(-x)/(sqrt(1+exp(-x))*sin(1/x)^2+sqrt(1-exp(-x))*cos(1/x)^2-1)", "-2"},               // 7.8
		{"ln(1-(ln(exp(x)/x-1)+ln(x))/x)/x", "-1"},                                                // 7.9
		{"ln(x*(x+1)/ln(exp(x)+exp(ln(x)^2)*exp(x^2))+1/ln(x))", "0"},                             // 7.12
	})
}

func TestLimitGruntzSpecialFunctions(t *testing.T) {
	checkGruntz(t, [][2]string{
		{"(erf(x-exp(-exp(x)))-erf(x))*exp(exp(x))*exp(x^2)", "-2/sqrt(pi)"},                 // 8.23
		{"(Ei(x-exp(-exp(x)))-Ei(x))*exp(-x)*exp(exp(x))*x", "-1"},                           // 8.24
		{"exp((ln(2)+1)*x)*(zeta(x+exp(-x))-zeta(x))", "-ln(2)"},                             // 8.25
		{"exp(x)*(gamma(x+exp(-x))-gamma(x))", "Infinity"},                                   // 8.26
		{"exp(gamma(x-exp(-x))*exp(1/x))-exp(gamma(x))", "Infinity"},                         // 8.27
		{"(gamma(x+1/gamma(x))-gamma(x))/ln(x)", "1"},                                        // 8.28
		{"x*(gamma(x-1/gamma(x))-gamma(x)+ln(x))", "1/2"},                                    // 8.29
		{"((gamma(x+1/gamma(x))-gamma(x))/ln(x)-cos(1/x))*x*ln(x)", "-1/2"},                  // 8.30
		{"gamma(x+1)/sqrt(2*pi)-exp(-x)*(x^(x+1/2)+x^(x-1/2)/12)", "Infinity"},               // 8.31
		{"ln(gamma(gamma(x)))/exp(x)", "Infinity"},                                           // 8.32
		{"exp(exp(digamma(digamma(x))))/x", "exp(-1/2)"},                                     // 8.33
		{"exp(exp(digamma(ln(x))))/x", "exp(-1/2)"},                                          // 8.34
		{"exp(exp(exp(digamma(digamma(digamma(x))))))/x", "0"},                               // 8.35
		{"Ei(x+exp(-x))*exp(-x)*x", "1"},                                                     // Example 5.4
		{"(gamma(x+exp(-x)+1/gamma(x))-gamma(x+exp(-x))-digamma(x))/(exp(-x)*ln(x)^2)", "1"}, // 5.28
	})
}

// Families around the examples: growth, roots, both directions, and functions at a finite limit.
func TestLimitGruntzFamilies(t *testing.T) {
	checkGruntz(t, [][2]string{
		{"ln(ln(ln(x)))/ln(ln(x))", "0"},
		{"exp(exp(x))/exp(x^2)", "Infinity"},
		{"exp(-exp(x))*exp(x)", "0"},
		{"exp(-exp(x))*exp(x^20)", "0"},
		{"(x+exp(x))^(1/x)", "e"},
		{"(2^x+3^x)^(1/x)", "3"},
		{"(2^x+3^x+7^x)^(1/x)", "7"},
		{"(2^x+3^x)^(2/x)", "9"},
		{"(1+1/x)^x", "e"},
		{"(1+1/x)^(x^2)*exp(-x)", "exp(-1/2)"},
		{"x*((1+1/x)^x-exp(1))", "-exp(1)/2"},
		{"sqrt(x^2+x)-x", "1/2"},
		{"(x^3+x^2)^(1/3)-x", "1/3"},
		{"sqrt(x+sqrt(x+sqrt(x)))-sqrt(x)", "1/2"},
		{"x^sqrt(2)/exp(ln(x)^(3/2))", "0"},
		{"(x+1)^sqrt(2)/x^sqrt(2)", "1"},
		{"x*((x+1)^sqrt(2)/x^sqrt(2)-1)", "sqrt(2)"},
		{"x^(1/x)", "1"},
		{"x*(x^(1/x)-1)/ln(x)", "1"},
		{"exp(x)/sinh(x)", "2"},
		{"exp(2*x)*(1-tanh(x))", "2"},
		{"arcsinh(x)-ln(x)", "ln(2)"},
		{"arccosh(x)-arcsinh(x)", "0"},
		{"x^2*(arccosh(x)-arcsinh(x))", "-1/2"},
		{"x*(pi/2-arctan(x))", "1"},
		{"x^3*(1/x-sin(1/x))", "1/6"},
		{"x*tan(1/x)", "1"},
		{"x^2*(1-cos(1/x))", "1/2"},
		{"sqrt(x)*arccos(1-1/x)", "sqrt(2)"},
		{"arcsin(2)+1/x", "arcsin(2)"},
		{"abs(x-10)-abs(x-3)", "-7"},
		{"max(x,exp(x))/exp(x)", "1"},
		{"min(x,ln(x)^9)/x", "0"},
		{"floor(3+1/x)", "3"},
		{"floor(3-1/x)", "2"},
		{"-:floor(3+1/x)", "2"},
		{"-:exp(x)*x^9", "0"},
		{"-:sqrt(x^2+x)+x", "-1/2"},
		{"-:arctan(x)", "-pi/2"},
		{"-:x*(arctan(x)+pi/2)", "-1"},
		{"-:erf(x)", "-1"},
		{"-:tanh(x)", "-1"},
		{"-:Ei(x)*exp(-x)*x", "1"},
		{"-:abs(x)/x", "-1"},
		{"ln(gamma(x))/(x*ln(x))", "1"},
		{"gamma(x+1/2)/(gamma(x)*sqrt(x))", "1"},
		{"x*(gamma(x+1/2)/(gamma(x)*sqrt(x))-1)", "-1/8"},
		{"gamma(1/x)/x", "1"},
		{"gamma(1/x)-x", "digamma(1)"},
		{"gamma(1/x-2)/x", "1/2"},
		{"x*(gamma(1/x)-x-digamma(1))", "(polygamma(1,1)+digamma(1)^2)/2"},
		{"x^2*(erf(x+exp(-x^2))-erf(x))*exp(2*x^2)", "Infinity"},
		{"exp(2*x)*(Ei(x+exp(-x))-Ei(x)-1/x-exp(-x)*(1/x-1/x^2)/2)*x", "1/6"}, // the second derivative of the tail
		{"-:gamma(1/x)/x", "1"},
		{"x!/(x^x*exp(-x)*sqrt(x))", "sqrt(2*pi)"},
		{"x!^(1/x)/x", "exp(-1)"},
		{"binomial(2*x,x)*sqrt(x)/4^x", "1/sqrt(pi)"},
		{"digamma(x)-ln(x)", "0"},
		{"x*(digamma(x)-ln(x))", "-1/2"},
		{"x^2*polygamma(2,x)", "-1"},
		{"x*polygamma(1,x)", "1"},
		{"x*(digamma(x+1)-digamma(x))", "1"},
		{"zeta(x)", "1"},
		{"2^x*(zeta(x)-1)", "1"},
		{"LambertW(x)/ln(x)", "1"},
		{"LambertW(x)-ln(x)+ln(ln(x))", "0"},
		{"ln(x)/ln(ln(x))*(LambertW(x)-ln(x)+ln(ln(x)))", "1"},
		{"LambertW(x*exp(x))-x", "0"},
		{"x*LambertW(1/x)", "1"},
		{"x*(1-x*LambertW(1/x))", "1"},
		{"x*(LambertW(2+1/x)-LambertW(2))", "LambertW(2)/(2*(1+LambertW(2)))"},
		{"x*(LambertW(1/x-1/4)-LambertW(-1/4))/LambertW(1/x)", "Infinity"},
		{"li(x)*ln(x)/x", "1"},
		{"Ei(ln(x))-li(x)", "0"},
		{"(li(x)-x/ln(x))*ln(x)^2/x", "1"},
		{"x*exp(x^2)*(1-erf(x))", "1/sqrt(pi)"},
		{"erfi(x)*x/exp(x^2)", "1/sqrt(pi)"},
		{"Shi(x)*x/exp(x)", "1/2"},
		{"Shi(x)-Chi(x)", "0"},
		{"besseli(0,x)*sqrt(x)/exp(x)", "1/sqrt(2*pi)"},
		{"x*(besseli(1,x)/besseli(0,x)-1)", "-1/2"},
		{"besselk(1,x)/besselk(0,x)", "1"},
		{"(besselk(5/2,x)*sqrt(2*x/pi)*exp(x)-1-3/x)*x^2", "3"}, // the series of K_(5/2) ends
		{"exp(x)*(besselk(5/2,x)*sqrt(2*x/pi)*exp(x)-1-3/x-3/x^2)", "0"},
		{"GammaInc(3,x)*exp(x)-x^2-2*x", "2"},
		{"exp(x)*(GammaInc(3,x)*exp(x)-x^2-2*x-2)", "0"},
		{"x*(besseli(5/2,x)*sqrt(2*pi*x)*exp(-x)-1)", "-3"},
		{"x*besselk(2,x)*besseli(2,x)", "1/2"},
		{"AiryAi(x)*exp(x)", "0"},
		{"AiryAi(x)*AiryBi(x)*sqrt(x)", "1/(2*pi)"},
		{"exp(x)*(Ei(x+exp(-x))-Ei(x)-1/x)", "0"}, // the coefficient 0 needs the equation of the tail
		{"x*exp(x)*(Ei(x+exp(-x))-Ei(x)-1/x)", "1/2"},
	})
}

// A parameter without a needed sign, a function that oscillates or is not real, and a point where a
// function is not regular: nothing is claimed.
func TestLimitGruntzDeclines(t *testing.T) {
	checkGruntz(t, [][2]string{
		{"sin(x)", ""}, {"x*sin(x)", ""}, {"exp(sin(x))*x", ""}, {"exp(x)*(2+cos(x))", ""}, {"tan(x)/x", ""},
		{"exp(a*x)", ""}, {"x^a", ""}, {"a*x", ""}, {"(a^x+b^x)^(1/x)", ""},
		{"ln(-x)-ln(x)", ""}, {"sqrt(-x)", ""}, {"-:ln(x)", ""}, {"-:sqrt(x)", ""}, {"(-1)^x", ""}, {"(-2)^x/3^x", ""}, {"i*x", ""},
		{"1/(sin(x)^2+cos(x)^2-1)", ""}, {"ln(exp(x)-exp(x))", ""}, {"x/(sqrt(x^2)-x)", ""},
		{"x*arcsin(2)", ""}, {"exp(x*arccos(3))", ""}, {"x^arcsin(2)", ""}, {"x*ln(-2)", ""}, {"x*LambertW(-1)", ""},
		{"x*(arcsin(2)-pi/2)", ""}, {"abs(x*ln(-2))-x*pi", ""},
		// The series of I_(n+1/2) ends, but the function has a part with exp(-x) as well.
		{"(besseli(1/2,x)*sqrt(2*pi*x)*exp(-x)-1)*exp(2*x)", ""}, {"(besseli(5/2,x)*sqrt(2*pi*x)*exp(-x)-1+3/x-3/x^2)*exp(2*x)", ""},
		{"-:gamma(x)", ""}, {"-:gamma(x)*exp(x)", ""}, {"-:digamma(x)", ""}, {"-:LambertW(x)", ""}, {"-:zeta(x)", ""},
		{"f(x)", ""}, {"f(1/x)", ""}, {"LambertW(1/x-exp(-1))", ""}, {"LambertW(1/x-1)", ""}, {"elliptic_f(1,1/x)", ""}, {"elliptic_e(1/x,1/2)", ""}, {"besselj(0,x)", ""}, {"besselj(0,x)*sqrt(x)", ""},
		{"x*(sqrt(2)+sqrt(3)-sqrt(5+2*sqrt(6)))-x*f(x)", ""},
	})
}

// The coefficients of the tails against the functions themselves.
func TestGruntzTails(t *testing.T) {
	const z = 40.0
	for kind, function := range map[gruntzTail]string{
		tailLogGamma: "ln(gamma(z))-(z-1/2)*ln(z)+z-ln(2*pi)/2",
		tailErfc:     "exp(z^2)*erfc(z)",
		tailErfi:     "exp(-z^2)*erfi(z)",
		tailEi:       "exp(-z)*Ei(z)",
		tailE1:       "exp(z)*GammaInc(0,z)", // Ei of a negative number has another branch in the evaluator
		tailGammaInc: "exp(z)*z^(1-a)*GammaInc(a,z)",
		tailZeta:     "pi^4/90", // zeta(4)
		tailBesselI:  "sqrt(2*pi*z)*exp(-z)*besseli(a,z)",
		tailBesselK:  "sqrt(2*z/pi)*exp(z)*besselk(a,z)",
		// Ai(u) and Bi(u) by Bessel functions of z = 2/3*u^(3/2), NIST Handbook 9.6.2 and 9.6.4.
		tailAiryAi: "2*sqrt(pi)*(3*z/2)^(1/6)*exp(z)*(3*z/2)^(1/3)/sqrt(3)/pi*besselk(a,z)",
		tailAiryBi: "sqrt(pi)*(3*z/2)^(1/6)*exp(-z)*(3*z/2)^(1/3)/sqrt(3)*(besseli(a,z)+besseli(-a,z))",
	} {
		at := map[string]complex128{"z": complex(z, 0), "a": complex(1.0/3, 0)}
		terms := int64(12)
		if kind == tailZeta {
			at["z"], terms = complex(math.Exp(4), 0), 3000
		}
		want, ok := dfEvaluate(function, at)
		if !ok {
			t.Errorf("no value of %s", function)
			continue
		}
		v := newDfEnv()
		sum := 0.0
		for j := int64(0); j < terms; j++ {
			c, rho := kind.term(v, dfRatForm(big.NewRat(1, 3)), j)
			term, ok := dfEvaluate(v.format(v.mul2(c, v.power(dfSymbolForm("z"), v.neg(rho)))), at)
			if !ok {
				t.Fatalf("no value of the term %d of %s", j, function)
			}
			sum += real(term)
		}
		if d := sum - real(want); math.Abs(d) > 1e-9 || math.Abs(imag(want)) > 1e-12 {
			t.Errorf("%s = %v, but its expansion gives %v", function, want, sum)
		}
	}
}

// The differential equations by which vanishes lowers a derivative of a tail, against the expansions.
func TestGruntzTailEquations(t *testing.T) {
	for _, kind := range []gruntzTail{tailErfc, tailErfi, tailEi, tailE1, tailGammaInc, tailBesselI, tailBesselK, tailAiryAi, tailAiryBi} {
		for k := int64(1); k <= 3; k++ {
			v := newDfEnv()
			g := newGruntz(v)
			why, ok := dfTry(func() {
				atom, _ := v.gruntzTail(kind, k, dfRatForm(big.NewRat(1, 3)), g.x).atom()
				lower := g.lowerTail(atom)
				if lower == nil { // an equation of the second order says nothing about the first derivative
					if k > 1 {
						t.Errorf("tail %d has no equation for the derivative %d", kind, k)
					}
					return
				}
				// The first terms of the difference of the two expansions in 1/x are 0.
				difference := v.substitute(v.sub(dfAtomForm(atom, dfOneRat), lower), dfVariableName, v.exp(g.x))
				e := &gruntzExpansion{g: g, v: v, set: g.classOfExp(difference), t: v.neg(g.x), keep: 12, memo: map[string]*gruntzSeries{}}
				s := e.series(difference)
				if len(s.terms) > 0 || s.order == nil || g.compareExponents(s.order, dfIntForm(6)) < 0 {
					t.Errorf("tail %d, derivative %d: the difference is %v", kind, k, s)
				}
			})
			if !ok {
				t.Errorf("tail %d, derivative %d: %s", kind, k, why)
			}
		}
	}
}

// The limit command takes the route, keeps the form that its rules give, and knows the assumptions.
func TestLimitGruntzRoute(t *testing.T) {
	for _, c := range [][3]string{
		{"exp(x)*(exp(1/x-exp(-x))-exp(1/x))", "oo", "-1"},
		{"(gamma(x+1/gamma(x))-gamma(x))/ln(x)", "oo", "1"},
		{"max(x,exp(x))/exp(x)", "oo", "1"},
		{"(3^x+5^x)^(1/x)", "oo", "5"},
		{"exp(exp(-x))*x", "-oo", "-Infinity"},
		{"LambertW(x)/ln(x)", "oo", "1"},
		{"(1+a/x)^x", "oo", "exp(a)"},
	} {
		got, err := LimitString(c[0], "x", c[1])
		if err != nil || got != c[2] && !sameLimitValue(got, c[2]) {
			t.Errorf("limit of %s at %s: %q, %v, want %q", c[0], c[1], got, err, c[2])
		}
	}
}

// The exponential of a limit 0 is 1, not exp(0).
func TestLimitOfExponentialIsSimplified(t *testing.T) {
	for _, e := range []string{"exp(1/ln(n))", "exp(Ei(-n))", "exp(digamma(n)-ln(n))", "exp(erf(n)-1)"} {
		if got, err := LimitString(e, "n", "oo"); err != nil || got != "1" {
			t.Errorf("limit of %s: %q, %v, want 1", e, got, err)
		}
	}
}
