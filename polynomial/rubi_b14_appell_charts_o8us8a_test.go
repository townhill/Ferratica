package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

// RUBI batch 14, families A and Ei (Ferratica-o8us8.3). Six rows were undecided before two readings of the
// trig linear-form chart (integrate_trig_linear_chart.go): the reciprocal charts V = csc, sec by a Moebius step on
// the image (integrate_trig_reciprocal_linear_chart.go), for csc(u)^k*(a+b*csc(u))^m, and the Laurent factor
// (b+a*U^2)^p U^(-2p) of (a+b*sec(u)^2)^p in the cos chart, delegated to the binomial-product Appell F1 builder.
// The screen found five sec twins answered the same way (RUBI 4.5.1). The seven other rows were answered already;
// they are pinned here.
func TestRubiB14AppellChartRowso8us8a(t *testing.T) {
	for _, tc := range []struct {
		expr, rubi, params string
	}{
		{"(a+b*sec(e+f*x)^2)^p*(d*sin(e+f*x))^m", "AppellF1(1/2*(1+m),1/2+p,-p,1/2*(3+m),sin(e+f*x)^2,a*sin(e+f*x)^2/(a+b))*(cos(e+f*x)^2)^(1/2+p)*(a+b*sec(e+f*x)^2)^p*(d*sin(e+f*x))^m*tan(e+f*x)/(f*(1+m)*((a+b-a*sin(e+f*x)^2)/(a+b))^p)", "a,b,d,e,f,m,p"},
		{"(d*sec(e+f*x))^m*(a+b*sec(e+f*x)^2)^p", "AppellF1(1/2*m,1/2,-p,1/2*(2+m),sec(e+f*x)^2,-b*sec(e+f*x)^2/a)*cos(e+f*x)*(d*sec(e+f*x))^m*(a+b*sec(e+f*x)^2)^p*sqrt(-tan(e+f*x)^2)/(f*m*(1+b*sec(e+f*x)^2/a)^p*sin(e+f*x))", "a,b,d,e,f,m,p"},
		{"(a+b*sec(e+f*x)^2)^p*(d*tan(e+f*x))^m", "AppellF1(1/2*(1+m),1,-p,1/2*(3+m),-tan(e+f*x)^2,-b*tan(e+f*x)^2/(a+b))*(d*tan(e+f*x))^(1+m)*(a+b+b*tan(e+f*x)^2)^p/(d*f*(1+m)*(1+b*tan(e+f*x)^2/(a+b))^p)", "a,b,d,e,f,m,p"},
		{"csc(e+f*x)^3*(a+b*csc(e+f*x))^m", "-cot(e+f*x)*(a+b*csc(e+f*x))^(1+m)/(b*f*(2+m))+a*(a+b)*AppellF1(1/2,1/2,-1-m,3/2,1/2*(1-csc(e+f*x)),b*(1-csc(e+f*x))/(a+b))*cot(e+f*x)*(a+b*csc(e+f*x))^m*sqrt(2)/(b^2*f*(2+m)*((a+b*csc(e+f*x))/(a+b))^m*sqrt(1+csc(e+f*x)))-(a^2+b^2*(1+m))*AppellF1(1/2,1/2,-m,3/2,1/2*(1-csc(e+f*x)),b*(1-csc(e+f*x))/(a+b))*cot(e+f*x)*(a+b*csc(e+f*x))^m*sqrt(2)/(b^2*f*(2+m)*((a+b*csc(e+f*x))/(a+b))^m*sqrt(1+csc(e+f*x)))", "a,b,e,f,m"},
		{"csc(e+f*x)^2*(a+b*csc(e+f*x))^m", "-(a+b)*AppellF1(1/2,1/2,-1-m,3/2,1/2*(1-csc(e+f*x)),b*(1-csc(e+f*x))/(a+b))*cot(e+f*x)*(a+b*csc(e+f*x))^m*sqrt(2)/(b*f*((a+b*csc(e+f*x))/(a+b))^m*sqrt(1+csc(e+f*x)))+a*AppellF1(1/2,1/2,-m,3/2,1/2*(1-csc(e+f*x)),b*(1-csc(e+f*x))/(a+b))*cot(e+f*x)*(a+b*csc(e+f*x))^m*sqrt(2)/(b*f*((a+b*csc(e+f*x))/(a+b))^m*sqrt(1+csc(e+f*x)))", "a,b,e,f,m"},
		{"csc(e+f*x)*(a+b*csc(e+f*x))^m", "-AppellF1(1/2,1/2,-m,3/2,1/2*(1-csc(e+f*x)),b*(1-csc(e+f*x))/(a+b))*cot(e+f*x)*(a+b*csc(e+f*x))^m*sqrt(2)/(f*((a+b*csc(e+f*x))/(a+b))^m*sqrt(1+csc(e+f*x)))", "a,b,e,f,m"},
		// the sec twins (RUBI 4.5.1), answered through the same reciprocal chart
		{"sec(e+f*x)*(a+b*sec(e+f*x))^m", "AppellF1(1/2,1/2,-m,3/2,1/2*(1-sec(e+f*x)),b*(1-sec(e+f*x))/(a+b))*(a+b*sec(e+f*x))^m*sqrt(2)*tan(e+f*x)/(f*((a+b*sec(e+f*x))/(a+b))^m*sqrt(1+sec(e+f*x)))", "a,b,e,f,m"},
		{"sec(e+f*x)^2*(a+b*sec(e+f*x))^m", "(a+b)*AppellF1(1/2,1/2,-1-m,3/2,1/2*(1-sec(e+f*x)),b*(1-sec(e+f*x))/(a+b))*(a+b*sec(e+f*x))^m*sqrt(2)*tan(e+f*x)/(b*f*((a+b*sec(e+f*x))/(a+b))^m*sqrt(1+sec(e+f*x)))-a*AppellF1(1/2,1/2,-m,3/2,1/2*(1-sec(e+f*x)),b*(1-sec(e+f*x))/(a+b))*(a+b*sec(e+f*x))^m*sqrt(2)*tan(e+f*x)/(b*f*((a+b*sec(e+f*x))/(a+b))^m*sqrt(1+sec(e+f*x)))", "a,b,e,f,m"},
		{"sec(e+f*x)^3*(a+b*sec(e+f*x))^m", "(a+b*sec(e+f*x))^(1+m)*tan(e+f*x)/(b*f*(2+m))-a*(a+b)*AppellF1(1/2,1/2,-1-m,3/2,1/2*(1-sec(e+f*x)),b*(1-sec(e+f*x))/(a+b))*(a+b*sec(e+f*x))^m*sqrt(2)*tan(e+f*x)/(b^2*f*(2+m)*((a+b*sec(e+f*x))/(a+b))^m*sqrt(1+sec(e+f*x)))+(a^2+b^2*(1+m))*AppellF1(1/2,1/2,-m,3/2,1/2*(1-sec(e+f*x)),b*(1-sec(e+f*x))/(a+b))*(a+b*sec(e+f*x))^m*sqrt(2)*tan(e+f*x)/(b^2*f*(2+m)*((a+b*sec(e+f*x))/(a+b))^m*sqrt(1+sec(e+f*x)))", "a,b,e,f,m"},
		{"csc(c+d*x)^2*(a+b*sec(c+d*x))^n", "-cot(c+d*x)*(a+b*sec(c+d*x))^n/d+b*n*AppellF1(1/2,1/2,1-n,3/2,1/2*(1-sec(c+d*x)),b*(1-sec(c+d*x))/(a+b))*(a+b*sec(c+d*x))^n*sqrt(2)*tan(c+d*x)/((a+b)*d*((a+b*sec(c+d*x))/(a+b))^n*sqrt(1+sec(c+d*x)))", "a,b,c,d,n"},
		{"csc(c+d*x)^4*(a+b*sec(c+d*x))^n", "-1/6*AppellF1(-3/2,5/2,-n,-1/2,1/2*(1-sec(c+d*x)),b*(1-sec(c+d*x))/(a+b))*cot(c+d*x)^3*(1+sec(c+d*x))^(3/2)*(a+b*sec(c+d*x))^n/(d*((a+b*sec(c+d*x))/(a+b))^n*sqrt(2))-3/2*AppellF1(-1/2,5/2,-n,1/2,1/2*(1-sec(c+d*x)),b*(1-sec(c+d*x))/(a+b))*cot(c+d*x)*(a+b*sec(c+d*x))^n*sqrt(1+sec(c+d*x))/(d*((a+b*sec(c+d*x))/(a+b))^n*sqrt(2))+AppellF1(1/2,3/2,-n,3/2,1/2*(1-sec(c+d*x)),b*(1-sec(c+d*x))/(a+b))*(a+b*sec(c+d*x))^n*tan(c+d*x)/(d*((a+b*sec(c+d*x))/(a+b))^n*sqrt(2)*sqrt(1+sec(c+d*x)))+1/2*AppellF1(1/2,5/2,-n,3/2,1/2*(1-sec(c+d*x)),b*(1-sec(c+d*x))/(a+b))*(a+b*sec(c+d*x))^n*tan(c+d*x)/(d*((a+b*sec(c+d*x))/(a+b))^n*sqrt(2)*sqrt(1+sec(c+d*x)))", "a,b,c,d,n"},
		// answered before this change (pins)
		{"(a+b*cos(c+d*x)*sin(c+d*x))^m", "-AppellF1(1/2,1/2,-m,3/2,1/2*(1-sin(2*c+2*d*x)),b*(1-sin(2*c+2*d*x))/(2*a+b))*cos(2*c+2*d*x)*(a+1/2*b*sin(2*c+2*d*x))^m/(d*((2*a+b*sin(2*c+2*d*x))/(2*a+b))^m*sqrt(2)*sqrt(1+sin(2*c+2*d*x)))", "a,b,c,d,m"},
		{"e^(n*cos(a+b*x))*tan(a+b*x)", "-Ei(n*cos(a+b*x))/b", "a,b,e,n"},
		{"e^(n*cos(a*c+b*c*x))*tan(c*(a+b*x))", "-Ei(n*cos(c*(a+b*x)))/(b*c)", "a,b,c,e,n"},
		{"e^(n*cos(c*(a+b*x)))*tan(a*c+b*c*x)", "-Ei(n*cos(a*c+b*c*x))/(b*c)", "a,b,c,e,n"},
		{"e^(n*sin(a+b*x))*cot(a+b*x)", "Ei(n*sin(a+b*x))/b", "a,b,e,n"},
		{"e^(n*sin(a*c+b*c*x))*cot(c*(a+b*x))", "Ei(n*sin(c*(a+b*x)))/(b*c)", "a,b,c,e,n"},
		{"e^(n*sin(c*(a+b*x)))*cot(a*c+b*c*x)", "Ei(n*sin(a*c+b*c*x))/(b*c)", "a,b,c,e,n"},
	} {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateStringWithParams(tc.expr, "x", strings.Split(tc.params, ","))
			if err != nil || strings.TrimSpace(got) == "" || isNonElementaryOutputString(got) || strings.Contains(got, UndecidedIntegralText) {
				t.Fatalf("%s: expected an answer, got %q (err %v)", tc.expr, got, err)
			}
			if !RubiResultEquivalent(tc.expr, "x", got, tc.rubi) {
				t.Fatalf("%s: answer %q is not equivalent to RUBI's %q", tc.expr, got, tc.rubi)
			}
			if RubiResultEquivalent(tc.expr, "x", "(11/10)*("+got+")", tc.rubi) {
				t.Fatalf("%s: an 11/10 copy of the answer was certified equivalent", tc.expr)
			}
		})
	}
}

// The family: higher powers k (cofactor V^(k-1)), numeric exponents, the mirror sec(u)^2*(a+b*csc(u))^m of
// csc(u)^2*(a+b*sec(u))^n, a sign flip, the csc/cot mirrors of the sec^2 rows. Each answer is certified against the
// integrand as written, and a tampered copy is not.
func TestRubiB14AppellChartVariationso8us8a(t *testing.T) {
	const chart = "trig-linear-chart"
	for _, tc := range []struct {
		expr, params, method string
	}{
		{"sec(e+f*x)^4*(a+b*sec(e+f*x))^m", "a,b,e,f,m", chart},
		{"sec(e+f*x)^2*(a+b*csc(e+f*x))^m", "a,b,e,f,m", chart},
		{"csc(e+f*x)^4*(a+b*csc(e+f*x))^m", "a,b,e,f,m", chart},
		{"csc(x)*(a-b*csc(x))^m", "a,b,m", chart},
		{"csc(e+f*x)^2*(a+b*csc(e+f*x))^(1/3)", "a,b,e,f", chart},
		// a numeric exponent the half-angle pre-exact route answers first: the post-failure chart never preempts it
		{"sec(x)*(a+b*sec(x))^(2/3)", "a,b", "trig-half-angle-merged-chart"},
		{"(a+b*csc(e+f*x)^2)^p*(d*cos(e+f*x))^m", "a,b,d,e,f,m,p", chart},
		{"(d*csc(e+f*x))^m*(a+b*csc(e+f*x)^2)^p", "a,b,d,e,f,m,p", chart},
		{"(a+b*csc(e+f*x)^2)^p*(d*cot(e+f*x))^m", "a,b,d,e,f,m,p", chart},
	} {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			out, err := IntegrateExpr(tc.expr, "x", &IntegrateOptions{
				Params: strings.Split(tc.params, ","), AllowSplit: true, AllowHeuristics: true, Verify: true,
			})
			if err != nil || out == nil {
				t.Fatalf("%s: IntegrateExpr failed: %v", tc.expr, err)
			}
			if out.Status != IntegrationStatusSuccess || out.Certificate == nil || out.Certificate.Method != tc.method {
				t.Fatalf("%s: want a %s answer, got status %q certificate %+v: %s", tc.expr, tc.method, out.Status, out.Certificate, out.Formatted)
			}
			answer := strings.TrimSpace(out.Formatted)
			if v := verifyHypergeometricAnswerByComplexAD(tc.expr, answer, "x"); !v.Certifies() {
				t.Fatalf("%s: answer %q not certified: %s", tc.expr, answer, v.Details)
			}
			if v := verifyHypergeometricAnswerByComplexAD(tc.expr, "(11/10)*("+answer+")", "x"); v.Certifies() {
				t.Fatalf("%s: an 11/10 copy of the answer was certified", tc.expr)
			}
		})
	}
}

// The Moebius step on its own: the V image of csc(u)^k*(a+b*csc(u))^m, read in the sine chart as
// U^(-k-m) (1+(a/b)U)^m (1-U^2)^(-1/2), is (1+V)^(-1/2) (1-V)^(-1/2) (1+(b/a)V)^m times V^(k-1): the power of V is
// minus the sum of the U-exponents minus 2, a cofactor for k >= 2.
func TestTrigChartReciprocalImageo8us8a(t *testing.T) {
	for k := 1; k <= 4; k++ {
		expr := mustParseExpr(t, "csc(x)^"+big.NewInt(int64(k)).String()+"*(a+b*csc(x))^m")
		working, theta, thetaStr, beta, ok := oddParityPrepare(expr, "x")
		if !ok {
			t.Fatalf("k=%d: no chart argument", k)
		}
		in, ok := trigChartRead(working, theta, thetaStr, beta, "sin", "x", []string{"a", "b", "m"}, true)
		if !ok {
			t.Fatalf("k=%d: the sine chart did not read the integrand", k)
		}
		rec, ok := in.reciprocal()
		if !ok {
			t.Fatalf("k=%d: the Moebius step declined", k)
		}
		if rec.kept != "csc" || rec.hasMono || rec.mono != nil || rec.extra == nil || !sicfNonzero(rec.extra.lambda) {
			t.Fatalf("k=%d: V image kept=%s hasMono=%v mono=%v extra=%+v", k, rec.kept, rec.hasMono, rec.mono, rec.extra)
		}
		if got := formatExpr(rec.extra.exp.expr()); got != "m" {
			t.Errorf("k=%d: exponent of the linear form %q, want m", k, got)
		}
		if sicfNonzero(sicfSub(rec.extra.mu, sicfDiv(sicfSym("b"), sicfSym("a")))) {
			t.Errorf("k=%d: linear form 1 + (%s) V, want 1 + (b/a) V", k, rec.extra.mu.str())
		}
		for _, f := range []expForm{rec.plus, rec.minus} {
			if c, ok := f.constant(); !ok || c.Cmp(big.NewRat(-1, 2)) != 0 {
				t.Errorf("k=%d: exponent of 1 +- V is %s, want -1/2", k, formatExpr(f.expr()))
			}
		}
		if len(rec.cofactor) != k {
			t.Fatalf("k=%d: cofactor of degree %d, want V^%d", k, len(rec.cofactor)-1, k-1)
		}
		for i, c := range rec.cofactor {
			if want := i == k-1; c.isOne() != want || !want && sicfNonzero(c) {
				t.Errorf("k=%d: cofactor coefficient %d is %s", k, i, c.str())
			}
		}
	}
}

// The step declines when the power of V is no integer (four forms remain), and the route declines those integrands.
func TestTrigChartReciprocalDeclineso8us8a(t *testing.T) {
	params := []string{"a", "b", "c", "d", "m", "q"}
	expr := mustParseExpr(t, "sin(x)^(1/3)*(a+b*sin(x))^m")
	working, theta, thetaStr, beta, ok := oddParityPrepare(expr, "x")
	if !ok {
		t.Fatal("no chart argument")
	}
	in, ok := trigChartRead(working, theta, thetaStr, beta, "sin", "x", params, false)
	if !ok {
		t.Fatal("the sine chart did not read the integrand")
	}
	rec, ok := in.reciprocal()
	if !ok {
		t.Fatal("the Moebius step declined")
	}
	if !rec.hasMono || rec.mono == nil || formatExpr(rec.mono.exp.expr()) != formatExpr(newExpForm(big.NewRat(-4, 3)).plus(in.extra.exp.neg()).expr()) {
		t.Fatalf("V image of sin^(1/3)*(a+b*sin)^m should keep V^(-4/3-m), got hasMono=%v mono=%+v", rec.hasMono, rec.mono)
	}
	if _, ok := rec.build(expr, working, "x"); ok {
		t.Fatal("a four-form V image was built")
	}
	for _, in := range []string{
		"sin(x)^(1/3)*(a+b*sin(x))^m",
		"sin(x)^(1/3)*(a+b*sin(x))^m*(c+d*sin(x))^q",
		"csc(x)^(1/2)*(a+b*csc(x))^m",
	} {
		if got, ok := trigLinearChartRun(mustParseExpr(t, in), "x", params); ok {
			t.Errorf("%s: the chart should decline, got %s", in, got)
		}
	}
}

// The Laurent reading of (a+b*sec(u)^2)^p in the cos chart: the generic factor (b+a*U^2)^p beside U^(-2p).
func TestTrigChartLaurentGenericFactoro8us8a(t *testing.T) {
	expr := mustParseExpr(t, "(a+b*sec(x)^2)^p*(d*sin(x))^m")
	working, theta, thetaStr, beta, ok := oddParityPrepare(expr, "x")
	if !ok {
		t.Fatal("no chart argument")
	}
	in, ok := trigChartRead(working, theta, thetaStr, beta, "cos", "x", []string{"a", "b", "d", "m", "p"}, true)
	if !ok {
		t.Fatal("the cosine chart did not read the integrand")
	}
	if len(in.generic) != 1 || !in.hasMono {
		t.Fatalf("want one generic factor beside a monomial, got generic=%v hasMono=%v", in.generic, in.hasMono)
	}
	if got := formatExpr(in.generic[0]); !strings.Contains(got, "a*") || strings.Contains(got, "^(-") || strings.Contains(got, "^-") {
		t.Errorf("generic factor %q is not a polynomial binomial in U", got)
	}
	if got, want := formatExpr(in.monoExp.expr()), formatExpr(newExpForm(nil).plus(mustExpForm(t, "p").scaled(big.NewRat(-2, 1))).expr()); got != want {
		t.Errorf("monomial exponent %q, want %q", got, want)
	}
}

func mustExpForm(t *testing.T, s string) expForm {
	t.Helper()
	f, ok := parseExpForm(mustParseExpr(t, s))
	if !ok {
		t.Fatalf("no exponent form for %q", s)
	}
	return f
}
