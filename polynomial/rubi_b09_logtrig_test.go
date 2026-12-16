package polynomial

import (
	"strings"
	"testing"
)

// integrate_post_failure_rewrites.go: by parts against log(x) whose remainder is a Si/Ci, Shi/Chi or li
// antiderivative (RUBI 3.3 rows 153-158, 194-199 and 54, batch 09). The by-parts step may ship the
// special-function sum because the remainder alone carries the special functions
// (postFailureSpecialPiecesCertified); two of these rows were engine ERRORs before (the core's Hermite
// reduction failed in the log-over-trig tower, and nothing answered after it).
func TestB09LogTimesTrigByPartsRows(t *testing.T) {
	ab := []string{"a", "b"}
	b09RunRows(t, []b09RouteRow{
		{"log(x)*sin(a+b*x)", "Ci(b*x)*cos(a)/b-cos(a+b*x)*log(x)/b-Si(b*x)*sin(a)/b", ab},
		{"log(x)*sin(a+b*x)^2", "-1/2*x+1/2*x*log(x)+1/4*cos(2*a)*Si(2*b*x)/b+1/4*Ci(2*b*x)*sin(2*a)/b-1/2*cos(a+b*x)*log(x)*sin(a+b*x)/b", ab},
		{"log(x)*sin(a+b*x)^3", "3/4*Ci(b*x)*cos(a)/b-1/12*Ci(3*b*x)*cos(3*a)/b-cos(a+b*x)*log(x)/b+1/3*cos(a+b*x)^3*log(x)/b-3/4*Si(b*x)*sin(a)/b+1/12*Si(3*b*x)*sin(3*a)/b", ab},
		{"cos(a+b*x)*log(x)", "-cos(a)*Si(b*x)/b-Ci(b*x)*sin(a)/b+log(x)*sin(a+b*x)/b", ab},
		{"cos(a+b*x)^2*log(x)", "-1/2*x+1/2*x*log(x)-1/4*cos(2*a)*Si(2*b*x)/b-1/4*Ci(2*b*x)*sin(2*a)/b+1/2*cos(a+b*x)*log(x)*sin(a+b*x)/b", ab},
		{"cos(a+b*x)^3*log(x)", "-3/4*cos(a)*Si(b*x)/b-1/12*cos(3*a)*Si(3*b*x)/b-3/4*Ci(b*x)*sin(a)/b-1/12*Ci(3*b*x)*sin(3*a)/b+log(x)*sin(a+b*x)/b-1/3*log(x)*sin(a+b*x)^3/b", ab},
		{"log(x)*sinh(a+b*x)", "-Chi(b*x)*cosh(a)/b+cosh(a+b*x)*log(x)/b-Shi(b*x)*sinh(a)/b", ab},
		{"log(x)*sinh(a+b*x)^2", "1/2*x-1/2*x*log(x)-1/4*cosh(2*a)*Shi(2*b*x)/b-1/4*Chi(2*b*x)*sinh(2*a)/b+1/2*cosh(a+b*x)*log(x)*sinh(a+b*x)/b", ab},
		{"log(x)*sinh(a+b*x)^3", "3/4*Chi(b*x)*cosh(a)/b-1/12*Chi(3*b*x)*cosh(3*a)/b-cosh(a+b*x)*log(x)/b+1/3*cosh(a+b*x)^3*log(x)/b+3/4*Shi(b*x)*sinh(a)/b-1/12*Shi(3*b*x)*sinh(3*a)/b", ab},
		{"cosh(a+b*x)*log(x)", "-cosh(a)*Shi(b*x)/b-Chi(b*x)*sinh(a)/b+log(x)*sinh(a+b*x)/b", ab},
		{"cosh(a+b*x)^2*log(x)", "-1/2*x+1/2*x*log(x)-1/4*cosh(2*a)*Shi(2*b*x)/b-1/4*Chi(2*b*x)*sinh(2*a)/b+1/2*cosh(a+b*x)*log(x)*sinh(a+b*x)/b", ab},
		{"cosh(a+b*x)^3*log(x)", "-3/4*cosh(a)*Shi(b*x)/b-1/12*cosh(3*a)*Shi(3*b*x)/b-3/4*Chi(b*x)*sinh(a)/b-1/12*Chi(3*b*x)*sinh(3*a)/b+log(x)*sinh(a+b*x)/b+1/3*log(x)*sinh(a+b*x)^3/b", ab},
		{"log(c*log(d*x)^p)", "-p*Li(d*x)/d+x*log(c*log(d*x)^p)", []string{"c", "d", "p"}},
		// variations: numeric coefficients, an even power, a shifted logarithm
		{"log(x)*sin(2*x)", "", nil},
		{"cos(3*x)^2*log(x)", "", nil},
		{"log(x)*cosh(x)^3", "", nil},
		{"log(2*x)*sin(a+b*x)", "", ab},
	}, 0)
}

// The special-function rule of the post-failure chain: certified exponential-integral pieces with special
// calls of their own ship among elementary ones; a shared special call (where cancellation lives), an
// algebraic-kind piece, an unverified piece or a piece without an answer do not.
func TestB09PostFailureSpecialPiecesRule(t *testing.T) {
	elementary := &IntegrationOutcome{Expr: "x", Status: IntegrationStatusSuccess, Formatted: "x^2/2"}
	theorem := func(expr, formula string) *IntegrationOutcome {
		return &IntegrationOutcome{Expr: expr, Status: IntegrationStatusSuccess, Formatted: formula,
			Certificate: &IntegrationCertificate{Engine: "service-preexact-candidate", Method: "trig-power-sici-fresnel", Verified: true}}
	}
	si := theorem("sin(x)/x", "Si(x)")
	unverified := &IntegrationOutcome{Expr: "sin(x)/x", Status: IntegrationStatusSuccess, Formatted: "Si(x)",
		Certificate: &IntegrationCertificate{Method: "trig-power-sici-fresnel", Verified: false}}
	appell := theorem("x^(3/2)/sqrt(1-x^2)", "2/5*x^(5/2)*AppellF1(5/4,1/2,1/2,9/4,x,-x)")
	undecided := &IntegrationOutcome{Expr: "sin(x)/x", Status: IntegrationStatusUnsupported, Formatted: UndecidedIntegralText}
	for _, tc := range []struct {
		name   string
		pieces []*IntegrationOutcome
		want   bool
	}{
		{"one Si piece among elementary pieces", []*IntegrationOutcome{elementary, si}, true},
		{"the Si piece alone", []*IntegrationOutcome{si}, true},
		{"two special pieces with distinct calls", []*IntegrationOutcome{si, theorem("cos(x)/x", "Ci(x)")}, true},
		{"two pieces sharing a call", []*IntegrationOutcome{theorem("exp(x)/x", "Ei(x)"), theorem("exp(x)*log(x)", "exp(x)*log(x) - Ei(x)")}, false},
		{"the same call spaced differently", []*IntegrationOutcome{theorem("exp(b*x)/x", "Ei(b*x)"), theorem("exp(b*x)*log(x)", "exp(b*x)*log(x) - Ei(b * x)")}, false},
		{"an Appell F1 piece", []*IntegrationOutcome{elementary, appell}, false},
		{"an unverified piece", []*IntegrationOutcome{elementary, unverified}, false},
		{"a piece without an answer", []*IntegrationOutcome{si, undecided}, false},
		{"no special piece", []*IntegrationOutcome{elementary, elementary}, false},
		{"no pieces", nil, false},
	} {
		if _, got := postFailureSpecialPiecesCertified(tc.pieces); got != tc.want {
			t.Errorf("%s: %v, want %v", tc.name, got, tc.want)
		}
	}
	calls := namedSpecialFunctionCalls("lnGAMMA(x) + GAMMA(1/3, x^3) - Ei(b*x) + 2*Ei(b * x) + FresnelC(x)")
	if got := strings.Join(calls, " "); got != "Ei(b*x) FresnelC(x) lnGAMMA(x) GAMMA(1/3,x^3)" {
		t.Errorf("namedSpecialFunctionCalls: %q", got)
	}
	// Two exponential-integral pieces that cancel: exp(x)/x + exp(x)*log(x) = D(exp(x)*log(x)). Whatever
	// answers it, no Ei may ship.
	res, err := IntegrateString("exp(x)/x + exp(x)*log(x)", "x")
	if err != nil {
		t.Fatal(err)
	}
	if containsNamedSpecialFunction(res) {
		t.Errorf("exp(x)/x + exp(x)*log(x): a special-function sum shipped: %s", res)
	}
}
