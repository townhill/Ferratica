package polynomial

// Ferratica-mz37d: two decided-verdict gaps left by qxvo9.
//   - power towers t = b^g: Bronstein Thm 5.9.1 (eqs. 5.16-5.17, pp.160-161) never constrains
//     a_0, so x^x + log(x), x^x + a*log(x), x^x + 1/log(x) are decided (power_tower_rde.go);
//   - exp-of-exp towers t = exp(h*exp(u)^d): p in K(x)(theta)[t, 1/t] with a_i in K(x) for i != 0
//     is decided by the hyperexponential version of the same argument (exp_of_exp_rde.go), after
//     every route has failed so that Ei answers are kept; nested towers of depth >= 3 are carried
//     through c*G + r by the linear transport after the classifier audit.

import (
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

func mz37dParse(t *testing.T, expr string) ast.Expr {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse %q: %v", expr, errs)
	}
	return parsed
}

func mz37dWantProof(t *testing.T, expr string, params []string, method string, needles ...string) {
	t.Helper()
	out := qxvo9Outcome(t, expr, params)
	if out.Status != IntegrationStatusNonElementary || out.Semantics != IntegrationSemanticProvedNonElementary {
		t.Fatalf("%s (params %v): status %q semantics %q formatted %q, want the proved verdict",
			expr, params, out.Status, out.Semantics, out.Formatted)
	}
	c := out.Certificate
	if c == nil || c.Method != method {
		t.Fatalf("%s: certificate %#v, want method %q", expr, c, method)
	}
	for _, needle := range needles {
		if !strings.Contains(c.Reason, needle) {
			t.Fatalf("%s: certificate reason lacks %q: %q", expr, needle, c.Reason)
		}
	}
}

// Part 1: a_0 involving theta = log(b) through the full service.
func TestPowerTowerThetaInA0IsDecidedMz37d(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params []string
	}{
		// the reported family
		{"x^x+log(x)", nil},
		{"x^x+a*log(x)", qxvo9A},
		{"x^x+log(x)^2/x", nil},
		// logarithms that are c*theta + const: the constant (and the branch) only enters a_0
		{"x^x+log(x^2)", nil},
		{"x^x-log(1/x)/3", nil},
		{"x^x+log(2*x)/log(x)", nil},
		{"x^x+log(a*x^3)", qxvo9A},
		// theta in a denominator of a_0: provably nonzero divisors
		{"x^x+1/log(x)", nil},
		{"x^x+1/log(x^2)", nil},
		{"x^x+x/(log(x)^2+1)", nil},
		// other written forms of the tower, Laurent terms, parameters
		{"exp(x*log(x))+log(x)", nil},
		{"1/x^x+log(x)*x", nil},
		{"(x^x)^2/a+log(x)/a", qxvo9A},
		{"x^(a*x)+log(x)/a", qxvo9A},
		{"(x+1)^x+log(x+1)^3", nil},
		{"x^(x^2)+x*log(x)", nil},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			needles := []string{"Thm 5.9.1", "Lemma 6.1.1", "decided: no solution", "a_0 in C(x)(theta)"}
			if len(tc.params) > 0 {
				needles = append(needles, "K=Q(a)", "generic values")
			}
			mz37dWantProof(t, tc.expr, tc.params, "rational-power-tower-hyperexponential-rde", needles...)
		})
	}
}

// The decider: theta may occur in a_0 only, each logarithm must be c*theta + const exactly, and a
// divisor must be provably nonzero after the constants are specialized.
func TestDecideRationalPowerTowerThetaClassMz37d(t *testing.T) {
	for _, tc := range []struct {
		expr      string
		params    []string
		decided   bool
		thetaInA0 bool
	}{
		{"x^x+log(x)", nil, true, true},
		{"x^x+a*log(x)", qxvo9A, true, true},
		{"x^x+log(x^2)", nil, true, true},
		{"x^x+1/log(x)", nil, true, true},
		{"x^x+1/log(x^2)", nil, true, true},
		{"x^x+log(2*x)/log(x)", nil, true, true},
		// a constant logarithm is a constant of C, allowed in a_0
		{"x^x+log(2)", nil, true, true},
		// one logarithm written twice is one atom (one constant): a_0 = 0
		{"x^x+log(x)-log(x)", nil, true, false},
		// two different ones keep their own constants: a_0 = lambda_1 - lambda_2 in C
		{"x^x+log(2*x)-log(x)", nil, true, true},
		{"x^x", nil, true, false},
		// theta or a log constant in a_i, i != 0: not this class. x^x*(1+log(x)) = (x^x)' is
		// elementary; log(2)*x^x, log(1)*x^x = 0 and x^x*(log(2*x)-log(x)) carry a constant that is
		// not known to be in K or nonzero.
		{"x^x*log(x)", nil, false, false},
		{"x^x*(1+log(x))", nil, false, false},
		{"x^x*(1+log(x))+log(x)", nil, false, false},
		{"x^x*(log(x^2)/2+1)", nil, false, false},
		{"x^x/log(x)", nil, false, false},
		{"log(2)*x^x", nil, false, false},
		{"log(1)*x^x", nil, false, false},
		{"x^x*(log(2*x)-log(x))", nil, false, false},
		// a logarithm that is not c*theta + const, or not of K(x)
		{"x^x+log(x+1)", nil, false, false},
		{"x^x+log(log(x))", nil, false, false},
		{"x^x+log(sin(x))", nil, false, false},
		{"x^x+sin(x)", nil, false, false},
		// a divisor whose value can vanish: log(4x)-2*log(2x)+log(x) is 0 on the principal branch,
		// log(x^2)-2*log(x) is 0 for x > 0
		{"x^x+1/(log(4*x)-2*log(2*x)+log(x))", nil, false, false},
		{"x^x+1/(log(x^2)-2*log(x))", nil, false, false},
		{"x^x+log(x)/(log(x)-log(x))", nil, false, false},
		{"x^x+log(x)/(log(x)/log(x)-1)", nil, false, false},
		// log and ln are both the natural logarithm, but each spelling keeps its own constant, so
		// log(x)-ln(x) = lambda_1 - lambda_2 is refused as a divisor
		{"x^x+1/(log(x)-ln(x))", nil, false, false},
		{"x^x+ln(x)", nil, true, true},
		// undeclared parameter; a declared one makes log(a) a constant of C
		{"x^x+a*log(x)", nil, false, false},
		{"x^x+log(a)", nil, false, false},
		{"x^x+log(a)", qxvo9A, true, true},
	} {
		verdict, decided := decideRationalPowerTowerNonElementary(mz37dParse(t, tc.expr), "x", tc.params)
		if decided != tc.decided {
			t.Fatalf("%s (params %v): decided=%v (%+v), want %v", tc.expr, tc.params, decided, verdict, tc.decided)
		}
		if decided && verdict.ThetaInA0 != tc.thetaInA0 {
			t.Fatalf("%s: ThetaInA0=%v, want %v", tc.expr, verdict.ThetaInA0, tc.thetaInA0)
		}
	}
}

// Out-of-class power towers with theta keep their elementary answers. The class criterion draws no verdict
// for the others: x^x*log(x) = (x^x)' - x^x and x^x + log(x+1) are proved by the exact core's Risch equation,
// and an integrand whose divisor or coefficient depends on the branch of the logarithm stays undecided.
func TestPowerTowerThetaOutsideA0IsNeverAProofMz37d(t *testing.T) {
	for _, expr := range []string{"x^x*(1+log(x))+log(x)", "exp(x*log(x))*(log(x)+1)+1/x"} {
		out := qxvo9Outcome(t, expr, nil)
		if out.Status != IntegrationStatusSuccess {
			t.Fatalf("%s: status %q (formatted %q), want the elementary answer", expr, out.Status, out.Formatted)
		}
	}
	for _, expr := range []string{"x^x*log(x)", "x^x+log(x+1)"} {
		out := qxvo9Outcome(t, expr, nil)
		if out.Semantics != IntegrationSemanticProvedNonElementary || out.Certificate == nil || out.Certificate.Engine != "exact-core" {
			t.Fatalf("%s: semantics %q, certificate %#v; want the exact core's proof", expr, out.Semantics, out.Certificate)
		}
	}
	for _, expr := range []string{"x^x+1/(log(4*x)-2*log(2*x)+log(x))", "x^x*(log(x^2)/2+1)", "x^x*(log(2*x)-log(x))"} {
		out := qxvo9Outcome(t, expr, nil)
		if out.Status == IntegrationStatusNonElementary || out.Semantics == IntegrationSemanticProvedNonElementary {
			t.Fatalf("%s: undecided input reported as a verdict: %#v", expr, out.Certificate)
		}
	}
}

// Part 2: the exp-of-exp class through the full service.
func TestExpOfExpTowerIsDecidedMz37d(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params []string
	}{
		// the reported family
		{"exp(exp(x))+x", nil},
		{"a*exp(exp(x))+x", qxvo9A},
		// coefficients of K(x), Laurent terms, a_0 in K(x)(exp(u))
		{"exp(exp(x))*x", nil},
		{"exp(exp(x))/x", nil},
		{"exp(exp(x))/(a*x)", qxvo9A},
		{"exp(exp(x))/x+exp(x)", nil},
		{"exp(exp(x))^2+x", nil},
		{"exp(exp(x))*x+1/exp(exp(x))", nil},
		// other inner and outer exponents: h*theta^d, theta = exp(u)
		{"exp(x*exp(x))+1", nil},
		{"2*exp((2*x+1)*exp(5*x-3))+x", nil},
		{"exp(exp(x)/x)+x", nil},
		{"exp(exp(-x))*x", nil},
		{"exp(1/exp(x))+x", nil},
		{"exp(exp(2*x))+exp(x)", nil},
		{"exp(exp(x^2))*x^2", nil},
		{"exp(a*exp(x))+x", qxvo9A},
		{"exp(exp(a*x))*(a+x)", qxvo9A},
		{"e^(e^x)+x", nil},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			needles := []string{"Thm 5.1.2", "Thm 5.9.1", "Lemma 6.1.1", "decided: no solution"}
			if len(tc.params) > 0 {
				needles = append(needles, "K=Q(a)", "generic values")
			}
			mz37dWantProof(t, tc.expr, tc.params, expOfExpTowerRDEMethod, needles...)
		})
	}
}

// The decider: membership is exact, a_i (i != 0) must avoid theta, and the exponents must be
// integer multiples of one theta and one eta.
func TestDecideExpOfExpTowerClassMz37d(t *testing.T) {
	for _, tc := range []struct {
		expr    string
		params  []string
		decided bool
		index   int
		degree  int
	}{
		{"exp(exp(x))", nil, true, 1, 1},
		{"exp(exp(x))+x", nil, true, 1, 1},
		{"1/exp(exp(x))", nil, true, -1, 1},
		{"exp(-exp(x))*x", nil, true, 1, 1},
		{"exp(exp(-x))", nil, true, 1, 1}, // theta = exp(-x)
		{"exp(1/exp(x))", nil, true, 1, -1},
		{"exp(exp(x))-exp(-exp(x))", nil, true, 1, 1},
		{"exp(2*exp(x))+exp(3*exp(x))", nil, true, 2, 1},
		{"exp(exp(2*x))+exp(x)", nil, true, 1, 2},
		{"exp(exp(x/2))+exp(x)", nil, true, 1, 1},
		{"a*exp(exp(x))", qxvo9A, true, 1, 1},
		{"e^(e^x)", nil, true, 1, 1},
		// a_1 involves theta: exp(x)*exp(exp(x)) = (exp(exp(x)))' is elementary
		{"exp(x)*exp(exp(x))", nil, false, 0, 0},
		{"exp(exp(x))*exp(x)+x", nil, false, 0, 0},
		{"exp(exp(x))/(1+exp(x))", nil, false, 0, 0},
		// the outer exponent is not a monomial h*theta^d, or not commensurable
		{"exp(exp(x)+x)", nil, false, 0, 0},
		{"exp(exp(x)+exp(2*x))", nil, false, 0, 0},
		{"exp(exp(x))+exp(exp(x)^2)", nil, false, 0, 0},
		{"exp(exp(x))+exp(a*exp(x))", qxvo9A, false, 0, 0},
		// two independent inner exponentials, a constant one, another function
		{"exp(exp(x))+exp(x^2)", nil, false, 0, 0},
		{"exp(exp(x))*exp(2)", nil, false, 0, 0},
		{"exp(exp(x))*log(x)", nil, false, 0, 0},
		{"exp(exp(x))+log(x)", nil, false, 0, 0},
		// nested towers are a different class
		{"exp(exp(exp(x)))", nil, false, 0, 0},
		// the coefficients cancel: p in K(x)(theta), or p = 0
		{"exp(exp(x))-exp(exp(x))+x", nil, false, 0, 0},
		{"exp(exp(x))*exp(-exp(x))", nil, false, 0, 0},
		{"0*exp(exp(x))", nil, false, 0, 0},
		{"(a-a)*exp(exp(x))", qxvo9A, false, 0, 0},
		// undeclared symbols, the imaginary unit, and e declared as a parameter are not constants of
		// K / not Euler's number
		{"a*exp(exp(x))", nil, false, 0, 0},
		{"exp(exp(i*x))", []string{"i"}, false, 0, 0},
		{"e^(e^x)", []string{"e"}, false, 0, 0},
	} {
		verdict, decided := decideExpOfExpTowerNonElementary(mz37dParse(t, tc.expr), "x", tc.params)
		if decided != tc.decided {
			t.Fatalf("%s (params %v): decided=%v (%+v), want %v", tc.expr, tc.params, decided, verdict, tc.decided)
		}
		if decided && (verdict.Index != tc.index || verdict.Degree != tc.degree) {
			t.Fatalf("%s: index %d degree %d, want %d, %d", tc.expr, verdict.Index, verdict.Degree, tc.index, tc.degree)
		}
	}
}

// Special-function and elementary answers found by the routes are kept: the exp-of-exp step runs
// only after every route has failed.
func TestExpOfExpTowerKeepsAnswersMz37d(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params []string
		want   IntegrationSemanticStatus
	}{
		{"exp(exp(x))+exp(x)", nil, IntegrationSemanticCertifiedSpecialFunction},
		{"exp(exp(x))-exp(-exp(x))", nil, IntegrationSemanticCertifiedSpecialFunction},
		{"exp(exp(x))/a", qxvo9A, IntegrationSemanticCertifiedSpecialFunction},
		{"exp(x)*exp(exp(x))", nil, IntegrationSemanticProvedElementary},
		{"exp(exp(x)+x)+x", nil, IntegrationSemanticProvedElementary},
		{"exp(exp(x))*exp(x)+x", nil, IntegrationSemanticProvedElementary},
	} {
		out := qxvo9Outcome(t, tc.expr, tc.params)
		if out.Status != IntegrationStatusSuccess || out.Semantics != tc.want {
			t.Fatalf("%s: status %q semantics %q formatted %q, want success with %q", tc.expr, out.Status, out.Semantics, out.Formatted, tc.want)
		}
	}
	answered := &IntegrationOutcome{Formatted: "exp(x) + Ei(exp(x))", Status: IntegrationStatusSuccess}
	if _, ok := expOfExpTowerVerdictOutcome("exp(exp(x))+exp(x)", "x", nil, answered); ok {
		t.Fatalf("the exp-of-exp step replaced an answer")
	}
	undecided := &IntegrationOutcome{Formatted: "Non-elementary integral", Status: IntegrationStatusPartial}
	out, ok := expOfExpTowerVerdictOutcome("a*exp(exp(x))+x", "x", &IntegrateOptions{Params: qxvo9A}, undecided)
	if !ok || out.Status != IntegrationStatusNonElementary || out.Semantics != IntegrationSemanticProvedNonElementary {
		t.Fatalf("the exp-of-exp step did not upgrade an Undecided outcome: %#v, %v", out, ok)
	}
	if _, ok := expOfExpTowerVerdictOutcome("a*exp(exp(x))+x", "x", nil, undecided); ok {
		t.Fatalf("an undeclared a was treated as a constant")
	}
}

// The pre-exact classifiers decide only with a provably nonzero constant factor: the zero
// integrand has the elementary integral 0.
func TestExpOfExpClassifiersRejectZeroFactorMz37d(t *testing.T) {
	type classifier func(e ast.Expr, v string) (string, bool)
	for _, tc := range []struct {
		name string
		fn   classifier
		expr string
		want bool
	}{
		{"exp-of-exp", tryClassifyExpOfExpNonElementary, "2*exp(exp(x))", true},
		{"exp-of-exp", tryClassifyExpOfExpNonElementary, "0*exp(exp(x))", false},
		{"exp-of-exp", tryClassifyExpOfExpNonElementary, "(1-1)*exp(exp(3*x))", false},
		{"nested", tryClassifyNestedExpTowerNonElementary, "-3*exp(exp(exp(x)))", true},
		{"nested", tryClassifyNestedExpTowerNonElementary, "0*exp(exp(exp(x)))", false},
		{"affine", tryClassifyAffineTimesExpOfAffineExpNonElementary, "3*exp((2*x+1)*exp(5*x-3))", true},
		{"affine", tryClassifyAffineTimesExpOfAffineExpNonElementary, "a*exp(x*exp(x))", true},
		{"affine", tryClassifyAffineTimesExpOfAffineExpNonElementary, "0*exp(x*exp(x))", false},
		{"affine", tryClassifyAffineTimesExpOfAffineExpNonElementary, "(a-a)*exp(x*exp(x))", false},
		{"affine", tryClassifyAffineTimesExpOfAffineExpNonElementary, "sin(0)*exp(x*exp(x))", false},
		{"affine", tryClassifyAffineTimesExpOfAffineExpNonElementary, "log(1)*exp(x*exp(x))", false},
		{"affine", tryClassifyAffineTimesExpOfAffineExpNonElementary, "sqrt(0)*exp(x*exp(x))", false},
		// provably nonzero constants that are not rational functions of symbols
		{"affine", tryClassifyAffineTimesExpOfAffineExpNonElementary, "sqrt(2)*exp(x*exp(x))", true},
		{"affine", tryClassifyAffineTimesExpOfAffineExpNonElementary, "2^(1/2)*exp(x*exp(x))", true},
		{"affine", tryClassifyAffineTimesExpOfAffineExpNonElementary, "exp(1)*log(2)*exp(x*exp(x))", true},
		{"affine", tryClassifyAffineTimesExpOfAffineExpNonElementary, "pi*i*exp(x*exp(x))", true},
	} {
		_, got := tc.fn(mz37dParse(t, tc.expr), "x")
		if got != tc.want {
			t.Fatalf("%s(%s) = %v, want %v", tc.name, tc.expr, got, tc.want)
		}
	}
}

// Nested exp towers (depth >= 3) under a constant factor and an additive term of K(x): proved by
// the linear transport after the classifier audit; a non-constant coefficient is not transported.
func TestNestedExpTowerVerdictIsTransportedMz37d(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params []string
	}{
		{"exp(exp(exp(x)))+x", nil},
		{"a*exp(exp(exp(x)))+x", qxvo9A},
		{"exp(exp(exp(x)))/a", qxvo9A},
		{"5*exp(exp(exp(2*x+1)))-1/(x+a)", qxvo9A},
		{"exp(exp(exp(exp(x))))*2+x^2", nil},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			mz37dWantProof(t, tc.expr, tc.params, decidedVerdictLinearTransportMethod, "Thm 2.4.1", "G is decided:", "Thm 5.9.1")
		})
	}
	for _, tc := range []struct {
		expr    string
		decided bool
	}{
		{"exp(exp(exp(x)))+x", true},
		{"exp(exp(exp(x)))*x", false},
		{"exp(exp(exp(x)))+exp(x)", false},
		{"exp(exp(exp(x)))+exp(exp(exp(x)))*x", false},
	} {
		_, decided := decideNonElementaryByLinearTransport(mz37dParse(t, tc.expr), "x", nil)
		if decided != tc.decided {
			t.Fatalf("%s: transport decided=%v, want %v", tc.expr, decided, tc.decided)
		}
	}
}
