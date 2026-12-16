package polynomial

import (
	"math/big"
	"os"
	"strings"
	"testing"

	"ferratica/parser"
)

// HANG_INVESTIGATION_20261126.md: RUBI 4.3.9, trig^m (a + b tan^n + c tan^(2n))^p.

// In the shifted mode sigma = 1/sqrt(2) is a field element: sigma^2 is 1/2 and 1/sigma is 2 sigma, in normal form
// (Ferratica-5mr76). Before the tower sigma was a free indeterminate and neither held.
func TestTrigEllipticShiftSigmaIsAlgebraic(t *testing.T) {
	cx := newEkCtx()
	cx.tower = ekSigmaTower()
	sig := ekSigma()
	if sq := ekMul(cx, sig, sig); !ekEq(cx, sq, NewRationalConst(big.NewRat(1, 2))) {
		t.Errorf("sigma^2 = %s, want 1/2", sq)
	}
	inv, err := ekInv(cx, sig)
	if err != nil || !ekEq(cx, inv, ekMul(cx, ekConst(2), sig)) {
		t.Errorf("1/sigma = %v (err %v), want 2 sigma", inv, err)
	}
	// (a + b sigma)^-1 has a denominator free of sigma: a^2 - b^2/2.
	a := NewRationalFunc(NewPolyVar("a"), newPolyOneDetached())
	b := NewRationalFunc(NewPolyVar("b"), newPolyOneDetached())
	el, err := ekInv(cx, ekAdd(cx, a, ekMul(cx, b, sig)))
	if err != nil || polyMentionsVar(el.Den, ekSigmaName) {
		t.Errorf("1/(a + b sigma) = %v (err %v): denominator must be free of sigma", el, err)
	}
}

// The double-angle split of a radicand quadratic in tan^2 is linear in no mode; every mode must decline it with
// little work. Before the sigma tower the shifted mode spent 458608 units (19.5 s, sigma-degree 32) on each of
// these, and the meter did not see the gcds that dominated.
func TestTrigEllipticShiftDeclinesTanQuarticSplitCheaply(t *testing.T) {
	const maxWork = 200000 // a fifteenth of ellipticWorkLimit; measured 147057 in the shifted mode, under 30000 in the others
	for _, in := range []string{
		"sqrt(a+b*tan(x)^2+c*tan(x)^4)",
		"tan(x)^2/(a+b*tan(x)^2+c*tan(x)^4)^(3/2)",
		"cot(x)^2*sqrt(a+b*tan(x)^2+c*tan(x)^4)",
		"cot(x)^4/sqrt(a+b*tan(x)^2+c*tan(x)^4)",
		"sqrt(2+3*tan(x)^2+5*tan(x)^4)",
		"tan(d+e*x)^2/sqrt(a+b*tan(d+e*x)^2+c*tan(d+e*x)^4)",
	} {
		parsed, errs := parser.Parse(in)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		split, ok := trigDoubleAngleRewrite(parsed, "x")
		if !ok {
			t.Fatalf("%s: no double-angle split", in)
		}
		for mode := ellipticModeCos; mode <= ellipticModeShift; mode++ {
			cx := newEkCtx()
			func() {
				defer func() {
					if r := recover(); r != nil {
						t.Errorf("%s mode %d: panic (%v)", in, mode, r)
					}
				}()
				if _, err := ellipticDecompose(cx, split, "x", mode); err == nil {
					t.Errorf("%s mode %d: accepted a radicand that is not linear", in, mode)
				}
			}()
			if cx.work > maxWork {
				t.Errorf("%s mode %d: %d units of work", in, mode, cx.work)
			}
		}
	}
}

func TestTanPullbackImageShape(t *testing.T) {
	cases := []struct {
		in    string
		image string // "" when the route must not read the integrand
	}{
		{"tan(d+e*x)^2/(a+b*tan(d+e*x)^2+c*tan(d+e*x)^4)^(3/2)", "(u^2/(a + b*u^2 + c*u^4)^(3/2))/(e*(1 + u*u))"},
		{"cot(x)^2*sqrt(a+b*tan(x)^2+c*tan(x)^4)", "(u^(-2)*sqrt(a + b*u^2 + c*u^4))/(1*(1 + u*u))"},
		{"cot(2*x)/sqrt(1+tan(2*x)^4)", "(u^(-1)/sqrt(1 + u^4))/(2*(1 + u*u))"},
		{"cot(x)^(-2)*sqrt(1+tan(x)^4)", "(u^2*sqrt(1 + u^4))/(1 + u*u)"},
		{"sqrt(cot(x))*sqrt(1+tan(x)^4)", "(sqrt(u^(-1))*sqrt(1 + u^4))/(1 + u*u)"},
		{"cot(x)^n*sqrt(1+tan(x)^4)", "((u^(-1))^n*sqrt(1 + u^4))/(1 + u*u)"},
		{"cot(2*x)^2*sqrt(1+tan(x)^4)", ""},         // a cot power with another argument
		{"tan(x)^2/(a+b*tan(x)^2)", ""},             // no radical: rational in tan, elementary
		{"x*sqrt(1+tan(x)^4)", ""},                  // the bare variable
		{"sqrt(1+tan(x)^4)*tan(2*x)", ""},           // two arguments
		{"sqrt(1+tan(x^2)^4)", ""},                  // argument not affine
		{"sin(x)*sqrt(1+tan(x)^4)", ""},             // another trigonometric call
		{"sqrt(1+tan(x)^4)^x", ""},                  // variable in an exponent
		{"sqrt(a+b*u^2+c*u^4)", ""},                 // no tangent at all
		{"sqrt(1+tan(x)^4)*sqrt(1+tan(a)^2)", "ok"}, // tan of a constant is a constant
	}
	for _, c := range cases {
		parsed, errs := parser.Parse(c.in)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		uVar := freshVariableName("u", parsed)
		image, _, ok := tanPullbackImage(parsed, "x", uVar)
		switch {
		case c.image == "" && ok:
			t.Errorf("%s: read as %s", c.in, formatExpr(image))
		case c.image == "ok" && !ok:
			t.Errorf("%s: declined", c.in)
		case c.image != "" && c.image != "ok":
			if !ok {
				t.Errorf("%s: declined", c.in)
				continue
			}
			// Compare as functions: the image text is formatting, the function is the contract.
			diff := "(" + strings.TrimSpace(formatExpr(image)) + ")-(" + c.image + ")"
			if !numericallyZeroForTest(t, diff, uVar) {
				t.Errorf("%s: image %s, want %s", c.in, formatExpr(image), c.image)
			}
		}
	}
}

// numericallyZeroForTest evaluates e at two complex points with generic parameter values.
func numericallyZeroForTest(t *testing.T, e, variable string) bool {
	t.Helper()
	parsed, errs := parser.Parse(e)
	if len(errs) > 0 {
		t.Fatal(errs)
	}
	env := map[string]complex128{}
	for i, name := range extractSymbolicParams(parsed, variable) {
		env[name] = complex(1.17+0.37*float64(i), 0.21)
	}
	for _, x := range []complex128{complex(0.61, 0.23), complex(0.37, -0.41)} {
		env[variable] = x
		v, err := cdEval(parsed, variable, env)
		if err != nil || real(v.v)*real(v.v)+imag(v.v)*imag(v.v) > 1e-18 {
			return false
		}
	}
	return true
}

// tanPullbackAnswer integrates through the whole pipeline and checks the acceptance contract of the route: an
// answer in Legendre integrals that the certifier accepts for the ORIGINAL integrand and refuses once tampered with.
func tanPullbackAnswer(t *testing.T, expr string, params []string) string {
	t.Helper()
	got, err := IntegrateStringWithParams(expr, "x", params)
	if err != nil {
		t.Fatalf("%s: %v", expr, err)
	}
	if !qebHasLegendre(got) {
		t.Fatalf("%s: no Legendre answer: %s", expr, got)
	}
	if !verifyHypergeometricAnswerByComplexAD(expr, got, "x").Certifies() {
		t.Errorf("%s: answer not certified", expr)
	}
	for _, tampered := range []string{"(11/10)*(" + got + ")", "(" + got + ")+x/1000"} {
		if verifyHypergeometricAnswerByComplexAD(expr, tampered, "x").Certifies() {
			t.Errorf("%s: a tampered answer certifies", expr)
		}
	}
	return got
}

// The target row of the report and neighbours of the corpus file: Undecided before Ferratica-zwgwm.
func TestTangentQuarticPullbackRubi439(t *testing.T) {
	abcde := []string{"a", "b", "c", "d", "e"}
	rows := []struct {
		in     string
		params []string
		slow   bool
	}{
		{"tan(d+e*x)^2/(a+b*tan(d+e*x)^2+c*tan(d+e*x)^4)^(3/2)", abcde, false},
		{"sqrt(a+b*tan(d+e*x)^2+c*tan(d+e*x)^4)", abcde, false},
		{"cot(d+e*x)^2*sqrt(a+b*tan(d+e*x)^2+c*tan(d+e*x)^4)", abcde, false},
		{"tan(x)^2/(a+b*tan(x)^2+c*tan(x)^4)^(3/2)", []string{"a", "b", "c"}, false}, // d = 0, e = 1
		{"sqrt(a+b*tan(d+e*x)^2+c*tan(d+e*x)^4)*tan(d+e*x)^2", abcde, true},
		{"cot(d+e*x)^4*sqrt(a+b*tan(d+e*x)^2+c*tan(d+e*x)^4)", abcde, true},
		{"tan(d+e*x)^4/sqrt(a+b*tan(d+e*x)^2+c*tan(d+e*x)^4)", abcde, true},
		{"tan(d+e*x)^2/sqrt(a+b*tan(d+e*x)^2+c*tan(d+e*x)^4)", abcde, true},
		{"1/sqrt(a+b*tan(d+e*x)^2+c*tan(d+e*x)^4)", abcde, true},
		{"cot(d+e*x)^2/sqrt(a+b*tan(d+e*x)^2+c*tan(d+e*x)^4)", abcde, true},
		// Numeric coefficients, generic and on the loci a - b + c = 0 and a = c of the report (Sect. 5), where the
		// answer must stay certified: no wrong answer and no verdict.
		{"tan(x)^2/(2+3*tan(x)^2+5*tan(x)^4)^(3/2)", nil, true},
		{"tan(x)^2/(1+3*tan(x)^2+2*tan(x)^4)^(3/2)", nil, true},
		{"tan(x)^2/(1+3*tan(x)^2+tan(x)^4)^(3/2)", nil, true},
	}
	for _, r := range rows {
		if r.slow && os.Getenv("BL_SLOW_TESTS") == "" {
			continue
		}
		got := tanPullbackAnswer(t, r.in, r.params)
		// No verdict: the core does not decide these (report, test plan item 7).
		if isNonElementaryOutputString(got) || strings.Contains(strings.ToLower(got), "undecided") {
			t.Errorf("%s: %s", r.in, got)
		}
	}
}

// Elementary neighbours stay elementary: the route is last and must not replace an elementary answer by a
// Legendre one (genus 0 on the loci b^2 = 4ac, a = 0, c = 0; odd in tan; no quartic).
func TestTangentQuarticPullbackKeepsElementaryAnswers(t *testing.T) {
	for _, r := range []struct {
		in     string
		params []string
	}{
		{"tan(x)^2/(1+tan(x)^2)^(3/2)", nil},
		{"tan(x)/(a+b*tan(x)^2+c*tan(x)^4)^(3/2)", []string{"a", "b", "c"}},
		{"1/(a+b*tan(x)^2)^(3/2)", []string{"a", "b"}},
		{"tan(x)^2/(1+2*tan(x)^2+tan(x)^4)^(3/2)", nil}, // b^2 = 4ac
		{"tan(x)^2/(3*tan(x)^2+2*tan(x)^4)^(3/2)", nil}, // a = 0
		{"tan(x)^2/(2+3*tan(x)^2)^(3/2)", nil},          // c = 0
	} {
		got, err := IntegrateStringWithParams(r.in, "x", r.params)
		if err != nil {
			t.Errorf("%s: %v", r.in, err)
			continue
		}
		if qebHasLegendre(got) || isNonElementaryOutputString(got) || strings.Contains(strings.ToLower(got), "undecided") {
			t.Errorf("%s: %s", r.in, got)
		}
	}
}

// A proof stays the outcome (user decision 2026-11-25, Ferratica-d3ix8), and the route runs on the
// outermost request only. The unguarded call answers, so the two declines below are the guards'.
func TestTangentQuarticPullbackGuards(t *testing.T) {
	const in = "sqrt(1+tan(x)^4)"
	if _, ok := tangentQuarticPullbackFallbackOutcome(in, "x", nil, &IntegrateOptions{}, nil); !ok {
		t.Fatalf("%s: the route does not answer", in)
	}
	proved := &IntegrationOutcome{Status: IntegrationStatusNonElementary}
	proved.Semantics = IntegrationSemanticProvedNonElementary
	if !outcomeProvesNonElementary(proved) {
		t.Fatal("outcome fixture does not model a proof")
	}
	if out, ok := tangentQuarticPullbackFallbackOutcome(in, "x", proved, &IntegrateOptions{}, nil); ok {
		t.Errorf("answered after a proof: %s", out.Formatted)
	}
	if out, ok := tangentQuarticPullbackFallbackOutcome(in, "x", nil, &IntegrateOptions{nestedWork: true}, nil); ok {
		t.Errorf("answered a nested request: %s", out.Formatted)
	}
}

// Derivative-divides integrates the image of u = tan as an inner request that shares the request's algebraic-core
// memo (Ferratica-we20e): the odd-parity chain has already sent the same image to the exact core, so the
// rescue must not run Trager's algorithm on it again. With the switch off the request answers the same and runs
// the integrator more often.
func TestDerivativeDividesSharesCoreMemo(t *testing.T) {
	const in = "tan(x)^2/(a+b*tan(x)^2+c*tan(x)^4)^(3/2)"
	run := func() (string, int, int) {
		opts := &IntegrateOptions{Params: []string{"a", "b", "c"}, AllowSplit: true, AllowHeuristics: true, Verify: true}
		out, err := IntegrateExpr(in, "x", opts)
		if err != nil || out == nil {
			t.Fatalf("%s: %v", in, err)
		}
		runs, hits := opts.routeWorkContext().algebraicCoreTraffic()
		return out.Formatted, runs, hits
	}
	shared, runsShared, hitsShared := run()
	prev := postFailureSharesCoreMemo
	postFailureSharesCoreMemo = false
	defer func() { postFailureSharesCoreMemo = prev }()
	fresh, runsFresh, hitsFresh := run()
	t.Logf("shared: runs %d hits %d; fresh: runs %d hits %d", runsShared, hitsShared, runsFresh, hitsFresh)
	// Both are certified answers of the same integrand; their text is not compared (answer text may vary).
	for _, got := range []string{shared, fresh} {
		if !verifyHypergeometricAnswerByComplexAD(in, got, "x").Certifies() {
			t.Errorf("answer not certified: %s", got)
		}
	}
	if hitsShared <= hitsFresh {
		t.Errorf("no additional memo hit with the memo shared: hits %d, fresh %d", hitsShared, hitsFresh)
	}
}
