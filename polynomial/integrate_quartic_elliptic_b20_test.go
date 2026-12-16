package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/parser"
)

// qeDerivativeMatches checks d/dx answer = integrand at real points (real-axis AD, both sides of every branch
// point), independent of the route's own certificate.
func qeDerivativeMatches(t *testing.T, integrand, answer string, xs []float64) {
	t.Helper()
	ie, errs := parser.Parse(integrand)
	if len(errs) > 0 {
		t.Fatalf("integrand parse: %v", errs)
	}
	ae, errs := parser.Parse(answer)
	if len(errs) > 0 {
		t.Fatalf("answer parse: %v", errs)
	}
	checked := 0
	for _, x := range xs {
		// Each real x is tested on the axis (the evaluator declines the amplitude line Re phi = pi/2: those points are
		// skipped) and a hair above and below it, where the answer is analytic and the identity must hold by continuity.
		for _, im := range []float64{0, 1e-6, -1e-6} {
			env := map[string]complex128{"x": complex(x, im)}
			if im == 0 {
				env[cdRealAxisKey] = 1
			}
			fv, err1 := cdEval(ie, "x", env)
			av, err2 := cdEval(ae, "x", env)
			if err1 != nil || err2 != nil {
				// elliptic_pi outside the evaluator's range (amplitude lines, characteristic beyond its strip):
				// not checkable here, and not a failure of the answer.
				continue
			}
			checked++
			if cmplx.Abs(av.d-fv.v) > 1e-6*(1+cmplx.Abs(fv.v)) {
				t.Errorf("x=%v%+vi: d(answer)=%v, integrand=%v", x, im, av.d, fv.v)
			}
		}
	}
	if checked < len(xs) {
		t.Errorf("only %d evaluations checked", checked)
	}
}

func qeIntegrate(t *testing.T, expr string) string {
	t.Helper()
	res, err := IntegrateStringWithParams(expr, "x", nil)
	if err != nil {
		t.Fatalf("%q: %v", expr, err)
	}
	if !verifyHypergeometricAnswerByComplexAD(expr, res, "x").Certifies() {
		t.Fatalf("%q: not certified: %s", expr, res)
	}
	return res
}

func TestQuarticEllipticB20RationalRoots(t *testing.T) {
	for _, expr := range []string{
		"1/sqrt(x*(x-1)*(x-2)*(x-3))",
		"x/sqrt(x*(x-1)*(x-2)*(x-3))",
		"sqrt(x*(x-1)*(x-2)*(x-3))",
		"(x^2+1)/sqrt(x*(x-1)*(x-2)*(x-3))",
		"1/(x*sqrt((x+1)*(x-1)*(x+2)*(x-3)))",
	} {
		ans := qeIntegrate(t, expr)
		qeDerivativeMatches(t, expr, ans, []float64{-1.5, 3.5, 4.2, 2.5, 0.5})
	}
}

// TestQuarticEllipticB20IrreducibleCubicFactor is the Hearn row's quartic, (x+1)(x^3-x^2+3x+1) with an
// irreducible cubic factor (Cardano roots), alone and inside a sum with an elementary term.
func TestQuarticEllipticB20IrreducibleCubicFactor(t *testing.T) {
	for _, expr := range []string{
		"-sqrt(2)*sqrt(1+4*x+2*x^2+x^4)+x*sqrt(9-4*sqrt(2))",
	} {
		ans := qeIntegrate(t, expr)
		// x < -1 and x > the real root of x^3-x^2+3x+1 (about -0.2956): Q > 0 on both
		qeDerivativeMatches(t, expr, ans, []float64{-3, -1.7, -1.1, -0.2, 0.3, 1.4, 5})
	}
}

// TestQuarticEllipticB20RefutesTamperedAnswer: the certificate must reject 11/10 of the answer.
// TestQuarticEllipticB20QuadraticFactors: roots from the quadratic formula (complex pairs, real irrational pairs).
func TestQuarticEllipticB20QuadraticFactors(t *testing.T) {
	for _, expr := range []string{
		"1/sqrt((x^2+1)*(x^2+x+3))",
		"x/sqrt((x-1)*(x+2)*(x^2+3))",
		"1/sqrt((x^2-2)*(x^2-3))",
	} {
		ans := qeIntegrate(t, expr)
		qeDerivativeMatches(t, expr, ans, []float64{-3.3, -0.4, 0.6, 1.9, 4.1})
	}
}

func TestQuarticEllipticB20RefutesTamperedAnswer(t *testing.T) {
	expr := "1/sqrt(x*(x-1)*(x-2)*(x-3))"
	ans := qeIntegrate(t, expr)
	if verifyHypergeometricAnswerByComplexAD(expr, "(11/10)*("+ans+")", "x").Certifies() {
		t.Fatal("tampered answer was certified")
	}
}

// TestQuarticEllipticB20Declines: an irreducible quartic factor, a quartic with a parameter, and a cubic radicand
// are outside this version; the route must not answer them (and must not hang). The route is called directly: since
// RUBI batch 21 the cubic route (integrate_cubic_elliptic_b21.go) answers 1/sqrt(x^3+x+1) in the pipeline with a
// certified Legendre answer, so through the pipeline an elliptic answer is acceptable only with that certificate.
func TestQuarticEllipticB20Declines(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params []string
	}{
		{"1/sqrt(x^4+x+1)", nil},
		{"1/sqrt(x^4+a*x+1)", []string{"a"}},
		{"1/sqrt(x^3+x+1)", nil},
	} {
		if out, ok := quarticEllipticFallbackOutcome(tc.expr, "x", nil, &IntegrateOptions{Params: tc.params, AllowHeuristics: true}, nil); ok {
			t.Errorf("%q: the quartic route answered %.200s", tc.expr, out.Formatted)
		}
		res, _ := IntegrateStringWithParams(tc.expr, "x", tc.params)
		if strings.Contains(res, "elliptic_") && !specialAnswerCertifies(tc.expr, res) {
			t.Errorf("%q: uncertified elliptic answer %s", tc.expr, res)
		}
	}
}
