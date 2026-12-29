package polynomial

// Ferratica-lowhx: the Clausen route shipped (-1/2)*Cl_2(2*x) - x*log(2) for log(sin(x)), labelled
// certified. On the real line Cl_2(theta) = Im Li_2(e^(i theta)) and D Cl_2(theta) = -ln|2 sin(theta/2)| (NIST
// Handbook 25.12.7 and 25.12.9, extended by 2 pi periodicity), so that answer's derivative is ln|sin x|. The
// principal log(sin x) carries +i*pi wherever sin x < 0, so the answer was wrong on half of the real line.
// VerifyByDifferentiation reads Cl_2 through the builder's rule -ln(2 sin(theta/2)) and cannot see the
// difference, and neither complex-AD evaluator knew Cl_2, so nothing refuted it. The fix evaluates Cl_2 on its
// principal continuation (Li_2(e^(i theta)) - Li_2(e^(-i theta)))/(2i) in both evaluators (cdClausen2Of,
// evalClausen2), so the final refuter rejects such answers, and the Clausen route ships only an answer the
// principal-branch check certifies. The exponential-polylogarithm route then answers the family.

import (
	"fmt"
	"math"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/parser"
)

const (
	lowhxCatalan   = 0.9159655941772190150546035 // Cl_2(pi/2), NIST 25.12 / Catalan's constant
	lowhxGieseking = 1.0149416064096536250212025 // Cl_2(pi/3), the maximum of Cl_2
)

// TestClausen2ComplexKernelsLowhx checks the float kernel on the real line (the two classical values, the real
// series clausen2, and the slope -ln|2 sin(theta/2)| on both signs of sin(theta/2)), its complex slope against a
// central difference, and the 256-bit kernel against the float kernel at complex points.
func TestClausen2ComplexKernelsLowhx(t *testing.T) {
	for _, c := range []struct{ theta, want float64 }{{math.Pi / 2, lowhxCatalan}, {math.Pi / 3, lowhxGieseking}, {-math.Pi / 3, -lowhxGieseking}} {
		v, err := cdClausen2Of(cdual{complex(c.theta, 0), 1})
		if err != nil || math.Abs(real(v.v)-c.want) > 1e-13 || math.Abs(imag(v.v)) > 1e-13 {
			t.Fatalf("Cl_2(%g) = %v (err %v), want %.16g", c.theta, v.v, err, c.want)
		}
	}
	for _, theta := range []float64{1, 2.5, 4.5, 7, -1.3, 10, -8.2} { // sin(theta/2) < 0 at 7, -1.3, -8.2 and 10
		v, err := cdClausen2Of(cdual{complex(theta, 0), 1})
		if err != nil {
			t.Fatalf("Cl_2(%g): %v", theta, err)
		}
		if math.Abs(real(v.v)-clausen2(theta)) > 1e-10 {
			t.Errorf("Cl_2(%g) = %v, real series %v", theta, v.v, clausen2(theta))
		}
		slope := -math.Log(math.Abs(2 * math.Sin(theta/2)))
		if cmplx.Abs(v.d-complex(slope, 0)) > 1e-12 {
			t.Errorf("D Cl_2(%g) = %v, want -ln|2 sin(theta/2)| = %v", theta, v.d, slope)
		}
	}
	if _, err := cdClausen2Of(cdual{complex(2*math.Pi, 0), 1}); err == nil {
		t.Errorf("Cl_2 at its branch point 2 pi must be undefined for the derivative check")
	}
	env := &rsBigEnv{extended: true}
	for _, z := range []complex128{complex(1.3, 0.2), complex(4.5, -0.3), complex(-2, 0.7), complex(7, 0.15)} {
		f, err := cdClausen2Of(cdual{z, 1})
		if err != nil {
			t.Fatalf("Cl_2(%v): %v", z, err)
		}
		const h = 1e-6
		a, _ := cdClausen2Of(cdual{z + h, 1})
		b, _ := cdClausen2Of(cdual{z - h, 1})
		if cmplx.Abs((a.v-b.v)/(2*h)-f.d) > 1e-8 {
			t.Errorf("D Cl_2(%v) = %v, central difference %v", z, f.d, (a.v-b.v)/(2*h))
		}
		zb, _ := rsBigFromComplex(z)
		g, ok := env.evalClausen2(rsBigDual{zb, rsBigOne()})
		if !ok {
			t.Fatalf("256-bit Cl_2(%v) declined", z)
		}
		gv, _ := g.v.c128()
		gd, _ := g.d.c128()
		if cmplx.Abs(gv-f.v) > 1e-13 || cmplx.Abs(gd-f.d) > 1e-13 {
			t.Errorf("256-bit Cl_2(%v) = (%v, %v), float (%v, %v)", z, gv, gd, f.v, f.d)
		}
	}
	if _, ok := (&rsBigEnv{}).evalCall("cl_2", rsBigDual{rsBigOne(), rsBigOne()}); ok {
		t.Errorf("the plain 256-bit evaluator must keep declining Cl_2 (extended only)")
	}
}

// TestClausenAnswersRefutedOffTheirBranchLowhx: the final refuter rejects the Clausen answers the route used to
// ship for sign-changing arguments, and accepts Clausen answers that are right on the whole line because the
// argument never goes negative (1 - cos x = 2 sin(x/2)^2, 1 + cos x = 2 cos(x/2)^2, sin(x)^2). The tamper
// control changes one constant of a right answer. The route gate (clausenAnswerCertified) must agree.
func TestClausenAnswersRefutedOffTheirBranchLowhx(t *testing.T) {
	for _, c := range []struct {
		integrand, answer string
		right             bool
	}{
		{"log(sin(x))", "(-1/2)*Cl_2(2*x) - x*log(2)", false},
		{"log(2*sin(x))", "(-1/2)*Cl_2(2*x)", false},
		{"log(cos(x))", "(-1/2)*Cl_2(pi - 2*x) - x*log(2)", false},
		{"log(3*sin(2*x+1))", "(1/2)*((-1/2)*Cl_2(2*(2*x + 1)) - (2*x + 1)*log(2) + (2*x + 1)*log(3))", false},
		{"log(sin(x)+cos(x))", "(-1/2)*Cl_2(2*(x + pi/4)) + (-1/2)*(x + pi/4)*log(2)", false},
		{"log(1-cos(x))", "-2*Cl_2(x) - x*log(2)", true},
		{"log(1+cos(x))", "2*Cl_2(pi - x) - x*log(2)", true},
		{"log(sin(x)^2)", "-Cl_2(2*x) - 2*x*log(2)", true},
		{"log(1-cos(x))", "-2*Cl_2(x) - x*log(3)", false}, // tamper control
	} {
		refuted, detail := preExactIndependentRefutationLimits(c.integrand, c.answer, "x", nil, preExactVetoLimits)
		certified := verifyHypergeometricAnswerByComplexAD(c.integrand, c.answer, "x").Certifies()
		if c.right && (refuted || !certified) {
			t.Errorf("%s: right answer %q: refuted=%v (%s), certified=%v", c.integrand, c.answer, refuted, detail, certified)
		}
		// A wrong answer need not fail the certificate, whose samples lie within |x| < 0.75: sin(x) + cos(x) > 0
		// there, so it certifies the wrong answer for log(sin(x) + cos(x)). The refuter must reject every one.
		if !c.right && !refuted {
			t.Errorf("%s: wrong answer %q not refuted (certified=%v)", c.integrand, c.answer, certified)
		}
		if gate := clausenAnswerCertified(c.integrand, c.answer, "x"); gate != c.right {
			t.Errorf("%s: the Clausen route gate returned %v for %q", c.integrand, gate, c.answer)
		}
	}
}

// TestLogSineFamilyRightOnTheRealLineLowhx integrates the family end to end. Each answer must be labelled
// certified and its derivative must equal the principal integrand at real points on both signs of the sine.
func TestLogSineFamilyRightOnTheRealLineLowhx(t *testing.T) {
	xs := []float64{-5.5, -3.1, -1.7, -0.6, 0.4, 1.3, 2.3, 3.7, 4.7, 6.1}
	for _, expr := range []string{
		"log(sin(x))", "log(2*sin(x))", "log(cos(x))", "log(sin(2*x))", "log(sin(x/2))", "3*log(sin(x))",
		"log(3*sin(2*x+1))", "log(sin(x)+cos(x))", "log(sqrt(2)*sin(x+pi/4))", "log(tan(x))",
	} {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			outcome, err := IntegrateExpr(expr, "x", nil)
			if err != nil || outcome == nil || outcome.Status != IntegrationStatusSuccess {
				t.Fatalf("IntegrateExpr(%q) = %#v, err %v", expr, outcome, err)
			}
			if outcome.Certificate == nil || !outcome.Certificate.Verified {
				t.Fatalf("%s: answer %q is not labelled certified: %#v", expr, outcome.Formatted, outcome.Certificate)
			}
			bad, negative := lowhxRealLineMismatches(t, expr, outcome.Formatted, xs)
			if negative == 0 {
				t.Fatalf("%s: no sample where the log's argument is negative; the check would not see the defect", expr)
			}
			if len(bad) > 0 {
				t.Fatalf("%s: answer wrong on the real line:\n%s\nanswer: %.300s", expr, strings.Join(bad, "\n"), outcome.Formatted)
			}
		})
	}
	// Tamper control: the check rejects the Clausen answer the route used to ship.
	if bad, _ := lowhxRealLineMismatches(t, "log(sin(x))", "(-1/2)*Cl_2(2*x) - x*log(2)", xs); len(bad) == 0 {
		t.Fatalf("the real-line check accepted the old Clausen answer for log(sin(x))")
	}
}

// lowhxRealLineMismatches compares D(answer) with the integrand at real points by principal-branch complex AD
// (cdEval on the real axis: the repo's convention that the real line counts on a cut). negative counts the samples
// where the integrand is not real, i.e. where a log's argument is negative.
func lowhxRealLineMismatches(t *testing.T, integrand, answer string, xs []float64) (bad []string, negative int) {
	t.Helper()
	iAST, errs := parser.Parse(integrand)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", integrand, errs)
	}
	aAST, errs := parser.Parse(answer)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", answer, errs)
	}
	for _, x := range xs {
		env := map[string]complex128{"x": complex(x, 0), cdRealAxisKey: 0}
		want, err := cdEval(iAST, "x", env)
		if err != nil {
			t.Fatalf("%s at %v: %v", integrand, x, err)
		}
		if imag(want.v) != 0 {
			negative++
		}
		got, err := cdEval(aAST, "x", env)
		if err != nil {
			t.Fatalf("answer at %v: %v\nanswer: %.300s", x, err, answer)
		}
		if cmplx.Abs(got.d-want.v) > 1e-9*math.Max(1, cmplx.Abs(want.v)) {
			bad = append(bad, fmt.Sprintf("x = %v: D(answer) = %v, integrand %v", x, got.d, want.v))
		}
	}
	return bad, negative
}
