package polynomial

// Ferratica-2j83o: the final refuter confirms a float64 mismatch at 256 bits before it refutes, and the
// 256-bit evaluator declined Li_2, arccot, arcsec, arccsc, the Fresnel integrals and Lambert W, so an answer
// containing one of them was never refuted, however wrong. The kernels of special_function_veto_kernels_big.go
// close that for these six.

import (
	"math"
	"math/cmplx"
	"testing"

	"ferratica/parser"
)

// TestVetoKernelsAgreeWithFloatEvaluator2j83o: at complex points off every cut, the 256-bit value and derivative
// of each function agree with cdEval's to float64 accuracy, and the plain (non-extended) evaluator declines them.
func TestVetoKernelsAgreeWithFloatEvaluator2j83o(t *testing.T) {
	points := []complex128{complex(0.37, 0.21), complex(-1.7, 0.4), complex(2.3, -0.6), complex(-0.45, -1.2), complex(4.1, 0.3)}
	for _, name := range []string{"Li_2", "dilog", "arccot", "acot", "arcsec", "asec", "arccsc", "acsc", "arcsch", "arsech",
		"FresnelS", "FresnelC", "lambertw", "productlog"} {
		call, errs := parser.Parse(name + "(x)")
		if len(errs) > 0 {
			t.Fatalf("parse %s: %v", name, errs)
		}
		for _, z := range points {
			want, err := cdEval(call, "x", map[string]complex128{"x": z})
			if err != nil {
				t.Fatalf("cdEval %s(%v): %v", name, z, err)
			}
			zb, _ := rsBigFromComplex(z)
			env := &rsBigEnv{extended: true}
			got, ok := env.evalCall(lowerASCII(name), rsBigDual{zb, rsBigOne()})
			if !ok {
				t.Fatalf("256-bit %s(%v) declined", name, z)
			}
			gv, _ := got.v.c128()
			gd, _ := got.d.c128()
			if cmplx.Abs(gv-want.v) > 1e-12*math.Max(1, cmplx.Abs(want.v)) || cmplx.Abs(gd-want.d) > 1e-11*math.Max(1, cmplx.Abs(want.d)) {
				t.Errorf("%s(%v): 256-bit (%v, %v), float64 (%v, %v)", name, z, gv, gd, want.v, want.d)
			}
			if name == "arcsch" || name == "arsech" {
				continue // admitted by the plain evaluator too, as arccsch and arcsech always were
			}
			if _, ok := (&rsBigEnv{}).evalCall(lowerASCII(name), rsBigDual{zb, rsBigOne()}); ok {
				t.Errorf("the plain evaluator admitted %s", name)
			}
		}
	}
}

// TestVetoRefutesWrongAnswersWithTheseFunctions2j83o: answers wrong everywhere are refuted by the final refuter,
// and right answers with the same functions are not (the tamper pairs).
func TestVetoRefutesWrongAnswersWithTheseFunctions2j83o(t *testing.T) {
	for _, c := range []struct {
		integrand, answer string
		right             bool
	}{
		{"1/(1+x^2)", "arccot(x)", false},
		{"1/(1+x^2)", "-arccot(x)", true},
		{"1/(x*sqrt(x^2-1))", "2*arcsec(x)", false},
		{"1/(x^2*sqrt(1-1/x^2))", "arcsec(x)", true},
		{"-1/(x^2*sqrt(1-1/x^2))", "arccsc(x)", true},
		{"-1/(x^2*sqrt(1-1/x^2))", "arccsc(x) + x/10", false},
		// arccsc(x) = arcsin(1/x), so D arccsc(x) = -1/(x^2*sqrt(1-1/x^2)) = -1/(|x|*sqrt(x^2-1)) on the real line:
		// this pair is wrong for x < -1 only, which the refuter's samples reach (x = -6.3).
		{"-1/(x*sqrt(x^2-1))", "arccsc(x)", false},
		{"sin(x^2)", "FresnelS(x)", false},
		{"sin(x^2)", "sqrt(pi/2)*FresnelS(sqrt(2/pi)*x)", true},
		{"cos(x^2)", "sqrt(pi/2)*FresnelC(sqrt(2/pi)*x)", true},
		{"cos(x^2)", "sqrt(pi/2)*FresnelS(sqrt(2/pi)*x)", false},
		{"log(x)/(1-x)", "Li_2(x)", false},
		{"log(x)/(1-x)", "Li_2(1-x)", true},
		{"log(1-x)/x", "-dilog(x)", true},
		{"exp(x)/x", "lambertw(x)", false},
		{"lambertw(x)/(x*(1+lambertw(x)))", "lambertw(x)", true},
	} {
		refuted, detail := preExactIndependentRefutationLimits(c.integrand, c.answer, "x", nil, preExactVetoLimits)
		if refuted == c.right {
			t.Errorf("%s <- %s: refuted=%v (%s), right=%v", c.integrand, c.answer, refuted, detail, c.right)
		}
	}
}
