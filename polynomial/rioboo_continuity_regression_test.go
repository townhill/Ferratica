package polynomial

import (
	"math"
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-o3q8. The rational integrator returned antiderivatives that were WRONG BY
// MULTIPLES OF pi.
//
// WHY A DERIVATIVE CHECK CANNOT REPLACE THESE TESTS, which is the whole reason the defect survived
// so long. The broken answers differentiate correctly EVERYWHERE EXCEPT a measure-zero set, so
// every derivative-based gate passed them. verifyAntiderivativeNumericVerdict goes further and
// explicitly SKIPS points whose second difference is large ("Skip non-smooth points" in
// sqrt_quadratic_numeric_verify.go) -- which is precisely the jump. Only comparing F(b)-F(a)
// against a quadrature of the integrand exposes it.
//
// THE DEFECT. LogToAtanScaled returned the naive single -2r*arctan(B/A). That is a correct
// DERIVATIVE identity and a false statement about FUNCTIONS: arctan(B/A) jumps by pi wherever A
// vanishes. Bronstein (Symbolic Integration I, section 2.8) gives Rioboo's algorithm precisely to
// avoid this, producing a SUM OF ARCTANGENTS OF POLYNOMIALS, and notes the naive form differs from
// it "only by a step function" (Fig. 2.2).

// ftcResidual integrates f over [a,b] by composite Simpson and returns (F(b)-F(a)) - integral.
// Callers must choose [a,b] on which the integrand is continuous, so that any nonzero residual is
// a defect in the antiderivative rather than a genuine singularity.
func ftcResidual(t *testing.T, integrand, answer, variable string, a, b float64) (residual, quad float64, ok bool) {
	t.Helper()
	fAST, ferr := parser.Parse(integrand)
	if len(ferr) > 0 || fAST == nil {
		t.Errorf("parse integrand %q failed", integrand)
		return 0, 0, false
	}
	aAST, aerr := parser.Parse(answer)
	if len(aerr) > 0 || aAST == nil {
		t.Errorf("parse answer %q failed", answer)
		return 0, 0, false
	}
	// log(f) and log|f| share a derivative; the real antiderivative convention is log|f|, for a log
	// term with a variable-free coefficient (Rothstein-Trager / Rioboo answers are sums of those).
	aAST = wrapAdditiveLogTermsInAbs(aAST, variable, nil)
	key := strings.ToLower(variable)

	evalF := func(x float64) (float64, bool) {
		r, err := evalNumericExprFloat64(fAST, map[string]float64{key: x})
		return r, err == nil && !math.IsNaN(r) && !math.IsInf(r, 0)
	}
	evalA := func(x float64) (float64, bool) {
		r, err := evalNumericExprFloat64(aAST, map[string]float64{key: x})
		return r, err == nil && !math.IsNaN(r) && !math.IsInf(r, 0)
	}

	const N = 200000 // even, so composite Simpson applies
	h := (b - a) / N
	sum := 0.0
	for i := 0; i <= N; i++ {
		x := a + float64(i)*h
		fv, good := evalF(x)
		if !good {
			t.Errorf("%s: integrand not evaluable at %v; choose a continuous window", integrand, x)
			return 0, 0, false
		}
		w := 2.0
		switch {
		case i == 0 || i == N:
			w = 1
		case i%2 == 1:
			w = 4
		}
		sum += w * fv
	}
	quad = sum * h / 3

	fa, ok1 := evalA(a)
	fb, ok2 := evalA(b)
	if !ok1 || !ok2 {
		t.Errorf("%s: antiderivative not evaluable at an endpoint of [%v,%v]", integrand, a, b)
		return 0, 0, false
	}
	return (fb - fa) - quad, quad, true
}

// TestRiobooBronsteinExample2_20 is the book's own benchmark for this algorithm.
//
// Symbolic Integration I, Example 2.8.1 / eq (2.20):
//
//	int (x^4-3x^2+6)/(x^6-5x^4+5x^2+4) dx = arctan((x^5-3x^3+x)/2) + arctan(x^3) + arctan(x)
//
// The denominator has no real root (substituting u=x^2 gives u^3-5u^2+5u+4, whose only real root is
// negative), so the integrand is continuous on all of R and a correct antiderivative must be too.
//
// Before Rioboo was implemented this returned -arctan((3x-x^3)/(x^2-2)) -- literally arctan(A/B)
// for the book's own A=x^3-3x, B=x^2-2, i.e. verbatim the naive form (2.18) -- and was off by
// exactly pi on [0,2] and 2pi on [-2,2], with a -pi jump at x=sqrt(2).
func TestRiobooBronsteinExample2_20(t *testing.T) {
	const integrand = "(x^4-3*x^2+6)/(x^6-5*x^4+5*x^2+4)"

	got, err := IntegrateString(integrand, "x")
	if err != nil {
		t.Fatalf("integration failed: %v", err)
	}
	t.Logf("answer: %s", got)

	// Windows deliberately spanning x=sqrt(2), where the old naive form jumped by pi.
	for _, w := range []struct{ a, b float64 }{{0, 1}, {0, 2}, {-2, 2}, {0, 3}, {-3, 3}} {
		res, quad, ok := ftcResidual(t, integrand, got, "x", w.a, w.b)
		if !ok {
			continue
		}
		if math.Abs(res) > 1e-7*(1+math.Abs(quad)) {
			t.Errorf("[%v,%v] F(b)-F(a) differs from the integral by %+.6f (= %+.4f*pi); "+
				"the antiderivative is discontinuous on this window\n  answer: %s",
				w.a, w.b, res, res/math.Pi, got)
		}
	}
}

// TestRiobooArctanContinuityCorpus covers the family from the o3q8 report. Every denominator here
// is strictly positive on R, so each integrand is continuous and every residual must vanish.
//
// The measured pre-fix errors, all exact multiples of pi, were:
//
//	v^4/(1+v^6)  -pi/3         (jumps at v = +-2/sqrt(3))
//	v^4/(1+v^4)  +pi/sqrt(2)   (jumps at v = +-1/sqrt(2))
//	1/(1+v^4)    -pi/(2sqrt2)  (jump at v = 0)
//
//	v/(1+v^6)    not even EVALUABLE at v=0 (argument arctan(((2-v^2)/v^2)/sqrt(3)))
//	v^3/(1+v^6)  likewise
//
// while 1/(1+v^6) and v^2/(1+v^6) were already correct -- they took a code path that produced
// arctangents of POLYNOMIALS. The contrast is the signature of the bug, so the already-correct
// cases are kept here as controls: a regression breaking them would be a different fault with the
// same symptom.
func TestRiobooArctanContinuityCorpus(t *testing.T) {
	// ASYMMETRIC WINDOWS ARE REQUIRED. v/(1+v^6) and v^3/(1+v^6) are ODD, so on a symmetric
	// window both the integral and F(b)-F(a) vanish and the jumps cancel exactly. An earlier
	// probe using only [-3,3] therefore reported them clean when they are not.
	//
	// WINDOWS ARE PER CASE because the integrand must be CONTINUOUS on the window for a nonzero
	// residual to mean a defective antiderivative. The 2-v^4 and 3-v^4 families have real poles
	// at the fourth roots of the constant (2^(1/4) is about 1.189), so they get a narrow window.
	wide := []struct{ a, b float64 }{{-3, 3}, {0, 3}, {-2, 2}, {-1, 2}}
	narrow := []struct{ a, b float64 }{{-1, 1}, {0, 1}, {-1, 0.5}}

	cases := []struct {
		integrand string
		windows   []struct{ a, b float64 }
	}{
		// Already correct before this work; kept as controls.
		{"1/(1+v^2)", wide},
		{"1/(1+v^6)", wide},
		{"v^2/(1+v^6)", wide},
		{"v^2/(1+v^4)", wide},
		// Fixed by wiring Rioboo into trySymbolicArctanConversionGeneral. Both are ODD, and
		// before the fix their antiderivative was not even EVALUABLE at v=0 -- the argument was
		// arctan(((2-v^2)/v^2)/sqrt(3)), with a pole at the origin.
		{"v/(1+v^6)", wide},
		{"v^3/(1+v^6)", wide},
		// Fixed by the generic-parameter Rioboo in the biquadratic residue fold. These have
		// DEGREE-4 residue polynomials (v^4/(1+v^6) gives 1296z^4-36z^2+1), so they reach
		// neither LogToAtanScaled nor the degree-2 formatters.
		{"v^4/(1+v^6)", wide},
		{"v^4/(1+v^4)", wide},
		{"1/(1+v^4)", wide},
		{"(v^2+1)/(v^4+1)", wide},
		// The C < 0 mixed-pair fold: one real root pair +-p and one imaginary pair +-i*q.
		{"1/(2-v^4)", narrow},
		{"1/(2-v^4)^2", narrow},
		{"v^2/(3-v^4)", narrow},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			got, err := IntegrateString(tc.integrand, "v")
			if err != nil {
				t.Fatalf("integration failed: %v", err)
			}
			for _, w := range tc.windows {
				res, quad, ok := ftcResidual(t, tc.integrand, got, "v", w.a, w.b)
				if !ok {
					continue
				}
				if math.Abs(res) > 1e-6*(1+math.Abs(quad)) {
					t.Errorf("[%v,%v] F(b)-F(a) differs from the integral by %+.6f (= %+.4f*pi)\n"+
						"  answer: %s", w.a, w.b, res, res/math.Pi, got)
				}
			}
		})
	}
}

// TestRiobooFractionalTrigContinuity is the integrand o3q8 was originally filed against. The bead
// reported it rendering complex RootSum terms; by the time it was investigated it rendered real but
// DISCONTINUOUS -- off by pi/2 on [0.30,1.20].
//
// It carries sqrt(3) through the degree-4 biquadratic residue fold, and was measured at +pi/2 on
// [0.30,1.20] before the generic-parameter Rioboo landed. It is the case that closes the bead.
func TestRiobooFractionalTrigContinuity(t *testing.T) {
	const integrand = "cot(x)^(4/3)"
	got, err := IntegrateString(integrand, "x")
	if err != nil {
		t.Fatalf("integration failed: %v", err)
	}
	t.Logf("answer: %s", got)
	if isNonElementaryOutputString(got) {
		t.Fatalf("expected an elementary answer, got %q", got)
	}
	// Window inside (0, pi/2), where cot(x) > 0 so the 4/3 power is real and the integrand is
	// continuous.
	res, quad, ok := ftcResidual(t, integrand, got, "x", 0.30, 1.20)
	if !ok {
		return
	}
	if math.Abs(res) > 1e-6*(1+math.Abs(quad)) {
		t.Errorf("F(b)-F(a) differs from the integral by %+.6f (= %+.4f*pi)\n  answer: %s",
			res, res/math.Pi, got)
	}
}
