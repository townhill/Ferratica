package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

// RUBI batch 13, the secant sections (4.5.0, 4.5.1.2, 4.5.1.4, 4.5.2.1, 4.5.3.1): the half-angle chart
// t = tan(theta/2) with merged radicals (integrate_trig_half_angle_chart.go), the real radical merge of the
// tangent chart (mergeRealRadicals), the cotangent case of the imaginary reciprocal linearization, the sign
// veto of the carrier route, and the pole pair u = +-i of quadratic radicals.

// TestTrigHalfAngleChartImageIdentity checks the merged substitution with no inner integration:
// F(x) = (prod extras)(x) * h(t(x)) * t'(x) with t = tan(theta/2) at complex points and parameters of both
// signs, the kappa factor locally constant (D kappa = 0), and the binomial reduction summing to the image.
func TestTrigHalfAngleChartImageIdentity(t *testing.T) {
	rows := []string{
		"1/sqrt(a+a*sec(c+d*x))",
		"cos(c+d*x)/sqrt(a+a*sec(c+d*x))",
		"sqrt(cos(c+d*x))/sqrt(a+a*sec(c+d*x))",
		"cot(c+d*x)^2*sqrt(a+a*sec(c+d*x))",
		"(c-c*sec(e+f*x))^2/sqrt(a+a*sec(e+f*x))",
		"sqrt(c+d*sec(e+f*x))/sqrt(a+a*sec(e+f*x))",
		// RUBI's A and B are spelled g and h here: cdEval looks symbols up lowercased, so A and a would
		// share one binding.
		"cos(c+d*x)^2*(g+h*sec(c+d*x))/(a+a*sec(c+d*x))^(3/2)",
		"1/(cos(c+d*x)^(3/2)*(a+a*sec(c+d*x))^(3/2))",
		"(a+a*sec(c+d*x))^(2/3)",
		"sec(c+d*x)*(a+b*sec(c+d*x))^(1/3)",
		"sec(c+d*x)^2*(a+b*sec(c+d*x))^(2/3)",
		// variations: numeric slope and offset, a constant factor
		"3*cos(2*x+1)/sqrt(5+5*sec(2*x+1))",
	}
	xs := []complex128{complex(0.31, 0.17), complex(-0.52, 0.23), complex(0.9, -0.41), complex(-1.3, -0.29)}
	bindings := []map[string]complex128{
		{"a": 2.5, "b": 1.5, "c": 0.7, "d": 1.1, "e": 0.4, "f": 1.3, "g": 0.6, "h": 1.9},
		{"a": -1.7, "b": 2.2, "c": -0.9, "d": -0.7, "e": -0.6, "f": -0.8, "g": -1.2, "h": 0.4},
		{"a": 1.9, "b": -2.3, "c": 1.1, "d": 2.4, "e": 0.9, "f": 2.1, "g": 2.2, "h": -0.7},
	}
	for _, integrand := range rows {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(integrand)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse: %v", errs)
			}
			working, theta, thetaStr, beta, ok := oddParityPrepare(parsed, "x")
			if !ok {
				t.Fatalf("prepare declined")
			}
			tVar := trigHalfAngleFreshVar(parsed)
			plan, merged := trigChartMergedImage(working, theta, thetaStr, tVar, "x", beta, trigHalfAngleMergeChart)
			if !merged {
				t.Fatalf("no merged image")
			}
			images := []ast.Expr{plan.image}
			if reduced := trigReduceBinomialImage(plan.image, tVar); len(reduced) > 0 {
				images = reduced
			}
			tOfX := trigHalfAngleReplacement(theta)
			checked := 0
			for _, binding := range bindings {
				for _, x := range xs {
					env := map[string]complex128{"x": x}
					for k, v := range binding {
						env[strings.ToLower(k)] = v
					}
					lhs, err := cdEval(parsed, "x", env)
					if err != nil {
						continue
					}
					tv, err := cdEval(tOfX, "x", env)
					if err != nil {
						continue
					}
					env2 := map[string]complex128{strings.ToLower(tVar): tv.v}
					for k, v := range binding {
						env2[strings.ToLower(k)] = v
					}
					var h complex128
					good := true
					for _, img := range images {
						hv, herr := cdEval(img, "\x00none", env2)
						if herr != nil {
							good = false
							break
						}
						h += hv.v
					}
					if !good {
						continue
					}
					factor := complex(1, 0)
					for _, extra := range plan.extras {
						ev, eerr := cdEval(extra, "x", env)
						if eerr != nil {
							good = false
							break
						}
						if cmplx.Abs(ev.d) > 1e-7*(1+cmplx.Abs(ev.v)) {
							t.Fatalf("extra %s is not locally constant: D = %v at x=%v", formatExpr(extra), ev.d, x)
						}
						factor *= ev.v
					}
					if !good {
						continue
					}
					if rhs := factor * h * tv.d; cmplx.Abs(lhs.v-rhs) > 1e-8*(1+cmplx.Abs(lhs.v)) {
						t.Fatalf("F(x)=%v but kappa*h(t)*t' = %v at x=%v params=%v", lhs.v, rhs, x, binding)
					}
					checked++
				}
			}
			if checked < 6 {
				t.Fatalf("only %d sample points evaluated", checked)
			}
		})
	}
}

// End to end through the route, each answer checked against the original integrand (complex AD for
// AppellF1 answers, the rendered both-sign verifier or complex AD otherwise) with a 101/100 tamper control.
func TestTrigHalfAngleChartRouteRows(t *testing.T) {
	rows := []string{
		"1/sqrt(a+a*sec(c+d*x))",
		"sqrt(cos(c+d*x))/sqrt(a+a*sec(c+d*x))",
		"cot(c+d*x)^2*sqrt(a+a*sec(c+d*x))",
		"(c-c*sec(e+f*x))^2/sqrt(a+a*sec(e+f*x))",
		"cos(c+d*x)^2*(A+B*sec(c+d*x))/(a+a*sec(c+d*x))^(3/2)",
		"1/(cos(c+d*x)^(3/2)*(a+a*sec(c+d*x))^(3/2))",
		"(a+a*sec(c+d*x))^(2/3)",
		"sec(c+d*x)*(a+b*sec(c+d*x))^(1/3)",
		// the rational part and the root share a binomial only after the canonical sign
		// (oddParityNormalizeLeadingSign): a + b + (b-a) t^2 and -a - b + (a-b) t^2
		"sec(c+d*x)/(a+b*sec(c+d*x))^(5/3)",
		// binomial reduction plus the direct AppellF1 path
		"sec(c+d*x)^3/(a+b*sec(c+d*x))^(1/3)",
		"3*cos(2*x+1)/sqrt(5+5*sec(2*x+1))",
	}
	for _, integrand := range rows {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(integrand)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse: %v", errs)
			}
			start := time.Now()
			var proof bool
			answer, ok := tryIntegrateTrigHalfAngleChart(parsed, "x", &proof, nil)
			if !ok {
				t.Fatalf("route declined %q after %v", integrand, time.Since(start))
			}
			t.Logf("%v exactProof=%v", time.Since(start).Round(time.Millisecond), proof)
			ver := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x")
			if !ver.Certifies() && verifyRenderedAnswerNumeric(integrand, answer, "x") != renderedMatch {
				t.Fatalf("answer for %q not certified (%s)\nanswer: %s", integrand, describeVerificationState(ver), answer)
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, "(101/100)*("+answer+")", "x"); v.Certifies() {
				t.Fatalf("tamper control: a 101/100 copy was certified")
			}
		})
	}
}

// The real radical merge of the tangent chart: products of fractional powers of sec and csc whose radicands
// are odd one by one but whose quotient is (c/d)*tan (RUBI 4.5.0).
func TestTangentChartRealRadicalMerge(t *testing.T) {
	rows := []string{
		"(c*sec(a+b*x))^(1/2)/(d*csc(a+b*x))^(1/2)",
		"(c*sec(a+b*x))^(1/2)/(d*csc(a+b*x))^(5/2)",
		"(d*csc(a+b*x))^(3/2)/(c*sec(a+b*x))^(3/2)",
		"1/((d*csc(a+b*x))^(1/2)*(c*sec(a+b*x))^(3/2))",
	}
	for _, integrand := range rows {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			answer, ok, _, elapsed := oddParityRun(t, integrand)
			if !ok {
				t.Fatalf("route declined %q after %v", integrand, elapsed)
			}
			ver := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x")
			if !ver.Certifies() && verifyRenderedAnswerNumeric(integrand, answer, "x") != renderedMatch {
				t.Fatalf("answer for %q not certified (%s)\nanswer: %s", integrand, describeVerificationState(ver), answer)
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, "(101/100)*("+answer+")", "x"); v.Certifies() {
				t.Fatalf("tamper control: a 101/100 copy was certified")
			}
		})
	}
}

// The cotangent case of the imaginary reciprocal linearization (RUBI 4.4.10): Si/Ci answers certified by
// complex AD against the integrand.
func TestImaginaryCotangentReciprocal(t *testing.T) {
	rows := []string{
		"1/((c+d*x)*(a+i*a*cot(e+f*x)))",
		"1/((c+d*x)^2*(a+i*a*cot(e+f*x))^2)",
		"1/((c+d*x)*(a-i*a*cot(e+f*x))^3)",
	}
	for _, integrand := range rows {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(integrand)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse: %v", errs)
			}
			var proof bool
			answer, ok := tryIntegrateImaginaryTangentReciprocal(parsed, "x", &proof)
			if !ok {
				t.Fatalf("route declined %q", integrand)
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !v.Certifies() {
				t.Fatalf("answer not certified: %s\nanswer: %s", describeVerificationState(v), answer)
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, "(101/100)*("+answer+")", "x"); v.Certifies() {
				t.Fatalf("tamper control: a 101/100 copy was certified")
			}
		})
	}
	// A real cotangent (no i) is not this route's family.
	if parsed, _ := parser.Parse("1/((c+d*x)*(a+b*cot(e+f*x)))"); parsed != nil {
		if _, ok := tryIntegrateImaginaryTangentReciprocal(parsed, "x", nil); ok {
			t.Fatalf("route answered a real cotangent")
		}
	}
}

// The carrier route used to ship the u = tan image sqrt(u^2-1)/u of sqrt(1-cot(x)^2), the negative of an
// antiderivative wherever tan(x) < 0 (its real gate abstained on the sqrt(-4) constants). The complex-AD
// veto makes it ship the sign-carried variant; the old answer stays refuted and non-equivalent.
func TestCarrierRouteSignVetoCot(t *testing.T) {
	integrand := "sqrt(1-cot(x)^2)"
	answer, err := IntegrateString(integrand, "x")
	if err != nil {
		t.Fatalf("IntegrateString: %v", err)
	}
	if v := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !v.Certifies() {
		t.Fatalf("answer not certified: %s\nanswer: %s", describeVerificationState(v), answer)
	}
	if !RubiResultEquivalent(integrand, "x", answer, "arcsin(cot(x))-arctan(cot(x)*sqrt(2)/sqrt(1-cot(x)^2))*sqrt(2)") {
		t.Fatalf("RubiResultEquivalent rejects the certified answer")
	}
	// The pre-fix answer: the same expression without the sign carrier sqrt(tan(x)^2)/tan(x).
	if !strings.HasPrefix(answer, "sqrt(tan(x)^2)/tan(x)*(") {
		t.Skipf("answer no longer has the sign-carrier shape; tamper control not applicable: %s", answer)
	}
	wrong := strings.TrimSuffix(strings.TrimPrefix(answer, "sqrt(tan(x)^2)/tan(x)*("), ")")
	if v := verifyHypergeometricAnswerByComplexAD(integrand, wrong, "x"); !v.Refuted() {
		t.Fatalf("the sign-dropped answer is not refuted: %s", describeVerificationState(v))
	}
	if RubiResultEquivalent(integrand, "x", wrong, "unused") {
		t.Fatalf("RubiResultEquivalent accepts the sign-dropped answer")
	}
}

// cdEval evaluates asinh on the principal branch with D asinh(z) = 1/sqrt(1+z^2).
func TestComplexADArcsinh(t *testing.T) {
	e, err := parseStandaloneExpr("arcsinh(x^2+1/3)")
	if err != nil {
		t.Fatal(err)
	}
	for _, x := range []complex128{0.3, -0.7, complex(0.4, 0.2), complex(-1.1, -0.6)} {
		v, err := cdEval(e, "x", map[string]complex128{"x": x})
		if err != nil {
			t.Fatalf("cdEval: %v", err)
		}
		z := x*x + complex(1.0/3, 0)
		if want := cmplx.Asinh(z); cmplx.Abs(v.v-want) > 1e-12 {
			t.Fatalf("asinh value %v, want %v", v.v, want)
		}
		const h = 1e-6
		num := (cmplx.Asinh((x+h)*(x+h)+complex(1.0/3, 0)) - cmplx.Asinh((x-h)*(x-h)+complex(1.0/3, 0))) / (2 * h)
		if cmplx.Abs(v.d-num) > 1e-6*(1+cmplx.Abs(num)) {
			t.Fatalf("asinh derivative %v, numeric %v at x=%v", v.d, num, x)
		}
	}
}

// The pole pair u = +-i of A(u)/sqrt(Q(u)) with a parametric quadratic Q (RUBI 4.3.4 / 4.4.9 tangent-chart
// images), and declines.
func TestQuadraticRadicalImaginaryPoles(t *testing.T) {
	rows := []string{
		"1/((1+x^2)*sqrt(a+b*x+c*x^2))",
		"x^5/((1+x^2)*sqrt(a+b*x+c*x^2))",
		"x/((1+x^2)*(a+b*x+c*x^2)^(3/2))",
		"(2*x+3)*sqrt(a+b*x+c*x^2)/(e*(x^2+1))",
	}
	for _, integrand := range rows {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			parsed, err := parseStandaloneExpr(integrand)
			if err != nil {
				t.Fatal(err)
			}
			answer, ok := tryIntegrateQuadraticRadicalImaginaryPoles(parsed, "x")
			if !ok {
				t.Fatalf("route declined %q", integrand)
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !v.Certifies() {
				t.Fatalf("answer not certified: %s\nanswer: %s", describeVerificationState(v), answer)
			}
			if v := verifyHypergeometricAnswerByComplexAD(integrand, "(101/100)*("+answer+")", "x"); v.Certifies() {
				t.Fatalf("tamper control: a 101/100 copy was certified")
			}
		})
	}
	for _, integrand := range []string{
		"1/((1+x^2)^2*sqrt(a+b*x+c*x^2))", // double pole pair
		"1/((2+x^2)*sqrt(a+b*x+c*x^2))",   // not the pair +-i
		"1/((1+x^2)*sqrt(a+b*x+c*x^3))",   // not a quadratic radicand
		"x/sqrt(a+b*x+c*x^2)",             // no pole pair
		"x/((1+x^2)*(a+b*x^2)^(3/2))",     // even quadratic: the u^2 pullback's family (real answers)
		"sqrt(2+2*x+x^2)/(1+x^2)",         // numeric quadratic: real-form conjugate pairs (TestBiquadraticCubicArgRealForm)
	} {
		parsed, err := parseStandaloneExpr(integrand)
		if err != nil {
			t.Fatal(err)
		}
		if _, ok := tryIntegrateQuadraticRadicalImaginaryPoles(parsed, "x"); ok {
			t.Fatalf("route answered %q, which is outside its family", integrand)
		}
	}
}

// RubiResultEquivalent decides a real integrand's answer written in complex constants (the closed form of
// the pole pair u = +-i over a parametric quadratic) by the complex-AD certificate when the symbolic and
// real-sample checks cannot; a 101/100 copy stays non-equivalent.
func TestRubiEquivalenceComplexConstantAnswer(t *testing.T) {
	integrand := "(a-c+b*x)/((1+x^2)*sqrt(a+b*x+c*x^2))"
	parsed, err := parseStandaloneExpr(integrand)
	if err != nil {
		t.Fatal(err)
	}
	answer, ok := tryIntegrateQuadraticRadicalImaginaryPoles(parsed, "x")
	if !ok {
		t.Fatalf("route declined %q", integrand)
	}
	if !RubiResultEquivalent(integrand, "x", answer, "unused") {
		t.Fatalf("RubiResultEquivalent rejects the certified complex-constant answer: %s", answer)
	}
	if RubiResultEquivalent(integrand, "x", "(101/100)*("+answer+")", "unused") {
		t.Fatalf("RubiResultEquivalent accepts a 101/100 copy")
	}
}

// The carrier route's u = tan image of cot(x)*(1+cot(x))^(3/2) is wrong (by a sign) wherever tan(x) < 0 in
// every sign variant; the complex-AD veto refutes them all and the route DECLINES (the odd-parity cot chart
// answers the integrand) instead of shipping the image or running its remaining trials.
func TestCarrierRouteDeclinesRefutedTrial(t *testing.T) {
	parsed, errs := parser.Parse("cot(x)*(1+cot(x))^(3/2)")
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse: %v", errs)
	}
	if answer, ok := tryIntegrateTrigOddCofactorSubstitution(parsed, "x"); ok {
		if v := verifyHypergeometricAnswerByComplexAD("cot(x)*(1+cot(x))^(3/2)", answer, "x"); !v.Certifies() {
			t.Fatalf("carrier route shipped an uncertified answer: %s", answer)
		}
	}
	answer, err := IntegrateString("cot(x)*(1+cot(x))^(3/2)", "x")
	if err != nil {
		t.Fatalf("IntegrateString: %v", err)
	}
	if v := verifyHypergeometricAnswerByComplexAD("cot(x)*(1+cot(x))^(3/2)", answer, "x"); !v.Certifies() {
		t.Fatalf("answer not certified: %s\nanswer: %s", describeVerificationState(v), answer)
	}
}

// The answer of the tangent carrier must be right off the real line too. With the radical carried as
// sqrt(tan(x)^2*(tan(x)^2-1))/tan(x) the derivative is right at every real x and has the wrong sign at
// 0.3+0.4i (Ferratica-zm7jq).
func TestCarrierRoutePrefersTheVariantRightOffTheRealLine(t *testing.T) {
	for _, integrand := range []string{"sqrt(1-cot(x)^2)", "sqrt(1-cot(2*x)^2)", "3*sqrt(1-cot(x)^2)", "sqrt(4-cot(x)^2)"} {
		answer, err := IntegrateString(integrand, "x")
		if err != nil {
			t.Fatalf("%s: %v", integrand, err)
		}
		if v := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !v.Certifies() {
			t.Errorf("%s: not certified off the real line: %s\nanswer: %s", integrand, describeVerificationState(v), answer)
		}
		if got := verifyRenderedAnswerNumeric(integrand, answer, "x"); got == renderedMismatch {
			t.Errorf("%s: refuted at real x: %s", integrand, answer)
		}
	}
}
