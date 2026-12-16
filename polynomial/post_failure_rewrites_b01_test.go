package polynomial

import (
	"math"
	"math/big"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/parser"
)

// omega(n,k) = exp(2*pi*i*k/n) is what root_expressions.go prints; the three evaluators read it alike.
func TestOmegaConstantInAllEvaluatorsB01(t *testing.T) {
	for _, tc := range []struct {
		text string
		want complex128
	}{
		{"omega(8,0)", 1},
		{"omega(8,4)", -1},
		{"omega(8,2)", complex(0, 1)},
		{"omega(8,6)", complex(0, -1)},
		{"omega(8,1)", cmplx.Rect(1, math.Pi/4)},
		{"omega(6,5)", cmplx.Rect(1, 5*math.Pi/3)},
		{"omega(5,7)", cmplx.Rect(1, 4*math.Pi/5)}, // 7 = 2 (mod 5)
	} {
		parsed, errs := parser.Parse(tc.text)
		if len(errs) > 0 {
			t.Fatalf("%s: %v", tc.text, errs)
		}
		cd, err := cdEval(parsed, "x", map[string]complex128{"x": 1})
		if err != nil || cmplx.Abs(cd.v-tc.want) > 1e-14 || cd.d != 0 {
			t.Errorf("cdEval %s = %v, %v; want %v", tc.text, cd, err, tc.want)
		}
		rs, ok := newRsEnv(nil, nil, "x").rsEval(parsed)
		if !ok || cmplx.Abs(rs.v-tc.want) > 1e-14 || rs.d != 0 {
			t.Errorf("rsEval %s = %v, %v; want %v", tc.text, rs, ok, tc.want)
		}
		env, ok := newRsBigEnv(map[string]complex128{})
		if !ok {
			t.Fatal("newRsBigEnv")
		}
		big256, ok := env.eval(parsed)
		if !ok {
			t.Fatalf("big eval %s declined", tc.text)
		}
		got, ok := big256.v.c128()
		if !ok || cmplx.Abs(got-tc.want) > 1e-14 {
			t.Errorf("big eval %s = %v; want %v", tc.text, got, tc.want)
		}
	}
	// Only two integer literals are the constant; anything else stays an unsupported call.
	for _, text := range []string{"omega(x,1)", "omega(8)", "omega(0,1)", "omega(1/2,1)"} {
		parsed, errs := parser.Parse(text)
		if len(errs) > 0 {
			t.Fatalf("%s: %v", text, errs)
		}
		if _, err := cdEval(parsed, "x", map[string]complex128{"x": 1}); err == nil {
			t.Errorf("cdEval %s evaluated", text)
		}
		if _, ok := newRsEnv(nil, nil, "x").rsEval(parsed); ok {
			t.Errorf("rsEval %s evaluated", text)
		}
	}
}

// Principal acosh: the derivative is 1/(sqrt(z-1)*sqrt(z+1)), which is not 1/sqrt(z^2-1) in the left half
// plane, and a finite difference of the value has to agree with it there too.
func TestAcoshDerivativeMatchesFiniteDifferenceB01(t *testing.T) {
	parsed, errs := parser.Parse("acosh(x^2-1/2)")
	if len(errs) > 0 {
		t.Fatal(errs)
	}
	for _, x := range []complex128{complex(1.3, 0.2), complex(-1.3, 0.2), complex(0.4, -0.7), complex(-0.2, 1.1)} {
		const h = 1e-6
		at := func(z complex128) complex128 {
			u, err := cdEval(parsed, "x", map[string]complex128{"x": z})
			if err != nil {
				t.Fatalf("cdEval at %v: %v", z, err)
			}
			return u.v
		}
		fd := (at(x+h) - at(x-h)) / (2 * h)
		cd, err := cdEval(parsed, "x", map[string]complex128{"x": x})
		if err != nil {
			t.Fatal(err)
		}
		if cmplx.Abs(cd.d-fd) > 1e-6*(1+cmplx.Abs(fd)) {
			t.Errorf("cdEval D at %v = %v, finite difference %v", x, cd.d, fd)
		}
		env := newRsEnv(nil, nil, "x")
		env.syms["x"] = rsDual{x, 1}
		rs, ok := env.rsEval(parsed)
		if !ok || cmplx.Abs(rs.d-fd) > 1e-6*(1+cmplx.Abs(fd)) {
			t.Errorf("rsEval D at %v = %v (%v), finite difference %v", x, rs.d, ok, fd)
		}
	}
}

// A tiny CONSTANT is a value, not "at zero": its derivative term is identically 0. An x-dependent zero
// is still rejected, which is what the guards are for.
func TestTinyConstantsAreEvaluatedB01(t *testing.T) {
	for _, text := range []string{"sqrt(1/10^40)*x", "(1/10^40)^(1/5)*x", "x/(1/10^40)", "log(1/10^40)*x"} {
		parsed, errs := parser.Parse(text)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		if _, err := cdEval(parsed, "x", map[string]complex128{"x": 1, cdTinyConstantsKey: 0}); err != nil {
			t.Errorf("cdEval %s: %v", text, err)
		}
		env := newRsEnv(nil, nil, "x")
		env.syms["x"] = rsDual{1, 1}
		if _, ok := env.rsEval(parsed); !ok {
			t.Errorf("rsEval %s declined", text)
		}
	}
	parsed, errs := parser.Parse("sqrt(x-1)")
	if len(errs) > 0 {
		t.Fatal(errs)
	}
	if _, err := cdEval(parsed, "x", map[string]complex128{"x": 1, cdTinyConstantsKey: 0}); err == nil {
		t.Error("cdEval sqrt(x-1) at x = 1 evaluated")
	}
	env := newRsEnv(nil, nil, "x")
	env.syms["x"] = rsDual{1, 1}
	if _, ok := env.rsEval(parsed); ok {
		t.Error("rsEval sqrt(x-1) at x = 1 evaluated")
	}
}

func TestCutDistanceAtZeroB01(t *testing.T) {
	if d := rsCutDistance(rsCutNegReal, 0); d != 0 {
		t.Errorf("0 is the branch point of sqrt and log: distance %v", d)
	}
	for _, kind := range []rsCutKind{rsCutImagAxis, rsCutOutsideRe} {
		if d := rsCutDistance(kind, 0); d != 1 {
			t.Errorf("0 is on no cut of arctan, arcsin, atanh: kind %v distance %v", kind, d)
		}
	}
}

// log(f) -> log|f| keeps a derivative, not the identity exp(log(f)) = f. Since
// Ferratica-vxfvl the swap is made only for a log that is an additive term of the candidate with a
// variable-free coefficient (wrapAdditiveLogTermsInAbs); x*log(x)^2 is no longer rewritten, because there
// log(f) and log|f| differ by i*pi in the value of the product, not only by a constant of integration.
func TestWrapLogArgsKeepsExponentsB01(t *testing.T) {
	for _, tc := range []struct{ in, want string }{
		{"log(x)", "abs"},
		{"2*log(x)", "abs"},
		{"x*log(x)^2", ""},
		{"e^log(cos(x))", ""},
		{"exp(log(x))", ""},
		{"x^log(x)", ""},
	} {
		parsed, errs := parser.Parse(tc.in)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		out := formatExpr(wrapAdditiveLogTermsInAbs(parsed, "x", nil))
		if tc.want == "abs" != strings.Contains(out, "abs(") {
			t.Errorf("wrapAdditiveLogTermsInAbs(%s) = %s", tc.in, out)
		}
	}
	if v := verifyAntiderivativeNumericVerdict("(1/e^log(cos(x))+e^log(cos(x)))*tan(x)", "sec(x)-cos(x)", "x", nil); v != numericDerivativePass {
		t.Errorf("sec(x)-cos(x): verdict %v", v)
	}
	if v := verifyAntiderivativeNumericVerdict("(1/e^log(cos(x))+e^log(cos(x)))*tan(x)", "sec(x)+cos(x)", "x", nil); v == numericDerivativePass {
		t.Error("sec(x)+cos(x) passed")
	}
}

// D(sinh(x)) used to print 0: the builder's hyperbolic generators are placeholders until the
// integrator's exp rewrite. Every printed derivative is compared with complex AD of the expression.
func TestDifferentiateStringHyperbolicB01(t *testing.T) {
	for _, text := range []string{
		"sinh(x)", "cosh(x)", "tanh(x)", "coth(x)", "sech(x)", "csch(x)", "sinh(2*x+1)", "x*sinh(x)", "sinh(x)^2",
		"sinh(x)/x", "arcsin(sinh(x))", "arctan(tanh(x))", "arccos(sinh(x))", "asinh(sinh(x))", "acosh(cosh(x))",
		"log(cosh(x))", "log(sinh(x)+2)", "exp(sinh(x))", "sqrt(sinh(x))", "sin(sinh(x))", "cos(tanh(x))",
		"(1+sinh(x))^(1/2)", "arcsin(sech(x))", "arctan(coth(x))",
	} {
		derivative, err := DifferentiateString(text, "x")
		if err != nil {
			t.Errorf("D(%s): %v", text, err)
			continue
		}
		original, errs := parser.Parse(text)
		printed, errs2 := parser.Parse(derivative)
		if len(errs) > 0 || len(errs2) > 0 {
			t.Fatalf("D(%s) = %s: %v %v", text, derivative, errs, errs2)
		}
		for _, x := range []complex128{complex(0.3, 0.1), complex(0.7, -0.2), complex(-0.4, 0.3)} {
			env := map[string]complex128{"x": x}
			want, err := cdEval(original, "x", env)
			if err != nil {
				t.Fatalf("%s at %v: %v", text, x, err)
			}
			got, err := cdEval(printed, "x", env)
			if err != nil {
				t.Fatalf("D(%s) = %s at %v: %v", text, derivative, x, err)
			}
			if cmplx.Abs(got.v-want.d) > 1e-10 {
				t.Errorf("D(%s) = %s at %v: %v, complex AD %v", text, derivative, x, got.v, want.d)
			}
		}
	}
}

func TestMinimalPolynomialOfPowerB01(t *testing.T) {
	c := func(n int64) *RationalFunc { return NewRationalConst(big.NewRat(n, 1)) }
	for _, tc := range []struct {
		name  string
		monic []*RationalFunc
		n     int
		want  []*RationalFunc
	}{
		{"x+2 n=3", []*RationalFunc{c(2), c(1)}, 3, []*RationalFunc{c(8), c(1)}},
		{"1+x+x^2 n=3", []*RationalFunc{c(1), c(1), c(1)}, 3, []*RationalFunc{c(-1), c(1)}},
		{"1+x^2 n=4", []*RationalFunc{c(1), c(0), c(1)}, 4, []*RationalFunc{c(-1), c(1)}},
		{"1+x^2 n=2", []*RationalFunc{c(1), c(0), c(1)}, 2, []*RationalFunc{c(1), c(1)}},
		{"x-1 and x+2 n=2", []*RationalFunc{c(-2), c(1), c(1)}, 2, []*RationalFunc{c(4), c(-5), c(1)}},
	} {
		got, ok := minimalPolynomialOfPower(tc.monic, tc.n)
		if !ok || len(got) != len(tc.want) {
			t.Errorf("%s: %v, ok=%v", tc.name, got, ok)
			continue
		}
		for i := range got {
			if !got[i].Sub(tc.want[i]).IsZero() {
				t.Errorf("%s: coefficient %d is %s, want %s", tc.name, i, got[i], tc.want[i])
			}
		}
	}
}

// Every piece of the normal form is checked by its sum against the integrand; a zero conjugate norm
// (dependent radicals, zero divisors) and a single-monomial integrand are declines.
func TestRadicalNormalFormTermsB01(t *testing.T) {
	for _, tc := range []struct {
		text  string
		terms int
	}{
		{"1/(sqrt(1-x)+sqrt(1+x))^2", 2},
		{"1/(sqrt(1-x)-sqrt(1+x))^2", 2},
		{"(cos(2*x)-sqrt(sin(2*x)))/sqrt(cos(x)^3*sin(x))", 2},
		{"(-2*sin(2*x)+sqrt(cos(x)*sin(x)^3))/(-sqrt(cos(x)^3*sin(x))+sqrt(tan(x)))", 4},
	} {
		parsed, errs := parser.Parse(tc.text)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		terms, ok := radicalNormalFormTerms(parsed, "x", nil)
		if !ok || len(terms) != tc.terms {
			t.Errorf("%s: %d terms, ok=%v; want %d", tc.text, len(terms), ok, tc.terms)
			continue
		}
		for _, x := range []complex128{complex(0.3, 0.1), complex(0.2, -0.3), complex(0.6, 0.2)} {
			env := map[string]complex128{"x": x}
			want, err := cdEval(parsed, "x", env)
			if err != nil {
				t.Fatalf("%s: %v", tc.text, err)
			}
			var sum complex128
			for _, term := range terms {
				v, err := cdEval(term, "x", env)
				if err != nil {
					t.Fatalf("%s piece %s: %v", tc.text, formatExpr(term), err)
				}
				sum += v.v
			}
			if cmplx.Abs(sum-want.v) > 1e-10*(1+cmplx.Abs(want.v)) {
				t.Errorf("%s at %v: sum of pieces %v, integrand %v", tc.text, x, sum, want.v)
			}
		}
	}
	for _, text := range []string{"1/(sqrt(x^2)-x)", "sqrt(1-x)*sqrt(1+x)/x^2", "1/sqrt(1-x^2)", "x+1"} {
		parsed, errs := parser.Parse(text)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		if terms, ok := radicalNormalFormTerms(parsed, "x", nil); ok {
			t.Errorf("%s: expected a decline, got %d terms", text, len(terms))
		}
	}
}

func TestDoubleAngleNormalFormB01(t *testing.T) {
	for _, tc := range []struct {
		text    string
		changed bool
	}{
		{"sinh(2*x)", false}, // no single angle: the integrand has one argument already
		{"sinh(x)*sinh(2*x)", true},
		{"cosh(x)*cosh(x*2)", true},
		{"sin(x)+cos(2*x)", true},
		{"sin(x)*sinh(3*x)", false},
		{"sin(a)*sin(2*a)", false}, // no variable in the doubled argument
	} {
		parsed, errs := parser.Parse(tc.text)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		out, changed := doubleAngleNormalForm(parsed, "x")
		if changed != tc.changed {
			t.Errorf("%s: changed=%v -> %s", tc.text, changed, formatExpr(out))
			continue
		}
		for _, x := range []complex128{complex(0.3, 0.1), complex(-0.7, 0.4)} {
			env := map[string]complex128{"x": x, "a": 1.3}
			a, err1 := cdEval(parsed, "x", env)
			b, err2 := cdEval(out, "x", env)
			if err1 != nil || err2 != nil || cmplx.Abs(a.v-b.v) > 1e-12 {
				t.Errorf("%s at %v: %v vs %v (%v, %v)", tc.text, x, a.v, b.v, err1, err2)
			}
		}
	}
}

// An expanded radicand offers its linear factors as pullback coordinates, as the factored one does.
func TestRadicandLinearCoordinatesB01(t *testing.T) {
	parsed, errs := parser.Parse("(2-a)*a*x+(-1-2*a+a^2)*x^2+x^3")
	if len(errs) > 0 {
		t.Fatal(errs)
	}
	b := NewFieldBuilderWithParams("x", []string{"a"})
	g, err := b.BuildNormalized(parsed)
	if err != nil {
		t.Fatal(err)
	}
	seen := map[string]bool{}
	for _, c := range radicandLinearCoordinates(g, "x") {
		seen[strings.ReplaceAll(c.String(), " ", "")] = true
	}
	for _, want := range []string{"x", "x-1"} {
		if !seen[want] {
			t.Errorf("missing coordinate %s in %v", want, seen)
		}
	}
	if len(seen) != 3 {
		t.Errorf("want the three linear factors, got %v", seen)
	}
}

// The chain rule keeps the raw radical: sech(x) for D(arcsin(tanh(x))) is wrong where Re cosh(x) < 0.
func TestInverseFunctionChainRuleKeepsRadicalB01(t *testing.T) {
	parsed, errs := parser.Parse("arcsin(tanh(x))")
	if len(errs) > 0 {
		t.Fatal(errs)
	}
	derivative, ok := inverseFunctionChainRule(parsed, "x")
	if !ok || !strings.Contains(derivative, "sqrt(") {
		t.Fatalf("D = %q, ok=%v", derivative, ok)
	}
	printed, errs := parser.Parse(derivative)
	if len(errs) > 0 {
		t.Fatal(errs)
	}
	// x = 0.3 + 2i has Re cosh(x) < 0, so sqrt(sech(x)^2) = -sech(x) there.
	for _, x := range []complex128{complex(0.3, 0.1), complex(0.3, 2)} {
		env := map[string]complex128{"x": x}
		want, err1 := cdEval(parsed, "x", env)
		got, err2 := cdEval(printed, "x", env)
		if err1 != nil || err2 != nil || cmplx.Abs(got.v-want.d) > 1e-10 {
			t.Errorf("at %v: D = %v, complex AD %v (%v, %v)", x, got.v, want.d, err1, err2)
		}
	}
}

func TestInverseFunctionByPartsCofactorsB01(t *testing.T) {
	for _, tc := range []struct {
		v     string
		count int
	}{
		{"(2*exp(6*x) + 6*exp(4*x) - 6*exp(2*x) - 2) / (3*exp(6*x) + 9*exp(4*x) + 9*exp(2*x) + 3)", 2},
		{"exp(x)", 1},            // an odd multiple is not rational in tanh(x)
		{"exp(2*x)+exp(4*y)", 1}, // two arguments
		{"sin(x)", 1},            // not an exponential
		{"exp(2*x)+sin(x)", 1},   // something else depends on x
	} {
		got := inverseFunctionByPartsCofactors(tc.v, "x")
		if len(got) != tc.count {
			t.Errorf("%s: %v", tc.v, got)
		}
	}
	got := inverseFunctionByPartsCofactors("(2*exp(6*x) + 6*exp(4*x) - 6*exp(2*x) - 2) / (3*exp(6*x) + 9*exp(4*x) + 9*exp(2*x) + 3)", "x")
	if len(got) == 2 && strings.Contains(got[1], "exp(") {
		t.Errorf("exp left in %s", got[1])
	}
}

// The degree prefilter of the root-reuse search may rule out only what cannot hold; an absent variable has
// degree 0, not the -1 that polyMVDegreeInVar returns for it.
func TestRootReuseDegreesAllowB01(t *testing.T) {
	v := func(name string) *RationalFunc { return NewRationalFunc(NewPolyVar(name), polyOne) }
	a, x := v("a"), v("x")
	for _, tc := range []struct {
		name        string
		r, s        *RationalFunc
		m           int
		power, root bool
	}{
		{"r = s^2", a.Mul(a), a, 2, true, false},
		{"r^2 = s", a, a.Mul(a), 2, false, true},
		{"r = s^(-2)", rationalOne.Div(a.Mul(a)), a, 2, true, false},
		{"r = s^3 with a denominator", a.Mul(a).Mul(a).Div(x.Mul(x).Mul(x)), a.Div(x), 3, true, false},
		{"same degree, m = 1", a.Add(rationalOne), a, 1, true, true},
		{"no relation", a.Add(rationalOne), a, 2, false, false},
		{"quartic against its own 24th power candidate", x.Mul(x).Add(a), x.Mul(x).Add(a), 24, false, false},
		{"a second variable breaks it", a.Mul(a).Mul(x), a, 2, false, false},
	} {
		power, root := rootReuseDegreesAllow(tc.r.Simplify(), tc.s.Simplify(), tc.m)
		if power != tc.power || root != tc.root {
			t.Errorf("%s: power=%v root=%v, want %v %v", tc.name, power, root, tc.power, tc.root)
		}
	}
}

// The prescreen of the monomial test declines only a clear disagreement, and says nothing when a
// sample cannot be evaluated.
func TestDerivativeDividesNotConstantPrescreenB01(t *testing.T) {
	for _, tc := range []struct {
		text string
		want bool
	}{
		{"x", true},
		{"sin(x)", true},
		{"a*x", true},
		{"3", false},
		{"a", false},
		{"x*(2*x)/(x^2)", false},      // x*D(x^2)/x^2 = 2
		{"1/x^0", false},              // a constant written with the variable
		{"unknownfunction(x)", false}, // not evaluated: no verdict
		{"1e-20*x/x", false},          // a tiny constant stays a constant
		{"(1/10^20)*x", true},         // scale invariance: 1e-20*x is not constant
	} {
		parsed, errs := parser.Parse(tc.text)
		if len(errs) > 0 {
			continue
		}
		if got := ddClearlyNotConstant(parsed, "x"); got != tc.want {
			t.Errorf("ddClearlyNotConstant(%s) = %v, want %v", tc.text, got, tc.want)
		}
	}
}

// By parts must not trade the integrand for one with a new logarithm or inverse function.
func TestByPartsCofactorIsSimplerB01(t *testing.T) {
	for _, tc := range []struct {
		v    string
		want bool
	}{
		{"x", true},
		{"exp(x)", true},
		{"tanh(x) - tanh(x)^3/3", true},
		{"(2*x + 1)/(x^2 + 1)", true},
		{"log(x)", false},
		{"x*log(x) - x", false},
		{"arctan(x)", false},
		{"Σ_{z: z^2 + 1 = 0} z*log(x + z)", false},
		{"a*log(b)*x", true}, // a logarithm of a constant adds nothing
	} {
		if got := byPartsCofactorIsSimpler(tc.v, "x"); got != tc.want {
			t.Errorf("byPartsCofactorIsSimpler(%s) = %v, want %v", tc.v, got, tc.want)
		}
	}
}

// acosh(u) is log(u + sqrt(u-1)*sqrt(u+1)) on all of C. The builder's log(u + sqrt(u^2-1)) agrees only for
// Re u > 0, so the answer has to come back in the two radicals, and it must differentiate to the integrand
// in the left half plane too (the refuter's witness was x = -6.3 + 0.1*i).
func TestAcoshAnswersAreCorrectOnTheWholePlaneB01(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		params    []string
	}{
		{"acosh(x)", nil},
		{"x*acosh(x)", nil},
		{"x*acosh(a*x)", []string{"a"}},
		{"(a+b*acosh(c*x))/x^5", []string{"a", "b", "c"}},
		{"(d+e*x)^3*acosh(c*x)", []string{"c", "d", "e"}},
		{"(a+b*acosh(1+d*x^2))^2", []string{"a", "b", "d"}},
	} {
		answer, err := IntegrateStringWithParams(tc.integrand, "x", tc.params)
		if err != nil {
			t.Errorf("%s: %v", tc.integrand, err)
			continue
		}
		if IsNoElementaryAnswerOutput(answer) {
			t.Errorf("%s: no answer: %s", tc.integrand, answer)
			continue
		}
		if verdict := verifyRenderedAnswerNumeric(tc.integrand, answer, "x"); verdict == renderedMismatch {
			t.Errorf("%s: wrong somewhere on the plane: %s", tc.integrand, answer)
		}
		if !RubiResultEquivalent(tc.integrand, "x", answer, "") {
			t.Errorf("%s: not certified: %s", tc.integrand, answer)
		}
		if RubiResultEquivalent(tc.integrand, "x", "(11/10)*("+answer+")", "") {
			t.Errorf("%s: the 11/10 copy compared equal", tc.integrand)
		}
	}
}

func TestAcoshAsPrincipalLogForTransportB01(t *testing.T) {
	for _, tc := range []struct{ in, want string }{
		{"x*sin(x)", "x*sin(x)"}, // nothing to do: the same string
		{"acosh(2)*x", "acosh(2)*x"},
	} {
		if got := acoshAsPrincipalLogForTransport(tc.in, "x"); got != tc.want {
			t.Errorf("%s: %s", tc.in, got)
		}
	}
	out := acoshAsPrincipalLogForTransport("x*acosh(a*x)", "x")
	if strings.Contains(out, "acosh") || !strings.Contains(out, "sqrt(") {
		t.Errorf("x*acosh(a*x): %s", out)
	}
	// The rewrite is an identity of values, also where sqrt(u^2-1) would be the wrong branch.
	a, errs := parser.Parse("acosh(x)")
	b, errs2 := parser.Parse(acoshAsPrincipalLogForTransport("acosh(x)", "x"))
	if len(errs) > 0 || len(errs2) > 0 {
		t.Fatal(errs, errs2)
	}
	for _, x := range []complex128{complex(2, 0.1), complex(-6.3, 0.1), complex(-0.4, -0.7), complex(0.3, 1.2)} {
		env := map[string]complex128{"x": x}
		u, err1 := cdEval(a, "x", env)
		v, err2 := cdEval(b, "x", env)
		if err1 != nil || err2 != nil || cmplx.Abs(u.v-v.v) > 1e-12 || cmplx.Abs(u.d-v.d) > 1e-10 {
			t.Errorf("at %v: %v vs %v (%v, %v)", x, u, v, err1, err2)
		}
	}
}

// A summand with an inverse function is not split: its own routes have declined it already.
func TestAdditiveSplitDeclinesInverseFunctionSummandsB01(t *testing.T) {
	if _, ok := additiveSplitAnswer("(a+b*asec(c*x))/sqrt(d+e*x^2)", "x", []string{"a", "b", "c", "d", "e"}, nil); ok {
		t.Error("split a summand with an inverse function")
	}
	if _, ok := additiveSplitAnswer("x+x^2", "x", nil, nil); !ok {
		t.Error("declined a plain sum")
	}
}

// The binomial split answers only where it reaches the two-binomial family: a root of index >= 3 and a
// denominator dividing x^n - c. These decline before any inner integration, so they return at once.
func TestBinomialCofactorSplitDeclinesOutsideTheFamilyB01(t *testing.T) {
	for _, text := range []string{
		"(x^2+1)^(1/3)/(x^2+x+2)",    // M of degree 2 in u = x^2
		"x/((x+2)*sqrt(1+x^4))",      // a square root stays with the exact core
		"1/((x-1)*sqrt(x^6+1))",      // likewise
		"(1-x^3)^(1/3)/(8+x^3)",      // already in the family: one class, nothing to split
		"(x^3+x^2+1)^(1/3)/(2+x)",    // the radicand is not a binomial
		"(1-x^3)^(1/3)*sin(x)/(2+x)", // a transcendental factor
	} {
		if _, _, ok := binomialCofactorSplitAnswer(text, "x", nil, nil); ok {
			t.Errorf("%s: expected a decline", text)
		}
	}
}
