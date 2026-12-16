package polynomial

// RUBI batch 25 (5.3 arctan, 5.4 arccot): the fixes of that batch, each with variations outside the corpus.
//
//   - buildConstantString joined constant factors without parentheses (a*(c+1) -> a*c + 1);
//   - arctan/arccot as symbols of the log-polylog reduction (inverse_hyperbolic_log_polylog.go);
//   - arctan/arccot by parts with a non-integer power (integrate_inverse_circular_by_parts.go);
//   - exp(k*arctan(u)) as a binomial power product (integrate_bppf_power_product.go), with 2F1 and
//     Appell F1 of complex parameters in the complex-AD evaluator;
//   - arctan/arccot of a rational function of exp(w) (inverse_hyperbolic_exp_polylog.go);
//   - inverse trigonometric builders whose argument holds a hyperbolic call (builder_inverse_trig.go);
//   - a binomial base written as a product of sums (integrate_binomial_hypergeometric.go);
//   - re-sampling a verifier parameter set on which the integrand is undefined (complex_ad_verifier.go);
//   - sfbpEngine.tidy reduces powers of the imaginary unit (integrate_special_function_by_parts.go);
//   - the hyperbolic radical collapse before the core (integrate_hyperbolic_radical_collapse.go);
//   - even powers of circular/hyperbolic calls through the double argument (integrate_exp_polylog.go);
//   - asinh/acosh theta images with hyperbolic sums (integrate_inverse_hyperbolic_substitution.go), the
//     d+e*x^2 split retry (integrate_inverse_trig_substitution.go), exact square roots and biquadratic
//     factors in the exp-polylog field (exp_polylog_field.go, exp_polylog_rat.go).

import (
	"math"
	"math/big"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
)

// The constant factor of x/(a*(c+1)) is 1/(a*(c+1)), not 1/(a*c+1).
func TestB25ConstantFactorKeepsParenthesesOfSums(t *testing.T) {
	cases := []struct{ integrand, want string }{
		{"x/(a*(c+1))", "1/(a*(c+1))"},
		{"x*(c+1)*(d-2)", "(c+1)*(d-2)"},
		{"x^2/((c-d)*(a+b)*a)", "1/((c-d)*(a+b)*a)"},
		{"-x*(c+1)/(b*(d+1))", "-(c+1)/(b*(d+1))"},
	}
	params := map[string]bool{"a": true, "b": true, "c": true, "d": true}
	env := map[string]complex128{"a": 1.7, "b": -0.6, "c": 2.3, "d": 0.4}
	for _, c := range cases {
		constStr, _, ok := extractConstantFactor(bppfTestParse(t, c.integrand), "x", params)
		if !ok {
			t.Fatalf("%s: no constant factor", c.integrand)
		}
		got := bppfTestValue(t, bppfTestParse(t, constStr), 0.5, env).v
		want := bppfTestValue(t, bppfTestParse(t, c.want), 0.5, env).v
		if cmplx.Abs(got-want) > 1e-12*(1+cmplx.Abs(want)) {
			t.Errorf("%s: constant %s = %v, want %s = %v", c.integrand, constStr, got, c.want, want)
		}
	}
}

// The identities the routes rely on, at real points and at complex points off the cuts.
func TestB25CircularValueIdentities(t *testing.T) {
	identities := [][2]string{
		{"exp(n*arctan(a*x))", "(1-i*a*x)^(i*n/2)*(1+i*a*x)^(-i*n/2)"},
		{"exp(n*arctan(c+a*x))", "(1-i*(c+a*x))^(i*n/2)*(1+i*(c+a*x))^(-i*n/2)"},
	}
	env := map[string]complex128{"n": 0.7, "a": 1.3, "c": -0.4}
	points := []complex128{0.3 + 0.2i, -0.4 + 0.1i, 0.5, -0.5, 3, -3, 0.2 - 0.3i}
	for _, id := range identities {
		l, r := bppfTestParse(t, id[0]), bppfTestParse(t, id[1])
		for _, x := range points {
			lv, rv := bppfTestValue(t, l, x, env).v, bppfTestValue(t, r, x, env).v
			if cmplx.Abs(lv-rv) > 1e-10*(1+cmplx.Abs(lv)) {
				t.Errorf("%s = %s fails at %v: %v vs %v", id[0], id[1], x, lv, rv)
			}
		}
	}
	// arccot u = arctan(1/u) on the real axis (the convention of the evaluator).
	l, r := bppfTestParse(t, "exp(n*arccot(a*x))"), bppfTestParse(t, "(1-i/(a*x))^(i*n/2)*(1+i/(a*x))^(-i*n/2)")
	for _, x := range []complex128{0.5, -0.5, 3, -3} {
		lv, rv := bppfTestValue(t, l, x, env).v, bppfTestValue(t, r, x, env).v
		if cmplx.Abs(lv-rv) > 1e-10*(1+cmplx.Abs(lv)) {
			t.Errorf("exp(n*arccot(a*x)) fails at %v: %v vs %v", x, lv, rv)
		}
	}
}

// 2F1 and Appell F1 with complex parameters: the Euler-type primitives against quadrature.
func TestB25ComplexParameterHypergeometricAgainstQuadrature(t *testing.T) {
	cases := []struct{ integrand, primitive string }{
		{"x^(1/3-1)*(1-2/5*x)^(i/2)", "x^(1/3)/(1/3)*Hypergeometric2F1(1/3,-i/2,4/3,2/5*x)"},
		{"x^(1/3-1)*(1-2/5*x)^(i/4)*(1+3/7*x)^(-i/3)", "x^(1/3)/(1/3)*AppellF1(1/3,-i/4,i/3,4/3,2/5*x,-3/7*x)"},
		{"x^(2-1)*(1-i*x/2)^(1/2+i)*(1+i*x/2)^(1/2-i)", "x^2/2*AppellF1(2,-1/2-i,-1/2+i,3,i*x/2,-i*x/2)"},
	}
	for _, c := range cases {
		f, g := bppfTestParse(t, c.integrand), bppfTestParse(t, c.primitive)
		lo, hi := 0.2, 0.7
		want := bppfTestQuadrature(t, f, lo, hi, nil)
		got := bppfTestValue(t, g, complex(hi, 0), nil).v - bppfTestValue(t, g, complex(lo, 0), nil).v
		if cmplx.Abs(got-want) > 1e-9*(1+cmplx.Abs(want)) {
			t.Errorf("%s: primitive difference %v, quadrature %v", c.primitive, got, want)
		}
	}
	// The complex-beta Appell evaluator agrees with its series inside the series' disc.
	for _, X := range []complex128{0.3 + 0.1i, -0.4, 0.2 - 0.35i} {
		al, be, bp := complex(0.6, 0.2), complex(-0.3, 0.5), complex(0.4, -0.7)
		s, ok1 := appellF1G1SeriesC(al, be, bp, X, -X/2)
		v, ok2 := cmplxAppellF1Gamma1C(al, be, bp, X, -X/2)
		if !ok1 || !ok2 || cmplx.Abs(s-v) > 1e-12*(1+cmplx.Abs(s)) {
			t.Errorf("F1 at %v: series %v (%v), evaluator %v (%v)", X, s, ok1, v, ok2)
		}
	}
}

// The builder computes D arctan(u) from u; a hyperbolic call in u is built from its exp definition.
func TestB25InverseTrigOfHyperbolicIsNotConstant(t *testing.T) {
	for _, expr := range []string{"arccot(sinh(x))", "arctan(sinh(x))", "arctan(tanh(x))", "arccot(cosh(2*x))"} {
		b := NewFieldBuilder("x")
		if _, err := b.BuildNormalized(bppfTestParse(t, expr)); err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		found := false
		for _, ext := range b.Field.Extensions {
			if ext.Type == ExtensionArctan || ext.Type == ExtensionArccot {
				found = true
				if ext.Deriv == nil || ext.Deriv.IsZero() {
					t.Errorf("%s: extension %s has derivative 0", expr, ext.Var)
				}
			}
		}
		if !found {
			t.Errorf("%s: no arctan/arccot extension", expr)
		}
	}
}

// End to end: each answer is certified against the integrand by complex AD (bppfTestEndToEnd).
func TestB25InverseCircularEndToEnd(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
		want      string
	}{
		// The constant-factor fix (5.3.4 lines 281-394).
		{"x^2*arctan(a*x)^2/(c+a^2*c*x^2)", []string{"a", "c"}, "polylog(2"},
		{"arctan(a*x)^3/(x^4*(c+a^2*c*x^2))", []string{"a", "c"}, "polylog(3"},
		// arctan/arccot as log-polylog symbols (5.3.4 lines 137-146, 1150-1171).
		{"(a+b*arctan(c*x))/(x*(d+e*x))", []string{"a", "b", "c", "d", "e"}, "polylog(2"},
		{"(a+b*arctan(c*x))^2/(x^2*(d+e*x))", []string{"a", "b", "c", "d", "e"}, "polylog(3"},
		{"x*(a+b*arctan(c*x))/(d+e*x^2)", []string{"a", "b", "c", "d", "e"}, "polylog(2"},
		{"x*arctan(a+b*x)/(d+c*x)", []string{"a", "b", "c", "d"}, "polylog(2"},
		{"(a+b*arccot(c*x))/(x*(d+e*x))", []string{"a", "b", "c", "d", "e"}, "polylog(2"},
		{"arccot(2*x)/(x*(3+x))", nil, "polylog(2"},
		// arctan of a quadratic argument (letters at the roots of 1 + (a+b*x^2)^2), and its sqrt(x) image
		// (5.3.3 lines 57-58, 5.4 lines 110-111).
		{"2*x*arctan(a+b*x^2)/(c+d*x)", []string{"a", "b", "c", "d"}, "polylog(2"},
		{"arctan(a+b*x)/(c+d*sqrt(x))", []string{"a", "b", "c", "d"}, "polylog(2"},
		{"arccot(a+b*x)/(c+d*sqrt(x))", []string{"a", "b", "c", "d"}, "polylog(2"},
		// By parts with a non-integer power (5.3.4 lines 247-249, 5.3.3 line 40).
		{"x^m*(c+a^2*c*x^2)^2*arctan(a*x)", []string{"a", "c", "m"}, "Hypergeometric2F1"},
		{"x^m*arccot(a*x)", []string{"a", "m"}, "Hypergeometric2F1"},
		{"(e+f*x)^m*(a+b*arctan(c+d*x))", []string{"a", "b", "c", "d", "e", "f", "m"}, "Hypergeometric2F1"},
		{"x^m*(d+e*x^2)^2*(a+b*arctan(c*x))", []string{"a", "b", "c", "d", "e", "m"}, "Hypergeometric2F1"},
		// The same route over asinh/acosh, the remainders through the Appell F1 fallback (7.1 lines 184-186).
		{"x^m*asinh(a*x)", []string{"a", "m"}, "AppellF1"},
		{"x^m*(d+c^2*d*x^2)^2*(a+b*asinh(c*x))", []string{"a", "b", "c", "d", "m"}, "AppellF1"},
		{"x^m*(d-c^2*d*x^2)*(a+b*acosh(c*x))", []string{"a", "b", "c", "d", "m"}, ""},
		// The integral basis at infinity read a parametric discriminant order without panicking (7.3.4 lines 1302-1305).
		{"e^(1/2*atanh(a*x))*x/(c-a^2*c*x^2)^(9/8)", []string{"a", "c"}, "AppellF1"},
		// A monomial argument c*x^n, n symbolic (7.1.2 line 308).
		{"x*asinh(a*x^n)", []string{"a", "n"}, "Hypergeometric2F1"},
		// Symbolic powers of a scaled or shifted variable through a locally constant unit (7.1.2 line 113, 7.2.2 line 228).
		{"(c*e+d*e*x)^m*(a+b*asinh(c+d*x))", []string{"a", "b", "c", "d", "e", "m"}, "AppellF1"},
		{"(d*x)^m*(a+b*acosh(c*x))", []string{"a", "b", "c", "d", "m"}, "AppellF1"},
		{"(f*x)^m*(d-c^2*d*x^2)^2*(a+b*acosh(c*x))", []string{"a", "b", "c", "d", "f", "m"}, "AppellF1"},
		// asinh/acosh by the theta substitution with a sum of hyperbolic calls in the image (7.1.2, 7.2.2), and a
		// denominator d+e*x^2 split through r^2 = -d/e with the biquadratic factored in exp(t) (7.2 lines 488-512).
		{"asinh(c*x)/(d+e*x)", []string{"c", "d", "e"}, "polylog(2"},
		{"(a+b*acosh(c*x))^2/(d+e*x)", []string{"a", "b", "c", "d", "e"}, "polylog(3"},
		{"asinh(2+3*x)^2/x", nil, "polylog(3"},
		{"(a+b*acosh(c*x))/(d+e*x^2)", []string{"a", "b", "c", "d", "e"}, "polylog(2"},
		{"x^2*(a+b*asinh(c*x))/(d+e*x^2)", []string{"a", "b", "c", "d", "e"}, "polylog(2"},
		// The split kept as factors through the substitution: extra and repeated factors (7.2 lines 493-512).
		{"(a+b*acosh(c*x))/(x*(d+e*x^2))", []string{"a", "b", "c", "d", "e"}, "polylog(2"},
		{"x^3*(a+b*acosh(c*x))/(d+e*x^2)^2", []string{"a", "b", "c", "d", "e"}, "polylog(2"},
		{"(a+b*asinh(c*x))/(d+e*x^2)^2", []string{"a", "b", "c", "d", "e"}, "polylog(2"},
		// exp(k*arctan(u)) as a binomial power product (5.3.5).
		{"e^(n*arctan(a*x))*(c+a^2*c*x^2)^p", []string{"a", "c", "n", "p"}, "AppellF1"},
		{"e^(n*arctan(a+b*x))/x", []string{"a", "b", "n"}, "AppellF1"},
		{"e^arctan(a*x)", []string{"a"}, "F1("}, // 2F1 by the batch 24 exp chart, or F1
		{"e^(n*arccot(a*x))*x^2", []string{"a", "n"}, "F1("},
		{"e^(3*arctan(2*x))*x^(1/3)", nil, "AppellF1"},
		// arctan/arccot of a rational function of exp(w) (5.3.5, 5.4).
		{"x*arctan(c+d*tan(a+b*x))", []string{"a", "b", "c", "d"}, "polylog(3"},
		{"x^2*arccot(c+d*tanh(a+b*x))", []string{"a", "b", "c", "d"}, "polylog(4"},
		{"x^2*arccot(sinh(x))", nil, "polylog(4"},
		// The hyperbolic radical collapse before the core (6.1 lines 135-147).
		{"x/sqrt(a+i*a*sinh(e+f*x))", []string{"a", "e", "f"}, "polylog(2"},
		{"x^2/(2+2*i*sinh(1+3*x))^(3/2)", nil, "polylog"},
		// Even powers through the double argument in the exp-polylog route (6.1.3 lines 256-258, 6.2.4 lines 209-211).
		{"x^3/(a+b*sinh(x)^2)", []string{"a", "b"}, "polylog(4"},
		{"x^2/(a+b*cosh(x)^2)", []string{"a", "b"}, "polylog(3"},
		{"x/(2+tanh(3*x)^2)", nil, "polylog(2"},
		// By parts over an algebraic argument (5.3.5 lines 17-28).
		{"x^(1/2)*arctan(x*sqrt(-e)/sqrt(d+e*x^2))", []string{"d", "e"}, "AppellF1"},
	}
	for _, c := range cases {
		t.Run(c.integrand, func(t *testing.T) { b25EndToEnd(t, c.integrand, c.params, c.want) })
	}
}

// b25EndToEnd is bppfTestEndToEnd with the expected function name matched regardless of case (the routes
// print polylog or PolyLog).
func b25EndToEnd(t *testing.T, integrand string, params []string, want string) {
	t.Helper()
	answer, err := IntegrateStringWithParams(integrand, "x", params)
	if err != nil {
		t.Fatalf("%s: %v", integrand, err)
	}
	if ver := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !ver.Certifies() {
		t.Fatalf("%s: answer not certified: %s (%s)", integrand, answer, ver.Details)
	}
	if !strings.Contains(strings.ToLower(answer), strings.ToLower(want)) {
		t.Errorf("%s: answer %s lacks %s", integrand, answer, want)
	}
}

// A binomial A + B*x^n whose coefficients are sums, written as a product or expanded, is read as one
// binomial; the verifier's second parameter value (-3) makes k+3 vanish, so that set is re-sampled.
func TestB25BinomialWithSumCoefficients(t *testing.T) {
	for _, base := range []string{"(k+3)*(1+c^2*x^2)", "(x^2*k+3*x^2)*c^2+k+3", "(m+1)*(2-c*x^3)"} {
		a, b, _, _, n, ok := parseBinomialBase(bppfTestParse(t, base), "x")
		if !ok || n == 0 {
			t.Errorf("%s: not read as a binomial", base)
			continue
		}
		env := map[string]complex128{"k": 0.7, "c": 1.3, "m": -0.4}
		for _, x := range []complex128{0.5, -1.2 + 0.3i} {
			want := bppfTestValue(t, bppfTestParse(t, base), x, env).v
			xn := cmplx.Pow(x, complex(float64(n), 0))
			got := bppfTestValue(t, a, x, env).v + bppfTestValue(t, b, x, env).v*xn
			if cmplx.Abs(got-want) > 1e-12*(1+cmplx.Abs(want)) {
				t.Errorf("%s at %v: A + B*x^%d = %v, want %v", base, x, n, got, want)
			}
		}
	}
	for _, c := range []struct {
		integrand string
		params    []string
	}{
		{"x^(m+3)/((k+3)*(1+c^2*x^2))", []string{"c", "k", "m"}},
		{"x^(m+3)/((x^2*m+3*x^2)*c^2+m+3)", []string{"c", "m"}},
	} {
		t.Run(c.integrand, func(t *testing.T) { bppfTestEndToEnd(t, c.integrand, c.params, "Hypergeometric2F1") })
	}
	// The integrand is undefined at every sample of a set with k = -3; the answer must still be refuted
	// when it is wrong (the re-sampled set certifies or refutes like any other).
	wrong := verifyHypergeometricAnswerByComplexAD("x^(m+3)/((k+3)*(1+c^2*x^2))",
		"(k+4)^(-1)*x^(4+m)*Hypergeometric2F1(1,2+m/2,3+m/2,-c^2*x^2)/(4+m)", "x")
	if wrong.Certifies() {
		t.Errorf("a wrong answer was certified after re-sampling: %s", wrong.Details)
	}
}

// The biquadratic factorization of the exp-polylog field: E^4 + P*E^2 + Q = (E^2 - s*E + q)*(E^2 + s*E + q).
func TestB25ExpPolylogBiquadraticImage(t *testing.T) {
	for _, image := range []string{"x*sinh(x)/(c^2*r^2 - cosh(x)^2)", "x*cosh(x)/(c^2*r^2 + sinh(x)^2)"} {
		out, ok := epRun(func() (ast.Expr, bool) { return expPolylogCore(bppfTestParse(t, image), "x") })
		if !ok {
			t.Fatalf("no answer for %q", image)
		}
		if ver := verifyHypergeometricAnswerByComplexAD(image, sfbpKey(epTidyAST(out)), "x"); !ver.Certifies() {
			t.Fatalf("answer of %q not certified: %s", image, ver.Details)
		}
	}
}

// The rational cofactor split is an identity: the terms c_i*x^(i-k)*P/(A + B*x^n) sum to the quotient they
// came from, at complex points and parameter values; a denominator that is not x^k times a binomial, and
// a symbolic power in the denominator, are declines.
func TestB25RationalCofactorSplitIsAnIdentity(t *testing.T) {
	for _, text := range []string{
		"((p+1)*d^2*b + x^2*e*b*p*d - x^4*e^2*b)*x^(-2*p)*(d+x^2*e)^p/((2*p^2+6*p+4)*x^6*d^2*c^2 + (2*p^2+6*p+4)*x^4*d^2)",
		"(3*x^3 - x + 2)*x^m*sqrt(1+x^2)/(x^2 - 4*x^5)",
		"(x+c)*(d+e*x^3)^p/(5*x)",
	} {
		e := bppfTestParse(t, text)
		terms, ok := sfbpRationalCofactorTerms(e, "x")
		if !ok || len(terms) < 2 {
			t.Errorf("%s: not split (%d terms)", text, len(terms))
			continue
		}
		env := map[string]complex128{"p": 0.37, "d": 1.4, "e": -0.6, "b": 0.9, "c": 1.7, "m": -0.45}
		for _, x := range []complex128{0.55, 1.3 + 0.4i, -0.8 + 0.2i} {
			want := bppfTestValue(t, e, x, env).v
			var got complex128
			for _, term := range terms {
				got += bppfTestValue(t, term, x, env).v
			}
			if cmplx.Abs(got-want) > 1e-10*(1+cmplx.Abs(want)) {
				t.Errorf("%s at %v: terms sum to %v, want %v", text, x, got, want)
			}
		}
	}
	for _, text := range []string{
		"x^m*(d+e*x^2)^p/((1+x^2)*(2+x^2))", // two binomials in the denominator
		"x^m/((d+e*x^2)^p*(1+c^2*x^2))",     // the symbolic power below the bar
		"x^m*log(x)/(1+x^2)",                // not rational times powers
	} {
		if terms, ok := sfbpRationalCofactorTerms(bppfTestParse(t, text), "x"); ok {
			t.Errorf("%s: split into %d terms, want a decline", text, len(terms))
		}
	}
}

// RUBI 5.3.2 lines 1242 and 1244: the by-parts primitive of x^(-5-2p)*(d+e*x^2)^p is elementary (Chebyshev's
// (m+1)/2 + p in Z), and its remainder over 1 + c^2*x^2 is a sum of Appell F1 terms.
func TestB25SymbolicPowerChebyshevByParts(t *testing.T) {
	for _, integrand := range []string{
		"x^(-5-2*p)*(d+e*x^2)^p*(a+b*arctan(c*x))",
		"x^(-7-2*p)*(d+e*x^2)^p*(a+b*arctan(c*x))",
		// outside the corpus: the first Chebyshev exponent, the cotangent, a negated binomial
		"x^(-3-2*p)*(d+e*x^2)^p*arctan(c*x)",
		"x^(-5-2*p)*(d+e*x^2)^p*arccot(c*x)",
		"x^(-5-2*p)*(d-e*x^2)^p*arctan(c*x)",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) { b25EndToEnd(t, integrand, []string{"a", "b", "c", "d", "e", "p"}, "appellf1") })
	}
}

// RUBI 5.3.5 numeric line 129: arctan(sqrt(1+x) - sqrt(x)) = pi/4 - arctan(sqrt(x))/2, read from the derivative
// (integrate_inverse_call_derivative_reduction.go); variations outside the corpus: the sum (pi/4 + arctan(sqrt(x))/2)
// and a polynomial cofactor. The constant is recognized as a multiple of pi, and a wrong one is refuted.
func TestB25InverseCallDerivativeReduction(t *testing.T) {
	for _, integrand := range []string{
		"arctan(-sqrt(x)+sqrt(1+x))/x",
		"arctan(sqrt(x)+sqrt(1+x))/x",
		"x*arctan(sqrt(1+x)-sqrt(x))",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			answer, err := IntegrateString(integrand, "x")
			if err != nil {
				t.Fatalf("%v", err)
			}
			if ver := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !ver.Certifies() {
				t.Fatalf("answer not certified: %s (%s)", answer, ver.Details)
			}
		})
	}
	if q, ok := icdrConstantOverPi(complex(math.Pi/4, 0)); !ok || q.Cmp(big.NewRat(1, 4)) != 0 {
		t.Errorf("pi/4 read as %v, %v", q, ok)
	}
	if _, ok := icdrConstantOverPi(complex(0.7, 0)); ok {
		t.Errorf("0.7 read as a rational multiple of pi")
	}
	if ver := verifyHypergeometricAnswerByComplexAD("arctan(-sqrt(x)+sqrt(1+x))/x", "pi/3*log(x)", "x"); ver.Certifies() {
		t.Errorf("a wrong constant was certified")
	}
}
