package polynomial

// RUBI batch 26 family D: binomial power products in 2F1 / Appell F1 (integrate_bppf_power_product.go) and
// theta = asech(u), acsch(u) (integrate_bppf_theta_substitution.go).

import (
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

func bppfTestParse(t *testing.T, text string) ast.Expr {
	t.Helper()
	e, errs := parser.Parse(text)
	if len(errs) > 0 || e == nil {
		t.Fatalf("parse %q: %v", text, errs)
	}
	return e
}

func bppfTestValue(t *testing.T, e ast.Expr, x complex128, env map[string]complex128) cdual {
	t.Helper()
	local := map[string]complex128{"x": x}
	for k, v := range env {
		local[k] = v
	}
	out, err := cdEval(e, "x", local)
	if err != nil {
		t.Fatalf("eval %s at %v: %v", sfbpKey(e), x, err)
	}
	return out
}

// bppfTestQuadrature is composite Simpson on a real interval, independent of the AD derivative.
func bppfTestQuadrature(t *testing.T, e ast.Expr, lo, hi float64, env map[string]complex128) complex128 {
	t.Helper()
	const n = 2000
	h := (hi - lo) / n
	var sum complex128
	for i := 0; i <= n; i++ {
		w := 2.0
		switch {
		case i == 0 || i == n:
			w = 1
		case i%2 == 1:
			w = 4
		}
		sum += complex(w, 0) * bppfTestValue(t, e, complex(lo+float64(i)*h, 0), env).v
	}
	return sum * complex(h/3, 0)
}

// NIST 16.13.1 termwise and 15.2.1: the Euler-type primitives at t = 0 and at a zero, against quadrature
// of the defining integrand.
func TestBppfPrimitiveLemmasAgainstQuadrature(t *testing.T) {
	cases := []struct{ integrand, primitive string }{
		{"x^(1/3-1)*(1-2/5*x)^(1/4)*(1+3/7*x)^(-2/3)", "x^(1/3)/(1/3)*AppellF1(1/3,-1/4,2/3,4/3,2/5*x,-3/7*x)"},
		{"x^(5/2-1)*(1-2/5*x)^(-1/3)", "x^(5/2)/(5/2)*Hypergeometric2F1(5/2,1/3,7/2,2/5*x)"},
		// w = 1 - l1*t, mu = l2/(l2-l1): G = w^(b+1)/(b+1)*F1(b+1; 1-s, -g; b+2; w, mu*w), dG/dw = w^b*(1-w)^(s-1)*(1-mu*w)^g.
		{"(1-x)^(1/4)*x^(1/3-1)*(1-(3/5)*(1-x))^(2/3)*(-1)", "(-1)*(1-x)^(5/4)/(5/4)*AppellF1(5/4,2/3,-2/3,9/4,1-x,3/5*(1-x))*(-1)"},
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
}

// The value identities of the rewrite, and the derivatives used by parts, at complex points on both sides
// of the cuts.
func TestBppfValueIdentities(t *testing.T) {
	identities := [][2]string{
		{"exp(n*acoth(a*x))", "(1+1/(a*x))^(n/2)*(1-1/(a*x))^(-n/2)"},
		{"exp(n*atanh(a*x))", "(1+a*x)^(n/2)*(1-a*x)^(-n/2)"},
		{"sech(asech(a*x))", "a*x"},
		{"csch(acsch(a*x))", "a*x"},
		{"exp(n*log(a*x))", "(a*x)^n"},
	}
	env := map[string]complex128{"n": 0.7, "a": 1.3}
	points := []complex128{0.3 + 0.2i, -0.4 + 0.1i, 2.1 - 0.3i, -1.7 - 0.6i, 0.5, -0.5, 3, -3}
	for _, id := range identities {
		l, r := bppfTestParse(t, id[0]), bppfTestParse(t, id[1])
		for _, x := range points {
			lv, rv := bppfTestValue(t, l, x, env).v, bppfTestValue(t, r, x, env).v
			if cmplx.Abs(lv-rv) > 1e-10*(1+cmplx.Abs(lv)) {
				t.Errorf("%s = %s fails at %v: %v vs %v", id[0], id[1], x, lv, rv)
			}
		}
	}
	derivatives := [][2]string{
		{"asech(a*x)", "(-1)*a/((a*x)^2*sqrt(1/(a*x)-1)*sqrt(1/(a*x)+1))"},
		{"acsch(a*x)", "(-1)*a/((a*x)^2*sqrt(1+1/(a*x)^2))"},
	}
	for _, d := range derivatives {
		l, r := bppfTestParse(t, d[0]), bppfTestParse(t, d[1])
		for _, x := range points[:4] {
			lv, rv := bppfTestValue(t, l, x, env).d, bppfTestValue(t, r, x, env).v
			if cmplx.Abs(lv-rv) > 1e-9*(1+cmplx.Abs(lv)) {
				t.Errorf("D %s = %s fails at %v: %v vs %v", d[0], d[1], x, lv, rv)
			}
		}
	}
}

// The reader of the polylogarithm ladder inverts a quotient: 1/(L/R) = R/L (the fix of batch 26).
func TestBppfExpPolylogReadsInverseOfQuotient(t *testing.T) {
	image := "t^2*(-sech(t)*tanh(t)/b)/((sech(t)-a)/b)^2"
	out, ok := epRun(func() (ast.Expr, bool) { return expPolylogCore(bppfTestParse(t, image), "t") })
	if !ok {
		t.Fatalf("no answer for %q", image)
	}
	if ver := verifyHypergeometricAnswerByComplexAD(image, sfbpKey(epTidyAST(out)), "t"); !ver.Certifies() {
		t.Fatalf("answer of %q not certified: %s", image, ver.Details)
	}
}

func bppfTestEndToEnd(t *testing.T, integrand string, params []string, wants ...string) string {
	t.Helper()
	answer, err := IntegrateStringWithParams(integrand, "x", params)
	if err != nil {
		t.Fatalf("%s: %v", integrand, err)
	}
	if ver := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !ver.Certifies() {
		t.Fatalf("%s: answer not certified: %s (%s)", integrand, answer, ver.Details)
	}
	for _, w := range wants {
		if !strings.Contains(answer, w) {
			t.Errorf("%s: answer %s lacks %s", integrand, answer, w)
		}
	}
	return answer
}

func TestBppfPowerProductEndToEnd(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
		want      string
	}{
		{"e^(n*acoth(a*x))*x^2", []string{"a", "n"}, "AppellF1"},
		{"e^(n*acoth(a*x))/x", []string{"a", "n"}, "AppellF1"},
		{"e^(n*acoth(a*x))*(c-a^2*c*x^2)^p", []string{"a", "c", "n", "p"}, "AppellF1"},
		{"e^acoth(a*x)*x^m*sqrt(c-a*c*x)", []string{"a", "c", "m"}, "Hypergeometric2F1"},
		{"e^asech(a*x^p)*x^m", []string{"a", "m", "p"}, ""},
		{"e^(2*acsch(a*x))*x^m", []string{"a", "m"}, "Hypergeometric2F1"},
		// Variations outside the RUBI corpus.
		{"e^(n*acoth(3*x))*x^3", []string{"n"}, "AppellF1"},
		{"e^(n*atanh(a*x))*x^m", []string{"a", "m", "n"}, "AppellF1"},
		{"e^(n*acoth(a*x))*(c-c/(a*x))^q/x^3", []string{"a", "c", "n", "q"}, ""},
		{"x^m/e^asech(a*x^3)", []string{"a", "m"}, ""},
	}
	for _, c := range cases {
		t.Run(c.integrand, func(t *testing.T) {
			if c.want == "" {
				bppfTestEndToEnd(t, c.integrand, c.params)
				return
			}
			bppfTestEndToEnd(t, c.integrand, c.params, c.want)
		})
	}
}

func TestBppfThetaSubstitutionEndToEnd(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
		want      string
	}{
		{"(a+b*asech(c*x))^2/x", []string{"a", "b", "c"}, "polylog(3"},
		{"(a+b*asech(c*x))/(d+e*x)", []string{"a", "b", "c", "d", "e"}, "polylog(2"},
		{"x*(a+b*acsch(c*x))/(d+e*x^2)", []string{"a", "b", "c", "d", "e"}, "polylog(2"},
		{"(a+b*asech(c*x))/(d+e*x^2)", []string{"a", "b", "c", "d", "e"}, "polylog(2"},
		{"asech(a+b*x)^2/x^2", []string{"a", "b"}, "polylog(2"},
		{"asech(a*x^n)/x", []string{"a", "n"}, "polylog(2"},
		{"acsch(c*e^(a+b*x))", []string{"a", "b", "c"}, "polylog(2"},
		// Variations outside the RUBI corpus.
		{"acsch(2*x)^2/(3+x)", nil, "polylog(3"},
		{"asech(x^(1/3))^2/x", nil, "polylog(3"},
		{"(a+b*acsch(c*x))/(x*(d+e*x^2))", []string{"a", "b", "c", "d", "e"}, "polylog(2"},
	}
	for _, c := range cases {
		t.Run(c.integrand, func(t *testing.T) { bppfTestEndToEnd(t, c.integrand, c.params, c.want) })
	}
}

func TestBppfThetaByPartsEndToEnd(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
		want      string
	}{
		{"(d*x)^m*(a+b*asech(c*x))", []string{"a", "b", "c", "d", "m"}, "AppellF1"},
		{"(f*x)^m*(d+e*x^2)*(a+b*acsch(c*x))", []string{"a", "b", "c", "d", "e", "f", "m"}, "Hypergeometric2F1"},
		{"(a+b*asech(c*x))/(d+e*x)^(1/2)", []string{"a", "b", "c", "d", "e"}, "elliptic_pi"},
		// A complex parameter m (the branch points +-i/c of acsch), and the sum of an even-quadratic radicand.
		{"(a+b*acsch(c*x))*sqrt(d+e*x)", []string{"a", "b", "c", "d", "e"}, "elliptic_e"},
		{"(a+b*asech(c*x))/(d+e*x^2)^(5/2)", []string{"a", "b", "c", "d", "e"}, "elliptic_"},
		// Variations outside the RUBI corpus.
		{"x^m*asech(2*x)", []string{"m"}, "AppellF1"},
		{"asech(x)*sqrt(2+x)", nil, "elliptic_"},
	}
	for _, c := range cases {
		t.Run(c.integrand, func(t *testing.T) { bppfTestEndToEnd(t, c.integrand, c.params, c.want) })
	}
}

// A tampered answer is refuted by the certificate.
func TestBppfTamperedAnswersAreRefuted(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
		marker    string
	}{
		{"e^(n*acoth(a*x))*x^2", []string{"a", "n"}, "AppellF1("},
		{"(a+b*asech(c*x))/(d+e*x)", []string{"a", "b", "c", "d", "e"}, "polylog(2"},
		{"(d*x)^m*(a+b*asech(c*x))", []string{"a", "b", "c", "d", "m"}, "AppellF1("},
	}
	for _, c := range cases {
		answer := bppfTestEndToEnd(t, c.integrand, c.params, c.marker)
		tampered := strings.Replace(answer, c.marker, "11/10*"+c.marker, 1)
		if ver := verifyHypergeometricAnswerByComplexAD(c.integrand, tampered, "x"); ver.Certifies() || ver.Valid && !ver.IsSkipped() {
			t.Errorf("%s: tampered answer accepted: %s", c.integrand, tampered)
		}
	}
}

// Integrands just outside the classes are declined by the routes themselves.
func TestBppfDeclinesOutsideTheClass(t *testing.T) {
	for _, text := range []string{
		"x^m*(1+x)^p*(1+2*x)^q*(1+3*x)^r", // three zeros
		"x^m*(1+x+x^2)^p",                 // a trinomial base
		"x^m*(1+x)^p*(1+x^3)^q",           // exponents N and 3N
		"e^(n*acoth(a+b*x))*x^m",          // 1 + 1/(a+b*x) is no binomial
	} {
		if answer, ok := bppfRun(bppfTestParse(t, text), "x"); ok {
			t.Errorf("power-product route answered %q: %s", text, answer)
		}
	}
	for _, text := range []string{
		"asech(x)*asech(2*x)",  // two calls
		"asech(x^2+x)/x",       // u neither affine nor with f*u/u' free of x
		"asech(a+b*x)/(d+x^2)", // two discriminants in E
	} {
		if answer, ok := bppfThetaRun(bppfTestParse(t, text), "x", []string{"a", "b", "d"}); ok {
			if ver := verifyHypergeometricAnswerByComplexAD(text, answer, "x"); ver.Certifies() {
				continue // an answer that certifies is no failure of the class boundary
			}
			t.Errorf("theta route answered %q without a certificate: %s", text, answer)
		}
	}
	if _, ok, _ := bppfThetaByPartsRun(bppfTestParse(t, "asech(x)^2*sqrt(1+x)"), "x", nil, nil, false); ok {
		t.Errorf("by-parts route answered a quadratic in theta")
	}
}
