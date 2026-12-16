package polynomial

// RUBI batch 25 (5.5 arcsec, 5.6 arccsc): the circular counterparts of the batch-26 asech/acsch routes
// (integrate_bppf_theta_substitution.go, integrate_bppf_circular_chart.go).
//
//   - theta = asec(u), acsc(u) with u = sec(theta), csc(theta) (NIST Handbook 4.23.5, 4.23.6): the image is
//     a polynomial in theta times a rational function of exp(i*theta), integrated by the polylogarithm ladder;
//   - by parts with a non-rational cofactor: binomial power products (2F1, Appell F1) for x^m, and for the
//     radicals of d+e*x and d+e*x^2 the chart x = 1/(c*sin(v)) into the elliptic reductions.
//
// Every answer is checked against the ORIGINAL integrand by branch-aware complex AD (bppfTestEndToEnd).

import (
	"strings"
	"testing"
)

func TestB25InverseSecantThetaSubstitutionEndToEnd(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
		want      string
	}{
		{"(a+b*asec(c*x))/(d+e*x^2)", []string{"a", "b", "c", "d", "e"}, "polylog(2"},
		{"(a+b*acsc(c*x))/(d+e*x^2)", []string{"a", "b", "c", "d", "e"}, "polylog(2"},
		{"x^2*(a+b*asec(c*x))/(d+e*x^2)^2", []string{"a", "b", "c", "d", "e"}, "polylog(2"},
		{"(a+b*asec(c*x))/x", []string{"a", "b", "c"}, "polylog(2"},
		{"(a+b*acsc(c*x))^2/x", []string{"a", "b", "c"}, "polylog(3"},
		// Variations outside the RUBI corpus: numeric parameters, a power of the variable inside the call.
		{"asec(2*x)/(3+x^2)", nil, "polylog(2"},
		{"acsc(3*x)/(1+x^2)", nil, "polylog(2"},
		{"asec(a*x^3)/x", []string{"a"}, "polylog(2"},
		{"acsc(1/x)/x", nil, "polylog(2"},
	}
	for _, c := range cases {
		t.Run(c.integrand, func(t *testing.T) { bppfTestEndToEnd(t, c.integrand, c.params, c.want) })
	}
}

func TestB25InverseSecantByPartsEndToEnd(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
		want      string
	}{
		{"(d*x)^m*(a+b*asec(c*x))", []string{"a", "b", "c", "d", "m"}, "Hypergeometric2F1"},
		{"(d*x)^m*(a+b*acsc(c*x))", []string{"a", "b", "c", "d", "m"}, "Hypergeometric2F1"},
		{"(a+b*asec(c*x))*sqrt(d+e*x)", []string{"a", "b", "c", "d", "e"}, "elliptic_"},
		{"(a+b*acsc(c*x))/(d+e*x)^(3/2)", []string{"a", "b", "c", "d", "e"}, "elliptic_"},
		// Variations outside the RUBI corpus.
		{"x^m*asec(2*x)", []string{"m"}, "Hypergeometric2F1"},
		{"acsc(x)*sqrt(2+x)", nil, "elliptic_"},
	}
	for _, c := range cases {
		t.Run(c.integrand, func(t *testing.T) { bppfTestEndToEnd(t, c.integrand, c.params, c.want) })
	}
}

func TestB25InverseSecantExpSubstitutionEndToEnd(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
		want      string
	}{
		{"exp(asec(a*x))*x^2", []string{"a"}, "Hypergeometric2F1"},
		{"exp(acsc(a*x))/x", []string{"a"}, "Hypergeometric2F1"},
		{"exp(acsc(a*x))*x", []string{"a"}, "Hypergeometric2F1"},
		// Variations outside the RUBI corpus.
		{"exp(2*asec(3*x))*x", nil, "Hypergeometric2F1"},
		{"exp(asec(x))", nil, "Hypergeometric2F1"},
	}
	for _, c := range cases {
		t.Run(c.integrand, func(t *testing.T) { bppfTestEndToEnd(t, c.integrand, c.params, c.want) })
	}
}

// A tampered answer is refuted by the certificate.
func TestB25InverseSecantTamperedAnswersAreRefuted(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
		marker    string
	}{
		{"(a+b*asec(c*x))/(d+e*x^2)", []string{"a", "b", "c", "d", "e"}, "polylog(2"},
		{"(d*x)^m*(a+b*acsc(c*x))", []string{"a", "b", "c", "d", "m"}, "Hypergeometric2F1("},
		{"exp(asec(a*x))*x^2", []string{"a"}, "Hypergeometric2F1("},
	}
	for _, c := range cases {
		answer := bppfTestEndToEnd(t, c.integrand, c.params, c.marker)
		tampered := strings.Replace(answer, c.marker, "11/10*"+c.marker, 1)
		if ver := verifyHypergeometricAnswerByComplexAD(c.integrand, tampered, "x"); ver.Certifies() || ver.Valid && !ver.IsSkipped() {
			t.Errorf("%s: tampered answer accepted: %s", c.integrand, tampered)
		}
	}
}

// Integrands outside the classes are declined by the routes themselves, never answered without a certificate.
func TestB25InverseSecantDeclinesOutsideTheClass(t *testing.T) {
	for _, text := range []string{
		"asec(x)*asec(2*x)",   // two calls
		"asec(x^2+x)/x",       // u neither affine nor with f*u/u' free of x
		"asec(a+b*x)/(d+x^2)", // two discriminants in E
	} {
		if answer, ok := bppfThetaRun(bppfTestParse(t, text), "x", []string{"a", "b", "d"}); ok {
			if ver := verifyHypergeometricAnswerByComplexAD(text, answer, "x"); ver.Certifies() {
				continue
			}
			t.Errorf("theta route answered %q without a certificate: %s", text, answer)
		}
	}
	if _, ok, _ := bppfThetaByPartsRun(bppfTestParse(t, "asec(x)^2*sqrt(1+x)"), "x", nil, nil, false); ok {
		t.Errorf("by-parts route answered a quadratic in theta")
	}
}
