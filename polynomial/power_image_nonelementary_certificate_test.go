package polynomial

import (
	"math/big"
	"os"
	"testing"
)

// Ferratica-deui2: the non-elementarity certificate with polynomial power bases and pole factors
// (power_image_nonelementary_certificate.go). It must fire on the v-images of RUBI 4.3.2.1 row 1189,
// (a+i*a*tan(e+f*x))^m/(c+d*tan(e+f*x))^(5/2), and on the general family, and never on an integrand with an
// elementary antiderivative.
func TestDeui2PowerImageCertificate(t *testing.T) {
	params := []string{"a", "b", "c", "d", "f", "m", "n"}
	for _, tc := range []struct {
		name      string
		integrand string
		want      bool
	}{
		// Row 1189: the v-images (v^2 = c + d*u) the nested requests integrate, as the probe printed them.
		{"row1189 raw", "((a + i*a*(u^2 - c)/d)^m/u^5)/(1 + ((u^2 - c)/d)^2)*(2*u)/d", true},
		{"row1189 tidy", "(a+(i*a*(u^2-c))/d)^m*u^(-4)/(1+((u^2-c)/d)^2)", true},
		// The same family with other half-integer powers and a second symbolic power.
		{"3/2 image", "((a + i*a*(u^2 - c)/d)^m/u^3)/(1 + ((u^2 - c)/d)^2)*(2*u)/d", true},
		{"two powers", "(a+(i*a*(u^2-c))/d)^m*(1+u^2)^n/(1+((u^2-c)/d)^2)", true},
		// Generic polynomial bases.
		{"quadratic over quadratic", "(a+b*u^2)^m/(c+d*u^2)", true},
		{"odd numerator", "u*(1+u^2)^m/(u^2+2)", true},
		{"cubic pole", "(1+u)^m/(u^3+u+1)", true},
		{"two pole factors", "(1+u^2)^m/((u^2+2)*(u-3)^2)", true},
		{"integer power factor", "(1+u^2)^m*(1+u)^2/(u^2+2)", true}, // an integer power is a factor of R, not a base
		// A linear image is still read (the linear certificate reads it first; this one must agree).
		{"linear", "(a+i*a*u)^m*(c+d*u)^(-5/2)/(f*(1+u^2))", true},

		// Elementary antiderivatives: never certified.
		{"exact derivative", "2*m*u*(1+u^2)^(m-1)", false},
		{"power over own base", "(1+u)^m*m/(1+u)", false},
		{"scaled own base", "(2+2*u)^m/(1+u)", false},
		{"rational exponent only", "(1+u^2)^(1/2)/(u^2+2)", false},
		{"double pole only", "(1+u^2)^(m-1)*(2*m*u*(u^2+2)-2*u*(1+u^2))/(u^2+2)^2", false},
		{"pole shares both roots", "(a+i*a*u)^m*(1-i*u)^2/(1+u^2)", false},

		// No proof (declines, not verdicts).
		{"non-squarefree base", "(u^2+2*u+1)^m/(u^2+3)", false},
		{"bases with a common root", "(u^2-1)^m*(u-1)^n/(u^2+3)", false},
		{"pole only on a power root", "(u^2-a^2)^m/(u-a)", false},
		// No pole: the polynomial-cofactor certificate (Ferratica-fywtx) proves the first, since
		// int (1+u^2)^m du is not elementary, and must not certify the second, which is elementary (w = u^2).
		{"no pole, polynomial cofactor", "(1+u^2)^m*(u^3+1)", true},
		{"no pole, elementary", "(1+u^2)^m*u^3", false},
		{"a call", "(1+u^2)^m*exp(u)/(u^2+2)", false},
		{"variable exponent", "(1+u^2)^u/(u^2+2)", false},
	} {
		got := powerImageCertifiedNonElementary(mustParseExpr(t, tc.integrand), "u", params)
		if got != tc.want {
			t.Errorf("%s: certificate for %q = %v, want %v", tc.name, tc.integrand, got, tc.want)
		}
	}
}

// The parallel-Risch obstruction reads the v-images through the generalized certificate.
func TestDeui2ParallelRischObstructionReadsVImages(t *testing.T) {
	params := []string{"a", "c", "d", "f", "m"}
	for _, tc := range []struct {
		integrand string
		want      bool
	}{
		{"((a + i*a*(u^2 - c)/d)^m/u^5)/(1 + ((u^2 - c)/d)^2)*(2*u)/d", true},
		{"(a+(i*a*(u^2-c))/d)^m*u^(-4)/(1+((u^2-c)/d)^2)", true},
		{"2*m*u*(1+u^2)^(m-1)", false},
	} {
		got := tangentCertificateProvesNonElementary(mustParseExpr(t, tc.integrand), "u", NewFieldBuilderWithParams("u", params))
		if got != tc.want {
			t.Errorf("obstruction for %q = %v, want %v", tc.integrand, got, tc.want)
		}
	}
}

// Row 1189 end to end (the parameter e spelled g, which the verifier would read as Euler's number): answered by
// the post-failure tangent special-image route in Appell F1, certified by branch-aware complex AD, the 11/10
// tamper refuted. 538 s on main cad86547e, 23 s with the certificate (solo, load 5), so it runs only with
// BL_SLOW_TESTS=1; the certificate tests above guard the cause by default.
func TestDeui2Row1189Answered(t *testing.T) {
	if os.Getenv("BL_SLOW_TESTS") != "1" {
		t.Skip("about 25 s solo; set BL_SLOW_TESTS=1")
	}
	integrand := "(a+i*a*tan(g+f*x))^m/(c+d*tan(g+f*x))^(5/2)"
	answer := ttsiRouteAnswer(t, integrand, []string{"a", "c", "d", "f", "g", "m"})
	ttsiCertifyAndTamper(t, integrand, answer)
}

// The Q(i) polynomial helpers behind hypotheses (b) and (d).
func TestDeui2GaussPolynomialHelpers(t *testing.T) {
	g := func(re, im int64) gaussRat { return gaussRat{big.NewRat(re, 1), big.NewRat(im, 1)} }
	// (u - i)^2 (u + 2) = u^3 + (2 - 2i) u^2 + (-1 - 4i) u - 2
	p := gpoly{g(-2, 0), g(-1, -4), g(2, -2), g(1, 0)}
	if d := gpolyDegree(gpolyGCD(p, gpolyDerivative(p))); d != 1 {
		t.Fatalf("gcd(p, p') degree = %d, want 1 (the double root i)", d)
	}
	// Removing the roots of u^2 + 1 keeps u + 2 only.
	kept := gpolyRemoveCommonRoots(p, gpoly{g(1, 0), g(0, 0), g(1, 0)})
	if gpolyDegree(kept) != 1 || !gaussRatIsZero(gaussRatSub(kept[0], gaussRatMul(kept[1], g(2, 0)))) {
		t.Fatalf("kept %v, want a multiple of u + 2", kept)
	}
	// The zero polynomial has every root: nothing is kept.
	if gpolyDegree(gpolyRemoveCommonRoots(p, gpoly{})) != -1 {
		t.Fatal("removing the roots of the zero polynomial kept a root")
	}
}
