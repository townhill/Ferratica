package polynomial

import (
	"testing"

	"ferratica/parser"
)

// RUBI 1.2.1.6 row 142 (Ferratica-czkc3): elementary only as a whole (a torsion divisor on a
// genus-1 cube-root curve), undecided over five parameters; its affine image between the root of g+h*x
// and the common vertex of the quadratics has no parameters.
func TestParameterFreeAffineImageRubiRow142Czkc3(t *testing.T) {
	integrand := "(g+h*x)/((1/9*(-c^2*g^2+b*c*g*h+2*b^2*h^2)/(c*h^2)+b*x+c*x^2)^(1/3)*(f*(b^2+1/3*(c^2*g^2-b*c*g*h-2*b^2*h^2)/h^2)/c^2+b*f*x/c+f*x^2))"
	rubi := "3*3^(1/6)*h*(c*h^2*((c*g-2*b*h)*(c*g+b*h)/(c*h^2)-9*b*x-9*c*x^2)/(2*c*g-b*h)^2)^(1/3)*arctan(1/sqrt(3)-2^(2/3)*(1-3*h*(b+2*c*x)/(2*c*g-b*h))^(2/3)/((1+3*h*(b+2*c*x)/(2*c*g-b*h))^(1/3)*sqrt(3)))/(f*(-(c*g-2*b*h)*(c*g+b*h)/(c*h^2)+9*b*x+9*c*x^2)^(1/3))+1/2*3^(2/3)*h*(c*h^2*((c*g-2*b*h)*(c*g+b*h)/(c*h^2)-9*b*x-9*c*x^2)/(2*c*g-b*h)^2)^(1/3)*log(1/3*f*(c^2*g^2-b*c*g*h+b^2*h^2)/(c^2*h^2)+b*f*x/c+f*x^2)/(f*(-(c*g-2*b*h)*(c*g+b*h)/(c*h^2)+9*b*x+9*c*x^2)^(1/3))-3/2*3^(2/3)*h*(c*h^2*((c*g-2*b*h)*(c*g+b*h)/(c*h^2)-9*b*x-9*c*x^2)/(2*c*g-b*h)^2)^(1/3)*log((1-3*h*(b+2*c*x)/(2*c*g-b*h))^(2/3)+2^(1/3)*(1+3*h*(b+2*c*x)/(2*c*g-b*h))^(1/3))/(f*(-(c*g-2*b*h)*(c*g+b*h)/(c*h^2)+9*b*x+9*c*x^2)^(1/3))"
	parsed, errs := parser.Parse(integrand)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse failed: %v", errs)
	}
	cands := parameterFreeAffineImageCandidates(parsed, "x", []string{"b", "c", "f", "g", "h"})
	if len(cands) == 0 {
		t.Fatalf("no parameter-free affine image found")
	}
	certified := false
	for _, cand := range cands {
		if !verifyHypergeometricAnswerByComplexAD(integrand, cand, "x").Certifies() {
			continue
		}
		certified = true
		if !RubiResultEquivalent(integrand, "x", cand, rubi) {
			t.Fatalf("answer %q is not equivalent to RUBI's", cand)
		}
		if verifyHypergeometricAnswerByComplexAD(integrand, "(11/10)*("+cand+")", "x").Certifies() {
			t.Fatalf("an 11/10 copy of the answer was certified")
		}
		break
	}
	if !certified {
		t.Fatalf("no candidate certified: %q", cands)
	}
}

// The same reduction across the family: other placements and scales, square roots, and linear factors only.
func TestParameterFreeAffineImageFamilyCzkc3(t *testing.T) {
	for _, integrand := range []string{
		"((x+m)+3*k)/(((x+m)^2-k^2)^(1/3)*((x+m)^2+3*k^2))",
		"(2*x+2*m+6*k)/((5*(x+m)^2-5*k^2)^(1/3)*(7*(x+m)^2+21*k^2))",
		"1/((x-a)*sqrt(x-b))",
		"(x-a)^(1/3)/(x-b)",
		"sqrt((x-a)^2+(a-b)^2)/(x-b)",
	} {
		parsed, errs := parser.Parse(integrand)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("%s: parse failed: %v", integrand, errs)
		}
		cands := parameterFreeAffineImageCandidates(parsed, "x", extractSymbolicParams(parsed, "x"))
		certified := false
		for _, cand := range cands {
			if verifyHypergeometricAnswerByComplexAD(integrand, cand, "x").Certifies() {
				certified = true
				break
			}
		}
		if !certified {
			t.Fatalf("%s: no certified candidate among %q", integrand, cands)
		}
	}
	// Declines: a generic member keeps parameters in every image, a rational integrand, a single
	// landmark, a symbolic exponent, and a cubic factor.
	for _, integrand := range []string{
		"(g+h*x)/((a+b*x+c*x^2)^(1/3)*(d+k*x+f*x^2))",
		"(x-a)/((x-b)^2*(x-c))",
		"1/((x-a)*sqrt((x-a)^2+b^2))",
		"(x-a)^p/(x-b)",
		"1/((x-a)*sqrt((x-b)^3+1))",
	} {
		parsed, errs := parser.Parse(integrand)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("%s: parse failed: %v", integrand, errs)
		}
		if cands := parameterFreeAffineImageCandidates(parsed, "x", extractSymbolicParams(parsed, "x")); len(cands) != 0 {
			t.Fatalf("%s: expected no candidate, got %q", integrand, cands)
		}
	}
}
