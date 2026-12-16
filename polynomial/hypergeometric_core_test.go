package polynomial

import (
	"strings"
	"testing"
)

func TestHypergeometric2F1AndPFQDataStrings(t *testing.T) {
	got, err := Hypergeometric2F1DataString("a", "b", "c", "z")
	if err != nil {
		t.Fatalf("Hypergeometric2F1DataString returned error: %v", err)
	}
	for _, want := range []string{"Gauss hypergeometric 2F1", "series = sum_{n>=0}", "z*(1-z)*w''", "euler_integral"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}

	got, err = HypergeometricPFQDataString("[a,b,c]", "[d,e]", "z")
	if err != nil {
		t.Fatalf("HypergeometricPFQDataString returned error: %v", err)
	}
	for _, want := range []string{"function = generalized hypergeometric _3F_2", "(a)_n*(b)_n*(c)_n/(d)_n*(e)_n", "radius |z| < 1"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestHypergeometricTransformsReductionsAndMeijerG(t *testing.T) {
	got, err := Hypergeometric2F1TransformString("euler", "a", "b", "c", "z")
	if err != nil {
		t.Fatalf("Hypergeometric2F1TransformString returned error: %v", err)
	}
	if !strings.Contains(got, "Euler transformation") || !strings.Contains(got, "(1-z)^(c-a-b)") {
		t.Fatalf("unexpected Euler transform output:\n%s", got)
	}

	got, err = Hypergeometric2F1ReductionString("unity")
	if err != nil {
		t.Fatalf("Hypergeometric2F1ReductionString returned error: %v", err)
	}
	if !strings.Contains(got, "Gauss summation") || !strings.Contains(got, "Chu") {
		t.Fatalf("unexpected reduction output:\n%s", got)
	}

	got, err = MeijerGDataString("1", "2", "[a,b]", "[c,d,e]", "z")
	if err != nil {
		t.Fatalf("MeijerGDataString returned error: %v", err)
	}
	for _, want := range []string{"Meijer G", "Mellin", "theta=z*d/dz"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}

	got, err = MeijerGHypergeometricLinkString("[a,b]", "[c]", "z")
	if err != nil {
		t.Fatalf("MeijerGHypergeometricLinkString returned error: %v", err)
	}
	if !strings.Contains(got, "HypergeometricPFQ([a,b],[c],z)") || !strings.Contains(got, "MeijerG(1,2") {
		t.Fatalf("unexpected Meijer link output:\n%s", got)
	}
}

func TestAndrewsHypergeometricIdentitiesAndMatcher(t *testing.T) {
	got, err := HypergeometricAndrewsIdentityString("chu_vandermonde", "3", "2", "5")
	if err != nil {
		t.Fatalf("HypergeometricAndrewsIdentityString returned error: %v", err)
	}
	for _, want := range []string{"Chu-Vandermonde", "(5-2)_3/(5)_3", "exact_verification = passed"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}

	got, err = HypergeometricAndrewsIdentityString("pfaff_saalschutz", "2", "1", "2", "5")
	if err != nil {
		t.Fatalf("HypergeometricAndrewsIdentityString returned error: %v", err)
	}
	for _, want := range []string{"Pfaff-Saalschutz", "balanced", "exact_verification = passed"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}

	got, err = HypergeometricIdentityMatchString("[-3,2]", "[5]", "1")
	if err != nil {
		t.Fatalf("HypergeometricIdentityMatchString returned error: %v", err)
	}
	for _, want := range []string{"termination = certified", "candidate_identity = Chu-Vandermonde"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in matcher output:\n%s", want, got)
		}
	}
}

func TestAndrewsHypergeometricTransformAndWZData(t *testing.T) {
	got, err := HypergeometricAndrewsIdentityString("quadratic_3_1_4", "a", "b", "x")
	if err != nil {
		t.Fatalf("HypergeometricAndrewsIdentityString returned error: %v", err)
	}
	for _, want := range []string{"quadratic transformation (3.1.4)", "-4*x/(1-x)^2", "Theorem 3.1.1"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}

	got, err = HypergeometricAndrewsIdentityString("whipple_7f6", "a", "b", "c", "d", "e", "3")
	if err != nil {
		t.Fatalf("HypergeometricAndrewsIdentityString returned error: %v", err)
	}
	for _, want := range []string{"Whipple", "very-well-poised", "HypergeometricPFQ"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}

	got, err = HypergeometricWZCertificateString("pfaff_saalschutz")
	if err != nil {
		t.Fatalf("HypergeometricWZCertificateString returned error: %v", err)
	}
	for _, want := range []string{"Pfaff-Saalschutz first-order W-Z", "G(n,k) = -(a+k)*(b+k)*F(n-1,k)", "§3.11"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in certificate:\n%s", want, got)
		}
	}
}

func TestDifferentiateHypergeometric2F1(t *testing.T) {
	got, err := DifferentiateString("Hypergeometric2F1(a,b,c,x)", "x")
	if err != nil {
		t.Fatalf("DifferentiateString returned error: %v", err)
	}
	for _, want := range []string{"a*b/c", "Hypergeometric2F1(a+1, b+1, c+1, x)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in derivative %q", want, got)
		}
	}
}

func TestSpecialODEFamilyHypergeometric(t *testing.T) {
	got, err := SpecialODEFamilyString("hypergeometric")
	if err != nil {
		t.Fatalf("SpecialODEFamilyString returned error: %v", err)
	}
	for _, want := range []string{"Gauss hypergeometric", "Hypergeometric2F1(a,b,c,z)", "regular singular points"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}
