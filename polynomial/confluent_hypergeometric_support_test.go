package polynomial

import (
	"strings"
	"testing"
)

func TestSimplifyString_ConfluentHypergeometricSpecialCases(t *testing.T) {
	tests := []struct {
		expr string
		want string
	}{
		{"Hypergeometric1F1(a,a,x)", "exp(x)"},
		{"kummerm(0,b,x)", "1"},
		{"hyp1f1(a,b,0)", "1"},
		{"kummeru(a,b,x)", "HypergeometricU(a, b, x)"},
	}
	for _, tt := range tests {
		got, err := SimplifyString(tt.expr, "x")
		if err != nil {
			t.Fatalf("%s: SimplifyString error: %v", tt.expr, err)
		}
		if stripSpacesStandalone(got) != stripSpacesStandalone(tt.want) {
			t.Fatalf("%s: got %q, want %q", tt.expr, got, tt.want)
		}
	}
}

func TestDifferentiateString_ConfluentHypergeometric(t *testing.T) {
	tests := []struct {
		expr string
		want string
	}{
		{"Hypergeometric1F1(a,b,x)", "a/b*Hypergeometric1F1(a+1,b+1,x)"},
		{"kummerm(a,b,2*x+1)", "a/b*Hypergeometric1F1(a+1,b+1,2*x+1)*2"},
		{"HypergeometricU(a,b,x)", "-a*HypergeometricU(a+1,b+1,x)"},
		{"kummeru(a,b,2*x+1)", "-a*HypergeometricU(a+1,b+1,2*x+1)*2"},
	}
	for _, tt := range tests {
		got, err := DifferentiateString(tt.expr, "x")
		if err != nil {
			t.Fatalf("%s: DifferentiateString error: %v", tt.expr, err)
		}
		if stripSpacesStandalone(got) != stripSpacesStandalone(tt.want) {
			t.Fatalf("%s: got %q, want %q", tt.expr, got, tt.want)
		}
	}
}

func TestComplexDifferentiateString_ConfluentHypergeometric(t *testing.T) {
	tests := []struct {
		expr string
		want string
	}{
		{"Hypergeometric1F1(a,b,z)", "a/b*Hypergeometric1F1(a+1,b+1,z)"},
		{"HypergeometricU(a,b,z)", "-a*HypergeometricU(a+1,b+1,z)"},
	}
	for _, tt := range tests {
		got, err := ComplexDifferentiateString(tt.expr, "z")
		if err != nil {
			t.Fatalf("%s: ComplexDifferentiateString error: %v", tt.expr, err)
		}
		if stripSpacesStandalone(got) != stripSpacesStandalone(tt.want) {
			t.Fatalf("%s: got %q, want %q", tt.expr, got, tt.want)
		}
	}
}

func TestComplexDomainAndHolomorphic_ConfluentHypergeometric(t *testing.T) {
	domainM, err := DomainString("Hypergeometric1F1(a,b,z)", "z")
	if err != nil {
		t.Fatalf("DomainString(Hypergeometric1F1) error: %v", err)
	}
	if stripSpacesStandalone(domainM) != "C" {
		t.Fatalf("DomainString(Hypergeometric1F1) = %q, want C", domainM)
	}

	domainU, err := DomainString("HypergeometricU(a,b,z)", "z")
	if err != nil {
		t.Fatalf("DomainString(HypergeometricU) error: %v", err)
	}
	if stripSpacesStandalone(domainU) != stripSpacesStandalone("C - {x in R : x <= 0}") {
		t.Fatalf("DomainString(HypergeometricU) = %q", domainU)
	}

	holM, err := HolomorphicString("Hypergeometric1F1(a,b,z)", "z")
	if err != nil {
		t.Fatalf("HolomorphicString(Hypergeometric1F1) error: %v", err)
	}
	if stripSpacesStandalone(holM) != "C" {
		t.Fatalf("HolomorphicString(Hypergeometric1F1) = %q, want C", holM)
	}

	holU, err := HolomorphicString("HypergeometricU(a,b,z)", "z")
	if err != nil {
		t.Fatalf("HolomorphicString(HypergeometricU) error: %v", err)
	}
	if stripSpacesStandalone(holU) != stripSpacesStandalone("C - {x in R : x <= 0}") {
		t.Fatalf("HolomorphicString(HypergeometricU) = %q", holU)
	}

	pointU, err := HolomorphicString("HypergeometricU(a,b,z)", "z", "-1")
	if err != nil {
		t.Fatalf("HolomorphicString(HypergeometricU,-1) error: %v", err)
	}
	if !strings.Contains(pointU, "false") {
		t.Fatalf("HolomorphicString(HypergeometricU,-1) = %q, want false", pointU)
	}
}

func TestSimplifyString_ConfluentHypergeometricSlaterReductions(t *testing.T) {
	tests := []struct {
		expr       string
		wantTokens []string
	}{
		{"Hypergeometric1F1(a,a+1,-x)", []string{"GammaInc(a, x)", "gamma(a)", "exp((-log(x))*a)"}},
		{"Hypergeometric1F1(1/2,3/2,-x^2)", []string{"erf(x)"}},
		{"HypergeometricU(1/2,1/2,x^2)", []string{"exp(x^2)", "erf(x)"}},
		{"Hypergeometric1F1(a,2*a,x)", []string{"BesselI(", "gamma("}},
		{"HypergeometricU(a,2*a,x)", []string{"BesselK("}},
		{"Hypergeometric1F1(-2,a+1,x)", []string{"LaguerreL("}},
		{"HypergeometricU(-2,a+1,x)", []string{"LaguerreL("}},
	}
	for _, tt := range tests {
		got, err := SimplifyString(tt.expr, "x")
		if err != nil {
			t.Fatalf("%s: SimplifyString error: %v", tt.expr, err)
		}
		for _, token := range tt.wantTokens {
			if !strings.Contains(got, token) {
				t.Fatalf("%s: got %q, want token %q", tt.expr, got, token)
			}
		}
	}
}

func TestDifferentiateString_SlaterSpecialFunctions(t *testing.T) {
	tests := []struct {
		expr       string
		wantTokens []string
	}{
		{"BesselI(a,x)", []string{"BesselI(a - 1, x)", "BesselI(a + 1, x)"}},
		{"BesselJ(a,x)", []string{"BesselJ(a - 1, x)", "BesselJ(a + 1, x)"}},
		{"BesselK(a,x)", []string{"BesselK(a - 1, x)", "BesselK(a + 1, x)"}},
		{"LaguerreL(3,a,x)", []string{"LaguerreL(2, a+1, x)"}},
		{"WhittakerW(k,m,x)", []string{"WhittakerW(k+1, m, x)", "/x"}},
		{"WhittakerM(k,m,x)", []string{"WhittakerM(k + 1, m, x)", "/x"}},
	}
	for _, tt := range tests {
		got, err := DifferentiateString(tt.expr, "x")
		if err != nil {
			t.Fatalf("%s: DifferentiateString error: %v", tt.expr, err)
		}
		for _, token := range tt.wantTokens {
			if !strings.Contains(got, token) {
				t.Fatalf("%s: got %q, want token %q", tt.expr, got, token)
			}
		}
	}
}

func TestComplexDomainAndHolomorphic_SlaterExtended(t *testing.T) {
	domain, err := DomainString("BesselK(a,z)", "z")
	if err != nil {
		t.Fatalf("DomainString(BesselK): %v", err)
	}
	if stripSpacesStandalone(domain) != stripSpacesStandalone("C - {x in R : x <= 0}") {
		t.Fatalf("DomainString(BesselK) = %q", domain)
	}

	domain, err = DomainString("WhittakerW(k,m,z)", "z")
	if err != nil {
		t.Fatalf("DomainString(WhittakerW): %v", err)
	}
	if stripSpacesStandalone(domain) != stripSpacesStandalone("C - {x in R : x <= 0}") {
		t.Fatalf("DomainString(WhittakerW) = %q", domain)
	}

	hol, err := HolomorphicString("BesselI(a,z)", "z")
	if err != nil {
		t.Fatalf("HolomorphicString(BesselI): %v", err)
	}
	if stripSpacesStandalone(hol) != "C" {
		t.Fatalf("HolomorphicString(BesselI) = %q", hol)
	}
}

func TestSimplifyString_SlaterContinuationFormulas(t *testing.T) {
	tests := []struct {
		expr       string
		wantTokens []string
	}{
		{"HypergeometricU(a,b,x*exp(2*pi*i))", []string{"Hypergeometric1F1(", "HypergeometricU("}},
		{"WhittakerM(k,m,x*exp(2*pi*i))", []string{"WhittakerM(", "exp("}},
		{"WhittakerW(k,m,x*exp(2*pi*i))", []string{"WhittakerM(", "WhittakerW("}},
	}
	for _, tt := range tests {
		got, err := SimplifyString(tt.expr, "x")
		if err != nil {
			t.Fatalf("%s: SimplifyString error: %v", tt.expr, err)
		}
		for _, token := range tt.wantTokens {
			if !strings.Contains(got, token) {
				t.Fatalf("%s: got %q, want token %q", tt.expr, got, token)
			}
		}
	}
}
