package polynomial

import (
	"strings"
	"testing"
)

func TestWZVerifyBinomialSquareCertificate(t *testing.T) {
	cert := "-k^2*(3*n-2*k+3)/(2*(2*n+1)*(n-k+1)^2)"
	got, err := WZVerifyString("binomial(n,k)^2", "binomial(2*n,n)", cert, "n", "k")
	if err != nil {
		t.Fatalf("WZVerifyString failed: %v", err)
	}
	for _, want := range []string{
		"A=B WZ Phenomenon",
		"standardized_summand",
		"certificate_verified = true",
		"residual = 0",
		"boundary_obligations",
		"initial_condition_obligation",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestWZCertificateGeneratesAndVerifiesBinomialSquare(t *testing.T) {
	got, err := WZCertificateString("binomial(n,k)^2", "binomial(2*n,n)", "n", "k")
	if err != nil {
		t.Fatalf("WZCertificateString failed: %v", err)
	}
	for _, want := range []string{
		"A=B WZ certificate discovery",
		"certificate =",
		"certificate_verified = true",
		"residual = 0",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestWZVerifyRejectsBadCertificate(t *testing.T) {
	got, err := WZVerifyString("binomial(n,k)^2", "binomial(2*n,n)", "0", "n", "k")
	if err != nil {
		t.Fatalf("WZVerifyString failed: %v", err)
	}
	if !strings.Contains(got, "certificate_verified = false") {
		t.Fatalf("expected rejection, got:\n%s", got)
	}
}
