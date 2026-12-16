package polynomial

import (
	"ferratica/parser"
	"strings"
	"testing"
)

func TestOrthogonalPolynomialFamilyRegistry(t *testing.T) {
	tests := []struct {
		name     string
		fn       func() (string, error)
		contains []string
	}{
		{
			name: "families",
			fn: func() (string, error) {
				return OrthogonalPolynomialFamiliesString()
			},
			contains: []string{"classical continuous", "Hahn discrete", "Askey-Wilson q-continuous", "multivariate"},
		},
		{
			name: "Jacobi",
			fn: func() (string, error) {
				return OrthogonalPolynomialFamilyString("jacobi")
			},
			contains: []string{"family = Jacobi polynomials", "weight = (1-x)^alpha*(1+x)^beta", "differential_equation =", "d/dx P_n^(alpha,beta)(x)"},
		},
		{
			name: "Krawtchouk",
			fn: func() (string, error) {
				return OrthogonalPolynomialOrthogonalityString("krawtchouk")
			},
			contains: []string{"support = {0,1,...,N}", "weight = w_x = binomial(N,x)*p^x*(1-p)^(N-x)", "h_n = ((1-p)/p)^n/binomial(N,n)"},
		},
		{
			name: "Wilson",
			fn: func() (string, error) {
				return OrthogonalPolynomialFamilyString("wilson")
			},
			contains: []string{"family = Wilson polynomials", "4F3", "h_n = n!*2*pi"},
		},
		{
			name: "Askey-Wilson",
			fn: func() (string, error) {
				return OrthogonalPolynomialFamilyString("askey_wilson")
			},
			contains: []string{"family = Askey-Wilson polynomials", "4phi3", "h_0=(a*b*c*d;q)_infty"},
		},
		{
			name: "unit circle",
			fn: func() (string, error) {
				return OrthogonalPolynomialFamilyString("opuc")
			},
			contains: []string{"family = Orthogonal polynomials on the unit circle", "kappa_n*z*phi_n"},
		},
		{
			name: "disk",
			fn: func() (string, error) {
				return OrthogonalPolynomialFamilyString("disk")
			},
			contains: []string{"family = Disk polynomials", "R_{m,n}^(alpha)", "NIST DLMF 18.37.1"},
		},
		{
			name: "Christoffel-Darboux",
			fn: func() (string, error) {
				return OrthogonalPolynomialChristoffelDarbouxString("jacobi")
			},
			contains: []string{"christoffel_darboux =", "p_{n+1}(x)*p_n(y)-p_n(x)*p_{n+1}(y)", "18.2.12"},
		},
		{
			name: "Askey scheme",
			fn: func() (string, error) {
				return OrthogonalPolynomialAskeySchemeString()
			},
			contains: []string{"scheme = Askey hierarchy", "Wilson -> continuous_dual_hahn", "Askey-Wilson"},
		},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			out, err := tt.fn()
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			for _, want := range tt.contains {
				if !strings.Contains(out, want) {
					t.Fatalf("output %q missing %q", out, want)
				}
			}
		})
	}
}

func TestOrthogonalExpandUsesFamilyRegistry(t *testing.T) {
	out, err := OrthogonalExpandString("f(x)", "jacobi", "x", "-1", "1", "2")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	for _, want := range []string{"family = Jacobi polynomials", "coefficient_formula = c_n =", "basis_2 = JacobiP", "status = formal_registry_expansion"} {
		if !strings.Contains(out, want) {
			t.Fatalf("output %q missing %q", out, want)
		}
	}
}

func TestOrthogonalPolynomialDerivativeHooks(t *testing.T) {
	tests := []struct {
		expr string
		want string
	}{
		{expr: "JacobiP(n,a,b,x)", want: "(1/2)*(n+a+b+1)*JacobiP(n-1,a+1,b+1,x)"},
		{expr: "GegenbauerC(n,lambda,x)", want: "2*(lambda)*GegenbauerC(n-1,lambda+1,x)"},
		{expr: "ChebyshevT(n,x)", want: "(n)*ChebyshevU(n-1,x)"},
		{expr: "LaguerreL(n,alpha,x)", want: "(-LaguerreL(n-1,alpha+1,x))"},
		{expr: "HermiteH(n,x)", want: "2*(n)*HermiteH(n-1,x)"},
	}
	for _, tt := range tests {
		t.Run(tt.expr, func(t *testing.T) {
			parsed, errs := parser.Parse(tt.expr)
			if len(errs) != 0 || parsed == nil {
				t.Fatalf("failed to parse %q: %v", tt.expr, errs)
			}
			if got := computeDerivative(parsed, "x"); got != tt.want {
				t.Fatalf("computeDerivative(%q) = %q, want %q", tt.expr, got, tt.want)
			}
		})
	}
}
