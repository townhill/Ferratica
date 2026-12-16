package polynomial

import (
	"ferratica/parser"
	"strings"
	"testing"
)

func TestEllipticSpecialFunctionDataStrings(t *testing.T) {
	tests := []struct {
		name     string
		fn       func() (string, error)
		contains []string
	}{
		{
			name: "Legendre K",
			fn: func() (string, error) {
				return EllipticIntegralDataString("K")
			},
			contains: []string{"name = EllipticK(k)", "d_dk =", "source = NIST DLMF 19.2.8"},
		},
		{
			name: "Carlson RC",
			fn: func() (string, error) {
				return CarlsonIntegralDataString("RC")
			},
			contains: []string{"name = CarlsonRC(x,y)", "principal_value = used for y<0", "source = NIST DLMF 19.2.17"},
		},
		{
			name: "theta3",
			fn: func() (string, error) {
				return ThetaFunctionDataString("3")
			},
			contains: []string{"name = theta_3(z|tau)", "series = 1+2*sum_{n>=1}", "zeros = z=(m+1/2+(n+1/2)*tau)*pi"},
		},
		{
			name: "Jacobi sn",
			fn: func() (string, error) {
				return JacobiEllipticDataString("sn")
			},
			contains: []string{"name = JacobiSN(z,k)", "derivative = d/dz JacobiSN(z,k)", "limits = k->0 gives sin(z)"},
		},
		{
			name: "Weierstrass p",
			fn: func() (string, error) {
				return WeierstrassDataString("p")
			},
			contains: []string{"name = WeierstrassP(z;g2,g3)", "derivative_equation = P'(z)^2", "source = NIST DLMF 23.2.4"},
		},
		{
			name: "modular lambda",
			fn: func() (string, error) {
				return ModularFunctionDataString("lambda")
			},
			contains: []string{"name = ModularLambda(tau)", "definition = theta_2(0,q)^4/theta_3(0,q)^4", "source = NIST DLMF 23.15.6"},
		},
		{
			name: "curve link",
			fn: func() (string, error) {
				return EllipticCurveWeierstrassLinkString("a", "b")
			},
			contains: []string{"matching_invariants = g2 = -4*(a), g3 = -4*(b)", "curve_discriminant = -16*(4*(a)^3 + 27*(b)^2)"},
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

func TestEllipticSpecialFunctionDerivativeHooks(t *testing.T) {
	tests := []struct {
		expr string
		want string
	}{
		{expr: "EllipticK(x)", want: "(EllipticE(x)-(1-x^2)*EllipticK(x))/(x*(1-x^2))"},
		{expr: "EllipticF(x,k)", want: "1/sqrt(1-k^2*sin(x)^2)"},
		{expr: "JacobiSN(x,k)", want: "JacobiCN(x,k)*JacobiDN(x,k)"},
		{expr: "JacobiCN(x,k)", want: "(-JacobiSN(x,k)*JacobiDN(x,k))"},
		{expr: "JacobiDN(x,k)", want: "(-k^2*JacobiSN(x,k)*JacobiCN(x,k))"},
		{expr: "WeierstrassZeta(x,g2,g3)", want: "(-WeierstrassP(x,g2,g3))"},
		{expr: "WeierstrassSigma(x,g2,g3)", want: "WeierstrassSigma(x,g2,g3)*WeierstrassZeta(x,g2,g3)"},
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
