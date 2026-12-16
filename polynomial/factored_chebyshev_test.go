package polynomial

import (
	"ferratica/parser"
	"testing"
)

func TestFactoredChebyshevReported(t *testing.T) {
	for _, s := range []string{
		"(e*x)^(3/2)/((1-x)^(1/4)*(1+x)^(1/4))",
		"1/((1-x)^(1/4)*(e*x)^(1/2)*(1+x)^(1/4))",
		"1/((1-x)^(1/4)*(e*x)^(5/2)*(1+x)^(1/4))",
		"1/((1-x)^(1/4)*(e*x)^(9/2)*(1+x)^(1/4))",
		"1/((1-x)^(1/4)*(e*x)^(13/2)*(1+x)^(1/4))",
		"(3*x)^(-5/2)/((2-x)^(1/4)*(2+x)^(1/4))",
		"(-2*x)^(-9/2)/((1-3*x)^(1/4)*(1+3*x)^(1/4))",
		"x^(-7/3)/((1-x)^(1/3)*(1+x)^(1/3))",
		"1/((1-x)^(1/4)*(1+x)^(1/4)*(1+x^2)^(1/4))",
		"(2*x)^(7/2)/((1-x)^(1/4)*(1+x)^(1/4))",
	} {
		t.Run(s, func(t *testing.T) {
			a, errs := parser.Parse(s)
			if len(errs) > 0 {
				t.Fatal(errs)
			}
			out, ok := tryIntegrateFactoredChebyshev(a, "x")
			if !ok {
				t.Fatal("declined")
			}
			public, err := IntegrateString(s, "x")
			if err != nil {
				t.Fatal(err)
			}
			if !chebyshevResultNumericallyVerifies(public, s, "x") {
				t.Fatalf("public derivative mismatch: %s", public)
			}
			if !chebyshevResultNumericallyVerifies(out, s, "x") {
				t.Fatal("derivative mismatch")
			}
			assertCertifiedElementaryRoute(t, s, "factored-chebyshev-binomial")
		})
	}
}

func TestFactoredChebyshevDeclinesOutsideCertificate(t *testing.T) {
	for _, s := range []string{
		"1/((1-x)^(1/4)*(1+x)^(1/4))",            // k is not integral
		"x^(-5/2)/((1-x)^(1/4)*(1+2*x)^(1/4))",   // product is not binomial
		"x^(-5/2)/((1-x)^(1/4)*(1+x)^(1/3))",     // unequal exponents
		"(1+x)^(-5/2)/((1-x)^(1/4)*(1+x)^(1/4))", // not a monomial coefficient
	} {
		a, e := parser.Parse(s)
		if len(e) > 0 {
			t.Fatal(e)
		}
		if out, ok := tryIntegrateFactoredChebyshev(a, "x"); ok {
			t.Fatalf("unsupported %s accepted: %s", s, out)
		}
	}
}
