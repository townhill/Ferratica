package polynomial

import (
	"strings"
	"testing"
)

// Bronstein §5.5 and Trager Ch. 5, pp. 271-272: a logarithmic
// generator of order m must carry residue/m, including flexes (m=3).
// With a^3=2 and y^2=1+x^3, the generator v=y-z*(1+a*x), z^2=-3,
// has norm y^2+3*(1+a*x)^2=(x+a^2)^3. Thus the primitive is
// sum_{z^2=-3} (z/3)*log(v), equivalently
// 2/sqrt(3)*atan(sqrt(3)*(1+a*x)/sqrt(1+x^3)).
// The former z/2 coefficient produced 3/2 times the required differential.
func TestLC7SFlexTangentExactCore(t *testing.T) {
	for _, input := range []string{
		"(1-2^(1/3)*x)/((2^(2/3)+x)*sqrt(1+x^3))",
		"2*(1-2^(1/3)*x)/((2^(2/3)+x)*sqrt(1+x^3))",
		"(1+2^(1/3)*x)/((2^(2/3)-x)*sqrt(1-x^3))",
		"(1-2^(1/3)*(x-1))/((2^(2/3)+x-1)*sqrt(1+(x-1)^3))",
	} {
		t.Run(input, func(t *testing.T) {
			core, err := integrateExprExactCore(input, "x", &IntegrateOptions{Verify: true}, NewStructuredTracer("x"))
			if err != nil {
				t.Fatal(err)
			}
			if core == nil || core.Result == nil || !core.Result.IsElementary {
				t.Fatalf("no elementary result: %#v", core)
			}
			if core.Verification == nil || !core.Verification.Valid {
				t.Fatalf("missing exact derivative certificate: %#v", core.Verification)
			}
			if len(core.Result.LogParts) != 1 || core.Result.LogParts[0].RootCoeffPoly == nil || core.Result.LogParts[0].RootCoeffPoly.String() != "(1/3)*z" {
				t.Fatalf("expected residue/3: %#v", core.Result.LogParts)
			}
		})
	}
}

func TestLC7SFlexTangentPublicIntegration(t *testing.T) {
	got, err := IntegrateString("(1-2^(1/3)*x)/((2^(2/3)+x)*sqrt(1+x^3))", "x")
	if err != nil {
		t.Fatal(err)
	}
	if got == "" || isNonElementaryOutputString(got) || !strings.Contains(got, "(1/3)*z") {
		t.Fatalf("wrong flex primitive: %s", got)
	}
}
