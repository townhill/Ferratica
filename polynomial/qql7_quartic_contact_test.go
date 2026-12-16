package polynomial

import (
	"math"
	"math/cmplx"
	"testing"
)

const qql7Input = "(1+x+sqrt(3))/((1+x-sqrt(3))*sqrt(-4+x^4-4*x^2*sqrt(3)))"

func TestQQL7QuarticContactExactCore(t *testing.T) {
	for _, input := range []string{
		qql7Input,
		"2*(1+x+sqrt(3))/((1+x-sqrt(3))*sqrt(-4+x^4-4*x^2*sqrt(3)))",
		"(2+x+sqrt(3))/((2+x-sqrt(3))*sqrt(-4+(x+1)^4-4*(x+1)^2*sqrt(3)))",
		"2*(1+2*x+sqrt(3))/((1+2*x-sqrt(3))*sqrt(-4+16*x^4-16*x^2*sqrt(3)))",
	} {
		t.Run(input, func(t *testing.T) {
			core, err := integrateExprExactCore(input, "x", &IntegrateOptions{Verify: true}, NewStructuredTracer("x"))
			if err != nil {
				t.Fatal(err)
			}
			if core == nil || core.Result == nil || !core.Result.IsElementary {
				t.Fatalf("missing elementary quartic result: %#v", core)
			}
			if core.Verification == nil || !core.Verification.Valid {
				t.Fatalf("missing exact derivative certificate: %#v", core.Verification)
			}
			if len(core.Result.LogParts) != 1 || core.Result.LogParts[0].RootCoeffPoly == nil || core.Result.LogParts[0].RootCoeffPoly.String() != "(1/3)*z" {
				t.Fatalf("expected triple contact coefficient: %#v", core.Result.LogParts)
			}
		})
	}
}

func TestQQL7PublicIntegration(t *testing.T) {
	got, err := IntegrateString(qql7Input, "x")
	if err != nil {
		t.Fatal(err)
	}
	if got == "" || isNonElementaryOutputString(got) {
		t.Fatalf("wrong quartic result: %s", got)
	}
}

// Independently differentiate the user's real arctangent expression on both
// real components and off the real axis; principal sqrt sheets are preserved.
func TestQQL7ArctangentIdentity(t *testing.T) {
	s := complex(math.Sqrt(3), 0)
	b := 3 + 2*s
	for _, x := range []complex128{3, 4, -4, complex(.3, .7), complex(2, 1), complex(-2, -.4)} {
		m := x*x*x*x - 4*s*x*x - 4
		y := cmplx.Sqrt(m)
		n := (x + 1 + s) * (x + 1 + s)
		u := n / (cmplx.Sqrt(3*b) * y)
		up := (2*(x+1+s)*m - n*(4*x*x*x-8*s*x)/2) / (cmplx.Sqrt(3*b) * m * y)
		got := -cmplx.Sqrt(b) * up / (3 * (1 + u*u))
		want := (1 + x + s) / ((1 + x - s) * y)
		if cmplx.Abs(got-want) > 1e-11*(1+cmplx.Abs(want)) {
			t.Fatalf("x=%v: derivative %v, integrand %v", x, got, want)
		}
	}
}
