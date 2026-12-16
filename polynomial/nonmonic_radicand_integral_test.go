package polynomial

// End-to-end guard: a non-monic cubic radicand must not be reported as non-elementary.
//
// int x/((4-x^3)*sqrt(1-x^3)) dx has the closed form
//
//	-1/3*atanh((1+2^(1/3)*x)/sqrt(1-x^3))/2^(2/3) + 1/9*atanh(sqrt(1-x^3))/2^(2/3)
//	-1/3*arctan((1-2^(1/3)*x)*sqrt(3)/sqrt(1-x^3))/(2^(2/3)*sqrt(3))
//	+1/3*arctan(sqrt(1-x^3)/sqrt(3))/(2^(2/3)*sqrt(3))
//
// (Rubi, Welz problems). The engine returned "Non-elementary integral" purely because the
// Weierstrass model builder required a monic radicand and 1 - x^3 has leading coefficient -1.
// That is a FALSE mathematical claim, not a decline, which is why this is guarded end to end
// and not only at the model-builder unit level.
//
// The produced answer was checked independently by differentiating it at several points and
// comparing against the integrand; agreement was exact to ~1e-16 relative. It is not asserted
// here because the repository's complex-AD verifier has no support for the omega(n,k) root
// notation these answers are rendered in, so no in-repo helper can currently evaluate them.

import (
	"strings"
	"testing"
	"time"
)

func TestNonMonicRadicandIsNotFalselyNonElementary(t *testing.T) {
	const integrand = "x/((4-x^3)*sqrt(1-x^3))"
	got := integrateOrTimeout(t, integrand, "x", 2*time.Minute)
	if strings.TrimSpace(got) == "" {
		t.Fatal("empty antiderivative")
	}
	if IsNoElementaryAnswerOutput(got) {
		t.Fatalf("non-monic radicand 1-x^3 wrongly declined as non-elementary.\n"+
			"The curve y^2 = 1-x^3 is isomorphic to Y^2 = X^3+1 under X=-x, Y=-y; a closed form exists.\n"+
			"got: %s", got)
	}
}

// TestMonicRadicandUnchanged pins the mirror-image monic case, which must be untouched by the
// non-monic normalisation (coordScale = 1 there, so every coordinate map is the identity).
func TestMonicRadicandUnchanged(t *testing.T) {
	for _, integrand := range []string{
		"x/((4+x^3)*sqrt(1+x^3))",
		"x/((8+x^3)*sqrt(-1+x^3))",
	} {
		got := integrateOrTimeout(t, integrand, "x", 2*time.Minute)
		if IsNoElementaryAnswerOutput(got) {
			t.Errorf("%s: monic radicand regressed to non-elementary: %s", integrand, got)
		}
	}
}
