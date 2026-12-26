package polynomial

import (
	"strings"
	"testing"

	"ferratica/ast"
)

func TestGroupTermsBySharedNestedCall(t *testing.T) {
	for _, tc := range []struct {
		expr string
		want []string
	}{
		// D(x*tan(u)) stays together, and the function of cosh(x)^2 is a group of its own.
		{"x*(1+tan(sinh(x)^2)^2)+cos(cosh(x)^2)+tan(sinh(x)^2)", []string{"x*(1+tan(sinh(x)^2)^2)+tan(sinh(x)^2)", "cos(cosh(x)^2)"}},
		// The third term links the first two groups.
		{"tan(sinh(x))+tan(cosh(x))+sin(sinh(x))*sin(cosh(x))", []string{"tan(sinh(x))+tan(cosh(x))+sin(sinh(x))*sin(cosh(x))"}},
		// Terms without a function of a function form one group.
		{"x+sin(exp(x))-cosh(x)", []string{"x-cosh(x)", "sin(exp(x))"}},
	} {
		var got []string
		for _, g := range groupTermsBySharedNestedCall(collectAddTerms(mustParseOrNil(tc.expr)), "x") {
			got = append(got, strings.TrimSpace(formatExpr(g)))
		}
		if len(got) != len(tc.want) {
			t.Errorf("%s: groups %q, want %q", tc.expr, got, tc.want)
			continue
		}
		for i, want := range tc.want {
			difference := &exactRationalReader{atoms: true}
			if !difference.isZero(ast.NewSub(mustParseOrNil(got[i]), mustParseOrNil(want))) {
				t.Errorf("%s: group %d is %s, want %s", tc.expr, i, got[i], want)
			}
		}
	}
}

// The arguments of tan and cos differ by a constant, so the whole integrand has tan(1/2) in its coefficients, and no
// single summand of D(x*tan(u)) is elementary.
func TestGroupedAdditiveSplitAnswers(t *testing.T) {
	for _, tc := range []struct{ f, want string }{
		{"2*x*(tan(sinh(x)^2)^2 + 1)*sinh(x)*cosh(x) + 2*cos(cosh(x)^2)*sinh(x)*cosh(x) + tan(sinh(x)^2)", "x*tan(sinh(x)^2) + sin(cosh(x)^2)"},
		{"2*x*(tan(cosh(x)^2)^2 + 1)*sinh(x)*cosh(x) + 2*cos(cosh(2*x))*sinh(2*x) + tan(cosh(x)^2)", "x*tan(cosh(x)^2) + sin(cosh(2*x))"},
	} {
		o := integrateHyperbolicForTest(t, tc.f)
		if o.Certificate == nil || !o.Certificate.Verified || !RubiResultEquivalent(tc.f, "x", o.Formatted, tc.want) {
			t.Errorf("%s: %s %s", tc.f, o.Semantics, o.Formatted)
		}
	}
}

func TestCheckedSplitBeforeCarrierAnswer(t *testing.T) {
	for _, f := range []string{
		"(1 - tanh(x)^2)*cos(tanh(x)) + cosh(x/2)/2",
		"-(1 - tanh(x)^2)*sin(tanh(x)) + sinh(x/2)/(2*cosh(x/2))",
		"-(-cot(cosh(x))^2 - 1)*sin(cosh(x))*sinh(x) - cos(cosh(x))*cot(cosh(x))*sinh(x)",
	} {
		o := integrateHyperbolicForTest(t, f)
		if outcomeHasNoAntiderivative(o) || o.Certificate == nil || !o.Certificate.Verified {
			t.Errorf("%s: %s %s", f, o.Semantics, o.Formatted)
		}
	}
}

func TestExactRootIdentity(t *testing.T) {
	for _, tc := range []struct {
		expr string
		zero bool
	}{
		{"cosh(x)^(3/2) - cosh(x)*sqrt(cosh(x))", true},
		{"x^(1/2)*x^(1/3) - x^(5/6)", true},
		{"1/sqrt(x) - x^(-1/2)", true},
		{"sqrt(x+sinh(x))^3 - (x+sinh(x))^(3/2)", true},
		{"cbrt(x)^2 - x^(2/3)", true},
		// The radicand is spelled in another order, and a root sits inside a root.
		{"(x+sinh(x))/sqrt(sinh(x)+x) - sqrt(sinh(x)+x)", true},
		{"sqrt(1+sqrt(x))^4 - 1 - 2*sqrt(x) - x", true},
		{"sqrt(1+1/x)^2 - (x+1)/x", true},
		// The denominator is 0.
		{"0/(sqrt(1+x)^2 - x - 1)", false},
		// True on part of the plane only: a principal root is not merged, split or extracted.
		{"sqrt(x^2) - x", false},
		{"sqrt(x*cosh(x)) - sqrt(x)*sqrt(cosh(x))", false},
		{"sqrt(1/x) - 1/sqrt(x)", false},
		{"(x^3)^(1/3) - x", false},
	} {
		if got := (&exactRationalReader{atoms: true}).isZeroOverRoots(mustParseOrNil(tc.expr)); got != tc.zero {
			t.Errorf("%s: zero = %v", tc.expr, got)
		}
	}
}
