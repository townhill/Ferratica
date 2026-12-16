package polynomial

import (
	"math/cmplx"
	"testing"
)

func TestComplexADAppellPrimitiveIdentity(t *testing.T) {
	for _, row := range []struct{ block, elementary string }{
		{"x^(1/2)*AppellF1(1/2,1/2,0,3/2,x,0)", "asin(sqrt(x))"},
		{"x^2*AppellF1(2,1,2,3,x/2,x)", "8*log(1-x)-8*log(1-x/2)+4/(1-x)-4"},
		{"(1+x^2)*x^2*AppellF1(2,1,2,3,x/2,x)", "(1+x^2)*(8*log(1-x)-8*log(1-x/2)+4/(1-x)-4)"},
	} {
		for _, x := range []complex128{0.2 + 0.1i, -0.7 + 0.2i, 0.999 + 0.002i} {
			bindings := map[string]complex128{"x": x}
			got, matched, err := cdAppellPrimitiveProduct(mustParseExpr(t, row.block), "x", bindings)
			want, wantErr := cdEval(mustParseExpr(t, row.elementary), "x", bindings)
			if !matched || err != nil || wantErr != nil {
				t.Fatalf("block evaluation unavailable: matched=%v, errors %v/%v", matched, err, wantErr)
			}
			if cmplx.Abs(got.d-want.d) > 1e-10*(1+cmplx.Abs(want.d)) || cmplx.Abs(got.v-want.v) > 1e-9*(1+cmplx.Abs(want.v)) {
				t.Errorf("Appell identity differs at %v for %s: %+v / %+v", x, row.block, got, want)
			}
			bad, matched, err := cdAppellPrimitiveProduct(mustParseExpr(t, "1.01*("+row.block+")"), "x", bindings)
			if !matched || err != nil || cmplx.Abs(bad.d-want.d) < 0.009*cmplx.Abs(want.d) {
				t.Error("block derivative hid an incorrect coefficient")
			}
		}
	}
}

func TestComplexADAppellPrimitiveDeclinesUnmatchedIdentities(t *testing.T) {
	for _, input := range []string{
		"x^2*AppellF1(2,1,2,4,x/2,x)",
		"x^3*AppellF1(2,1,2,3,x/2,x)",
		"x^2*AppellF1(2,1,2,3,x^2/2,x)",
		"x^2*AppellF1(2,1,2,3,sin(X)*x,x)",
	} {
		if _, matched, _ := cdAppellPrimitiveProduct(mustParseExpr(t, input), "x", map[string]complex128{"x": 0.2 + 0.1i}); matched {
			t.Errorf("nonidentity matched: %s", input)
		}
	}
}
