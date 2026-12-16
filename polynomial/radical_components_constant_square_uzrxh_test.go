package polynomial

import (
	"strings"
	"testing"
)

// RUBI 1.2.1.2 line 2406: b^2/(4c)+b*x+c*x^2 = (b+2*c*x)^2/(4c) is a square only up to the constant
// c, so the component split (Ferratica-8p61) saw an independent radical and the row read
// Undecided. The witness sqrt(c)*(b+2*c*x)/(2c) splits it into two components whose indicator
// (b+2*c*x)/sqrt(...) is RUBI's own (Ferratica-uzrxh).
func TestFunctionAlgebraComponentsConstantTimesSquare(t *testing.T) {
	for _, r := range []struct {
		integrand string
		params    []string
	}{
		{"1/((d+e*x)*sqrt(1/4*b^2/c+b*x+c*x^2))", []string{"b", "c", "d", "e"}},
		{"x/sqrt(1/4*b^2/c+b*x+c*x^2)", []string{"b", "c"}},
		{"sqrt(3*(a+b*x)^2/c)/(d+e*x)", []string{"a", "b", "c", "d", "e"}},
	} {
		got, err := IntegrateStringWithParams(r.integrand, "x", r.params)
		if err != nil {
			t.Fatalf("%s: %v", r.integrand, err)
		}
		if IsNoElementaryAnswerOutput(got) {
			t.Fatalf("%s: no answer: %s", r.integrand, got)
		}
		if !strings.Contains(got, "sqrt(") {
			t.Fatalf("%s: expected the radical carried in the answer, got %s", r.integrand, got)
		}
		if !RubiResultEquivalent(r.integrand, "x", got, "0") {
			t.Fatalf("%s: answer not certified: %s", r.integrand, got)
		}
		if RubiResultEquivalent(r.integrand, "x", "(101/100)*("+got+")", "0") {
			t.Fatalf("%s: tampered answer must not certify", r.integrand)
		}
	}
	// The witness itself.
	fb := NewFieldBuilderWithParams("x", []string{"b", "c"})
	rf, err := fb.BuildNormalized(mustParseForTest(t, "1/4*b^2/c+b*x+c*x^2"))
	if err != nil {
		t.Fatal(err)
	}
	w, ok := constantTimesSquareWitness(rf, "x")
	if !ok || !strings.Contains(formatExpr(w), "sqrt(") {
		t.Fatalf("witness: ok=%v %v", ok, w)
	}
	rf, err = fb.BuildNormalized(mustParseForTest(t, "b^2+2*b*c*x+c^2*x^2"))
	if err != nil {
		t.Fatal(err)
	}
	if _, ok := constantTimesSquareWitness(rf, "x"); ok {
		t.Fatalf("a perfect square is not this case")
	}
	rf, err = fb.BuildNormalized(mustParseForTest(t, "b+c*x^2"))
	if err != nil {
		t.Fatal(err)
	}
	if _, ok := constantTimesSquareWitness(rf, "x"); ok {
		t.Fatalf("an odd part mentioning x is not this case")
	}
}
