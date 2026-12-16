package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

// RUBI 1.2.1.3 (5+10*x+sqrt(35))/((2+3*x+5*x^2)*sqrt(1+2*x)): over Q(sqrt(35)) the Rothstein-Trager
// resultant is a perfect square, 6727*(z^2 - w)^2, which the squarefree decomposition over Q (sqrt(35)
// read as a free symbol) could not see, so the answer was a root sum over a quartic with doubled
// roots (Ferratica-uzrxh). Factoring over K gives the quadratic orbit, and the answer is
// equivalent to RUBI's arctan form.
func TestResidueReduceFactorsResultantOverNumberField(t *testing.T) {
	integrand := "(5+10*x+sqrt(35))/((2+3*x+5*x^2)*sqrt(1+2*x))"
	rubi := "-2*arctan((-sqrt(10+20*x)+sqrt(2+sqrt(35)))/sqrt(-2+sqrt(35)))*sqrt(10/(-2+sqrt(35)))+2*arctan((sqrt(10+20*x)+sqrt(2+sqrt(35)))/sqrt(-2+sqrt(35)))*sqrt(10/(-2+sqrt(35)))"
	got, err := IntegrateString(integrand, "x")
	if err != nil {
		t.Fatal(err)
	}
	if IsNoElementaryAnswerOutput(got) {
		t.Fatalf("no answer: %s", got)
	}
	if strings.Contains(got, "z^4") {
		t.Fatalf("the resultant must be factored over Q(sqrt(35)), got a quartic root sum: %s", got)
	}
	if !RubiResultEquivalent(integrand, "x", got, rubi) {
		t.Fatalf("answer not equivalent to RUBI's: %s", got)
	}
	if RubiResultEquivalent(integrand, "x", "(101/100)*("+got+")", rubi) {
		t.Fatalf("the tampered answer must not be equivalent")
	}
}

// Only a resultant with coefficients in Q(alpha) itself is factored over the number field. Over
// Q(params)(alpha) the number-field gcd and factorization ran unbudgeted: the izrbj family
// (c+d*x+...+i*x^6)/(a-b*x^4), with the constant i, did not finish in two hours in
// PolyGCDInNumberField on the Rothstein-Trager resultant. Such a resultant keeps the
// per-multiplicity path (CLAUDE.md §7 override, documented in residueFactorsOverNumberField).
func TestResidueFactorsOverNumberFieldRequiresNumericCoefficients(t *testing.T) {
	// sqrt(2) as the constant s (the parser reads a bare i as the imaginary literal).
	sv := NewPolyVar("s")
	sqrt2 := NewAlgebraicNumber(sv.Mul(sv).Add(NewPolyConst(big.NewRat(-2, 1))), sv, 0)
	if sqrt2 == nil {
		t.Fatal("could not build sqrt(2)")
	}
	field := &DifferentialField{ConstField: &ConstantFieldSpec{
		AlgebraicConstants: []*AlgebraicNumber{sqrt2},
	}}
	build := func(src string) *PolyOverField {
		t.Helper()
		expr := mustParseForTest(t, src)
		p, err := BuildPolyOverField(expr, "z")
		if err != nil || p == nil {
			t.Fatalf("BuildPolyOverField(%s): %v", src, err)
		}
		return normalizePolyOverFieldInput(p)
	}
	if factors, ok := residueFactorsOverNumberField(build("z^2 + a*s"), field, "z", nil); ok {
		t.Fatalf("a parametric resultant must keep the per-multiplicity path, got %d factors", len(factors))
	}
	if factors, ok := residueFactorsOverNumberField(build("z^2 + 2*a"), field, "z", nil); ok {
		t.Fatalf("a resultant without the constant must keep the per-multiplicity path, got %d factors", len(factors))
	}
	factors, ok := residueFactorsOverNumberField(build("s*z^2 - 2*s"), field, "z", nil)
	if !ok || len(factors) != 2 {
		t.Fatalf("s*(z^2-2) over Q(sqrt(2)): ok=%v, %d factors", ok, len(factors))
	}
	for _, f := range factors {
		if f.factor == nil || f.factor.Degree() != 1 || f.multiplicity != 1 {
			t.Fatalf("expected two simple linear factors over Q(sqrt(2)), got %+v", factors)
		}
	}
}
