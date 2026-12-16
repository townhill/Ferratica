package polynomial

import (
	"fmt"
	"math/big"
	"testing"
)

// The residue power descent (residue_power_descent.go): when a/den over a hyperexponential t
// lies in k(t^n), ResidueReduce runs over k(t^n) and lifts the log arguments back. RUBI 6.1.7
// 1/(a+b*sinh(x)^8) (batch 16): the degree-16 denominator is a polynomial in t^2, so the PRS over
// k(t) is abnormal at every step and both subresultant presentations tripped their guards.

func powerDescentExpDerivation(eta *RationalFunc) *DiffOperator {
	return &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x":  NewRationalOne(),
			"t1": eta.Mul(NewRationalFunc(newPolyVarExp("t1", 1), polyOne)),
		},
		ConstantVars: map[string]bool{},
	}
}

func powerDescentPoly(coeffs map[int]int64) *PolyOverField {
	p := NewPolyOverFieldZero()
	for exp, c := range coeffs {
		p = p.Add(NewPolyOverFieldMonomial("t1", NewRationalConst(big.NewRat(c, 1)), exp))
	}
	return normalizePolyOverFieldInput(p)
}

func powerDescentExponents(p *PolyOverField) string {
	var exps []int
	for term := normalizePolyOverFieldInput(p).Head; term != nil; term = term.Next {
		exps = append(exps, term.Exp)
	}
	return fmt.Sprint(exps)
}

func powerDescentResidueCount(parts []LogPart) int {
	n := 0
	for _, lp := range parts {
		n += lp.CoeffPoly.Degree()
	}
	return n
}

func TestHyperexponentialRatio(t *testing.T) {
	one := NewRationalOne()
	if eta, ok := hyperexponentialRatio(powerDescentExpDerivation(one), "t1"); !ok || eta.String() != "1" {
		t.Fatalf("D(t1) = t1: eta = %v, ok = %v", eta, ok)
	}
	twoX := NewRationalFunc(NewPolyVar("x").Mul(NewPolyConst(big.NewRat(2, 1))), polyOne)
	if eta, ok := hyperexponentialRatio(powerDescentExpDerivation(twoX), "t1"); !ok || eta.String() != "2*x" {
		t.Fatalf("D(t1) = 2*x*t1: eta = %v, ok = %v", eta, ok)
	}
	// A primitive monomial (D(t1) = 1/x, the logarithm) is not hyperexponential.
	primitive := &DiffOperator{VarDeriv: map[string]*RationalFunc{
		"x":  one,
		"t1": NewRationalFunc(polyOne, NewPolyVar("x")),
	}}
	if _, ok := hyperexponentialRatio(primitive, "t1"); ok {
		t.Fatal("D(t1) = 1/x was read as hyperexponential")
	}
	// D(t1) = t1^2 is not eta*t1 with eta free of t1.
	square := &DiffOperator{VarDeriv: map[string]*RationalFunc{
		"x":  one,
		"t1": NewRationalFunc(newPolyVarExp("t1", 2), polyOne),
	}}
	if _, ok := hyperexponentialRatio(square, "t1"); ok {
		t.Fatal("D(t1) = t1^2 was read as hyperexponential")
	}
	if _, ok := hyperexponentialRatio(powerDescentExpDerivation(one), "t2"); ok {
		t.Fatal("a variable without a derivative was read as hyperexponential")
	}
}

func TestPolyOverFieldExponentGCDAndScaling(t *testing.T) {
	den := powerDescentPoly(map[int]int64{16: 1, 8: 6, 0: 1})
	a := powerDescentPoly(map[int]int64{4: 3})
	if g := polyOverFieldExponentGCD(a, polyOverFieldExponentGCD(den, 0)); g != 4 {
		t.Fatalf("gcd of exponents {16, 8} and {4} = %d, want 4", g)
	}
	odd := powerDescentPoly(map[int]int64{3: 1, 0: 2})
	if g := polyOverFieldExponentGCD(odd, polyOverFieldExponentGCD(den, 0)); g != 1 {
		t.Fatalf("gcd of exponents {16, 8} and {3} = %d, want 1", g)
	}
	if g := polyOverFieldExponentGCD(NewPolyOverFieldConst(NewRationalOne()), 0); g != 0 {
		t.Fatalf("a constant has no exponents: gcd = %d, want 0", g)
	}

	down, err := polyOverFieldScaleExponents(den, 1, 4)
	if err != nil {
		t.Fatal(err)
	}
	if got := powerDescentExponents(down); got != "[4 2]" {
		t.Fatalf("exponents after dividing by 4: %s, want [4 2]", got)
	}
	if down.Const == nil || down.Const.String() != "1" {
		t.Fatalf("the constant term was lost: %v", down.Const)
	}
	up, err := polyOverFieldScaleExponents(down, 4, 1)
	if err != nil {
		t.Fatal(err)
	}
	if up.String() != den.String() {
		t.Fatalf("lifting undoes descending: %s vs %s", up, den)
	}
	if _, err := polyOverFieldScaleExponents(odd, 1, 2); err == nil {
		t.Fatal("dividing the exponent 3 by 2 must fail")
	}
	if _, err := polyOverFieldScaleExponents(den, 0, 1); err == nil {
		t.Fatal("a zero factor must fail")
	}
}

// 1/(2+sinh(x)^2) with t1 = exp(x): den = t1^4 + 6*t1^2 + 1, a = 4*t1^2, D(t1) = t1. The descent
// runs over theta = t1^2 with D(theta) = 2*theta; the lifted log part must be exactly the log part
// of a/den over k(t1) (verifyResidueLogParts), with arguments in t1^2 only, and the direct
// computation over k(t1) must certify too and find the same residues.
func TestResidueReducePowerDescentMatchesDirectComputation(t *testing.T) {
	D := powerDescentExpDerivation(NewRationalOne())
	den := powerDescentPoly(map[int]int64{4: 1, 2: 6, 0: 1})
	a := powerDescentPoly(map[int]int64{2: 4})
	zVar := generateUniqueVarName(a, den, "z")

	parts, elementary, err := ResidueReduce(a, den, D)
	if err != nil {
		t.Fatalf("descended ResidueReduce: %v", err)
	}
	if !elementary {
		t.Fatal("descended ResidueReduce: the residues are constants, so the log part is elementary")
	}
	if len(parts) == 0 {
		t.Fatal("descended ResidueReduce returned no log part")
	}
	for _, lp := range parts {
		for term := normalizePolyOverFieldInput(lp.ArgPoly).Head; term != nil; term = term.Next {
			if term.Exp%2 != 0 {
				t.Fatalf("a lifted log argument has the odd exponent %d: %s", term.Exp, lp.ArgPoly)
			}
		}
	}
	if err := verifyResidueLogParts(a, den, D, zVar, parts, nil); err != nil {
		t.Fatalf("the lifted log part does not differentiate to a/den: %v", err)
	}

	residuePowerDescentDisabled = true
	defer func() { residuePowerDescentDisabled = false }()
	directParts, directElementary, err := ResidueReduce(a, den, D)
	if err != nil {
		t.Fatalf("direct ResidueReduce: %v", err)
	}
	if directElementary != elementary {
		t.Fatalf("elementary verdicts differ: descent %v, direct %v", elementary, directElementary)
	}
	if err := verifyResidueLogParts(a, den, D, zVar, directParts, nil); err != nil {
		t.Fatalf("the direct log part does not differentiate to a/den: %v", err)
	}
	if got, want := powerDescentResidueCount(parts), powerDescentResidueCount(directParts); got != want {
		t.Fatalf("residue counts differ: descent %d, direct %d", got, want)
	}
}

// The descent must not change anything outside its hypotheses: a primitive t (k(t^n) is not a
// differential subfield), an odd denominator, an odd numerator over an even denominator.
func TestResidueReducePowerDescentDoesNotApply(t *testing.T) {
	one := NewRationalOne()
	primitive := &DiffOperator{VarDeriv: map[string]*RationalFunc{
		"x":  one,
		"t1": NewRationalFunc(polyOne, NewPolyVar("x")),
	}}
	hyperexp := powerDescentExpDerivation(one)
	evenDen := powerDescentPoly(map[int]int64{4: 1, 0: 1})
	evenA := powerDescentPoly(map[int]int64{2: 1})
	for _, tc := range []struct {
		name   string
		a, den *PolyOverField
		D      *DiffOperator
	}{
		{"primitive t", evenA, evenDen, primitive},
		{"odd denominator", evenA, powerDescentPoly(map[int]int64{3: 1, 0: 1}), hyperexp},
		{"odd numerator", powerDescentPoly(map[int]int64{1: 1}), evenDen, hyperexp},
		{"gcd 1", powerDescentPoly(map[int]int64{1: 2}), powerDescentPoly(map[int]int64{2: 1, 0: -1}), hyperexp},
	} {
		_, _, applied, err := residueReduceByPowerDescent(tc.a, tc.den, tc.D, nil, nil, NoOpTracer{}, nil)
		if applied || err != nil {
			t.Fatalf("%s: applied = %v, err = %v", tc.name, applied, err)
		}
	}
}

// Over k(t^3): 1/(1+t1^3) has the residue -1/3 at the root of theta + 1 (theta = t1^3, D(theta) =
// 3*theta), and the lifted argument is in t1^3. Whole-integral check: the antiderivative of
// 1/(1+exp(x)^3) is x - log(1+exp(x)^3)/3.
func TestResidueReducePowerDescentCubic(t *testing.T) {
	D := powerDescentExpDerivation(NewRationalOne())
	den := powerDescentPoly(map[int]int64{3: 1, 0: 1})
	a := NewPolyOverFieldConst(NewRationalOne())
	zVar := generateUniqueVarName(a, den, "z")
	parts, elementary, err := ResidueReduce(a, den, D)
	if err != nil {
		t.Fatal(err)
	}
	if !elementary || len(parts) != 1 {
		t.Fatalf("elementary = %v, parts = %v", elementary, parts)
	}
	if err := verifyResidueLogParts(a, den, D, zVar, parts, nil); err != nil {
		t.Fatalf("the lifted log part does not differentiate to a/den: %v", err)
	}
	if got := powerDescentExponents(parts[0].ArgPoly); got != "[3]" {
		t.Fatalf("lifted argument exponents %s, want [3]: %s", got, parts[0].ArgPoly)
	}

	result, err := IntegrateString("1/(1+exp(x)^3)", "x")
	if err != nil {
		t.Fatal(err)
	}
	if !RubiResultEquivalent("1/(1+exp(x)^3)", "x", result, "x-1/3*log(1+exp(x)^3)") {
		t.Fatalf("1/(1+exp(x)^3): got %s", result)
	}
}
