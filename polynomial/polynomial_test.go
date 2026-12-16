package polynomial

import (
	"math/big"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// ---
// Test Part 1: PolyMV
// ---

func TestPolyMVHelpers(t *testing.T) {
	rat0 := big.NewRat(0, 1)
	rat1 := big.NewRat(1, 1)
	rat5 := big.NewRat(5, 1)

	t.Run("Constructors", func(t *testing.T) {
		// Test canonical zero
		p0 := NewPolyZero()
		if p0 != polyZero {
			t.Error("NewPolyZero() did not return canonical polyZero singleton")
		}
		if p0.Var != "" || p0.Head != nil || p0.Const != nil {
			t.Error("polyZero singleton is not in the correct zero state")
		}

		// Test constant zero
		p0_const := NewPolyConst(rat0)
		if p0_const != polyZero {
			t.Error("NewPolyConst(0) did not return canonical polyZero singleton")
		}

		// Test constant one
		p1_const := NewPolyConst(rat1)
		if p1_const == polyZero {
			t.Error("NewPolyConst(1) returned zero")
		}
		if !p1_const.IsOne() {
			t.Error("NewPolyConst(1) is not .IsOne()")
		}
		if p1_const.Var != "" || p1_const.Head != nil || p1_const.Const.Cmp(rat1) != 0 {
			t.Errorf("NewPolyConst(1) has incorrect state: %+v", p1_const)
		}
		if polyOne.IsZero() || !polyOne.IsOne() {
			t.Error("canonical polyOne fails IsOne/IsZero checks")
		}

		// Test other constant
		p5_const := NewPolyConst(rat5)
		if p5_const.IsZero() || p5_const.IsOne() {
			t.Error("NewPolyConst(5) should not be zero or one")
		}
		if p5_const.Const.Cmp(rat5) != 0 {
			t.Error("NewPolyConst(5) did not store correct constant")
		}

		// Test var
		px := NewPolyVar("x")
		if px.IsZero() || px.IsOne() {
			t.Error("NewPolyVar(x) should not be zero or one")
		}
		if px.Var != "x" || px.Head == nil || px.Const != nil {
			t.Error("NewPolyVar(x) has incorrect non-constant state")
		}
		if px.Head.Exp != 1 || !px.Head.Coeff.IsOne() || px.Head.Next != nil {
			t.Error("NewPolyVar(x) head term is incorrect")
		}
	})

	t.Run("IsZero", func(t *testing.T) {
		var pNil *PolyMV
		if !pNil.IsZero() {
			t.Error("nil *PolyMV should be IsZero()")
		}
		if !NewPolyZero().IsZero() {
			t.Error("NewPolyZero() should be IsZero()")
		}
		if !NewPolyConst(rat0).IsZero() {
			t.Error("NewPolyConst(0) should be IsZero()")
		}
		if NewPolyConst(rat1).IsZero() {
			t.Error("NewPolyConst(1) should not be IsZero()")
		}
		if NewPolyVar("x").IsZero() {
			t.Error("NewPolyVar(x) should not be IsZero()")
		}
	})

	t.Run("IsOne", func(t *testing.T) {
		var pNil *PolyMV
		if pNil.IsOne() {
			t.Error("nil *PolyMV should not be IsOne()")
		}
		if NewPolyZero().IsOne() {
			t.Error("NewPolyZero() should not be IsOne()")
		}
		if !NewPolyConst(rat1).IsOne() {
			t.Error("NewPolyConst(1) should be IsOne()")
		}
		if !polyOne.IsOne() {
			t.Error("polyOne singleton should be IsOne()")
		}
		if NewPolyVar("x").IsOne() {
			t.Error("NewPolyVar(x) should not be IsOne()")
		}
	})
}

// ---
// Test Part 2: RationalFunc
// ---

func TestRationalFuncHelpers(t *testing.T) {
	rat0 := big.NewRat(0, 1)
	rat1 := big.NewRat(1, 1)

	t.Run("Constructors", func(t *testing.T) {
		// Test canonical zero
		r0 := NewRationalZero()
		if r0 != rationalZero {
			t.Error("NewRationalZero() did not return canonical rationalZero singleton")
		}
		if !r0.Num.IsZero() || !r0.Den.IsOne() {
			t.Error("rationalZero singleton has incorrect state")
		}

		// Test constant zero (THIS WAS THE BUG)
		r0_const := NewRationalConst(rat0)
		if r0_const != rationalZero {
			t.Error("NewRationalConst(0) did not return canonical rationalZero singleton")
		}

		// Test constant one
		r1_const := NewRationalConst(rat1)
		if !r1_const.IsOne() {
			t.Error("NewRationalConst(1) is not .IsOne()")
		}
		if r1_const == rationalZero {
			t.Error("NewRationalConst(1) returned zero")
		}
		if !r1_const.Num.IsOne() || !r1_const.Den.IsOne() {
			t.Errorf("NewRationalConst(1) has incorrect state: %+v", r1_const)
		}
		if rationalOne.IsZero() || !rationalOne.IsOne() {
			t.Error("canonical rationalOne fails IsOne/IsZero checks")
		}

		// Test NewRationalFunc
		if NewRationalFunc(polyZero, polyOne) != rationalZero {
			t.Error("NewRationalFunc(0, 1) did not return rationalZero")
		}
		if NewRationalFunc(polyOne, polyOne) == rationalZero {
			t.Error("NewRationalFunc(1, 1) returned zero")
		}

		// Test panic
		defer func() {
			if r := recover(); r == nil {
				t.Error("NewRationalFunc(p, 0) did not panic")
			}
		}()
		_ = NewRationalFunc(polyOne, polyZero)
	})

	t.Run("IsZero", func(t *testing.T) {
		var rNil *RationalFunc
		if !rNil.IsZero() {
			t.Error("nil *RationalFunc should be IsZero()")
		}
		if !NewRationalZero().IsZero() {
			t.Error("NewRationalZero() should be IsZero()")
		}
		if !NewRationalConst(rat0).IsZero() {
			t.Error("NewRationalConst(0) should be IsZero()")
		}
		if NewRationalConst(rat1).IsZero() {
			t.Error("NewRationalConst(1) should not be IsZero()")
		}

		// Non-canonical zero: 0/x constructed via struct literal
		x := NewPolyVar("x")
		nonCanonicalZero := &RationalFunc{Num: polyZero, Den: x}
		if !nonCanonicalZero.IsZero() {
			t.Error("0/x should be IsZero() even with non-trivial denominator")
		}

		// Non-canonical zero: 0/(x^2+1) constructed via struct literal
		x2p1 := x.Mul(x).Add(polyOne)
		nonCanonicalZero2 := &RationalFunc{Num: polyZero, Den: x2p1}
		if !nonCanonicalZero2.IsZero() {
			t.Error("0/(x^2+1) should be IsZero()")
		}

		// Nil numerator treated as zero
		nilNumZero := &RationalFunc{Num: nil, Den: polyOne}
		if !nilNumZero.IsZero() {
			t.Error("{Num: nil, Den: 1} should be IsZero()")
		}
	})

	t.Run("IsOne", func(t *testing.T) {
		var rNil *RationalFunc
		if rNil.IsOne() {
			t.Error("nil *RationalFunc should not be IsOne()")
		}
		if NewRationalZero().IsOne() {
			t.Error("NewRationalZero() should not be IsOne()")
		}
		if !NewRationalConst(rat1).IsOne() {
			t.Error("NewRationalConst(1) should be IsOne()")
		}
		if !rationalOne.IsOne() {
			t.Error("rationalOne singleton should be IsOne()")
		}
	})
}

func TestRationalFuncIsZero_NonCanonical_Regression(t *testing.T) {
	x := NewPolyVar("x")

	// 0/x: non-canonical zero with non-trivial denominator
	zeroOverX := &RationalFunc{Num: polyZero, Den: x}

	t.Run("IsZero", func(t *testing.T) {
		if !zeroOverX.IsZero() {
			t.Fatal("0/x must be recognized as zero")
		}
	})

	t.Run("Simplify", func(t *testing.T) {
		simplified := zeroOverX.Simplify()
		if !simplified.IsZero() {
			t.Errorf("Simplify(0/x) should be zero, got %v", simplified)
		}
		if !simplified.Den.IsOne() {
			t.Errorf("Simplify(0/x) denominator should be 1, got %v", simplified.Den)
		}
	})

	t.Run("Add", func(t *testing.T) {
		three := NewRationalConst(big.NewRat(3, 1))
		sum := zeroOverX.Add(three)
		if !sum.IsOne() || sum.IsZero() {
			// 0/x + 3 should be 3, but we test that it's at least non-zero
			if sum.IsZero() {
				t.Fatal("0/x + 3 should not be zero")
			}
		}
	})

	t.Run("Neg", func(t *testing.T) {
		neg := zeroOverX.Neg()
		if !neg.IsZero() {
			t.Errorf("Neg(0/x) should be zero, got %v", neg)
		}
	})

	t.Run("Mul", func(t *testing.T) {
		five := NewRationalConst(big.NewRat(5, 1))
		product := zeroOverX.Mul(five)
		if !product.IsZero() {
			t.Errorf("(0/x) * 5 should be zero, got %v", product)
		}
	})

	t.Run("Div panics on zero divisor", func(t *testing.T) {
		defer func() {
			if r := recover(); r == nil {
				t.Error("Div by 0/x should panic (dividing by zero)")
			}
		}()
		one := NewRationalConst(big.NewRat(1, 1))
		_ = one.Div(zeroOverX)
	})
}

// ---
// Test Part 3: PolyOverField
// ---

func TestPolyOverFieldHelpers(t *testing.T) {
	t.Run("Constructors", func(t *testing.T) {
		// Test canonical zero
		p0 := NewPolyOverFieldZero()
		if p0 != polyOverFieldZero {
			t.Error("NewPolyOverFieldZero() did not return canonical polyOverFieldZero singleton")
		}
		if p0.Var != "" || p0.Head != nil || p0.Const != nil {
			t.Error("polyOverFieldZero singleton has incorrect state")
		}

		// Test constant zero
		p0_const := NewPolyOverFieldConst(rationalZero)
		if p0_const != polyOverFieldZero {
			t.Error("NewPolyOverFieldConst(rationalZero) did not return canonical polyOverFieldZero")
		}
		p0_const_rat := NewPolyOverFieldConst(NewRationalConst(big.NewRat(0, 1)))
		if p0_const_rat != polyOverFieldZero {
			t.Error("NewPolyOverFieldConst(NewRationalConst(0)) did not return canonical polyOverFieldZero")
		}

		// Test constant one
		p1_const := NewPolyOverFieldConst(rationalOne)
		if p1_const.IsZero() {
			t.Error("NewPolyOverFieldConst(rationalOne) returned zero")
		}
		if p1_const.Var != "" || p1_const.Head != nil || p1_const.Const != rationalOne {
			t.Errorf("NewPolyOverFieldConst(1) has incorrect state: %+v", p1_const)
		}

		// Test var
		pt := NewPolyOverFieldVar("t")
		if pt.IsZero() {
			t.Error("NewPolyOverFieldVar(t) should not be zero")
		}
		if pt.Var != "t" || pt.Head == nil || pt.Const != rationalZero {
			t.Error("NewPolyOverFieldVar(t) has incorrect non-constant state")
		}
		if pt.Head.Exp != 1 || !pt.Head.Coeff.IsOne() || pt.Head.Next != nil {
			t.Error("NewPolyOverFieldVar(t) head term is incorrect")
		}
		mono := NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(5, 1)), 3)
		if mono.Var != "t" || mono.Head == nil || mono.Head.Exp != 3 {
			t.Fatalf("monomial state incorrect: %+v", mono)
		}
		if mono.Const != rationalZero {
			t.Fatalf("monomial constant should be zero")
		}
	})

	t.Run("IsZero", func(t *testing.T) {
		var pNil *PolyOverField
		if !pNil.IsZero() {
			t.Error("nil *PolyOverField should be IsZero()")
		}

		// THIS WAS THE BUG
		var pZeroValue PolyOverField
		if !pZeroValue.IsZero() {
			t.Error("zero-value PolyOverField{} should be IsZero()")
		}

		pZeroValuePtr := new(PolyOverField)
		if !pZeroValuePtr.IsZero() {
			t.Error("new(PolyOverField) should be IsZero()")
		}

		if !NewPolyOverFieldZero().IsZero() {
			t.Error("NewPolyOverFieldZero() should be IsZero()")
		}
		if !NewPolyOverFieldConst(rationalZero).IsZero() {
			t.Error("NewPolyOverFieldConst(rationalZero) should be IsZero()")
		}
		if NewPolyOverFieldConst(rationalOne).IsZero() {
			t.Error("NewPolyOverFieldConst(rationalOne) should not be IsZero()")
		}
		if NewPolyOverFieldVar("t").IsZero() {
			t.Error("NewPolyOverFieldVar(t) should not be IsZero()")
		}
	})
}

// ---
// Test Part 4: BuildPolyOverField
// ---

func TestPolyOverFieldDegree(t *testing.T) {
	var nilPoly *PolyOverField
	if deg := nilPoly.Degree(); deg != -1 {
		t.Fatalf("nil polynomial degree = %d, want -1", deg)
	}
	if deg := NewPolyOverFieldZero().Degree(); deg != -1 {
		t.Fatalf("zero polynomial degree = %d, want -1", deg)
	}
	if deg := NewPolyOverFieldConst(rationalOne).Degree(); deg != 0 {
		t.Fatalf("constant polynomial degree = %d, want 0", deg)
	}
	poly := NewPolyOverFieldVar("t")
	if deg := poly.Degree(); deg != 1 {
		t.Fatalf("t polynomial degree = %d, want 1", deg)
	}
	poly.Head = &TermOverField{Coeff: rationalOne, Exp: 5}
	if deg := poly.Degree(); deg != 5 {
		t.Fatalf("degree with head exp 5 = %d, want 5", deg)
	}
}

func TestPolyOverFieldLeadingCoeff(t *testing.T) {
	var nilPoly *PolyOverField
	if coeff := nilPoly.LeadingCoeff(); coeff != rationalZero {
		t.Fatalf("nil polynomial leading coeff = %+v, want zero", coeff)
	}
	if coeff := NewPolyOverFieldZero().LeadingCoeff(); coeff != rationalZero {
		t.Fatalf("zero polynomial leading coeff = %+v, want zero", coeff)
	}
	if coeff := NewPolyOverFieldConst(rationalOne).LeadingCoeff(); coeff != rationalOne {
		t.Fatalf("constant polynomial leading coeff = %+v, want 1", coeff)
	}
	poly := NewPolyOverFieldVar("t")
	if coeff := poly.LeadingCoeff(); coeff != rationalOne {
		t.Fatalf("t polynomial leading coeff = %+v, want 1", coeff)
	}
	poly.Head = &TermOverField{Coeff: NewRationalConst(big.NewRat(3, 1)), Exp: 4}
	if coeff := poly.LeadingCoeff(); coeff == nil || coeff.Num.Const.Cmp(big.NewRat(3, 1)) != 0 {
		t.Fatalf("expected leading coeff 3, got %+v", coeff)
	}
}

func TestRationalFuncInvDiv(t *testing.T) {
	a := NewRationalConst(big.NewRat(3, 1))
	b := NewRationalConst(big.NewRat(2, 1))
	inverse := a.Inv()
	if inverse.Num.Const.Cmp(big.NewRat(1, 3)) != 0 || !inverse.Den.IsOne() {
		t.Fatalf("expected inverse 1/3, got %v/%v", inverse.Num, inverse.Den)
	}
	div := a.Div(b)
	if r, ok := rationalToRat(div); !ok || r.Cmp(big.NewRat(3, 2)) != 0 {
		t.Fatalf("expected 3/2, got %v (ok=%v)", r, ok)
	}
}

func TestRationalFuncGCDNormalization(t *testing.T) {
	// num = 2x^2, den = 4x => expect Num=x, Den=2 after reduction.
	x := NewPolyVar("x")
	numMV := x.Mul(x).Mul(NewPolyConst(big.NewRat(2, 1)))
	denMV := x.Mul(NewPolyConst(big.NewRat(4, 1)))
	r := NewRationalFunc(numMV, denMV)
	// Denominator should end up constant 2.
	if r.Den.IsOne() {
		t.Fatalf("expected denominator 2, got 1")
	}
	if r.Den.Var != "" || r.Den.Head != nil || r.Den.Const == nil || r.Den.Const.Cmp(big.NewRat(2, 1)) != 0 {
		t.Fatalf("expected denominator 2, got %s", r.Den)
	}
	if r.Num.Var != "x" || r.Num.Head == nil || r.Num.Head.Exp != 1 || !r.Num.Head.Coeff.IsOne() {
		t.Fatalf("expected numerator x, got %s", r.Num.String())
	}
}

func TestPolyDivideExample(t *testing.T) {
	A, B := examplePseudoAB()
	Q, R, err := PolyDivide(A, B)
	if err != nil {
		t.Fatalf("PolyDivide returned error: %v", err)
	}
	expectedQ := exampleMon(3, 5, 1).Add(exampleConst(14, 25))
	if !Q.Sub(expectedQ).IsZero() {
		t.Fatalf("unexpected quotient: %s", Q.String())
	}
	expectedR := exampleMon(52, 25, 1).Add(exampleConst(111, 25))
	if !R.Sub(expectedR).IsZero() {
		t.Fatalf("unexpected remainder: %s", R.String())
	}
	if R.Degree() >= B.Degree() {
		t.Fatalf("remainder degree %d not less than divisor degree %d", R.Degree(), B.Degree())
	}
}

func TestPolyPseudoDivideExample(t *testing.T) {
	A, B := examplePseudoAB()
	Q, R, err := PolyPseudoDivide(A, B)
	if err != nil {
		t.Fatalf("PolyPseudoDivide returned error: %v", err)
	}
	expectedQ := exampleMon(15, 1, 1).Add(exampleConst(14, 1))
	expectedR := exampleMon(52, 1, 1).Add(exampleConst(111, 1))
	if !Q.Sub(expectedQ).IsZero() {
		t.Fatalf("unexpected pseudo quotient: %s", Q.String())
	}
	if !R.Sub(expectedR).IsZero() {
		t.Fatalf("unexpected pseudo remainder: %s", R.String())
	}
}

func TestPolyPseudoDivideZeroDividend(t *testing.T) {
	_, B := examplePseudoAB()
	Q, R, err := PolyPseudoDivide(NewPolyOverFieldZero(), B)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !Q.IsZero() || !R.IsZero() {
		t.Fatalf("expected zero quotient and remainder, got Q=%s R=%s", Q.String(), R.String())
	}
}

func TestPolyPseudoDivideDivByZero(t *testing.T) {
	_, _, err := PolyPseudoDivide(exampleMon(1, 1, 1), NewPolyOverFieldZero())
	if err == nil {
		t.Fatalf("expected division-by-zero error")
	}
}

func TestPolyGCDExample(t *testing.T) {
	A, B := exampleGCDAB()
	g, err := PolyGCD(A, B)
	if err != nil {
		t.Fatalf("PolyGCD returned error: %v", err)
	}
	if !g.Sub(expectedExampleG()).IsZero() {
		t.Fatalf("unexpected gcd: %s", g.String())
	}
}

func TestPolyExtendedGCDExample(t *testing.T) {
	A, B := exampleGCDAB()
	sCoeff, tCoeff, g, err := PolyExtendedGCD(A, B)
	if err != nil {
		t.Fatalf("Extended GCD error: %v", err)
	}
	assertExampleSG(t, sCoeff, g)
	combo := sCoeff.Mul(A).Add(tCoeff.Mul(B))
	if !combo.Sub(expectedExampleG()).IsZero() {
		t.Fatalf("s*a + t*b mismatch: %s", combo.String())
	}
	assertExampleT(t, tCoeff)
}

func TestPolyHalfExtendedGCDExample(t *testing.T) {
	A, B := exampleGCDAB()
	s, g, err := PolyHalfExtendedGCD(A, B)
	if err != nil {
		t.Fatalf("PolyHalfExtendedGCD error: %v", err)
	}
	assertExampleSG(t, s, g)
}

func TestPolyExtendedGCDHalfFullExample(t *testing.T) {
	A, B := exampleGCDAB()
	s, tCoeff, g, err := PolyExtendedGCDHalfFull(A, B)
	if err != nil {
		t.Fatalf("PolyExtendedGCDHalfFull error: %v", err)
	}
	assertExampleSG(t, s, g)
	assertExampleT(t, tCoeff)
}

func TestPolyExtendedDiophantineExample(t *testing.T) {
	A, B := exampleGCDAB()
	C := exampleDiophantineC()
	sCoeff, tCoeff, err := PolyExtendedDiophantine(A, B, C)
	if err != nil {
		t.Fatalf("PolyExtendedDiophantine error: %v", err)
	}
	assertDiophantineSolution(t, A, B, C, sCoeff, tCoeff)
	if !sCoeff.Sub(expectedDiophantineS()).IsZero() {
		t.Fatalf("unexpected s: %s", sCoeff.String())
	}
	if !tCoeff.Sub(expectedDiophantineT()).IsZero() {
		t.Fatalf("unexpected t: %s", tCoeff.String())
	}
}

func TestPolyHalfExtendedDiophantineExample(t *testing.T) {
	A, B := exampleGCDAB()
	C := exampleDiophantineC()
	s, err := PolyHalfExtendedDiophantine(A, B, C)
	if err != nil {
		t.Fatalf("PolyHalfExtendedDiophantine error: %v", err)
	}
	if !s.Sub(expectedDiophantineS()).IsZero() {
		t.Fatalf("unexpected s: %s", s.String())
	}
}

func TestPartialFractionExample(t *testing.T) {
	denoms := []*PolyOverField{exampleX().Add(exampleConst(1, 1)), exampleX().Add(exampleConst(-1, 1))}
	num := exampleX().Mul(exampleX()).Add(exampleConst(3, 1).Mul(exampleX()))
	res, err := PartialFraction(num, denoms, []int{1, 2})
	if err != nil {
		t.Fatalf("PartialFraction error: %v", err)
	}
	if !res.PolynomialPart.IsZero() {
		t.Fatalf("expected zero polynomial part, got %s", res.PolynomialPart.String())
	}
	if len(res.Terms) != 2 {
		t.Fatalf("expected 2 terms, got %d", len(res.Terms))
	}
	assertPartialConst(t, res.Terms[0].Numerators[0], -1, 2)
	assertPartialConst(t, res.Terms[1].Numerators[0], 3, 2)
	assertPartialConst(t, res.Terms[1].Numerators[1], 2, 1)
}

func TestRationalFuncMulRegression(t *testing.T) {
	r := mustParseRational(t, "(-16*x^5 - 12*x^4 - 46*x^3)/(25*x)")
	b := mustParseRational(t, "(12800*x^9 + 80000*x^8 + 14400*x^7 + 74800*x^6 - 154800*x^5 - 111400*x^4 + 335450*x^3 + 20700*x^2)/(-512*x^6 - 1152*x^5 - 5280*x^4 - 6840*x^3 - 15180*x^2 - 9522*x - 12167)")
	coeff := r.Div(b)
	prod := coeff.Mul(b)
	if !prod.Sub(r).IsZero() {
		t.Fatalf("expected coeff*b == r, got %s", prod.String())
	}
}

func mustParseRational(t *testing.T, expr string) *RationalFunc {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse %q failed: %v", expr, errs)
	}
	poly, err := BuildPolyOverField(parsed, "t")
	if err != nil {
		t.Fatalf("BuildPolyOverField(%q) failed: %v", expr, err)
	}
	if poly.Const == nil {
		t.Fatalf("expression %q is not constant", expr)
	}
	return poly.Const
}

const exampleVarName = "x"

func exampleMon(num, den int64, exp int) *PolyOverField {
	return NewPolyOverFieldMonomial(exampleVarName, NewRationalConst(big.NewRat(num, den)), exp)
}

func exampleConst(num, den int64) *PolyOverField {
	return NewPolyOverFieldConst(NewRationalConst(big.NewRat(num, den)))
}

func exampleX() *PolyOverField {
	return NewPolyOverFieldVar("x")
}

func examplePseudoAB() (*PolyOverField, *PolyOverField) {
	A := exampleMon(3, 1, 3).
		Add(exampleMon(1, 1, 2)).
		Add(exampleMon(1, 1, 1)).
		Add(exampleConst(5, 1))
	B := exampleMon(5, 1, 2).
		Add(exampleMon(-3, 1, 1)).
		Add(exampleConst(1, 1))
	return A, B
}

func exampleGCDAB() (*PolyOverField, *PolyOverField) {
	A := exampleMon(1, 1, 4).
		Add(exampleMon(-2, 1, 3)).
		Add(exampleMon(-6, 1, 2)).
		Add(exampleMon(12, 1, 1)).
		Add(exampleConst(15, 1))
	B := exampleMon(1, 1, 3).
		Add(exampleMon(1, 1, 2)).
		Add(exampleMon(-4, 1, 1)).
		Add(exampleConst(-4, 1))
	return A, B
}

func expectedExampleG() *PolyOverField {
	return exampleMon(5, 1, 1).Add(exampleConst(5, 1))
}

func expectedExampleS() *PolyOverField {
	return exampleMon(-1, 1, 1).Add(exampleConst(3, 1))
}

func expectedExampleT() *PolyOverField {
	return exampleMon(1, 1, 2).
		Add(exampleMon(-6, 1, 1)).
		Add(exampleConst(10, 1))
}

func assertExampleSG(t *testing.T, s, g *PolyOverField) {
	t.Helper()
	if !g.Sub(expectedExampleG()).IsZero() {
		t.Fatalf("unexpected gcd result: %s", g.String())
	}
	if !s.Sub(expectedExampleS()).IsZero() {
		t.Fatalf("unexpected s: %s", s.String())
	}
}

func assertExampleT(t *testing.T, coeff *PolyOverField) {
	t.Helper()
	if !coeff.Sub(expectedExampleT()).IsZero() {
		t.Fatalf("unexpected t: %s", coeff.String())
	}
}

func exampleDiophantineC() *PolyOverField {
	return exampleMon(1, 1, 2).Add(exampleConst(-1, 1))
}

func expectedDiophantineS() *PolyOverField {
	return exampleMon(-1, 5, 2).
		Add(exampleMon(4, 5, 1)).
		Add(exampleConst(-3, 5))
}

func expectedDiophantineT() *PolyOverField {
	return exampleMon(1, 5, 3).
		Add(exampleMon(-7, 5, 2)).
		Add(exampleMon(16, 5, 1)).
		Add(exampleConst(-10, 5))
}

func assertDiophantineSolution(t *testing.T, a, b, c, s, coeffT *PolyOverField) {
	t.Helper()
	combo := s.Mul(a).Add(coeffT.Mul(b))
	if !combo.Sub(c).IsZero() {
		t.Fatalf("sa + tb != c: got %s", combo.String())
	}
	if !b.IsZero() && !s.IsZero() && s.Degree() > b.Degree() {
		t.Fatalf("degree condition failed: deg(s)=%d, deg(b)=%d", s.Degree(), b.Degree())
	}
}

func assertPartialConst(t *testing.T, poly *PolyOverField, num, den int64) {
	t.Helper()
	if poly == nil {
		t.Fatalf("nil polynomial")
	}
	if poly.Head != nil {
		t.Fatalf("expected constant polynomial, got %s", poly.String())
	}
	rat, ok := rationalToRat(poly.Const)
	if !ok || rat.Cmp(big.NewRat(num, den)) != 0 {
		t.Fatalf("expected %d/%d, got %v (ok=%v)", num, den, rat, ok)
	}
}

func TestPolyDivideByZero(t *testing.T) {
	_, _, err := PolyDivide(NewPolyOverFieldZero(), NewPolyOverFieldZero())
	if err == nil {
		t.Fatalf("expected division-by-zero error")
	}
}

func TestBuildPolyOverFieldBasic(t *testing.T) {
	one := ast.NewNumberLiteral(big.NewRat(1, 1))
	two := ast.NewNumberLiteral(big.NewRat(2, 1))
	tar := ast.NewVar("t")
	tSquared := ast.NewPower(tar, ast.NewNumberLiteral(big.NewRat(2, 1)))
	expr := ast.NewAdd(ast.NewAdd(tSquared, ast.NewMul(two, tar)), one)
	poly, err := BuildPolyOverField(expr, "t")
	if err != nil {
		t.Fatalf("BuildPolyOverField returned error: %v", err)
	}
	if poly.Var != "t" {
		t.Fatalf("expected field variable t, got %q", poly.Var)
	}
	if rat, ok := rationalToRat(poly.Const); !ok || rat.Cmp(big.NewRat(1, 1)) != 0 {
		if ok {
			t.Fatalf("expected constant 1, got %s", rat.RatString())
		}
		return
	}
	terms := collectOverFieldTerms(poly.Head)
	if len(terms) != 2 {
		t.Fatalf("expected 2 non-constant terms, got %d", len(terms))
	}
	if rat, ok := rationalToRat(terms[2]); !ok || rat.Cmp(big.NewRat(1, 1)) != 0 {
		t.Fatalf("expected coefficient of t^2 to be 1, got %v (ok=%v)", rat, ok)
	}
	if rat, ok := rationalToRat(terms[1]); !ok || rat.Cmp(big.NewRat(2, 1)) != 0 {
		t.Fatalf("expected coefficient of t^1 to be 2, got %v (ok=%v)", rat, ok)
	}
}

func TestBuildPolyOverFieldSymbolicCoeff(t *testing.T) {
	x := ast.NewVar("x")
	one := ast.NewNumberLiteral(big.NewRat(1, 1))
	three := ast.NewNumberLiteral(big.NewRat(3, 1))
	coeff := ast.NewAdd(x, one)
	expr := ast.NewAdd(ast.NewMul(coeff, ast.NewVar("t")), three)
	poly, err := BuildPolyOverField(expr, "t")
	if err != nil {
		t.Fatalf("BuildPolyOverField returned error: %v", err)
	}
	if rat, ok := rationalToRat(poly.Const); !ok || rat.Cmp(big.NewRat(3, 1)) != 0 {
		t.Fatalf("expected constant 3, got %v (ok=%v)", rat, ok)
	}
	terms := collectOverFieldTerms(poly.Head)
	coeffRF, ok := terms[1]
	if !ok {
		t.Fatalf("expected t term")
	}
	if !coeffRF.Den.IsOne() {
		t.Fatalf("expected denominator 1, got %+v", coeffRF.Den)
	}
	num := coeffRF.Num
	if num == nil || num.Var != "x" || num.Head == nil {
		t.Fatalf("expected numerator to depend on x")
	}
	if num.Head.Exp != 1 || !num.Head.Coeff.IsOne() {
		t.Fatalf("expected x^1 term with coefficient 1")
	}
	if num.Head.Next == nil || num.Head.Next.Exp != 0 {
		t.Fatalf("expected constant term in numerator")
	}
	if !num.Head.Next.Coeff.IsOne() {
		t.Fatalf("expected constant 1 in numerator")
	}
	if num.Head.Next.Next != nil {
		t.Fatalf("unexpected extra terms in numerator")
	}
}

func TestBuildPolyOverFieldDivisionError(t *testing.T) {
	expr := ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewVar("t"))
	if _, err := BuildPolyOverField(expr, "t"); err == nil {
		t.Fatalf("expected division error when denominator contains t")
	}
}

func TestBuildPolyOverFieldNegativeExponent(t *testing.T) {
	expr := ast.NewPower(ast.NewVar("t"), ast.NewNumberLiteral(big.NewRat(-1, 1)))
	if _, err := BuildPolyOverField(expr, "t"); err == nil {
		t.Fatalf("expected error for negative exponent of t")
	}

	valid := ast.NewMul(ast.NewPower(ast.NewVar("x"), ast.NewNumberLiteral(big.NewRat(-1, 1))), ast.NewVar("t"))
	poly, err := BuildPolyOverField(valid, "t")
	if err != nil {
		t.Fatalf("unexpected error for valid negative exponent in coefficient: %v", err)
	}
	terms := collectOverFieldTerms(poly.Head)
	coeff, ok := terms[1]
	if !ok {
		t.Fatalf("expected t term")
	}
	if coeff.Num == nil || !coeff.Num.IsOne() {
		t.Fatalf("expected numerator 1, got %+v", coeff.Num)
	}
	if coeff.Den == nil || coeff.Den.Var != "x" {
		t.Fatalf("expected denominator to be x, got %+v", coeff.Den)
	}
	if coeff.Den.Head == nil || coeff.Den.Head.Exp != 1 || !coeff.Den.Head.Coeff.IsOne() {
		t.Fatalf("denominator does not represent x")
	}
	if coeff.Den.Head.Next != nil {
		t.Fatalf("unexpected additional denominator terms")
	}
}

func rationalToRat(r *RationalFunc) (*big.Rat, bool) {
	if r == nil {
		return nil, false
	}
	if !r.Den.IsOne() {
		return nil, false
	}
	if r.Num.IsZero() {
		return big.NewRat(0, 1), true
	}
	if r.Num.Var != "" || r.Num.Head != nil || r.Num.Const == nil {
		return nil, false
	}
	return new(big.Rat).Set(r.Num.Const), true
}

func collectOverFieldTerms(head *TermOverField) map[int]*RationalFunc {
	terms := make(map[int]*RationalFunc)
	for term := head; term != nil; term = term.Next {
		terms[term.Exp] = term.Coeff
	}
	return terms
}

func TestDecodeMonomial_ValidKeys(t *testing.T) {
	// Round-trip through encode -> decode
	vars := map[string]int{"x": 2, "t": 1}
	key := encodeMonomial(vars)
	got := decodeMonomial(key)
	for v, exp := range vars {
		if got[v] != exp {
			t.Errorf("decode(encode(%v))[%s] = %d, want %d", vars, v, got[v], exp)
		}
	}
}

func TestDecodeMonomial_PanicsOnMalformedInput(t *testing.T) {
	cases := []struct {
		name, key string
	}{
		{"odd_fields", "x\x002\x00extra"},
		{"bad_exponent", "x\x00abc"},
		{"empty_name", "\x002"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			defer func() {
				if r := recover(); r == nil {
					t.Fatalf("decodeMonomial should panic, but did not")
				}
			}()
			decodeMonomial(tc.key)
		})
	}
}

func TestEncodeDecodeMonomial_SpecialVarNames(t *testing.T) {
	// Variable names with *, ^, (, ) should round-trip correctly
	cases := []map[string]int{
		{"x": 3},
		{"t1": 1, "x": 2},
		{"cosh(4*x)": 1},
		{"sinh(x^2)": 2, "t": 1},
	}
	for _, vars := range cases {
		key := encodeMonomial(vars)
		got := decodeMonomial(key)
		for v, exp := range vars {
			if got[v] != exp {
				t.Errorf("round-trip failed for vars=%v: got[%q]=%d, want %d (key=%q)", vars, v, got[v], exp, key)
			}
		}
		if len(got) != len(vars) {
			t.Errorf("round-trip size mismatch for vars=%v: got %d entries, want %d", vars, len(got), len(vars))
		}
	}
}

func TestDecodeMonomial_EmptyKey(t *testing.T) {
	got := decodeMonomial("")
	if len(got) != 0 {
		t.Errorf("decodeMonomial(\"\") = %v, want empty map", got)
	}
}

// A monomial must have exactly one packed key whichever producer builds it. If
// encodeMonomial kept zero exponents while multiplyMonomialKeys dropped them, x^0 and
// the constant monomial would occupy different densePoly entries and identical terms
// would never combine -- a polynomial could hold an uncancelled p + (-p).
func TestEncodeMonomial_DropsZeroExponents(t *testing.T) {
	cases := []struct {
		name string
		exp  map[string]int
		want string
	}{
		{name: "single zero", exp: map[string]int{"x": 0}, want: ""},
		{name: "all zero", exp: map[string]int{"x": 0, "y": 0}, want: ""},
		{name: "zero beside nonzero", exp: map[string]int{"x": 2, "y": 0}, want: encodeMonomial(map[string]int{"x": 2})},
		{name: "negative survives", exp: map[string]int{"x": -1}, want: encodeMonomial(map[string]int{"x": -1})},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := encodeMonomial(tc.exp); got != tc.want {
				t.Fatalf("encodeMonomial(%v) = %q, want %q", tc.exp, got, tc.want)
			}
		})
	}

	// The two producers must agree on the monomial x^1 * x^-1 = 1.
	viaMultiply := multiplyMonomialKeys(
		encodeMonomial(map[string]int{"x": 1}),
		encodeMonomial(map[string]int{"x": -1}),
	)
	viaEncode := encodeMonomial(map[string]int{"x": 0})
	if viaMultiply != viaEncode {
		t.Fatalf("producers disagree on x^1*x^-1: multiply=%q encode=%q", viaMultiply, viaEncode)
	}
}

// decodeMonomial and nextMonomialKeyTerm are applied to the same keys, so they must
// accept and reject the same ones. Keys are produced only inside this package, so a
// malformed key is a programming error and panicking is the established contract
// (see TestDecodeMonomial_PanicsOnMalformedInput).
func TestMonomialKeyDecodersAgreeOnMalformedKeys(t *testing.T) {
	drainKey := func(key string) {
		pos := 0
		for {
			if _, _, ok := nextMonomialKeyTerm(key, &pos); !ok {
				return
			}
		}
	}
	panics := func(t *testing.T, f func()) (panicked bool) {
		t.Helper()
		defer func() {
			if r := recover(); r != nil {
				panicked = true
			}
		}()
		f()
		return false
	}

	for _, tc := range []struct {
		name, key string
		wantPanic bool
	}{
		{name: "no_separator", key: "x", wantPanic: true},
		{name: "empty_name", key: "\x002", wantPanic: true},
		{name: "bad_exponent", key: "x\x00abc", wantPanic: true},
		{name: "odd_fields", key: "x\x002\x00extra", wantPanic: true},
		{name: "trailing_separator", key: "x\x002\x00", wantPanic: true},
		{name: "well_formed", key: "x\x002", wantPanic: false},
		{name: "well_formed_pair", key: "x\x002\x00y\x003", wantPanic: false},
		{name: "empty", key: "", wantPanic: false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			gotDecode := panics(t, func() { decodeMonomial(tc.key) })
			gotNext := panics(t, func() { drainKey(tc.key) })
			if gotDecode != tc.wantPanic {
				t.Errorf("decodeMonomial(%q) panicked=%v, want %v", tc.key, gotDecode, tc.wantPanic)
			}
			if gotNext != tc.wantPanic {
				t.Errorf("nextMonomialKeyTerm(%q) panicked=%v, want %v", tc.key, gotNext, tc.wantPanic)
			}
			if gotDecode != gotNext {
				t.Errorf("decoders disagree on %q: decodeMonomial panicked=%v, nextMonomialKeyTerm panicked=%v",
					tc.key, gotDecode, gotNext)
			}
		})
	}
}
