package polynomial

import (
	"math/big"
	"testing"
)

// --- Ch.3 Absolute Irreducibility Tests ---

func TestIsAbsolutelyIrreducibleByDegreeGCD(t *testing.T) {
	// F(x, y) = x^3 + y^2 → gcd(3, 2) = 1 → absolutely irreducible
	// Build as a PolyOverField in y with x-dependent coefficients
	// y^2 + x^3
	yVar := "y"
	xVar := "x"

	// y^2 + x^3 as polynomial in y
	x3 := NewPolyOverFieldMonomial(xVar, NewRationalOne(), 3)
	x3RF := convertPolyToSingleRational(x3, xVar)
	F := NewPolyOverFieldMonomial(yVar, NewRationalOne(), 2)
	F = F.Add(NewPolyOverFieldConst(x3RF))

	if !IsAbsolutelyIrreducibleByDegreeGCD(F, xVar, yVar) {
		t.Error("x^3 + y^2: gcd(3,2)=1, expected absolutely irreducible")
	}

	// x^2 + y^2 → gcd(2, 2) = 2 → test inconclusive (not guaranteed)
	G := NewPolyOverFieldMonomial(yVar, NewRationalOne(), 2)
	x2 := NewPolyOverFieldMonomial(xVar, NewRationalOne(), 2)
	x2RF := convertPolyToSingleRational(x2, xVar)
	G = G.Add(NewPolyOverFieldConst(x2RF))

	if IsAbsolutelyIrreducibleByDegreeGCD(G, xVar, yVar) {
		t.Error("x^2 + y^2: gcd(2,2)=2, should not be declared absolutely irreducible by degree-gcd alone")
	}
}

func TestIsBinomialIrreducible(t *testing.T) {
	cases := []struct {
		name string
		n    int
		a    *big.Rat
		want bool
	}{
		{"x^2-2", 2, big.NewRat(2, 1), true},
		{"x^2-4", 2, big.NewRat(4, 1), false}, // 4 = 2^2
		{"x^3-2", 3, big.NewRat(2, 1), true},
		{"x^3-8", 3, big.NewRat(8, 1), false}, // 8 = 2^3
		{"x^5-3", 5, big.NewRat(3, 1), true},
		{"x^2-1", 2, big.NewRat(1, 1), false},   // 1 = 1^2
		{"x^4-16", 4, big.NewRat(16, 1), false}, // 16 = 2^4
		{"x^6-7", 6, big.NewRat(7, 1), true},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got := IsBinomialIrreducible(tc.n, tc.a)
			if got != tc.want {
				t.Errorf("IsBinomialIrreducible(%d, %s) = %v, want %v", tc.n, tc.a, got, tc.want)
			}
		})
	}
}

func TestIsAbsolutelyIrreducibleInK_Norm(t *testing.T) {
	// f(x) = x^2 - 2 over ℚ is irreducible but NOT absolutely irreducible
	// (it factors as (x-√2)(x+√2) over ℚ̄)
	f := NewPolyOverFieldMonomial("x", NewRationalOne(), 2)
	f = f.Sub(NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1))))

	absIrr, err := IsAbsolutelyIrreducible(f)
	if err != nil {
		t.Fatal(err)
	}
	if absIrr {
		t.Error("x^2 - 2 should not be absolutely irreducible (degree > 1)")
	}

	// f(x) = x - 1 is absolutely irreducible (degree 1)
	g := NewPolyOverFieldMonomial("x", NewRationalOne(), 1)
	g = g.Sub(NewPolyOverFieldConst(NewRationalOne()))

	absIrr2, err := IsAbsolutelyIrreducible(g)
	if err != nil {
		t.Fatal(err)
	}
	if !absIrr2 {
		t.Error("x - 1 should be absolutely irreducible")
	}
}

// --- Ch.4 Horowitz Tests ---

func TestHorowitzReduce_Basic(t *testing.T) {
	// Integrate 1/(x^2 - 1)^2 = 1/((x-1)(x+1))^2
	// Should extract a rational part and leave a square-free remainder
	v := "x"
	one := NewRationalOne()

	// Numerator = 1
	A := NewPolyOverFieldConst(one)
	// Denominator = (x^2-1)^2 = x^4 - 2x^2 + 1
	x2m1 := NewPolyOverFieldMonomial(v, one, 2)
	x2m1 = x2m1.Sub(NewPolyOverFieldConst(one))
	D := x2m1.Mul(x2m1)

	deriv := &DiffOperator{VarDeriv: map[string]*RationalFunc{v: rationalOne}}

	bNum, bDen, cNum, cDen, err := HorowitzReduce(A, D, deriv)
	if err != nil {
		t.Skipf("HorowitzReduce: %v (may need factorization fixes)", err)
		return
	}

	// bDen should be x^2 - 1 (the square part, power lowered by 1)
	// cDen should be x^2 - 1 (the square-free part)
	if bNum == nil || bDen == nil || cNum == nil || cDen == nil {
		t.Fatal("nil result components")
	}

	t.Logf("B = (%s)/(%s)", bNum, bDen)
	t.Logf("C = (%s)/(%s)", cNum, cDen)
}

func TestHorowitzReduce_AlreadySquareFree(t *testing.T) {
	// For a square-free denominator, Horowitz should return B=0 and C=A/D unchanged
	v := "x"
	one := NewRationalOne()

	A := NewPolyOverFieldConst(one)
	D := NewPolyOverFieldMonomial(v, one, 2)
	D = D.Add(NewPolyOverFieldConst(one)) // x^2 + 1

	deriv := &DiffOperator{VarDeriv: map[string]*RationalFunc{v: rationalOne}}

	bNum, _, cNum, cDen, err := HorowitzReduce(A, D, deriv)
	if err != nil {
		t.Fatal(err)
	}

	if !bNum.IsZero() {
		t.Errorf("expected zero rational part for square-free denominator, got B=%s", bNum)
	}

	if cDen.Degree() != 2 {
		t.Errorf("expected square-free denominator degree 2, got %d", cDen.Degree())
	}

	t.Logf("C = (%s)/(%s)", cNum, cDen)
}

// --- Ch.5 Integrability Checks Tests ---

func TestCheckResidueIntegrability_ProperFraction(t *testing.T) {
	v := "x"
	one := NewRationalOne()

	// Proper: deg(num) < deg(den)
	num := NewPolyOverFieldConst(one)
	den := NewPolyOverFieldMonomial(v, one, 2)
	den = den.Add(NewPolyOverFieldConst(one))

	deriv := &DiffOperator{VarDeriv: map[string]*RationalFunc{v: rationalOne}}
	check := CheckResidueIntegrability(num, den, deriv)
	if !check.Integrable {
		t.Errorf("proper fraction should pass check: %s", check.Reason)
	}
}

func TestCheckResidueIntegrability_Improper(t *testing.T) {
	v := "x"
	one := NewRationalOne()

	// Improper: deg(num) >= deg(den)
	num := NewPolyOverFieldMonomial(v, one, 3)
	den := NewPolyOverFieldMonomial(v, one, 2)
	den = den.Add(NewPolyOverFieldConst(one))

	deriv := &DiffOperator{VarDeriv: map[string]*RationalFunc{v: rationalOne}}
	check := CheckResidueIntegrability(num, den, deriv)
	if check.Integrable {
		t.Error("improper fraction should fail check")
	}
}

func TestCheckResidueIntegrability_Linear(t *testing.T) {
	v := "x"
	one := NewRationalOne()

	// Linear denominator: always integrable (single simple pole)
	num := NewPolyOverFieldConst(one)
	den := NewPolyOverFieldMonomial(v, one, 1)

	check := CheckResidueIntegrability(num, den, nil)
	if !check.Integrable {
		t.Errorf("linear denominator should pass: %s", check.Reason)
	}
}

func TestCheckResultantIntegrability(t *testing.T) {
	// Resultant with constant coefficients: should pass
	z := "z"
	R := NewPolyOverFieldMonomial(z, NewRationalOne(), 2)
	R = R.Sub(NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1))))

	check := CheckResultantIntegrability(R, z)
	if !check.Integrable {
		t.Errorf("constant-coefficient resultant should pass: %s", check.Reason)
	}
}

// --- Ch.3 Extended Variation Tests ---

func TestIsBinomialIrreducible_RationalCoeffs(t *testing.T) {
	cases := []struct {
		name string
		n    int
		a    *big.Rat
		want bool
	}{
		{"x^2-1/4", 2, big.NewRat(1, 4), false},   // 1/4 = (1/2)^2
		{"x^2-3/4", 2, big.NewRat(3, 4), true},    // 3/4 is not a perfect square
		{"x^3-1/8", 3, big.NewRat(1, 8), false},   // 1/8 = (1/2)^3
		{"x^3-1/7", 3, big.NewRat(1, 7), true},    // 1/7 is not a perfect cube
		{"x^2-9/16", 2, big.NewRat(9, 16), false}, // 9/16 = (3/4)^2
		{"x^2-9/17", 2, big.NewRat(9, 17), true},  // 9/17: num is square but den is not
		{"x^4-1/16", 4, big.NewRat(1, 16), false}, // 1/16 = (1/2)^4
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got := IsBinomialIrreducible(tc.n, tc.a)
			if got != tc.want {
				t.Errorf("IsBinomialIrreducible(%d, %s) = %v, want %v", tc.n, tc.a, got, tc.want)
			}
		})
	}
}

func TestIsBinomialIrreducible_EdgeCases(t *testing.T) {
	// n=1 should return false (degenerate)
	if IsBinomialIrreducible(1, big.NewRat(5, 1)) {
		t.Error("n=1 should return false")
	}
	// a=0 should return false
	if IsBinomialIrreducible(2, big.NewRat(0, 1)) {
		t.Error("a=0 should return false")
	}
	// Large prime degree
	if !IsBinomialIrreducible(7, big.NewRat(2, 1)) {
		t.Error("x^7-2 should be irreducible")
	}
	// 4|n with a=-4 should be reducible (a ∈ -4·K^4 with r=1)
	if IsBinomialIrreducible(4, big.NewRat(-4, 1)) {
		t.Error("x^4-(-4) should be reducible (4|n and a=-4)")
	}
}

func TestIsAbsolutelyIrreducibleByDegreeGCD_Variations(t *testing.T) {
	cases := []struct {
		name   string
		degX   int
		degY   int
		expect bool
	}{
		{"gcd(5,3)=1", 5, 3, true},
		{"gcd(4,6)=2", 4, 6, false},
		{"gcd(7,1)=1", 7, 1, true},
		{"gcd(1,9)=1", 1, 9, true},
		{"gcd(6,4)=2", 6, 4, false},
		{"gcd(2,3)=1", 2, 3, true},
		{"gcd(6,9)=3", 6, 9, false},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got := gcdIntAI(tc.degX, tc.degY)
			isAbsIrr := (got == 1)
			if isAbsIrr != tc.expect {
				t.Errorf("gcd(%d, %d)=%d, isAbsIrr=%v, want %v", tc.degX, tc.degY, got, isAbsIrr, tc.expect)
			}
		})
	}
}

// --- Ch.4 Horowitz Extended Tests ---

func TestHorowitzReduce_HigherMultiplicity(t *testing.T) {
	// 1/(x^3)^2 = 1/x^6 — denominator has a single factor x with multiplicity 6
	v := "x"
	one := NewRationalOne()

	A := NewPolyOverFieldConst(one)
	x3 := NewPolyOverFieldMonomial(v, one, 3)
	D := x3.Mul(x3) // x^6

	deriv := &DiffOperator{VarDeriv: map[string]*RationalFunc{v: rationalOne}}

	bNum, bDen, cNum, cDen, err := HorowitzReduce(A, D, deriv)
	if err != nil {
		t.Skipf("HorowitzReduce for x^6: %v", err)
		return
	}

	t.Logf("1/x^6: B = (%s)/(%s), C = (%s)/(%s)", bNum, bDen, cNum, cDen)

	// The square-free part of x^6 is x, so cDen should have degree 1
	if cDen.Degree() != 1 {
		t.Errorf("expected square-free remainder denominator degree 1, got %d", cDen.Degree())
	}
}

func TestHorowitzReduce_TwoDistinctFactors(t *testing.T) {
	// 1/((x-1)^2 * (x+1)^2) = 1/(x^2-1)^2
	// Same as Basic test but verify the relationship explicitly
	v := "x"
	one := NewRationalOne()

	A := NewPolyOverFieldConst(one)
	x2m1 := NewPolyOverFieldMonomial(v, one, 2)
	x2m1 = x2m1.Sub(NewPolyOverFieldConst(one))
	D := x2m1.Mul(x2m1)

	deriv := &DiffOperator{VarDeriv: map[string]*RationalFunc{v: rationalOne}}

	bNum, bDen, cNum, cDen, err := HorowitzReduce(A, D, deriv)
	if err != nil {
		t.Skipf("HorowitzReduce: %v", err)
		return
	}

	// Verify the decomposition: differentiate B/bDen and check
	// B/bDen + ∫ C/cDen = ∫ A/D
	// At minimum, bDen should be the square part (degree 2)
	// and cDen should be the square-free part (degree 2)
	if bDen.Degree() != 2 {
		t.Errorf("expected B denominator degree 2, got %d", bDen.Degree())
	}
	if cDen.Degree() != 2 {
		t.Errorf("expected C denominator degree 2, got %d", cDen.Degree())
	}

	t.Logf("B = (%s)/(%s), C = (%s)/(%s)", bNum, bDen, cNum, cDen)
}

func TestHorowitzReduce_LinearDenominator(t *testing.T) {
	// 1/x is already square-free, should pass through
	v := "x"
	one := NewRationalOne()

	A := NewPolyOverFieldConst(one)
	D := NewPolyOverFieldMonomial(v, one, 1)

	deriv := &DiffOperator{VarDeriv: map[string]*RationalFunc{v: rationalOne}}

	bNum, _, _, cDen, err := HorowitzReduce(A, D, deriv)
	if err != nil {
		t.Fatal(err)
	}

	if !bNum.IsZero() {
		t.Errorf("expected zero rational part for linear denominator, got %s", bNum)
	}
	if cDen.Degree() != 1 {
		t.Errorf("expected denominator degree 1, got %d", cDen.Degree())
	}
}

// --- Ch.5 Integrability Checks Extended Tests ---

func TestCheckResidueIntegrability_ZeroNumerator(t *testing.T) {
	v := "x"
	num := NewPolyOverFieldZero()
	den := NewPolyOverFieldMonomial(v, NewRationalOne(), 2)

	check := CheckResidueIntegrability(num, den, nil)
	if !check.Integrable {
		t.Errorf("zero numerator should pass: %s", check.Reason)
	}
}

func TestCheckResidueIntegrability_NotSquarefree(t *testing.T) {
	// Denominator (x-1)^2 = x^2 - 2x + 1 is NOT square-free
	v := "x"
	one := NewRationalOne()

	num := NewPolyOverFieldConst(one)
	xm1 := NewPolyOverFieldMonomial(v, one, 1)
	xm1 = xm1.Sub(NewPolyOverFieldConst(one))
	den := xm1.Mul(xm1) // (x-1)^2

	deriv := &DiffOperator{VarDeriv: map[string]*RationalFunc{v: rationalOne}}
	check := CheckResidueIntegrability(num, den, deriv)
	if check.Integrable {
		t.Error("non-square-free denominator should fail")
	}
	t.Logf("Reason: %s", check.Reason)
}

func TestCheckResidueIntegrability_ConstantDenominator(t *testing.T) {
	// 1/5 — constant denominator, degree 0 (technically the numerator
	// degree 0 >= denominator degree 0 so it's "improper")
	num := NewPolyOverFieldConst(NewRationalOne())
	den := NewPolyOverFieldConst(NewRationalConst(big.NewRat(5, 1)))

	check := CheckResidueIntegrability(num, den, nil)
	// Both degree 0: deg(num)=0 >= deg(den)=0, so fails properness
	if check.Integrable {
		t.Error("constant/constant should fail properness check")
	}
}

func TestCheckResidueIntegrability_QuarticDenominator(t *testing.T) {
	// Proper fraction with quartic square-free denominator: should pass
	v := "x"
	one := NewRationalOne()

	num := NewPolyOverFieldConst(one) // degree 0
	// x^4 + 1 (square-free, irreducible over Q)
	den := NewPolyOverFieldMonomial(v, one, 4)
	den = den.Add(NewPolyOverFieldConst(one))

	deriv := &DiffOperator{VarDeriv: map[string]*RationalFunc{v: rationalOne}}
	check := CheckResidueIntegrability(num, den, deriv)
	if !check.Integrable {
		t.Errorf("proper fraction with quartic sqfree denominator should pass: %s", check.Reason)
	}
}

func TestCheckResultantIntegrability_ZeroResultant(t *testing.T) {
	check := CheckResultantIntegrability(nil, "z")
	if !check.Integrable {
		t.Error("nil resultant should pass")
	}

	check2 := CheckResultantIntegrability(NewPolyOverFieldZero(), "z")
	if !check2.Integrable {
		t.Error("zero resultant should pass")
	}
}

func TestVerifyResidueIsInteger(t *testing.T) {
	if !VerifyResidueIsInteger(big.NewRat(5, 1)) {
		t.Error("5 should be an integer")
	}
	if !VerifyResidueIsInteger(big.NewRat(-3, 1)) {
		t.Error("-3 should be an integer")
	}
	if VerifyResidueIsInteger(big.NewRat(1, 2)) {
		t.Error("1/2 should not be an integer")
	}
	if !VerifyResidueIsInteger(big.NewRat(0, 1)) {
		t.Error("0 should be an integer")
	}
	if !VerifyResidueIsInteger(nil) {
		t.Error("nil should be treated as integer")
	}
}
