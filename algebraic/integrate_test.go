package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestIntegrate_SimpleRational(t *testing.T) {
	// y^2 = x^3
	x := polynomial.NewPolyOverFieldVar("x")
	x3 := x.Mul(x).Mul(x)
	negX3 := x3.Neg()
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(negX3.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}

	// Test 1: Integrate 1/x^2 -> -1/x
	// f = 1/x^2
	x2 := x.Mul(x)
	x2Rat := polynomial.NewRationalFunc(x2.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	invX2 := x2Rat.Inv()
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(invX2), ext)

	res, err := Integrate(f, basis, nil)
	if err != nil {
		t.Fatalf("Integrate failed: %v", err)
	}

	// Check Rational Part: -1/x
	// expectedRat := invX2.Mul(polynomial.NewRationalConst(big.NewRat(-1, 1))).Mul(polynomial.NewRationalFunc(x.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1))))
	// -1/x = -x/x^2.

	// Let's just check the value.
	// res.RationalPart should be -1/x.
	// res.RationalPart.Rep should be constant -1/x.
	if res.RationalPart.Rep.Degree() != 0 {
		t.Errorf("Expected constant rational part, got degree %d", res.RationalPart.Rep.Degree())
	}

	constRep := res.RationalPart.Rep.Const
	// Check if constRep == -1/x
	// constRep * x == -1
	prod := constRep.Mul(polynomial.NewRationalFunc(x.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1))))
	if prod.Num.Const.Cmp(big.NewRat(-1, 1)) != 0 || !prod.Den.IsOne() {
		t.Errorf("Expected -1/x, got %v", constRep)
	}

	// Check Log Terms: Empty
	if len(res.LogTerms) != 0 {
		t.Errorf("Expected 0 log terms, got %d", len(res.LogTerms))
	}
}

func TestIntegrate_SimpleLog(t *testing.T) {
	// y^2 = x^3
	x := polynomial.NewPolyOverFieldVar("x")
	x3 := x.Mul(x).Mul(x)
	negX3 := x3.Neg()
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(negX3.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}

	// Test 2: Integrate 1/x -> log(x)
	xRat := polynomial.NewRationalFunc(x.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	invX := xRat.Inv()
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(invX), ext)

	res, err := Integrate(f, basis, nil)
	if err != nil {
		t.Fatalf("Integrate failed: %v", err)
	}

	// Check Rational Part: 0
	if !res.RationalPart.Rep.IsZero() {
		t.Errorf("Expected zero rational part, got %v", res.RationalPart)
	}

	// Check Log Terms: 1 * log(x)
	if len(res.LogTerms) != 1 {
		t.Fatalf("Expected 1 log term, got %d", len(res.LogTerms))
	}
	term := res.LogTerms[0]
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	// Coeff may not be stored canonically as 1/1; compare as a rational function.
	if !term.Coeff.Sub(one).IsZero() {
		t.Errorf("Expected coeff 1, got %v", term.Coeff)
	}
	// Argument should be x (degree 0 in y)
	if term.Argument.Rep.Degree() != 0 {
		t.Errorf("Expected argument degree 0, got %d", term.Argument.Rep.Degree())
	}
}

func TestIntegrate_Mixed(t *testing.T) {
	// y^2 = x^3
	x := polynomial.NewPolyOverFieldVar("x")
	x3 := x.Mul(x).Mul(x)
	negX3 := x3.Neg()
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(negX3.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}

	// Test 3: Integrate 1/x^2 + 1/x -> -1/x + log(x)
	xRat := polynomial.NewRationalFunc(x.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	invX := xRat.Inv()
	x2 := x.Mul(x)
	x2Rat := polynomial.NewRationalFunc(x2.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	invX2 := x2Rat.Inv()

	fRat := invX2.Add(invX)
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(fRat), ext)

	res, err := Integrate(f, basis, nil)
	if err != nil {
		t.Fatalf("Integrate failed: %v", err)
	}

	// Check Rational Part: -1/x
	constRep := res.RationalPart.Rep.Const
	prod := constRep.Mul(polynomial.NewRationalFunc(x.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1))))
	if prod.Num.Const.Cmp(big.NewRat(-1, 1)) != 0 || !prod.Den.IsOne() {
		t.Errorf("Expected -1/x, got %v", constRep)
	}

	// Check Log Terms: 1 * log(x)
	if len(res.LogTerms) != 1 {
		t.Fatalf("Expected 1 log term, got %d", len(res.LogTerms))
	}
	term := res.LogTerms[0]
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	// Coeff may not be stored canonically as 1/1; compare as a rational function.
	if !term.Coeff.Sub(one).IsZero() {
		t.Errorf("Expected coeff 1, got %v", term.Coeff)
	}
}

func TestIntegrate_QuadraticPolynomialNumerator(t *testing.T) {
	// y^2 = x^2 + 25
	x := polynomial.NewPolyOverFieldVar("x")
	x2 := x.Mul(x)
	const25 := polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(25, 1)))
	x2Plus25 := x2.Add(const25)
	negX2Plus25 := x2Plus25.Neg()

	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	minPoly = minPoly.Add(polynomial.NewPolyOverFieldConst(
		polynomial.NewRationalFunc(negX2Plus25.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1))),
	))

	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis failed: %v", err)
	}

	// f = x^2 / y = (x^2/(x^2+25)) * y
	bNum := x2.ToPolyMV()
	bDen := x2Plus25.ToPolyMV()
	B := polynomial.NewRationalFunc(bNum, bDen)
	fRep := polynomial.NewPolyOverFieldMonomial("y", B, 1)
	f := NewAlgebraicFunction(fRep, ext)

	res, err := Integrate(f, basis, nil)
	if err != nil {
		t.Fatalf("Integrate failed: %v", err)
	}
	if !res.IsElementary {
		t.Fatalf("Expected elementary result")
	}

	// Expect rational part: (1/2)*x*y
	if res.RationalPart == nil || res.RationalPart.Rep == nil || res.RationalPart.Rep.Head == nil {
		t.Fatalf("Expected non-zero rational part")
	}
	if res.RationalPart.Rep.Head.Exp != 1 {
		t.Fatalf("Expected linear y term in rational part, got %v", res.RationalPart.Rep)
	}
	xRat := polynomial.NewRationalFunc(x.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
	expectedCoeff := xRat.Mul(polynomial.NewRationalConst(big.NewRat(1, 2)))
	diff := res.RationalPart.Rep.Head.Coeff.Sub(expectedCoeff)
	if diff == nil || !diff.IsZero() {
		t.Fatalf("Expected coeff %v, got %v", expectedCoeff, res.RationalPart.Rep.Head.Coeff)
	}
	if res.RationalPart.Rep.Const != nil && !res.RationalPart.Rep.Const.IsZero() {
		t.Fatalf("Expected zero constant term, got %v", res.RationalPart.Rep.Const)
	}

	// Expect log term: (-25/2) * log(x + y)
	if len(res.LogTerms) != 1 {
		t.Fatalf("Expected 1 log term, got %d", len(res.LogTerms))
	}
	lt := res.LogTerms[0]
	if lt.Coeff == nil {
		t.Fatalf("Expected rational log coefficient")
	}
	expectedLogCoeff := polynomial.NewRationalConst(big.NewRat(-25, 2))
	coeffDiff := lt.Coeff.Sub(expectedLogCoeff)
	if coeffDiff == nil || !coeffDiff.IsZero() {
		t.Fatalf("Expected log coeff %v, got %v", expectedLogCoeff, lt.Coeff)
	}
	if lt.Argument == nil || lt.Argument.Rep == nil {
		t.Fatalf("Expected log argument")
	}
	if lt.Argument.Rep.Degree() != 1 || lt.Argument.Rep.Head == nil || lt.Argument.Rep.Head.Exp != 1 {
		t.Fatalf("Expected log argument degree 1 in y, got %v", lt.Argument.Rep)
	}
	if lt.Argument.Rep.Head.Coeff == nil || !lt.Argument.Rep.Head.Coeff.IsOne() {
		t.Fatalf("Expected y coefficient 1 in log argument, got %v", lt.Argument.Rep.Head.Coeff)
	}
	if lt.Argument.Rep.Const == nil {
		t.Fatalf("Expected base-field constant term in log argument")
	}
	argDiff := lt.Argument.Rep.Const.Sub(xRat)
	if argDiff == nil || !argDiff.IsZero() {
		t.Fatalf("Expected log argument constant %v, got %v", xRat, lt.Argument.Rep.Const)
	}
}
