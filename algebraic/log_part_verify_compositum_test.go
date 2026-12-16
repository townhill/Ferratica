package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

func TestCompositumTowerInverse_DegreeSixByDegreeThree(t *testing.T) {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	x := polynomial.NewPolyVar("x")
	z := polynomial.NewPolyVar("z")

	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 3).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(
			x.Mul(x).Mul(x).Sub(polynomial.NewPolyConst(big.NewRat(1, 1))),
			polynomial.NewPolyConst(big.NewRat(1, 1)),
		)))
	P := polynomial.NewPolyOverFieldMonomial(
		"z",
		polynomial.NewRationalConst(big.NewRat(27, 1)),
		6,
	).Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(4, 1))))

	v := polynomial.NewPolyOverFieldMonomial("y", one, 1).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(
			z.Mul(x).Add(polynomial.NewPolyConst(big.NewRat(1, 1))),
			polynomial.NewPolyConst(big.NewRat(1, 1)),
		)))
	inv, err := invertPolyOverFieldCoeffsModulo(v, minPoly, P, "y", "z")
	if err != nil {
		t.Fatalf("inverse: %v", err)
	}
	product, err := multiplyPolyOverFieldCoeffsModulo(v, inv, minPoly, P, "y", "z")
	if err != nil {
		t.Fatalf("product: %v", err)
	}
	want := polynomial.NewPolyOverFieldConst(one)
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	diff := NewAlgebraicFunction(product, ext).
		Add(NewAlgebraicFunction(want, ext).
			Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	if !algebraicFunctionIsZero(diff) {
		t.Fatalf("v*v^-1 != 1 modulo (P,F): got %s", product)
	}

	vAF := NewAlgebraicFunction(v, ext)
	dv, err := vAF.Deriv(polynomial.CreateBaseDiffOperator("x"))
	if err != nil {
		t.Fatalf("derivative: %v", err)
	}
	towerTrace, ok, err := algebraicDLogTraceByTowerInverse(P, vAF, dv, nil)
	if err != nil || !ok {
		t.Fatalf("tower trace: ok=%v err=%v", ok, err)
	}
	directTrace, ok, err := solveAlgebraicDLogTrace(P, vAF, dv)
	if err != nil || !ok {
		t.Fatalf("direct trace: ok=%v err=%v", ok, err)
	}
	if !algebraicFunctionIsZero(towerTrace.Add(directTrace.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))) {
		t.Fatalf("tower and flattened dlog traces disagree:\n tower=%s\n direct=%s", towerTrace, directTrace)
	}
}

func TestCompositumDLogRejectsUncertifiedAdjugateInverse(t *testing.T) {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	x := polynomial.NewPolyVar("x")
	z := polynomial.NewPolyVar("z")
	xMinusOne := x.Sub(polynomial.NewPolyConst(big.NewRat(1, 1)))

	minPoly := polynomial.NewPolyOverFieldMonomial("y1", one, 3).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(
			x.Mul(x).Mul(x).Sub(polynomial.NewPolyConst(big.NewRat(1, 1))),
			polynomial.NewPolyConst(big.NewRat(1, 1)),
		)))
	P := polynomial.NewPolyOverFieldMonomial("z", one, 6).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(
			big.NewRat(1, 20155392),
		)))

	z2 := z.Mul(z)
	z3 := z2.Mul(z)
	z5 := z3.Mul(z2)
	yNumerator := z5.Mul(polynomial.NewPolyConst(big.NewRat(40310784, 1))).
		Add(z2.Mul(polynomial.NewPolyConst(big.NewRat(15552, 1))))
	constSlope := z3.Mul(polynomial.NewPolyConst(big.NewRat(-93312, 1))).
		Add(polynomial.NewPolyConst(big.NewRat(36, 1)))
	constOffset := z3.Mul(polynomial.NewPolyConst(big.NewRat(93312, 1))).
		Add(polynomial.NewPolyConst(big.NewRat(36, 1)))
	arg := polynomial.NewPolyOverFieldMonomial(
		"y1",
		polynomial.NewRationalFunc(yNumerator, xMinusOne),
		1,
	).Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(
		constSlope.Mul(x).Add(constOffset),
		xMinusOne,
	)))

	ext := NewAlgebraicExtension(minPoly, "x", "y1")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("basis: %v", err)
	}
	D := polynomial.CreateBaseDiffOperator("x")
	got, ok, err := algebraicLogTermDerivative(P, arg, nil, basis, D, nil)
	if err != nil || !ok || got == nil {
		t.Fatalf("certified dlog trace: ok=%v err=%v", ok, err)
	}

	x2 := x.Mul(x)
	x3 := x2.Mul(x)
	x4 := x3.Mul(x)
	x5 := x4.Mul(x)
	wantCoeff := polynomial.NewRationalFunc(
		x2.Sub(x).Sub(polynomial.NewPolyConst(big.NewRat(1, 1))),
		x5.
			Sub(x4).
			Add(x3).
			Sub(x2).
			Add(x).
			Sub(polynomial.NewPolyConst(big.NewRat(1, 1))).
			Mul(polynomial.NewPolyConst(big.NewRat(6, 1))),
	)
	want := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial("y1", wantCoeff, 1),
		ext,
	)
	if !algebraicFunctionIsZero(got.Add(
		want.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))),
	)) {
		t.Fatalf("dlog trace=%s, want=%s", got, want)
	}
}
