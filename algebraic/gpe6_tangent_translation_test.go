package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

func TestQuadraticTangentBranchArgument_TranslatedScaledWelzFamily(t *testing.T) {
	field := polynomial.NewDifferentialField("x")
	field.DerivOp.VarDeriv["a"] = polynomial.NewRationalZero()
	field.DerivOp.VarDeriv["b"] = polynomial.NewRationalZero()
	field.DerivOp.VarDeriv["k"] = polynomial.NewRationalZero()
	field.DerivOp.VarDeriv["s"] = polynomial.NewRationalZero()
	a := polynomial.NewRationalFunc(polynomial.NewPolyVar("a"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	b := polynomial.NewRationalFunc(polynomial.NewPolyVar("b"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	kScale := polynomial.NewRationalFunc(polynomial.NewPolyVar("k"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	s := polynomial.NewRationalFunc(polynomial.NewPolyVar("s"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	x := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	z := polynomial.NewRationalFunc(polynomial.NewPolyVar("z"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	one := polynomial.NewRationalOne()

	minConst := polynomial.NewPolyVar("s").Mul(polynomial.NewPolyVar("s")).
		Sub(polynomial.NewPolyVar("a").Mul(polynomial.NewPolyVar("a"))).
		Sub(polynomial.NewPolyConst(big.NewRat(1, 1)))
	if err := field.AddAlgebraicConstant(minConst, "s", 0); err != nil {
		t.Fatalf("add relative constant: %v", err)
	}
	field.CanonicalConstantArithmetic = true

	scaledX := kScale.Mul(x.Sub(b))
	u := scaledX.Sub(a)
	m := u.Mul(one.Add(scaledX.Mul(scaledX)))
	minimal := polynomial.NewPolyOverFieldMonomial("y", one, 2).
		Sub(polynomial.NewPolyOverFieldConst(m))
	ext := NewAlgebraicExtension(minimal, "x", "y")
	residuePoly := polynomial.NewPolyOverFieldMonomial("z", one, 2).
		Add(polynomial.NewPolyOverFieldConst(a.Add(s).Mul(polynomial.NewRationalConst(big.NewRat(2, 1)))))
	q := a.Mul(a).Sub(s.Mul(a)).Add(one)
	localBranch := polynomial.NewPolyOverFieldVar("y").
		Sub(polynomial.NewPolyOverFieldConst(z.Mul(q)))
	rho := b.Add(a.Sub(s).Div(kScale))

	argument, ok := quadraticTangentBranchArgument(residuePoly, localBranch, rho, ext, field)
	if !ok || argument == nil {
		t.Fatal("translated tangent divisor construction declined")
	}
	k := &kArith{P: residuePoly, zVar: "z", constField: field}
	zInv, err := k.inv(z)
	if err != nil {
		t.Fatalf("invert residue generator: %v", err)
	}
	line := k.mul(argument.Const, zInv)
	wantLine := s.Sub(a).Mul(scaledX.Sub(a))
	if line == nil || !polynomial.IsZeroInField(line.Sub(wantLine), field) {
		t.Fatalf("translated tangent line = %v, want (%s)", line, wantLine)
	}
	rootCoeff := quadraticTangentRootCoefficient(residuePoly, argument, ext, field)
	if rootCoeff == nil || rootCoeff.String() != "(1/2)*z" {
		t.Fatalf("translated tangent multiplicity coefficient = %v, want z/2", rootCoeff)
	}
}

func TestFinitePoleRoutingDistinguishesRamificationSupport(t *testing.T) {
	one := polynomial.NewRationalOne()
	x := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	ext := NewAlgebraicExtension(
		polynomial.NewPolyOverFieldMonomial("y", one, 2).
			Sub(polynomial.NewPolyOverFieldConst(x)),
		"x",
		"y",
	)
	ramifiedOnly := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial("y", one.Div(x), 1),
		ext,
	)
	if hasFiniteUnramifiedBaseCoefficientPoles(ramifiedOnly, nil) {
		t.Fatal("denominator supported only at the curve discriminant was treated as unramified")
	}

	xPlusOne := x.Add(one)
	withUnramifiedPole := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial("y", one.Div(x.Mul(xPlusOne)), 1),
		ext,
	)
	if !hasFiniteUnramifiedBaseCoefficientPoles(withUnramifiedPole, nil) {
		t.Fatal("unramified x+1 denominator factor was not routed to logarithmic reduction")
	}
}
