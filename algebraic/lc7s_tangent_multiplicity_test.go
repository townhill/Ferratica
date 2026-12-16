package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"testing"
)

func TestLC7STangentContactMultiplicity(t *testing.T) {
	for _, order := range []int64{2, 3, 4, 5} {
		field := polynomial.NewDifferentialField("x")
		one := polynomial.NewRationalOne()
		x := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
		z := polynomial.NewRationalFunc(polynomial.NewPolyVar("z"), polynomial.NewPolyConst(big.NewRat(1, 1)))
		rho := polynomial.NewRationalConst(big.NewRat(2, 1))
		line := x.Add(one)
		power := one
		for i := int64(0); i < order; i++ {
			power = power.Mul(x.Sub(rho))
		}
		p := polynomial.NewRationalConst(big.NewRat(3, 1))
		m := power.Sub(p.Mul(line.Mul(line)))
		ext := NewAlgebraicExtension(polynomial.NewPolyOverFieldMonomial("y", one, 2).Sub(polynomial.NewPolyOverFieldConst(m)), "x", "y")
		residue := polynomial.NewPolyOverFieldMonomial("z", one, 2).Add(polynomial.NewPolyOverFieldConst(p))
		local := polynomial.NewPolyOverFieldVar("y").Add(polynomial.NewPolyOverFieldConst(z.Mul(polynomial.NewRationalConst(big.NewRat(3, 1)))))
		arg, ok := quadraticTangentBranchArgument(residue, local, rho, ext, field)
		if !ok {
			t.Fatalf("order %d: construction declined", order)
		}
		coeff := quadraticTangentRootCoefficient(residue, arg, ext, field)
		want := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalConst(big.NewRat(1, order)), 1)
		if coeff == nil || coeff.String() != want.String() {
			t.Fatalf("order %d: coefficient %v, want %v", order, coeff, want)
		}
		derivative, ok, err := quadraticTangentLogDerivative(residue, arg, coeff, ext, field.DerivOp, field)
		if err != nil || !ok || derivative == nil {
			t.Fatalf("order %d: derivative failed: %v", order, err)
		}
		// Independently differentiate the two conjugates: trace(z/m * dlog(y+zL)).
		mp := field.DerivOp.DerivRationalFunc(m)
		expected := p.Neg().Mul(polynomial.NewRationalConst(big.NewRat(1, order))).Mul(m.Mul(polynomial.NewRationalConst(big.NewRat(2, 1))).Sub(line.Mul(mp))).Div(m.Mul(power))
		actual := derivative.Rep.LeadingCoeff()
		if !polynomial.IsZeroInField(actual.Sub(expected), field) {
			t.Fatalf("order %d: wrong trace derivative", order)
		}
	}
}
