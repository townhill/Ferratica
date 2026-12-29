package algebraic

import (
	"testing"

	"ferratica/polynomial"
)

// Ferratica-0a3wz: the quadratic shortcut read y^2 + m*y + c as y^2 + c. Compare with
// Res_y(M, f)/lc(M)^deg(f).
func TestNormOfQuadraticWithLinearTerm(t *testing.T) {
	one, x := polynomial.NewRationalOne(), polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewRationalOne().Num)
	poly := func(c ...*polynomial.RationalFunc) *polynomial.PolyOverField {
		p := polynomial.NewPolyOverFieldZero()
		for i, a := range c {
			if i == 0 {
				p = p.Add(polynomial.NewPolyOverFieldConst(a))
			} else {
				p = p.Add(polynomial.NewPolyOverFieldMonomial("y", a, i))
			}
		}
		return p
	}
	for name, M := range map[string]*polynomial.PolyOverField{
		"y^2+y-x":       poly(x.Neg(), one, one),
		"y^2+x*y+1":     poly(one, x, one),
		"y^2-x":         poly(x.Neg(), polynomial.NewRationalZero(), one),
		"x*y^2+y+x^2+1": poly(x.Mul(x).Add(one), one, x),
	} {
		ext := &AlgebraicExtension{BaseVar: "x", ExtVar: "y", MinimalPoly: M}
		for elem, f := range map[string]*polynomial.PolyOverField{
			"1+y": poly(one, one), "y": poly(polynomial.NewRationalZero(), one), "x-y/x": poly(x, x.Inv().Neg()), "x+1": poly(x.Add(one)),
		} {
			got, err := NewAlgebraicFunction(f, ext).Norm()
			if err != nil {
				t.Fatal(err)
			}
			var want *polynomial.RationalFunc
			if f.Degree() == 0 {
				want = f.Const.Mul(f.Const)
			} else {
				res, err := polynomial.Resultant(M, f)
				if err != nil {
					t.Fatal(err)
				}
				want = res.Const.Div(M.LeadingCoeff())
			}
			if !got.Sub(want).Simplify().IsZero() {
				t.Errorf("%s: Norm(%s) = %v, want %v", name, elem, got, want)
			}
		}
	}
}
