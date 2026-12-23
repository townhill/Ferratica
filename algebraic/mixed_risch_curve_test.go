package algebraic

import (
	"fmt"
	"testing"

	"ferratica/polynomial"
)

// y^n - y = θ. The derivative matrix in this power basis is coupled,
// including when the coefficient of the Risch equation is zero.
func mrGeneralSetting(t *testing.T, log bool, n int, operand func(*polynomial.RationalFunc) *polynomial.RationalFunc) *mrTestSetting {
	t.Helper()
	s := &mrTestSetting{t: t, n: n, x: mrVar("x"), th: mrVar("theta"), field: polynomial.NewDifferentialField("x")}
	var err error
	if log {
		err = s.field.AddLogExtension(operand(s.x), "theta")
	} else {
		err = s.field.AddExpExtension(operand(s.x), "theta")
	}
	if err != nil {
		t.Fatal(err)
	}
	F := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), n).Sub(polynomial.NewPolyOverFieldVar("y")).Sub(polynomial.NewPolyOverFieldConst(s.th))
	if err := s.field.AddAlgebraicExtension(F, "y"); err != nil {
		t.Fatal(err)
	}
	s.ext = NewAlgebraicExtension(F, "theta", "y")
	s.D = s.field.DerivOp
	return s
}

func TestMixedRischNonBinomial(t *testing.T) {
	one := polynomial.NewRationalOne()
	for _, log := range []bool{false, true} {
		for _, n := range []int{2, 3} {
			t.Run(fmt.Sprintf("log=%v/n=%d", log, n), func(t *testing.T) {
				s := mrGeneralSetting(t, log, n, func(x *polynomial.RationalFunc) *polynomial.RationalFunc { return x })
				f := s.y()
				z := s.el(s.x, one)
				s.requireSolution("coupled", f, s.rhs(f, z))
				s.requireProof("regular coefficient, simple pole", f, s.el(one.Div(s.th.Add(one))))
				g := s.deriv(s.el(one.Div(s.th.Add(one)), s.th))
				res, err := polynomial.RischDEGeneral(mrRationalFuncOf(t, s.el()), mrRationalFuncOf(t, g), s.D, s.field, "y")
				if err != nil || res == nil || !res.HasSolution {
					t.Fatalf("hook: %+v %v", res, err)
				}
			})
		}
	}
}

func TestMixedRischGeneralSpecialPlaces(t *testing.T) {
	one := polynomial.NewRationalOne()
	for _, log := range []bool{false, true} {
		t.Run(fmt.Sprintf("log=%v", log), func(t *testing.T) {
			s := mrGeneralSetting(t, log, 2, func(x *polynomial.RationalFunc) *polynomial.RationalFunc {
				p := x.Mul(x).Add(one)
				if log {
					return p
				}
				return one.Div(p)
			})
			// The leading coefficient of z cancels at the special place.
			z := s.el(s.th.Mul(s.th).Mul(s.th))
			if !log {
				z = s.inv(z)
			}
			f := s.deriv(z).Mul(s.inv(z)).Scale(one.Neg()).Add(s.inv(z).Mul(s.y()))
			s.requireSolution("hidden special exponent", f, s.y())
		})
	}
}

func TestMixedCurveFieldCertificate(t *testing.T) {
	x, th, one := mrVar("x"), mrVar("theta"), mrRat(1, 1)
	cv := &mrCurve{x: "x", theta: "theta", n: 2}
	for _, a := range []*polynomial.RationalFunc{th.Add(x), x.Mul(th).Div(x.Add(one))} {
		// y²−y−a is irreducible by the odd θ-degree of 1+4a.
		if !cv.certifyByEncoding(mxPoly{a.Neg(), one.Neg(), one}) {
			t.Fatalf("uncertified for %v", a)
		}
		// (y−a)(y+1), including denominators and specialized factors.
		if cv.certifyByEncoding(mxPoly{a.Neg(), one.Sub(a), one}) {
			t.Fatalf("accepted reducible curve for %v", a)
		}
	}
}
