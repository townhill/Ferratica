package polynomial

import (
	"math/big"
	"testing"

	"ferratica/parser"
)

func o8gwxConsumerPolynomial(t *testing.T, text, variable string) *PolyOverField {
	t.Helper()
	expr, errs := parser.Parse(text)
	if len(errs) != 0 {
		t.Fatalf("parse %q: %v", text, errs)
	}
	p, err := BuildPolyOverField(expr, variable)
	if err != nil {
		t.Fatalf("build %q: %v", text, err)
	}
	return p
}

func TestNegateIntegrationLogPartGeneralizedPreservesPairing(t *testing.T) {
	for _, coefficient := range []string{"1/2", "1+3*z/2", "z^2+2"} {
		t.Run(coefficient, func(t *testing.T) {
			lp := LogPart{
				CoeffPoly:     o8gwxConsumerPolynomial(t, "z^2+1", "z"),
				ArgPoly:       o8gwxConsumerPolynomial(t, "x-z", "x"),
				RootCoeffPoly: o8gwxConsumerPolynomial(t, coefficient, "z"),
				IsArctan:      true,
			}
			before := lp.RootCoeffPoly.String()
			got := negateIntegrationLogPart(lp)
			if got.CoeffPoly != lp.CoeffPoly || got.ArgPoly != lp.ArgPoly || got.IsArctan != lp.IsArctan || got.AlgebraicCoeff != lp.AlgebraicCoeff {
				t.Fatal("negation changed the bound roots, their argument pairing, or metadata")
			}
			if got.RootCoeffPoly == nil || !got.RootCoeffPoly.Add(lp.RootCoeffPoly).IsZero() {
				t.Fatalf("coefficient was not negated: %v", got.RootCoeffPoly)
			}
			if lp.RootCoeffPoly.String() != before {
				t.Fatal("negation mutated the source coefficient")
			}
			back := negateIntegrationLogPart(got)
			if !back.RootCoeffPoly.Sub(lp.RootCoeffPoly).IsZero() {
				t.Fatal("double negation did not restore the coefficient")
			}
		})
	}
}

func TestNegateIntegrationLogPartGeneralizedDifferentiatesExactly(t *testing.T) {
	// For squarefree P, d(sum c(z)*log(x-z))/dx = (c*P' mod P)(x)/P(x).
	// These expectations also follow by summing the explicit roots of z^2+1
	// and z^3-z, independently of the negation helper's representation choice.
	for _, tc := range []struct {
		name, poles, coefficient, numerator string
	}{
		{"constant-quadratic", "z^2+1", "1/2", "-x"},
		{"affine-quadratic", "z^2+1", "1+3*z/2", "3-2*x"},
		{"unreduced-quadratic", "z^2+1", "z^2+2", "-2*x"},
		{"nonlinear-cubic", "z^3-z", "1+z^2", "1-5*x^2"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			lp := LogPart{
				CoeffPoly:     o8gwxConsumerPolynomial(t, tc.poles, "z"),
				ArgPoly:       o8gwxConsumerPolynomial(t, "x-z", "x"),
				RootCoeffPoly: o8gwxConsumerPolynomial(t, tc.coefficient, "z"),
			}
			gotNum, gotDen, err := differentiateLogParts([]LogPart{negateIntegrationLogPart(lp)}, CreateBaseDiffOperator("x"))
			if err != nil {
				t.Fatal(err)
			}
			wantNum := o8gwxConsumerPolynomial(t, tc.numerator, "x")
			wantDen := clonePolyOverFieldWithVar(lp.CoeffPoly, "x")
			if !gotNum.Mul(wantDen).Sub(wantNum.Mul(gotDen)).IsZero() {
				t.Fatalf("wrong negated derivative: (%s)/(%s), want (%s)/(%s)", gotNum, gotDen, wantNum, wantDen)
			}
		})
	}
}

func TestNegateIntegrationLogPartBareAndAlgebraicCoefficients(t *testing.T) {
	t.Run("bare-root", func(t *testing.T) {
		lp := LogPart{
			CoeffPoly: o8gwxConsumerPolynomial(t, "z^2+z+1", "z"),
			ArgPoly:   o8gwxConsumerPolynomial(t, "x-z", "x"),
		}
		got := negateIntegrationLogPart(lp)
		wantPoles := o8gwxConsumerPolynomial(t, "z^2-z+1", "z")
		wantArg := o8gwxConsumerPolynomial(t, "x+z", "x")
		if !got.CoeffPoly.Sub(wantPoles).IsZero() || !got.ArgPoly.Sub(wantArg).IsZero() || got.RootCoeffPoly != nil {
			t.Fatalf("bare-root negation changed: %+v", got)
		}
	})
	t.Run("algebraic-constant", func(t *testing.T) {
		minimal := NewPolyVar("theta").Mul(NewPolyVar("theta")).Sub(NewPolyConst(big.NewRat(2, 1)))
		lp := LogPart{
			ArgPoly:        o8gwxConsumerPolynomial(t, "x+1", "x"),
			AlgebraicCoeff: NewAlgebraicNumber(minimal, NewPolyVar("theta"), 1),
		}
		got := negateIntegrationLogPart(lp)
		if got.ArgPoly != lp.ArgPoly || got.AlgebraicCoeff == nil || got.AlgebraicCoeff.MinimalPoly != minimal || got.AlgebraicCoeff.RootIndex != 1 {
			t.Fatal("algebraic coefficient metadata was lost")
		}
		if !got.AlgebraicCoeff.Rep.Add(lp.AlgebraicCoeff.Rep).IsZero() {
			t.Fatal("algebraic coefficient was not negated")
		}
	})
}

func TestRiobooGeneralizedPoleRootCoefficientRemainsExact(t *testing.T) {
	for _, coefficient := range []string{"1/2", "-z/2", "z^2+2"} {
		t.Run(coefficient, func(t *testing.T) {
			lp := LogPart{
				CoeffPoly:     o8gwxConsumerPolynomial(t, "z^2+1", "z"),
				ArgPoly:       o8gwxConsumerPolynomial(t, "x-z", "x"),
				RootCoeffPoly: o8gwxConsumerPolynomial(t, coefficient, "z"),
			}
			if _, ok := tryStructuralRiobooArctan(lp, "x"); ok {
				t.Fatal("Rioboo treated a pole-root coefficient as the bare residue")
			}
			result := &IntegrationResult{LogParts: []LogPart{lp}, IsElementary: true}
			for i := 0; i < 2; i++ {
				if err := ApplyRiobooSimplification(result, "x"); err != nil {
					t.Fatal(err)
				}
				if len(result.LogParts) != 1 || len(result.RealLogParts) != 0 || len(result.ArctanParts) != 0 {
					t.Fatal("Rioboo dropped, converted, or duplicated the generalized RootSum")
				}
				got := result.LogParts[0]
				if got.CoeffPoly != lp.CoeffPoly || got.ArgPoly != lp.ArgPoly || got.RootCoeffPoly != lp.RootCoeffPoly {
					t.Fatal("Rioboo changed the retained RootSum")
				}
			}
		})
	}
}

func TestPoleRootVerifierDeclinesHiddenConstantRepeatedRoots(t *testing.T) {
	// kappa=y*v/x is a differential constant when y^2=m*x and v^2=x,
	// and kappa^2=m. Thus z^2-2*kappa*z+m has a repeated root in the
	// actual field even though a coefficient-ring gcd treating y,v,x as
	// independent may report it squarefree. Bronstein's squarefree hypothesis
	// must be certified in the field or this coefficient domain must decline.
	for _, m := range []int64{2, 3} {
		t.Run(big.NewInt(m).String(), func(t *testing.T) {
			field := NewDifferentialField("x")
			x := NewRationalFunc(NewPolyVar("x"), polyOne)
			constantM := NewRationalConst(big.NewRat(m, 1))
			for _, ext := range []struct {
				variable string
				radicand *RationalFunc
			}{
				{"y", constantM.Mul(x)},
				{"v", x},
			} {
				minimal := NewPolyOverFieldMonomial(ext.variable, rationalOne, 2).
					Add(NewPolyOverFieldConst(ext.radicand.Neg()))
				if err := field.AddAlgebraicExtension(minimal, ext.variable); err != nil {
					t.Fatal(err)
				}
			}
			kappa := NewRationalFunc(NewPolyVar("y").Mul(NewPolyVar("v")), NewPolyVar("x"))
			if CertifyZeroInField(kappa.Mul(kappa).Sub(constantM), field).Status != ZeroInFieldZero {
				t.Fatal("test field did not certify kappa^2=m")
			}
			if CertifyZeroInField(field.DerivOp.DerivRationalFunc(kappa), field).Status != ZeroInFieldZero {
				t.Fatal("test field did not certify D(kappa)=0")
			}
			lp := LogPart{
				CoeffPoly: NewPolyOverFieldMonomial("z", rationalOne, 2).
					Add(NewPolyOverFieldMonomial("z", kappa.Mul(NewRationalConst(big.NewRat(-2, 1))), 1)).
					Add(NewPolyOverFieldConst(constantM)),
				ArgPoly:       o8gwxConsumerPolynomial(t, "x-z", "x"),
				RootCoeffPoly: NewPolyOverFieldConst(rationalOne),
			}
			if _, err := differentiatePoleRootLogPart(lp, field.DerivOp, field); err == nil {
				t.Fatal("verifier accepted repeated roots hidden by a constant-field relation")
			}
		})
	}
}
