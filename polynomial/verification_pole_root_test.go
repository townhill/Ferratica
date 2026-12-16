package polynomial

import (
	"math/big"
	"testing"
)

func TestPoleRootLogDerivativePullbacks(t *testing.T) {
	for _, tc := range []struct{ name, argument, numerator, denominator string }{
		{"identity", "x-z", "5*x^2-1", "x^3-x"},
		{"reciprocal", "1/x-z", "x^2-5", "x-x^3"},
		{"quadratic", "x^2-z", "10*x^5-2*x", "x^6-x^2"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			lp := LogPart{
				CoeffPoly:     o8gwxConsumerPolynomial(t, "z^3-z", "z"),
				RootCoeffPoly: o8gwxConsumerPolynomial(t, "1+z^2", "z"),
				ArgPoly:       o8gwxConsumerPolynomial(t, tc.argument, "u"),
			}
			got, err := differentiatePoleRootLogPart(lp, CreateBaseDiffOperator("x"), NewDifferentialField("x"))
			if err != nil {
				t.Fatal(err)
			}
			wantNum := o8gwxConsumerPolynomial(t, tc.numerator, "u")
			wantDen := o8gwxConsumerPolynomial(t, tc.denominator, "u")
			if !got.num.Mul(wantDen).Sub(wantNum.Mul(got.den)).IsZero() {
				t.Fatalf("derivative (%s)/(%s), want (%s)/(%s)", got.num, got.den, wantNum, wantDen)
			}
		})
	}
}

func TestPoleRootLogVerifierRejectsCorruptedCoefficient(t *testing.T) {
	field := NewDifferentialField("x")
	lp := LogPart{
		CoeffPoly:     o8gwxConsumerPolynomial(t, "z^3-z", "z"),
		RootCoeffPoly: o8gwxConsumerPolynomial(t, "1+z^2", "z"),
		ArgPoly:       o8gwxConsumerPolynomial(t, "x-z", "x"),
	}
	fNum := o8gwxConsumerPolynomial(t, "5*x^2-1", "x")
	fDen := o8gwxConsumerPolynomial(t, "x^3-x", "x")
	result := &IntegrationResult{IsElementary: true, LogParts: []LogPart{lp}}
	verification := VerifyIntegrationResult(result, fNum, fDen, field, nil)
	if verification == nil || !verification.Valid || verification.IsSkipped() {
		t.Fatalf("valid nonlinear root coefficient was not verified: %+v", verification)
	}
	result.LogParts[0].RootCoeffPoly = o8gwxConsumerPolynomial(t, "2+z^2", "z")
	verification = VerifyIntegrationResult(result, fNum, fDen, field, nil)
	if verification == nil || verification.Valid || verification.IsSkipped() {
		t.Fatalf("corrupted nonlinear root coefficient accepted: %+v", verification)
	}
}

func TestPoleRootLogDerivativeRejectsInvalidDomain(t *testing.T) {
	for _, tc := range []struct{ name, poles, coefficient, argument string }{
		{"repeated-poles", "(z-1)^2", "1", "x-z"},
		{"moving-poles", "z^2-x", "1", "x-z"},
		{"moving-coefficient", "z^2+1", "x+z", "x-z"},
		{"wrong-root-variable", "z^2+1", "w+1", "x-z"},
		{"nonlinear-root-argument", "z^2+1", "1", "x-z^2"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			coeffVar := "z"
			if tc.name == "wrong-root-variable" {
				coeffVar = "w"
			}
			lp := LogPart{
				CoeffPoly:     o8gwxConsumerPolynomial(t, tc.poles, "z"),
				RootCoeffPoly: o8gwxConsumerPolynomial(t, tc.coefficient, coeffVar),
				ArgPoly:       o8gwxConsumerPolynomial(t, tc.argument, "x"),
			}
			if _, err := differentiatePoleRootLogPart(lp, CreateBaseDiffOperator("x"), NewDifferentialField("x")); err == nil {
				t.Fatal("accepted an uncertified pole-root derivative")
			}
		})
	}
}

func TestPoleRootLogDerivativeRejectsUndefinedConstantPullback(t *testing.T) {
	field := NewDifferentialField("x")
	minimal := NewPolyVar("alpha").Mul(NewPolyVar("alpha")).Sub(NewPolyConst(big.NewRat(2, 1)))
	if err := field.AddAlgebraicConstant(minimal, "alpha", 0); err != nil {
		t.Fatal(err)
	}
	lp := LogPart{
		CoeffPoly:     o8gwxConsumerPolynomial(t, "z^2-2", "z"),
		RootCoeffPoly: o8gwxConsumerPolynomial(t, "1", "z"),
		ArgPoly:       o8gwxConsumerPolynomial(t, "alpha-z", "x"),
	}
	if _, err := differentiatePoleRootLogPart(lp, field.DerivOp, field); err == nil {
		t.Fatal("accepted an identically zero logarithm argument")
	}
}

func TestPoleRootLogVerifierLegacyZeroCoefficient(t *testing.T) {
	lp := LogPart{
		CoeffPoly:     o8gwxConsumerPolynomial(t, "z^2+1", "z"),
		RootCoeffPoly: NewPolyOverFieldZero(),
		ArgPoly:       o8gwxConsumerPolynomial(t, "x-z", "x"),
	}
	n, d, err := differentiateLogParts([]LogPart{lp}, CreateBaseDiffOperator("x"))
	if err != nil {
		t.Fatal(err)
	}
	wantNum := o8gwxConsumerPolynomial(t, "-2", "x")
	wantDen := o8gwxConsumerPolynomial(t, "x^2+1", "x")
	if !n.Mul(wantDen).Sub(wantNum.Mul(d)).IsZero() {
		t.Fatal("zero sentinel disagrees with the legacy rendered coefficient z")
	}
}
