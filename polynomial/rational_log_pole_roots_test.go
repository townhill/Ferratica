package polynomial

import (
	"math/big"
	"testing"
)

func TestRationalLogPartByPoleRootsReconstructsDerivative(t *testing.T) {
	x := NewPolyOverFieldVar("x")
	one := NewPolyOverFieldConst(rationalOne)
	a := NewRationalFunc(NewPolyVar("a"), polyOne)
	b := NewRationalFunc(NewPolyVar("b"), polyOne)
	cases := []struct {
		name string
		num  *PolyOverField
		den  *PolyOverField
	}{
		{"linear_nonmonic", one, x.Mul(NewPolyOverFieldConst(NewRationalConst(big.NewRat(3, 1)))).Add(one)},
		{"reducible_cubic", x.Add(one), x.Mul(x.Mul(x).Add(one))},
		{"two_quadratics_and_origin", x.Mul(x).Add(one), x.Mul(x.Mul(x).Add(one)).Mul(x.Mul(x).Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1)))))},
		{"symbolic_cubic", x.Mul(NewPolyOverFieldConst(a)).Add(NewPolyOverFieldConst(b)), PolyPow(x, 3).Add(x.Mul(NewPolyOverFieldConst(a))).Add(one)},
		{"rational_constant_coefficients", x.Add(NewPolyOverFieldConst(a.Div(b))), PolyPow(x, 3).Add(one)},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			field := NewDifferentialField("x")
			parts, err := rationalLogPartByPoleRoots(tc.num, tc.den, field)
			if err != nil || len(parts) != 1 {
				t.Fatalf("pole-root construction: parts=%d, err=%v", len(parts), err)
			}
			lp := parts[0]
			if lp.RootCoeffPoly == nil || lp.RootCoeffPoly.Degree() >= lp.CoeffPoly.Degree() {
				t.Fatalf("residue coefficient is not reduced: %v", lp.RootCoeffPoly)
			}
			reconstructed := rationalPoleRootsTestDerivativeNumerator(t, lp, "x")
			if !rationalPoleRootsTestPolyZero(reconstructed.Sub(tc.num), field) {
				t.Fatalf("root-sum derivative numerator = %s, want %s", reconstructed, tc.num)
			}
		})
	}
}

// Reconstruct the derivative independently by taking the Newton-sum trace of
// H(z)*(D(x)-D(z))/(x-z). At a root z this is D(x)*H(z)/(x-z).
func rationalPoleRootsTestDerivativeNumerator(t *testing.T, lp LogPart, variable string) *PolyOverField {
	t.Helper()
	q := lp.CoeffPoly
	qMonic, _, err := PolyMonic(q)
	if err != nil {
		t.Fatal(err)
	}
	qRoot, err := polyOverFieldToRationalFuncMultivariate(q)
	if err != nil {
		t.Fatal(err)
	}
	quotient, remainder, err := PolyDivide(clonePolyOverFieldWithVar(q, variable).Sub(NewPolyOverFieldConst(qRoot)), lp.ArgPoly)
	if err != nil || !remainder.IsZero() {
		t.Fatalf("divided difference: remainder=%v, err=%v", remainder, err)
	}
	traceCoefficient := func(coefficient *RationalFunc) *RationalFunc {
		element, err := polyOverFieldToZElement(NewPolyOverFieldConst(coefficient), q.Var, qMonic)
		if err != nil {
			t.Fatal(err)
		}
		element, err = polyReduceMod(lp.RootCoeffPoly.Mul(element), qMonic)
		if err != nil {
			t.Fatal(err)
		}
		trace, err := traceOfZElement(element, qMonic)
		if err != nil {
			t.Fatal(err)
		}
		return trace
	}
	result := NewPolyOverFieldConst(traceCoefficient(rfOrZero(quotient.Const)))
	for term := quotient.Head; term != nil; term = term.Next {
		result = result.Add(NewPolyOverFieldMonomial(variable, traceCoefficient(term.Coeff), term.Exp))
	}
	return result
}

func rationalPoleRootsTestPolyZero(p *PolyOverField, field *DifferentialField) bool {
	if !rationalPoleRootCoefficientIsZero(p.Const, field) {
		return false
	}
	for term := p.Head; term != nil; term = term.Next {
		if !rationalPoleRootCoefficientIsZero(term.Coeff, field) {
			return false
		}
	}
	return true
}

func TestRationalLogPartByPoleRootsDeclinesUnprovedHypotheses(t *testing.T) {
	x := NewPolyOverFieldVar("x")
	one := NewPolyOverFieldConst(rationalOne)
	quadratic := x.Mul(x).Add(one)
	nonconstant := NewRationalFunc(NewPolyVar("u"), polyOne)
	field := NewDifferentialField("x")
	field.DerivOp.VarDeriv["u"] = rationalOne
	modifiedDerivation := NewDifferentialField("x")
	modifiedDerivation.DerivOp.VarDeriv["x"] = NewRationalConst(big.NewRat(2, 1))
	hiddenConstantField := NewDifferentialField("x")
	hiddenConstantField.Extensions = []*Extension{{Var: "u", Type: ExtensionPrimitive, Deriv: rationalZero}}
	cases := []struct {
		name  string
		num   *PolyOverField
		den   *PolyOverField
		field *DifferentialField
	}{
		{"repeated_poles", one, quadratic.Mul(quadratic), field},
		{"nonconstant_numerator_coefficient", NewPolyOverFieldConst(nonconstant), quadratic, field},
		{"nonconstant_denominator_coefficient", one, quadratic.Add(NewPolyOverFieldConst(nonconstant)), field},
		{"hidden_constant_function_generator", NewPolyOverFieldConst(nonconstant), quadratic, hiddenConstantField},
		{"coefficient_contains_integration_variable", NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("x"), polyOne)), quadratic, field},
		{"variable_derivative_not_one", one, quadratic, modifiedDerivation},
		{"improper_fraction", PolyPow(x, 3), quadratic, field},
		{"constant_denominator", one, one, field},
		{"wrong_variable", one, NewPolyOverFieldVar("t"), field},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := rationalLogPartByPoleRoots(tc.num, tc.den, tc.field); err == nil {
				t.Fatal("accepted a fraction without proving the pole-root hypotheses")
			}
		})
	}
}

func TestRationalLogPartByPoleRootsUsesFreshRoot(t *testing.T) {
	variable := NewPolyOverFieldVar("z")
	parameter := NewRationalFunc(NewPolyVar("z1"), polyOne)
	num := variable.Add(NewPolyOverFieldConst(parameter))
	den := PolyPow(variable, 3).Add(NewPolyOverFieldConst(rationalOne))
	field := NewDifferentialField("z")
	field.DerivOp.ConstantVars = map[string]bool{"z2": true}
	parts, err := rationalLogPartByPoleRoots(num, den, field)
	if err != nil || len(parts) != 1 {
		t.Fatalf("fresh-root construction failed: %v", err)
	}
	if parts[0].CoeffPoly.Var != "z3" || parts[0].RootCoeffPoly.Var != "z3" {
		t.Fatalf("bound root collides with a field symbol: %q", parts[0].CoeffPoly.Var)
	}
	reconstructed := rationalPoleRootsTestDerivativeNumerator(t, parts[0], "z")
	if !rationalPoleRootsTestPolyZero(reconstructed.Sub(num), field) {
		t.Fatalf("fresh bound root changed the derivative: %s", reconstructed)
	}
}

func TestRationalLogPartByPoleRootsConstantField(t *testing.T) {
	field := NewDifferentialField("x")
	minimal := NewPolyVar("alpha").Mul(NewPolyVar("alpha")).Sub(NewPolyConst(big.NewRat(2, 1)))
	if err := field.AddAlgebraicConstant(minimal, "alpha", 0); err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		name, numerator, denominator string
		valid                        bool
	}{
		{"squarefree", "1", "x^2+alpha", true},
		{"repeated", "2*x-2*alpha", "x^2-2*alpha*x+2", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			num := o8gwxConsumerPolynomial(t, tc.numerator, "x")
			den := o8gwxConsumerPolynomial(t, tc.denominator, "x")
			parts, err := rationalLogPartByPoleRoots(num, den, field)
			if !tc.valid {
				if err == nil {
					t.Fatal("accepted poles repeated under alpha^2=2")
				}
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			v := VerifyIntegrationResult(&IntegrationResult{IsElementary: true, LogParts: parts}, num, den, field, nil)
			if v == nil || !v.Valid || v.IsSkipped() {
				t.Fatalf("constant-field result not verified: %+v", v)
			}
		})
	}
}

func TestRationalLogPartByPoleRootsCaseFoldedFreshRoot(t *testing.T) {
	field := NewDifferentialField("Z")
	field.DerivOp.ConstantVars = map[string]bool{"Z1": true}
	num := o8gwxConsumerPolynomial(t, "Z1+Z", "Z")
	den := o8gwxConsumerPolynomial(t, "Z^3+1", "Z")
	parts, err := rationalLogPartByPoleRoots(num, den, field)
	if err != nil {
		t.Fatal(err)
	}
	if len(parts) != 1 || parts[0].CoeffPoly.Var != "z2" {
		t.Fatalf("captured a case-folded symbol: %+v", parts)
	}
}
