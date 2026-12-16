package polynomial

import (
	"errors"
	"fmt"
	"strings"
)

// rationalLogPartByPoleRoots constructs the squarefree case of Bronstein,
// Symbolic Integration I, Chapter 2, Theorem 2.7.1 (printed pp.54-55):
//
//	integral A(t)/D(t) dt = sum_{D(alpha)=0} H(alpha) log(t-alpha),
//	H = A * (D')^{-1} mod D.
//
// Equations (2.10) and (2.12), with i=1, compute H by rational operations
// over the constant field. This avoids eliminating the residue variable when
// a Rothstein-Trager PRS exceeds its coefficient-work budget. The denominator
// need not be irreducible or monic; scaling D scales H by its inverse.
// maxPoleRootInverseCoefficientTerms is the coefficient-weight budget of the extended Euclid for
// (D')^{-1} mod D in rationalLogPartByPoleRoots (section 7 note at its use): five times the
// residue resultant's budget. The rational RUBI rows this fallback answers reach intermediates
// above 10000 terms and finish in seconds (1/((a+c/x^2+b/x)*x^4*(d+e*x)) in 16 s); the quartic
// image of x^4*sqrt(d+e*x^2)/(a+b*x^2+c*x^4) that never returned exceeds this cap by orders of
// magnitude.
const maxPoleRootInverseCoefficientTerms = 5 * maxResidueResultantCoefficientTerms

func rationalLogPartByPoleRoots(num, den *PolyOverField, field *DifferentialField) ([]LogPart, error) {
	if num == nil || den == nil {
		return nil, fmt.Errorf("pole-root logarithms: missing numerator or denominator")
	}
	num = normalizePolyOverFieldInput(num)
	den = normalizePolyOverFieldInput(den)
	variable := den.Var
	D := CreateBaseDiffOperator(variable)
	if field != nil {
		variable = field.BaseVar
		D = field.DerivOp
	}
	if variable == "" || D == nil || (den.Var != "" && den.Var != variable) || (num.Var != "" && num.Var != variable) {
		return nil, fmt.Errorf("pole-root logarithms: incompatible rational integration variable")
	}
	dVariable := D.DerivRationalFunc(NewRationalFunc(NewPolyVar(variable), polyOne))
	if dVariable == nil || !rationalPoleRootCoefficientIsZero(dVariable.Sub(rationalOne), field) {
		return nil, fmt.Errorf("pole-root logarithms: integration variable derivative is not certified one")
	}
	if !poleRootPolynomialCoefficientsConstant(num, D, field) || !poleRootPolynomialCoefficientsConstant(den, D, field) {
		return nil, fmt.Errorf("pole-root logarithms: coefficients are not certified constants")
	}
	if field != nil {
		var err error
		num, err = ReducePolyOverFieldModuloField(num, field)
		if err != nil {
			return nil, fmt.Errorf("pole-root logarithms: numerator reduction: %w", err)
		}
		den, err = ReducePolyOverFieldModuloField(den, field)
		if err != nil {
			return nil, fmt.Errorf("pole-root logarithms: denominator reduction: %w", err)
		}
	}
	if den.IsZero() || den.Degree() < 1 || num.Degree() >= den.Degree() {
		return nil, fmt.Errorf("pole-root logarithms: fraction is not proper with a nonconstant denominator")
	}
	if num.IsZero() {
		return nil, nil
	}
	denDerivative, err := den.Differentiate()
	if err != nil {
		return nil, fmt.Errorf("pole-root logarithms: denominator derivative: %w", err)
	}
	if field != nil && field.HasAlgebraicConstants() {
		gcd, gcdErr := PolyGCDModuloField(den, denDerivative, field)
		if gcdErr != nil || gcd == nil || gcd.IsZero() || gcd.Degree() != 0 {
			return nil, fmt.Errorf("pole-root logarithms: denominator is not squarefree in the constant field: %v", gcdErr)
		}
	}
	// CLAUDE.md section 7 override (Ferratica-g85c4): this construction is the FALLBACK
	// after the Rothstein-Trager elimination exceeded its coefficient-work budget, and it had no
	// budget of its own. Over Q(params) the extended Euclid for (D')^{-1} mod D compounds the
	// coefficient fractions at every step: the quartic image of RUBI 1.2.2.4's
	// x^4*sqrt(d+e*x^2)/(a+b*x^2+c*x^4) under the Euler chart never returned from it. The same
	// structural budget as the residue resultant bounds the remainders and cofactors; past it the
	// construction declines with the budget error, which the caller already treats as "not
	// handled" (never a verdict). The correct version has no cap.
	inverse, err := polyModInverseWeightBudgeted(denDerivative, den, maxPoleRootInverseCoefficientTerms)
	if err != nil {
		if errors.Is(err, errPolynomialCoefficientWorkBudget) {
			return nil, fmt.Errorf("pole-root logarithms: %w", err)
		}
		return nil, fmt.Errorf("pole-root logarithms: denominator is not certified squarefree: %w", err)
	}
	if field != nil && field.HasAlgebraicConstants() {
		// Formal Euclidean arithmetic can divide by a coefficient that vanishes
		// under a constant's minimal polynomial. Check before identities have a
		// chance to cancel such an undefined inverse.
		valid := func(c *RationalFunc) bool {
			return c == nil || (c.Den != nil && CertifyZeroInField(NewRationalFunc(c.Den, polyOne), field).Status == ZeroInFieldNonZero)
		}
		if !valid(inverse.Const) {
			return nil, fmt.Errorf("pole-root logarithms: undefined inverse coefficient")
		}
		for term := inverse.Head; term != nil; term = term.Next {
			if !valid(term.Coeff) {
				return nil, fmt.Errorf("pole-root logarithms: undefined inverse coefficient")
			}
		}
	}
	// Checking the inverse identity in the actual coefficient field also proves
	// squarefreeness when algebraic constants have defining relations.
	if err := rationalPoleRootCertifyRemainderZero(denDerivative.Mul(inverse).Sub(NewPolyOverFieldConst(rationalOne)), den, field); err != nil {
		return nil, fmt.Errorf("pole-root logarithms: inverse certificate: %w", err)
	}
	rootCoefficient, err := polyReduceMod(num.Mul(inverse), den)
	if err != nil {
		return nil, fmt.Errorf("pole-root logarithms: residue polynomial: %w", err)
	}
	if field != nil {
		rootCoefficient, err = ReducePolyOverFieldModuloField(rootCoefficient, field)
		if err != nil {
			return nil, fmt.Errorf("pole-root logarithms: residue coefficient reduction: %w", err)
		}
	}
	if !poleRootPolynomialCoefficientsConstant(rootCoefficient, D, field) {
		return nil, fmt.Errorf("pole-root logarithms: residues are not certified constants")
	}
	if err := rationalPoleRootCertifyRemainderZero(rootCoefficient.Mul(denDerivative).Sub(num), den, field); err != nil {
		return nil, fmt.Errorf("pole-root logarithms: derivative reconstruction certificate: %w", err)
	}
	rootVariable := rationalPoleRootBoundVariable(num, den, field)
	return []LogPart{{
		CoeffPoly:     clonePolyOverFieldWithVar(den, rootVariable),
		RootCoeffPoly: clonePolyOverFieldWithVar(rootCoefficient, rootVariable),
		ArgPoly: NewPolyOverFieldVar(variable).Sub(NewPolyOverFieldConst(
			NewRationalFunc(NewPolyVar(rootVariable), polyOne))),
	}}, nil
}

func rationalPoleRootCoefficientIsZero(c *RationalFunc, field *DifferentialField) bool {
	return c == nil || c.IsZero() || IsZeroInField(c, field)
}

func rationalPoleRootCertifyRemainderZero(p, modulus *PolyOverField, field *DifferentialField) error {
	remainder, err := polyReduceMod(p, modulus)
	if err != nil {
		return err
	}
	if field != nil {
		remainder, err = ReducePolyOverFieldModuloField(remainder, field)
		if err != nil {
			return err
		}
	}
	if !rationalPoleRootCoefficientIsZero(remainder.Const, field) {
		return fmt.Errorf("nonzero or unproved constant remainder")
	}
	for term := remainder.Head; term != nil; term = term.Next {
		if !rationalPoleRootCoefficientIsZero(term.Coeff, field) {
			return fmt.Errorf("nonzero or unproved remainder coefficient at degree %d", term.Exp)
		}
	}
	return nil
}

func rationalPoleRootBoundVariable(num, den *PolyOverField, field *DifferentialField) string {
	used := collectVariables(num, den)
	if field != nil {
		used[field.BaseVar] = struct{}{}
		for _, extension := range field.Extensions {
			if extension != nil {
				used[extension.Var] = struct{}{}
			}
		}
		if field.ConstField != nil {
			used[field.ConstField.ConstVar] = struct{}{}
		}
		if field.DerivOp != nil {
			for variable := range field.DerivOp.VarDeriv {
				used[variable] = struct{}{}
			}
			for variable := range field.DerivOp.ConstantVars {
				used[variable] = struct{}{}
			}
		}
	}
	for suffix := 0; ; suffix++ {
		candidate := "z"
		if suffix > 0 {
			candidate = fmt.Sprintf("z%d", suffix)
		}
		exists := false
		for name := range used {
			if strings.EqualFold(name, candidate) {
				exists = true
				break
			}
		}
		if !exists {
			return candidate
		}
	}
}
