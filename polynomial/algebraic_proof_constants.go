package polynomial

// Proofs over an algebraic curve and the values of the builder's constants (Ferratica-hei75).
//
// The algebraic core treats every constant symbol as an indeterminate, like a parameter. That is what a declared
// parameter is. A constant of the builder is a name for an expression with a value of its own, log(x^2) - 2*log(x)
// or arctan(u) + arccot(u) - pi/2, and a statement that holds for the indeterminate can fail at that value. With
// C = log(x^2) - 2*log(x), which is 0 for Re x > 0 (Corless-Jeffrey 1996, eq. 5, p.29),
//
//	sqrt(x^4 + x^2 + C*x)/x
//
// is an elliptic integral of the third kind for the indeterminate C and elementary at C = 0. The rule is the one of
// the other generic proofs (residue_criterion_verdict.go, point 2; mixedProofBlockedByConstants for a curve over a
// logarithm or an exponential): a proof stands when no builder constant occurs in the integrand, the derivation or
// the radicals, or exactly one does and its value is known to be transcendental. An antiderivative needs no such
// rule here: its identity holds for every value of the symbol at which it is defined.
//
// An algebraic number of the constant field, sqrt(2) or i, is not such a symbol: the core computes with its minimal
// polynomial (field.ConstField), so its proof is one over K = Q(sqrt(2)). K must be a field for that. Constants stored
// with relations that miss one, sqrt(2), sqrt(3) and sqrt(6), give a ring in which sqrt(2)*sqrt(3) - sqrt(6) is a zero
// divisor and not 0, so the relations must be PROVED to define a field (algebraicConstantsFormField).

import (
	"sort"
	"strings"
)

// proofAtConstantValues returns result, without its proof when that need not hold at the values of the builder's
// constants: a non-elementary verdict on fNum/fDen in field then becomes undecided.
func proofAtConstantValues(result *IntegrationResult, fNum, fDen *PolyOverField, field *DifferentialField, tracer Tracer) *IntegrationResult {
	if result == nil || result.IsElementary || field == nil || field.DerivOp == nil ||
		(strings.TrimSpace(result.NonElementaryReason) == "" && result.NonElementaryCertificate == nil) {
		return result
	}
	names, known := algebraicCaseConstants(fNum, fDen, field)
	if known && field.indeterminatesAtTheirValues(names) && algebraicConstantsFormField(field, names) {
		return result
	}
	if tracer != nil {
		tracer.AddStep("Algebraic case", "Withholding the non-elementarity proof: it treats every constant symbol as an "+
			"indeterminate, and the values of the builder's constants ("+strings.Join(names, ", ")+") may satisfy a relation at "+
			"which it fails.", "")
	}
	return &IntegrationResult{IsElementary: false}
}

// algebraicCaseConstants lists the builder constants (symbols, and generators with derivative 0) in the integrand, the derivation, the minimal polynomials of the
// algebraic generators and those of the algebraic numbers. The algebraic numbers themselves are not listed. known is
// false when a symbol there is not known to the field.
func algebraicCaseConstants(fNum, fDen *PolyOverField, field *DifferentialField) (names []string, known bool) {
	vars, tower, numbers := map[string]bool{}, map[string]bool{field.BaseVar: true}, map[string]bool{}
	addPolyOverFieldCoefficientVariables(fNum, vars)
	addPolyOverFieldCoefficientVariables(fDen, vars)
	for _, ext := range field.Extensions {
		if ext == nil {
			continue
		}
		tower[ext.Var] = true
		if ext.Type == ExtensionAlgebraic {
			addPolyOverFieldCoefficientVariables(ext.MinimalPoly, vars)
		}
	}
	for v := range tower {
		if dv := field.DerivOp.VarDeriv[v]; dv != nil {
			addRationalFuncVariables(dv, vars)
		}
	}
	if field.ConstField != nil {
		for _, number := range field.ConstField.AlgebraicConstants {
			name := algebraicConstantVariable(number)
			if name == "" {
				return nil, false
			}
			numbers[name] = true
			for _, v := range collectPolyVariables(number.MinimalPoly) {
				vars[v] = true
			}
		}
	}
	generators := constantGenerators(field, field.DerivOp)
	for v := range vars {
		switch {
		case generators[v] != nil:
			names = append(names, v)
		case tower[v] || numbers[v] || field.FreeParameters.IsDeclared(v):
		case field.DerivOp.ConstantVars[v]:
			names = append(names, v)
		default:
			return nil, false
		}
	}
	sort.Strings(names)
	return names, true
}

// algebraicConstantsFormField proves that the relations of the algebraic numbers of the constant field define a field
// over Q(parameters, transcendental), with the symbols of transcendental as indeterminates. false is a decline.
func algebraicConstantsFormField(field *DifferentialField, transcendental []string) bool {
	if !field.HasAlgebraicConstants() {
		return true
	}
	allowed := map[string]bool{}
	for _, name := range append(field.FreeParameters.Declared(), transcendental...) {
		allowed[name] = true
	}
	constants := &DifferentialField{BaseVar: field.BaseVar}
	var numbers []numericConstant
	for _, number := range field.ConstField.AlgebraicConstants {
		name := algebraicConstantVariable(number)
		relation, err := polyMVToPolyOverFieldByVar(number.MinimalPoly, name)
		if err != nil || relation.Degree() < 1 || relation.LeadingCoeff() == nil || !relation.LeadingCoeff().IsOne() {
			return false
		}
		numbers = append(numbers, numericConstant{name, relation})
		constants.Extensions = append(constants.Extensions, &Extension{Var: name, Type: ExtensionAlgebraic, MinimalPoly: relation})
	}
	return numericConstantsFormField(numbers) || nestedRadicalTowerIsField(constants, allowed, nil)
}

// numericConstantsFormField proves that A = Q[c_1, ..., c_s]/(m_1, ..., m_s) is a field, m_j the monic relation of c_j
// over the constants before it. A has dimension n = prod deg m_j over Q, and the norm of Y - theta, theta in A, is the
// characteristic polynomial of theta. If that is irreducible over Q it is the minimal polynomial of theta, so Q[theta]
// is a field of degree n inside A and equals A. A field has such a theta among the shifts sum s^i*c_i (all but finitely
// many s), so trying a few loses only completeness. The degree is bounded by maxNumericRadicalNormDegree (CLAUDE.md §7:
// a cost guard; above it nothing is proved).
func numericConstantsFormField(numbers []numericConstant) bool {
	degree, earlier := 1, map[string]bool{}
	for _, c := range numbers {
		vars := map[string]bool{}
		addPolyOverFieldCoefficientVariables(c.minPoly, vars)
		for v := range vars {
			if !earlier[v] {
				return false // a parameter, or a number that is not given before c
			}
		}
		earlier[c.name] = true
		if degree *= c.minPoly.Degree(); degree > maxNumericRadicalNormDegree {
			return false
		}
	}
	y := NewRationalFunc(NewPolyVar(numericRadicalVar), polyOne)
	for s := int64(1); s <= numericRadicalShifts; s++ {
		norm, ok := numericTowerNorm(y.Sub(numericRadicalShift(numbers, s)), numbers)
		if !ok || norm.Degree() != degree {
			continue
		}
		factors, certified, err := FactorUnivariateQCertified(norm)
		if err == nil && certified && factorsAreOneOfFullDegree(factors, degree) {
			return true
		}
	}
	return false
}

// radicalBuilderConstants lists the builder constants in the defining polynomials of the algebraic generators; they
// need not show in a generator's derivative. ok is false when a symbol there is not known to the field.
func radicalBuilderConstants(field *DifferentialField) (names []string, ok bool) {
	seen := map[string]bool{}
	generators := constantGenerators(field, field.DerivOp)
	for _, ext := range field.Extensions {
		if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil {
			continue
		}
		vars := map[string]bool{}
		addPolyOverFieldCoefficientVariables(ext.MinimalPoly, vars)
		for v := range vars {
			switch {
			case generators[v] == nil && (v == field.BaseVar || field.GetExtension(v) != nil || field.FreeParameters.IsDeclared(v)):
			case generators[v] != nil || field.DerivOp.ConstantVars[v]:
				if !seen[v] {
					seen[v] = true
					names = append(names, v)
				}
			default:
				return nil, false
			}
		}
	}
	sort.Strings(names)
	return names, true
}
