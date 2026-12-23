package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// Prop 2.13, independent square-root directions. For an odd differential
// h=a·y, y²=g, the finite residue polynomial is even. If the nonzero
// roots of S are rational, group them modulo rational squares. The
// square roots of distinct square classes are Q-linearly independent:
// in the multiquadratic field they have different Galois characters.
// For each class q, Y=y/sqrt(q) puts precisely its residue direction
// over the original field on the twist Y²=g/q. All these twists become
// isomorphic after extending constants. Treat only zero residues at
// infinity here, so no place there can be missing from any divisor.
// Residues of higher degree, and square roots this descent declines, go to
// mixed_log_part_algebraic.go (Ferratica-klnpt).
type quadraticResidueClass struct {
	q *big.Rat
	// For each root r of S in this class, the residues after dividing
	// by sqrt(q) are ±sqrt(r/q), each with the multiplicity of r.
	roots          []*big.Rat
	multiplicities []int
}

func quadraticResidueClasses(S *polynomial.PolyOverField) []quadraticResidueClass {
	roots, mults, why := mixedRationalRootMultiplicities(S)
	if why != "" {
		return nil
	}
	var classes []quadraticResidueClass
	for i, r := range roots {
		if r.Sign() == 0 {
			continue
		}
		j := 0
		for ; j < len(classes); j++ {
			if _, ok := sqrtRatIfSquare(new(big.Rat).Quo(r, classes[j].q)); ok {
				break
			}
		}
		if j == len(classes) {
			q := r
			if _, ok := sqrtRatIfSquare(r); ok {
				q = big.NewRat(1, 1)
			}
			classes = append(classes, quadraticResidueClass{q: q})
		}
		b, _ := sqrtRatIfSquare(new(big.Rat).Quo(r, classes[j].q))
		classes[j].roots = append(classes[j].roots, b)
		classes[j].multiplicities = append(classes[j].multiplicities, mults[i])
	}
	return classes
}

func mixedQuadraticResidueDescent(f, g, h *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField, inf *MixedInfiniteResidueResult) (*IntegrationResult, bool) {
	ext := basis.Extension
	if ext.MinimalPoly.Degree() != 2 || h.Rep.Degree() != 1 || !mxRFZero(h.Rep.Const) || !ext.MinimalPoly.LeadingCoeff().IsOne() {
		return nil, false
	}
	T, _ := mixedPoleDenominator(h, ext.BaseVar)
	if T == nil || T.Degree() < 1 {
		return nil, false
	}
	in, _ := newMixedResultantInput(h, T, D, field)
	if in == nil {
		return nil, false
	}
	R, _ := in.residuePolynomial()
	if R == nil || R.Degree() != 2*T.Degree() {
		return nil, false
	}
	S := polynomial.NewPolyOverFieldZero()
	for i, c := range coeffsFromPoly(R, R.Degree()+1) {
		if mxRFZero(c) {
			continue
		}
		if i%2 != 0 {
			return nil, false
		}
		S = S.Add(polynomial.NewPolyOverFieldMonomial(mixedResultantZVar, c, i/2))
	}
	classes := quadraticResidueClasses(S)
	if len(classes) == 0 || !mixedInfiniteResiduesAllZero(inf) {
		return nil, false
	}
	data, why := newMixedPlaceData(in)
	if why != "" {
		return nil, false
	}
	rest := h
	var logs []LogTerm
	for _, class := range classes {
		q := polynomial.NewRationalConst(class.q)
		// The numerator a·T of h=a·y stays unchanged. Only g and
		// the relation y²=g change, by the same nonzero factor 1/q.
		twist := *data
		twist.g = mxScale(data.g, q.Inv())
		var groups []mixedResidueGroup
		for i, r := range class.roots {
			for _, b := range []*big.Rat{r, new(big.Rat).Neg(r)} {
				found, count := twist.placesWithResidue(b)
				if count != class.multiplicities[i] {
					return nil, false
				}
				groups = append(groups, found...)
			}
		}
		divisor, H, ok := mixedResidueDivisor(groups)
		if !ok {
			return nil, false
		}
		curve, err := NewMixedRadicalCurve(2, ext.MinimalPoly.Const.Neg().Div(q).Simplify(), ext.BaseVar, ext.ExtVar)
		if err != nil {
			return nil, false
		}
		tor, err := curve.DecideTorsion(divisor)
		if err != nil || tor == nil || tor.Status == MixedTorsionUndecided {
			return nil, false
		}
		if tor.Status == MixedTorsionInfinite {
			return mixedLogCaseNonElementary(g, h, basis, D, &MixedLogCaseCertificate{
				Step:    "log part",
				Reason:  fmt.Sprintf("the independent residue direction sqrt(%s) gives divisor %s on the twist Y=y/sqrt(%s). %s", class.q.RatString(), mixedDescribeDivisor(groups, H), class.q.RatString(), tor.Reason),
				Theorem: "Bronstein 1990 Prop 2.13, pp.141–142",
			})
		}
		if tor.Status != MixedTorsionFinite || tor.Order < 1 || tor.Generator == nil {
			return nil, false
		}
		W := tor.Generator
		den := new(big.Int).Mul(big.NewInt(H), big.NewInt(int64(tor.Order)))
		coeff := polynomial.NewRationalConst(new(big.Rat).SetFrac(big.NewInt(1), den))
		terms, deriv, ok := quadraticResidueTerms(W, q, coeff, ext, D, field)
		if !ok {
			return nil, false
		}
		logs = append(logs, terms...)
		rest = rest.Add(deriv.Scale(polynomial.NewRationalFuncFromInt(-1)))
	}
	if rest.Rep.IsZero() {
		return verifyMixedCaseResult(f, &IntegrationResult{RationalPart: g, LogTerms: logs, IsElementary: true}, basis, D, field)
	}
	if zero, why := mixedFiniteResiduesAllZero(rest, basis, D, field); why != "" || !zero {
		return nil, false
	}
	if !mixedInfiniteResiduesAllZero(MixedInfiniteResidues(rest, basis, D, field)) {
		return nil, false
	}
	alg := SolveLogarithmicGlobalAlgebraicPart(rest, D, field)
	switch alg.Status {
	case GlobalAlgebraicPartSolved:
		return mixedLogCaseElementary(f, g, alg, basis, D, field, logs...)
	case GlobalAlgebraicPartNoSolution:
		return mixedLogCaseNonElementary(g, h, basis, D, &MixedLogCaseCertificate{
			Step:    "algebraic part",
			Reason:  fmt.Sprintf("after removing the logarithms for %d independent square classes every residue vanishes. Equation %d of (S_log2): %s", len(classes), alg.Equation, alg.Reason),
			Theorem: "Bronstein 1990 Prop 2.13, pp.141–142 and " + alg.Theorem,
		})
	}
	return nil, false
}

// The involution Y -> −Y sends the divisor to its negative. Hence the
// odd part of c log W has exactly the prescribed residues. Multiply by
// sqrt(q) and use Y=y/sqrt(q). This gives the trace of z log(W1 y+2z W0/c)
// over z²=q c²/4. Its derivative is c y times the Y coefficient of DW/W.
// Verify this projection on the original curve before using a negative
// decision on the residue-free remainder.
func quadraticResidueTerms(W *AlgebraicFunction, q, c *polynomial.RationalFunc, ext *AlgebraicExtension, D *polynomial.DiffOperator, field *polynomial.DifferentialField) ([]LogTerm, *AlgebraicFunction, bool) {
	if W.Rep == nil || W.Rep.Degree() != 1 || mxRFZero(W.Rep.Const) {
		return nil, nil, false
	}
	dw, err := W.Deriv(D)
	if err != nil || dw == nil {
		return nil, nil, false
	}
	inv, err := W.Inv()
	if err != nil || inv == nil {
		return nil, nil, false
	}
	logDerivative := dw.Mul(inv)
	if logDerivative.Rep.Degree() != 1 {
		return nil, nil, false
	}
	deriv := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, logDerivative.Rep.LeadingCoeff().Mul(c).Simplify(), 1), ext)
	half := c.Div(polynomial.NewRationalFuncFromInt(2))
	var terms []LogTerm
	if q.IsOne() {
		w0 := polynomial.NewPolyOverFieldConst(W.Rep.Const)
		w1 := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, W.Rep.LeadingCoeff(), 1)
		terms = []LogTerm{{Coeff: half, Argument: NewAlgebraicFunction(w0.Add(w1), ext)}, {Coeff: half.Neg(), Argument: NewAlgebraicFunction(w0.Sub(w1), ext)}}
	} else {
		terms = []LogTerm{mixedQuadraticTrace(ext, field, q.Mul(half).Mul(half).Simplify(), W.Rep.LeadingCoeff().Mul(mxVarRF(ext.ExtVar)), W.Rep.Const.Div(half))}
	}
	_, ok := verifyMixedCaseResult(deriv, &IntegrationResult{IsElementary: true, LogTerms: terms}, specializedPowerBasis(ext, 2), D, field)
	return terms, deriv, ok
}

// Sum z log(A+B z) over the conjugate roots z²=q.
func mixedQuadraticTrace(ext *AlgebraicExtension, field *polynomial.DifferentialField, q, A, B *polynomial.RationalFunc) LogTerm {
	z := "z"
	for z == field.BaseVar || z == ext.ExtVar || field.GetExtension(z) != nil || rationalFuncHasVar(ext.MinimalPoly.Const, z) || rationalFuncHasVar(A, z) || rationalFuncHasVar(B, z) {
		z += "z"
	}
	P := polynomial.NewPolyOverFieldMonomial(z, polynomial.NewRationalOne(), 2).Sub(polynomial.NewPolyOverFieldConst(q))
	arg := polynomial.NewPolyOverFieldConst(A).Add(polynomial.NewPolyOverFieldMonomial(z, B, 1))
	return LogTerm{CoeffPoly: P, AlgArgument: arg, ExplicitRootPair: true}
}
