package algebraic

import (
	"math/big"

	"ferratica/polynomial"
)

// Branch-aware log arguments for rational residues in the mixed case (Ferratica-uj1wd).
//
// On a curve y over k(θ), θ a log or exp monomial over k (Bronstein 1990), the residues of f·dθ at the
// places over one prime θ - a of the pole support may differ from branch to branch: the integrand
// d/dx log(b + y), y^2 = e^x + 5, has residue 1 at the place (θ = b^2 - 5, y = -b) and residue 0 at its
// conjugate (y = b). The norm-gcd fallback (logTermFromNormGCD) returns a polynomial in θ alone, whose
// divisor carries both places, so its log term has residue c at both and the remainder is never exact.
//
// Trager Ch.5 §5.3 (printed pp.277-278) builds the argument from the residue field instead: over the
// prime θ - a, G - c·D' vanishes exactly at the places with residue c, and the gcd in k[y] of F(a, y)
// and A(a, y) - c·D'(a) is the local block y - y_0 that selects them. linearSupportLocalBlock is that
// construction for the orbits of irreducible factors of R(z); a rational residue is the orbit of
// z - c. The blocks are taken as global functions and their product as the argument. That is a
// candidate: the caller subtracts the logarithmic derivatives and accepts the whole log part only when
// the remainder is exact, so a block that vanishes at further places is rejected there, never shipped.

// mixedCaseCurve reports that the curve's base variable is a log or exp monomial of the field, which is
// the mixed case of Bronstein 1990.
func mixedCaseCurve(ext *AlgebraicExtension, field *polynomial.DifferentialField) bool {
	if ext == nil || field == nil || ext.BaseVar == "" || ext.BaseVar == field.BaseVar {
		return false
	}
	mono := field.GetExtension(ext.BaseVar)
	return mono != nil && (mono.Type == polynomial.ExtensionLog || mono.Type == polynomial.ExtensionExp)
}

// logTermFromRationalResidueBlocks builds c·log(v) with v the product of the local blocks of the residue
// c over the linear primes of the pole support. ok is false when the construction does not apply: not
// the mixed case, an integrand without y, a ramified residue class, no prime whose places the residue
// splits, or a block that could not be computed. It never decides anything about the integrand.
func logTermFromRationalResidueBlocks(
	A *AlgebraicFunction,
	DPrime, denom *polynomial.PolyOverField,
	basis *IntegralBasis,
	c *big.Rat,
	ramification int,
	field *polynomial.DifferentialField,
) (LogTerm, bool) {
	if A == nil || A.Rep == nil || basis == nil || c == nil || c.Sign() == 0 || ramification > 1 {
		return LogTerm{}, false
	}
	ext := basis.Extension
	if !mixedCaseCurve(ext, field) || ext.MinimalPoly == nil || ext.MinimalPoly.Degree() < 2 ||
		A.Rep.Var != ext.ExtVar || A.Rep.Degree() < 1 || denom == nil || denom.Degree() < 1 {
		return LogTerm{}, false
	}
	support := denom
	if DPrime != nil && DPrime.Degree() > 0 {
		if b, err := tragerSupportPolynomial(denom, DPrime); err == nil && b != nil && b.Degree() > 0 {
			support = b
		}
	}
	factors, err := factorTragerSupportOverCoefficientField(support, field)
	if err != nil || len(factors) == 0 {
		return LogTerm{}, false
	}
	factors = splitTragerSupportAtRamification(factors, ext, field)

	const residueVar = "z"
	P := polynomial.NewPolyOverFieldVar(residueVar).Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(c)))
	P.Var = residueVar
	cRF := polynomial.NewRationalConst(c)
	n := ext.MinimalPoly.Degree()

	var blocks []*polynomial.PolyOverField
	split := false
	for _, f := range factors {
		if f == nil || f.Degree() != 1 {
			continue
		}
		blk, ok, err := linearSupportLocalBlock(f, P, A, DPrime, ext, cRF, field)
		if err != nil {
			return LogTerm{}, false
		}
		if !ok || blk.local == nil || blk.local.Degree() < 1 {
			continue
		}
		if blk.local.Degree() < n {
			split = true
		}
		if !containsPolyOverField(blocks, blk.local) {
			blocks = append(blocks, blk.local)
		}
	}
	if !split || len(blocks) == 0 {
		return LogTerm{}, false
	}
	v := blocks[0]
	for _, b := range blocks[1:] {
		v = v.Mul(b)
	}
	v = &polynomial.PolyOverField{Var: ext.ExtVar, Head: v.Head, Const: v.Const}
	return LogTerm{Coeff: cRF, Argument: NewAlgebraicFunction(v, ext)}, true
}

func containsPolyOverField(list []*polynomial.PolyOverField, p *polynomial.PolyOverField) bool {
	for _, q := range list {
		if q.Sub(p).IsZero() {
			return true
		}
	}
	return false
}
