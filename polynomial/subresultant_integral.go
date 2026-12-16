package polynomial

import (
	"fmt"
	"math/big"
)

// maxIntegralSubresultantPowerTerms is an implementation guard, not a change
// to the subresultant mathematics. If the integral-domain PRS would create a
// huge coefficient power, callers such as ResidueReduce fall back to the field
// PRS plus an independent eliminant rather than exhausting memory.
const maxIntegralSubresultantPowerTerms = 20000

// maxIntegralSubresultantPseudoDivisionWork bounds the sparse coefficient
// products formed by one integral-domain pseudo-division. It uses the same scale
// as the coefficient-power guard below. The value is calibrated above the
// symbolic quadratic Euler/LRRT family while the mixed trig-radical swell
// regression still exits through this deterministic guard. Exceeding it is not
// a mathematical verdict: ResidueReduce falls back to another exact presentation
// or returns an unsupported structural-budget error.
const maxIntegralSubresultantPseudoDivisionWork = 100000

// SubresultantPRSIntegralDomain computes the subresultant PRS treating the
// coefficient domain as K[z] (an integral domain), not K(z) (a field).
//
// This is specifically for the Lazard-Rioboo-Trager algorithm in ResidueReduce,
// where coefficients may depend on the parameter z. The key difference from
// SubresultantPRS is that division by β is performed as exact polynomial division
// in K[z], never as inversion in K(z), which would introduce 1/z denominators.
//
// Per Bronstein: "this division is always exact" in the coefficient domain.
func SubresultantPRSIntegralDomain(A, B *PolyOverField, paramVar string) ([]*PolyOverField, error) {
	// Ensure inputs are normalized
	A = normalizePolyOverFieldInput(A)
	B = normalizePolyOverFieldInput(B)

	// Check for trivial cases
	if B.IsZero() {
		return []*PolyOverField{A}, nil
	}
	if A.IsZero() {
		return []*PolyOverField{B}, nil
	}

	// Handle case where deg(A) < deg(B) by swapping
	if A.Degree() < B.Degree() {
		A, B = B, A
	}

	// R_0 = A, R_1 = B
	R := []*PolyOverField{A, B}
	i := 1

	// δ_1 = deg(R_0) - deg(R_1)
	delta := A.Degree() - B.Degree()

	// γ_1 = -1 (as polynomial, not rational function)
	gamma := NewPolyConst(big.NewRat(-1, 1))

	// β_1 = (-1)^(δ_1 + 1)
	betaVal := int64(powInt(-1, delta+1))
	beta := NewPolyConst(big.NewRat(betaVal, 1))

	for !R[i].IsZero() {
		// Pseudo-division to get the next remainder (avoid inverting z-dependent LCs).
		lcCurrR := R[i].LeadingCoeff()

		// Ensure LC denominator does not depend on the parameter variable.
		if !lcCurrR.Den.IsOne() {
			if paramVar == "" || polyMVDependsOnVar(lcCurrR.Den, paramVar) {
				return nil, fmt.Errorf("subresultant (integral domain): leading coefficient has non-trivial denominator at step %d", i)
			}
		}

		lcPoly := lcCurrR.Num // This is PolyMV
		rem, err := polyPseudoRemainderWithCoefficientWorkLimit(
			R[i-1], R[i], maxIntegralSubresultantPseudoDivisionWork,
		)
		if err != nil {
			return nil, fmt.Errorf("subresultant (integral domain): division failed at step %d: %w", i, err)
		}

		// CRITICAL: Exact division by beta in K[z], not inversion in K(z)
		nextR, err := divExactByPolyMV(rem, beta, paramVar)
		if err != nil {
			return nil, fmt.Errorf("subresultant (integral domain): exact division by beta failed at step %d: %w", i, err)
		}
		R = append(R, nextR)

		if nextR.IsZero() {
			break
		}

		// Compute δ_{i+1}, γ_{i+1}, β_{i+1}
		next_delta := R[i].Degree() - nextR.Degree()

		// γ_{i+1} = (-lc(R_i))^δ_i * γ_i^(1-δ_i)
		// All in K[z] (polynomial arithmetic)
		negLcPoly := polyMVNeg(lcPoly)
		term1, err := polyMVPowIntegralLimited(negLcPoly, delta, "gamma numerator")
		if err != nil {
			return nil, err
		}

		var term2 *PolyMV
		var next_gamma *PolyMV
		if 1-delta < 0 {
			// γ^(1-δ) = 1/γ^(δ-1) - but in K[z] this must be exact division
			// For subresultant PRS with gamma starting as -1 (constant),
			// gamma^(1-delta) is just a constant: (-1)^(1-delta)
			// This is always exact because gamma is a unit in K[z].
			if gamma.Degree() == 0 && gamma.Const != nil && gamma.Const.Sign() != 0 {
				// gamma is a non-zero constant
				gammaConst := gamma.Const
				// Compute 1 / gamma^(delta-1)
				gammaPowVal := big.NewRat(1, 1)
				for j := 0; j < delta-1; j++ {
					gammaPowVal.Mul(gammaPowVal, gammaConst)
				}
				if gammaPowVal.Sign() != 0 {
					term2 = NewPolyConst(new(big.Rat).Inv(gammaPowVal))
				} else {
					term2 = polyMVOne
				}
			} else {
				// Non-constant gamma with negative exponent - need exact division
				gammaPow, err := polyMVPowIntegralLimited(gamma, delta-1, "gamma denominator")
				if err != nil {
					return nil, err
				}
				next_gamma, err = PolyMVExactDiv(term1, gammaPow)
				if err != nil || next_gamma == nil {
					if err == nil {
						err = fmt.Errorf("division yielded nil quotient")
					}
					return nil, fmt.Errorf("subresultant (integral domain): exact division by gamma failed at step %d: %w", i, err)
				}
				if err := checkIntegralSubresultantTermLimit(next_gamma, "gamma quotient"); err != nil {
					return nil, err
				}
			}
		} else {
			term2, err = polyMVPowIntegralLimited(gamma, 1-delta, "gamma multiplier")
			if err != nil {
				return nil, err
			}
		}

		if next_gamma == nil {
			next_gamma, err = polyMVMulIntegralLimited(term1, term2, "next gamma")
			if err != nil {
				return nil, err
			}
		}

		// β_{i+1} = -lc(R_i) * γ_{i+1}^δ_{i+1}
		gammaPowDelta, err := polyMVPowIntegralLimited(next_gamma, next_delta, "beta gamma power")
		if err != nil {
			return nil, err
		}
		next_beta, err := polyMVMulIntegralLimited(negLcPoly, gammaPowDelta, "next beta")
		if err != nil {
			return nil, err
		}

		// Update for next iteration
		delta = next_delta
		gamma = next_gamma
		beta = next_beta

		i++
	}

	return R, nil
}

func polyMVPowIntegralLimited(p *PolyMV, n int, context string) (*PolyMV, error) {
	if n < 0 {
		return nil, fmt.Errorf("subresultant (integral domain): negative polynomial exponent in %s", context)
	}
	if n == 0 {
		return polyOne, nil
	}
	if n == 1 {
		if err := checkIntegralSubresultantTermLimit(p, context); err != nil {
			return nil, err
		}
		return p, nil
	}
	if integralSubresultantPowerEstimateExceeds(countPolyMVTerms(p), n, maxIntegralSubresultantPowerTerms) {
		return nil, fmt.Errorf("subresultant (integral domain): coefficient-growth guard in %s: powering %d-term polynomial to exponent %d exceeds term budget %d",
			context, countPolyMVTerms(p), n, maxIntegralSubresultantPowerTerms)
	}

	result := polyOne
	base := p
	exp := n
	for exp > 0 {
		if exp%2 == 1 {
			var err error
			result, err = polyMVMulIntegralLimited(result, base, context)
			if err != nil {
				return nil, err
			}
		}
		exp /= 2
		if exp == 0 {
			break
		}
		var err error
		base, err = polyMVMulIntegralLimited(base, base, context)
		if err != nil {
			return nil, err
		}
	}
	return result, nil
}

func polyMVMulIntegralLimited(a, b *PolyMV, context string) (*PolyMV, error) {
	aTerms := countPolyMVTerms(a)
	bTerms := countPolyMVTerms(b)
	if integralSubresultantProductEstimateExceeds(aTerms, bTerms, maxIntegralSubresultantPowerTerms) {
		return nil, fmt.Errorf("subresultant (integral domain): coefficient-growth guard in %s: multiplying %d-term and %d-term polynomials exceeds term budget %d",
			context, aTerms, bTerms, maxIntegralSubresultantPowerTerms)
	}
	product := a.Mul(b)
	if err := checkIntegralSubresultantTermLimit(product, context); err != nil {
		return nil, err
	}
	return product, nil
}

func checkIntegralSubresultantTermLimit(p *PolyMV, context string) error {
	terms := countPolyMVTerms(p)
	if terms > maxIntegralSubresultantPowerTerms {
		return fmt.Errorf("subresultant (integral domain): coefficient-growth guard in %s: polynomial has %d terms, budget %d",
			context, terms, maxIntegralSubresultantPowerTerms)
	}
	return nil
}

func integralSubresultantPowerEstimateExceeds(baseTerms, exponent, limit int) bool {
	if exponent <= 0 || baseTerms <= 1 {
		return false
	}
	if limit <= 0 {
		return false
	}
	// A product of exponent terms selected from a base with baseTerms monomials
	// has at most C(baseTerms+exponent-1, exponent) distinct commutative products.
	// The previous baseTerms^exponent estimate counted every ordering separately
	// and rejected ordinary sparse PRS scalars (four terms to the 11th power has
	// at most C(14,11)=364 terms, not 4^11). Use the exact stars-and-bars bound;
	// collisions between exponent vectors can only reduce the actual term count.
	n := baseTerms + exponent - 1
	k := exponent
	if baseTerms-1 < k {
		k = baseTerms - 1
	}
	bound := big.NewInt(1)
	limitInt := big.NewInt(int64(limit))
	for i := 1; i <= k; i++ {
		bound.Mul(bound, big.NewInt(int64(n-k+i)))
		bound.Quo(bound, big.NewInt(int64(i)))
		if bound.Cmp(limitInt) > 0 {
			return true
		}
	}
	return false
}

func integralSubresultantProductEstimateExceeds(aTerms, bTerms, limit int) bool {
	if aTerms <= 0 || bTerms <= 0 {
		return false
	}
	return aTerms > limit/bTerms
}

// divExactByPolyMV performs exact division of each coefficient in p by the polynomial beta.
// Coefficient denominators must not involve paramVar, and each numerator must be divisible
// by beta.
//
// Bronstein's SubResultant (Symbolic Integration I, Sec. 1.5, p.24) runs over an integral
// domain D and states that R_{i+1} <- R/beta_i "is always exact" in D. Here D is the
// MULTIVARIATE ring Q[params, z], so this is exact multivariate division (PolyMVExactDiv).
// The univariate polyMVQuoRem cannot stand in for it: it divides only when both operands
// have the same main variable, and otherwise returns the dividend as the remainder. In
// int((c+d*x+e*x^2+f*x^3+g*x^4+h*x^5+i*x^6)/(a-b*x^4)), beta_2 = (b*(4*b*z+f))^2 has main
// variable b while the coefficient's is a, so an exact division was reported as inexact
// (Ferratica-izrbj).
func divExactByPolyMV(p *PolyOverField, beta *PolyMV, paramVar string) (*PolyOverField, error) {
	if p == nil || p.IsZero() {
		return NewPolyOverFieldZero(), nil
	}

	if beta == nil || beta.IsZero() {
		return nil, fmt.Errorf("divExactByPolyMV: division by zero")
	}

	// Handle constant beta specially
	if beta.IsConstant() && beta.Const != nil {
		return divExactByConstant(p, beta.Const)
	}

	// General case: divide each coefficient numerator by beta
	var newHead *TermOverField
	var lastTerm *TermOverField

	for t := p.Head; t != nil; t = t.Next {
		coeff := t.Coeff
		if coeff == nil || coeff.IsZero() {
			continue
		}

		// Verify Den == 1
		if !coeff.Den.IsOne() {
			if paramVar == "" || polyMVDependsOnVar(coeff.Den, paramVar) {
				return nil, fmt.Errorf("divExactByPolyMV: coefficient has non-trivial denominator")
			}
		}

		quotient, err := PolyMVExactDiv(coeff.Num, beta)
		if err != nil {
			return nil, fmt.Errorf("divExactByPolyMV: division not exact: %w", err)
		}

		newCoeff := NewRationalFunc(quotient, coeff.Den)
		newTerm := &TermOverField{
			Coeff: newCoeff,
			Exp:   t.Exp,
		}

		if newHead == nil {
			newHead = newTerm
		} else {
			lastTerm.Next = newTerm
		}
		lastTerm = newTerm
	}

	// Handle constant term
	var newConst *RationalFunc
	if p.Const != nil && !p.Const.IsZero() {
		if !p.Const.Den.IsOne() {
			if paramVar == "" || polyMVDependsOnVar(p.Const.Den, paramVar) {
				return nil, fmt.Errorf("divExactByPolyMV: constant has non-trivial denominator")
			}
		}
		quotient, err := PolyMVExactDiv(p.Const.Num, beta)
		if err != nil {
			return nil, fmt.Errorf("divExactByPolyMV: division of constant not exact: %w", err)
		}
		newConst = NewRationalFunc(quotient, p.Const.Den)
	}

	result := &PolyOverField{
		Var:   p.Var,
		Head:  newHead,
		Const: newConst,
	}

	return normalizePolyOverFieldInput(result), nil
}

// divExactByConstant divides each coefficient by a rational constant.
func divExactByConstant(p *PolyOverField, c *big.Rat) (*PolyOverField, error) {
	if c.Sign() == 0 {
		return nil, fmt.Errorf("divExactByConstant: division by zero")
	}

	// Multiply by 1/c
	invC := new(big.Rat).Inv(c)
	scalePoly := NewPolyConst(invC)
	scaleFunc := NewRationalFunc(scalePoly, NewPolyConst(big.NewRat(1, 1)))

	return p.Mul(NewPolyOverFieldConst(scaleFunc)), nil
}

// polyMVNeg negates a PolyMV.
func polyMVNeg(p *PolyMV) *PolyMV {
	return p.Mul(NewPolyConst(big.NewRat(-1, 1)))
}

// polyMVOne is the polynomial 1.
var polyMVOne = NewPolyConst(big.NewRat(1, 1))

// polyMVQuoRem performs polynomial division of a by b, returning quotient and remainder.
// This operates in the univariate polynomial ring.
func polyMVQuoRem(a, b *PolyMV) (*PolyMV, *PolyMV) {
	if b == nil || b.IsZero() {
		return nil, a
	}

	// Handle constant divisor
	if b.IsConstant() && b.Const != nil && b.Const.Sign() != 0 {
		// Divide a by constant b.Const
		invB := new(big.Rat).Inv(b.Const)
		return a.Mul(NewPolyConst(invB)), NewPolyZero()
	}

	// For non-constant divisor, we need polynomial long division
	// This is for univariate polynomials in the same variable
	if a.Var != b.Var && a.Var != "" && b.Var != "" {
		// Different variables - cannot divide
		return NewPolyZero(), a
	}

	// Use the existing polynomial division if available
	// Convert to PolyOverField and use PolyDivide, then convert back
	aField := polyMVToPolyOverFieldSimple(a)
	bField := polyMVToPolyOverFieldSimple(b)

	quo, rem, err := PolyDivide(aField, bField)
	if err != nil {
		return NewPolyZero(), a
	}

	// The coefficients of quo and rem live in the field of the OTHER variables. The former
	// back-conversion (polyOverFieldToPolyMVSimple, now removed) dropped every non-numeric
	// coefficient (and every numeric denominator), so (x·a + b) ÷ a^6 came back as q = 0, rem = 0 — reported as
	// an EXACT division by 0. Every caller trusts rem == 0, so simplifyExactRationalFunc turned
	// (a·x + b)/a^6 into 0 and Resultant, and with it AlgebraicFunction.Norm, returned 0 for
	// nonzero elements over Q(a, b). Convert faithfully, check a = q·b + rem, and otherwise
	// report "no division" (q = 0, rem = a), which no caller mistakes for exactness.
	quoMV, okQ := polyOverFieldToPolyMVExact(quo)
	remMV, okR := polyOverFieldToPolyMVExact(rem)
	if !okQ || !okR {
		return NewPolyZero(), a
	}
	if !quoMV.Mul(b).Add(remMV).Sub(a).IsZero() {
		return NewPolyZero(), a
	}
	return quoMV, remMV
}

// polyOverFieldToPolyMVExact converts p back to a PolyMV when every coefficient is a
// polynomial (a RationalFunc whose denominator is a nonzero numeric constant); ok is false
// otherwise.
func polyOverFieldToPolyMVExact(p *PolyOverField) (*PolyMV, bool) {
	if p == nil || p.IsZero() {
		return NewPolyZero(), true
	}
	r, err := PolyOverFieldToRationalFuncMultivariate(p)
	if err != nil || r == nil {
		return nil, false
	}
	if r.IsZero() {
		return NewPolyZero(), true
	}
	if r.Den == nil || r.Den.IsOne() {
		return r.Num, true
	}
	if !r.Den.IsConstant() || r.Den.Const == nil || r.Den.Const.Sign() == 0 {
		return nil, false
	}
	return r.Num.Mul(NewPolyConst(new(big.Rat).Inv(r.Den.Const))), true
}

// polyMVToPolyOverFieldSimple converts a PolyMV to PolyOverField with constant coefficients.
func polyMVToPolyOverFieldSimple(p *PolyMV) *PolyOverField {
	if p == nil || p.IsZero() {
		return NewPolyOverFieldZero()
	}

	result := NewPolyOverFieldZero()

	// Add constant term
	if p.Const != nil && p.Const.Sign() != 0 {
		result = result.Add(NewPolyOverFieldConst(NewRationalConst(p.Const)))
	}

	// Add each term
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff != nil && !t.Coeff.IsZero() {
			var coeff *RationalFunc
			if t.Coeff.Const != nil {
				coeff = NewRationalConst(t.Coeff.Const)
			}
			if coeff == nil {
				// t.Coeff is not a constant; treat it as the full polynomial coefficient.
				coeff = NewRationalFunc(t.Coeff, NewPolyConst(big.NewRat(1, 1)))
			}
			term := NewPolyOverFieldMonomial(p.Var, coeff, t.Exp)
			result = result.Add(term)
		}
	}

	return result
}

// powInt computes base^exp for integers.
func powInt(base, exp int) int {
	if exp == 0 {
		return 1
	}
	result := 1
	for i := 0; i < exp; i++ {
		result *= base
	}
	return result
}
