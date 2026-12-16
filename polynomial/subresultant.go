package polynomial

import (
	"fmt"
	"math/big"
)

// SubresultantPRS computes the subresultant polynomial remainder sequence (PRS)
// of two polynomials A and B. It follows the algorithm described in the provided
// reference material.
//
// The function returns the sequence of polynomials R_i.
func SubresultantPRS(A, B *PolyOverField) ([]*PolyOverField, error) {
	return subresultantPRSWithCoefficientWorkLimit(A, B, 0)
}

func subresultantPRSWithCoefficientWorkLimit(A, B *PolyOverField, maxWork int) ([]*PolyOverField, error) {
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
	// The PRS is computed with the larger-degree polynomial first.
	// Note: For the resultant, the sign changes by (-1)^(deg(A)*deg(B)) when swapped,
	// but for the PRS sequence itself, swapping just ensures correct computation.
	if A.Degree() < B.Degree() {
		A, B = B, A
	}

	// R_0 = A, R_1 = B
	R := []*PolyOverField{A, B}
	i := 1

	// δ_1 = deg(R_0) - deg(R_1)
	delta := A.Degree() - B.Degree()

	// γ_1 = -1
	gamma := NewRationalConst(big.NewRat(-1, 1))

	// β_1 = (-1)^(δ_1 + 1)
	beta := NewRationalConst(big.NewRat(int64(pow(-1, delta+1)), 1))

	// Limit iterations to prevent infinite loop in case of degree reduction failure
	prsIter := 0
	const maxPrsIter = 100

	for !R[i].IsZero() {
		prsIter++
		if prsIter > maxPrsIter {
			return nil, fmt.Errorf("subresultant: iteration limit exceeded (degree not decreasing?)")
		}
		// Inside the loop, we are at step `i`.
		// We have R_{i-1} and R_i. We want to compute R_{i+1}.
		// The `delta` we have is δ_i.
		// The `gamma` we have is γ_i.
		// The `beta` we have is β_i.

		// Source: Bronstein/Chapter 5/page_169.png, ResidueReduce algorithm (SubResultant PRS step).
		// Use pseudo-division to obtain the pseudo-remainder without explicitly
		// forming lc(R_i)^(delta+1), which can blow up in algebraic cases.
		rem, err := polyPseudoRemainderWithCoefficientWorkLimit(R[i-1], R[i], maxWork)
		if err != nil {
			return nil, fmt.Errorf("subresultant: division failed at step %d: %w", i, err)
		}

		// Normalize the remainder
		invBeta := beta.Inv()
		if maxWork > 0 {
			scale := NewPolyOverFieldConst(invBeta)
			if estimate := polyOverFieldMulWorkEstimate(rem, scale, maxWork); estimate > maxWork {
				return nil, fmt.Errorf("%w: subresultant remainder normalization estimate %d exceeds budget %d",
					errPolynomialCoefficientWorkBudget, estimate, maxWork)
			}
		}
		nextR := rem.Mul(NewPolyOverFieldConst(invBeta))
		R = append(R, nextR)

		if nextR.IsZero() {
			break
		}

		// Now, prepare for the next iteration (i+1).
		// We need to compute δ_{i+1}, γ_{i+1}, β_{i+1}.

		// δ_{i+1} = deg(R_i) - deg(R_{i+1})
		next_delta := R[i].Degree() - nextR.Degree()

		// γ_{i+1} = (-lc(R_i))^δ_i * γ_i^(1-δ_i)
		next_gamma, next_beta, err := subresultantScalarStep(
			R[i].LeadingCoeff(), gamma, delta, next_delta, maxWork,
		)
		if err != nil {
			return nil, fmt.Errorf("subresultant: scalar update failed at step %d: %w", i, err)
		}

		// Update for next iteration
		delta = next_delta
		gamma = next_gamma
		beta = next_beta

		i++
	}

	return R, nil
}

// SubresultantPRSWithField computes the subresultant PRS while reducing coefficients
// modulo algebraic minimal polynomials in the provided field.
func SubresultantPRSWithField(A, B *PolyOverField, field *DifferentialField) ([]*PolyOverField, error) {
	return subresultantPRSWithFieldAndCoefficientWorkLimit(A, B, field, 0)
}

func subresultantPRSWithFieldAndCoefficientWorkLimit(A, B *PolyOverField, field *DifferentialField, maxWork int) ([]*PolyOverField, error) {
	return subresultantPRSWithFieldBudget(A, B, field, maxWork, 0, nil)
}

// subresultantPRSWithFieldBudget is the field PRS with two independent guardrails: maxWork bounds
// each step's sparse term-product estimate, and maxBits (Ferratica-kj3a) bounds the total
// coefficient bit size of every remainder (polyOverFieldCoefficientBits). Term counts stay flat
// while parametric coefficients swell, so only a bits bound sees that cost (see
// algebraic_factorization.go, WorkBudget). Either overrun returns errPolynomialCoefficientWorkBudget:
// "not decided here", never a verdict. peakBits, when non-nil, receives the largest remainder size
// seen (for calibration).
func subresultantPRSWithFieldBudget(A, B *PolyOverField, field *DifferentialField, maxWork, maxBits int, peakBits *int) ([]*PolyOverField, error) {
	return subresultantPRSWithFieldBudgets(A, B, field, maxWork, maxBits, 0, peakBits, nil, nil)
}

// subresultantPRSWithFieldBudgets is subresultantPRSWithFieldBudget with a third guardrail: the
// per-step product estimate polyOverFieldMulWorkEstimate(R[i-1], R[i]) is checked against
// stepWork BEFORE the pseudo-division runs (and its peak recorded in peakWork when non-nil).
// It is separate from maxWork, which bounds the products INSIDE a pseudo-division: the residue
// resultant keeps that at 0, because on its calibration run two resultants whose steps all stayed
// below 1.4e6 declined on an internal estimate. The bit check alone sees a remainder only after it
// exists: on the parametric residue resultant of 1/((d+e*x)^4*(a+c*x^2)^(3/2)) the first
// pseudo-division (a degree-72 operand with 20,200 coefficient terms, estimate 3.3e7, against at
// most 2e5 on the powers that finish) ran for minutes converting swollen dense coefficients, so no
// remainder ever reached the cap (Ferratica-js2w6).
//
// meter (Ferratica-nsczg) is the fourth guardrail, and the one that reaches INSIDE the
// steps: every field canonicalization the PRS performs -- the entry reductions of A and B, the
// per-step reductions inside the pseudo-division, the reduction of each new remainder -- charges
// the work it materializes (fieldWorkMeter) and declines when the meter trips. The other three
// inspect operands between steps; on the residue resultant of RUBI 1.3.2 row 46 presented over
// Q(a)(a^(1/3)) the operands were tiny (63 coefficient bits, weight 36) and the entry reduction
// of A alone ran for minutes, so none of them could fire.
func subresultantPRSWithFieldBudgets(A, B *PolyOverField, field *DifferentialField, maxWork, maxBits, stepWork int, peakBits, peakWork *int, meter *fieldWorkMeter) ([]*PolyOverField, error) {
	A = normalizePolyOverFieldInput(A)
	B = normalizePolyOverFieldInput(B)
	if field != nil {
		var err error
		A, err = reducePolyOverFieldForExactArithmeticMetered(A, field, meter)
		if err != nil {
			return nil, err
		}
		B, err = reducePolyOverFieldForExactArithmeticMetered(B, field, meter)
		if err != nil {
			return nil, err
		}
	}

	if B.IsZero() {
		return []*PolyOverField{A}, nil
	}
	if A.IsZero() {
		return []*PolyOverField{B}, nil
	}
	if A.Degree() < B.Degree() {
		A, B = B, A
	}

	R := []*PolyOverField{A, B}
	i := 1
	delta := A.Degree() - B.Degree()
	gamma := NewRationalConst(big.NewRat(-1, 1))
	beta := NewRationalConst(big.NewRat(int64(pow(-1, delta+1)), 1))

	// Limit iterations
	prsIter := 0
	const maxPrsIter = 100

	for !R[i].IsZero() {
		prsIter++
		if prsIter > maxPrsIter {
			return nil, fmt.Errorf("subresultant (with field): iteration limit exceeded")
		}
		// Source: Bronstein/Chapter 5/page_169.png, ResidueReduce algorithm (SubResultant PRS step).
		if stepWork > 0 || peakWork != nil {
			limit := stepWork
			if peakWork != nil {
				limit = 0
			}
			estimate := polyOverFieldMulWorkEstimate(R[i-1], R[i], limit)
			if peakWork != nil && estimate > *peakWork {
				*peakWork = estimate
			}
			if stepWork > 0 && estimate > stepWork {
				return nil, fmt.Errorf("%w: field subresultant step %d product estimate %d exceeds budget %d",
					errPolynomialCoefficientWorkBudget, i, estimate, stepWork)
			}
		}
		rem, err := polyPseudoRemainderWithFieldBudgets(R[i-1], R[i], field, maxWork, meter)
		if err != nil {
			return nil, fmt.Errorf("subresultant: division failed at step %d: %w", i, err)
		}
		if maxBits > 0 || peakBits != nil {
			bits := polyOverFieldCoefficientBits(rem, maxBits)
			if peakBits != nil && bits > *peakBits {
				*peakBits = bits
			}
			if maxBits > 0 && bits > maxBits {
				return nil, fmt.Errorf("%w: field subresultant remainder at step %d has more than %d coefficient bits",
					errPolynomialCoefficientWorkBudget, i, maxBits)
			}
		}

		// Divide by beta rather than multiplying by its inverse: the subresultant scaling factors
		// are chosen so this division is exact and the sequence stays in the coefficient domain
		// (Brown 1971 sec 3.6; Kredel 2008 sec 4.1). Multiplying by beta^-1 preserves the
		// fraction-field value but leaves beta's numerator and denominator uncancelled in the
		// representation, so they accumulate from step to step. The inverse path is retained as a
		// compatibility fallback for coefficient domains where the exactness hypothesis does not
		// hold. See subresultant_exact_beta.go.
		var nextR *PolyOverField
		if exact, ok := divideByCoefficientExactly(rem, beta); ok {
			exactBetaDivisions.Add(1)
			nextR = exact
		} else {
			exactBetaFallbacks.Add(1)
			invBeta := beta.Inv()
			if maxWork > 0 {
				scale := NewPolyOverFieldConst(invBeta)
				if estimate := polyOverFieldMulWorkEstimate(rem, scale, maxWork); estimate > maxWork {
					return nil, fmt.Errorf("%w: field subresultant remainder normalization estimate %d exceeds budget %d",
						errPolynomialCoefficientWorkBudget, estimate, maxWork)
				}
			}
			nextR = rem.Mul(NewPolyOverFieldConst(invBeta))
		}
		if field != nil {
			nextR, err = reducePolyOverFieldForExactArithmeticMetered(nextR, field, meter)
			if err != nil {
				return nil, err
			}
		}
		R = append(R, nextR)

		if nextR.IsZero() {
			break
		}

		next_delta := R[i].Degree() - nextR.Degree()
		next_gamma, next_beta, err := subresultantScalarStep(
			R[i].LeadingCoeff(), gamma, delta, next_delta, maxWork,
		)
		if err != nil {
			return nil, fmt.Errorf("subresultant (with field): scalar update failed at step %d: %w", i, err)
		}

		delta = next_delta
		gamma = next_gamma
		beta = next_beta

		i++
	}

	return R, nil
}

func subresultantScalarStep(
	lcCurrR, gamma *RationalFunc,
	delta, nextDelta, maxWork int,
) (*RationalFunc, *RationalFunc, error) {
	negLcCurrR := lcCurrR.Neg()
	if err := checkSubresultantRationalPowerWork(negLcCurrR, delta, maxWork, "leading-coefficient power"); err != nil {
		return nil, nil, err
	}
	term1 := powRationalFunc(negLcCurrR, delta)

	term2Exponent := 1 - delta
	if term2Exponent < 0 {
		term2Exponent = -term2Exponent
	}
	if err := checkSubresultantRationalPowerWork(gamma, term2Exponent, maxWork, "gamma power"); err != nil {
		return nil, nil, err
	}
	term2Power, err := rationalPow(gamma, term2Exponent)
	if err != nil {
		return nil, nil, err
	}
	term2 := term2Power
	if 1-delta < 0 {
		term2 = term2Power.Inv()
	}
	if err := checkSubresultantRationalMulWork(term1, term2, maxWork, "next gamma"); err != nil {
		return nil, nil, err
	}
	nextGamma := term1.Mul(term2)
	if maxWork > 0 && rationalFuncCoefficientWeight(nextGamma) > maxWork {
		return nil, nil, fmt.Errorf("%w: next gamma exceeds coefficient budget %d", errPolynomialCoefficientWorkBudget, maxWork)
	}

	if err := checkSubresultantRationalPowerWork(nextGamma, nextDelta, maxWork, "beta gamma power"); err != nil {
		return nil, nil, err
	}
	gammaPowDelta, err := rationalPow(nextGamma, nextDelta)
	if err != nil {
		return nil, nil, err
	}
	if err := checkSubresultantRationalMulWork(negLcCurrR, gammaPowDelta, maxWork, "next beta"); err != nil {
		return nil, nil, err
	}
	nextBeta := negLcCurrR.Mul(gammaPowDelta)
	if maxWork > 0 && rationalFuncCoefficientWeight(nextBeta) > maxWork {
		return nil, nil, fmt.Errorf("%w: next beta exceeds coefficient budget %d", errPolynomialCoefficientWorkBudget, maxWork)
	}
	return nextGamma, nextBeta, nil
}

func checkSubresultantRationalPowerWork(base *RationalFunc, exponent, maxWork int, context string) error {
	if maxWork <= 0 || exponent <= 1 {
		return nil
	}
	weight := rationalFuncCoefficientWeight(base)
	if integralSubresultantPowerEstimateExceeds(weight, exponent, maxWork) {
		return fmt.Errorf("%w: %s of weight %d to exponent %d exceeds budget %d",
			errPolynomialCoefficientWorkBudget, context, weight, exponent, maxWork)
	}
	return nil
}

func checkSubresultantRationalMulWork(a, b *RationalFunc, maxWork int, context string) error {
	if maxWork <= 0 {
		return nil
	}
	aWeight := rationalFuncCoefficientWeight(a)
	bWeight := rationalFuncCoefficientWeight(b)
	if aWeight > 0 && bWeight > maxWork/aWeight {
		return fmt.Errorf("%w: %s weights %d*%d exceed budget %d",
			errPolynomialCoefficientWorkBudget, context, aWeight, bWeight, maxWork)
	}
	return nil
}

// pow raises an integer to a power.
func pow(base, exp int) int {
	if exp == 0 {
		return 1
	}
	res := 1
	for i := 0; i < exp; i++ {
		res *= base
	}
	return res
}

// rationalPow computes r^exp for a RationalFunc.
// This is a helper to handle negative exponents, which powRationalFunc does not.
func rationalPow(r *RationalFunc, exp int) (*RationalFunc, error) {
	if exp == 0 {
		return rationalOne, nil
	}
	if r.IsZero() {
		if exp < 0 {
			return nil, fmt.Errorf("rational: division by zero in exponentiation")
		}
		return rationalZero, nil
	}

	if exp < 0 {
		inv := r.Inv()
		return powRationalFunc(inv, -exp), nil
	}
	return powRationalFunc(r, exp), nil
}

// Discriminant computes the discriminant of a polynomial P.
// Disc(P) = (-1)^(n(n-1)/2) * Resultant(P, P') / lc(P)
func Discriminant(P *PolyOverField) (*RationalFunc, error) {
	n := P.Degree()
	if n <= 0 {
		return NewRationalOne(), nil
	}
	deriv, err := P.Differentiate()
	if err != nil {
		return nil, err
	}
	resPoly, err := Resultant(P, deriv)
	if err != nil {
		return nil, err
	}

	// Resultant returns a PolyOverField (constant polynomial).
	// Extract the constant RationalFunc.
	if resPoly.Degree() > 0 {
		return NewRationalZero(), nil
	}
	res := resPoly.Const
	if res == nil {
		res = NewRationalZero()
	}

	// Divide by lc(P)
	lc := P.LeadingCoeff()
	res = res.Div(lc)

	// Sign correction
	signExp := (n * (n - 1)) / 2
	if signExp%2 != 0 {
		res = res.Neg()
	}
	return res, nil
}
