package polynomial

import (
	"fmt"
	"math/big"
)

// Exact square roots of polynomials and rational functions, used by the Singer-Saunders-Caviness
// Proposition 6.2 search (ssc_square_shift.go).
//
// THE ALGORITHM. Fix any monomial order. Because monomial orders are multiplicative,
// LT(Q^2) = LT(Q)^2 for every Q, so writing Q = q_1 + q_2 + ... in decreasing order gives
//
//	Q^2 = q_1^2 + 2 q_1 q_2 + (terms below 2 q_1 q_2),
//
// which determines the q_k one at a time:
//
//	q_1 = sqrt(LT(P)),   q_{k+1} = LT(P - (q_1 + ... + q_k)^2) / (2 q_1).
//
// Note the divisor is always 2*q_1, the leading term of Q, not the leading term of the partial
// sum. Each step strictly lowers the degree of the remainder, so the iteration terminates.
//
// P is a square exactly when the iteration runs to a zero remainder, with q_1 requiring the
// leading monomial to have all-even exponents and the leading coefficient to be a square.

// sscSqrtOutcome distinguishes the ways an exact square root can fail. The distinction matters:
// "not a square" is a mathematical answer that the caller may act on, whereas "needs an
// algebraic constant" means the computation was not carried out and the caller must NOT report
// a negative result.
type sscSqrtOutcome int

const (
	// sscSqrtOK means an exact square root was found.
	sscSqrtOK sscSqrtOutcome = iota
	// sscSqrtNotASquare means the element is provably not a square.
	sscSqrtNotASquare
	// sscSqrtNeedsAlgebraicConstant means the monomial structure is that of a square but a
	// coefficient's square root does not lie in the coefficient field. Over an algebraically
	// closed field of constants, as Theorem 4.2 assumes, such a root exists; this implementation
	// does not yet mint it. See ErrNeedsAlgebraicConstant.
	sscSqrtNeedsAlgebraicConstant
)

func (o sscSqrtOutcome) String() string {
	switch o {
	case sscSqrtOK:
		return "ok"
	case sscSqrtNotASquare:
		return "not a square"
	case sscSqrtNeedsAlgebraicConstant:
		return "needs an algebraic constant"
	}
	return "unknown"
}

// ErrNeedsAlgebraicConstant reports that a square root exists over the algebraic closure of the
// constants, as Theorem 4.2's hypothesis allows, but not over the constant field this
// implementation currently works in.
//
// DOCUMENTED INCOMPLETENESS (CLAUDE.md section 7). The paper takes C algebraically closed, so
// sqrt(2), sqrt(x) and so on are available and the search would continue. Returning this error
// rather than "no solution" is the safety-critical part: a decision procedure that reported
// erf-non-elementary here would be asserting a negative it never established. Minting the
// algebraic constant (the repo has AlgebraicNumber and ConstantFieldSpec for it) is the correct
// completion.
type ErrNeedsAlgebraicConstant struct {
	// Radicand is the element whose square root is required.
	Radicand string
	// Context names the computation that needed it.
	Context string
}

func (e *ErrNeedsAlgebraicConstant) Error() string {
	return fmt.Sprintf(
		"%s requires sqrt(%s), which is not in the current constant field; "+
			"Theorem 4.2 assumes C algebraically closed, so this is an incompleteness, not a negative result",
		e.Context, e.Radicand)
}

// sqrtDensePolyExact computes the exact square root of a polynomial over Q, or reports why it
// has none. The zero polynomial has square root zero.
func sqrtDensePolyExact(p densePoly) (densePoly, sscSqrtOutcome) {
	if len(p) == 0 {
		return nil, sscSqrtOK
	}

	keys := make([]string, 0, len(p))
	for k := range p {
		keys = append(keys, k)
	}
	keys = sortedMonomialKeysByDegree(keys, nil)

	leadKey := keys[0]
	leadCoeff := p[leadKey]
	if leadCoeff == nil || leadCoeff.Sign() == 0 {
		return nil, sscSqrtNotASquare
	}

	halfKey, even := halveMonomialKey(leadKey)
	if !even {
		return nil, sscSqrtNotASquare
	}
	if leadCoeff.Sign() < 0 {
		// A negative leading coefficient needs sqrt(-1), available over an algebraically closed
		// field of constants but not over Q.
		return nil, sscSqrtNeedsAlgebraicConstant
	}
	rootCoeff, exact := sqrtRational(leadCoeff)
	if !exact || rootCoeff == nil {
		return nil, sscSqrtNeedsAlgebraicConstant
	}

	q := densePoly{halfKey: new(big.Rat).Set(rootCoeff)}
	twoLead := new(big.Rat).Mul(big.NewRat(2, 1), rootCoeff)

	// Each iteration strictly lowers the degree of the remainder, and the remainder starts at
	// degree deg(P), so deg(P)+2 iterations is a hard ceiling. Exceeding it means the invariant
	// is broken; fail loudly rather than spin.
	maxIterations := monomialKeyTotalDegree(leadKey) + 2
	prevDegree := -1
	for iter := 0; ; iter++ {
		if iter > maxIterations {
			return nil, sscSqrtNotASquare
		}
		// The shared densePolySub is used; prune any zero coefficients it leaves behind so that
		// "remainder is empty" really means "remainder is zero".
		rem := prunedDensePoly(densePolySub(p, densePolyMul(q, q)))
		if len(rem) == 0 {
			return q, sscSqrtOK
		}
		remKeys := make([]string, 0, len(rem))
		for k := range rem {
			remKeys = append(remKeys, k)
		}
		remKeys = sortedMonomialKeysByDegree(remKeys, nil)
		rk := remKeys[0]
		rdeg := monomialKeyTotalDegree(rk)
		if prevDegree >= 0 && rdeg >= prevDegree {
			// No progress: the iteration cannot converge, so P is not a square.
			return nil, sscSqrtNotASquare
		}
		prevDegree = rdeg

		quotKey, divisible := divideMonomialKeys(rk, halfKey)
		if !divisible {
			return nil, sscSqrtNotASquare
		}
		coeff := new(big.Rat).Quo(rem[rk], twoLead)
		q = densePolyAddCoefficient(q, quotKey, coeff)
	}
}

// prunedDensePoly drops zero coefficients so that emptiness means the polynomial is zero.
func prunedDensePoly(p densePoly) densePoly {
	for k, v := range p {
		if v == nil || v.Sign() == 0 {
			delete(p, k)
		}
	}
	if len(p) == 0 {
		return nil
	}
	return p
}

// SqrtPolyMVExact computes the exact square root of a multivariate polynomial over Q.
func SqrtPolyMVExact(p *PolyMV) (*PolyMV, bool, error) {
	if p == nil || p.IsZero() {
		return polyZero, true, nil
	}
	root, outcome := sqrtDensePolyExact(polyMVToDense(p))
	switch outcome {
	case sscSqrtOK:
		return densePolyToPolyMV(root), true, nil
	case sscSqrtNeedsAlgebraicConstant:
		return nil, false, &ErrNeedsAlgebraicConstant{Radicand: p.String(), Context: "polynomial square root"}
	default:
		return nil, false, nil
	}
}

// sqrtRationalFuncExact computes the exact square root of an element of the coefficient field.
//
// sqrt(N/D) = sqrt(N*D)/D, which turns one rational-function square root into one polynomial
// square root and keeps everything inside Q[vars].
func sqrtRationalFuncExact(c *RationalFunc) (*RationalFunc, sscSqrtOutcome) {
	if c == nil {
		return nil, sscSqrtNotASquare
	}
	c = c.Simplify()
	if c.IsZero() {
		return rationalZero, sscSqrtOK
	}
	if c.Num == nil || c.Den == nil || c.Den.IsZero() {
		return nil, sscSqrtNotASquare
	}

	product := c.Num.Mul(c.Den)
	root, outcome := sqrtDensePolyExact(polyMVToDense(product))
	if outcome != sscSqrtOK {
		return nil, outcome
	}
	result := NewRationalFunc(densePolyToPolyMV(root), c.Den).Simplify()

	// Verify rather than trust: the result must square back to the input exactly.
	if !result.Mul(result).Simplify().Sub(c).Simplify().IsZero() {
		return nil, sscSqrtNotASquare
	}
	return result, sscSqrtOK
}
