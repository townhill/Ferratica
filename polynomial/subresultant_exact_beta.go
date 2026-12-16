package polynomial

// Exact division by the subresultant scaling factor.
//
// THE INVARIANT. In the subresultant PRS the scaling factors beta_i are chosen precisely so that
// they DIVIDE the pseudo-remainder exactly:
//
//	beta_3 = (-1)^(delta_1+1),   beta_i = -f_{i-2} * psi_{i-2}^(delta_{i-2}),
//
// which is what makes the remainders F_i = T_i lie in the coefficient domain D[x] rather than in
// its fraction field, and is the whole reason the subresultant sequence has bounded coefficient
// growth (W. S. Brown, JACM 18(4), 1971, sec 3.6, with the growth bounds in sec 3.5). Kredel (2008)
// sec 4.1 states the same operationally: in the sub-resultant PRS "the coefficients of the
// remainder are divided by a polynomial, which can be computed at nearly no additional cost ...
// the coefficients are kept at nearly the same size".
//
// Forming beta^-1 and multiplying preserves the abstract fraction-field VALUE but not that
// invariant: nothing cancels in the representation, so beta's own numerator and denominator
// accumulate from step to step and the sequence leaves the coefficient domain. The correction is to
// perform the division the algorithm guarantees is exact.
//
// WHAT "EXACT" MEANS HERE. It is not enough that a rational quotient can be written down -- that is
// always possible in a fraction field. The property required is exact cancellation in the
// coefficient REPRESENTATION, so each quotient is computed by exact polynomial division and then
// verified by reconstruction: q*beta must equal the original coefficient. Only when every
// coefficient satisfies that is the divided polynomial returned; otherwise the caller keeps its
// previous behaviour and no partially divided result is ever published.

import "sync/atomic"

// exactBetaDivisions and exactBetaFallbacks are focused diagnostics: how often the subresultant
// scaling division came out exactly, and how often the caller had to fall back to multiplying by
// the inverse. They are counters only and never influence a computation.
var exactBetaDivisions, exactBetaFallbacks atomic.Int64

// ExactBetaCounters reports the exact-division and fallback counts for focused tests.
func ExactBetaCounters() (divisions, fallbacks int64) {
	return exactBetaDivisions.Load(), exactBetaFallbacks.Load()
}

// ResetExactBetaCounters zeroes the focused diagnostics.
func ResetExactBetaCounters() {
	exactBetaDivisions.Store(0)
	exactBetaFallbacks.Store(0)
}

// divideCoefficientExactly computes r/c when the division cancels exactly in the coefficient
// representation, verifying the result by reconstruction. ok=false means the caller must not use a
// quotient at all.
func divideCoefficientExactly(r, c *RationalFunc) (*RationalFunc, bool) {
	if c == nil || c.IsZero() || c.Num == nil || c.Den == nil {
		return nil, false
	}
	if r == nil || r.IsZero() {
		return NewRationalZero(), true
	}
	// r/c = (r.Num * c.Den) / (r.Den * c.Num); require c.Num to divide the numerator exactly so the
	// quotient keeps r's denominator rather than acquiring c's.
	num := r.Num
	if !c.Den.IsOne() {
		num = num.Mul(c.Den)
	}
	q, err := PolyMVExactDiv(num, c.Num)
	if err != nil || q == nil {
		return nil, false
	}
	quotient := NewRationalFunc(q, r.Den)
	// Reconstruction check: quotient*c must be r. This is what distinguishes an exact
	// representational cancellation from a merely well-defined fraction-field quotient.
	if back := quotient.Mul(c); back == nil || !back.Sub(r).IsZero() {
		return nil, false
	}
	return quotient, true
}

// divideByCoefficientExactly divides every coefficient of p by c, returning ok=false unless all of
// them divide exactly and reconstruct. p is never partially modified.
func divideByCoefficientExactly(p *PolyOverField, c *RationalFunc) (*PolyOverField, bool) {
	if p == nil || c == nil || c.IsZero() {
		return nil, false
	}
	p = normalizePolyOverFieldInput(p)
	if p.IsZero() {
		return p, true
	}
	if c.IsOne() {
		return p, true
	}
	out := &PolyOverField{Var: p.Var, Const: NewRationalZero()}
	if p.Const != nil && !p.Const.IsZero() {
		q, ok := divideCoefficientExactly(p.Const, c)
		if !ok {
			return nil, false
		}
		out.Const = q
	}
	var tail *TermOverField
	for t := p.Head; t != nil; t = t.Next {
		q, ok := divideCoefficientExactly(t.Coeff, c)
		if !ok {
			return nil, false
		}
		nt := &TermOverField{Coeff: q, Exp: t.Exp}
		if tail == nil {
			out.Head = nt
		} else {
			tail.Next = nt
		}
		tail = nt
	}
	return normalizePolyOverFieldInput(out), true
}
