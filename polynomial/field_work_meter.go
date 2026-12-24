package polynomial

import (
	"fmt"
	"math/big"
	"time"
)

// fieldWorkMeter accounts the representation work of exact constant-field arithmetic performed
// on behalf of ONE budgeted computation -- the coefficient-wise reductions, the inversions modulo
// the minimal polynomials and the reassembly of canonical representatives -- and declines once
// that work exceeds its limit (Ferratica-nsczg).
//
// Why a meter and not an estimate. The residue resultant of RUBI 1.3.2 row 46, presented over
// Q(a)(a^(1/3)), entered the field PRS with operands of at most 63 coefficient bits and weight
// 36, and then allocated 100 GB per minute inside the canonicalization of those operands without
// returning: the blow-up is created by the inversion and reassembly, not carried by the input,
// so no check on the input size (the js2w6 product estimate, the kj3a bit cap) can see it. The
// only honest bound is on the work actually done, charged where it is done.
//
// Units are coefficient weights (rationalFuncCoefficientWeight: the term counts of numerator and
// denominator) of every intermediate the canonicalization materializes, plus the product
// estimates it is about to compute. The cost of producing an intermediate is at least its size,
// so a bound on the sum of sizes bounds the work.
//
// A nil meter, or a non-positive limit, only accounts (spent stays measurable) and never
// declines. A decline is errPolynomialCoefficientWorkBudget: "not decided here", never a verdict
// on the integral (CLAUDE.md: declining is not a proof).
type fieldWorkMeter struct {
	limit   int
	spent   int
	tripped bool
	// prechargeBareiss makes the Bareiss solve charge the two products of every update BEFORE it
	// forms them (chargeBareissUpdate). Without it an update is charged only by the size of its
	// result, so one update on swollen entries runs unbounded before the meter sees it: a single
	// 4x4 solve over Q(a,b,c) ran 20 s past its limit (Ferratica-r0v2w). Opt-in, so the
	// budgets of the existing metered callers, which were measured without it, keep their meaning.
	prechargeBareiss bool
	// deadline trips the meter as well, when it is set: a solve that is abandoned for the time limit of
	// its request declines like one over budget (Ferratica-d15f4).
	deadline time.Time
	late     bool
	// parent is the meter of the whole computation when this meter bounds one optional part of it
	// (section): every unit spent is charged to both.
	parent *fieldWorkMeter
}

func newFieldWorkMeter(limit int) *fieldWorkMeter {
	return &fieldWorkMeter{limit: limit}
}

// section returns a meter for one optional part of the computation m accounts, with a limit of its
// own (Ferratica-vwik0). Its work and its deadline are m's as well, but reaching limit trips
// only the section: the part is abandoned and the computation goes on without it. A section of a nil
// meter stands alone.
func (m *fieldWorkMeter) section(limit int) *fieldWorkMeter {
	s := newFieldWorkMeter(limit)
	if m != nil {
		s.parent, s.deadline = m, m.deadline
	}
	return s
}

// charge adds n units and returns the budget error once the limit is exceeded. Once tripped the
// meter keeps returning the error, so a caller that cannot propagate it (an RFNormalizer) leaves
// the next metered step to report it.
func (m *fieldWorkMeter) charge(n int) error {
	if m == nil {
		return nil
	}
	if n > 0 {
		if m.spent > int(^uint(0)>>1)-n {
			m.spent = int(^uint(0) >> 1)
		} else {
			m.spent += n
		}
	}
	if m.limit > 0 && m.spent > m.limit {
		// The refused step is never carried out, so its estimate is not the parent's work either: one
		// huge refused product must not trip the whole computation.
		m.tripped = true
		return m.err()
	}
	if !m.tripped && integrationDeadlinePassed(m.deadline) {
		m.tripped, m.late = true, true
	}
	if m.parent != nil && m.parent.charge(n) != nil {
		m.tripped, m.late = true, m.late || m.parent.late
	}
	return m.err()
}

// timedOut reports whether the meter tripped on its deadline rather than on its limit.
func (m *fieldWorkMeter) timedOut() bool {
	return m != nil && m.late
}

// err reports the budget error when the meter has tripped.
func (m *fieldWorkMeter) err() error {
	if m == nil || !m.tripped {
		return nil
	}
	if m.late {
		return fmt.Errorf("%w: %w", errPolynomialCoefficientWorkBudget, errIntegrationTimeLimit)
	}
	return fmt.Errorf("%w: constant-field canonicalization work %d exceeds budget %d", errPolynomialCoefficientWorkBudget, m.spent, m.limit)
}

func (m *fieldWorkMeter) chargeRF(r *RationalFunc) error {
	if m == nil {
		return nil
	}
	return m.charge(rationalFuncCoefficientWeight(r))
}

func (m *fieldWorkMeter) chargePOF(p *PolyOverField) error {
	if m == nil {
		return nil
	}
	return m.charge(polyOverFieldCoefficientWeight(p, 0))
}

// chargeProduct charges the product estimate of p*q BEFORE the product is computed, so a product
// whose mere size exceeds the remaining budget is declined rather than materialized.
func (m *fieldWorkMeter) chargeProduct(p, q *PolyOverField) error {
	if m == nil {
		return nil
	}
	limit := 0
	if m.limit > 0 {
		limit = m.limit
	}
	return m.charge(polyOverFieldMulWorkEstimate(p, q, limit))
}

// chargeRFProduct charges the cost estimate of one binary RationalFunc operation, a product or a
// sum over cross-multiplied denominators, BEFORE it is computed: the product of the operands'
// coefficient weights, which is the term count of the schoolbook products the operation forms
// before it cancels their gcd (Ferratica-6kmsn). A zero operand costs nothing.
func (m *fieldWorkMeter) chargeRFProduct(a, b *RationalFunc) error {
	if m == nil {
		return nil
	}
	wa, wb := rationalFuncCoefficientWeight(a), rationalFuncCoefficientWeight(b)
	if wa == 0 || wb == 0 {
		return m.err()
	}
	if maxInt := int(^uint(0) >> 1); wa > maxInt/wb {
		return m.charge(maxInt)
	}
	return m.charge(wa * wb)
}

// chargeWeights charges the product of two work weights, the cost estimate of multiplying operands
// of those weights, BEFORE the product is formed.
func (m *fieldWorkMeter) chargeWeights(wa, wb int) error {
	if m == nil {
		return nil
	}
	if wa <= 0 || wb <= 0 {
		return m.charge(0)
	}
	if maxInt := int(^uint(0) >> 1); wa > maxInt/wb {
		return m.charge(maxInt)
	}
	return m.charge(wa * wb)
}

// chargePolyMVProduct charges the cost estimate of p*q before it is computed: the product of the
// operands' work weights, so coefficient swell at a fixed number of terms is charged too.
func (m *fieldWorkMeter) chargePolyMVProduct(p, q *PolyMV) error {
	if m == nil {
		return nil
	}
	return m.chargeWeights(polyMVWorkWeight(p), polyMVWorkWeight(q))
}

// chargePolyMVs charges the work weights of polys: the cost of one pass over all of them.
func (m *fieldWorkMeter) chargePolyMVs(polys ...*PolyMV) error {
	if m == nil {
		return nil
	}
	total := 0
	for _, p := range polys {
		total += polyMVWorkWeight(p)
	}
	return m.charge(total)
}

// workWeightWordBits is the coefficient size, in bits, that one unit of ratWorkWeight stands for: a
// machine word.
const workWeightWordBits = 64

// ratWorkWeight is the work weight of one rational coefficient: 1 plus the machine words of its
// numerator and denominator.
func ratWorkWeight(r *big.Rat) int {
	if r == nil {
		return 0
	}
	return 1 + (r.Num().BitLen()+r.Denom().BitLen())/workWeightWordBits
}

// densePolyWorkWeight is the sum of ratWorkWeight over the terms of p.
func densePolyWorkWeight(p densePoly) int {
	total := 0
	for _, coeff := range p {
		total += ratWorkWeight(coeff)
	}
	return total
}

// polyMVWorkWeight is densePolyWorkWeight read off the recursive representation of a nonzero p.
func polyMVWorkWeight(p *PolyMV) int {
	if p == nil {
		return 0
	}
	if p.Head == nil {
		return ratWorkWeight(p.Const)
	}
	total := 0
	for t := p.Head; t != nil; t = t.Next {
		total += polyMVWorkWeight(t.Coeff)
	}
	return total
}

// chargeBareissUpdate charges the product estimates of pivot*aij and aik*akj, the two products of
// one Bareiss update, before they are computed. A no-op unless the meter opted in.
func (m *fieldWorkMeter) chargeBareissUpdate(pivot, aij, aik, akj *RationalFunc) error {
	if m == nil || !m.prechargeBareiss {
		return nil
	}
	if err := m.chargeRFProduct(pivot, aij); err != nil {
		return err
	}
	return m.chargeRFProduct(aik, akj)
}

// spentWork reports the work accounted so far (0 for a nil meter).
func (m *fieldWorkMeter) spentWork() int {
	if m == nil {
		return 0
	}
	return m.spent
}
