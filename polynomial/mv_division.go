package polynomial

import (
	"fmt"
	"math/big"
	"sort"
)

type denseLeadingTerm struct {
	key   string
	coeff *big.Rat
	exp   map[string]int
}

func densePolyLeadingTerm(p densePoly, order MonomialOrder, cache map[string]map[string]int) (denseLeadingTerm, error) {
	if len(p) == 0 {
		return denseLeadingTerm{}, fmt.Errorf("leading term: zero polynomial")
	}

	var best denseLeadingTerm
	first := true
	for k, c := range p {
		if c == nil || c.Sign() == 0 {
			continue
		}
		exp := decodeMonomialCached(k, cache)
		if first {
			best = denseLeadingTerm{key: k, coeff: c, exp: exp}
			first = false
			continue
		}
		if order.compareMonomial(exp, best.exp) > 0 {
			best = denseLeadingTerm{key: k, coeff: c, exp: exp}
		}
	}
	if first {
		return denseLeadingTerm{}, fmt.Errorf("leading term: polynomial has no nonzero terms")
	}
	return best, nil
}

func densePolysVarsUnion(polys []densePoly) []string {
	set := make(map[string]struct{})
	for _, p := range polys {
		for key := range p {
			if key == "" {
				continue
			}
			exp := decodeMonomial(key)
			for v := range exp {
				set[v] = struct{}{}
			}
		}
	}
	if len(set) == 0 {
		return nil
	}
	vars := make([]string, 0, len(set))
	for v := range set {
		vars = append(vars, v)
	}
	sort.Strings(vars)
	return vars
}

func expMapDivides(divisor, dividend map[string]int) bool {
	if len(divisor) == 0 {
		return true
	}
	for v, eDiv := range divisor {
		if eDiv == 0 {
			continue
		}
		if dividend[v] < eDiv {
			return false
		}
	}
	return true
}

func expMapQuotient(dividend, divisor map[string]int) map[string]int {
	if len(dividend) == 0 {
		return map[string]int{}
	}
	out := make(map[string]int)
	for v, e := range dividend {
		d := e - divisor[v]
		if d != 0 {
			out[v] = d
		}
	}
	if len(out) == 0 {
		return map[string]int{}
	}
	return out
}

// PolyMVDivisionWithRemainder performs deterministic multivariate division with remainder.
//
// It implements Modern Computer Algebra Algorithm 21.11 (Multivariate division with remainder)
// for polynomials in Q[x1,...,xn] represented as PolyMV. If multiple divisors' leading terms
// divide the current leading term, the smallest index i is chosen (deterministic variant as
// discussed immediately after Theorem 21.12).
//
// Reference: pdf/done/Modern Computer Algebra.md L16441-L16459.
func PolyMVDivisionWithRemainder(f *PolyMV, divisors []*PolyMV, order MonomialOrder) (quotients []*PolyMV, remainder *PolyMV, _ error) {
	return polyMVDivisionWithRemainderMetered(f, divisors, order, nil)
}

// polyMVDivisionWithRemainderMetered is PolyMVDivisionWithRemainder with its work charged to meter
// (Ferratica-vwik0): the conversion of the divisors, and before each step of Algorithm 21.11
// the scan for the leading term plus the update p - term*f_i it is about to compute. An overrun
// returns the budget error and no remainder. A nil meter changes nothing.
func polyMVDivisionWithRemainderMetered(f *PolyMV, divisors []*PolyMV, order MonomialOrder, meter *fieldWorkMeter) (quotients []*PolyMV, remainder *PolyMV, _ error) {
	// Allow f == 0 as a convenience (Algorithm 21.11 states nonzero input).
	if f == nil || f.IsZero() {
		qs := make([]*PolyMV, len(divisors))
		for i := range qs {
			qs[i] = polyZero
		}
		return qs, polyZero, nil
	}

	divDense := make([]densePoly, len(divisors))
	divWork := make([]int, len(divisors))
	allDense := make([]densePoly, 0, 1+len(divisors))

	fDense := polyMVToDense(f)
	if len(fDense) == 0 {
		qs := make([]*PolyMV, len(divisors))
		for i := range qs {
			qs[i] = polyZero
		}
		return qs, polyZero, nil
	}
	allDense = append(allDense, fDense)

	for i, d := range divisors {
		if d == nil || d.IsZero() {
			return nil, nil, fmt.Errorf("division: divisor f_%d is zero", i+1)
		}
		dd := polyMVToDense(d)
		if len(dd) == 0 {
			return nil, nil, fmt.Errorf("division: divisor f_%d is zero", i+1)
		}
		divDense[i] = dd
		allDense = append(allDense, dd)
		if meter != nil {
			divWork[i] = densePolyWorkWeight(dd)
			if err := meter.charge(len(dd)); err != nil {
				return nil, nil, err
			}
		}
	}

	observedVars := densePolysVarsUnion(allDense)
	normalizedOrder, err := order.normalizeVars(observedVars)
	if err != nil {
		return nil, nil, err
	}

	cache := make(map[string]map[string]int)

	// Precompute lt(f_i) for all divisors.
	divLT := make([]denseLeadingTerm, len(divDense))
	for i, dd := range divDense {
		lt, err := densePolyLeadingTerm(dd, normalizedOrder, cache)
		if err != nil {
			return nil, nil, fmt.Errorf("division: leading term of divisor f_%d: %w", i+1, err)
		}
		divLT[i] = lt
	}

	// Algorithm 21.11: r <- 0, p <- f, q_i <- 0.
	p := densePolyClone(fDense)
	r := densePoly(nil)
	q := make([]densePoly, len(divDense))

	for len(p) != 0 {
		if err := meter.charge(len(p) + len(divLT)); err != nil {
			return nil, nil, err
		}
		ltP, err := densePolyLeadingTerm(p, normalizedOrder, cache)
		if err != nil {
			return nil, nil, err
		}

		found := -1
		for i := range divLT {
			if expMapDivides(divLT[i].exp, ltP.exp) {
				found = i
				break
			}
		}

		if found >= 0 {
			// term = lt(p) / lt(f_i) = (lc(p)/lc(f_i)) * x^(mdeg(p)-mdeg(f_i))
			expQuo := expMapQuotient(ltP.exp, divLT[found].exp)
			keyQuo := encodeMonomial(expQuo)
			scale := new(big.Rat).Quo(ltP.coeff, divLT[found].coeff)
			if meter != nil {
				if err := meter.chargeWeights(divWork[found], ratWorkWeight(scale)); err != nil {
					return nil, nil, err
				}
			}

			q[found] = densePolyAddCoefficient(q[found], keyQuo, scale)

			// p <- p - term * f_i  (in-place, without allocating a full product polynomial)
			for keyFi, coeffFi := range divDense[found] {
				if coeffFi == nil || coeffFi.Sign() == 0 {
					continue
				}
				expFi := decodeMonomialCached(keyFi, cache)
				merged := mergeExponentMaps(expFi, expQuo)
				newKey := encodeMonomial(merged)
				delta := new(big.Rat).Mul(coeffFi, scale)
				delta.Neg(delta)
				p = densePolyAddCoefficient(p, newKey, delta)
			}
		} else {
			// r <- r + lt(p), p <- p - lt(p)
			r = densePolyAddCoefficient(r, ltP.key, ltP.coeff)
			delete(p, ltP.key)
			if len(p) == 0 {
				p = nil
			}
		}
	}

	qs := make([]*PolyMV, len(q))
	for i := range q {
		qs[i] = densePolyToPolyMV(q[i])
	}
	return qs, densePolyToPolyMV(r), nil
}
