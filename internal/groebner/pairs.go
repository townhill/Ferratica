package groebner

import (
	"cmp"
	"slices"
)

// The critical pairs and their Gebauer-Möller update.
//
// Source: R. Gebauer, H. M. Möller, On an Installation of Buchberger's Algorithm, J. Symbolic
// Computation 6 (1988), 275-286: updatePairs in Algorithm 4.4 (pp.282-283) and the removal of
// redundant basis elements, 4.6 (p.283). T(i) is the leading monomial of the basis element i
// and T(i,j) = lcm(T(i), T(j)). Faugère's F4 takes this update unchanged ("we will use a
// standard implementation of these criteria such as the Gebauer and Moller installation",
// Faugère 1999, preprint p.8).

// pair is the critical pair {i, j}, i < j, with lcm the bt id of T(i,j) and deg its total degree.
type pair struct {
	lcm, deg int32
	i, j     int32
}

// candidate is a new pair (i, t) during updatePairs.
type candidate struct {
	lcm, deg int32
	i        int32
	coprime  bool // T(i)T(t) = T(i,t)
}

// update inserts the basis element t, already appended to e.basis, into the pair set and the
// active (non-redundant) elements: updatePairs(D, t) of Gebauer-Möller Algorithm 4.4, pp.282-283,
// with the redundancy rule of 4.6, p.283. In order:
//
//  1. delete every old pair (i,j) with B_t(i,j): T(t) | T(i,j), T(i,t) != T(i,j) != T(j,t);
//  2. form the new pairs (i,t) with the active elements i, and delete those with M(i,t): some
//     (j,t) has T(j,t) properly dividing T(i,t);
//  3. in each class of equal T(i,t) keep one pair, a coprime one if there is one;
//  4. delete the coprime pairs (T(i)T(t) = T(i,t), Buchberger's product criterion);
//  5. (4.6) every active i with T(t) | T(i) becomes redundant: it forms no new pairs and is not
//     a reducer any more, but the pairs already queued with it stay.
//
// Pairs with a redundant element are never formed (4.6: "the pair (i,t) is ignored").
func (e *engine) update(t int32) error {
	bt := e.bt
	lt := e.lm(t)
	e.lcmDeg = e.lcmDeg[:0]
	for i := range t {
		e.lcmDeg = append(e.lcmDeg, bt.lcmDegree(e.lm(i), lt))
	}
	e.deleteByChain(lt)
	cands, err := e.newCandidates(t)
	if err != nil {
		return err
	}
	cands = deleteByM(bt, cands)
	for _, c := range keepOnePerClass(cands) {
		if !c.coprime {
			e.pairs = append(e.pairs, pair{lcm: c.lcm, deg: c.deg, i: c.i, j: t})
		}
	}
	e.markRedundant(t)
	return nil
}

// deleteByChain is step 1: B_t on the old pairs. Given T(t) | T(i,j), T(i,t) divides T(i,j)
// as well, so T(i,t) != T(i,j) is deg T(i,t) < deg T(i,j).
func (e *engine) deleteByChain(lt int32) {
	bt, ld := e.bt, e.lcmDeg
	kept := e.pairs[:0]
	for _, pr := range e.pairs {
		if pr.deg > ld[pr.i] && pr.deg > ld[pr.j] && divides(bt, lt, bt, pr.lcm) {
			continue
		}
		kept = append(kept, pr)
	}
	e.pairs = kept
}

// newCandidates forms the pairs (i, t) with every active element i, sorted by increasing degree
// of the lcm. A pair whose lcm leaves the representable degrees is reported as ErrDegree, even
// though a criterion might have deleted it: the engine never forms such a monomial.
func (e *engine) newCandidates(t int32) ([]candidate, error) {
	bt := e.bt
	lt := e.lm(t)
	dt := bt.degs[lt]
	cands := e.cands[:0]
	for _, i := range e.active {
		d := e.lcmDeg[i]
		if d > maxDegree {
			return nil, ErrDegree
		}
		l, _ := bt.lcm(e.lm(i), lt)
		cands = append(cands, candidate{lcm: l, deg: d, i: i, coprime: d == bt.degs[e.lm(i)]+dt})
	}
	slices.SortStableFunc(cands, func(a, b candidate) int { return cmp.Compare(a.deg, b.deg) })
	e.cands = cands
	return cands, nil
}

// deleteByM is step 2. A proper divisor has a smaller degree, so with the candidates sorted by
// degree only earlier ones of smaller degree can delete a candidate. Testing only the survivors
// is equivalent to testing all of D1: divisibility is transitive, so a deleted divisor has a
// surviving divisor of its own.
func deleteByM(bt *monoTable, cands []candidate) []candidate {
	kept := cands[:0]
	for _, c := range cands {
		dominated := false
		for _, k := range kept {
			if k.deg >= c.deg {
				break
			}
			if divides(bt, k.lcm, bt, c.lcm) {
				dominated = true
				break
			}
		}
		if !dominated {
			kept = append(kept, c)
		}
	}
	return kept
}

// keepOnePerClass is step 3: the candidates are regrouped by lcm (equal lcms have equal ids)
// and one of each class is kept, a coprime one if the class has one (p.283: "fix an element
// (i,t) satisfying T(i)T(t) = T(i,t) or if no such (i,t) exists, fix an arbitrary (i,t)").
// Choosing any one is sound by 3.7 (p.280).
func keepOnePerClass(cands []candidate) []candidate {
	slices.SortStableFunc(cands, func(a, b candidate) int { return cmp.Compare(a.lcm, b.lcm) })
	kept := cands[:0]
	for s := 0; s < len(cands); {
		best := s
		f := s
		for ; f < len(cands) && cands[f].lcm == cands[s].lcm; f++ {
			if cands[f].coprime && !cands[best].coprime {
				best = f
			}
		}
		kept = append(kept, cands[best])
		s = f
	}
	return kept
}

// markRedundant is step 5 and adds t to the active elements.
func (e *engine) markRedundant(t int32) {
	lt := e.lm(t)
	kept := e.active[:0]
	for _, i := range e.active {
		if divides(e.bt, lt, e.bt, e.lm(i)) {
			e.redundant[i] = true
			continue
		}
		kept = append(kept, i)
	}
	e.active = append(kept, t)
	e.redundant = append(e.redundant, false)
}

// selectPairs removes from the pair set and returns the pairs of the next round.
//
// DegRevLex and DegLex: all pairs whose lcm has the least total degree, Faugère's normal
// strategy (Faugère 1999, preprint p.13).
//
// Lex: all pairs whose lcm is least in the order, i.e. Buchberger's normal selection strategy,
// one lcm per round. DEVIATION (CLAUDE.md §7): the normal strategy is defined by total degree,
// which a lex order does not follow (the preprint designs F4 for degrevlex, p.1). Measured on
// random 4-variable systems it blows up: on one, the selected degree fell round after round
// (48, 46, 44, ...) while the matrices doubled, until after 57 s a monomial passed degree 65535;
// the test suite's reference Buchberger finishes that system in 0.03 s and this selection in
// under a millisecond. Correctness is unaffected: Theorem
// 2.2 (p.8) holds for any Sel with Sel(l) non-empty when l is. A batched lex strategy (sugar,
// Giovini et al. 1991, which the preprint cites on p.13) would be the improvement if lex
// performance comes to matter.
func (e *engine) selectPairs() []pair {
	var best func(pr pair) bool
	if e.spec.ord == Lex {
		l := e.pairs[0].lcm
		for _, pr := range e.pairs {
			if e.bt.cmpIDs(pr.lcm, l) < 0 {
				l = pr.lcm
			}
		}
		best = func(pr pair) bool { return pr.lcm == l }
	} else {
		d := e.pairs[0].deg
		for _, pr := range e.pairs {
			d = min(d, pr.deg)
		}
		best = func(pr pair) bool { return pr.deg == d }
	}
	sel, rest := e.selected[:0], e.pairs[:0]
	for _, pr := range e.pairs {
		if best(pr) {
			sel = append(sel, pr)
		} else {
			rest = append(rest, pr)
		}
	}
	e.selected, e.pairs = sel, rest
	return sel
}
