package polynomial

// mergeLikeRealLogTerms collects like terms in a list of real logarithm / arctangent / arcsine
// terms Σ cᵢ·F(uᵢ) (Ferratica-aszb9).
//
// Two terms are LIKE when they apply the same function (log, arctan or arcsin) to exactly the same
// argument; then c₁·F(u) + c₂·F(u) = (c₁ + c₂)·F(u) is an identity, so the pair collapses to one
// term whose coefficient is the exact sum. A term whose summed coefficient is zero is dropped.
//
// Exactness. "Same argument" is decided by exact rational-function arithmetic (u₁ − u₂ is
// identically zero), never numerically. Arguments that are equal only modulo an algebraic relation
// between constants are not recognised and stay separate terms; that under-merges, which is sound.
// Terms whose arguments merely differ by a constant factor are NOT merged either: log(2u) and
// log(u) differ by a constant, but arctan(2u) and arctan(u) are different functions.
//
// The result is a new slice: the input slice and the terms in it are never modified. A merged term
// is a fresh RealLogTerm placed where the first term of its group stood; a term with no partner is
// carried over as the same pointer, unchanged. nil entries and entries lacking a coefficient or
// argument are left out of merging and kept as they are, in place.
func mergeLikeRealLogTerms(terms []*RealLogTerm) []*RealLogTerm {
	if len(terms) == 0 {
		return nil
	}
	out := make([]*RealLogTerm, 0, len(terms))
	// first[i] is the index in out of the term currently standing for the group of out[i].
	// merged[i] records that out[i] already is a fresh term this pass may update.
	merged := make([]bool, 0, len(terms))
	for _, t := range terms {
		if t == nil || t.Coeff == nil || t.Arg == nil {
			out = append(out, t)
			merged = append(merged, false)
			continue
		}
		idx := -1
		for j, o := range out {
			if o == nil || o.Coeff == nil || o.Arg == nil {
				continue
			}
			if o.IsArctan == t.IsArctan && o.IsArcsin == t.IsArcsin && realLogArgsExactlyEqual(o.Arg, t.Arg) {
				idx = j
				break
			}
		}
		if idx < 0 {
			out = append(out, t)
			merged = append(merged, false)
			continue
		}
		sum := out[idx].Coeff.Add(t.Coeff)
		out[idx] = &RealLogTerm{
			Coeff:    sum,
			Arg:      out[idx].Arg,
			IsArctan: t.IsArctan,
			IsArcsin: t.IsArcsin,
		}
		merged[idx] = true
	}
	// Drop groups that cancelled completely. Only terms this pass merged can have a zero
	// coefficient created by it; a lone zero-coefficient term from the caller is left alone.
	kept := out[:0:0]
	for i, o := range out {
		if merged[i] && o.Coeff.IsZero() {
			continue
		}
		kept = append(kept, o)
	}
	return kept
}

// realLogArgsExactlyEqual reports a − b ≡ 0 in the rational-function field, exactly.
func realLogArgsExactlyEqual(a, b *RationalFunc) bool {
	if a == b {
		return true
	}
	return a.Sub(b).IsZero()
}

// concatLogParts returns a fresh slice holding a's terms followed by b's, with proportional
// RootSum terms collected by mergeLikeLogParts. Unlike append(a, b...), it can never write into
// a's backing array.
func concatLogParts(a, b []LogPart) []LogPart {
	if len(a)+len(b) == 0 {
		return nil
	}
	out := make([]LogPart, 0, len(a)+len(b))
	out = append(out, a...)
	return mergeLikeLogParts(append(out, b...))
}

// concatExpLogParts is concatLogParts for ExpLogPart.
func concatExpLogParts(a, b []ExpLogPart) []ExpLogPart {
	if len(a)+len(b) == 0 {
		return nil
	}
	out := make([]ExpLogPart, 0, len(a)+len(b))
	out = append(out, a...)
	return append(out, b...)
}

// concatRealLogTerms returns a fresh slice holding a's terms followed by b's, with like terms
// collected by mergeLikeRealLogTerms.
func concatRealLogTerms(a, b []*RealLogTerm) []*RealLogTerm {
	if len(a)+len(b) == 0 {
		return nil
	}
	all := make([]*RealLogTerm, 0, len(a)+len(b))
	all = append(all, a...)
	all = append(all, b...)
	return mergeLikeRealLogTerms(all)
}
