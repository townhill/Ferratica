package polynomial

// radicalValuationsProveIrreducible applies Lang, Algebra VI §9,
// Theorem 9.1 (p.297), over a purely transcendental field. For every
// prime p dividing n, some valuation of g must be nonzero modulo p.
// When 4 divides n, the resulting odd valuation also excludes -4 K^4.
// Thus Y^n-g is irreducible even after extending the constants.
//
// Take each variable in turn over the field of the others. A factor
// of a positive-degree squarefree layer supplies a valuation. Different
// primes may have different witnesses. Check coprimality explicitly so
// no cancelled factor can serve as a witness.
func radicalValuationsProveIrreducible(rad simpleRadical) bool {
	if rad.degree < 3 || rad.radicand == nil || rad.radicand.IsZero() {
		return false
	}
	return valuationsCoprimeToIndex(rad.radicand, rad.degree)
}

// valuationsCoprimeToIndex reports whether, for every prime p dividing n >= 2, some discrete
// valuation v of the purely transcendental field has p not dividing v(g0): the valuations at the
// factors of the squarefree layers of g0, one variable at a time over the field of the others (see
// radicalValuationsProveIrreducible). false means no such witness was found, not that there is none.
// nested_radical_field_certificate.go applies it to a norm (Ferratica-6nbz4).
func valuationsCoprimeToIndex(g0 *RationalFunc, n int) bool {
	if n < 2 || g0 == nil || g0.IsZero() {
		return false
	}
	g := g0.Simplify()
	if g == nil || g.IsZero() || g.Den.IsZero() {
		return false
	}
	remaining := n
	seen := map[string]bool{}
	for _, v := range append(collectPolyVariables(g.Num), collectPolyVariables(g.Den)...) {
		if seen[v] {
			continue
		}
		seen[v] = true
		a, ea := PolyMVToPolyOverFieldSafe(g.Num, v)
		b, eb := PolyMVToPolyOverFieldSafe(g.Den, v)
		if ea != nil || eb != nil || a == nil || b == nil || a.IsZero() || b.IsZero() {
			continue
		}
		common, err := PolyGCD(a, b)
		if err != nil || common == nil || common.Degree() != 0 || common.IsZero() {
			continue
		}
		for _, part := range []*PolyOverField{a, b} {
			if part.Degree() < 1 {
				continue
			}
			layers, err := Squarefree(part)
			if err != nil {
				continue
			}
			for m := 1; m < len(layers); m++ {
				if layers[m] != nil && layers[m].Degree() > 0 {
					remaining = gcdInt(remaining, m)
					if remaining == 1 {
						return true
					}
				}
			}
		}
	}
	return false
}
