package polynomial

import (
	"math/big"
	"sort"
	"strings"
)

// Monomial-key helpers for the Singer-Saunders-Caviness stages.
//
// densePoly keys pack a monomial as name\x00power\x00name\x00power..., sorted by variable name,
// with zero exponents dropped (see encodeMonomial). The empty string is the constant monomial.
// These helpers work on that packed form directly rather than decoding to maps and back, which
// keeps them cheap enough to sit inside the square-root iteration.

// decodeMonomialKey expands a packed monomial key into an exponent map.
func decodeMonomialKey(key string) map[string]int {
	out := make(map[string]int)
	pos := 0
	for {
		name, power, ok := nextMonomialKeyTerm(key, &pos)
		if !ok {
			break
		}
		if power != 0 {
			out[name] = power
		}
	}
	return out
}

// monomialKeyTotalDegree is the sum of the exponents in a packed monomial key. Negative
// exponents never occur in a densePoly key, so this is also the ordinary total degree.
func monomialKeyTotalDegree(key string) int {
	total := 0
	pos := 0
	for {
		_, power, ok := nextMonomialKeyTerm(key, &pos)
		if !ok {
			break
		}
		total += power
	}
	return total
}

// monomialKeyDegreeIn is the total degree of a packed monomial key restricted to the variables
// in vars. It is what orders terms when only some variables are "the" variables of a problem.
func monomialKeyDegreeIn(key string, vars map[string]bool) int {
	total := 0
	pos := 0
	for {
		name, power, ok := nextMonomialKeyTerm(key, &pos)
		if !ok {
			break
		}
		if vars[name] {
			total += power
		}
	}
	return total
}

// splitMonomialKey separates a packed monomial key into the part built from vars and the part
// built from every other variable.
func splitMonomialKey(key string, vars map[string]bool) (inVars, outVars string) {
	inMap := make(map[string]int)
	outMap := make(map[string]int)
	pos := 0
	for {
		name, power, ok := nextMonomialKeyTerm(key, &pos)
		if !ok {
			break
		}
		if power == 0 {
			continue
		}
		if vars[name] {
			inMap[name] = power
		} else {
			outMap[name] = power
		}
	}
	return encodeMonomial(inMap), encodeMonomial(outMap)
}

// halveMonomialKey returns the square root of a monomial, i.e. the key with every exponent
// halved, and reports whether every exponent was even. A monomial with an odd exponent is not
// a square, so no element with that leading monomial is one either.
func halveMonomialKey(key string) (string, bool) {
	out := make(map[string]int)
	pos := 0
	for {
		name, power, ok := nextMonomialKeyTerm(key, &pos)
		if !ok {
			break
		}
		if power%2 != 0 {
			return "", false
		}
		if power != 0 {
			out[name] = power / 2
		}
	}
	return encodeMonomial(out), true
}

// divideMonomialKeys returns a/b when b divides a, and reports whether it does.
//
// The shared expMapQuotient is deliberately NOT used here: it subtracts exponents without
// checking divisibility, so it happily returns a monomial with negative exponents. Divisibility
// is exactly the condition that decides whether the square-root iteration can continue, so it
// is tested here rather than inferred.
func divideMonomialKeys(a, b string) (string, bool) {
	da := decodeMonomialKey(a)
	db := decodeMonomialKey(b)
	out := make(map[string]int, len(da))
	for name, power := range db {
		if da[name] < power {
			return "", false
		}
	}
	for name, power := range da {
		d := power - db[name]
		if d < 0 {
			return "", false
		}
		if d != 0 {
			out[name] = d
		}
	}
	return encodeMonomial(out), true
}

// monomialKeyToPolyMV rebuilds coeff * monomial as a PolyMV.
func monomialKeyToPolyMV(key string, coeff *big.Rat) *PolyMV {
	if coeff == nil || coeff.Sign() == 0 {
		return polyZero
	}
	result := NewPolyConst(new(big.Rat).Set(coeff))
	for name, power := range decodeMonomialKey(key) {
		v := NewPolyVar(name)
		for i := 0; i < power; i++ {
			result = result.Mul(v)
		}
	}
	return result
}

// monomialKeyToRationalFunc rebuilds a monomial as a RationalFunc with coefficient 1.
func monomialKeyToRationalFunc(key string) *RationalFunc {
	return NewRationalFunc(monomialKeyToPolyMV(key, big.NewRat(1, 1)), polyOne).Simplify()
}

// sortedMonomialKeysByDegree orders keys by GRADED LEXICOGRAPHIC order, descending: first by
// total degree (restricted to vars when vars is non-nil), then lexicographically on the exponent
// vector taken over the variables in sorted name order.
//
// THE TIEBREAK MUST BE ON THE EXPONENT VECTOR, NOT THE PACKED KEY. The square-root iteration
// relies on LT(Q^2) = LT(Q)^2, which holds only for a MULTIPLICATIVE order, and comparing the
// packed key strings is not multiplicative. Concretely, "x\x002" (x^2) sorts above
// "t1\x001\x00x\x001" (t1*x) as a string, but multiplying both by t1 flips the comparison,
// because the digit that decides it moves. With that broken order the square root of
// (exp(x) + x)^2 was reported as "not a square": the leading term came out as x^2 instead of
// t1^2, and the very next remainder term was not divisible by it.
func sortedMonomialKeysByDegree(keys []string, vars map[string]bool) []string {
	out := make([]string, len(keys))
	copy(out, keys)

	decoded := make(map[string]map[string]int, len(out))
	degree := make(map[string]int, len(out))
	nameSet := make(map[string]bool)
	for _, k := range out {
		d := decodeMonomialKey(k)
		decoded[k] = d
		if vars == nil {
			degree[k] = monomialKeyTotalDegree(k)
		} else {
			degree[k] = monomialKeyDegreeIn(k, vars)
		}
		for name := range d {
			if vars == nil || vars[name] {
				nameSet[name] = true
			}
		}
	}
	names := make([]string, 0, len(nameSet))
	for name := range nameSet {
		names = append(names, name)
	}
	sort.Strings(names)

	sort.Slice(out, func(i, j int) bool {
		ki, kj := out[i], out[j]
		if degree[ki] != degree[kj] {
			return degree[ki] > degree[kj]
		}
		di, dj := decoded[ki], decoded[kj]
		for _, name := range names {
			if di[name] != dj[name] {
				return di[name] > dj[name]
			}
		}
		// Identical exponent vectors over the relevant variables; fall back to the packed key
		// only to make the sort deterministic.
		return strings.Compare(ki, kj) > 0
	})
	return out
}
