package polynomial

import (
	"fmt"
	"sort"
)

// MonomialOrderKind selects a standard admissible monomial order on F[x1,...,xn].
// The variable priority is given by MonomialOrder.Vars (most significant first).
//
// Reference: Modern Computer Algebra, Ch. 21 (monomial orders + multivariate division).
type MonomialOrderKind int

const (
	// MonomialOrderLex is the pure lexicographic order.
	MonomialOrderLex MonomialOrderKind = iota
	// MonomialOrderGrLex is graded lexicographic order (total degree, then lex).
	MonomialOrderGrLex
	// MonomialOrderGrevlex is graded reverse lexicographic order (total degree, then reverse lex).
	MonomialOrderGrevlex
)

// MonomialOrder defines an admissible monomial order on F[x1,...,xn].
// Vars gives the variable priority (most significant first). Vars may be empty;
// algorithms will normalize it against the set of variables observed in input polynomials.
type MonomialOrder struct {
	Kind MonomialOrderKind
	Vars []string
}

func (o MonomialOrder) normalizeVars(observed []string) (MonomialOrder, error) {
	seen := make(map[string]struct{}, len(o.Vars))
	vars := make([]string, 0, len(o.Vars))
	for _, v := range o.Vars {
		if v == "" {
			return MonomialOrder{}, fmt.Errorf("monomial order: empty variable name")
		}
		if _, ok := seen[v]; ok {
			continue
		}
		seen[v] = struct{}{}
		vars = append(vars, v)
	}

	if len(vars) == 0 {
		vars = append(vars, observed...)
	} else if len(observed) > 0 {
		missing := make([]string, 0, len(observed))
		for _, v := range observed {
			if _, ok := seen[v]; !ok {
				missing = append(missing, v)
			}
		}
		sort.Strings(missing)
		vars = append(vars, missing...)
	}

	return MonomialOrder{Kind: o.Kind, Vars: vars}, nil
}

func (o MonomialOrder) compareLex(a, b map[string]int) int {
	for _, v := range o.Vars {
		ea, eb := a[v], b[v]
		if ea == eb {
			continue
		}
		if ea < eb {
			return -1
		}
		return 1
	}
	return 0
}

func (o MonomialOrder) totalDegree(exp map[string]int) int {
	if len(exp) == 0 {
		return 0
	}
	sum := 0
	for _, v := range o.Vars {
		sum += exp[v]
	}
	return sum
}

// compareMonomial compares exponent vectors a and b using the order o.
// Returns -1 if a < b, 0 if equal, +1 if a > b.
func (o MonomialOrder) compareMonomial(a, b map[string]int) int {
	switch o.Kind {
	case MonomialOrderLex:
		return o.compareLex(a, b)
	case MonomialOrderGrLex:
		da, db := o.totalDegree(a), o.totalDegree(b)
		if da != db {
			if da < db {
				return -1
			}
			return 1
		}
		return o.compareLex(a, b)
	case MonomialOrderGrevlex:
		da, db := o.totalDegree(a), o.totalDegree(b)
		if da != db {
			if da < db {
				return -1
			}
			return 1
		}
		// Reverse lex tie-break: for the last variable where exponents differ,
		// the smaller exponent is considered the larger monomial.
		for i := len(o.Vars) - 1; i >= 0; i-- {
			v := o.Vars[i]
			ea, eb := a[v], b[v]
			if ea == eb {
				continue
			}
			if ea < eb {
				return 1
			}
			return -1
		}
		return 0
	default:
		// Should be unreachable in normal use.
		return o.compareLex(a, b)
	}
}
