package polynomial

import (
	"sort"
	"strconv"
)

// The content rule for variables that occur in only one operand of a gcd
// (Ferratica-r2v09).
//
// STATEMENT. Let a, b be nonzero polynomials over Q and V a set of variables that occur in a
// and not in b. Write a = sum_m a_m * m over the monomials m in the variables of V, with a_m
// free of V. Then
//
//	gcd(a, b) = gcd(b, a_m : m).
//
// PROOF. Q[all variables] is a unique factorization domain in which degrees in each variable
// add under multiplication. If g divides b then deg_v(g) <= deg_v(b) = 0 for every v in V, so g
// is free of V; if g also divides a = g*h, comparing the coefficients of each monomial m in V
// gives a_m = g*h_m, so g divides every a_m. Conversely a common divisor of b and all a_m
// divides a. The two sides therefore have the same common divisors. This is the content /
// primitive-part decomposition of Brown, On Euclid's Algorithm and the Computation of
// Polynomial Greatest Common Divisors, J. ACM 18 (1971), Sec. 2.4 (Algorithm C, p.482), taken
// with respect to the variables of V instead of the main variable.
//
// WHY IT IS NEEDED. polyMVGCDWithContext already applies this rule when the variable missing
// from one operand is the other operand's MAIN variable (the lexicographically smallest one).
// When the two operands share their main variable it ran the primitive remainder sequence in
// that variable over Z[other variables], even when one operand did not mention the other
// variables at all. The typical case is RationalFunc.Simplify on an element of K(x) whose
// denominator lies in Q[x] and whose numerator carries algebraic constants y2, y3 (the normal
// form of constant_tower_normal_form.go): x sorts below y2 and y3, both operands have main
// variable x, and the remainder sequence of two degree-8 polynomials in x with coefficients in
// Z[y2, y3] took 23-65 ms where the rule needs a few gcds in Q[x], well under a millisecond.
// Every Simplify on the path paid it.
//
// The rule is exact; it replaces a remainder sequence by gcds on fewer variables and never
// returns a bailout value of its own.

// polyMVGCDByAbsentVariables applies the rule above when a and b share their main variable and
// one of them mentions a variable the other does not. ok = false means neither operand has
// such a variable and the caller proceeds with its remainder sequence.
func polyMVGCDByAbsentVariables(ctx *polyMVGCDContext, a, b *PolyMV, depth int) (*PolyMV, bool) {
	varsA := map[string]bool{}
	collectPolyVariablesHelper(a, varsA)
	varsB := map[string]bool{}
	collectPolyVariablesHelper(b, varsB)

	reduced, other, shared := a, b, varsB
	if !hasVariableOutside(varsA, varsB) {
		if !hasVariableOutside(varsB, varsA) {
			return nil, false
		}
		reduced, other, shared = b, a, varsA
	}
	if !ctx.charge(countPolyMVTerms(reduced)) {
		return ctx.giveUp(), true
	}
	g := other
	for _, coeff := range polyMVCoefficientsOverVariables(reduced, shared) {
		g = polyMVGCDWithContext(ctx, g, coeff, depth+1)
		if g == nil || g.IsOne() {
			return polyOne, true
		}
	}
	return g, true
}

// hasVariableOutside reports whether vars contains a variable that is not in allowed.
func hasVariableOutside(vars, allowed map[string]bool) bool {
	for v := range vars {
		if !allowed[v] {
			return true
		}
	}
	return false
}

// polyMVCoefficientsOverVariables regroups p as a polynomial in the variables that are NOT in
// keep and returns its nonzero coefficients, which are polynomials in the variables of keep.
// The order is deterministic (sorted by monomial).
func polyMVCoefficientsOverVariables(p *PolyMV, keep map[string]bool) []*PolyMV {
	acc := map[string]*PolyMV{}
	add := func(key string, term *PolyMV) {
		if term == nil || term.IsZero() {
			return
		}
		if prev, ok := acc[key]; ok {
			acc[key] = prev.Add(term)
			return
		}
		acc[key] = term
	}
	var walk func(q, keptMonomial *PolyMV, key string)
	walk = func(q, keptMonomial *PolyMV, key string) {
		if q == nil || q.IsZero() {
			return
		}
		if q.Var == "" {
			add(key, keptMonomial.Mul(q))
			return
		}
		if q.Const != nil && q.Const.Sign() != 0 {
			add(key, keptMonomial.Mul(NewPolyConst(q.Const)))
		}
		for t := q.Head; t != nil; t = t.Next {
			if t.Coeff == nil || t.Coeff.IsZero() {
				continue
			}
			if keep[q.Var] {
				walk(t.Coeff, keptMonomial.Mul(newPolyVarExp(q.Var, t.Exp)), key)
				continue
			}
			sub := key
			if t.Exp != 0 {
				sub = key + q.Var + "^" + strconv.Itoa(t.Exp) + ";"
			}
			walk(t.Coeff, keptMonomial, sub)
		}
	}
	walk(p, polyOne, "")

	keys := make([]string, 0, len(acc))
	for k, c := range acc {
		if c != nil && !c.IsZero() {
			keys = append(keys, k)
		}
	}
	sort.Strings(keys)
	out := make([]*PolyMV, 0, len(keys))
	for _, k := range keys {
		out = append(out, acc[k])
	}
	return out
}
