package polynomial

import "sort"

// Field certificate for a tower of NESTED radicals (Ferratica-6nbz4; bead si7ut, item 1).
//
// builderSquareRootsKummerIndependentWith (radical_branch_transport.go) certifies that the
// algebraic generators of a builder tower generate a FIELD over K0 = Q(params)(x, monomials), and
// until now it admitted a radicand over K0 only. sqrt(1+sqrt(x+exp(x))) has the tower
// y2^2 = x + t, y3^2 = 1 + y2, whose second radicand lies in K0(y2), so every exact certificate
// of an answer in such a tower was declined and the answer shipped unverified.
//
// THE CRITERION. Adjoin the generators one at a time. Let K be the field already built and
// y^n = a the next generator, a in K. By Lang, Algebra, Ch. VI §9, Theorem 9.1 (printed p.297):
// X^n - a is irreducible over K when a is not a p-th power in K for every prime p | n and, when
// 4 | n, a is not in -4K^4. Both conditions are decided here by a NORM to K0, a sufficient test:
//
//   - Let S be the generators a depends on (transitively), K_S = K0(S) and N = N_{K_S/K0}. The
//     norm is multiplicative, so a = b^p with b in K_S gives N(a) = N(b)^p, and every discrete
//     valuation v of K0 has p | v(N(a)). A valuation with p not dividing v(N(a)) therefore proves
//     a is not a p-th power in K_S. It also excludes a = -4b^4 = -(2b^2)^2: then N(a) = +-N(2b^2)^2
//     has only even valuations, and 4 | n has p = 2 among its primes.
//   - From K_S up to K. Let O be the generators of K outside S.
//     (i) If p divides no index of O, then p does not divide [K : K_S]. X^p - a is irreducible
//     over K_S (Theorem 9.1 with n = p), so a root of it has degree p over K_S and cannot lie in K.
//     (ii) For p = 2, when [K_S : K0] is even and every even-index generator of O is a square root
//     sqrt(P_j) of an element of K0: M = K_S(sqrt P_1, ..., sqrt P_s) has odd index in K, so a
//     square root of a in K lies in M by (i); then a = c^2 * prod P_j^e_j with c in K_S (Lang VI §8,
//     Theorem 8.2, printed p.295: k(b^(1/m)) inside k(B^(1/m)) forces b in B; mu_2 is in every
//     field), and taking norms N(a) * prod P_j^(e_j*[K_S:K0]) is a square in K0, so N(a) has only
//     even valuations.
//     Anything else is undecided and the certificate is withheld.
//
// The square roots of elements of K0 are taken first, all at once, by the existing Kummer
// square-class test; they generate a field of degree 2^r. The other generators follow in tower
// order. Adjoining in a different order from the builder's changes nothing: the field generated
// is the same, and each radicand lies in the field built before it.
//
// A false result is a DECLINE (the caller withholds the exact label), never a statement that the
// tower is reducible: sqrt(x^2+log(x)+2*x*sqrt(log(x))) has the radicand (x+sqrt(log x))^2, norm
// (log(x)-x^2)^2, and comes back false here for the right reason, but so can an irreducible tower
// whose norm happens to be a perfect power.

// nestedRadicalGen is one algebraic generator y^n = a of the tower, with the generators its
// radicand depends on.
type nestedRadicalGen struct {
	name     string
	index    int
	radicand *RationalFunc
	// deps holds the algebraic generators the radicand depends on, transitively.
	deps map[string]bool
}

// baseSquareRoot reports whether the generator is a square root of an element of K0.
func (g *nestedRadicalGen) baseSquareRoot() bool {
	return g.index == 2 && len(g.deps) == 0
}

// fieldHasNestedRadicand reports whether some algebraic generator of field that is not in
// eliminated has a simple radical relation whose radicand involves another algebraic generator.
func fieldHasNestedRadicand(field *DifferentialField, eliminated map[string]bool) bool {
	if field == nil {
		return false
	}
	algebraic := map[string]bool{}
	for _, ext := range field.Extensions {
		if ext != nil && ext.Type == ExtensionAlgebraic {
			algebraic[ext.Var] = true
		}
	}
	for _, ext := range field.Extensions {
		if ext == nil || ext.Type != ExtensionAlgebraic || eliminated[ext.Var] {
			continue
		}
		rad, ok := simpleRadicalInfo(ext)
		if !ok || rad.radicand == nil {
			continue
		}
		for _, poly := range []*PolyMV{rad.radicand.Num, rad.radicand.Den} {
			for _, v := range collectPolyVariables(poly) {
				if algebraic[v] {
					return true
				}
			}
		}
	}
	return false
}

// RadicalTowerIsCertifiedField certifies that the algebraic generators of field generate a FIELD over
// Q(params)(x, t_1, …, t_m), with the elementary monomials t_i of the tower and the declared parameters
// taken as indeterminates. Whether the t_i are independent as functions is a separate question for the
// caller. true is a proof; false is a decline, given also for a generator that is not a radical y^n = a and
// for a constant symbol in a radicand that is not a declared parameter (log 2, pi).
func RadicalTowerIsCertifiedField(field *DifferentialField) bool {
	gens, ok := radicalTowerGenerators(field)
	return ok && nestedRadicalGensFormField(gens)
}

// radicalTowerExcludesSqrtMinusOne certifies that the algebraic generators of field generate a field that
// does not contain sqrt(-1): adjoining w with w^2 = -1 still gives a field, so -1 is not a square in it.
// false is a decline; sqrt(x) and sqrt(-x) together do contain sqrt(-1).
func radicalTowerExcludesSqrtMinusOne(field *DifferentialField) bool {
	gens, ok := radicalTowerGenerators(field)
	if !ok {
		return false
	}
	w := &nestedRadicalGen{name: "sqrt(-1)", index: 2, radicand: rationalOne.Neg(), deps: map[string]bool{}}
	return nestedRadicalGensFormField(append([]*nestedRadicalGen{w}, gens...))
}

func radicalTowerGenerators(field *DifferentialField) ([]*nestedRadicalGen, bool) {
	if field == nil || field.HasAlgebraicConstants() {
		return nil, false
	}
	indeterminates := map[string]bool{field.BaseVar: true}
	for _, ext := range field.Extensions {
		if ext != nil && ext.Type.isElementaryMonomial() {
			indeterminates[ext.Var] = true
		}
	}
	for _, p := range field.FreeParameters.Declared() {
		indeterminates[p] = true
	}
	return collectNestedRadicalGens(field, indeterminates, nil)
}

// nestedRadicalTowerIsField certifies that the algebraic generators of field (those in eliminated
// excepted) generate a field over K0 = Q(allowed). true is a proof by the criterion in the file
// comment; false is a decline.
func nestedRadicalTowerIsField(field *DifferentialField, allowed, eliminated map[string]bool) bool {
	gens, ok := collectNestedRadicalGens(field, allowed, eliminated)
	return ok && nestedRadicalGensFormField(gens)
}

func nestedRadicalGensFormField(gens []*nestedRadicalGen) bool {
	var baseRadicands []*RationalFunc
	var built []*nestedRadicalGen
	for _, g := range gens {
		if g.baseSquareRoot() {
			baseRadicands = append(baseRadicands, g.radicand)
			built = append(built, g)
		}
	}
	if indep, decided := (&squareClassSolver{gens: baseRadicands}).independent(); !decided || !indep {
		return false
	}
	byName := make(map[string]*nestedRadicalGen, len(gens))
	for _, g := range gens {
		byName[g.name] = g
	}
	for _, g := range gens {
		if g.baseSquareRoot() {
			continue
		}
		if !nestedRadicalStepIsIrreducible(g, built, gens, byName) {
			return false
		}
		built = append(built, g)
	}
	return true
}

// collectNestedRadicalGens lists the algebraic generators in tower order with their transitive
// dependencies. ok is false when a generator is not a simple radical, has a zero radicand, or has
// a radicand with a variable that is neither in allowed nor an earlier listed generator.
func collectNestedRadicalGens(field *DifferentialField, allowed, eliminated map[string]bool) ([]*nestedRadicalGen, bool) {
	if field == nil {
		return nil, false
	}
	var gens []*nestedRadicalGen
	seen := map[string]*nestedRadicalGen{}
	for _, ext := range field.Extensions {
		if ext == nil || ext.Type != ExtensionAlgebraic || eliminated[ext.Var] {
			continue
		}
		rad, ok := simpleRadicalInfo(ext)
		if !ok || rad.radicand == nil || rad.radicand.IsZero() || rad.degree < 2 {
			return nil, false
		}
		g := &nestedRadicalGen{name: ext.Var, index: rad.degree, radicand: rad.radicand, deps: map[string]bool{}}
		for _, poly := range []*PolyMV{rad.radicand.Num, rad.radicand.Den} {
			for _, v := range collectPolyVariables(poly) {
				if allowed[v] {
					continue
				}
				dep, isGen := seen[v]
				if !isGen {
					return nil, false
				}
				g.deps[v] = true
				for d := range dep.deps {
					g.deps[d] = true
				}
			}
		}
		seen[g.name] = g
		gens = append(gens, g)
	}
	return gens, true
}

// nestedRadicalStepIsIrreducible certifies that X^n - a, for the generator g, is irreducible over
// the field generated by built (file comment: the norm test, then step (i) or (ii) for each prime).
func nestedRadicalStepIsIrreducible(g *nestedRadicalGen, built, towerOrder []*nestedRadicalGen, byName map[string]*nestedRadicalGen) bool {
	// S, top of the tower first, for the norm.
	var chain []*nestedRadicalGen
	subfieldDegree := 1
	for i := len(towerOrder) - 1; i >= 0; i-- {
		if g.deps[towerOrder[i].name] {
			chain = append(chain, towerOrder[i])
			subfieldDegree *= towerOrder[i].index
		}
	}
	for name := range g.deps {
		if byName[name] == nil {
			return false
		}
	}
	norm, ok := nestedRadicalNorm(g.radicand, chain)
	if !ok || norm == nil || norm.IsZero() {
		return false
	}
	if !valuationsCoprimeToIndex(norm, g.index) {
		return false
	}
	for _, p := range primeDivisorsOfInt(g.index) {
		for _, o := range built {
			if g.deps[o.name] || o.index%p != 0 {
				continue
			}
			if p == 2 && subfieldDegree%2 == 0 && o.baseSquareRoot() {
				continue // step (ii)
			}
			return false
		}
	}
	return true
}

// nestedRadicalNorm is the norm to K0 of e, an element of K0(chain), with chain listed from the
// top generator down. The norm from K(y) to K, for y^n = a irreducible over K, of a polynomial
// B(y) is the resultant of y^n - a and B (the product of B over the roots, y^n - a being monic),
// and a norm in a tower is the composition of the norms of its steps. The sign convention of the
// resultant does not matter to the caller, which reads valuations only.
func nestedRadicalNorm(e *RationalFunc, chain []*nestedRadicalGen) (*RationalFunc, bool) {
	cur := e.Simplify()
	for _, y := range chain {
		num, ok := nestedRadicalNormStep(cur.Num, y)
		if !ok {
			return nil, false
		}
		den, ok := nestedRadicalNormStep(cur.Den, y)
		if !ok || den.IsZero() {
			return nil, false
		}
		cur = num.Div(den).Simplify()
	}
	return cur, true
}

// nestedRadicalNormStep is the norm of the polynomial p from K(y) down to K, y^n = a.
func nestedRadicalNormStep(p *PolyMV, y *nestedRadicalGen) (*RationalFunc, bool) {
	b, err := PolyMVToPolyOverFieldSafe(p, y.name)
	if err != nil || b == nil {
		return nil, false
	}
	if b.IsZero() {
		return NewRationalZero(), true
	}
	if b.Degree() == 0 {
		// An element of K: its norm is its n-th power.
		c := b.Const
		if c == nil {
			return nil, false
		}
		out := NewRationalOne()
		for i := 0; i < y.index; i++ {
			out = out.Mul(c)
		}
		return out.Simplify(), true
	}
	minimal := NewPolyOverFieldMonomial(y.name, NewRationalOne(), y.index).
		Add(NewPolyOverFieldConst(y.radicand.Neg()))
	res, err := Resultant(minimal, b)
	if err != nil || res == nil {
		return nil, false
	}
	if res.IsZero() {
		return NewRationalZero(), true
	}
	if res.Degree() != 0 || res.Const == nil {
		return nil, false
	}
	return res.Const.Simplify(), true
}

// primeDivisorsOfInt lists the primes dividing n >= 2, in increasing order.
func primeDivisorsOfInt(n int) []int {
	var out []int
	for p := 2; p*p <= n; p++ {
		if n%p == 0 {
			out = append(out, p)
			for n%p == 0 {
				n /= p
			}
		}
	}
	if n > 1 {
		out = append(out, n)
	}
	sort.Ints(out)
	return out
}
