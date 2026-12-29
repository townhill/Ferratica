package polynomial

import (
	"fmt"
	"math/big"
	"sort"
)

// Chapter 6 over a coefficient field that holds an algebraic FUNCTION generator
// (Ferratica-cwp38).
//
// Bronstein, Symbolic Integration I, p.181 solves Dy + f y = g over k(t), t a monomial over k, for
// ANY differential field k in which one can compute: every degree, gcd and zero test is a test in k.
// When k = k0(x)(s) with s algebraic, s^2 = x^2+1 say, a RationalFunc reads s as an indeterminate.
// That is arithmetic in another differential field, k0(x, S) with S transcendental and DS given by the
// formula of Ds, and an equation without a solution there may have one in k(t). With t = log(x),
// f = (x*s/(x^2+1) + 2*t/x)/2 and g = Ds + f*s REDUCED modulo s^2 = x^2+1, y = s is a solution in
// k(t), but Ds + f*S - g is nonzero over k0(x, S), and PolyRischDENoCancel1 (p.208) reported a
// certified "no solution".
//
// What makes the steps exact:
//
//   - A quotient N/M of polynomials in s is zero in k iff N reduces to zero modulo the relations. So a
//     polynomial in t whose coefficients have been REDUCED has its true degree and leading
//     coefficient. The steps that only compare degrees and divide by leading coefficients (Lemmas
//     6.3.1-6.3.5 and 6.5.1, the boxes of pp.198-201 and 208-213) are therefore exact once every
//     polynomial they look at is reduced (rdeDriver.reduce, noCancelReduce).
//   - A gcd or a division of polynomials in t whose coefficients are free of s is the same over k and
//     over the subfield without s (Euclid's algorithm never leaves the subfield).
//   - The orders at t (p.190) and at t^2+1 (p.192) of a reduced b or c are exact: numerator and
//     denominator are polynomials in s of degree below the relation's, and dividing by a monic
//     polynomial with rational coefficients keeps them so. The cancellation test of p.192 needs
//     sqrt(-1) not in k, which rdeCoeffField never grants with an algebraic extension, so it is
//     undecided there.
//   - A gcd of polynomials whose coefficients mention s is not the gcd over the free symbol: t - s
//     and t^2 - x^2 - 1 have the common factor t - s over k, and gcd 1 when s is free. The weak
//     normalizer, the normal denominator and SPDE take their gcds, divisions and extended-Euclidean
//     steps in k[t] itself (algebraicFieldArith, function_field_arith.go), after f and g have been
//     written in lowest terms over k.
//
// A question IN k whose data mention s (a Risch equation, a limited integration or a logarithmic
// derivative, asked by the recursion of Chapter 6) goes to the solver of
// rde_algebraic_coefficient_hook.go, since Chapter 6 itself needs a monomial on top.
//
// CLAUDE.md §7 override: these stay undecided. (1) Questions that solver declines: k with a declared
// parameter, with an algebraic constant beside s, with a tangent, or of degree above its bound over the
// field of its logarithms and exponentials. (2) The parametric problem of Chapter 7 when the solver
// declines it, the degree-bounded polynomial problems of Chapter 7 and the coupled systems of Chapter 8
// (noteFunctionGenerators, coupledPolyUndecided), whose linear algebra is not done over k here.
//
// The argument uses that the tower is a field, i.e. that every minimal polynomial is irreducible over
// the field below; that is the tower's own invariant, and the zero test of field_reduce.go uses it too.

// functionGeneratorMentioned returns the first (sorted) algebraic function generator that one of the
// elements mentions, or "".
func functionGeneratorMentioned(D *DiffOperator, field *DifferentialField, rs ...*RationalFunc) string {
	set := map[string]bool{}
	for _, r := range rs {
		if r == nil {
			continue
		}
		for _, v := range rdeSortedVariables(r) {
			set[v] = true
		}
	}
	return firstFunctionGenerator(set, D, field)
}

func firstFunctionGenerator(set map[string]bool, D *DiffOperator, field *DifferentialField) string {
	vars := make([]string, 0, len(set))
	for v := range set {
		vars = append(vars, v)
	}
	sort.Strings(vars)
	for _, v := range vars {
		if isAlgebraicFunctionGenerator(v, D, field) {
			return v
		}
	}
	return ""
}

// functionGeneratorInPolys is functionGeneratorMentioned for the coefficients of polynomials.
func functionGeneratorInPolys(D *DiffOperator, field *DifferentialField, ps ...*PolyOverField) string {
	var coeffs []*RationalFunc
	for _, p := range ps {
		if p != nil {
			coeffs = append(coeffs, polyCoefficients(p)...)
		}
	}
	return functionGeneratorMentioned(D, field, coeffs...)
}

// functionGeneratorReachable returns an algebraic function generator that the elements, or the
// derivatives of the generators they are built from, mention, or "". When there is none, the elements
// and all their derivatives lie in a differential subfield free of such generators.
func functionGeneratorReachable(D *DiffOperator, field *DifferentialField, rs ...*RationalFunc) string {
	return firstFunctionGenerator(reachableVariables(D, rs...), D, field)
}

// reachableVariables is the set of variables of the elements, closed under taking derivatives.
func reachableVariables(D *DiffOperator, rs ...*RationalFunc) map[string]bool {
	seen := map[string]bool{}
	pending := rs
	for len(pending) > 0 {
		var next []*RationalFunc
		for _, r := range pending {
			if r == nil {
				continue
			}
			for _, v := range rdeSortedVariables(r) {
				if seen[v] {
					continue
				}
				seen[v] = true
				if D != nil {
					next = append(next, D.VarDeriv[v])
				}
			}
		}
		pending = next
	}
	return seen
}

// unknownFunctionRelation returns an algebraic function generator that the polynomials or their
// derivatives mention and whose relation field does not record (field nil, or D knows a generator
// that field does not), or "".
func unknownFunctionRelation(D *DiffOperator, field *DifferentialField, ps ...*PolyOverField) string {
	if D == nil {
		return ""
	}
	var rs []*RationalFunc
	for _, p := range ps {
		if p != nil {
			rs = append(rs, polyCoefficients(p)...)
			if p.Var != "" {
				rs = append(rs, D.VarDeriv[p.Var])
			}
		}
	}
	return unknownFunctionRelationIn(D, field, rs...)
}

// unknownFunctionRelationIn is unknownFunctionRelation for elements of k(t).
func unknownFunctionRelationIn(D *DiffOperator, field *DifferentialField, rs ...*RationalFunc) string {
	if D == nil {
		return ""
	}
	unknown := map[string]bool{}
	for v := range D.VarDeriv {
		if (field == nil || field.GetExtension(v) == nil) && isAlgebraicFunctionGenerator(v, D, field) {
			unknown[v] = true
		}
	}
	if len(unknown) == 0 {
		return ""
	}
	found := map[string]bool{}
	for v := range reachableVariables(D, rs...) {
		if unknown[v] {
			found[v] = true
		}
	}
	return firstFunctionGenerator(found, D, field)
}

// reduceFunctionRelations reduces r modulo the relations of the tower when r mentions an algebraic
// function generator, and returns r unchanged otherwise.
func (d *rdeDriver) reduceFunctionRelations(r *RationalFunc) (*RationalFunc, error) {
	gen := functionGeneratorMentioned(d.D, d.field, r)
	if gen == "" {
		return r, nil
	}
	if d.field == nil || d.field.GetExtension(gen) == nil {
		return nil, rdeUndecidedError("the relation of the algebraic generator %s is not known", gen)
	}
	reduced, err := ReduceRationalFuncModuloField(r, d.field)
	if err != nil {
		return nil, fmt.Errorf("reducing %v modulo the relation of %s: %w", r, gen, err)
	}
	return reduced.Simplify(), nil
}

// noteInexact records a step as undecided when a gcd it takes would read an algebraic function
// generator as a free symbol.
func (d *rdeDriver) noteInexact(step, gen string) {
	if gen != "" {
		d.undecided("%s: a gcd over %s would treat the algebraic generator %s as a free symbol", step, d.t, gen)
	}
}

// functionFieldArith returns exact arithmetic for k when the elements, or the derivatives of the
// generators they are built from, mention an algebraic function generator, and nil when they do not
// (plain arithmetic is exact then). It is also nil when the relation of a generator is not known
// (unknownFunctionRelation); a caller must not report a negative in that case.
func functionFieldArith(D *DiffOperator, field *DifferentialField, t string, rs ...*RationalFunc) (*algebraicFieldArith, error) {
	if D == nil || field == nil {
		return nil, nil
	}
	all := append([]*RationalFunc{D.VarDeriv[t]}, rs...)
	used := reachableVariables(D, all...)
	delete(used, t)
	if firstFunctionGenerator(used, D, field) == "" || unknownFunctionRelationIn(D, field, all...) != "" {
		return nil, nil
	}
	arith, err := newAlgebraicFieldArith(field, used, t)
	if err != nil {
		return nil, fmt.Errorf("%w: %w", ErrRischDEUndecided, err)
	}
	return arith, nil
}

// rdePolyArith is the arithmetic of k[t] for the gcd-taking steps of Chapter 6: exact arithmetic over
// the algebraic function generators the data mention (functions non-nil), arithmetic modulo the
// algebraic constants of field, or plain arithmetic.
type rdePolyArith struct {
	D         *DiffOperator
	field     *DifferentialField
	functions *algebraicFieldArith
}

func newRDEPolyArith(D *DiffOperator, field *DifferentialField, t string, rs ...*RationalFunc) (*rdePolyArith, error) {
	functions, err := functionFieldArith(D, field, t, rs...)
	if err != nil {
		return nil, err
	}
	return &rdePolyArith{D: D, field: field, functions: functions}, nil
}

func (k *rdePolyArith) reduce(p *PolyOverField) (*PolyOverField, error) {
	if k.functions != nil {
		return k.functions.canonPoly(p)
	}
	return noCancelReduce(p, k.field)
}

func (k *rdePolyArith) gcd(a, b *PolyOverField) (*PolyOverField, error) {
	if k.functions != nil {
		return k.functions.gcd(a, b)
	}
	return rdeNDGCD(a, b, k.field)
}

func (k *rdePolyArith) divide(a, b *PolyOverField) (*PolyOverField, *PolyOverField, error) {
	if k.functions != nil {
		return k.functions.divide(a, b)
	}
	return rdeNDDivide(a, b, k.field)
}

func (k *rdePolyArith) monic(p *PolyOverField) (*PolyOverField, error) {
	if k.functions != nil {
		return k.functions.monic(p)
	}
	return rdeMonicPoly(p)
}

func (k *rdePolyArith) splitFactor(p *PolyOverField) (*PolyOverField, *PolyOverField, error) {
	if k.functions != nil {
		return k.functions.splitFactor(p, k.D.DerivPolyOverField)
	}
	return SplitFactor(p, k.D)
}

// extendedEuclidean returns r, z with b*r + a*z = c and deg(r) < deg(a), for gcd(a, b) = 1.
func (k *rdePolyArith) extendedEuclidean(b, a, c *PolyOverField) (r, z *PolyOverField, err error) {
	if k.functions == nil {
		return ExtendedEuclideanWithField(b, a, c, k.field)
	}
	if r, err = k.functions.solveCongruence(b, c, a); err != nil {
		return nil, nil, err
	}
	z, err = k.functions.divideExact(c.Sub(b.Mul(r)), a)
	return r, z, err
}

// lowestTerms writes r in lowest terms over k when r may hide a common factor.
func (k *rdePolyArith) lowestTerms(r *RationalFunc, t string) (*RationalFunc, error) {
	if k.functions == nil {
		return r, nil
	}
	return k.functions.cancel(r, t)
}

// functionWeakNormalizer is WeakNormalizer(f, D) (p.183) over a coefficient field with algebraic
// function generators, for f in lowest terms. ok is false when the positive integer roots of the
// resultant were not determined.
func (d *rdeDriver) functionWeakNormalizer(k *algebraicFieldArith, f *RationalFunc) (q *PolyOverField, ok bool, err error) {
	one := NewPolyOverFieldConst(rationalOne)
	num, den, err := k.lowestTerms(f, d.t)
	if err != nil {
		return nil, false, err
	}
	dn, _, err := k.splitFactor(den, d.D.DerivPolyOverField)
	if err != nil {
		return nil, false, err
	}
	if dn.Degree() <= 0 {
		return one, true, nil
	}
	// g <- gcd(d_n, dd_n/dt); d* <- d_n/g; d1 <- d*/gcd(d*, g)
	dnPrime, err := dn.Differentiate()
	if err != nil {
		return nil, false, err
	}
	g, err := k.gcd(dn, dnPrime)
	if err != nil {
		return nil, false, err
	}
	dStar, err := k.divideExact(dn, g)
	if err != nil {
		return nil, false, err
	}
	repeated, err := k.gcd(dStar, g)
	if err != nil {
		return nil, false, err
	}
	d1, err := k.divideExact(dStar, repeated)
	if err != nil {
		return nil, false, err
	}
	if d1, err = k.monic(d1); err != nil {
		return nil, false, err
	}
	if d1.Degree() <= 0 {
		return one, true, nil
	}
	// (a, b) <- ExtendedEuclidean(den(f)/d1, d1, num(f))
	cofactor, err := k.divideExact(den, d1)
	if err != nil {
		return nil, false, err
	}
	a, err := k.solveCongruence(cofactor, num, d1)
	if err != nil {
		return nil, false, err
	}
	dd1, err := d.D.DerivPolyOverField(d1)
	if err != nil {
		return nil, false, err
	}
	if dd1, err = k.canonPoly(dd1); err != nil {
		return nil, false, err
	}
	roots, ok := functionRootCandidates(k, d1, a, dd1)
	if !ok {
		return one, false, nil
	}
	q = one
	for _, n := range roots {
		g, err := k.gcd(a.Sub(dd1.Mul(NewPolyOverFieldConst(NewRationalFuncFromInt(n)))), d1)
		if err != nil {
			return nil, false, err
		}
		for i := 0; i < n && g.Degree() > 0; i++ {
			if q, err = k.canonPoly(q.Mul(g)); err != nil {
				return nil, false, err
			}
		}
	}
	return q, true, nil
}

// functionRootCandidates returns positive integers that include every positive integer root of
// r(z) = resultant_t(d1, a - z*Dd1), d1 monic, over k = L(v_1, ..., v_m).
//
// Let R be the subring of L generated by the coefficients that occur, and sigma: R -> Q a
// substitution of rationals for the transcendental variables with no denominator zero. The relations
// m_i are monic, so sigma extends to R[v_1..v_m]/(m_i) -> Q[v_1..v_m]/(sigma m_i), a ring that need not
// be a field. If r(n) = 0 in k then sigma(r)(n) lies in the ideal (sigma m_i), so the iterated
// resultant of sigma(r) with the sigma m_i, which lies in that ideal's elimination, vanishes at n
// (Res_v(m, m*q) = 0). That norm is a polynomial over Q, and its positive integer roots are the
// candidates. A spurious one is harmless: the caller keeps n only if gcd(a - n*Dd1, d1) != 1.
func functionRootCandidates(k *algebraicFieldArith, d1, a, dd1 *PolyOverField) ([]int, bool) {
	isRelation := map[string]bool{}
	polys := []*PolyOverField{d1, a, dd1}
	for _, rel := range k.relations {
		isRelation[rel.v] = true
		polys = append(polys, rel.m)
	}
	set := map[string]bool{}
	for _, p := range polys {
		for _, c := range polyCoefficients(p) {
			for _, v := range rdeSortedVariables(c) {
				if !isRelation[v] {
					set[v] = true
				}
			}
		}
	}
	vars := sortedStringKeys(set)
	z := generateUniqueVarName(d1, a, "rdeWZ")
	primes := rtSpecializationPrimes(8*len(vars) + 8)
	return intersectRootCandidates(len(vars), func(attempt int) ([]*big.Int, rdeDecision) {
		subs := map[string]*RationalFunc{}
		for i, v := range vars {
			subs[v] = NewRationalConst(big.NewRat(int64(primes[i+attempt*len(vars)]+attempt), 1))
		}
		at := make([]*PolyOverField, len(polys))
		for i, p := range polys {
			sp, err := substituteInPolyOverFieldCoeffs(p, subs)
			if err != nil || sp == nil {
				return nil, rdeUndecided
			}
			at[i] = normalizePolyOverFieldInput(sp)
		}
		if at[0].Degree() != d1.Degree() {
			return nil, rdeUndecided
		}
		zPoly := NewPolyOverFieldConst(NewRationalFunc(NewPolyVar(z), polyOne))
		norm, ok := rdeEliminate(at[0], at[1].Sub(at[2].Mul(zPoly)))
		for i := len(k.relations) - 1; ok && i >= 0; i-- {
			v := k.relations[i].v
			if polyMVDependsOnVar(norm.Den, v) {
				return nil, rdeUndecided
			}
			norm, ok = rdeEliminate(at[3+i], convertPolyMVToPolyOverField(norm.Num, v))
		}
		if !ok || norm.IsZero() {
			return nil, rdeUndecided
		}
		roots, _, decided := rdeIntegerRootsQ(convertPolyMVToPolyOverField(norm.Num, z))
		if !decided {
			return nil, rdeDecidedNoSolution
		}
		positive := make([]*big.Int, 0, len(roots))
		for _, r := range roots {
			if r.Sign() > 0 {
				positive = append(positive, r)
			}
		}
		return positive, rdeSolved
	})
}

// rdeEliminate is resultant(m, p) for a monic m of positive degree. A p of degree 0 is returned
// itself: the resultant is a power of it, with the same roots.
func rdeEliminate(m, p *PolyOverField) (*RationalFunc, bool) {
	p = normalizePolyOverFieldInput(p)
	if p.IsZero() {
		return rationalZero, true
	}
	if p.Degree() == 0 {
		return p.Const.Simplify(), true
	}
	res, err := resultantWithCoefficientWorkLimit(m, p, rdeResidueRefutationResultantWork)
	if err != nil || res == nil || (!res.IsZero() && res.Degree() != 0) {
		return nil, false
	}
	if res.IsZero() || res.Const == nil {
		return rationalZero, true
	}
	return res.Const.Simplify(), true
}
