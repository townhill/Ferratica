package polynomial

import (
	"fmt"
	"math/big"
	"slices"
	"sort"
	"strings"

	"ferratica/ast"
)

// Members of a solution family at which the equation is undefined (Ferratica-dh7bu).
//
// A general solution x = a + p*n is valid for exactly those integers n at which the equation is
// defined and holds. sin(x)/x = 0 has the candidates 2*pi*n and pi + 2*pi*n, and the divisor x
// vanishes at one member, n = 0 of the first. Sampling the divisor at a few values of n cannot
// decide this: it either drops the whole family or misses the member (sin(x)/(x - 5*pi) = 0).
//
// The members are found exactly instead. Every guard G (eqSolver.guards) is itself solved for
// its zeros, G(x) = 0. A zero is a constant z or a family z0 + z1*m, and the excluded n are the
// integer solutions of
//
//	a + p*n - z0 - z1*m = 0.
//
// The left side is expanded as a polynomial in n, m and the other generators (pi, i with
// i^2 = -1, free symbols, constant kernels). Each monomial in the other generators gives one
// linear equation alpha + beta*n + gamma*m = 0 over Q. A solution of that system makes the left
// side vanish identically, so it is a proved zero of the guard. With generators that are symbols
// alone the monomials are linearly independent over Q (pi is transcendental), so there are no
// other solutions. The solution set in n is empty, one integer, a residue class (the family is
// then split into the remaining classes) or every integer (the family is dropped).
//
// What this cannot decide (a guard the solver declines, a family that is not linear in n,
// constant kernels) is left to the numeric check of verifyCandidate, which declines when a guard
// vanishes at some samples of a family and not at others.

// solveFamily is one accepted solution: its text, the values of the integer parameter that are
// excluded from it, and where its members are real (solve_real_members.go): a range of the
// parameter, or a condition with free symbols.
type solveFamily struct {
	text      string
	excluded  []*big.Int
	members   integerRange
	realWhere string
}

type solveExclusionKind int

const (
	solveExcludeNone solveExclusionKind = iota
	solveExcludeOne
	solveExcludeClass
	solveExcludeAll
)

// solveExclusion is the set of n at which a family meets one zero of a guard: n = n (One), or
// n = residue modulo modulus (Class).
type solveExclusion struct {
	kind             solveExclusionKind
	n                *big.Int
	residue, modulus *big.Int
}

// solveZeroParameter stands for the integer parameter of a guard's zero family; it cannot be
// typed by a user as part of an equation that also uses it, because the solver never prints it.
const solveZeroParameter = "solveGuardInteger"

// solveMaxFamilySplit bounds the number of residue classes a family is split into.
const solveMaxFamilySplit = 64

// solveConstantPolyIn expands a constant expression over the generators of g (see
// solveConstantPoly).
func solveConstantPolyIn(text string, g *spGens) (*spPoly, error) {
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return nil, err
	}
	p, err := spFromAST(mapExprAST(parsed, solveGaussianRationalForm), g, true)
	if err != nil {
		return nil, err
	}
	if gi, ok := g.index["i"]; ok {
		p = p.reduceImaginaryUnit(gi)
	}
	return p, nil
}

// solveLinearRows reads d as a sum over monomials in the other generators of
// alpha + beta*n + gamma*m, and returns the rows (alpha, beta, gamma). ok is false when d is not
// of that shape.
func solveLinearRows(d *spPoly, nGen, mGen int) (rows [][3]*big.Rat, ok bool) {
	byKey := map[string]*[3]*big.Rat{}
	var keys []string
	for k, c := range d.terms {
		idx, exp := spKeyPairs(k)
		col, degree := 0, 0
		for j := range idx {
			switch idx[j] {
			case nGen:
				col, degree, exp[j] = 1, degree+exp[j], 0
			case mGen:
				col, degree, exp[j] = 2, degree+exp[j], 0
			}
		}
		if degree > 1 {
			return nil, false
		}
		rest := spKey(idx, exp)
		row := byKey[rest]
		if row == nil {
			row = &[3]*big.Rat{new(big.Rat), new(big.Rat), new(big.Rat)}
			byKey[rest] = row
			keys = append(keys, rest)
		}
		row[col].Add(row[col], new(big.Rat).SetFrac(c, d.den))
	}
	sort.Strings(keys)
	for _, k := range keys {
		rows = append(rows, *byKey[k])
	}
	return rows, true
}

// solveIntegerPoints returns the integers n for which some integer m satisfies every row
// alpha + beta*n + gamma*m = 0.
func solveIntegerPoints(rows [][3]*big.Rat) solveExclusion {
	none := solveExclusion{kind: solveExcludeNone}
	mul := func(a, b *big.Rat) *big.Rat { return new(big.Rat).Mul(a, b) }
	det := func(a, b, c, d *big.Rat) *big.Rat { return new(big.Rat).Sub(mul(a, d), mul(b, c)) }
	var lead *[3]*big.Rat
	for j := range rows {
		if rows[j][1].Sign() != 0 || rows[j][2].Sign() != 0 {
			lead = &rows[j]
			break
		}
	}
	if lead == nil {
		for _, r := range rows {
			if r[0].Sign() != 0 {
				return none
			}
		}
		return solveExclusion{kind: solveExcludeAll}
	}
	for _, r := range rows {
		d := det(lead[1], lead[2], r[1], r[2])
		if d.Sign() == 0 {
			continue
		}
		// Two independent rows: one rational point (n, m), by Cramer's rule.
		n := new(big.Rat).Quo(det(lead[2], lead[0], r[2], r[0]), d)
		m := new(big.Rat).Quo(det(lead[0], lead[1], r[0], r[1]), d)
		for _, other := range rows {
			sum := new(big.Rat).Add(other[0], mul(other[1], n))
			if sum.Add(sum, mul(other[2], m)).Sign() != 0 {
				return none
			}
		}
		if !n.IsInt() || !m.IsInt() {
			return none
		}
		return solveExclusion{kind: solveExcludeOne, n: new(big.Int).Set(n.Num())}
	}
	// Every row is a multiple of lead in (beta, gamma): consistent only if it is one in alpha too.
	for _, r := range rows {
		if det(lead[0], lead[1], r[0], r[1]).Sign() != 0 || det(lead[0], lead[2], r[0], r[2]).Sign() != 0 {
			return none
		}
	}
	return solveIntegerPointsOnLine(lead[0], lead[1], lead[2])
}

// solveIntegerPointsOnLine returns the integers n for which alpha + beta*n + gamma*m = 0 has an
// integer solution m; beta and gamma are not both zero.
func solveIntegerPointsOnLine(alpha, beta, gamma *big.Rat) solveExclusion {
	none := solveExclusion{kind: solveExcludeNone}
	switch {
	case gamma.Sign() == 0:
		n := new(big.Rat).Quo(new(big.Rat).Neg(alpha), beta)
		if !n.IsInt() {
			return none
		}
		return solveExclusion{kind: solveExcludeOne, n: new(big.Int).Set(n.Num())}
	case beta.Sign() == 0:
		if m := new(big.Rat).Quo(new(big.Rat).Neg(alpha), gamma); !m.IsInt() {
			return none
		}
		return solveExclusion{kind: solveExcludeAll}
	}
	// Integers B, G, A with B*n + G*m = A.
	scale := new(big.Int).Mul(alpha.Denom(), new(big.Int).Mul(beta.Denom(), gamma.Denom()))
	whole := func(r *big.Rat) *big.Int {
		return new(big.Int).Quo(new(big.Int).Mul(r.Num(), scale), r.Denom())
	}
	a, b, g := new(big.Int).Neg(whole(alpha)), whole(beta), whole(gamma)
	common := new(big.Int).GCD(nil, nil, new(big.Int).Abs(b), new(big.Int).Abs(g))
	if new(big.Int).Mod(a, common).Sign() != 0 {
		return none
	}
	a.Quo(a, common)
	b.Quo(b, common)
	modulus := new(big.Int).Abs(g.Quo(g, common))
	if modulus.Cmp(big.NewInt(1)) == 0 {
		return solveExclusion{kind: solveExcludeAll}
	}
	// b is a unit modulo modulus: n = a/b there.
	inverse := new(big.Int).ModInverse(new(big.Int).Mod(b, modulus), modulus)
	if inverse == nil {
		return none // unreachable: gcd(b, modulus) = 1
	}
	residue := new(big.Int).Mod(new(big.Int).Mul(a, inverse), modulus)
	return solveExclusion{kind: solveExcludeClass, residue: residue, modulus: modulus}
}

// familyMeetsZero returns the n at which the family meets the zero (zeroParam names the zero's
// own integer parameter, "" for a constant zero). ok is false when that could not be read off: a
// family or zero that is not linear in its parameter.
func (s *eqSolver) familyMeetsZero(family, zero, zeroParam string) (solveExclusion, bool) {
	var none solveExclusion
	if zeroParam != "" {
		renamed, err := SubsExprString(zero, map[string]string{zeroParam: solveZeroParameter})
		if err != nil {
			return none, false
		}
		zero = renamed
	}
	g := newSpGens()
	nGen, err1 := g.intern(s.param, false, true)
	mGen, err2 := g.intern(solveZeroParameter, false, true)
	if err1 != nil || err2 != nil {
		return none, false
	}
	pf, err := solveConstantPolyIn(family, g)
	if err != nil {
		return none, false
	}
	pz, err := solveConstantPolyIn(zero, g)
	if err != nil {
		return none, false
	}
	if coeffs, deg := spCoefficientsIn(pf, nGen); deg != 1 || coeffs[1] == nil || coeffs[1].isZero() {
		return none, false
	}
	if _, deg := spCoefficientsIn(pz, nGen); deg != 0 {
		return none, false
	}
	rows, ok := solveLinearRows(pf.add(pz, -1), nGen, mGen)
	if !ok {
		return none, false
	}
	return solveIntegerPoints(rows), true
}

// subfamily substitutes n -> modulus*n + residue in a family that is linear in n.
func (s *eqSolver) subfamily(family string, modulus, residue *big.Int) (string, error) {
	g := newSpGens()
	nGen, err := g.intern(s.param, false, true)
	if err != nil {
		return "", err
	}
	p, err := solveConstantPolyIn(family, g)
	if err != nil {
		return "", err
	}
	coeffs, deg := spCoefficientsIn(p, nGen)
	if deg != 1 || coeffs[1] == nil {
		return "", fmt.Errorf("the family %s is not linear in %s", family, s.param)
	}
	out := spZero()
	if coeffs[0] != nil {
		out = out.add(coeffs[0], 1)
	}
	shift := coeffs[1].clone()
	shift.scaleBy(new(big.Rat).SetInt(residue))
	step := coeffs[1].clone()
	step.scaleBy(new(big.Rat).SetInt(modulus))
	if step, err = step.mul(spGen(nGen)); err != nil {
		return "", err
	}
	text, _ := out.add(shift, 1).add(step, 1).format(g)
	return text, nil
}

// applyExclusion removes the excluded members from one family; the result is empty when the
// whole family goes.
func (s *eqSolver) applyExclusion(f solveFamily, ex solveExclusion) ([]solveFamily, error) {
	switch ex.kind {
	case solveExcludeAll:
		return nil, nil
	case solveExcludeOne:
		for _, n := range f.excluded {
			if n.Cmp(ex.n) == 0 {
				return []solveFamily{f}, nil
			}
		}
		excluded := append(append([]*big.Int{}, f.excluded...), ex.n)
		return []solveFamily{{text: f.text, excluded: excluded}}, nil
	case solveExcludeClass:
		if !ex.modulus.IsInt64() || ex.modulus.Int64() > solveMaxFamilySplit {
			return nil, fmt.Errorf("%w: the family %s would be split into %s residue classes", ErrSolveDeclined, f.text, ex.modulus)
		}
		var out []solveFamily
		for j := int64(0); j < ex.modulus.Int64(); j++ {
			residue := big.NewInt(j)
			if residue.Cmp(ex.residue) == 0 {
				continue
			}
			text, err := s.subfamily(f.text, ex.modulus, residue)
			if err != nil {
				return nil, fmt.Errorf("%w: %v", ErrSolveDeclined, err)
			}
			sub := solveFamily{text: text}
			for _, n := range f.excluded {
				// n = modulus*n' + residue
				quo, rem := new(big.Int).DivMod(new(big.Int).Sub(n, residue), ex.modulus, new(big.Int))
				if rem.Sign() == 0 {
					sub.excluded = append(sub.excluded, quo)
				}
			}
			out = append(out, sub)
		}
		return out, nil
	}
	return []solveFamily{f}, nil
}

// solveGuardFactors splits a guard into factors: it vanishes exactly where one of them does (a
// factor without a value there is a guard of its own). A product is split at its factors, a
// positive integer power gives its base, and a polynomial in symbols is factorized.
func solveGuardFactors(guard string) []string {
	parsed, err := parseStandaloneExpr(guard)
	if err != nil {
		return []string{guard}
	}
	var out []string
	var walk func(e ast.Expr)
	walk = func(e ast.Expr) {
		g := newSpGens()
		if p, err := spFromAST(e, g, false); err == nil {
			if _, factors, err := spFactorize(p, g); err == nil && len(factors) > 0 {
				for _, fac := range factors {
					text, _ := fac.poly.format(g)
					out = append(out, text)
				}
				return
			}
		}
		if b, ok := e.(*ast.BinaryExpr); ok {
			switch {
			case b.Op == ast.BinaryMul:
				walk(b.Left)
				walk(b.Right)
				return
			case b.Op == ast.BinaryPow:
				if k, small := spSmallInteger(b.Right); small && k > 0 {
					walk(b.Left)
					return
				}
			}
		}
		out = append(out, ast.Format(e))
	}
	walk(parsed)
	return out
}

// factorZeros solves factor = 0 for the variable. ok is false when the solver declines.
func (s *eqSolver) factorZeros(guard, variable string) (*SolveResult, bool) {
	if s.guardZeroCache == nil {
		s.guardZeroCache = map[string]*SolveResult{}
	}
	if res, seen := s.guardZeroCache[guard]; seen {
		return res, res != nil
	}
	res, err := SolveEquationString(guard, variable)
	if err != nil {
		res = nil
	}
	s.guardZeroCache[guard] = res
	return res, res != nil
}

// excludeGuardZeros removes from a family the members at which a guard is proved to vanish.
func (s *eqSolver) excludeGuardZeros(variable, candidate string) ([]solveFamily, error) {
	families := []solveFamily{{text: candidate}}
	for _, guard := range s.guards {
		for _, factor := range solveGuardFactors(guard) {
			parsed, err := parseStandaloneExpr(factor)
			if err != nil || !containsVariable(parsed, variable) {
				continue // a constant factor: nonzero, or the equation is defined nowhere
			}
			var next []solveFamily
			for _, f := range families {
				kept, err := s.excludeFactor(f, factor, variable)
				if err != nil {
					return nil, err
				}
				next = append(next, kept...)
			}
			families = next
		}
	}
	return families, nil
}

// excludeFactor removes from one family the members at which one factor of a guard vanishes:
// by substitution when the factor is a polynomial, and by the factor's zeros otherwise.
func (s *eqSolver) excludeFactor(f solveFamily, factor, variable string) ([]solveFamily, error) {
	families := []solveFamily{f}
	if exclusions, ok := s.polynomialFactorZeros(f.text, factor, variable); ok {
		for _, ex := range exclusions {
			var next []solveFamily
			for _, cur := range families {
				kept, err := s.applyExclusion(cur, ex)
				if err != nil {
					return nil, err
				}
				next = append(next, kept...)
			}
			families = next
		}
		return families, nil
	}
	zeros, ok := s.factorZeros(factor, variable)
	if !ok {
		return families, nil
	}
	zeroParam := ""
	if len(zeros.Parameters) == 1 {
		zeroParam = zeros.Parameters[0]
	}
	for _, zero := range zeros.Solutions {
		var err error
		if families, err = s.excludeZero(families, zero, zeroParam); err != nil {
			return nil, err
		}
	}
	return families, nil
}

// polynomialFactorZeros finds the n at which a polynomial factor P(x) vanishes on the family.
// P(family) is a polynomial in n and the other generators; each monomial in the other generators
// carries a polynomial in n over Q, and a common integer root of all of them makes P(family)
// vanish identically (a proved zero). With symbols alone for generators there are no others (see
// the head of this file). ok is false when the factor is not a polynomial in symbols or the
// roots could not be found.
func (s *eqSolver) polynomialFactorZeros(family, factor, variable string) ([]solveExclusion, bool) {
	parsed, err := parseStandaloneExpr(factor)
	if err != nil {
		return nil, false
	}
	if _, err := spFromAST(parsed, newSpGens(), false); err != nil {
		return nil, false
	}
	text, err := SubsExprString(factor, map[string]string{variable: "(" + family + ")"})
	if err != nil {
		return nil, false
	}
	g := newSpGens()
	nGen, err := g.intern(s.param, false, true)
	if err != nil {
		return nil, false
	}
	p, err := solveConstantPolyIn(text, g)
	if err != nil {
		return nil, false
	}
	if p.isZero() {
		return []solveExclusion{{kind: solveExcludeAll}}, true
	}
	polys := solveSplitByParameter(p, nGen)
	candidates, ok := solveIntegerRoots(polys[0])
	if !ok {
		return nil, false
	}
	var out []solveExclusion
	for _, n := range candidates {
		common := true
		for _, q := range polys {
			common = common && solveHorner(q, n).Sign() == 0
		}
		if common {
			out = append(out, solveExclusion{kind: solveExcludeOne, n: n})
		}
	}
	return out, true
}

// solveSplitByParameter splits p by the monomials in the generators other than nGen: each
// carries a polynomial in n, returned as its coefficients (index = degree), in a fixed order.
func solveSplitByParameter(p *spPoly, nGen int) [][]*big.Rat {
	byKey := map[string][]*big.Rat{}
	var keys []string
	for k, c := range p.terms {
		idx, exp := spKeyPairs(k)
		d := 0
		for j := range idx {
			if idx[j] == nGen {
				d, exp[j] = exp[j], 0
			}
		}
		rest := spKey(idx, exp)
		if _, seen := byKey[rest]; !seen {
			keys = append(keys, rest)
		}
		for len(byKey[rest]) <= d {
			byKey[rest] = append(byKey[rest], new(big.Rat))
		}
		byKey[rest][d].Add(byKey[rest][d], new(big.Rat).SetFrac(c, p.den))
	}
	sort.Strings(keys)
	out := make([][]*big.Rat, len(keys))
	for j, k := range keys {
		out[j] = byKey[k]
	}
	return out
}

func solveHorner(coeffs []*big.Rat, n *big.Int) *big.Rat {
	at, acc := new(big.Rat).SetInt(n), new(big.Rat)
	for d := len(coeffs) - 1; d >= 0; d-- {
		acc.Mul(acc, at)
		acc.Add(acc, coeffs[d])
	}
	return acc
}

// solveIntegerRoots returns a list that contains every integer root of a nonzero polynomial over
// Q, given by its coefficients: 0 and the roots of the linear factors of its factorization over
// Q. The caller checks each one.
func solveIntegerRoots(coeffs []*big.Rat) ([]*big.Int, bool) {
	out := []*big.Int{new(big.Int)}
	g := newSpGens()
	gi, err := g.intern("n", false, true)
	if err != nil {
		return nil, false
	}
	p := spZero()
	for d, c := range coeffs {
		power, err := spGen(gi).pow(d)
		if err != nil {
			return nil, false
		}
		term, err := spConst(c).mul(power)
		if err != nil {
			return nil, false
		}
		p = p.add(term, 1)
	}
	if _, deg := spCoefficientsIn(p, gi); deg == 0 {
		return out, true
	}
	_, factors, err := spFactorize(p, g)
	if err != nil {
		return nil, false
	}
	for _, fac := range factors {
		parts, deg := spCoefficientsIn(fac.poly, gi)
		if deg != 1 || parts[0] == nil || parts[1] == nil {
			continue
		}
		a := new(big.Rat).SetFrac(parts[1].terms[""], parts[1].den)
		b := new(big.Rat).SetFrac(parts[0].terms[""], parts[0].den)
		if root := b.Quo(b.Neg(b), a); root.IsInt() {
			out = append(out, new(big.Int).Set(root.Num()))
		}
	}
	return out, true
}

// excludeZero removes from every family the members that meet one zero of a guard.
func (s *eqSolver) excludeZero(families []solveFamily, zero, zeroParam string) ([]solveFamily, error) {
	var next []solveFamily
	for _, f := range families {
		ex, ok := s.familyMeetsZero(f.text, zero, zeroParam)
		if !ok {
			next = append(next, f)
			continue
		}
		kept, err := s.applyExclusion(f, ex)
		if err != nil {
			return nil, err
		}
		next = append(next, kept...)
	}
	return next, nil
}

// verifyFamilies checks one candidate and returns what remains of it: nothing, the candidate, or
// a family with excluded members, possibly split into residue classes.
func (s *eqSolver) verifyFamilies(fText, variable, candidate string) ([]solveFamily, error) {
	families := []solveFamily{{text: candidate}}
	if parsed, err := parseStandaloneExpr(candidate); err == nil && containsVariable(parsed, s.param) {
		if families, err = s.excludeGuardZeros(variable, candidate); err != nil {
			return nil, err
		}
	}
	var out []solveFamily
	for _, f := range families {
		keep, err := s.verifyCandidate(fText, variable, f.text, solveSampleParameters(f.excluded), solveFarParameters(f))
		if err != nil {
			return nil, err
		}
		if keep {
			out = append(out, f)
		}
	}
	return out, nil
}

// solveSampleParameters returns three values of the integer parameter outside the excluded ones,
// the first of 0, 1, -2, 2, -3, 3, ...
func solveSampleParameters(excluded []*big.Int) []float64 {
	skip := map[int64]bool{}
	for _, n := range excluded {
		if n.IsInt64() {
			skip[n.Int64()] = true
		}
	}
	var out []float64
	try := func(n int64) {
		if !skip[n] && len(out) < 3 {
			out = append(out, float64(n))
		}
	}
	try(0)
	try(1)
	for k := int64(2); len(out) < 3; k++ {
		try(-k)
		try(k)
	}
	return out
}

// solveFarParameters returns values of the integer parameter further out, outside the excluded ones.
func solveFarParameters(f solveFamily) []float64 {
	var out []float64
	for _, n := range []int64{-1, 2, 3, -3, 10, -10, 101, -101, 1009, -1009} {
		if !slices.ContainsFunc(f.excluded, func(e *big.Int) bool { return e.Cmp(big.NewInt(n)) == 0 }) {
			out = append(out, float64(n))
		}
	}
	return out
}

// condition prints which members belong to the solution: "n != 0", or "n >= 0 and n != 2".
func (f solveFamily) condition(param string) string {
	sorted := append([]*big.Int{}, f.excluded...)
	sort.Slice(sorted, func(a, b int) bool { return sorted[a].Cmp(sorted[b]) < 0 })
	var parts []string
	if f.realWhere != "" {
		parts = append(parts, f.realWhere)
	}
	if f.members.lo != nil && f.members.hi != nil && f.members.lo.Cmp(f.members.hi) == 0 {
		return param + " = " + f.members.lo.String()
	}
	if f.members.lo != nil {
		parts = append(parts, param+" >= "+f.members.lo.String())
	}
	if f.members.hi != nil {
		parts = append(parts, param+" <= "+f.members.hi.String())
	}
	for _, n := range sorted {
		parts = append(parts, param+" != "+n.String())
	}
	return strings.Join(parts, " and ")
}

// invertCotangent solves cot(u) = r for u: the values u may take. cot(u) = 0 exactly where
// cos(u) = 0 (sin is then ±1), that is u = pi/2 + pi*n; cot(u) = ±i has no solution (with
// w = exp(2*i*u), cot(u) = i*(w + 1)/(w - 1)); otherwise cot(u) = r is tan(u) = 1/r.
func (s *eqSolver) invertCotangent(r string) ([]string, error) {
	if zero, err := s.constantVanishes(r); err != nil {
		return nil, err
	} else if zero {
		return []string{"pi/2 + pi*" + s.param}, nil
	}
	if omitted, err := s.tangentOmits(r); err != nil {
		return nil, err
	} else if omitted {
		return nil, nil
	}
	reciprocal := "1/(" + r + ")"
	if q, ok := new(big.Rat).SetString(strings.ReplaceAll(r, " ", "")); ok && q.Sign() != 0 {
		reciprocal = new(big.Rat).Inv(q).RatString()
	}
	return []string{inverseCircular("arctan", exactArctan, reciprocal) + " + pi*" + s.param}, nil
}

// solveHalfTangentForm writes sin, cos, tan or cot of an argument in w = tan(argument/2); nil
// for any other function.
func solveHalfTangentForm(name string, w ast.Expr) ast.Expr {
	rat := func(a int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(a, 1)) }
	w2 := ast.NewPower(w, rat(2))
	twoW := ast.NewMul(rat(2), w)
	plus, minus := ast.NewAdd(rat(1), w2), ast.NewSub(rat(1), w2)
	switch name {
	case "sin":
		return ast.NewDiv(twoW, plus)
	case "cos":
		return ast.NewDiv(minus, plus)
	case "tan":
		return ast.NewDiv(twoW, minus)
	case "cot":
		return ast.NewDiv(minus, twoW)
	}
	return nil
}

// solveCotangentAsTangent rewrites cot(u) as 1/tan(u) when the kernels are tan and cot of one
// argument u, both present.
func solveCotangentAsTangent(f ast.Expr, kernels map[int]ast.Expr, ks []int) (ast.Expr, bool) {
	argText, names := "", map[string]bool{}
	for _, gi := range ks {
		call, ok := kernels[gi].(*ast.CallExpr)
		if !ok || len(call.Args) != 1 {
			return nil, false
		}
		if text := ast.Format(call.Args[0]); argText == "" {
			argText = text
		} else if text != argText {
			return nil, false
		}
		names[call.Callee.Name] = true
	}
	if !names["tan"] || !names["cot"] {
		return nil, false
	}
	one := ast.NewNumberLiteral(big.NewRat(1, 1))
	return mapExprAST(f, func(n ast.Expr) ast.Expr {
		if call, ok := n.(*ast.CallExpr); ok && call.Callee.Name == "cot" && len(call.Args) == 1 && ast.Format(call.Args[0]) == argText {
			return ast.NewDiv(one, ast.NewCall("tan", call.Args[0]))
		}
		return n
	}), true
}
