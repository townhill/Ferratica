package polynomial

import (
	"math/big"
	"sort"

	"ferratica/ast"
)

// Exponential families that are dependent through SEVERAL terms (Ferratica-fhiar).
//
// SOURCE. Bronstein Corollary 9.3.1(ii), eq. (9.9), printed p.284, and the algorithm on p.285
// (Bronstein/Images/Chapter 9/page_300.png, page_301.png): for t = exp(b) over K, if
//
//	Σ_{i∈L} r_i Dt_i + Σ_{i∈E} r_i Dt_i/t_i = Db
//
// has a solution r_i in Q then t^e = c·u for a nonzero integer e, a constant c and u in K*, so t
// is algebraic over K and is not a new monomial; otherwise t is a monomial (Theorem 5.1.2,
// p.130). For exponentials exp(A_1), ..., exp(A_m) with A_i in C(x) only the E part can occur:
// Σ r_i A_i' = (log a)' is impossible for a nonzero r unless both sides vanish, since the
// derivative of a rational function has no residues and a logarithmic derivative's are integers.
//
// rewriteExpToPrimitiveGenerator groups exponents whose derivatives are PAIRWISE proportional
// (one-dimensional families). A dependency through several families, such as
// (x + x^2)/2 = x/2 + x^2/2, is a solution of (9.9) with two nonzero r_i; with fractional r_i
// tryRewriteExpWithStructure cannot rewrite it (it needs integer r_i) and
// ConstructElementaryExtension rejects the extension, so the tower could not be built at all.
//
// THE CONSTRUCTION. Let δ_1, ..., δ_k be a Q-basis of the span of the family derivatives and
// write every exponent's derivative as a vector v_i in Q^k. The v_i span a lattice Λ of rank k;
// for any Z-basis w_1, ..., w_k of Λ put η_j' = Σ_l w_jl δ_l. Then every A_i' = Σ_j n_ij η_j'
// with n_ij in Z, so
//
//	exp(A_i) = exp(d_i) · Π_j exp(η_j)^(n_ij),   d_i = A_i - Σ_j n_ij η_j  constant,
//
// and the η_j' are Q-linearly independent, so (9.9) has no solution for any exp(η_j) over the
// others: each is a monomial (Theorem 5.1.2). The d_i are certified constant exactly, and every
// adjunction is still checked by ConstructElementaryExtension, so this pass only chooses the
// presentation. The identity exp(a + b) = exp(a)·exp(b) holds for all complex a, b, so the rewrite
// is exact on every branch.

// expLatticeMaxFamilies bounds the number of families examined for a multi-term dependency. It is
// a cost guard, not a mathematical limit (CLAUDE.md §7): above it the families are left to the
// one-dimensional pass, and a remaining dependency is the typed DependentExtensionError decline
// it was before this pass existed. Integrands with more than eight distinct exponential families
// are rare; each extra family costs one exact linear solve over the current basis.
const expLatticeMaxFamilies = 8

// mergeDependentExpFamilies rewrites every group of one-dimensional families that is Q-linearly
// dependent through several families over a common lattice basis. It returns the rewrites of the
// merged members and the families it left alone.
func (fb *FieldBuilder) mergeDependentExpFamilies(families [][]*expGeneratorMember, scratch *FieldBuilder) (map[string]expGeneratorRewrite, [][]*expGeneratorMember) {
	rewrites := map[string]expGeneratorRewrite{}
	// Two families cannot be dependent through several terms: δ_2 = c·δ_1 would have put them in
	// one family. Only three or more can.
	if len(families) < 3 || len(families) > expLatticeMaxFamilies || scratch == nil || scratch.Field == nil {
		return rewrites, families
	}

	// A greedy Q-basis of the family derivatives δ_f (each family's first member has ratio 1).
	var basis []int
	coords := make([][]*big.Rat, len(families))
	anyDependent := false
	for f, fam := range families {
		delta := fam[0].deriv
		if len(basis) > 0 {
			if c, ok := expLatticeCoordinates(delta, families, basis, scratch); ok {
				coords[f] = c
				anyDependent = true
				continue
			}
		}
		basis = append(basis, f)
		unit := make([]*big.Rat, len(basis))
		for i := range unit {
			unit[i] = new(big.Rat)
		}
		unit[len(basis)-1] = big.NewRat(1, 1)
		coords[f] = unit
	}
	if !anyDependent {
		return rewrites, families
	}

	// Components: a dependent family is joined to every basis family it uses.
	parent := make([]int, len(families))
	for i := range parent {
		parent[i] = i
	}
	find := func(i int) int {
		for parent[i] != i {
			parent[i] = parent[parent[i]]
			i = parent[i]
		}
		return i
	}
	inBasis := make(map[int]bool, len(basis))
	for _, f := range basis {
		inBasis[f] = true
	}
	for f := range families {
		if inBasis[f] {
			continue
		}
		for pos, c := range coords[f] {
			if c.Sign() != 0 {
				parent[find(f)] = find(basis[pos])
			}
		}
	}
	components := map[int][]int{}
	for f := range families {
		root := find(f)
		components[root] = append(components[root], f)
	}

	var rest [][]*expGeneratorMember
	for f := range families {
		comp := components[find(f)]
		if comp[0] != f {
			continue // handle each component once, at its first family
		}
		if len(comp) < 2 {
			rest = append(rest, families[f])
			continue
		}
		compRewrites, ok := latticeRewrites(comp, families, coords, basis, scratch)
		if !ok {
			for _, g := range comp {
				rest = append(rest, families[g])
			}
			continue
		}
		for key, rw := range compRewrites {
			rewrites[key] = rw
		}
	}
	return rewrites, rest
}

// expLatticeCoordinates writes delta as a Q-combination of the basis families' derivatives,
// verified exactly.
func expLatticeCoordinates(delta *RationalFunc, families [][]*expGeneratorMember, basis []int, scratch *FieldBuilder) ([]*big.Rat, bool) {
	derivs := make([]*RationalFunc, len(basis))
	for i, f := range basis {
		derivs[i] = families[f][0].deriv
	}
	coeffs, ok, err := solveConstantLinearCombinationRFQ(delta, derivs)
	if err != nil || !ok {
		return nil, false
	}
	out := make([]*big.Rat, len(basis))
	sum := rationalZero
	for i, c := range coeffs {
		out[i] = new(big.Rat)
		if c == nil || c.IsZero() {
			continue
		}
		q, isRat := rationalFuncAsRat(c)
		if !isRat {
			return nil, false
		}
		out[i] = q
		sum = sum.Add(derivs[i].Mul(NewRationalConst(q)))
	}
	if !IsZeroInField(sum.Sub(delta).Simplify(), scratch.Field) {
		return nil, false
	}
	return out, true
}

// expLatticeMember is a member of a dependent component with its coordinate vector.
type expLatticeMember struct {
	m   *expGeneratorMember
	vec []*big.Rat
}

func (e expLatticeMember) orderAndVec() (int, []*big.Rat) { return e.m.order, e.vec }

// latticeRewrites computes the rewrites of one dependent component (see the file comment).
func latticeRewrites(comp []int, families [][]*expGeneratorMember, coords [][]*big.Rat, basis []int, scratch *FieldBuilder) (map[string]expGeneratorRewrite, bool) {
	// The component's basis positions, in basis order.
	inComp := make(map[int]bool, len(comp))
	for _, f := range comp {
		inComp[f] = true
	}
	var positions []int
	for pos, f := range basis {
		if inComp[f] {
			positions = append(positions, pos)
		}
	}
	k := len(positions)
	if k == 0 {
		return nil, false
	}
	var members []expLatticeMember
	for _, f := range comp {
		for _, m := range families[f] {
			vec := make([]*big.Rat, k)
			for j, pos := range positions {
				c := new(big.Rat)
				if pos < len(coords[f]) {
					c.Set(coords[f][pos])
				}
				vec[j] = c.Mul(c, m.ratio)
			}
			members = append(members, expLatticeMember{m: m, vec: vec})
		}
	}

	// When the builder, adjoining the exponentials in build order, can write every dependent one as
	// an INTEGER combination of those adjoined before it (tryRewriteExpWithStructure), it already
	// presents the component: leave it alone so its presentation and cost are unchanged. Only a
	// fractional coordinate, which ConstructElementaryExtension would reject, needs the lattice.
	if !expComponentNeedsLattice(members) {
		return nil, false
	}

	// A Z-basis of the lattice: the members themselves when k of them already form one (so the
	// generators are exponentials of the integrand), else the Hermite normal form.
	vecs := make([][]*big.Rat, len(members))
	for i, vm := range members {
		vecs[i] = vm.vec
	}
	hnf, ok := rationalLatticeBasis(vecs, k)
	if !ok {
		return nil, false
	}
	latticeDet := new(big.Rat).Abs(ratDeterminant(hnf))
	gens := hnf
	genMembers := make([]*expGeneratorMember, k)
	// k members form a Z-basis exactly when their determinant has the lattice's absolute value.
	// The first such k-subset in build order is used; the search is capped, and past the cap the
	// Hermite normal form is used (a presentation choice only).
	const maxSubsets = 256
	tried := 0
	var search func(start int, chosen []int) bool
	search = func(start int, chosen []int) bool {
		if len(chosen) == k {
			tried++
			rows := make([][]*big.Rat, k)
			for j, i := range chosen {
				rows[j] = members[i].vec
			}
			if new(big.Rat).Abs(ratDeterminant(rows)).Cmp(latticeDet) != 0 {
				return false
			}
			gens = rows
			for j, i := range chosen {
				genMembers[j] = members[i].m
			}
			return true
		}
		for i := start; i < len(members) && tried < maxSubsets; i++ {
			if search(i+1, append(chosen, i)) {
				return true
			}
		}
		return false
	}
	search(0, nil)

	// The generators η_j as ASTs and as elements of C(x).
	reps := make([]*expGeneratorMember, k)
	for j, pos := range positions {
		reps[j] = families[basis[pos]][0]
	}
	etaAST := make([]ast.Expr, k)
	etaRF := make([]*RationalFunc, k)
	for j, w := range gens {
		if genMembers[j] != nil {
			etaAST[j], etaRF[j] = genMembers[j].arg, genMembers[j].rf
			continue
		}
		var e ast.Expr
		rf := rationalZero
		for l, c := range w {
			if c.Sign() == 0 {
				continue
			}
			var term ast.Expr = reps[l].arg
			if c.Cmp(big.NewRat(1, 1)) != 0 {
				term = ast.NewMul(ast.NewNumberLiteral(c), reps[l].arg)
			}
			if e == nil {
				e = term
			} else {
				e = ast.NewAdd(e, term)
			}
			rf = rf.Add(reps[l].rf.Mul(NewRationalConst(c)))
		}
		if e == nil {
			return nil, false
		}
		rf = rf.Simplify()
		if cleanAST, cleanRF, isPoly := rationalPolyWithoutConstantTerm(rf, scratch.baseVar); isPoly {
			e, rf = cleanAST, cleanRF
			// Orient the generator so its leading coefficient is positive; -w is a basis vector too.
			if lc, isRat := rationalFuncAsRat(NewRationalFunc(rf.Num.Head.Coeff, polyOne)); isRat {
				if den, denRat := rationalFuncAsRat(NewRationalFunc(rf.Den, polyOne)); denRat && lc.Sign()*den.Sign() < 0 {
					negRF := rf.Neg().Simplify()
					if negAST, cleanNeg, ok := rationalPolyWithoutConstantTerm(negRF, scratch.baseVar); ok {
						e, rf = negAST, cleanNeg
						neg := make([]*big.Rat, len(w))
						for l, c := range w {
							neg[l] = new(big.Rat).Neg(c)
						}
						gens[j] = neg
					}
				}
			}
		}
		etaAST[j], etaRF[j] = e, rf
	}

	out := make(map[string]expGeneratorRewrite, len(members))
	for _, vm := range members {
		n, ok := ratCoordinates(gens, vm.vec)
		if !ok {
			return nil, false
		}
		d := vm.m.rf
		powers := make([]expGeneratorPower, 0, k)
		var sub ast.Expr
		for j, nj := range n {
			if !nj.IsInt() {
				return nil, false
			}
			if nj.Sign() == 0 {
				continue
			}
			d = d.Sub(etaRF[j].Mul(NewRationalConst(nj)))
			powers = append(powers, expGeneratorPower{eta: etaAST[j], n: nj})
			term := ast.NewMul(ast.NewNumberLiteral(nj), etaAST[j])
			if sub == nil {
				sub = term
			} else {
				sub = ast.NewAdd(sub, term)
			}
		}
		d = d.Simplify()
		// d_i = A_i - Σ n_ij η_j must be a constant (Theorem 9.3.1); certify it exactly.
		if !IsConstantInField(d, scratch.Field) {
			return nil, false
		}
		rw := expGeneratorRewrite{powers: powers}
		if !IsZeroInField(d, scratch.Field) {
			if dq, isRat := rationalFuncAsRat(d); isRat {
				rw.constant = ast.NewNumberLiteral(dq)
			} else if sub != nil {
				rw.constant = ast.NewSub(vm.m.arg, sub)
			} else {
				rw.constant = vm.m.arg
			}
		}
		out[vm.m.key] = rw
	}
	return out, true
}

// expComponentNeedsLattice replays the builder's order: a member outside the span of those adjoined
// before it is adjoined; one inside must have integer coordinates over them.
func expComponentNeedsLattice[T interface{ orderAndVec() (int, []*big.Rat) }](members []T) bool {
	idx := make([]int, len(members))
	for i := range idx {
		idx[i] = i
	}
	sort.Slice(idx, func(a, b int) bool {
		oa, _ := members[idx[a]].orderAndVec()
		ob, _ := members[idx[b]].orderAndVec()
		return oa < ob
	})
	var adjoined [][]*big.Rat
	for _, i := range idx {
		_, v := members[i].orderAndVec()
		if trial := append(append([][]*big.Rat{}, adjoined...), v); ratRank(trial) == len(trial) {
			adjoined = trial
			continue
		}
		n, ok := ratCoordinates(adjoined, v)
		if !ok {
			return true
		}
		for _, c := range n {
			if !c.IsInt() {
				return true
			}
		}
	}
	return false
}

// rationalLatticeBasis returns a Z-basis of the lattice spanned by vecs (rank k), in Hermite
// normal form: the vectors are scaled to integers by the lcm L of their denominators, reduced by
// integer row operations (each column's entries are combined Euclid-style into one pivot), and
// scaled back by 1/L.
func rationalLatticeBasis(vecs [][]*big.Rat, k int) ([][]*big.Rat, bool) {
	L := big.NewInt(1)
	for _, v := range vecs {
		for _, c := range v {
			d := c.Denom()
			g := new(big.Int).GCD(nil, nil, L, d)
			L.Mul(L, new(big.Int).Quo(d, g))
		}
	}
	rows := make([][]*big.Int, 0, len(vecs))
	for _, v := range vecs {
		row := make([]*big.Int, k)
		for j, c := range v {
			x := new(big.Rat).Mul(c, new(big.Rat).SetInt(L))
			if !x.IsInt() {
				return nil, false
			}
			row[j] = new(big.Int).Set(x.Num())
		}
		rows = append(rows, row)
	}
	r := 0
	for col := 0; col < k && r < len(rows); col++ {
		for {
			pivot := -1
			for i := r; i < len(rows); i++ {
				if rows[i][col].Sign() == 0 {
					continue
				}
				if pivot < 0 || new(big.Int).Abs(rows[i][col]).Cmp(new(big.Int).Abs(rows[pivot][col])) < 0 {
					pivot = i
				}
			}
			if pivot < 0 {
				break
			}
			rows[r], rows[pivot] = rows[pivot], rows[r]
			done := true
			for i := r + 1; i < len(rows); i++ {
				if rows[i][col].Sign() == 0 {
					continue
				}
				q := new(big.Int).Quo(rows[i][col], rows[r][col])
				for j := range rows[i] {
					rows[i][j].Sub(rows[i][j], new(big.Int).Mul(q, rows[r][j]))
				}
				if rows[i][col].Sign() != 0 {
					done = false
				}
			}
			if done {
				if rows[r][col].Sign() < 0 {
					for j := range rows[r] {
						rows[r][j].Neg(rows[r][j])
					}
				}
				r++
				break
			}
		}
	}
	if r != k {
		return nil, false
	}
	out := make([][]*big.Rat, k)
	Lr := new(big.Rat).SetInt(L)
	for i := 0; i < k; i++ {
		out[i] = make([]*big.Rat, k)
		for j := 0; j < k; j++ {
			out[i][j] = new(big.Rat).Quo(new(big.Rat).SetInt(rows[i][j]), Lr)
		}
	}
	return out, true
}

// ratCoordinates solves Σ_j n_j·basis_j = v exactly; ok is false when v is not in the span.
func ratCoordinates(basis [][]*big.Rat, v []*big.Rat) ([]*big.Rat, bool) {
	k := len(basis)
	if k == 0 {
		return nil, false
	}
	// Augmented matrix of the transposed system: rows are components, columns the unknowns n_j.
	m := make([][]*big.Rat, len(v))
	for i := range v {
		m[i] = make([]*big.Rat, k+1)
		for j := 0; j < k; j++ {
			m[i][j] = new(big.Rat).Set(basis[j][i])
		}
		m[i][k] = new(big.Rat).Set(v[i])
	}
	row := 0
	pivots := make([]int, 0, k)
	for col := 0; col < k && row < len(m); col++ {
		p := -1
		for i := row; i < len(m); i++ {
			if m[i][col].Sign() != 0 {
				p = i
				break
			}
		}
		if p < 0 {
			continue
		}
		m[row], m[p] = m[p], m[row]
		inv := new(big.Rat).Inv(m[row][col])
		for j := col; j <= k; j++ {
			m[row][j].Mul(m[row][j], inv)
		}
		for i := range m {
			if i == row || m[i][col].Sign() == 0 {
				continue
			}
			f := new(big.Rat).Set(m[i][col])
			for j := col; j <= k; j++ {
				m[i][j].Sub(m[i][j], new(big.Rat).Mul(f, m[row][j]))
			}
		}
		pivots = append(pivots, col)
		row++
	}
	for i := row; i < len(m); i++ {
		if m[i][k].Sign() != 0 {
			return nil, false
		}
	}
	if len(pivots) != k {
		return nil, false
	}
	n := make([]*big.Rat, k)
	for i, col := range pivots {
		n[col] = new(big.Rat).Set(m[i][k])
	}
	return n, true
}

// ratRank is the rank of a list of rational vectors.
func ratRank(vecs [][]*big.Rat) int {
	if len(vecs) == 0 {
		return 0
	}
	m := make([][]*big.Rat, len(vecs))
	for i, v := range vecs {
		m[i] = make([]*big.Rat, len(v))
		for j, c := range v {
			m[i][j] = new(big.Rat).Set(c)
		}
	}
	rank := 0
	for col := 0; col < len(m[0]) && rank < len(m); col++ {
		p := -1
		for i := rank; i < len(m); i++ {
			if m[i][col].Sign() != 0 {
				p = i
				break
			}
		}
		if p < 0 {
			continue
		}
		m[rank], m[p] = m[p], m[rank]
		for i := rank + 1; i < len(m); i++ {
			if m[i][col].Sign() == 0 {
				continue
			}
			f := new(big.Rat).Quo(m[i][col], m[rank][col])
			for j := col; j < len(m[i]); j++ {
				m[i][j].Sub(m[i][j], new(big.Rat).Mul(f, m[rank][j]))
			}
		}
		rank++
	}
	return rank
}

// ratDeterminant is the determinant of a square rational matrix.
func ratDeterminant(rows [][]*big.Rat) *big.Rat {
	n := len(rows)
	m := make([][]*big.Rat, n)
	for i := range rows {
		m[i] = make([]*big.Rat, n)
		for j := range rows[i] {
			m[i][j] = new(big.Rat).Set(rows[i][j])
		}
	}
	det := big.NewRat(1, 1)
	for col := 0; col < n; col++ {
		p := -1
		for i := col; i < n; i++ {
			if m[i][col].Sign() != 0 {
				p = i
				break
			}
		}
		if p < 0 {
			return new(big.Rat)
		}
		if p != col {
			m[col], m[p] = m[p], m[col]
			det.Neg(det)
		}
		det.Mul(det, m[col][col])
		for i := col + 1; i < n; i++ {
			if m[i][col].Sign() == 0 {
				continue
			}
			f := new(big.Rat).Quo(m[i][col], m[col][col])
			for j := col; j < n; j++ {
				m[i][j].Sub(m[i][j], new(big.Rat).Mul(f, m[col][j]))
			}
		}
	}
	return det
}
