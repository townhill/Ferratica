package polynomial

import (
	"fmt"
	"math/big"
	"sort"
)

// The candidate (u, v) enumeration of Singer-Saunders-Caviness section 7, pp. 982-984.
//
// Source images: EXTENSION_OF_LIOUVILLE'S THEOREM/..._Page_18.png and _Page_19.png = journal
// pp. 983-984.
//
// Theorem 4.1 says that if gamma has an antiderivative in an erf-elementary extension then
//
//	(7.1)  gamma = w_0' + sum c_i w_i'/w_i + sum_{i in I} d_i u_i' v_i,  v_i' = (-u_i^2)' v_i.
//
// Section 7 makes the set of possible u_i' v_i FINITE and computable. For v of rank s the
// Rothstein-Caviness structure theorem gives
//
//	(7.2)  v = d * prod_{1<=j<=m_i, 1<=i<=s} theta_ij^{-n_ij},   n_ij in Z, d in C
//	(7.3)  u = ( sum_{1<=j<=m_i, 1<=i<=s} n_ij u_ij + c )^{1/2},  c in C
//
// and splits the exponents into two groups, bounded by different arguments:
//
//   - TOP RANK: |n_sj| <= o_sj(gamma), the partial fraction orders of ssc_partial_fraction_order.go.
//   - LOWER RANKS: NOT bounded by o_ij(gamma) -- Example 7.1 is the paper's counterexample.
//     Instead, writing P = sum_j n_sj u_sj in E_{s-1} and alpha = sum_{i<s} n_ij u_ij + c in
//     E_{s-2}, Proposition 6.2 with K = E_{s-2} returns every alpha making P + alpha a square,
//     and each such alpha decomposes into the lower exponents in AT MOST ONE way.
//
// WHY MINIMAL RANK IS A PRECONDITION AND NOT AN OPTIMIZATION. Proposition 6.2 requires P not in
// K = E_{s-2}. For a minimal-rank tower, criterion (5.1) says exactly that sum_j n_sj u_sj lies
// in E_{s-2} only when every n_sj is zero, so every nonzero exponent vector gives a legitimate
// P. Without minimal rank that guarantee is gone and the search is unsound. The paper says this
// in as many words on p. 983: "This is precisely where the notion of minimal rank is crucial."
//
// d is left at 1: v'/v = -sum n_ij u_ij' does not depend on it, so the constant is absorbed into
// the d_i of (7.1) later.

// ErfCandidate is one (u, v) pair admissible in (7.1).
type ErfCandidate struct {
	// U is u, an element of the field with U^2 in the field.
	U *RationalFunc
	// USquared is u^2 = sum n_ij u_ij + c.
	USquared *RationalFunc
	// V is v = prod theta_ij^{-n_ij}, which satisfies V' = (-U^2)' V.
	V *RationalFunc
	// UPrimeV is u' v, the product that appears in (7.1). Theorem 4.1 puts it in the field.
	UPrimeV *RationalFunc
	// TopRank is s, the rank of v.
	TopRank int
	// Exponents are the n_ij, keyed by generator variable name. Absent means zero.
	Exponents map[string]int
	// Constant is the c of (7.3).
	Constant *RationalFunc
}

func (c *ErfCandidate) String() string {
	if c == nil {
		return "<nil candidate>"
	}
	names := make([]string, 0, len(c.Exponents))
	for k := range c.Exponents {
		names = append(names, k)
	}
	sort.Strings(names)
	exps := ""
	for _, n := range names {
		exps += fmt.Sprintf(" %s^%d", n, c.Exponents[n])
	}
	return fmt.Sprintf("u = %s, v = %s (rank %d, n:%s, c = %s)",
		c.U.String(), c.V.String(), c.TopRank, exps, c.Constant.String())
}

// ErfCandidateSet is the result of the section 7 enumeration.
type ErfCandidateSet struct {
	// Candidates are the admissible (u, v) pairs.
	Candidates []ErfCandidate

	// Incomplete records exponent vectors the search could not decide, each carrying the reason
	// (a missing algebraic constant, or the rational sub-case of Proposition 6.2).
	//
	// A NON-EMPTY Incomplete MEANS THE SET IS NOT PROVEN EXHAUSTIVE. A caller may still use the
	// candidates it found to produce an antiderivative, but must NOT conclude that gamma has no
	// erf-elementary antiderivative.
	Incomplete []error
}

// Exhaustive reports whether every exponent vector was decided, so that an empty candidate list
// is a genuine negative rather than a gap.
func (s *ErfCandidateSet) Exhaustive() bool {
	return s != nil && len(s.Incomplete) == 0
}

// maxErfCandidateVectors guards the enumeration, whose size is prod_j (2 o_sj(gamma) + 1) at each
// rank. The bound is the paper's own and is finite, so this is not a mathematical cap: exceeding
// it returns an error that marks the search INCOMPLETE rather than silently truncating, which
// would turn a gap into a false negative.
const maxErfCandidateVectors = 200000

// EnumerateErfCandidates carries out section 7 steps 1 to 3 for gamma over a purely exponential
// tower of minimal rank, returning every admissible (u, v).
//
// The tower MUST be of minimal rank over C(x); see the file header for why. It is checked.
func EnumerateErfCandidates(tower *PurelyExponentialTower, gamma *RationalFunc) (*ErfCandidateSet, error) {
	if tower == nil {
		return nil, fmt.Errorf("EnumerateErfCandidates: nil tower")
	}
	if gamma == nil {
		return nil, fmt.Errorf("EnumerateErfCandidates: nil integrand")
	}
	if tower.Field == nil || tower.Field.DerivOp == nil {
		return nil, fmt.Errorf("EnumerateErfCandidates: tower has no derivation")
	}
	minimal, err := tower.IsMinimalRank()
	if err != nil {
		return nil, err
	}
	if !minimal {
		v, _ := tower.CheckMinimalRank()
		return nil, fmt.Errorf(
			"EnumerateErfCandidates: the tower is not of minimal rank over C(x) (%s); "+
				"Proposition 6.2's hypothesis P not in E_{s-2} is not guaranteed without it", v.String())
	}

	out := &ErfCandidateSet{}
	seen := make(map[string]bool)

	for s := 1; s <= tower.NumLevels(); s++ {
		bounds, gens, err := tower.TopRankExponentBounds(gamma, s)
		if err != nil {
			return nil, err
		}

		total := 1
		for _, b := range bounds {
			total *= 2*b + 1
			if total > maxErfCandidateVectors {
				break
			}
		}
		if total > maxErfCandidateVectors {
			out.Incomplete = append(out.Incomplete, fmt.Errorf(
				"rank %d: the exponent box prod (2*o_sj+1) exceeds %d vectors (bounds %v); "+
					"the search was not carried out at this rank",
				s, maxErfCandidateVectors, bounds))
			continue
		}

		// Search variables for Proposition 6.2: the generators one level down, or the base
		// variable itself at rank 1, where E_0 = C(x) sits over the constants.
		var searchVars []string
		if s == 1 {
			searchVars = []string{tower.BaseVar}
		} else {
			for _, g := range tower.Levels[s-2] {
				searchVars = append(searchVars, g.Var)
			}
		}

		for _, n := range enumerateExponentBox(bounds) {
			if allZeroInts(n) {
				// v would be a constant and u' v would vanish; nothing to contribute.
				continue
			}
			cand, incomplete, err := tower.candidateForTopExponents(gamma, s, gens, n, searchVars)
			if err != nil {
				return nil, err
			}
			if incomplete != nil {
				out.Incomplete = append(out.Incomplete, incomplete)
				continue
			}
			if cand == nil {
				continue
			}
			key := cand.U.String() + "|" + cand.V.String()
			if seen[key] {
				continue
			}
			seen[key] = true
			out.Candidates = append(out.Candidates, *cand)
		}
	}

	sort.Slice(out.Candidates, func(i, j int) bool {
		if out.Candidates[i].TopRank != out.Candidates[j].TopRank {
			return out.Candidates[i].TopRank < out.Candidates[j].TopRank
		}
		return out.Candidates[i].U.String() < out.Candidates[j].U.String()
	})
	return out, nil
}

// candidateForTopExponents runs steps 2 and 3 for one top-rank exponent vector. It returns
// (nil, nil, nil) when that vector simply yields no candidate, and a non-nil second result when
// the vector could not be decided.
func (t *PurelyExponentialTower) candidateForTopExponents(
	gamma *RationalFunc, s int, gens []*Extension, n []int, searchVars []string,
) (*ErfCandidate, error, error) {
	// P = sum_j n_sj u_sj, an element of E_{s-1}.
	P := rationalZero
	for j, g := range gens {
		if n[j] == 0 {
			continue
		}
		P = P.Add(g.Operand.Mul(NewRationalConst(big.NewRat(int64(n[j]), 1))))
	}
	P = P.Simplify()

	// Minimal rank guarantees P is not in E_{s-2} for a nonzero exponent vector. Assert it: if
	// it ever failed, Proposition 6.2's hypothesis would be violated and the answer unsound.
	//
	// At rank 1 the subfield below is E_{-1} = C, the CONSTANTS, not E_0 = C(x). InSubfield
	// clamps a negative index to membership in C(x) and would wrongly report every element of
	// C(x) as lying in E_{-1}, so rank 1 tests "P is a constant" directly instead.
	if s == 1 {
		if t.Field.DerivOp.DerivRationalFunc(P).Simplify().IsZero() {
			return nil, nil, fmt.Errorf(
				"candidateForTopExponents: internal: P = %s is a constant for a nonzero exponent "+
					"vector %v, contradicting minimal rank", P.String(), n)
		}
	} else if t.InSubfield(P, s-2) {
		return nil, nil, fmt.Errorf(
			"candidateForTopExponents: internal: P = %s lies in E_%d for a nonzero exponent vector %v, "+
				"contradicting minimal rank", P.String(), s-2, n)
	}

	shifts, err := SquareShifts(P, searchVars)
	if err != nil {
		// Undecided, not negative.
		return nil, fmt.Errorf("rank %d, top exponents %v: %w", s, n, err), nil
	}

	for _, shift := range shifts {
		// alpha must decompose as sum_{i<s} n_ij u_ij + c with integer n_ij.
		lower, c, ok, err := t.decomposeAlpha(shift.Alpha, s)
		if err != nil {
			return nil, nil, err
		}
		if !ok {
			continue
		}

		exps := make(map[string]int, len(gens)+len(lower))
		for j, g := range gens {
			if n[j] != 0 {
				exps[g.Var] = n[j]
			}
		}
		for name, e := range lower {
			if e != 0 {
				exps[name] = e
			}
		}

		// v = prod theta_ij^{-n_ij}.
		v := NewRationalOne()
		for name, e := range exps {
			gen := NewRationalFunc(NewPolyVar(name), polyOne).Simplify()
			for k := 0; k < e; k++ {
				v = v.Div(gen)
			}
			for k := 0; k > e; k-- {
				v = v.Mul(gen)
			}
		}
		v = v.Simplify()

		u := shift.Root
		uSq := u.Mul(u).Simplify()
		D := t.Field.DerivOp

		// Verify the two defining identities rather than trusting the construction.
		// (a) u^2 = sum n_ij u_ij + c.
		want := c
		for name, e := range exps {
			operand := t.operandOf(name)
			if operand == nil {
				return nil, nil, fmt.Errorf("candidateForTopExponents: no generator named %q", name)
			}
			want = want.Add(operand.Mul(NewRationalConst(big.NewRat(int64(e), 1))))
		}
		if !uSq.Sub(want.Simplify()).Simplify().IsZero() {
			return nil, nil, fmt.Errorf(
				"candidateForTopExponents: internal: u^2 = %s but sum n_ij u_ij + c = %s",
				uSq.String(), want.Simplify().String())
		}
		// (b) v' = (-u^2)' v.
		lhs := D.DerivRationalFunc(v).Simplify()
		rhs := D.DerivRationalFunc(rationalZero.Sub(uSq).Simplify()).Mul(v).Simplify()
		if !lhs.Sub(rhs).Simplify().IsZero() {
			return nil, nil, fmt.Errorf(
				"candidateForTopExponents: internal: v' = %s but (-u^2)' v = %s",
				lhs.String(), rhs.String())
		}

		return &ErfCandidate{
			U:         u,
			USquared:  uSq,
			V:         v,
			UPrimeV:   D.DerivRationalFunc(u).Mul(v).Simplify(),
			TopRank:   s,
			Exponents: exps,
			Constant:  c,
		}, nil, nil
	}
	return nil, nil, nil
}

// operandOf returns the operand u of the generator named name.
func (t *PurelyExponentialTower) operandOf(name string) *RationalFunc {
	for _, group := range t.Levels {
		for _, ext := range group {
			if ext.Var == name {
				return ext.Operand
			}
		}
	}
	return nil
}

// decomposeAlpha writes alpha as sum_{i<s} n_ij u_ij + c with integer n_ij and c a constant,
// which p. 983 shows is possible in at most one way.
//
// The decomposition is found by differentiating: alpha - sum n_ij u_ij = c is a constant exactly
// when D(alpha) = sum n_ij D(u_ij), a linear condition with CONSTANT coefficients among fixed
// field elements, which solveConstantLinearCombinationRFQ answers exactly. The coefficients must
// then turn out to be integers, per (7.2).
func (t *PurelyExponentialTower) decomposeAlpha(alpha *RationalFunc, s int) (map[string]int, *RationalFunc, bool, error) {
	if alpha == nil {
		return nil, nil, false, fmt.Errorf("decomposeAlpha: nil alpha")
	}
	D := t.Field.DerivOp

	var lowerGens []*Extension
	for i := 0; i < s-1 && i < len(t.Levels); i++ {
		lowerGens = append(lowerGens, t.Levels[i]...)
	}

	if len(lowerGens) == 0 {
		// Rank 1: alpha must itself be a constant.
		if !D.DerivRationalFunc(alpha).Simplify().IsZero() {
			return nil, nil, false, nil
		}
		return map[string]int{}, alpha.Simplify(), true, nil
	}

	basis := make([]*RationalFunc, len(lowerGens))
	for i, g := range lowerGens {
		basis[i] = D.DerivRationalFunc(g.Operand).Simplify()
	}
	target := D.DerivRationalFunc(alpha).Simplify()

	coeffs, ok, err := solveConstantLinearCombinationRFQ(target, basis)
	if err != nil || !ok {
		return nil, nil, false, nil
	}

	exps := make(map[string]int, len(lowerGens))
	remainder := alpha
	for i, g := range lowerGens {
		if coeffs[i] == nil || coeffs[i].IsZero() {
			continue
		}
		r, ok := rationalFuncAsRat(coeffs[i])
		if !ok || r == nil || !r.IsInt() {
			// (7.2) requires integer exponents; E is purely transcendental over C, so a
			// non-integer here means this alpha does not come from a candidate v.
			return nil, nil, false, nil
		}
		e := int(r.Num().Int64())
		exps[g.Var] = e
		remainder = remainder.Sub(g.Operand.Mul(NewRationalConst(new(big.Rat).SetInt(r.Num()))))
	}
	remainder = remainder.Simplify()

	if !D.DerivRationalFunc(remainder).Simplify().IsZero() {
		return nil, nil, false, nil
	}
	return exps, remainder, true, nil
}

// enumerateExponentBox lists every integer vector n with |n_j| <= bounds[j].
func enumerateExponentBox(bounds []int) [][]int {
	if len(bounds) == 0 {
		return nil
	}
	out := [][]int{{}}
	for _, b := range bounds {
		var next [][]int
		for _, prefix := range out {
			for v := -b; v <= b; v++ {
				cp := make([]int, len(prefix)+1)
				copy(cp, prefix)
				cp[len(prefix)] = v
				next = append(next, cp)
			}
		}
		out = next
	}
	return out
}

func allZeroInts(n []int) bool {
	for _, v := range n {
		if v != 0 {
			return false
		}
	}
	return true
}
