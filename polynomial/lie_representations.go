package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

// Classical Lie algebra representation constructors.
//
// Sources: Fulton-Harris, "Representation Theory: A First Course", Lectures 15-20, and Hall
// Chapter 7 (CAS New Math Sources/Lie theory/). Dimensions are always computed from the Weyl
// dimension formula on the constructed highest weight, using the root-system machinery already
// in this package; the closed forms quoted in the comments are used only as INDEPENDENT checks
// in the tests, never as the implementation.

// lieRepSummary is one irreducible constituent of a construction.
type lieRepSummary struct {
	labels []*big.Rat // highest weight in the fundamental-weight basis
	dim    *big.Rat
	note   string
}

func lieRepOf(rs *lieRootSystem, labels []*big.Rat, note string) lieRepSummary {
	return lieRepSummary{labels: labels, dim: lieWeylDimension(rs, labels), note: note}
}

func (r lieRepSummary) String() string {
	out := fmt.Sprintf("V%s dim %s", formatLieRatVector(r.labels), r.dim.RatString())
	if r.note != "" {
		out += " (" + r.note + ")"
	}
	return out
}

// lieFundamentalWeight returns omega_i (1-indexed) in the fundamental basis.
func lieFundamentalWeight(rank, i int) []*big.Rat {
	out := make([]*big.Rat, rank)
	for j := range out {
		out[j] = new(big.Rat)
	}
	if i >= 1 && i <= rank {
		out[i-1] = big.NewRat(1, 1)
	}
	return out
}

// lieNaturalDimension is the dimension of the defining (standard) module of the classical family:
// A_n is sl(n+1) acting on k^(n+1), B_n is so(2n+1), C_n is sp(2n), D_n is so(2n).
func lieNaturalDimension(family string, rank int) (int, error) {
	switch family {
	case "A":
		return rank + 1, nil
	case "B":
		return 2*rank + 1, nil
	case "C":
		return 2 * rank, nil
	case "D":
		return 2 * rank, nil
	}
	return 0, fmt.Errorf("unsupported family %q", family)
}

// LieStandardRepresentationString describes the defining representation.
func LieStandardRepresentationString(familyRaw, rankRaw string) (string, error) {
	family, rank, err := parseLieFamilyRank(familyRaw, rankRaw)
	if err != nil {
		return "", err
	}
	rs, err := newLieRootSystem(family, rank)
	if err != nil {
		return "", err
	}
	nat, err := lieNaturalDimension(family, rank)
	if err != nil {
		return "", err
	}
	rep := lieRepOf(rs, lieFundamentalWeight(rank, 1), "standard/defining module")
	if rep.dim.Cmp(new(big.Rat).SetInt64(int64(nat))) != 0 {
		return "", fmt.Errorf(
			"lie_standard_representation: Weyl dimension %s disagrees with the defining dimension %d for %s%d",
			rep.dim.RatString(), nat, family, rank)
	}
	return fmt.Sprintf("%s%d: highest weight omega_1; %s", family, rank, rep.String()), nil
}

// LieExteriorPowerString describes Lambda^k of the standard module.
//
// Fulton-Harris Lecture 15: for sl_m the exterior powers of the standard module are exactly the
// fundamental representations, Lambda^k V = V(omega_k). For the orthogonal algebras the same
// holds below the spin range. For the symplectic algebra Lambda^k V is NOT irreducible: the
// symplectic form contracts it, giving Lambda^k V = V(omega_k) + Lambda^(k-2) V, and that
// decomposition is reported rather than glossed over.
func LieExteriorPowerString(familyRaw, rankRaw, kRaw string) (string, error) {
	family, rank, err := parseLieFamilyRank(familyRaw, rankRaw)
	if err != nil {
		return "", err
	}
	rs, err := newLieRootSystem(family, rank)
	if err != nil {
		return "", err
	}
	k, err := lieParsePositiveInt(kRaw)
	if err != nil {
		return "", fmt.Errorf("lie_exterior_power: %w", err)
	}
	nat, err := lieNaturalDimension(family, rank)
	if err != nil {
		return "", err
	}
	if k > nat {
		return fmt.Sprintf("Lambda^%d of the %d-dimensional standard module is zero", k, nat), nil
	}

	switch family {
	case "A":
		if k > rank+1 {
			return "", fmt.Errorf("lie_exterior_power: k must not exceed %d", rank+1)
		}
		if k == rank+1 {
			return fmt.Sprintf("Lambda^%d of the standard module of A%d is the trivial module: dim 1",
				k, rank), nil
		}
		rep := lieRepOf(rs, lieFundamentalWeight(rank, k), "fundamental representation omega_k")
		return fmt.Sprintf("A%d: Lambda^%d(standard) = %s", rank, k, rep.String()), nil

	case "C":
		// Lambda^k V = V(omega_k) + Lambda^(k-2) V (contraction with the symplectic form).
		var parts []string
		total := new(big.Rat)
		for j := k; j >= 0; j -= 2 {
			if j == 0 {
				triv := lieRepOf(rs, lieZeroWeightLabels(rank), "trivial")
				parts = append(parts, triv.String())
				total.Add(total, triv.dim)
				break
			}
			if j > rank {
				// omega_j is undefined beyond the rank; the primitive part vanishes there.
				continue
			}
			rep := lieRepOf(rs, lieFundamentalWeight(rank, j), fmt.Sprintf("primitive part of Lambda^%d", j))
			parts = append(parts, rep.String())
			total.Add(total, rep.dim)
		}
		return fmt.Sprintf(
			"C%d: Lambda^%d(standard) is REDUCIBLE (contraction by the symplectic form): %s; total dim %s",
			rank, k, strings.Join(parts, " + "), total.RatString()), nil

	case "B", "D":
		limit := rank
		if family == "D" {
			limit = rank - 2
		} else {
			limit = rank - 1
		}
		if k > limit {
			return fmt.Sprintf(
				"Lambda^%d for %s%d lies in the spin range, where the exterior powers involve the "+
					"half-spin modules; use lie_spin_representation for those", k, family, rank), nil
		}
		rep := lieRepOf(rs, lieFundamentalWeight(rank, k), "fundamental representation omega_k")
		return fmt.Sprintf("%s%d: Lambda^%d(standard) = %s", family, rank, k, rep.String()), nil
	}
	return "", fmt.Errorf("lie_exterior_power: unsupported family %q", family)
}

func lieZeroWeightLabels(rank int) []*big.Rat {
	out := make([]*big.Rat, rank)
	for i := range out {
		out[i] = new(big.Rat)
	}
	return out
}

// LieSymmetricPowerString describes Sym^k of the standard module.
//
// Fulton-Harris Lecture 16: for sl_m, Sym^k V = V(k*omega_1) is irreducible. For sp_2n it is also
// irreducible, V(k*omega_1) (k = 2 gives the adjoint). For the orthogonal algebras the invariant
// quadratic form contracts it: Sym^k V = V(k*omega_1) + Sym^(k-2) V.
func LieSymmetricPowerString(familyRaw, rankRaw, kRaw string) (string, error) {
	family, rank, err := parseLieFamilyRank(familyRaw, rankRaw)
	if err != nil {
		return "", err
	}
	rs, err := newLieRootSystem(family, rank)
	if err != nil {
		return "", err
	}
	k, err := lieParsePositiveInt(kRaw)
	if err != nil {
		return "", fmt.Errorf("lie_symmetric_power: %w", err)
	}

	top := lieFundamentalWeight(rank, 1)
	top[0] = new(big.Rat).SetInt64(int64(k))

	switch family {
	case "A", "C":
		rep := lieRepOf(rs, top, fmt.Sprintf("irreducible Sym^%d", k))
		return fmt.Sprintf("%s%d: Sym^%d(standard) = %s", family, rank, k, rep.String()), nil
	case "B", "D":
		var parts []string
		total := new(big.Rat)
		for j := k; j >= 0; j -= 2 {
			labels := lieZeroWeightLabels(rank)
			if j > 0 {
				labels[0] = new(big.Rat).SetInt64(int64(j))
			}
			note := "trivial"
			if j > 0 {
				note = fmt.Sprintf("harmonic (traceless) part of Sym^%d", j)
			}
			rep := lieRepOf(rs, labels, note)
			parts = append(parts, rep.String())
			total.Add(total, rep.dim)
		}
		return fmt.Sprintf(
			"%s%d: Sym^%d(standard) is REDUCIBLE (trace contraction by the invariant form): %s; total dim %s",
			family, rank, k, strings.Join(parts, " + "), total.RatString()), nil
	}
	return "", fmt.Errorf("lie_symmetric_power: unsupported family %q", family)
}

// LieDualRepresentationString gives the highest weight of the dual module V(lambda)* = V(-w0 lambda).
//
// Fulton-Harris Lecture 15 / Hall Ch.7: -w0 is the identity except for A_n (which reverses the
// Dynkin labels) and D_n with n odd (which swaps the last two labels). Everything else is
// self-dual.
func LieDualRepresentationString(familyRaw, rankRaw, weightRaw string) (string, error) {
	rs, weight, err := parseHighestWeightInput(familyRaw, rankRaw, weightRaw)
	if err != nil {
		return "", err
	}
	// NOTE rs.Family carries the rank ("A2"), not the bare letter, so the family must be taken
	// from its first character. Passing rs.Family straight in silently matched no case and
	// reported the sl3 standard module as self-dual, which it is not.
	dual := lieDualLabels(lieFamilyLetter(rs.Family), rs.Rank, weight)
	selfDual := true
	for i := range weight {
		if weight[i].Cmp(dual[i]) != 0 {
			selfDual = false
			break
		}
	}
	rep := lieRepOf(rs, dual, "")
	orig := lieWeylDimension(rs, weight)
	if orig.Cmp(rep.dim) != 0 {
		return "", fmt.Errorf(
			"lie_dual_representation: a module and its dual must have equal dimension, got %s and %s",
			orig.RatString(), rep.dim.RatString())
	}
	return fmt.Sprintf("%s: V%s* = %s; self_dual = %t",
		rs.Family, formatLieRatVector(weight), rep.String(), selfDual), nil
}

// lieFamilyLetter extracts the Cartan family letter from a root system's Family field, which is
// formatted with its rank appended (e.g. "A2").
func lieFamilyLetter(f string) string {
	if f == "" {
		return ""
	}
	return strings.ToUpper(f[:1])
}

func lieDualLabels(family string, rank int, weight []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, rank)
	for i := range out {
		out[i] = new(big.Rat).Set(weight[i])
	}
	switch family {
	case "A":
		for i, j := 0, rank-1; i < j; i, j = i+1, j-1 {
			out[i], out[j] = out[j], out[i]
		}
	case "D":
		if rank%2 == 1 && rank >= 2 {
			out[rank-2], out[rank-1] = out[rank-1], out[rank-2]
		}
	}
	return out
}

// LieSpinRepresentationString reports the spin data of the orthogonal families, plus the Clifford
// algebra dimension.
//
// Fulton-Harris Lectures 18-20: so(2n+1) has a single spin module of dimension 2^n with highest
// weight omega_n; so(2n) has two half-spin modules of dimension 2^(n-1) with highest weights
// omega_(n-1) and omega_n. The Clifford algebra of an m-dimensional quadratic space has
// dimension 2^m.
func LieSpinRepresentationString(familyRaw, rankRaw string) (string, error) {
	family, rank, err := parseLieFamilyRank(familyRaw, rankRaw)
	if err != nil {
		return "", err
	}
	rs, err := newLieRootSystem(family, rank)
	if err != nil {
		return "", err
	}
	m, err := lieNaturalDimension(family, rank)
	if err != nil {
		return "", err
	}
	clifford := new(big.Int).Lsh(big.NewInt(1), uint(m))

	switch family {
	case "B":
		rep := lieRepOf(rs, lieFundamentalWeight(rank, rank), "spin module")
		return fmt.Sprintf(
			"B%d = so(%d): spin module %s; Clifford algebra dimension 2^%d = %s",
			rank, m, rep.String(), m, clifford.String()), nil
	case "D":
		half1 := lieRepOf(rs, lieFundamentalWeight(rank, rank-1), "half-spin S+")
		half2 := lieRepOf(rs, lieFundamentalWeight(rank, rank), "half-spin S-")
		return fmt.Sprintf(
			"D%d = so(%d): half-spin modules %s and %s; Clifford algebra dimension 2^%d = %s",
			rank, m, half1.String(), half2.String(), m, clifford.String()), nil
	}
	return "", fmt.Errorf(
		"lie_spin_representation: spin modules are defined for the orthogonal families B and D, not %s", family)
}

// LieSmallRankIsomorphismString reports the exceptional isomorphisms among low-rank classical
// algebras (Fulton-Harris Lecture 19).
func LieSmallRankIsomorphismString(familyRaw, rankRaw string) (string, error) {
	family, rank, err := parseLieFamilyRank(familyRaw, rankRaw)
	if err != nil {
		return "", err
	}
	key := fmt.Sprintf("%s%d", family, rank)
	switch key {
	case "A1":
		return "A1 = sl(2) = sp(2) = so(3): A1 ~ B1 ~ C1 (the same 3-dimensional algebra)", nil
	case "B2", "C2":
		return "B2 = so(5) ~ C2 = sp(4): the exceptional isomorphism exchanging the two ends of the Dynkin diagram", nil
	case "A3", "D3":
		return "A3 = sl(4) ~ D3 = so(6): the standard 4-dimensional module of sl(4) is a half-spin module of so(6)", nil
	case "D2":
		return "D2 = so(4) ~ A1 x A1 = sl(2) x sl(2): so(4) is NOT simple, it is a product of two copies of sl(2)", nil
	}
	return fmt.Sprintf("%s has no exceptional low-rank isomorphism", key), nil
}

// LieTensorProductString decomposes V(lambda) tensor V(mu) into irreducibles.
//
// The decomposition is computed by CHARACTER PEELING, which is exact and family-independent: the
// product character is the pointwise product of the two weight-multiplicity functions, and the
// highest remaining dominant weight must be a constituent, so it is subtracted with its
// multiplicity and the process repeats. Correctness is self-checking, because the dimensions of
// the constituents must sum to dim(lambda)*dim(mu); a mismatch is reported as an error rather
// than returned.
func LieTensorProductString(familyRaw, rankRaw, lambdaRaw, muRaw string) (string, error) {
	rs, lambda, err := parseHighestWeightInput(familyRaw, rankRaw, lambdaRaw)
	if err != nil {
		return "", err
	}
	mu, err := parseRatList(muRaw, "second highest weight")
	if err != nil {
		return "", err
	}
	if len(mu) != rs.Rank {
		return "", fmt.Errorf("second highest weight must have length %d, got %d", rs.Rank, len(mu))
	}
	if !lieWeightIntegral(lambda) || !lieWeightDominant(lambda) ||
		!lieWeightIntegral(mu) || !lieWeightDominant(mu) {
		return "", fmt.Errorf("lie_tensor_product: both highest weights must be dominant integral")
	}

	dimL := lieWeylDimension(rs, lambda)
	dimM := lieWeylDimension(rs, mu)
	want := new(big.Rat).Mul(dimL, dimM)
	if want.Cmp(new(big.Rat).SetInt64(200000)) > 0 {
		return "", fmt.Errorf(
			"lie_tensor_product: the product has dimension %s, beyond the supported bound of 200000",
			want.RatString())
	}

	constituents, err := lieDecomposeTensor(rs, lambda, mu)
	if err != nil {
		return "", err
	}

	total := new(big.Rat)
	parts := make([]string, 0, len(constituents))
	for _, c := range constituents {
		d := lieWeylDimension(rs, c.labels)
		total.Add(total, new(big.Rat).Mul(d, new(big.Rat).SetInt64(int64(c.mult))))
		if c.mult == 1 {
			parts = append(parts, fmt.Sprintf("V%s(dim %s)", formatLieRatVector(c.labels), d.RatString()))
		} else {
			parts = append(parts, fmt.Sprintf("%d*V%s(dim %s)", c.mult, formatLieRatVector(c.labels), d.RatString()))
		}
	}
	if total.Cmp(want) != 0 {
		return "", fmt.Errorf(
			"lie_tensor_product: constituent dimensions sum to %s but the product has dimension %s; "+
				"the decomposition is incomplete", total.RatString(), want.RatString())
	}
	return fmt.Sprintf("%s: V%s (dim %s) tensor V%s (dim %s) = %s; total dim %s",
		rs.Family, formatLieRatVector(lambda), dimL.RatString(),
		formatLieRatVector(mu), dimM.RatString(), strings.Join(parts, " + "), total.RatString()), nil
}

type lieTensorConstituent struct {
	labels []*big.Rat
	mult   int
}

// lieDecomposeTensor peels highest weights off the product character.
func lieDecomposeTensor(rs *lieRootSystem, lambda, mu []*big.Rat) ([]lieTensorConstituent, error) {
	prod, vectors, err := lieProductWeightMultiplicities(rs, lambda, mu)
	if err != nil {
		return nil, err
	}
	var out []lieTensorConstituent
	for {
		top, ok := lieHighestDominantRemaining(rs, prod, vectors)
		if !ok {
			break
		}
		mult := prod[lieWeightKey(top)]
		if mult <= 0 {
			break
		}
		out = append(out, lieTensorConstituent{labels: top, mult: mult})
		// Subtract mult copies of the character of V(top).
		for key, m := range lieCharacterMultiplicities(rs, top) {
			prod[key] -= mult * m
			if prod[key] == 0 {
				delete(prod, key)
			}
		}
		if len(out) > 512 {
			return nil, fmt.Errorf("lie_tensor_product: too many constituents")
		}
	}
	return out, nil
}

// ---------- character machinery for tensor decomposition ----------

func lieWeightKey(w []*big.Rat) string { return formatLieRatVector(w) }

// lieDominantWeightsBelow enumerates the dominant weights mu with lambda - mu a non-negative
// combination of simple roots, which is exactly the set carrying the character of V(lambda).
func lieDominantWeightsBelow(rs *lieRootSystem, lambda []*big.Rat) [][]*big.Rat {
	seen := map[string][]*big.Rat{}
	queue := [][]*big.Rat{lambda}
	seen[lieWeightKey(lambda)] = lambda
	for len(queue) > 0 && len(seen) < 20000 {
		cur := queue[0]
		queue = queue[1:]
		for _, root := range rs.PositiveRoots {
			next := lieAddScaled(cur, root.Dynkin, -1)
			diff := lieSubVec(lambda, next)
			simple, ok := lieFundamentalToSimpleInt(rs, diff)
			if !ok || !lieAllNonnegative(simple) {
				continue
			}
			key := lieWeightKey(next)
			if _, dup := seen[key]; dup {
				continue
			}
			seen[key] = next
			queue = append(queue, next)
		}
	}
	out := make([][]*big.Rat, 0, len(seen))
	for _, w := range seen {
		if lieWeightDominant(w) && lieWeightIntegral(w) {
			out = append(out, w)
		}
	}
	return out
}

// lieCharacterMultiplicities returns every weight of V(lambda) with its multiplicity, keyed by the
// formatted fundamental-basis vector. Weights in one Weyl orbit share a multiplicity, so the
// Freudenthal recurrence is run once per dominant weight and spread over its orbit.
func lieCharacterMultiplicities(rs *lieRootSystem, lambda []*big.Rat) map[string]int {
	out := map[string]int{}
	for _, dom := range lieDominantWeightsBelow(rs, lambda) {
		m, err := lieFreudenthalMultiplicity(rs, lambda, dom)
		if err != nil || m == nil || m.Sign() <= 0 {
			continue
		}
		mult := int(m.Int64())
		orbit, _ := lieWeylOrbit(rs, dom, 1<<20)
		for _, w := range orbit {
			out[lieWeightKey(w)] += mult
		}
	}
	return out
}

// lieWeightVectors rebuilds the vector for every key produced above, so the peeling loop can do
// lattice comparisons without re-parsing strings.
func lieWeightVectors(rs *lieRootSystem, lambda []*big.Rat) map[string][]*big.Rat {
	out := map[string][]*big.Rat{}
	for _, dom := range lieDominantWeightsBelow(rs, lambda) {
		orbit, _ := lieWeylOrbit(rs, dom, 1<<20)
		for _, w := range orbit {
			out[lieWeightKey(w)] = w
		}
	}
	return out
}

// lieProductWeightMultiplicities convolves the two characters: the weights of V(lambda) tensor
// V(mu) are the sums of a weight of each, with multiplicities multiplied. The second result maps
// each key of the first back to its weight vector, for the peeling loop's lattice comparisons.
func lieProductWeightMultiplicities(rs *lieRootSystem, lambda, mu []*big.Rat) (map[string]int, map[string][]*big.Rat, error) {
	charL := lieCharacterMultiplicities(rs, lambda)
	charM := lieCharacterMultiplicities(rs, mu)
	vecL := lieWeightVectors(rs, lambda)
	vecM := lieWeightVectors(rs, mu)
	if len(charL) == 0 || len(charM) == 0 {
		return nil, nil, fmt.Errorf("lie_tensor_product: could not build the weight characters")
	}
	out := map[string]int{}
	vectors := map[string][]*big.Rat{}
	for kl, ml := range charL {
		for km, mm := range charM {
			sum := lieAddVec(vecL[kl], vecM[km])
			key := lieWeightKey(sum)
			out[key] += ml * mm
			vectors[key] = sum
		}
	}
	return out, vectors, nil
}

// lieHighestDominantRemaining returns a dominant weight of the remaining character that nothing
// else in it dominates, which must therefore be a highest weight of a constituent. vectors is the
// key-to-vector map returned by lieProductWeightMultiplicities for this product.
func lieHighestDominantRemaining(rs *lieRootSystem, remaining map[string]int, vectors map[string][]*big.Rat) ([]*big.Rat, bool) {
	var best []*big.Rat
	for key, mult := range remaining {
		if mult <= 0 {
			continue
		}
		w := vectors[key]
		if w == nil || !lieWeightDominant(w) || !lieWeightIntegral(w) {
			continue
		}
		if best == nil {
			best = w
			continue
		}
		// Prefer w when best - w is a non-negative combination of simple roots (w is higher).
		diff := lieSubVec(w, best)
		if simple, ok := lieFundamentalToSimpleInt(rs, diff); ok && lieAllNonnegative(simple) {
			best = w
		}
	}
	return best, best != nil
}
