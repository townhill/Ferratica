package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strconv"
	"strings"
)

const highestWeightMaxOrbitDisplay = 2000

type lieRootSystem struct {
	Family        string
	Rank          int
	AmbientDim    int
	Cartan        [][]int
	SimpleCoroots [][]*big.Rat
	PositiveRoots []lieRoot
	Source        string
}

type lieRoot struct {
	Name   string
	Vector []*big.Rat
	Coroot []*big.Rat
	Dynkin []*big.Rat
}

func HighestWeightDataString(familyRaw, rankRaw, weightRaw string) (string, error) {
	rs, weight, err := parseHighestWeightInput(familyRaw, rankRaw, weightRaw)
	if err != nil {
		return "", err
	}
	integral := lieWeightIntegral(weight)
	dominant := lieWeightDominant(weight)
	dominantIntegral := integral && dominant
	fields := []string{
		"family = " + rs.Family,
		fmt.Sprintf("rank = %d", rs.Rank),
		"highest_weight_fundamental = " + formatLieRatVector(weight),
		fmt.Sprintf("integral = %t", integral),
		fmt.Sprintf("dominant = %t", dominant),
		fmt.Sprintf("dominant_integral = %t", dominantIntegral),
		"cartan_matrix = " + formatIntMatrix(rs.Cartan),
		"positive_roots = " + formatLieRoots(rs.PositiveRoots),
		"rho_fundamental = " + formatLieRatVector(lieOnesWeight(rs.Rank)),
	}
	if dominantIntegral {
		dim := lieWeylDimension(rs, weight)
		fields = append(fields,
			"finite_dimensional_irreducible = yes",
			"dimension = "+lieRatScalar(dim),
			"dimension_formula = product_{alpha>0} <lambda+rho,alpha^vee>/<rho,alpha^vee>",
		)
	} else {
		fields = append(fields,
			"finite_dimensional_irreducible = no",
			"reason = highest-weight theorem requires a dominant integral highest weight",
		)
	}
	orbit, truncated := lieWeylOrbit(rs, weight, highestWeightMaxOrbitDisplay)
	if truncated {
		fields = append(fields, fmt.Sprintf("weyl_orbit_enumerated_count = %d", len(orbit)))
		fields = append(fields, fmt.Sprintf("weyl_orbit = omitted because size exceeds %d", highestWeightMaxOrbitDisplay))
	} else {
		fields = append(fields, fmt.Sprintf("weyl_orbit_size = %d", len(orbit)))
		fields = append(fields, "weyl_orbit = "+formatLieRatVectorList(orbit))
	}
	fields = append(fields,
		"verma_character = e^lambda / product_{alpha>0}(1-e^(-alpha))",
		"irreducible_quotient = Verma(lambda)/maximal_proper_submodule",
		"source = "+rs.Source,
	)
	return formatBlumFields(fields...), nil
}

func WeightLatticeDataString(familyRaw, rankRaw, weightRaw string) (string, error) {
	rs, weight, err := parseHighestWeightInput(familyRaw, rankRaw, weightRaw)
	if err != nil {
		return "", err
	}
	eCoords := lieWeightToAmbient(rs, weight)
	rootPairings := make([]string, len(rs.PositiveRoots))
	for i, root := range rs.PositiveRoots {
		rootPairings[i] = root.Name + ":" + lieRatScalar(lieDot(eCoords, root.Coroot))
	}
	return formatBlumFields(
		"family = "+rs.Family,
		fmt.Sprintf("rank = %d", rs.Rank),
		"fundamental_coordinates = "+formatLieRatVector(weight),
		"ambient_coordinates = "+formatLieRatVector(eCoords),
		fmt.Sprintf("integral = %t", lieWeightIntegral(weight)),
		fmt.Sprintf("dominant = %t", lieWeightDominant(weight)),
		"simple_coroot_pairings = "+formatLieRatVector(weight),
		"positive_root_coroot_pairings = ["+strings.Join(rootPairings, ", ")+"]",
		"dominant_chamber = all simple coroot pairings are non-negative",
		"source = Hall Ch.6 Definition 6.21 and Hall Ch.9 highest-weight theorem",
	), nil
}

func DominantWeightString(familyRaw, rankRaw, weightRaw string) (string, error) {
	rs, weight, err := parseHighestWeightInput(familyRaw, rankRaw, weightRaw)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"family = "+rs.Family,
		"weight = "+formatLieRatVector(weight),
		fmt.Sprintf("integral = %t", lieWeightIntegral(weight)),
		fmt.Sprintf("dominant = %t", lieWeightDominant(weight)),
		fmt.Sprintf("dominant_integral = %t", lieWeightIntegral(weight) && lieWeightDominant(weight)),
		"criterion = lambda is dominant integral iff <lambda,alpha_i^vee> are non-negative integers for every simple root",
		"source = Hall Theorem 6.7 and Hall Ch.9 Theorem of the Highest Weight",
	), nil
}

func WeylOrbitString(familyRaw, rankRaw, weightRaw string) (string, error) {
	rs, weight, err := parseHighestWeightInput(familyRaw, rankRaw, weightRaw)
	if err != nil {
		return "", err
	}
	orbit, truncated := lieWeylOrbit(rs, weight, highestWeightMaxOrbitDisplay)
	fields := []string{
		"family = " + rs.Family,
		"weight = " + formatLieRatVector(weight),
		"simple_reflection_rule = s_i(lambda) = lambda - <lambda,alpha_i^vee>*alpha_i",
	}
	if truncated {
		fields = append(fields, fmt.Sprintf("orbit_enumerated_count = %d", len(orbit)))
		fields = append(fields, fmt.Sprintf("orbit = omitted because size exceeds %d", highestWeightMaxOrbitDisplay))
	} else {
		fields = append(fields, fmt.Sprintf("orbit_size = %d", len(orbit)))
		fields = append(fields, "orbit = "+formatLieRatVectorList(orbit))
	}
	fields = append(fields, "source = Hall Theorem 6.22 and Proposition 9.21")
	return formatBlumFields(fields...), nil
}

func VermaModuleDataString(familyRaw, rankRaw, weightRaw string) (string, error) {
	rs, weight, err := parseHighestWeightInput(familyRaw, rankRaw, weightRaw)
	if err != nil {
		return "", err
	}
	dominantIntegral := lieWeightIntegral(weight) && lieWeightDominant(weight)
	fields := []string{
		"family = " + rs.Family,
		"highest_weight = " + formatLieRatVector(weight),
		"construction = W_lambda = U(g)/I_lambda with n^+ acting by 0 on v0 and H acting by lambda(H)",
		"highest_vector = v0",
		"weights = lambda - sum_{alpha>0} n_alpha*alpha, n_alpha >= 0",
		"character = e^lambda / product_{alpha>0}(1-e^(-alpha))",
		"irreducible_quotient = V_lambda = W_lambda/U_lambda",
	}
	if dominantIntegral {
		fields = append(fields,
			"finite_dimensional_quotient = yes",
			"reason = lambda is dominant integral; the irreducible quotient has finitely many Weyl-invariant weights",
			"dimension = "+lieRatScalar(lieWeylDimension(rs, weight)),
		)
	} else {
		fields = append(fields,
			"finite_dimensional_quotient = not certified",
			"reason = lambda is not dominant integral, so the finite-dimensional highest-weight theorem does not apply",
		)
	}
	fields = append(fields, "source = Hall Ch.9 Sections 9.5-9.7")
	return formatBlumFields(fields...), nil
}

func RootStringDataString(familyRaw, rankRaw, weightRaw string) (string, error) {
	rs, weight, err := parseHighestWeightInput(familyRaw, rankRaw, weightRaw)
	if err != nil {
		return "", err
	}
	eCoords := lieWeightToAmbient(rs, weight)
	stringsOut := make([]string, 0, len(rs.PositiveRoots))
	for _, root := range rs.PositiveRoots {
		pairing := lieDot(eCoords, root.Coroot)
		entry := root.Name + ": pairing=" + lieRatScalar(pairing)
		if pairing.IsInt() && pairing.Sign() >= 0 {
			m := int(pairing.Num().Int64())
			entry += ", finite_highest_string_length=" + strconv.Itoa(m+1)
			if m <= 8 {
				weights := make([][]*big.Rat, 0, m+1)
				for k := 0; k <= m; k++ {
					weights = append(weights, lieSubtractScaled(weight, root.Dynkin, k))
				}
				entry += ", weights=" + formatLieRatVectorList(weights)
			} else {
				entry += ", weights=lambda-k*alpha for 0<=k<=" + strconv.Itoa(m)
			}
			entry += ", Verma_singular_weight=" + formatLieRatVector(lieSubtractScaled(weight, root.Dynkin, m+1))
		} else {
			entry += ", finite_highest_string_length=not certified"
		}
		stringsOut = append(stringsOut, entry)
	}
	return formatBlumFields(
		"family = "+rs.Family,
		"highest_weight = "+formatLieRatVector(weight),
		"root_strings = ["+strings.Join(stringsOut, "; ")+"]",
		"rule = along root alpha, the sl2 string from a dominant highest vector has length <lambda,alpha^vee>+1",
		"source = Hall Example 9.18 and Proposition 9.20",
	), nil
}

func parseHighestWeightInput(familyRaw, rankRaw, weightRaw string) (*lieRootSystem, []*big.Rat, error) {
	family, rank, err := parseLieFamilyRank(familyRaw, rankRaw)
	if err != nil {
		return nil, nil, err
	}
	rs, err := newLieRootSystem(family, rank)
	if err != nil {
		return nil, nil, err
	}
	weight, err := parseRatList(weightRaw, "highest weight")
	if err != nil {
		return nil, nil, err
	}
	if len(weight) != rs.Rank {
		return nil, nil, fmt.Errorf("highest weight for %s must have length %d, got %d", rs.Family, rs.Rank, len(weight))
	}
	return rs, weight, nil
}

func parseLieFamilyRank(familyRaw, rankRaw string) (string, int, error) {
	raw := strings.Trim(strings.TrimSpace(familyRaw), "\"'")
	low := strings.ToLower(raw)
	if strings.HasPrefix(low, "sl") {
		n, err := strconv.Atoi(low[2:])
		if err != nil || n < 2 {
			return "", 0, fmt.Errorf("sl_N family requires N>=2")
		}
		return "A", n - 1, nil
	}
	if len(low) >= 2 {
		first := strings.ToUpper(low[:1])
		if first == "A" || first == "B" || first == "C" || first == "D" {
			if n, err := strconv.Atoi(low[1:]); err == nil {
				return first, n, nil
			}
		}
	}
	family := strings.ToUpper(raw)
	if family != "A" && family != "B" && family != "C" && family != "D" {
		return "", 0, fmt.Errorf("unsupported Lie family %q (expected A, B, C, D, A2, or sl3)", familyRaw)
	}
	if strings.TrimSpace(rankRaw) == "" {
		return "", 0, fmt.Errorf("rank is required when family is %s", family)
	}
	rank, err := strconv.Atoi(strings.TrimSpace(rankRaw))
	if err != nil {
		return "", 0, fmt.Errorf("rank must be an integer")
	}
	return family, rank, nil
}

func newLieRootSystem(family string, rank int) (*lieRootSystem, error) {
	if rank <= 0 {
		return nil, fmt.Errorf("rank must be positive")
	}
	switch family {
	case "A":
		return newLieRootSystemA(rank), nil
	case "B":
		if rank < 2 {
			return nil, fmt.Errorf("B_n requires rank >= 2")
		}
		return newLieRootSystemB(rank), nil
	case "C":
		if rank < 2 {
			return nil, fmt.Errorf("C_n requires rank >= 2")
		}
		return newLieRootSystemC(rank), nil
	case "D":
		if rank < 4 {
			return nil, fmt.Errorf("D_n requires rank >= 4")
		}
		return newLieRootSystemD(rank), nil
	default:
		return nil, fmt.Errorf("unsupported Lie family %q", family)
	}
}

func newLieRootSystemA(rank int) *lieRootSystem {
	dim := rank + 1
	simpleCoroots := make([][]*big.Rat, rank)
	for i := 0; i < rank; i++ {
		simpleCoroots[i] = lieBasisDiff(dim, i, i+1)
	}
	roots := make([]lieRoot, 0, rank*(rank+1)/2)
	for i := 0; i < dim; i++ {
		for j := i + 1; j < dim; j++ {
			v := lieBasisDiff(dim, i, j)
			roots = append(roots, lieMakeRoot(fmt.Sprintf("e%d-e%d", i+1, j+1), v, simpleCoroots))
		}
	}
	return &lieRootSystem{
		Family:        fmt.Sprintf("A%d", rank),
		Rank:          rank,
		AmbientDim:    dim,
		Cartan:        lieCartanA(rank),
		SimpleCoroots: simpleCoroots,
		PositiveRoots: roots,
		Source:        "Hall Ch.6 roots/weights for sl3 and Hall Ch.8-10 highest-weight theory",
	}
}

func newLieRootSystemB(rank int) *lieRootSystem {
	simpleCoroots := make([][]*big.Rat, rank)
	for i := 0; i < rank-1; i++ {
		simpleCoroots[i] = lieBasisDiff(rank, i, i+1)
	}
	simpleCoroots[rank-1] = lieScaleVec(lieBasis(rank, rank-1), big.NewRat(2, 1))
	roots := make([]lieRoot, 0, rank*rank)
	for i := 0; i < rank; i++ {
		for j := i + 1; j < rank; j++ {
			roots = append(roots, lieMakeRoot(fmt.Sprintf("e%d-e%d", i+1, j+1), lieBasisDiff(rank, i, j), simpleCoroots))
			roots = append(roots, lieMakeRoot(fmt.Sprintf("e%d+e%d", i+1, j+1), lieBasisSum(rank, i, j), simpleCoroots))
		}
		roots = append(roots, lieMakeRoot(fmt.Sprintf("e%d", i+1), lieBasis(rank, i), simpleCoroots))
	}
	return &lieRootSystem{
		Family:        fmt.Sprintf("B%d", rank),
		Rank:          rank,
		AmbientDim:    rank,
		Cartan:        lieCartanB(rank),
		SimpleCoroots: simpleCoroots,
		PositiveRoots: roots,
		Source:        "Hall Ch.8 classical root systems and Hall Ch.9 highest-weight theory",
	}
}

func newLieRootSystemC(rank int) *lieRootSystem {
	simpleCoroots := make([][]*big.Rat, rank)
	for i := 0; i < rank-1; i++ {
		simpleCoroots[i] = lieBasisDiff(rank, i, i+1)
	}
	simpleCoroots[rank-1] = lieBasis(rank, rank-1)
	roots := make([]lieRoot, 0, rank*rank)
	for i := 0; i < rank; i++ {
		for j := i + 1; j < rank; j++ {
			roots = append(roots, lieMakeRoot(fmt.Sprintf("e%d-e%d", i+1, j+1), lieBasisDiff(rank, i, j), simpleCoroots))
			roots = append(roots, lieMakeRoot(fmt.Sprintf("e%d+e%d", i+1, j+1), lieBasisSum(rank, i, j), simpleCoroots))
		}
		roots = append(roots, lieMakeRoot(fmt.Sprintf("2e%d", i+1), lieScaleVec(lieBasis(rank, i), big.NewRat(2, 1)), simpleCoroots))
	}
	return &lieRootSystem{
		Family:        fmt.Sprintf("C%d", rank),
		Rank:          rank,
		AmbientDim:    rank,
		Cartan:        lieCartanC(rank),
		SimpleCoroots: simpleCoroots,
		PositiveRoots: roots,
		Source:        "Hall Ch.8 classical root systems and Hall Ch.9 highest-weight theory",
	}
}

func newLieRootSystemD(rank int) *lieRootSystem {
	simpleCoroots := make([][]*big.Rat, rank)
	for i := 0; i < rank-1; i++ {
		simpleCoroots[i] = lieBasisDiff(rank, i, i+1)
	}
	simpleCoroots[rank-1] = lieBasisSum(rank, rank-2, rank-1)
	roots := make([]lieRoot, 0, rank*(rank-1))
	for i := 0; i < rank; i++ {
		for j := i + 1; j < rank; j++ {
			roots = append(roots, lieMakeRoot(fmt.Sprintf("e%d-e%d", i+1, j+1), lieBasisDiff(rank, i, j), simpleCoroots))
			roots = append(roots, lieMakeRoot(fmt.Sprintf("e%d+e%d", i+1, j+1), lieBasisSum(rank, i, j), simpleCoroots))
		}
	}
	return &lieRootSystem{
		Family:        fmt.Sprintf("D%d", rank),
		Rank:          rank,
		AmbientDim:    rank,
		Cartan:        lieCartanD(rank),
		SimpleCoroots: simpleCoroots,
		PositiveRoots: roots,
		Source:        "Hall Ch.8 classical root systems and Hall Ch.9 highest-weight theory",
	}
}

func lieMakeRoot(name string, vector []*big.Rat, simpleCoroots [][]*big.Rat) lieRoot {
	coroot := lieCoroot(vector)
	dynkin := make([]*big.Rat, len(simpleCoroots))
	for i, h := range simpleCoroots {
		dynkin[i] = lieDot(vector, h)
	}
	return lieRoot{Name: name, Vector: vector, Coroot: coroot, Dynkin: dynkin}
}

func lieWeightToAmbient(rs *lieRootSystem, labels []*big.Rat) []*big.Rat {
	out := lieZeroVec(rs.AmbientDim)
	switch {
	case strings.HasPrefix(rs.Family, "A"):
		total := new(big.Rat)
		for k, a := range labels {
			total.Add(total, new(big.Rat).Mul(big.NewRat(int64(k+1), 1), a))
		}
		avg := new(big.Rat).Quo(total, big.NewRat(int64(rs.Rank+1), 1))
		for i := 0; i < rs.AmbientDim; i++ {
			sum := new(big.Rat)
			for k := i; k < rs.Rank; k++ {
				sum.Add(sum, labels[k])
			}
			out[i] = new(big.Rat).Sub(sum, avg)
		}
	case strings.HasPrefix(rs.Family, "B"):
		halfSpin := new(big.Rat).Quo(labels[rs.Rank-1], big.NewRat(2, 1))
		for i := 0; i < rs.Rank; i++ {
			sum := new(big.Rat).Set(halfSpin)
			for k := i; k < rs.Rank-1; k++ {
				sum.Add(sum, labels[k])
			}
			out[i] = sum
		}
	case strings.HasPrefix(rs.Family, "C"):
		for i := 0; i < rs.Rank; i++ {
			sum := new(big.Rat)
			for k := i; k < rs.Rank; k++ {
				sum.Add(sum, labels[k])
			}
			out[i] = sum
		}
	case strings.HasPrefix(rs.Family, "D"):
		halfLast := new(big.Rat).Quo(new(big.Rat).Add(labels[rs.Rank-2], labels[rs.Rank-1]), big.NewRat(2, 1))
		for i := 0; i < rs.Rank-1; i++ {
			sum := new(big.Rat).Set(halfLast)
			for k := i; k < rs.Rank-2; k++ {
				sum.Add(sum, labels[k])
			}
			out[i] = sum
		}
		out[rs.Rank-1] = new(big.Rat).Quo(new(big.Rat).Sub(labels[rs.Rank-1], labels[rs.Rank-2]), big.NewRat(2, 1))
	}
	return out
}

func lieWeylDimension(rs *lieRootSystem, labels []*big.Rat) *big.Rat {
	lambda := lieWeightToAmbient(rs, labels)
	rho := lieWeightToAmbient(rs, lieOnesWeight(rs.Rank))
	lambdaRho := lieAddVec(lambda, rho)
	product := big.NewRat(1, 1)
	for _, root := range rs.PositiveRoots {
		num := lieDot(lambdaRho, root.Coroot)
		den := lieDot(rho, root.Coroot)
		product.Mul(product, new(big.Rat).Quo(num, den))
	}
	return product
}

func lieWeylOrbit(rs *lieRootSystem, labels []*big.Rat, displayLimit int) ([][]*big.Rat, bool) {
	start := lieCloneVec(labels)
	seen := map[string][]*big.Rat{formatLieRatVector(start): start}
	queue := [][]*big.Rat{start}
	truncated := false
	for len(queue) > 0 {
		current := queue[0]
		queue = queue[1:]
		for i := 0; i < rs.Rank; i++ {
			next := lieReflectDynkin(rs, current, i)
			key := formatLieRatVector(next)
			if _, ok := seen[key]; ok {
				continue
			}
			seen[key] = next
			if len(seen) > displayLimit {
				truncated = true
				return lieSortedOrbit(seen), truncated
			}
			queue = append(queue, next)
		}
	}
	return lieSortedOrbit(seen), truncated
}

func lieReflectDynkin(rs *lieRootSystem, labels []*big.Rat, i int) []*big.Rat {
	out := lieCloneVec(labels)
	scale := labels[i]
	if scale.Sign() == 0 {
		return out
	}
	for j := 0; j < rs.Rank; j++ {
		out[j] = new(big.Rat).Sub(out[j], new(big.Rat).Mul(scale, big.NewRat(int64(rs.Cartan[i][j]), 1)))
	}
	return out
}

func lieSortedOrbit(m map[string][]*big.Rat) [][]*big.Rat {
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	out := make([][]*big.Rat, len(keys))
	for i, k := range keys {
		out[i] = m[k]
	}
	return out
}

func lieSubtractScaled(weight, root []*big.Rat, scale int) []*big.Rat {
	out := make([]*big.Rat, len(weight))
	for i := range weight {
		out[i] = new(big.Rat).Sub(weight[i], new(big.Rat).Mul(big.NewRat(int64(scale), 1), root[i]))
	}
	return out
}

func lieWeightIntegral(weight []*big.Rat) bool {
	for _, v := range weight {
		if !v.IsInt() {
			return false
		}
	}
	return true
}

func lieWeightDominant(weight []*big.Rat) bool {
	for _, v := range weight {
		if v.Sign() < 0 {
			return false
		}
	}
	return true
}

func lieOnesWeight(rank int) []*big.Rat {
	out := make([]*big.Rat, rank)
	for i := range out {
		out[i] = big.NewRat(1, 1)
	}
	return out
}

func lieCartanA(rank int) [][]int {
	A := lieZeroIntMatrix(rank)
	for i := 0; i < rank; i++ {
		A[i][i] = 2
		if i > 0 {
			A[i][i-1] = -1
		}
		if i+1 < rank {
			A[i][i+1] = -1
		}
	}
	return A
}

func lieCartanB(rank int) [][]int {
	A := lieCartanA(rank)
	A[rank-2][rank-1] = -2
	A[rank-1][rank-2] = -1
	return A
}

func lieCartanC(rank int) [][]int {
	A := lieCartanA(rank)
	A[rank-2][rank-1] = -1
	A[rank-1][rank-2] = -2
	return A
}

func lieCartanD(rank int) [][]int {
	A := lieZeroIntMatrix(rank)
	for i := 0; i < rank; i++ {
		A[i][i] = 2
	}
	for i := 0; i < rank-3; i++ {
		A[i][i+1] = -1
		A[i+1][i] = -1
	}
	A[rank-3][rank-2] = -1
	A[rank-2][rank-3] = -1
	A[rank-3][rank-1] = -1
	A[rank-1][rank-3] = -1
	return A
}

func lieZeroIntMatrix(n int) [][]int {
	out := make([][]int, n)
	for i := range out {
		out[i] = make([]int, n)
	}
	return out
}

func lieBasis(dim, idx int) []*big.Rat {
	out := lieZeroVec(dim)
	out[idx] = big.NewRat(1, 1)
	return out
}

func lieBasisDiff(dim, i, j int) []*big.Rat {
	out := lieZeroVec(dim)
	out[i] = big.NewRat(1, 1)
	out[j] = big.NewRat(-1, 1)
	return out
}

func lieBasisSum(dim, i, j int) []*big.Rat {
	out := lieZeroVec(dim)
	out[i] = big.NewRat(1, 1)
	out[j] = big.NewRat(1, 1)
	return out
}

func lieZeroVec(n int) []*big.Rat {
	out := make([]*big.Rat, n)
	for i := range out {
		out[i] = new(big.Rat)
	}
	return out
}

func lieCloneVec(v []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(v))
	for i, x := range v {
		out[i] = new(big.Rat).Set(x)
	}
	return out
}

func lieAddVec(a, b []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(a))
	for i := range a {
		out[i] = new(big.Rat).Add(a[i], b[i])
	}
	return out
}

func lieScaleVec(a []*big.Rat, c *big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(a))
	for i := range a {
		out[i] = new(big.Rat).Mul(a[i], c)
	}
	return out
}

func lieDot(a, b []*big.Rat) *big.Rat {
	sum := new(big.Rat)
	for i := range a {
		sum.Add(sum, new(big.Rat).Mul(a[i], b[i]))
	}
	return sum
}

func lieCoroot(root []*big.Rat) []*big.Rat {
	norm := lieDot(root, root)
	return lieScaleVec(root, new(big.Rat).Quo(big.NewRat(2, 1), norm))
}

func formatLieRoots(roots []lieRoot) string {
	parts := make([]string, len(roots))
	for i, root := range roots {
		parts[i] = root.Name
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func formatLieRatVectorList(values [][]*big.Rat) string {
	parts := make([]string, len(values))
	for i, v := range values {
		parts[i] = formatLieRatVector(v)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func formatLieRatVector(values []*big.Rat) string {
	parts := make([]string, len(values))
	for i, v := range values {
		parts[i] = lieRatScalar(v)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func lieRatScalar(v *big.Rat) string {
	if v == nil {
		return "0"
	}
	return ratExpr(v)
}
