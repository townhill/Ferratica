package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strconv"
	"strings"
)

type lieSignedWeylImage struct {
	Rho   []*big.Rat
	Image []*big.Rat
	Sign  int
}

func WeylCharacterFormulaString(familyRaw, rankRaw, weightRaw string) (string, error) {
	rs, highest, err := parseHighestWeightInput(familyRaw, rankRaw, weightRaw)
	if err != nil {
		return "", err
	}
	if !lieWeightIntegral(highest) || !lieWeightDominant(highest) {
		return formatBlumFields(
			"family = "+rs.Family,
			"highest_weight = "+formatLieRatVector(highest),
			"character = not certified",
			"reason = Weyl character formula for finite-dimensional irreducibles requires a dominant integral highest weight",
			"source = Hall Theorem 10.14",
		), nil
	}
	rho := lieOnesWeight(rs.Rank)
	numeratorImages := lieSignedWeylImages(rs, lieAddVec(highest, rho))
	denominatorImages := lieSignedWeylImages(rs, rho)
	return formatBlumFields(
		"family = "+rs.Family,
		"highest_weight = "+formatLieRatVector(highest),
		"rho = "+formatLieRatVector(rho),
		"weyl_denominator = "+formatLieSignedExponentialSum(denominatorImages),
		"weyl_numerator = "+formatLieSignedExponentialSum(numeratorImages),
		"character = weyl_numerator / weyl_denominator",
		"dimension = "+lieRatScalar(lieWeylDimension(rs, highest)),
		"formula = chi_mu(H)=sum_w det(w)exp(<w(mu+rho),H>)/sum_w det(w)exp(<w(rho),H>)",
		"source = Hall Theorem 10.14 and Definition 10.15",
	), nil
}

func WeylDimensionFormulaString(familyRaw, rankRaw, weightRaw string) (string, error) {
	rs, highest, err := parseHighestWeightInput(familyRaw, rankRaw, weightRaw)
	if err != nil {
		return "", err
	}
	rho := lieOnesWeight(rs.Rank)
	factors := make([]string, 0, len(rs.PositiveRoots))
	lambda := lieWeightToAmbient(rs, highest)
	rhoAmbient := lieWeightToAmbient(rs, rho)
	for _, root := range rs.PositiveRoots {
		num := lieDot(lieAddVec(lambda, rhoAmbient), root.Coroot)
		den := lieDot(rhoAmbient, root.Coroot)
		factors = append(factors, root.Name+":"+lieRatScalar(num)+"/"+lieRatScalar(den))
	}
	return formatBlumFields(
		"family = "+rs.Family,
		"highest_weight = "+formatLieRatVector(highest),
		"rho = "+formatLieRatVector(rho),
		"dimension = "+lieRatScalar(lieWeylDimension(rs, highest)),
		"product_factors = ["+strings.Join(factors, ", ")+"]",
		"formula = product_{alpha>0}<lambda+rho,alpha^vee>/<rho,alpha^vee>",
		"source = Hall Theorem 10.18",
	), nil
}

func KostantPartitionString(familyRaw, rankRaw, weightRaw string) (string, error) {
	rs, weight, err := parseHighestWeightInput(familyRaw, rankRaw, weightRaw)
	if err != nil {
		return "", err
	}
	simpleCoords, ok := lieFundamentalToSimpleInt(rs, weight)
	count := big.NewInt(0)
	if ok && lieAllNonnegative(simpleCoords) {
		count = lieKostantPartitionSimple(rs, simpleCoords)
	}
	status := "in_positive_root_monoid"
	if !ok {
		status = "not_in_root_lattice"
	} else if !lieAllNonnegative(simpleCoords) {
		status = "not_in_positive_root_monoid"
	}
	return formatBlumFields(
		"family = "+rs.Family,
		"weight_fundamental = "+formatLieRatVector(weight),
		"simple_root_coordinates = "+formatLieIntVector(simpleCoords),
		"status = "+status,
		"kostant_partition = "+count.String(),
		"definition = number of non-negative integer expressions as a sum of positive roots",
		"source = Hall Definition 10.25 and Example 10.26",
	), nil
}

func WeightMultiplicityString(familyRaw, rankRaw, highestRaw, weightRaw string) (string, error) {
	rs, highest, weight, err := parseHighestAndWeightInput(familyRaw, rankRaw, highestRaw, weightRaw)
	if err != nil {
		return "", err
	}
	mult, contributions, err := lieKostantMultiplicity(rs, highest, weight)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"family = "+rs.Family,
		"highest_weight = "+formatLieRatVector(highest),
		"weight = "+formatLieRatVector(weight),
		"multiplicity = "+mult.String(),
		fmt.Sprintf("weight_present = %t", mult.Sign() > 0),
		"nonzero_kostant_terms = ["+strings.Join(contributions, "; ")+"]",
		"formula = mult(lambda)=sum_w det(w)*p(w(mu+rho)-(lambda+rho))",
		"source = Hall Theorem 10.29",
	), nil
}

func FreudenthalMultiplicityString(familyRaw, rankRaw, highestRaw, weightRaw string) (string, error) {
	rs, highest, weight, err := parseHighestAndWeightInput(familyRaw, rankRaw, highestRaw, weightRaw)
	if err != nil {
		return "", err
	}
	mult, err := lieFreudenthalMultiplicity(rs, highest, weight)
	if err != nil {
		return "", err
	}
	kostant, _, err := lieKostantMultiplicity(rs, highest, weight)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"family = "+rs.Family,
		"highest_weight = "+formatLieRatVector(highest),
		"weight = "+formatLieRatVector(weight),
		"multiplicity = "+mult.String(),
		"kostant_cross_check = "+kostant.String(),
		fmt.Sprintf("verified_against_kostant = %t", mult.Cmp(kostant) == 0),
		"recurrence = (||mu+rho||^2-||lambda+rho||^2)m(lambda)=2*sum_{alpha>0,j>=1}<lambda+j*alpha,alpha>m(lambda+j*alpha)",
		"source = Hall Ch.10.6 note on Freudenthal's formula and Humphreys Sect.22.3",
	), nil
}

func parseHighestAndWeightInput(familyRaw, rankRaw, highestRaw, weightRaw string) (*lieRootSystem, []*big.Rat, []*big.Rat, error) {
	rs, highest, err := parseHighestWeightInput(familyRaw, rankRaw, highestRaw)
	if err != nil {
		return nil, nil, nil, err
	}
	weight, err := parseRatList(weightRaw, "weight")
	if err != nil {
		return nil, nil, nil, err
	}
	if len(weight) != rs.Rank {
		return nil, nil, nil, fmt.Errorf("weight for %s must have length %d, got %d", rs.Family, rs.Rank, len(weight))
	}
	return rs, highest, weight, nil
}

func lieKostantMultiplicity(rs *lieRootSystem, highest, weight []*big.Rat) (*big.Int, []string, error) {
	if !lieWeightIntegral(highest) || !lieWeightDominant(highest) {
		return nil, nil, fmt.Errorf("Kostant multiplicity formula requires a dominant integral highest weight")
	}
	rho := lieOnesWeight(rs.Rank)
	lambdaRho := lieAddVec(weight, rho)
	images := lieSignedWeylImages(rs, lieAddVec(highest, rho))
	total := big.NewInt(0)
	contributions := make([]string, 0)
	for _, img := range images {
		eta := lieSubVec(img.Image, lambdaRho)
		simple, ok := lieFundamentalToSimpleInt(rs, eta)
		if !ok || !lieAllNonnegative(simple) {
			continue
		}
		p := lieKostantPartitionSimple(rs, simple)
		if p.Sign() == 0 {
			continue
		}
		signed := new(big.Int).Set(p)
		if img.Sign < 0 {
			signed.Neg(signed)
		}
		total.Add(total, signed)
		contributions = append(contributions, fmt.Sprintf("%+d*p(%s)=%s from w(mu+rho)=%s",
			img.Sign, formatLieIntVector(simple), signed.String(), formatLieRatVector(img.Image)))
	}
	return total, contributions, nil
}

func lieFreudenthalMultiplicity(rs *lieRootSystem, highest, weight []*big.Rat) (*big.Int, error) {
	if !lieWeightIntegral(highest) || !lieWeightDominant(highest) {
		return nil, fmt.Errorf("Freudenthal recurrence requires a dominant integral highest weight")
	}
	memo := map[string]*big.Int{}
	var recur func([]*big.Rat) (*big.Int, error)
	recur = func(lambda []*big.Rat) (*big.Int, error) {
		key := formatLieRatVector(lambda)
		if v, ok := memo[key]; ok {
			return new(big.Int).Set(v), nil
		}
		if lieVecEqual(lambda, highest) {
			memo[key] = big.NewInt(1)
			return big.NewInt(1), nil
		}
		diff := lieSubVec(highest, lambda)
		simpleDiff, ok := lieFundamentalToSimpleInt(rs, diff)
		if !ok || !lieAllNonnegative(simpleDiff) {
			memo[key] = big.NewInt(0)
			return big.NewInt(0), nil
		}
		rho := lieOnesWeight(rs.Rank)
		highestRhoAmbient := lieWeightToAmbient(rs, lieAddVec(highest, rho))
		lambdaRhoAmbient := lieWeightToAmbient(rs, lieAddVec(lambda, rho))
		den := new(big.Rat).Sub(lieDot(highestRhoAmbient, highestRhoAmbient), lieDot(lambdaRhoAmbient, lambdaRhoAmbient))
		if den.Sign() == 0 {
			memo[key] = big.NewInt(0)
			return big.NewInt(0), nil
		}
		sum := new(big.Rat)
		for _, root := range rs.PositiveRoots {
			for j := 1; ; j++ {
				next := lieAddScaled(lambda, root.Dynkin, j)
				nextDiff := lieSubVec(highest, next)
				nextSimple, ok := lieFundamentalToSimpleInt(rs, nextDiff)
				if !ok || !lieAllNonnegative(nextSimple) {
					break
				}
				mnext, err := recur(next)
				if err != nil {
					return nil, err
				}
				if mnext.Sign() == 0 {
					continue
				}
				nextAmbient := lieWeightToAmbient(rs, next)
				pairing := lieDot(nextAmbient, root.Vector)
				sum.Add(sum, new(big.Rat).Mul(pairing, new(big.Rat).SetInt(mnext)))
			}
		}
		value := new(big.Rat).Quo(new(big.Rat).Mul(big.NewRat(2, 1), sum), den)
		if !value.IsInt() {
			return nil, fmt.Errorf("Freudenthal recurrence produced non-integral multiplicity %s at %s", lieRatScalar(value), formatLieRatVector(lambda))
		}
		out := new(big.Int).Set(value.Num())
		memo[key] = out
		return new(big.Int).Set(out), nil
	}
	return recur(weight)
}

func lieKostantPartitionSimple(rs *lieRootSystem, target []int) *big.Int {
	roots := liePositiveRootSimpleIntCoords(rs)
	memo := make(map[string]*big.Int)
	var count func(int, []int) *big.Int
	count = func(idx int, rem []int) *big.Int {
		if lieAllZero(rem) {
			return big.NewInt(1)
		}
		if idx >= len(roots) {
			return big.NewInt(0)
		}
		key := strconv.Itoa(idx) + "|" + formatLieIntVector(rem)
		if v, ok := memo[key]; ok {
			return new(big.Int).Set(v)
		}
		total := big.NewInt(0)
		root := roots[idx]
		for current := append([]int(nil), rem...); ; {
			total.Add(total, count(idx+1, current))
			if !lieCanSubtractIntVec(current, root) {
				break
			}
			current = lieSubIntVec(current, root)
		}
		memo[key] = total
		return new(big.Int).Set(total)
	}
	if !lieAllNonnegative(target) {
		return big.NewInt(0)
	}
	return count(0, append([]int(nil), target...))
}

func lieSignedWeylImages(rs *lieRootSystem, target []*big.Rat) []lieSignedWeylImage {
	rho := lieOnesWeight(rs.Rank)
	start := lieSignedWeylImage{Rho: rho, Image: lieCloneVec(target), Sign: 1}
	seen := map[string]lieSignedWeylImage{formatLieRatVector(rho): start}
	queue := []lieSignedWeylImage{start}
	for len(queue) > 0 {
		current := queue[0]
		queue = queue[1:]
		for i := 0; i < rs.Rank; i++ {
			next := lieSignedWeylImage{
				Rho:   lieReflectDynkin(rs, current.Rho, i),
				Image: lieReflectDynkin(rs, current.Image, i),
				Sign:  -current.Sign,
			}
			key := formatLieRatVector(next.Rho)
			if _, ok := seen[key]; ok {
				continue
			}
			seen[key] = next
			queue = append(queue, next)
		}
	}
	keys := make([]string, 0, len(seen))
	for k := range seen {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	out := make([]lieSignedWeylImage, len(keys))
	for i, k := range keys {
		out[i] = seen[k]
	}
	return out
}

func liePositiveRootSimpleIntCoords(rs *lieRootSystem) [][]int {
	roots := make([][]int, 0, len(rs.PositiveRoots))
	for _, root := range rs.PositiveRoots {
		simple, ok := lieFundamentalToSimpleInt(rs, root.Dynkin)
		if !ok {
			continue
		}
		roots = append(roots, simple)
	}
	sort.Slice(roots, func(i, j int) bool {
		hi := lieIntHeight(roots[i])
		hj := lieIntHeight(roots[j])
		if hi != hj {
			return hi < hj
		}
		return formatLieIntVector(roots[i]) < formatLieIntVector(roots[j])
	})
	return roots
}

func lieFundamentalToSimpleInt(rs *lieRootSystem, labels []*big.Rat) ([]int, bool) {
	rats, ok := lieFundamentalToSimpleRat(rs, labels)
	if !ok {
		return nil, false
	}
	out := make([]int, len(rats))
	for i, r := range rats {
		if !r.IsInt() {
			return nil, false
		}
		if !r.Num().IsInt64() {
			return nil, false
		}
		out[i] = int(r.Num().Int64())
	}
	return out, true
}

func lieFundamentalToSimpleRat(rs *lieRootSystem, labels []*big.Rat) ([]*big.Rat, bool) {
	n := rs.Rank
	if len(labels) != n {
		return nil, false
	}
	aug := make([][]*big.Rat, n)
	for row := 0; row < n; row++ {
		aug[row] = make([]*big.Rat, n+1)
		for col := 0; col < n; col++ {
			aug[row][col] = big.NewRat(int64(rs.Cartan[col][row]), 1)
		}
		aug[row][n] = new(big.Rat).Set(labels[row])
	}
	for col := 0; col < n; col++ {
		pivot := -1
		for row := col; row < n; row++ {
			if aug[row][col].Sign() != 0 {
				pivot = row
				break
			}
		}
		if pivot < 0 {
			return nil, false
		}
		aug[col], aug[pivot] = aug[pivot], aug[col]
		pivotVal := new(big.Rat).Set(aug[col][col])
		for j := col; j <= n; j++ {
			aug[col][j] = new(big.Rat).Quo(aug[col][j], pivotVal)
		}
		for row := 0; row < n; row++ {
			if row == col || aug[row][col].Sign() == 0 {
				continue
			}
			factor := new(big.Rat).Set(aug[row][col])
			for j := col; j <= n; j++ {
				aug[row][j] = new(big.Rat).Sub(aug[row][j], new(big.Rat).Mul(factor, aug[col][j]))
			}
		}
	}
	out := make([]*big.Rat, n)
	for i := range out {
		out[i] = new(big.Rat).Set(aug[i][n])
	}
	return out, true
}

func formatLieSignedExponentialSum(images []lieSignedWeylImage) string {
	if len(images) == 0 {
		return "0"
	}
	parts := make([]string, 0, len(images))
	for i, img := range images {
		term := "exp(" + formatLieRatVector(img.Image) + ")"
		if i == 0 {
			if img.Sign < 0 {
				parts = append(parts, "-"+term)
			} else {
				parts = append(parts, term)
			}
			continue
		}
		if img.Sign < 0 {
			parts = append(parts, "- "+term)
		} else {
			parts = append(parts, "+ "+term)
		}
	}
	return strings.Join(parts, " ")
}

func lieSubVec(a, b []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(a))
	for i := range a {
		out[i] = new(big.Rat).Sub(a[i], b[i])
	}
	return out
}

func lieAddScaled(weight, root []*big.Rat, scale int) []*big.Rat {
	out := make([]*big.Rat, len(weight))
	for i := range weight {
		out[i] = new(big.Rat).Add(weight[i], new(big.Rat).Mul(big.NewRat(int64(scale), 1), root[i]))
	}
	return out
}

func lieVecEqual(a, b []*big.Rat) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i].Cmp(b[i]) != 0 {
			return false
		}
	}
	return true
}

func lieAllNonnegative(v []int) bool {
	for _, x := range v {
		if x < 0 {
			return false
		}
	}
	return true
}

func lieAllZero(v []int) bool {
	for _, x := range v {
		if x != 0 {
			return false
		}
	}
	return true
}

func lieCanSubtractIntVec(a, b []int) bool {
	for i := range a {
		if a[i] < b[i] {
			return false
		}
	}
	return true
}

func lieSubIntVec(a, b []int) []int {
	out := make([]int, len(a))
	for i := range a {
		out[i] = a[i] - b[i]
	}
	return out
}

func lieIntHeight(v []int) int {
	total := 0
	for _, x := range v {
		total += x
	}
	return total
}

func formatLieIntVector(v []int) string {
	if v == nil {
		return "[]"
	}
	parts := make([]string, len(v))
	for i, x := range v {
		parts[i] = strconv.Itoa(x)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}
