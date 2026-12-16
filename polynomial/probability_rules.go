package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

var (
	probZero = big.NewRat(0, 1)
	probOne  = big.NewRat(1, 1)
)

func ProbabilityComplementString(pExpr string) (string, error) {
	p, err := parseProbabilityRat(pExpr, "probability")
	if err != nil {
		return "", err
	}
	return ratExpr(probSub(probOne, p)), nil
}

func ProbabilityUnionString(pAExpr, pBExpr, pABExpr string) (string, error) {
	data, err := probabilityRulesData(pAExpr, pBExpr, pABExpr)
	if err != nil {
		return "", err
	}
	return ratExpr(data.union), nil
}

func ProbabilityRulesDataString(pAExpr, pBExpr, pABExpr string) (string, error) {
	data, err := probabilityRulesData(pAExpr, pBExpr, pABExpr)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"P(A) = "+ratExpr(data.pA),
		"P(B) = "+ratExpr(data.pB),
		"P(A_intersect_B) = "+ratExpr(data.pAB),
		"P(not_A) = "+ratExpr(data.notA),
		"P(not_B) = "+ratExpr(data.notB),
		"P(A_union_B) = "+ratExpr(data.union),
		"P(neither) = "+ratExpr(data.neither),
		"P(A_and_not_B) = "+ratExpr(data.aOnly),
		"P(not_A_and_B) = "+ratExpr(data.bOnly),
		fmt.Sprintf("mutually_exclusive = %t", data.pAB.Sign() == 0),
		fmt.Sprintf("independent = %t", probEq(data.pAB, probMul(data.pA, data.pB))),
		"source = M343 Book 1 lines 169-263",
	), nil
}

func ConditionalProbabilityString(pABExpr, pBExpr string) (string, error) {
	pAB, pB, err := parseJointAndEventProbability(pABExpr, pBExpr, "P(A_intersect_B)", "P(B)")
	if err != nil {
		return "", err
	}
	return ratExpr(probQuo(pAB, pB)), nil
}

func JointProbabilityString(pAGivenBExpr, pBExpr string) (string, error) {
	pAGivenB, err := parseProbabilityRat(pAGivenBExpr, "P(A|B)")
	if err != nil {
		return "", err
	}
	pB, err := parseProbabilityRat(pBExpr, "P(B)")
	if err != nil {
		return "", err
	}
	return ratExpr(probMul(pAGivenB, pB)), nil
}

func BayesProbabilityString(pBGivenAExpr, pAExpr, pBExpr string) (string, error) {
	data, err := bayesData(pBGivenAExpr, pAExpr, pBExpr)
	if err != nil {
		return "", err
	}
	return ratExpr(data.posterior), nil
}

func BayesDataString(pBGivenAExpr, pAExpr, pBExpr string) (string, error) {
	data, err := bayesData(pBGivenAExpr, pAExpr, pBExpr)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"P(B|A) = "+ratExpr(data.pBGivenA),
		"P(A) = "+ratExpr(data.pA),
		"P(B) = "+ratExpr(data.pB),
		"P(A_intersect_B) = "+ratExpr(data.joint),
		"P(A|B) = "+ratExpr(data.posterior),
		"formula = P(A|B)=P(B|A)*P(A)/P(B)",
		"source = M343 Book 1 lines 420-454",
	), nil
}

func IndependentEventsString(pAExpr, pBExpr, pABExpr string) (string, error) {
	data, err := probabilityRulesData(pAExpr, pBExpr, pABExpr)
	if err != nil {
		return "", err
	}
	if probEq(data.pAB, probMul(data.pA, data.pB)) {
		return "true", nil
	}
	return "false", nil
}

func TotalProbabilityString(conditionalsExpr, partitionExpr string) (string, error) {
	data, err := totalProbabilityData(conditionalsExpr, partitionExpr)
	if err != nil {
		return "", err
	}
	return ratExpr(data.total), nil
}

func TotalProbabilityDataString(conditionalsExpr, partitionExpr string) (string, error) {
	data, err := totalProbabilityData(conditionalsExpr, partitionExpr)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"conditionals = "+formatRatVector(data.conditionals),
		"partition = "+formatRatVector(data.partition),
		"branch_products = "+formatRatVector(data.branchProducts),
		"partition_sum = "+ratExpr(data.partitionSum),
		"total = "+ratExpr(data.total),
		"formula = sum_i P(A|B_i)*P(B_i)",
		"source = M343 Book 1 lines 503-563",
	), nil
}

type probabilityRuleData struct {
	pA      *big.Rat
	pB      *big.Rat
	pAB     *big.Rat
	notA    *big.Rat
	notB    *big.Rat
	union   *big.Rat
	neither *big.Rat
	aOnly   *big.Rat
	bOnly   *big.Rat
}

type probabilityBayesData struct {
	pBGivenA  *big.Rat
	pA        *big.Rat
	pB        *big.Rat
	joint     *big.Rat
	posterior *big.Rat
}

type probabilityTotalData struct {
	conditionals   []*big.Rat
	partition      []*big.Rat
	branchProducts []*big.Rat
	partitionSum   *big.Rat
	total          *big.Rat
}

func probabilityRulesData(pAExpr, pBExpr, pABExpr string) (*probabilityRuleData, error) {
	pA, err := parseProbabilityRat(pAExpr, "P(A)")
	if err != nil {
		return nil, err
	}
	pB, err := parseProbabilityRat(pBExpr, "P(B)")
	if err != nil {
		return nil, err
	}
	pAB, err := parseProbabilityRat(pABExpr, "P(A_intersect_B)")
	if err != nil {
		return nil, err
	}
	if pAB.Cmp(pA) > 0 {
		return nil, fmt.Errorf("P(A_intersect_B) must be <= P(A)")
	}
	if pAB.Cmp(pB) > 0 {
		return nil, fmt.Errorf("P(A_intersect_B) must be <= P(B)")
	}
	union := probSub(probAdd(pA, pB), pAB)
	if union.Cmp(probOne) > 0 {
		return nil, fmt.Errorf("P(A_union_B) must be <= 1")
	}
	return &probabilityRuleData{
		pA:      pA,
		pB:      pB,
		pAB:     pAB,
		notA:    probSub(probOne, pA),
		notB:    probSub(probOne, pB),
		union:   union,
		neither: probSub(probOne, union),
		aOnly:   probSub(pA, pAB),
		bOnly:   probSub(pB, pAB),
	}, nil
}

func bayesData(pBGivenAExpr, pAExpr, pBExpr string) (*probabilityBayesData, error) {
	pBGivenA, err := parseProbabilityRat(pBGivenAExpr, "P(B|A)")
	if err != nil {
		return nil, err
	}
	pA, err := parseProbabilityRat(pAExpr, "P(A)")
	if err != nil {
		return nil, err
	}
	pB, err := parseProbabilityRat(pBExpr, "P(B)")
	if err != nil {
		return nil, err
	}
	if pB.Sign() == 0 {
		return nil, fmt.Errorf("P(B) must be nonzero for Bayes' formula")
	}
	joint := probMul(pBGivenA, pA)
	if joint.Cmp(pB) > 0 {
		return nil, fmt.Errorf("P(B|A)*P(A) must be <= P(B)")
	}
	return &probabilityBayesData{
		pBGivenA:  pBGivenA,
		pA:        pA,
		pB:        pB,
		joint:     joint,
		posterior: probQuo(joint, pB),
	}, nil
}

func totalProbabilityData(conditionalsExpr, partitionExpr string) (*probabilityTotalData, error) {
	conditionals, err := parseProbabilityRatVector(conditionalsExpr, "conditional probabilities")
	if err != nil {
		return nil, err
	}
	partition, err := parseProbabilityRatVector(partitionExpr, "partition probabilities")
	if err != nil {
		return nil, err
	}
	if len(conditionals) == 0 {
		return nil, fmt.Errorf("conditional probability list must be nonempty")
	}
	if len(conditionals) != len(partition) {
		return nil, fmt.Errorf("conditional and partition lists must have the same length")
	}
	branchProducts := make([]*big.Rat, len(conditionals))
	total := new(big.Rat)
	partitionSum := new(big.Rat)
	for i := range conditionals {
		branchProducts[i] = probMul(conditionals[i], partition[i])
		total.Add(total, branchProducts[i])
		partitionSum.Add(partitionSum, partition[i])
	}
	if !probEq(partitionSum, probOne) {
		return nil, fmt.Errorf("partition probabilities must sum to 1, got %s", ratExpr(partitionSum))
	}
	return &probabilityTotalData{
		conditionals:   conditionals,
		partition:      partition,
		branchProducts: branchProducts,
		partitionSum:   partitionSum,
		total:          total,
	}, nil
}

func parseJointAndEventProbability(pJointExpr, pEventExpr, jointName, eventName string) (*big.Rat, *big.Rat, error) {
	joint, err := parseProbabilityRat(pJointExpr, jointName)
	if err != nil {
		return nil, nil, err
	}
	event, err := parseProbabilityRat(pEventExpr, eventName)
	if err != nil {
		return nil, nil, err
	}
	if event.Sign() == 0 {
		return nil, nil, fmt.Errorf("%s must be nonzero", eventName)
	}
	if joint.Cmp(event) > 0 {
		return nil, nil, fmt.Errorf("%s must be <= %s", jointName, eventName)
	}
	return joint, event, nil
}

func parseProbabilityRatVector(raw, what string) ([]*big.Rat, error) {
	parts, err := parseBracketCSVList(raw)
	if err != nil {
		return nil, err
	}
	values := make([]*big.Rat, len(parts))
	for i, part := range parts {
		values[i], err = parseProbabilityRat(strings.TrimSpace(part), fmt.Sprintf("%s[%d]", what, i))
		if err != nil {
			return nil, err
		}
	}
	return values, nil
}

func parseProbabilityRat(raw, what string) (*big.Rat, error) {
	value, err := parseExactRationalStandalone(raw, what)
	if err != nil {
		return nil, err
	}
	if value.Cmp(probZero) < 0 || value.Cmp(probOne) > 0 {
		return nil, fmt.Errorf("%s must be in [0,1]", what)
	}
	return value, nil
}

func probAdd(a, b *big.Rat) *big.Rat {
	return new(big.Rat).Add(new(big.Rat).Set(a), b)
}

func probSub(a, b *big.Rat) *big.Rat {
	return new(big.Rat).Sub(new(big.Rat).Set(a), b)
}

func probMul(a, b *big.Rat) *big.Rat {
	return new(big.Rat).Mul(new(big.Rat).Set(a), b)
}

func probQuo(a, b *big.Rat) *big.Rat {
	return new(big.Rat).Quo(new(big.Rat).Set(a), b)
}

func probEq(a, b *big.Rat) bool {
	return a.Cmp(b) == 0
}
