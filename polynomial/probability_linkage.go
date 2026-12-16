package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

type linkageTwoLocusModel struct {
	parental1    string
	parental2    string
	recombinant1 string
	recombinant2 string
}

func LinkageGametesString(parental1, parental2, recombinantFractionExpr string) (string, error) {
	model, err := parseLinkageTwoLocusModel(parental1, parental2)
	if err != nil {
		return "", err
	}
	r, err := parseLinkageRecombinantFraction(recombinantFractionExpr)
	if err != nil {
		return "", err
	}
	dist := linkageGameteDistribution(model, r)
	return formatBlumFields(
		"phase = "+model.parental1+" / "+model.parental2,
		"recombinant_fraction = "+ratExpr(r),
		"parental_types = ["+model.parental1+", "+model.parental2+"]",
		"recombinant_types = ["+model.recombinant1+", "+model.recombinant2+"]",
		"gamete_probabilities = "+formatLinkageRatMap(model.formulaOrder(), dist),
		"formula = P(parental1)=P(parental2)=(1-r)/2, P(recombinant1)=P(recombinant2)=r/2",
		"source = M343 Book 5 lines 1306-1317 and figures 4.4-4.5",
	), nil
}

func LinkageBackcrossExpectedString(parental1, parental2, recombinantFractionExpr, totalExpr string) (string, error) {
	model, err := parseLinkageTwoLocusModel(parental1, parental2)
	if err != nil {
		return "", err
	}
	r, err := parseLinkageRecombinantFraction(recombinantFractionExpr)
	if err != nil {
		return "", err
	}
	total, err := parsePositiveRat(totalExpr, "backcross total count")
	if err != nil {
		return "", err
	}
	dist := linkageGameteDistribution(model, r)
	expected := scaleLinkageRatMap(dist, total)
	return formatBlumFields(
		"backcross = "+model.parental1+"/"+model.parental2+" x "+model.parental2+"/"+model.parental2,
		"total = "+ratExpr(total),
		"recombinant_fraction = "+ratExpr(r),
		"phenotype_probabilities = "+formatLinkageRatMap(model.formulaOrder(), dist),
		"expected_counts = "+formatLinkageRatMap(model.formulaOrder(), expected),
		"formula = in a double-recessive backcross, offspring phenotypes expose the heterozygote gamete type",
		"source = M343 Book 5 lines 1276-1296 and 1310-1317",
	), nil
}

func LinkageRecombinantFractionString(parental1, parental2, phenotypesExpr, countsExpr string) (string, error) {
	model, err := parseLinkageTwoLocusModel(parental1, parental2)
	if err != nil {
		return "", err
	}
	observed, total, err := parseLinkageObservedCounts(model, phenotypesExpr, countsExpr)
	if err != nil {
		return "", err
	}
	parentalCount := probAdd(observed[model.parental1], observed[model.parental2])
	recombinantCount := probAdd(observed[model.recombinant1], observed[model.recombinant2])
	rHat := probQuo(recombinantCount, total)
	return formatBlumFields(
		"phase = "+model.parental1+" / "+model.parental2,
		"observed_counts = "+formatLinkageRatMap(model.formulaOrder(), observed),
		"total = "+ratExpr(total),
		"parental_count = "+ratExpr(parentalCount),
		"recombinant_count = "+ratExpr(recombinantCount),
		"recombinant_fraction_estimate = "+ratExpr(rHat),
		"within_usual_linkage_range = "+fmt.Sprint(rHat.Cmp(big.NewRat(1, 2)) <= 0),
		"formula = r_hat = (count("+model.recombinant1+") + count("+model.recombinant2+")) / total",
		"source = M343 Book 5 lines 1290-1317",
	), nil
}

func LinkageBackcrossCompareString(parental1, parental2, phenotypesExpr, countsExpr string) (string, error) {
	model, err := parseLinkageTwoLocusModel(parental1, parental2)
	if err != nil {
		return "", err
	}
	observed, total, err := parseLinkageObservedCounts(model, phenotypesExpr, countsExpr)
	if err != nil {
		return "", err
	}
	parentalCount := probAdd(observed[model.parental1], observed[model.parental2])
	recombinantCount := probAdd(observed[model.recombinant1], observed[model.recombinant2])
	rHat := probQuo(recombinantCount, total)
	observedProbabilities := divideLinkageRatMap(observed, total)
	independentExpected := linkageUniformExpectedCounts(model, total)
	linkedExpected := linkageFittedExpectedCounts(model, parentalCount, recombinantCount)
	return formatBlumFields(
		"phase = "+model.parental1+" / "+model.parental2,
		"observed_counts = "+formatLinkageRatMap(model.formulaOrder(), observed),
		"total = "+ratExpr(total),
		"observed_probabilities = "+formatLinkageRatMap(model.formulaOrder(), observedProbabilities),
		"independent_model = r = 1/2 and probabilities all 1/4",
		"independent_expected_counts = "+formatLinkageRatMap(model.displayOrder(), independentExpected),
		"independent_chi_square_statistic = "+ratExpr(linkageChiSquare(observed, independentExpected, model.formulaOrder())),
		"linked_recombinant_fraction_estimate = "+ratExpr(rHat),
		"linked_expected_counts_at_r_hat = "+formatLinkageRatMap(model.formulaOrder(), linkedExpected),
		"linked_chi_square_statistic = "+ratExpr(linkageChiSquare(observed, linkedExpected, model.formulaOrder())),
		"parental_minus_recombinant_count = "+ratExpr(probSub(parentalCount, recombinantCount)),
		"model_relation = "+linkageModelRelation(rHat),
		"source = M343 Book 5 lines 1282-1317 and 1330-1343",
	), nil
}

func parseLinkageTwoLocusModel(parental1, parental2 string) (linkageTwoLocusModel, error) {
	p1 := mendelianCleanToken(parental1)
	p2 := mendelianCleanToken(parental2)
	r1 := []rune(p1)
	r2 := []rune(p2)
	if len(r1) != 2 || len(r2) != 2 {
		return linkageTwoLocusModel{}, fmt.Errorf("two-locus haplotypes must each contain exactly two allele symbols")
	}
	if r1[0] == r2[0] || r1[1] == r2[1] {
		return linkageTwoLocusModel{}, fmt.Errorf("parental haplotypes must differ at both loci")
	}
	model := linkageTwoLocusModel{
		parental1:    p1,
		parental2:    p2,
		recombinant1: string([]rune{r1[0], r2[1]}),
		recombinant2: string([]rune{r2[0], r1[1]}),
	}
	seen := map[string]bool{}
	for _, key := range model.formulaOrder() {
		if seen[key] {
			return linkageTwoLocusModel{}, fmt.Errorf("two-locus model must produce four distinct gamete types")
		}
		seen[key] = true
	}
	return model, nil
}

func parseLinkageRecombinantFraction(raw string) (*big.Rat, error) {
	r, err := parseProbabilityRat(raw, "recombinant fraction")
	if err != nil {
		return nil, err
	}
	if r.Cmp(big.NewRat(1, 2)) > 0 {
		return nil, fmt.Errorf("recombinant fraction must be in [0,1/2] for the two-locus linkage model")
	}
	return r, nil
}

func parseLinkageObservedCounts(model linkageTwoLocusModel, phenotypesExpr, countsExpr string) (map[string]*big.Rat, *big.Rat, error) {
	phenotypesRaw, err := parseBracketCSVList(phenotypesExpr)
	if err != nil {
		return nil, nil, err
	}
	counts, err := parseExactRatVector(countsExpr, "backcross count")
	if err != nil {
		return nil, nil, err
	}
	if len(phenotypesRaw) != len(counts) {
		return nil, nil, fmt.Errorf("phenotype and count lists must have the same length")
	}
	allowed := map[string]bool{}
	for _, phenotype := range model.formulaOrder() {
		allowed[phenotype] = true
	}
	observed := map[string]*big.Rat{}
	total := big.NewRat(0, 1)
	for i, raw := range phenotypesRaw {
		phenotype := mendelianCleanToken(raw)
		if !allowed[phenotype] {
			return nil, nil, fmt.Errorf("phenotype %q is not one of the model types %s", phenotype, strings.Join(model.formulaOrder(), ", "))
		}
		if _, ok := observed[phenotype]; ok {
			return nil, nil, fmt.Errorf("phenotype %q appears more than once", phenotype)
		}
		if counts[i].Sign() < 0 || !counts[i].IsInt() {
			return nil, nil, fmt.Errorf("backcross count for %s must be a nonnegative integer", phenotype)
		}
		observed[phenotype] = new(big.Rat).Set(counts[i])
		total = probAdd(total, counts[i])
	}
	for _, phenotype := range model.formulaOrder() {
		if _, ok := observed[phenotype]; !ok {
			return nil, nil, fmt.Errorf("missing phenotype %q", phenotype)
		}
	}
	if total.Sign() == 0 {
		return nil, nil, fmt.Errorf("backcross total count must be positive")
	}
	return observed, total, nil
}

func linkageGameteDistribution(model linkageTwoLocusModel, r *big.Rat) map[string]*big.Rat {
	parentalProb := probQuo(probSub(probOne, r), big.NewRat(2, 1))
	recombinantProb := probQuo(r, big.NewRat(2, 1))
	return map[string]*big.Rat{
		model.parental1:    parentalProb,
		model.parental2:    parentalProb,
		model.recombinant1: recombinantProb,
		model.recombinant2: recombinantProb,
	}
}

func scaleLinkageRatMap(values map[string]*big.Rat, scale *big.Rat) map[string]*big.Rat {
	out := map[string]*big.Rat{}
	for key, value := range values {
		out[key] = probMul(value, scale)
	}
	return out
}

func divideLinkageRatMap(values map[string]*big.Rat, denom *big.Rat) map[string]*big.Rat {
	out := map[string]*big.Rat{}
	for key, value := range values {
		out[key] = probQuo(value, denom)
	}
	return out
}

func linkageUniformExpectedCounts(model linkageTwoLocusModel, total *big.Rat) map[string]*big.Rat {
	expected := map[string]*big.Rat{}
	each := probQuo(total, big.NewRat(4, 1))
	for _, phenotype := range model.formulaOrder() {
		expected[phenotype] = each
	}
	return expected
}

func linkageFittedExpectedCounts(model linkageTwoLocusModel, parentalCount, recombinantCount *big.Rat) map[string]*big.Rat {
	parentalEach := probQuo(parentalCount, big.NewRat(2, 1))
	recombinantEach := probQuo(recombinantCount, big.NewRat(2, 1))
	return map[string]*big.Rat{
		model.parental1:    parentalEach,
		model.parental2:    parentalEach,
		model.recombinant1: recombinantEach,
		model.recombinant2: recombinantEach,
	}
}

func linkageChiSquare(observed, expected map[string]*big.Rat, order []string) *big.Rat {
	stat := big.NewRat(0, 1)
	for _, key := range order {
		exp := expected[key]
		if exp == nil || exp.Sign() == 0 {
			continue
		}
		diff := probSub(observed[key], exp)
		stat = probAdd(stat, probQuo(probMul(diff, diff), exp))
	}
	return stat
}

func linkageModelRelation(rHat *big.Rat) string {
	switch rHat.Cmp(big.NewRat(1, 2)) {
	case 0:
		return "independent_limit"
	case -1:
		return "parental_excess_linkage_fit"
	default:
		return "recombinant_excess_parental_phase_may_be_reversed_or_sampling_noise"
	}
}

func (m linkageTwoLocusModel) formulaOrder() []string {
	return []string{m.parental1, m.parental2, m.recombinant1, m.recombinant2}
}

func (m linkageTwoLocusModel) displayOrder() []string {
	order := []string{m.parental1, m.recombinant1, m.recombinant2, m.parental2}
	return order
}

func formatLinkageRatMap(order []string, values map[string]*big.Rat) string {
	parts := make([]string, len(order))
	for i, key := range order {
		parts[i] = key + "=" + ratExpr(values[key])
	}
	return "[" + strings.Join(parts, ", ") + "]"
}
