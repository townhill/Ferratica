package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
	"unicode/utf8"
)

type mendelianGenotypeDistribution map[string]*big.Rat

type mendelianParentDistribution struct {
	genotypes     []string
	probabilities []*big.Rat
}

func MendelianSingleCrossString(parent1, parent2, dominance string) (string, error) {
	dist, err := mendelianCrossGenotypes(parent1, parent2)
	if err != nil {
		return "", err
	}
	phenotypes, err := mendelianPhenotypeDistribution(dist, dominance)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"parents = "+mendelianCleanToken(parent1)+" x "+mendelianCleanToken(parent2),
		"offspring_genotypes = "+formatMendelianRatMap(dist),
		"offspring_phenotypes = "+formatMendelianRatMap(phenotypes),
		"dominance = "+mendelianDominanceDescription(dominance),
		"formula = Mendel first law: each parental allele at a locus is transmitted with probability 1/2",
		"source = M343 Book 5 lines 360-438 and figures 2.1-2.2",
	), nil
}

func MendelianDistributionCrossString(parent1GenotypesExpr, parent1ProbabilitiesExpr, parent2GenotypesExpr, parent2ProbabilitiesExpr, dominance string) (string, error) {
	parent1, err := parseMendelianParentDistribution(parent1GenotypesExpr, parent1ProbabilitiesExpr, "parent1")
	if err != nil {
		return "", err
	}
	parent2, err := parseMendelianParentDistribution(parent2GenotypesExpr, parent2ProbabilitiesExpr, "parent2")
	if err != nil {
		return "", err
	}
	dist, err := mendelianDistributionCrossGenotypes(parent1, parent2)
	if err != nil {
		return "", err
	}
	phenotypes, err := mendelianPhenotypeDistribution(dist, dominance)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"parent1_distribution = "+formatMendelianParentDistribution(parent1),
		"parent2_distribution = "+formatMendelianParentDistribution(parent2),
		"offspring_genotypes = "+formatMendelianRatMap(dist),
		"offspring_phenotypes = "+formatMendelianRatMap(phenotypes),
		"dominance = "+mendelianDominanceDescription(dominance),
		"formula = total probability over the parental genotype distributions",
		"source = M343 Book 5 lines 455-510",
	), nil
}

func MendelianSiblingJointString(parentOptionsExpr, parentProbabilitiesExpr, fixedParent, child1, child2 string) (string, error) {
	parent, err := parseMendelianParentDistribution(parentOptionsExpr, parentProbabilitiesExpr, "latent parent")
	if err != nil {
		return "", err
	}
	child1 = mendelianCleanToken(child1)
	child2 = mendelianCleanToken(child2)
	joint := big.NewRat(0, 1)
	branches := make([]string, 0, len(parent.genotypes))
	for i, option := range parent.genotypes {
		dist, err := mendelianCrossGenotypes(option, fixedParent)
		if err != nil {
			return "", err
		}
		p1 := mendelianRatMapValue(dist, child1)
		p2 := mendelianRatMapValue(dist, child2)
		branch := probMul(parent.probabilities[i], probMul(p1, p2))
		joint = probAdd(joint, branch)
		branches = append(branches, option+":"+ratExpr(branch))
	}
	return formatBlumFields(
		"latent_parent_distribution = "+formatMendelianParentDistribution(parent),
		"fixed_parent = "+mendelianCleanToken(fixedParent),
		"child_events = ["+child1+", "+child2+"]",
		"branch_contributions = ["+strings.Join(branches, ", ")+"]",
		"joint_probability = "+ratExpr(joint),
		"formula = sum_i P(C_i)P(child1|C_i)P(child2|C_i)",
		"source = M343 Book 5 lines 455-510",
	), nil
}

func MendelianConditionedSiblingString(parentOptionsExpr, parentProbabilitiesExpr, fixedParent, observedChild, targetChild string) (string, error) {
	parent, err := parseMendelianParentDistribution(parentOptionsExpr, parentProbabilitiesExpr, "latent parent")
	if err != nil {
		return "", err
	}
	observedChild = mendelianCleanToken(observedChild)
	targetChild = mendelianCleanToken(targetChild)
	weights := make([]*big.Rat, len(parent.genotypes))
	evidence := big.NewRat(0, 1)
	for i, option := range parent.genotypes {
		dist, err := mendelianCrossGenotypes(option, fixedParent)
		if err != nil {
			return "", err
		}
		weights[i] = probMul(parent.probabilities[i], mendelianRatMapValue(dist, observedChild))
		evidence = probAdd(evidence, weights[i])
	}
	if evidence.Sign() == 0 {
		return "", fmt.Errorf("observed child genotype %q has zero probability under the latent-parent model", observedChild)
	}
	posterior := make([]*big.Rat, len(weights))
	targetProbability := big.NewRat(0, 1)
	for i, option := range parent.genotypes {
		posterior[i] = probQuo(weights[i], evidence)
		dist, err := mendelianCrossGenotypes(option, fixedParent)
		if err != nil {
			return "", err
		}
		targetProbability = probAdd(targetProbability, probMul(posterior[i], mendelianRatMapValue(dist, targetChild)))
	}
	return formatBlumFields(
		"prior_latent_parent_distribution = "+formatMendelianParentDistribution(parent),
		"fixed_parent = "+mendelianCleanToken(fixedParent),
		"observed_child = "+observedChild,
		"evidence_probability = "+ratExpr(evidence),
		"posterior_latent_parent_distribution = "+formatMendelianDistributionWithProbabilities(parent.genotypes, posterior),
		"target_child = "+targetChild,
		"target_probability_given_observed = "+ratExpr(targetProbability),
		"formula = Bayes posterior over latent parent genotypes, then total probability for the target child",
		"source = M343 Book 5 lines 455-510 and 1127-1134",
	), nil
}

func MendelianIndependentAssortmentString(parent1, parent2, dominantAlleles string) (string, error) {
	parent1 = mendelianCleanToken(parent1)
	parent2 = mendelianCleanToken(parent2)
	dominantAlleles = mendelianCleanToken(dominantAlleles)
	loci1, err := splitMendelianOneRuneLoci(parent1)
	if err != nil {
		return "", err
	}
	loci2, err := splitMendelianOneRuneLoci(parent2)
	if err != nil {
		return "", err
	}
	dominants := []rune(dominantAlleles)
	if len(loci1) != len(loci2) {
		return "", fmt.Errorf("parents must contain the same number of loci")
	}
	if len(dominants) != len(loci1) {
		return "", fmt.Errorf("dominant allele string must contain one allele per locus")
	}
	gametes1 := mendelianMultilocusGametes(loci1)
	gametes2 := mendelianMultilocusGametes(loci2)
	genotypes := mendelianGenotypeDistribution{}
	phenotypes := mendelianGenotypeDistribution{}
	for g1, p1 := range gametes1 {
		for g2, p2 := range gametes2 {
			p := probMul(p1, p2)
			genotype, phenotype := mendelianMultilocusOffspring(g1, g2, dominants)
			mendelianAddRat(genotypes, genotype, p)
			mendelianAddRat(phenotypes, phenotype, p)
		}
	}
	return formatBlumFields(
		"parents = "+parent1+" x "+parent2,
		"parent1_gametes = "+formatMendelianRatMap(gametes1),
		"parent2_gametes = "+formatMendelianRatMap(gametes2),
		"offspring_genotypes = "+formatMendelianRatMap(genotypes),
		"offspring_phenotypes = "+formatMendelianRatMap(phenotypes),
		"formula = Mendel second law: alleles at distinct loci assort independently",
		"source = M343 Book 5 lines 523-581 and table 2.3",
	), nil
}

func SexLinkedCrossString(fatherAllele, motherGenotype string) (string, error) {
	fatherAllele = mendelianCleanToken(fatherAllele)
	if utf8.RuneCountInString(fatherAllele) != 1 {
		return "", fmt.Errorf("father allele must be a single allele token")
	}
	motherGametes, err := mendelianGameteDistribution(motherGenotype)
	if err != nil {
		return "", err
	}
	sons := mendelianGenotypeDistribution{}
	daughters := mendelianGenotypeDistribution{}
	for maternalAllele, p := range motherGametes {
		mendelianAddRat(sons, maternalAllele, p)
		mendelianAddRat(daughters, normalizeMendelianGenotype(fatherAllele, maternalAllele), p)
	}
	return formatBlumFields(
		"father_X_allele = "+fatherAllele,
		"mother_genotype = "+mendelianCleanToken(motherGenotype),
		"son_genotypes_conditional_on_son = "+formatMendelianRatMap(sons),
		"daughter_genotypes_conditional_on_daughter = "+formatMendelianRatMap(daughters),
		"formula = sons inherit their X allele from the mother; daughters inherit the father's X allele and one maternal X allele",
		"source = M343 Book 5 lines 1098-1134 and figure 4.3",
	), nil
}

func SexLinkedConditionedChildString(motherOptionsExpr, motherProbabilitiesExpr, fatherAllele, observedSex, observedGenotype, targetSex, targetGenotype string) (string, error) {
	mothers, err := parseMendelianParentDistribution(motherOptionsExpr, motherProbabilitiesExpr, "mother")
	if err != nil {
		return "", err
	}
	fatherAllele = mendelianCleanToken(fatherAllele)
	observedSex = normalizeMendelianSex(observedSex)
	targetSex = normalizeMendelianSex(targetSex)
	observedGenotype = mendelianCleanToken(observedGenotype)
	targetGenotype = mendelianCleanToken(targetGenotype)
	weights := make([]*big.Rat, len(mothers.genotypes))
	evidence := big.NewRat(0, 1)
	for i, mother := range mothers.genotypes {
		dist, err := sexLinkedDistributionForSex(fatherAllele, mother, observedSex)
		if err != nil {
			return "", err
		}
		weights[i] = probMul(mothers.probabilities[i], mendelianRatMapValue(dist, observedGenotype))
		evidence = probAdd(evidence, weights[i])
	}
	if evidence.Sign() == 0 {
		return "", fmt.Errorf("observed %s genotype %q has zero probability under the mother distribution", observedSex, observedGenotype)
	}
	posterior := make([]*big.Rat, len(weights))
	targetProbability := big.NewRat(0, 1)
	for i, mother := range mothers.genotypes {
		posterior[i] = probQuo(weights[i], evidence)
		dist, err := sexLinkedDistributionForSex(fatherAllele, mother, targetSex)
		if err != nil {
			return "", err
		}
		targetProbability = probAdd(targetProbability, probMul(posterior[i], mendelianRatMapValue(dist, targetGenotype)))
	}
	return formatBlumFields(
		"prior_mother_distribution = "+formatMendelianParentDistribution(mothers),
		"father_X_allele = "+fatherAllele,
		"observed_child = "+observedSex+":"+observedGenotype,
		"evidence_probability_conditional_on_sex = "+ratExpr(evidence),
		"posterior_mother_distribution = "+formatMendelianDistributionWithProbabilities(mothers.genotypes, posterior),
		"target_child = "+targetSex+":"+targetGenotype,
		"target_probability_given_observed_and_sex = "+ratExpr(targetProbability),
		"formula = Bayes posterior over possible mother genotypes, using X-linked child distributions conditional on declared sex",
		"source = M343 Book 5 lines 1098-1134",
	), nil
}

func parseMendelianParentDistribution(genotypesExpr, probabilitiesExpr, what string) (mendelianParentDistribution, error) {
	rawGenotypes, err := parseBracketCSVList(genotypesExpr)
	if err != nil {
		return mendelianParentDistribution{}, err
	}
	probabilities, err := parseProbabilityRatVector(probabilitiesExpr, what+" probability")
	if err != nil {
		return mendelianParentDistribution{}, err
	}
	if len(rawGenotypes) != len(probabilities) {
		return mendelianParentDistribution{}, fmt.Errorf("%s genotypes and probabilities must have the same length", what)
	}
	if len(rawGenotypes) == 0 {
		return mendelianParentDistribution{}, fmt.Errorf("%s distribution must be nonempty", what)
	}
	if err := requireProbabilitySumOne(probabilities, what+" probabilities"); err != nil {
		return mendelianParentDistribution{}, err
	}
	genotypes := make([]string, len(rawGenotypes))
	for i, genotype := range rawGenotypes {
		parsed, err := parseMendelianGenotype(genotype)
		if err != nil {
			return mendelianParentDistribution{}, fmt.Errorf("%s genotype[%d]: %w", what, i, err)
		}
		genotypes[i] = normalizeMendelianGenotype(parsed[0], parsed[1])
	}
	return mendelianParentDistribution{genotypes: genotypes, probabilities: probabilities}, nil
}

func mendelianDistributionCrossGenotypes(parent1, parent2 mendelianParentDistribution) (mendelianGenotypeDistribution, error) {
	total := mendelianGenotypeDistribution{}
	for i, genotype1 := range parent1.genotypes {
		for j, genotype2 := range parent2.genotypes {
			childDist, err := mendelianCrossGenotypes(genotype1, genotype2)
			if err != nil {
				return nil, err
			}
			parentWeight := probMul(parent1.probabilities[i], parent2.probabilities[j])
			for child, p := range childDist {
				mendelianAddRat(total, child, probMul(parentWeight, p))
			}
		}
	}
	return total, nil
}

func mendelianCrossGenotypes(parent1, parent2 string) (mendelianGenotypeDistribution, error) {
	gametes1, err := mendelianGameteDistribution(parent1)
	if err != nil {
		return nil, err
	}
	gametes2, err := mendelianGameteDistribution(parent2)
	if err != nil {
		return nil, err
	}
	dist := mendelianGenotypeDistribution{}
	for allele1, p1 := range gametes1 {
		for allele2, p2 := range gametes2 {
			mendelianAddRat(dist, normalizeMendelianGenotype(allele1, allele2), probMul(p1, p2))
		}
	}
	return dist, nil
}

func mendelianGameteDistribution(genotype string) (mendelianGenotypeDistribution, error) {
	alleles, err := parseMendelianGenotype(genotype)
	if err != nil {
		return nil, err
	}
	dist := mendelianGenotypeDistribution{}
	mendelianAddRat(dist, alleles[0], big.NewRat(1, 2))
	mendelianAddRat(dist, alleles[1], big.NewRat(1, 2))
	return dist, nil
}

func parseMendelianGenotype(genotype string) ([2]string, error) {
	clean := mendelianCleanToken(genotype)
	if clean == "" {
		return [2]string{}, fmt.Errorf("genotype must be nonempty")
	}
	if strings.Contains(clean, "/") {
		parts := strings.Split(clean, "/")
		if len(parts) != 2 || parts[0] == "" || parts[1] == "" {
			return [2]string{}, fmt.Errorf("slash-delimited genotype %q must have exactly two allele tokens", clean)
		}
		return [2]string{parts[0], parts[1]}, nil
	}
	runes := []rune(clean)
	if len(runes) != 2 {
		return [2]string{}, fmt.Errorf("genotype %q must contain two one-character alleles or use allele1/allele2 notation", clean)
	}
	return [2]string{string(runes[0]), string(runes[1])}, nil
}

func mendelianPhenotypeDistribution(genotypes mendelianGenotypeDistribution, dominance string) (mendelianGenotypeDistribution, error) {
	dominance = mendelianCleanToken(dominance)
	phenotypes := mendelianGenotypeDistribution{}
	if dominance == "" || strings.EqualFold(dominance, "codominant") || strings.EqualFold(dominance, "co") || strings.EqualFold(dominance, "none") {
		for genotype, p := range genotypes {
			mendelianAddRat(phenotypes, genotype, p)
		}
		return phenotypes, nil
	}
	dominant, err := parseDominantAlleleToken(dominance)
	if err != nil {
		return nil, err
	}
	for genotype, p := range genotypes {
		alleles, err := parseMendelianGenotype(genotype)
		if err != nil {
			return nil, err
		}
		phenotype := dominant
		if alleles[0] != dominant && alleles[1] != dominant {
			phenotype = alleles[0]
		}
		mendelianAddRat(phenotypes, phenotype, p)
	}
	return phenotypes, nil
}

func parseDominantAlleleToken(dominance string) (string, error) {
	if strings.Contains(dominance, ">") {
		parts := strings.Split(dominance, ">")
		if len(parts) != 2 || parts[0] == "" {
			return "", fmt.Errorf("dominance map %q must look like A>a or a single dominant allele", dominance)
		}
		return parts[0], nil
	}
	return dominance, nil
}

func mendelianDominanceDescription(dominance string) string {
	clean := mendelianCleanToken(dominance)
	if clean == "" || strings.EqualFold(clean, "codominant") || strings.EqualFold(clean, "co") || strings.EqualFold(clean, "none") {
		return "codominant/no dominance aggregation"
	}
	if strings.Contains(clean, ">") {
		return clean
	}
	return clean + " dominant"
}

func splitMendelianOneRuneLoci(parent string) ([][2]rune, error) {
	runes := []rune(parent)
	if len(runes) == 0 || len(runes)%2 != 0 {
		return nil, fmt.Errorf("multilocus genotype %q must contain two one-character alleles per locus", parent)
	}
	loci := make([][2]rune, len(runes)/2)
	for i := range loci {
		loci[i] = [2]rune{runes[2*i], runes[2*i+1]}
	}
	return loci, nil
}

func mendelianMultilocusGametes(loci [][2]rune) mendelianGenotypeDistribution {
	dist := mendelianGenotypeDistribution{"": big.NewRat(1, 1)}
	for _, locus := range loci {
		next := mendelianGenotypeDistribution{}
		for prefix, p := range dist {
			mendelianAddRat(next, prefix+string(locus[0]), probMul(p, big.NewRat(1, 2)))
			mendelianAddRat(next, prefix+string(locus[1]), probMul(p, big.NewRat(1, 2)))
		}
		dist = next
	}
	return dist
}

func mendelianMultilocusOffspring(gamete1, gamete2 string, dominants []rune) (string, string) {
	g1 := []rune(gamete1)
	g2 := []rune(gamete2)
	genotype := strings.Builder{}
	phenotype := strings.Builder{}
	for i := range dominants {
		a := string(g1[i])
		b := string(g2[i])
		genotype.WriteString(normalizeMendelianGenotype(a, b))
		if g1[i] == dominants[i] || g2[i] == dominants[i] {
			phenotype.WriteRune(dominants[i])
		} else {
			if string(g1[i]) <= string(g2[i]) {
				phenotype.WriteRune(g1[i])
			} else {
				phenotype.WriteRune(g2[i])
			}
		}
	}
	return genotype.String(), phenotype.String()
}

func sexLinkedDistributionForSex(fatherAllele, motherGenotype, sex string) (mendelianGenotypeDistribution, error) {
	fatherAllele = mendelianCleanToken(fatherAllele)
	motherGametes, err := mendelianGameteDistribution(motherGenotype)
	if err != nil {
		return nil, err
	}
	dist := mendelianGenotypeDistribution{}
	for maternalAllele, p := range motherGametes {
		switch sex {
		case "son":
			mendelianAddRat(dist, maternalAllele, p)
		case "daughter":
			mendelianAddRat(dist, normalizeMendelianGenotype(fatherAllele, maternalAllele), p)
		default:
			return nil, fmt.Errorf("sex must be son/male or daughter/female")
		}
	}
	return dist, nil
}

func normalizeMendelianSex(sex string) string {
	switch strings.ToLower(strings.TrimSpace(sex)) {
	case "son", "male", "m", "boy":
		return "son"
	case "daughter", "female", "f", "girl":
		return "daughter"
	default:
		return strings.ToLower(strings.TrimSpace(sex))
	}
}

func normalizeMendelianGenotype(a, b string) string {
	a = mendelianCleanToken(a)
	b = mendelianCleanToken(b)
	if a > b {
		a, b = b, a
	}
	if utf8.RuneCountInString(a) == 1 && utf8.RuneCountInString(b) == 1 {
		return a + b
	}
	return a + "/" + b
}

func mendelianRatMapValue(dist mendelianGenotypeDistribution, key string) *big.Rat {
	clean := mendelianCleanToken(key)
	if alleles, err := parseMendelianGenotype(clean); err == nil {
		clean = normalizeMendelianGenotype(alleles[0], alleles[1])
	}
	if p, ok := dist[clean]; ok {
		return new(big.Rat).Set(p)
	}
	return big.NewRat(0, 1)
}

func mendelianAddRat(dist mendelianGenotypeDistribution, key string, value *big.Rat) {
	if current, ok := dist[key]; ok {
		dist[key] = probAdd(current, value)
		return
	}
	dist[key] = new(big.Rat).Set(value)
}

func formatMendelianRatMap(dist mendelianGenotypeDistribution) string {
	keys := make([]string, 0, len(dist))
	for key, value := range dist {
		if value.Sign() != 0 {
			keys = append(keys, key)
		}
	}
	sort.Strings(keys)
	parts := make([]string, len(keys))
	for i, key := range keys {
		parts[i] = key + "=" + ratExpr(dist[key])
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func formatMendelianParentDistribution(parent mendelianParentDistribution) string {
	return formatMendelianDistributionWithProbabilities(parent.genotypes, parent.probabilities)
}

func formatMendelianDistributionWithProbabilities(genotypes []string, probabilities []*big.Rat) string {
	parts := make([]string, len(genotypes))
	for i := range genotypes {
		parts[i] = genotypes[i] + "=" + ratExpr(probabilities[i])
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func mendelianCleanToken(raw string) string {
	clean := strings.TrimSpace(raw)
	clean = strings.Trim(clean, "\"'`")
	clean = strings.ReplaceAll(clean, " ", "")
	return clean
}
