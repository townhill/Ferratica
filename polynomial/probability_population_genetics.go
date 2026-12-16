package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

type genotypeTriple struct {
	homoDominant  *big.Rat
	heterozygote  *big.Rat
	homoRecessive *big.Rat
}

func HardyWeinbergTwoAlleleString(aaExpr, heteroExpr, aaRecessiveExpr string) (string, error) {
	initial, err := parseGenotypeTriple(aaExpr, heteroExpr, aaRecessiveExpr, "initial genotype")
	if err != nil {
		return "", err
	}
	p, q := genotypeTripleAlleleFrequencies(initial)
	equilibrium := hardyWeinbergTwoAlleleEquilibrium(p, q)
	return formatBlumFields(
		"initial_genotypes = [AA="+ratExpr(initial.homoDominant)+", Aa="+ratExpr(initial.heterozygote)+", aa="+ratExpr(initial.homoRecessive)+"]",
		"allele_frequencies = [A="+ratExpr(p)+", a="+ratExpr(q)+"]",
		"next_and_equilibrium_genotypes = [AA="+ratExpr(equilibrium.homoDominant)+", Aa="+ratExpr(equilibrium.heterozygote)+", aa="+ratExpr(equilibrium.homoRecessive)+"]",
		"formula = p=u+v, q=v+w, equilibrium=p^2:2pq:q^2 where Aa=2v",
		"source = M343 Book 5 lines 649-753",
	), nil
}

func HardyWeinbergThreeAlleleString(a11Expr, a12Expr, a13Expr, a22Expr, a23Expr, a33Expr string) (string, error) {
	probs, err := parseProbabilityRatVector("["+strings.Join([]string{a11Expr, a12Expr, a13Expr, a22Expr, a23Expr, a33Expr}, ",")+"]", "three-allele genotype probability")
	if err != nil {
		return "", err
	}
	if err := requireProbabilitySumOne(probs, "three-allele genotype probabilities"); err != nil {
		return "", err
	}
	b := probQuo(probs[1], big.NewRat(2, 1))
	c := probQuo(probs[2], big.NewRat(2, 1))
	e := probQuo(probs[4], big.NewRat(2, 1))
	p := probAdd(probAdd(probs[0], b), c)
	q := probAdd(probAdd(b, probs[3]), e)
	r := probAdd(probAdd(c, e), probs[5])
	equilibrium := []string{
		"A1A1=" + ratExpr(probMul(p, p)),
		"A1A2=" + ratExpr(probMul(big.NewRat(2, 1), probMul(p, q))),
		"A1A3=" + ratExpr(probMul(big.NewRat(2, 1), probMul(p, r))),
		"A2A2=" + ratExpr(probMul(q, q)),
		"A2A3=" + ratExpr(probMul(big.NewRat(2, 1), probMul(q, r))),
		"A3A3=" + ratExpr(probMul(r, r)),
	}
	return formatBlumFields(
		"initial_genotypes = [A1A1="+ratExpr(probs[0])+", A1A2="+ratExpr(probs[1])+", A1A3="+ratExpr(probs[2])+", A2A2="+ratExpr(probs[3])+", A2A3="+ratExpr(probs[4])+", A3A3="+ratExpr(probs[5])+"]",
		"allele_frequencies = [A1="+ratExpr(p)+", A2="+ratExpr(q)+", A3="+ratExpr(r)+"]",
		"next_and_equilibrium_genotypes = ["+strings.Join(equilibrium, ", ")+"]",
		"formula = p=a+b+c, q=b+d+e, r=c+e+f, equilibrium=p^2:2pq:2pr:q^2:2qr:r^2",
		"source = M343 Book 5 lines 950-968 and 6212-6238",
	), nil
}

func HardyWeinbergUnequalSexString(maleAAExpr, maleHeteroExpr, maleaaExpr, femaleAAExpr, femaleHeteroExpr, femaleaaExpr string) (string, error) {
	male, err := parseGenotypeTriple(maleAAExpr, maleHeteroExpr, maleaaExpr, "male initial genotype")
	if err != nil {
		return "", err
	}
	female, err := parseGenotypeTriple(femaleAAExpr, femaleHeteroExpr, femaleaaExpr, "female initial genotype")
	if err != nil {
		return "", err
	}
	pm, qm := genotypeTripleAlleleFrequencies(male)
	pf, qf := genotypeTripleAlleleFrequencies(female)
	offspring := unequalSexAutosomalGenotypes(pm, qm, pf, qf)
	jointMale := scaleGenotypeTriple(offspring, big.NewRat(1, 2))
	jointFemale := scaleGenotypeTriple(offspring, big.NewRat(1, 2))
	combinedP := probQuo(probAdd(pm, pf), big.NewRat(2, 1))
	combinedQ := probSub(probOne, combinedP)
	subsequent := hardyWeinbergTwoAlleleEquilibrium(combinedP, combinedQ)
	return formatBlumFields(
		"male_allele_frequencies = [A="+ratExpr(pm)+", a="+ratExpr(qm)+"]",
		"female_allele_frequencies = [A="+ratExpr(pf)+", a="+ratExpr(qf)+"]",
		"offspring_genotypes_conditional_on_sex = [AA="+ratExpr(offspring.homoDominant)+", Aa="+ratExpr(offspring.heterozygote)+", aa="+ratExpr(offspring.homoRecessive)+"]",
		"male_offspring_joint = [AA="+ratExpr(jointMale.homoDominant)+", Aa="+ratExpr(jointMale.heterozygote)+", aa="+ratExpr(jointMale.homoRecessive)+"]",
		"female_offspring_joint = [AA="+ratExpr(jointFemale.homoDominant)+", Aa="+ratExpr(jointFemale.heterozygote)+", aa="+ratExpr(jointFemale.homoRecessive)+"]",
		"subsequent_allele_frequency_A = "+ratExpr(combinedP),
		"second_and_subsequent_equilibrium = [AA="+ratExpr(subsequent.homoDominant)+", Aa="+ratExpr(subsequent.heterozygote)+", aa="+ratExpr(subsequent.homoRecessive)+"]",
		"formula = generation_1 conditional genotypes pm*pf : pm*qf+pf*qm : qm*qf; subsequent p=(pm+pf)/2",
		"source = M343 Book 5 lines 6240-6278",
	), nil
}

func SexLinkedGenerationString(femaleCCExpr, femaleHeteroExpr, femaleccExpr, maleCExpr, generationExpr string) (string, error) {
	female, err := parseGenotypeTriple(femaleCCExpr, femaleHeteroExpr, femaleccExpr, "female initial genotype")
	if err != nil {
		return "", err
	}
	maleC, err := parseProbabilityRat(maleCExpr, "male initial C allele probability")
	if err != nil {
		return "", err
	}
	generation, err := parseNonNegativeIntExprLocal(generationExpr, "sex-linked generation")
	if err != nil {
		return "", err
	}
	femaleC, _ := genotypeTripleAlleleFrequencies(female)
	maleCurrent := new(big.Rat).Set(maleC)
	femaleCurrent := new(big.Rat).Set(femaleC)
	var femaleGenotypes genotypeTriple
	if generation == 0 {
		femaleGenotypes = female
	} else {
		for step := 1; step <= generation; step++ {
			femaleGenotypes = sexLinkedFemaleGenotypes(maleCurrent, femaleCurrent)
			nextMale := new(big.Rat).Set(femaleCurrent)
			nextFemale := probQuo(probAdd(maleCurrent, femaleCurrent), big.NewRat(2, 1))
			maleCurrent = nextMale
			femaleCurrent = nextFemale
		}
	}
	maleRecessive := probSub(probOne, maleCurrent)
	femaleRecessive := probSub(probOne, femaleCurrent)
	difference := probSub(maleCurrent, femaleCurrent)
	return formatBlumFields(
		"generation = "+fmt.Sprint(generation),
		"male_allele_frequencies = [C="+ratExpr(maleCurrent)+", c="+ratExpr(maleRecessive)+"]",
		"female_allele_frequencies = [C="+ratExpr(femaleCurrent)+", c="+ratExpr(femaleRecessive)+"]",
		"female_genotypes = [CC="+ratExpr(femaleGenotypes.homoDominant)+", Cc="+ratExpr(femaleGenotypes.heterozygote)+", cc="+ratExpr(femaleGenotypes.homoRecessive)+"]",
		"male_minus_female_C_difference = "+ratExpr(difference),
		"recurrence = x_{n+1}=p_n, p_{n+1}=(x_n+p_n)/2; the sex difference changes sign and halves each generation",
		"source = M343 Book 5 lines 1136-1260",
	), nil
}

func SelfFertilizationGenerationString(generationExpr string) (string, error) {
	generation, err := parsePositiveIntExpr(generationExpr, "self-fertilization generation")
	if err != nil {
		return "", err
	}
	if generation < 2 {
		return "", fmt.Errorf("self-fertilization generation must be at least 2")
	}
	heterozygote := probQuo(probOne, new(big.Rat).SetInt(new(big.Int).Exp(big.NewInt(2), big.NewInt(int64(generation-1)), nil)))
	homo := probQuo(probSub(probOne, heterozygote), big.NewRat(2, 1))
	return formatBlumFields(
		"generation = F_"+fmt.Sprint(generation),
		"P(AA) = "+ratExpr(homo),
		"P(Aa) = "+ratExpr(heterozygote),
		"P(aa) = "+ratExpr(homo),
		"formula = P(Aa)=1/2^(n-1), P(AA)=P(aa)=1/2*(1-1/2^(n-1)) for F_n",
		"source = M343 Book 5 lines 6174-6210",
	), nil
}

func parseGenotypeTriple(homoDominantExpr, heterozygoteExpr, homoRecessiveExpr, what string) (genotypeTriple, error) {
	values := []string{homoDominantExpr, heterozygoteExpr, homoRecessiveExpr}
	probs, err := parseProbabilityRatVector("["+strings.Join(values, ",")+"]", what)
	if err != nil {
		return genotypeTriple{}, err
	}
	if err := requireProbabilitySumOne(probs, what); err != nil {
		return genotypeTriple{}, err
	}
	return genotypeTriple{homoDominant: probs[0], heterozygote: probs[1], homoRecessive: probs[2]}, nil
}

func requireProbabilitySumOne(probs []*big.Rat, what string) error {
	sum := big.NewRat(0, 1)
	for _, p := range probs {
		sum = probAdd(sum, p)
	}
	if !probEq(sum, probOne) {
		return fmt.Errorf("%s must sum to 1, got %s", what, ratExpr(sum))
	}
	return nil
}

func genotypeTripleAlleleFrequencies(g genotypeTriple) (*big.Rat, *big.Rat) {
	halfHetero := probQuo(g.heterozygote, big.NewRat(2, 1))
	p := probAdd(g.homoDominant, halfHetero)
	q := probAdd(halfHetero, g.homoRecessive)
	return p, q
}

func hardyWeinbergTwoAlleleEquilibrium(p, q *big.Rat) genotypeTriple {
	return genotypeTriple{
		homoDominant:  probMul(p, p),
		heterozygote:  probMul(big.NewRat(2, 1), probMul(p, q)),
		homoRecessive: probMul(q, q),
	}
}

func unequalSexAutosomalGenotypes(pm, qm, pf, qf *big.Rat) genotypeTriple {
	return genotypeTriple{
		homoDominant:  probMul(pm, pf),
		heterozygote:  probAdd(probMul(pm, qf), probMul(pf, qm)),
		homoRecessive: probMul(qm, qf),
	}
}

func scaleGenotypeTriple(g genotypeTriple, scale *big.Rat) genotypeTriple {
	return genotypeTriple{
		homoDominant:  probMul(g.homoDominant, scale),
		heterozygote:  probMul(g.heterozygote, scale),
		homoRecessive: probMul(g.homoRecessive, scale),
	}
}

func sexLinkedFemaleGenotypes(maleC, femaleC *big.Rat) genotypeTriple {
	maleRecessive := probSub(probOne, maleC)
	femaleRecessive := probSub(probOne, femaleC)
	return genotypeTriple{
		homoDominant:  probMul(maleC, femaleC),
		heterozygote:  probAdd(probMul(maleC, femaleRecessive), probMul(maleRecessive, femaleC)),
		homoRecessive: probMul(maleRecessive, femaleRecessive),
	}
}
