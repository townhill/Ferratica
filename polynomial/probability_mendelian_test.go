package polynomial

import (
	"strings"
	"testing"
)

func TestMendelianSingleCrossTable(t *testing.T) {
	got, err := MendelianSingleCrossString("Tt", "Tt", "T")
	if err != nil {
		t.Fatalf("MendelianSingleCrossString returned error: %v", err)
	}
	for _, want := range []string{
		"parents = Tt x Tt",
		"offspring_genotypes = [TT=1/4, Tt=1/2, tt=1/4]",
		"offspring_phenotypes = [T=3/4, t=1/4]",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in single-cross output:\n%s", want, got)
		}
	}

	backcross, err := MendelianSingleCrossString("Tt", "tt", "T>t")
	if err != nil {
		t.Fatalf("MendelianSingleCrossString backcross returned error: %v", err)
	}
	for _, want := range []string{
		"offspring_genotypes = [Tt=1/2, tt=1/2]",
		"offspring_phenotypes = [T=1/2, t=1/2]",
	} {
		if !strings.Contains(backcross, want) {
			t.Fatalf("expected %q in backcross output:\n%s", want, backcross)
		}
	}
}

func TestMendelianDistributionCrossAndPedigree(t *testing.T) {
	got, err := MendelianDistributionCrossString("[MM,MN]", "[1/2,1/2]", "[MN]", "[1]", "codominant")
	if err != nil {
		t.Fatalf("MendelianDistributionCrossString returned error: %v", err)
	}
	for _, want := range []string{
		"parent1_distribution = [MM=1/2, MN=1/2]",
		"offspring_genotypes = [MM=3/8, MN=1/2, NN=1/8]",
		"offspring_phenotypes = [MM=3/8, MN=1/2, NN=1/8]",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in distribution cross output:\n%s", want, got)
		}
	}

	joint, err := MendelianSiblingJointString("[MM,MN]", "[1/2,1/2]", "MN", "MM", "MM")
	if err != nil {
		t.Fatalf("MendelianSiblingJointString returned error: %v", err)
	}
	if !strings.Contains(joint, "joint_probability = 5/32") {
		t.Fatalf("expected Example 2.5 joint probability 5/32, got:\n%s", joint)
	}

	conditioned, err := MendelianConditionedSiblingString("[MM,MN]", "[1/2,1/2]", "MN", "MM", "MM")
	if err != nil {
		t.Fatalf("MendelianConditionedSiblingString returned error: %v", err)
	}
	for _, want := range []string{
		"evidence_probability = 3/8",
		"posterior_latent_parent_distribution = [MM=2/3, MN=1/3]",
		"target_probability_given_observed = 5/12",
	} {
		if !strings.Contains(conditioned, want) {
			t.Fatalf("expected %q in conditioned sibling output:\n%s", want, conditioned)
		}
	}
}

func TestMendelianIndependentAssortment(t *testing.T) {
	got, err := MendelianIndependentAssortmentString("AaCc", "AaCc", "AC")
	if err != nil {
		t.Fatalf("MendelianIndependentAssortmentString returned error: %v", err)
	}
	for _, want := range []string{
		"parent1_gametes = [AC=1/4, Ac=1/4, aC=1/4, ac=1/4]",
		"offspring_phenotypes = [AC=9/16, Ac=3/16, aC=3/16, ac=1/16]",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in independent-assortment output:\n%s", want, got)
		}
	}
}

func TestSexLinkedCrossAndConditioning(t *testing.T) {
	got, err := SexLinkedCrossString("C", "Cc")
	if err != nil {
		t.Fatalf("SexLinkedCrossString returned error: %v", err)
	}
	for _, want := range []string{
		"son_genotypes_conditional_on_son = [C=1/2, c=1/2]",
		"daughter_genotypes_conditional_on_daughter = [CC=1/2, Cc=1/2]",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in sex-linked cross output:\n%s", want, got)
		}
	}

	activity, err := SexLinkedCrossString("c", "CC")
	if err != nil {
		t.Fatalf("SexLinkedCrossString activity returned error: %v", err)
	}
	for _, want := range []string{
		"son_genotypes_conditional_on_son = [C=1]",
		"daughter_genotypes_conditional_on_daughter = [Cc=1]",
	} {
		if !strings.Contains(activity, want) {
			t.Fatalf("expected %q in Activity 4.1 output:\n%s", want, activity)
		}
	}

	conditioned, err := SexLinkedConditionedChildString("[CC,Cc]", "[1/2,1/2]", "c", "son", "c", "daughter", "Cc")
	if err != nil {
		t.Fatalf("SexLinkedConditionedChildString returned error: %v", err)
	}
	for _, want := range []string{
		"evidence_probability_conditional_on_sex = 1/4",
		"posterior_mother_distribution = [CC=0, Cc=1]",
		"target_probability_given_observed_and_sex = 1/2",
	} {
		if !strings.Contains(conditioned, want) {
			t.Fatalf("expected %q in sex-linked conditioned output:\n%s", want, conditioned)
		}
	}
}
