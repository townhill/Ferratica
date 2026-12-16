package polynomial

import (
	"strings"
	"testing"
)

func TestHardyWeinbergTwoAlleleEquilibrium(t *testing.T) {
	got, err := HardyWeinbergTwoAlleleString("0.65", "0.3", "0.05")
	if err != nil {
		t.Fatalf("HardyWeinbergTwoAlleleString returned error: %v", err)
	}
	for _, want := range []string{
		"allele_frequencies = [A=4/5, a=1/5]",
		"next_and_equilibrium_genotypes = [AA=16/25, Aa=8/25, aa=1/25]",
		"formula = p=u+v, q=v+w, equilibrium=p^2:2pq:q^2 where Aa=2v",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in Hardy-Weinberg two-allele output:\n%s", want, got)
		}
	}
}

func TestHardyWeinbergThreeAlleleEquilibrium(t *testing.T) {
	got, err := HardyWeinbergThreeAlleleString("0.1", "0.2", "0.2", "0.3", "0.1", "0.1")
	if err != nil {
		t.Fatalf("HardyWeinbergThreeAlleleString returned error: %v", err)
	}
	for _, want := range []string{
		"allele_frequencies = [A1=3/10, A2=9/20, A3=1/4]",
		"A1A1=9/100",
		"A1A2=27/100",
		"A1A3=3/20",
		"A2A2=81/400",
		"A2A3=9/40",
		"A3A3=1/16",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in Hardy-Weinberg three-allele output:\n%s", want, got)
		}
	}
}

func TestHardyWeinbergUnequalSexAutosomal(t *testing.T) {
	got, err := HardyWeinbergUnequalSexString("1", "0", "0", "0", "0", "1")
	if err != nil {
		t.Fatalf("HardyWeinbergUnequalSexString returned error: %v", err)
	}
	for _, want := range []string{
		"male_allele_frequencies = [A=1, a=0]",
		"female_allele_frequencies = [A=0, a=1]",
		"offspring_genotypes_conditional_on_sex = [AA=0, Aa=1, aa=0]",
		"subsequent_allele_frequency_A = 1/2",
		"second_and_subsequent_equilibrium = [AA=1/4, Aa=1/2, aa=1/4]",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in unequal-sex Hardy-Weinberg output:\n%s", want, got)
		}
	}
}

func TestSexLinkedGenerationRecurrence(t *testing.T) {
	got, err := SexLinkedGenerationString("1/4", "1/2", "1/4", "1", "2")
	if err != nil {
		t.Fatalf("SexLinkedGenerationString returned error: %v", err)
	}
	for _, want := range []string{
		"generation = 2",
		"male_allele_frequencies = [C=3/4, c=1/4]",
		"female_allele_frequencies = [C=5/8, c=3/8]",
		"female_genotypes = [CC=3/8, Cc=1/2, cc=1/8]",
		"male_minus_female_C_difference = 1/8",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in sex-linked recurrence output:\n%s", want, got)
		}
	}
}

func TestSelfFertilizationGeneration(t *testing.T) {
	got, err := SelfFertilizationGenerationString("4")
	if err != nil {
		t.Fatalf("SelfFertilizationGenerationString returned error: %v", err)
	}
	for _, want := range []string{
		"generation = F_4",
		"P(AA) = 7/16",
		"P(Aa) = 1/8",
		"P(aa) = 7/16",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in self-fertilization output:\n%s", want, got)
		}
	}
}
