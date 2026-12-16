package polynomial

import (
	"strings"
	"testing"
)

func TestLinkageGametesFromBreggerEstimate(t *testing.T) {
	got, err := LinkageGametesString("CS", "cs", "123/403")
	if err != nil {
		t.Fatalf("LinkageGametesString returned error: %v", err)
	}
	for _, want := range []string{
		"phase = CS / cs",
		"parental_types = [CS, cs]",
		"recombinant_types = [Cs, cS]",
		"gamete_probabilities = [CS=140/403, cs=140/403, Cs=123/806, cS=123/806]",
		"formula = P(parental1)=P(parental2)=(1-r)/2, P(recombinant1)=P(recombinant2)=r/2",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in linkage gametes output:\n%s", want, got)
		}
	}
}

func TestLinkageRecombinantFractionBreggerBackcross(t *testing.T) {
	got, err := LinkageRecombinantFractionString("CS", "cs", "[CS,Cs,cS,cs]", "[147,65,58,133]")
	if err != nil {
		t.Fatalf("LinkageRecombinantFractionString returned error: %v", err)
	}
	for _, want := range []string{
		"observed_counts = [CS=147, cs=133, Cs=65, cS=58]",
		"total = 403",
		"parental_count = 280",
		"recombinant_count = 123",
		"recombinant_fraction_estimate = 123/403",
		"within_usual_linkage_range = true",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in recombinant fraction output:\n%s", want, got)
		}
	}
}

func TestLinkageBackcrossExpectedCounts(t *testing.T) {
	got, err := LinkageBackcrossExpectedString("CS", "cs", "123/403", "403")
	if err != nil {
		t.Fatalf("LinkageBackcrossExpectedString returned error: %v", err)
	}
	for _, want := range []string{
		"backcross = CS/cs x cs/cs",
		"phenotype_probabilities = [CS=140/403, cs=140/403, Cs=123/806, cS=123/806]",
		"expected_counts = [CS=140, cs=140, Cs=123/2, cS=123/2]",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in expected backcross output:\n%s", want, got)
		}
	}
}

func TestLinkageBackcrossCompareBreggerAndMendel(t *testing.T) {
	bregger, err := LinkageBackcrossCompareString("CS", "cs", "[CS,Cs,cS,cs]", "[147,65,58,133]")
	if err != nil {
		t.Fatalf("LinkageBackcrossCompareString Bregger returned error: %v", err)
	}
	for _, want := range []string{
		"observed_probabilities = [CS=147/403, cs=133/403, Cs=5/31, cS=58/403]",
		"independent_expected_counts = [CS=403/4, Cs=403/4, cS=403/4, cs=403/4]",
		"linked_recombinant_fraction_estimate = 123/403",
		"linked_expected_counts_at_r_hat = [CS=140, cs=140, Cs=123/2, cS=123/2]",
		"parental_minus_recombinant_count = 157",
		"model_relation = parental_excess_linkage_fit",
	} {
		if !strings.Contains(bregger, want) {
			t.Fatalf("expected %q in Bregger comparison output:\n%s", want, bregger)
		}
	}

	mendel, err := LinkageBackcrossCompareString("AC", "ac", "[AC,Ac,aC,ac]", "[55,51,49,52]")
	if err != nil {
		t.Fatalf("LinkageBackcrossCompareString Mendel returned error: %v", err)
	}
	for _, want := range []string{
		"total = 207",
		"linked_recombinant_fraction_estimate = 100/207",
		"parental_minus_recombinant_count = 7",
		"independent_expected_counts = [AC=207/4, Ac=207/4, aC=207/4, ac=207/4]",
	} {
		if !strings.Contains(mendel, want) {
			t.Fatalf("expected %q in Mendel comparison output:\n%s", want, mendel)
		}
	}
}

func TestLinkageRejectsInvalidFractionAndCounts(t *testing.T) {
	if _, err := LinkageGametesString("CS", "cs", "3/5"); err == nil {
		t.Fatalf("expected recombinant fraction > 1/2 to be rejected")
	}
	if _, err := LinkageRecombinantFractionString("CS", "cs", "[CS,Cs,cS,cs]", "[147,65,58,133/2]"); err == nil {
		t.Fatalf("expected non-integer count to be rejected")
	}
}
