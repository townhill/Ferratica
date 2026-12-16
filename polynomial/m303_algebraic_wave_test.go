package polynomial

import (
	"strings"
	"testing"
)

func TestM303Chapter16SetTopologyStrings(t *testing.T) {
	if got, err := ClosureString("(0, 1)"); err != nil || got != "[0, 1]" {
		t.Fatalf("ClosureString returned %q, %v; want [0, 1]", got, err)
	}
	if got, err := InteriorString("[0, 1]"); err != nil || got != "(0, 1)" {
		t.Fatalf("InteriorString returned %q, %v; want (0, 1)", got, err)
	}
	if got, err := BoundaryString("(0, 1)"); err != nil || got != "{0} U {1}" {
		t.Fatalf("BoundaryString returned %q, %v; want {0} U {1}", got, err)
	}
	if got, err := IsOpenSetString("(0, 1)"); err != nil || got != "true" {
		t.Fatalf("IsOpenSetString returned %q, %v; want true", got, err)
	}
	if got, err := IsClosedSetString("[0, 1]"); err != nil || got != "true" {
		t.Fatalf("IsClosedSetString returned %q, %v; want true", got, err)
	}
	if got, err := IsDenseString("Q"); err != nil || got != "true" {
		t.Fatalf("IsDenseString returned %q, %v; want true", got, err)
	}
	if got, err := IsNowhereDenseString("Z"); err != nil || got != "true" {
		t.Fatalf("IsNowhereDenseString returned %q, %v; want true", got, err)
	}
}

func TestM303Chapter17IdealAndQuotientStrings(t *testing.T) {
	if got, err := IdealGeneratedByString("Z", "[6, 10]"); err != nil || got != "<2>" {
		t.Fatalf("IdealGeneratedByString returned %q, %v; want <2>", got, err)
	}
	if got, err := IdealSumString("Q[x]", "[x^2-1]", "[x^2-x]"); err != nil || got != "<x - 1>" {
		t.Fatalf("IdealSumString returned %q, %v; want <x - 1>", got, err)
	}
	if got, err := IdealProductString("Q[x]", "[x-1]", "[x+1]"); err != nil || got != "<x^2 - 1>" {
		t.Fatalf("IdealProductString returned %q, %v; want <x^2 - 1>", got, err)
	}
	if got, err := PrincipalIdealGeneratorString("Q[x]", "[x^2-1, x^2-x]"); err != nil || got != "x - 1" {
		t.Fatalf("PrincipalIdealGeneratorString returned %q, %v; want x - 1", got, err)
	}
	if got, err := IdealMembershipString("Q[x]", "[x^2-1]", "x^3-x"); err != nil || !strings.HasPrefix(got, "true") {
		t.Fatalf("IdealMembershipString returned %q, %v; want true witness", got, err)
	}
	if got, err := QuotientRingDataString("Z", "[5]"); err != nil || !strings.Contains(got, "field = true") {
		t.Fatalf("QuotientRingDataString returned %q, %v; want field = true", got, err)
	}
	if got, err := CosetReduceString("Q[x]", "[x^2+1]", "x^3+x+1"); err != nil || got != "1" {
		t.Fatalf("CosetReduceString returned %q, %v; want 1", got, err)
	}
	if got, err := EvaluationHomDataString("x^2+1", "2"); err != nil || !strings.Contains(got, "kernel = <x - (2)>") || !strings.Contains(got, "value = 5") {
		t.Fatalf("EvaluationHomDataString returned %q, %v; want kernel/value data", got, err)
	}
	if got, err := IsPrimeIdealString("Q[x]", "[x^2+1]"); err != nil || !strings.HasPrefix(got, "true") {
		t.Fatalf("IsPrimeIdealString returned %q, %v; want true", got, err)
	}
	if got, err := IsMaximalIdealString("Q[x]", "[x^2+1]"); err != nil || !strings.HasPrefix(got, "true") {
		t.Fatalf("IsMaximalIdealString returned %q, %v; want true", got, err)
	}
	if got, err := PrimeIdealDataString("Q[x]", "[x^2+1]"); err != nil || !strings.Contains(got, "prime = true") || !strings.Contains(got, "maximal = true") {
		t.Fatalf("PrimeIdealDataString returned %q, %v; want prime/maximal data", got, err)
	}
}

func TestM303Chapter18FieldAndFiniteFieldStrings(t *testing.T) {
	if got, err := FieldCharacteristicString("Q[x]/<x^2+1>"); err != nil || got != "0" {
		t.Fatalf("FieldCharacteristicString returned %q, %v; want 0", got, err)
	}
	if got, err := PrimeFieldString("GF(3^2)"); err != nil || got != "GF(3)" {
		t.Fatalf("PrimeFieldString returned %q, %v; want GF(3)", got, err)
	}
	if got, err := ExtensionDegreeString("Q[x]/<x^2-2>", "Q"); err != nil || got != "2" {
		t.Fatalf("ExtensionDegreeString returned %q, %v; want 2", got, err)
	}
	if got, err := ExtensionBasisString("Q[x]/<x^3-2>", "Q"); err != nil || got != "[1, alpha, alpha^2]" {
		t.Fatalf("ExtensionBasisString returned %q, %v; want [1, alpha, alpha^2]", got, err)
	}
	if got, err := MinimalPolynomialString("sqrt(2)"); err != nil || got != "x^2 - 2" {
		t.Fatalf("MinimalPolynomialString returned %q, %v; want x^2 - 2", got, err)
	}
	if got, err := IsAlgebraicOverString("sqrt(2)", "Q"); err != nil || got != "true" {
		t.Fatalf("IsAlgebraicOverString returned %q, %v; want true", got, err)
	}
	if got, err := IsTranscendentalOverString("pi", "Q"); err != nil || got != "true" {
		t.Fatalf("IsTranscendentalOverString returned %q, %v; want true", got, err)
	}
	if got, err := QuotientFieldDataString("GF(3)", "x^2+1"); err != nil || !strings.Contains(got, "degree = 2") || !strings.Contains(got, "prime_field = GF(3)") {
		t.Fatalf("QuotientFieldDataString returned %q, %v; want quotient-field data", got, err)
	}
	if got, err := SplittingFieldDataString("x^2+1"); err != nil || !strings.Contains(got, "degree = 2") {
		t.Fatalf("SplittingFieldDataString returned %q, %v; want quadratic splitting-field data", got, err)
	}
	if got, err := FiniteFieldDataString("3", "2"); err != nil || !strings.Contains(got, "field = GF(9)") || !strings.Contains(got, "classification = unique up to isomorphism") {
		t.Fatalf("FiniteFieldDataString returned %q, %v; want GF(9) data", got, err)
	}
	if got, err := FiniteFieldIsomorphismDataString("GF(3^2)", "GF(3)[x]/<x^2+1>"); err != nil || !strings.Contains(got, "isomorphic = true") {
		t.Fatalf("FiniteFieldIsomorphismDataString returned %q, %v; want isomorphic = true", got, err)
	}
	if got, err := PrimitiveElementString("Q[x]/<x^2+1>"); err != nil || got != "alpha" {
		t.Fatalf("PrimitiveElementString returned %q, %v; want alpha", got, err)
	}
}

func TestM303Chapter18FractionAndCountabilityStrings(t *testing.T) {
	if got, err := FieldOfFractionsDataString("Q[x]"); err != nil || !strings.Contains(got, "field_of_fractions = Q(x)") {
		t.Fatalf("FieldOfFractionsDataString returned %q, %v; want Q(x)", got, err)
	}
	if got, err := FractionLowestTermsString("6", "8"); err != nil || got != "3/4" {
		t.Fatalf("FractionLowestTermsString returned %q, %v; want 3/4", got, err)
	}
	if got, err := PolyContentString("6*x^2 + 9*x"); err != nil || got != "3" {
		t.Fatalf("PolyContentString returned %q, %v; want 3", got, err)
	}
	if got, err := PrimitivePartString("6*x^2 + 9*x"); err != nil || got != "2*x^2 + 3*x" {
		t.Fatalf("PrimitivePartString returned %q, %v; want 2*x^2 + 3*x", got, err)
	}
	if got, err := IsCountableString("Q"); err != nil || got != "true" {
		t.Fatalf("IsCountableString returned %q, %v; want true", got, err)
	}
	if got, err := CardinalityClassString("(0,1)"); err != nil || got != "continuum" {
		t.Fatalf("CardinalityClassString returned %q, %v; want continuum", got, err)
	}
	if got, err := CountabilityDataString("Z"); err != nil || !strings.Contains(got, "class = countably_infinite") {
		t.Fatalf("CountabilityDataString returned %q, %v; want countably_infinite", got, err)
	}
}
