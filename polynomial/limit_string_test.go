package polynomial

import "testing"

func TestLimitString_RationalCancellation(t *testing.T) {
	got, err := LimitString("(x^2-1)/(x-1)", "x", "1")
	if err != nil {
		t.Fatalf("LimitString returned error: %v", err)
	}
	if got != "2" {
		t.Fatalf("limit((x^2-1)/(x-1), x, 1) = %q, want 2", got)
	}
}

func TestLimitString_TrigStandardSinMinusXOverX3(t *testing.T) {
	got, err := LimitString("(sin(x)-x)/x^3", "x", "0")
	if err != nil {
		t.Fatalf("LimitString returned error: %v", err)
	}
	if got != "-1/6" {
		t.Fatalf("limit((sin(x)-x)/x^3, x, 0) = %q, want -1/6", got)
	}
}

func TestLimitString_TrigStandardOneMinusCosOverX2(t *testing.T) {
	got, err := LimitString("(1-cos(x))/x^2", "x", "0")
	if err != nil {
		t.Fatalf("LimitString returned error: %v", err)
	}
	if got != "1/2" {
		t.Fatalf("limit((1-cos(x))/x^2, x, 0) = %q, want 1/2", got)
	}
}

func TestLimitString_RadicalConjugateFamily(t *testing.T) {
	got, err := LimitString("(sqrt(x+1)-1)/x", "x", "0")
	if err != nil {
		t.Fatalf("LimitString returned error: %v", err)
	}
	if got != "1/2" {
		t.Fatalf("limit((sqrt(x+1)-1)/x, x, 0) = %q, want 1/2", got)
	}
}

func TestLimitString_RationalInfinityDegreeRule(t *testing.T) {
	got, err := LimitString("(3*x^2+1)/(5*x^2-7)", "x", "inf")
	if err != nil {
		t.Fatalf("LimitString returned error: %v", err)
	}
	if got != "3/5" {
		t.Fatalf("limit((3*x^2+1)/(5*x^2-7), x, inf) = %q, want 3/5", got)
	}
}

func TestLimitString_InfinityDifferenceAsymptotic(t *testing.T) {
	got, err := LimitString("1/(x-1)-1/(x-2)", "x", "inf")
	if err != nil {
		t.Fatalf("LimitString returned error: %v", err)
	}
	if got != "0" {
		t.Fatalf("limit(1/(x-1)-1/(x-2), x, inf) = %q, want 0", got)
	}
}

func TestLimitString_OneSidedPole(t *testing.T) {
	right, err := LimitString("1/x", "x", "0", "+")
	if err != nil {
		t.Fatalf("LimitString right-sided returned error: %v", err)
	}
	if right != limitPositiveInfinity {
		t.Fatalf("limit(1/x, x, 0, +) = %q, want %q", right, limitPositiveInfinity)
	}

	left, err := LimitString("1/x", "x", "0", "-")
	if err != nil {
		t.Fatalf("LimitString left-sided returned error: %v", err)
	}
	if left != limitNegativeInfinity {
		t.Fatalf("limit(1/x, x, 0, -) = %q, want %q", left, limitNegativeInfinity)
	}

	twoSided, err := LimitString("1/x", "x", "0")
	if err != nil {
		t.Fatalf("LimitString two-sided returned error: %v", err)
	}
	if twoSided != limitDoesNotExist {
		t.Fatalf("limit(1/x, x, 0) = %q, want %q", twoSided, limitDoesNotExist)
	}
}

func TestLimitString_PowerIndeterminateOneToInfinity(t *testing.T) {
	got, err := LimitString("(1+x)^(1/x)", "x", "0")
	if err != nil {
		t.Fatalf("LimitString returned error: %v", err)
	}
	if got != "exp(1)" {
		t.Fatalf("limit((1+x)^(1/x), x, 0) = %q, want exp(1)", got)
	}
}

func TestLimitString_TrigStandardXMinusSinXOverX3(t *testing.T) {
	got, err := LimitString("(x-sin(x))/x^3", "x", "0")
	if err != nil {
		t.Fatalf("LimitString returned error: %v", err)
	}
	if got != "1/6" {
		t.Fatalf("limit((x-sin(x))/x^3, x, 0) = %q, want 1/6", got)
	}
}

func TestLimitString_PowerIndeterminateOneToInfinityAtInfinity(t *testing.T) {
	got, err := LimitString("(1+1/x)^x", "x", "inf")
	if err != nil {
		t.Fatalf("LimitString returned error: %v", err)
	}
	if got != "exp(1)" {
		t.Fatalf("limit((1+1/x)^x, x, inf) = %q, want exp(1)", got)
	}
}

func TestLimitString_InfinityUnknownSignLeadingCoefficient_IsUnresolved(t *testing.T) {
	cases := []string{
		"y*x",
		"-y*x",
		"y*x^3",
		"y*x^4",
	}
	for _, expr := range cases {
		got, err := LimitString(expr, "x", "inf")
		if err == nil {
			t.Fatalf("expected unresolved limit for %s, got %q", expr, got)
		}
	}
}

func TestLimitString_OneSidedUnknownSignPole_IsUnresolved(t *testing.T) {
	_, err := LimitString("y/x", "x", "0", "+")
	if err == nil {
		t.Fatalf("expected unresolved one-sided pole for symbolic sign")
	}
}

func TestLimitString_InfinityGrowthHierarchy_ExpDominatesPolynomial(t *testing.T) {
	got, err := LimitString("exp(x)/x", "x", "inf")
	if err != nil {
		t.Fatalf("LimitString returned error: %v", err)
	}
	if got != limitPositiveInfinity {
		t.Fatalf("limit(exp(x)/x, x, inf) = %q, want %q", got, limitPositiveInfinity)
	}
}

func TestLimitString_InfinityGrowthHierarchy_LogOverX_GoesToZero(t *testing.T) {
	got, err := LimitString("log(x)/x", "x", "inf")
	if err != nil {
		t.Fatalf("LimitString returned error: %v", err)
	}
	if got != "0" {
		t.Fatalf("limit(log(x)/x, x, inf) = %q, want 0", got)
	}
}

func TestLimitString_InfinityGrowthHierarchy_XTimesLogX_GoesToInfinity(t *testing.T) {
	got, err := LimitString("x*log(x)", "x", "inf")
	if err != nil {
		t.Fatalf("LimitString returned error: %v", err)
	}
	if got != limitPositiveInfinity {
		t.Fatalf("limit(x*log(x), x, inf) = %q, want %q", got, limitPositiveInfinity)
	}
}

func TestLimitString_OscillatorySinOneOverX_DoesNotExist(t *testing.T) {
	got, err := LimitString("sin(1/x)", "x", "0")
	if err != nil {
		t.Fatalf("LimitString returned error: %v", err)
	}
	if got != limitDoesNotExist {
		t.Fatalf("limit(sin(1/x), x, 0) = %q, want %q", got, limitDoesNotExist)
	}
}

func TestLimitString_Squeeze_XTimesSinOneOverX_GoesToZero(t *testing.T) {
	got, err := LimitString("x*sin(1/x)", "x", "0")
	if err != nil {
		t.Fatalf("LimitString returned error: %v", err)
	}
	if got != "0" {
		t.Fatalf("limit(x*sin(1/x), x, 0) = %q, want 0", got)
	}
}

func TestLimitString_Squeeze_SinOverXAtInfinity_GoesToZero(t *testing.T) {
	got, err := LimitString("sin(x)/x", "x", "inf")
	if err != nil {
		t.Fatalf("LimitString returned error: %v", err)
	}
	if got != "0" {
		t.Fatalf("limit(sin(x)/x, x, inf) = %q, want 0", got)
	}
}

func TestLimitString_ComplexSequenceObstruction_ZOverConjZ_AtZero(t *testing.T) {
	got, err := LimitString("z/conj(z)", "z", "0")
	if err != nil {
		t.Fatalf("LimitString returned error: %v", err)
	}
	if got != limitDoesNotExist {
		t.Fatalf("limit(z/conj(z), z, 0) = %q, want %q", got, limitDoesNotExist)
	}
}

func TestLimitString_ComplexSequenceObstruction_ZOverReZ_AtZero(t *testing.T) {
	got, err := LimitString("z/re(z)", "z", "0")
	if err != nil {
		t.Fatalf("LimitString returned error: %v", err)
	}
	if got != limitDoesNotExist {
		t.Fatalf("limit(z/re(z), z, 0) = %q, want %q", got, limitDoesNotExist)
	}
}

func TestLimitString_ComplexSequenceObstruction_OneOverZ_AtZero(t *testing.T) {
	got, err := LimitString("1/z", "z", "0")
	if err != nil {
		t.Fatalf("LimitString returned error: %v", err)
	}
	if got != limitDoesNotExist {
		t.Fatalf("limit(1/z, z, 0) = %q, want %q", got, limitDoesNotExist)
	}
}

func TestLimitString_ComplexSequenceObstruction_ShiftedZOverConjZ_AtI(t *testing.T) {
	got, err := LimitString("(z-i)/conj(z-i)", "z", "i")
	if err != nil {
		t.Fatalf("LimitString returned error: %v", err)
	}
	if got != limitDoesNotExist {
		t.Fatalf("limit((z-i)/conj(z-i), z, i) = %q, want %q", got, limitDoesNotExist)
	}
}

func TestLimitString_ComplexSequenceObstruction_ShiftedZOverConjZ_AtAffineComplexPoint(t *testing.T) {
	got, err := LimitString("(z-(1+i))/conj(z-(1+i))", "z", "1+i")
	if err != nil {
		t.Fatalf("LimitString returned error: %v", err)
	}
	if got != limitDoesNotExist {
		t.Fatalf("limit((z-(1+i))/conj(z-(1+i)), z, 1+i) = %q, want %q", got, limitDoesNotExist)
	}
}

func TestLimitString_ComplexRemovablePoleAtI(t *testing.T) {
	got, err := LimitString("(x^2+1)/(x-i)", "x", "i")
	if err != nil {
		t.Fatalf("LimitString returned error: %v", err)
	}
	if got != "2*i" {
		t.Fatalf("limit((x^2+1)/(x-i), x, i) = %q, want 2*i", got)
	}
}

func TestLimitStringNoSeriesFallback_ComplexRemovablePoleAtI(t *testing.T) {
	got, err := LimitStringNoSeriesFallback("(x^2+1)/(x-i)", "x", "i")
	if err != nil {
		t.Fatalf("LimitStringNoSeriesFallback returned error: %v", err)
	}
	if got != "2*i" {
		t.Fatalf("LimitStringNoSeriesFallback((x^2+1)/(x-i), x, i) = %q, want 2*i", got)
	}
}
