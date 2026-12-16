package polynomial

import (
	"math"
	"math/cmplx"
	"testing"
)

// The verifier's root separation is relative to the root scale (rootsum_robust_roots.go, step 6).
//
// RUBI 1.3.1 (batch 09): the log part of 1/(x^2*(216+108*x^2+324*x^3+18*x^4+x^6)) prints as a sum
// over the roots of a sextic whose roots have |z| between 2.6e-9 and 1.4e-8, pairwise about 3e-9
// apart. The absolute rule rsMinRootSeparatio*max(1, max|z|) declined every binding, so the
// comparison read DIFFER for a correct answer. A repeated root still declines.
func TestRsRecoverRootsTinyWellSeparatedRoots(t *testing.T) {
	const sextic = "Σ_{z: -1594001683946413330255577088*z^6 - 3791612026460331638784*z^4 + 8643672699589509120*z^3 + 10942820851968*z^2 + 839808*z + 1 = 0} z*log(x - z)"
	_, blocks, err := extractNumericRootSums(sextic)
	if err != nil || len(blocks) != 1 {
		t.Fatalf("extract: %v", err)
	}
	r64, _, ok := rsRecoverRoots(blocks[0], nil, "x")
	if !ok || len(r64) != 6 {
		t.Fatalf("tiny well-separated roots not recovered: ok=%v n=%d", ok, len(r64))
	}
	maxAbs, minSep := 0.0, math.Inf(1)
	for i, z := range r64 {
		if a := cmplx.Abs(z); a > maxAbs {
			maxAbs = a
		}
		for j := i + 1; j < len(r64); j++ {
			if d := cmplx.Abs(z - r64[j]); d < minSep {
				minSep = d
			}
		}
	}
	t.Logf("roots %v: scale %.3e, closest pair %.3e apart", r64, maxAbs, minSep)
	if minSep >= rsMinRootSeparatio {
		t.Fatalf("closest pair %.3e apart: the absolute rule would not have refused this block", minSep)
	}
	if minSep < rsMinRootSeparatio*maxAbs {
		t.Fatalf("closest pair %.3e apart against scale %.3e: the relative rule must refuse this too", minSep, maxAbs)
	}
	for _, c := range []struct {
		name string
		src  string
		want bool
	}{
		{"repeated zero root", "Σ_{z: z^2 = 0} z*log(x + z + 2)", false},
		{"repeated zero root with a tiny leading coefficient", "Σ_{z: z^3/1000000000000 = 0} z*log(x + z + 2)", false},
		{"double root away from zero", "Σ_{z: z^2 - 2*z + 1 = 0} z*log(x + z + 2)", false},
		{"tiny distinct roots", "Σ_{z: z^2 - 1/10000000000000 = 0} z*log(x + z + 2)", true},
		{"one zero root", "Σ_{z: z^4 + z = 0} z*log(x + z + 2)", true},
		{"tiny roots of different scales", "Σ_{z: (z - 1/1000000000)*(z - 2/1000000000)*(z - 1/100000000) = 0} z*log(x + z + 2)", true},
	} {
		_, blocks, err := extractNumericRootSums(c.src)
		if err != nil || len(blocks) != 1 {
			t.Fatalf("%s: extract: %v", c.name, err)
		}
		_, _, ok := rsRecoverRoots(blocks[0], nil, "x")
		if ok != c.want {
			t.Errorf("%s: recovered=%v, want %v", c.name, ok, c.want)
		}
	}
}

// The four RUBI 1.3.1 rows whose root sums the absolute rule refused, compared as the harness does.
func TestRubiRationalSexticRootSumsCompareEqual(t *testing.T) {
	for _, tc := range []struct{ integrand, expected string }{
		{"1/(x^2*(216+108*x^2+324*x^3+18*x^4+x^6))", "(-1/216)/x-1/1296*(-1)^(2/3)*(9+(-3)^(1/3)*2^(2/3))*log(6-3*(-3)^(1/3)*2^(2/3)*x+x^2)/(2^(1/3)*3^(2/3)*(1+(-1)^(1/3))^2)"},
		{"x^4/(216+108*x^2+324*x^3+18*x^4+x^6)^2", "1/5832*(-1/3)^(1/3)*(3*(-3)^(1/3)*2^(2/3)-2*x)/(2^(2/3)*(1+(-1)^(1/3))^4*(4-3*(-3)^(2/3)*2^(1/3))*(6-3*(-3)^(1/3)*2^(2/3)*x+x^2))"},
		{"x^3/(216+108*x^2+324*x^3+18*x^4+x^6)^2", "1/157464*((-6)^(1/3)*(2*(-3)^(1/3)+9*2^(1/3))-3*x)/((8-9*i*2^(1/3)*3^(1/6)+3*2^(1/3)*3^(2/3))*(6-3*(-3)^(1/3)*2^(2/3)*x+x^2))"},
		{"x^2/(216+108*x^2+324*x^3+18*x^4+x^6)^2", "1/104976*(-27*((-2)^(2/3)+2*(-1)^(1/3)*3^(2/3))+6^(1/3)*(9+(-3)^(1/3)*2^(2/3))*x)/(2^(2/3)*(1+(-1)^(1/3))^4*(4-3*(-3)^(2/3)*2^(1/3))*(6-3*(-3)^(1/3)*2^(2/3)*x+x^2))"},
	} {
		result, err := IntegrateString(tc.integrand, "x")
		if err != nil {
			t.Fatalf("%s: %v", tc.integrand, err)
		}
		if !answerHasRootSum(result) {
			t.Logf("%s: answer is no longer a root sum: %s", tc.integrand, result)
		}
		if !RubiResultEquivalent(tc.integrand, "x", result, tc.expected) {
			t.Errorf("%s: DIFFER against the RUBI reference; answer %s", tc.integrand, result)
		}
		// Negative control: the same comparison must refuse a scaled copy of the answer.
		if RubiResultEquivalent(tc.integrand, "x", "(11/10)*("+result+")", tc.expected) {
			t.Errorf("%s: the comparison accepted an 11/10-scaled copy of the answer", tc.integrand)
		}
	}
}
