package algebraic

import (
	"math/big"
	"testing"
)

// ratCoeffs builds a []*big.Rat coefficient slice (low degree first) from small integers, for
// exercising infinityDivisorOrderModP / certifyRadicandInfinityNonTorsion directly.
func ratCoeffs(vals ...int64) []*big.Rat {
	out := make([]*big.Rat, len(vals))
	for i, v := range vals {
		out[i] = big.NewRat(v, 1)
	}
	return out
}

// TestInfinityDivisorOrderModP_RejectsDegreeDrop is the A1 soundness fix: q = 5x^6+5x^5+x^4+2x+3
// has lc(q)=5, so p=5 divides the leading coefficient and reduceRatCoeffsModP's trailing-zero
// trim silently drops the leading term, landing on a DIFFERENT, lower-degree curve. p=5 must be
// rejected as a bad prime (ok=false), never silently answer for the wrong curve.
func TestInfinityDivisorOrderModP_RejectsDegreeDrop(t *testing.T) {
	q := ratCoeffs(3, 2, 0, 0, 1, 5, 5) // 3 + 2x + x^4 + 5x^5 + 5x^6
	if _, ok := infinityDivisorOrderModP(q, 5); ok {
		t.Fatalf("infinityDivisorOrderModP(q, 5) should be ok=false: p=5 divides lc(q)=5 and drops the degree")
	}
}

// TestCertifyRadicandInfinityNonTorsion_TorsionNeverCertifies: on curves where [inf+ - inf-] is
// KNOWN torsion (A = x^(m/2) solves A^2 - q = const, exhibiting the finite-order relation
// directly), the certifier must decline (ok=false) rather than falsely certify non-torsion.
//
//   - q = x^4 + 1: A = x^2 solves A^2 - q = -1, a nonzero constant -> order 2.
//   - q = x^6 + 1: A = x^3 solves A^2 - q = -1 -> order 3.
//   - q = x^6 + 7: A = x^3 solves A^2 - q = -7 -> order 3.
func TestCertifyRadicandInfinityNonTorsion_TorsionNeverCertifies(t *testing.T) {
	cases := []struct {
		name string
		q    []*big.Rat
	}{
		{"x^4+1", ratCoeffs(1, 0, 0, 0, 1)},
		{"x^6+1", ratCoeffs(1, 0, 0, 0, 0, 0, 1)},
		{"x^6+7", ratCoeffs(7, 0, 0, 0, 0, 0, 1)},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if desc, ok := certifyRadicandInfinityNonTorsion(tc.q); ok {
				t.Fatalf("certifyRadicandInfinityNonTorsion(%s) must NEVER certify a torsion class; got ok=true desc=%q", tc.name, desc)
			}
		})
	}
}

// TestCertifyRadicandInfinityNonTorsion_NonTorsionCertifies exercises the positive case: a
// sextic/quartic over Q whose [inf+ - inf-] class is genuinely non-torsion, evidenced by two good
// primes with incompatible mod-p Pell orders.
func TestCertifyRadicandInfinityNonTorsion_NonTorsionCertifies(t *testing.T) {
	desc, ok := certifyRadicandInfinityNonTorsion(ratCoeffs(1, 1, 0, 0, 0, 0, 1)) // x^6 + x + 1
	if !ok {
		t.Fatal("certifyRadicandInfinityNonTorsion(x^6+x+1) should certify non-torsion; if this regresses, report it rather than weakening the certifier")
	}
	t.Logf("x^6+x+1 non-torsion certificate: %s", desc)
}
