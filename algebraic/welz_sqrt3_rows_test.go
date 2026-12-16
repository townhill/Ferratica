package algebraic

// The four RUBI Welz rows  x/((±10+x^3±6*sqrt(3))*sqrt(±1+x^3))  integrate to a RootSum over a
// quartic with sqrt(3) in its coefficients. They passed, but took 25-37 s at ~1 GB/s: 14.8 GB were
// allocated in the first 15 s, in Gaussian elimination over Q(sqrt(3)) (a multivariate gcd per
// entry per step), in a second pass that re-differentiated terms already proved correct, and in
// the residue-field and torsion machinery around them.
//
// What this test pins:
//
//   - the ANSWER is unchanged: the SHA-256 and length of the text IntegrateString returns equal
//     those of the unmodified code (taken from origin/main at 570e615e5, whose RUBI harness verified
//     these four rows PASS), so none of the routes below changed a single character;
//   - the cost-bearing routes RAN, proved by their own counters and not by the clock (a wall-clock
//     bound would flake under the shard gate's load): the relative fraction-free trace answered and
//     never declined, and the quadratic trace completion reused the completed exact proof instead
//     of differentiating every term a second time.
//
// To re-pin after a deliberate change of the printed form, run the four integrands through
// polynomial.IntegrateString and replace the hashes; any other failure is a regression.

import (
	"crypto/sha256"
	"encoding/hex"
	"testing"

	"ferratica/polynomial"
)

func TestWelzSqrt3Rows_AnswerUnchangedAndFastRoutesRun(t *testing.T) {
	if testing.Short() {
		t.Skip("integrates four rows end to end (several seconds each)")
	}
	rows := []struct {
		integrand string
		sha256    string
		length    int
	}{
		{"x/((10+x^3+6*sqrt(3))*sqrt(1+x^3))", "4207065475ad76419d13c1b021b99bb572eac8db9e9a6939f92471528e6cf2a4", 5842},
		{"x/((10+x^3-6*sqrt(3))*sqrt(1+x^3))", "182f49fb5aca31490580af892d719808f6196d5e260470d6e985773aab9ae560", 2704},
		{"x/((-10+x^3+6*sqrt(3))*sqrt(-1+x^3))", "fa72ace727474edc3b9bd0bcfab52d393dc97b6ac0a9c0908713638bc38ba744", 3165},
		{"x/((-10+x^3-6*sqrt(3))*sqrt(-1+x^3))", "b5a6ae073cc673ab827981d6ef0033f32171549a763e69cce0650f5cfda782fb", 2988},
	}
	for _, row := range rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			usedBefore, declinedBefore := dlogFractionFreeRelSnapshot()
			reusesBefore := verifiedLogPartReuses.Load()

			got, err := polynomial.IntegrateString(row.integrand, "x")
			if err != nil {
				t.Fatalf("IntegrateString: %v", err)
			}
			sum := sha256.Sum256([]byte(got))
			if gotHash := hex.EncodeToString(sum[:]); gotHash != row.sha256 || len(got) != row.length {
				t.Fatalf("the answer changed: sha256 %s (len %d), want %s (len %d)\n%s",
					gotHash, len(got), row.sha256, row.length, got)
			}

			usedAfter, declinedAfter := dlogFractionFreeRelSnapshot()
			if usedAfter <= usedBefore {
				t.Errorf("the relative fraction-free trace did not run (use counter %d -> %d)", usedBefore, usedAfter)
			}
			if declinedAfter != declinedBefore {
				t.Errorf("the relative fraction-free trace declined %d time(s) on a shape inside its scope", declinedAfter-declinedBefore)
			}
			if reuses := verifiedLogPartReuses.Load() - reusesBefore; reuses < 1 {
				t.Errorf("the completed exact proof was not reused: the quadratic trace completion differentiated every term again")
			}
			t.Logf("relative trace used %d time(s); proof reused %d time(s)", usedAfter-usedBefore, verifiedLogPartReuses.Load()-reusesBefore)
		})
	}
}
