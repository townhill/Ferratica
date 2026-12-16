package polynomial

import "testing"

// Evidence and equivalence consumers of a verification record (Ferratica-m3xp8, round 2).
//
// The RUBI comparison harness has no label channel: it answers "is this computed primitive equivalent
// to the reference?". Only a CERTIFICATE is evidence of that. A route-recomputation record (the
// candidate equals the text this package's own route produced, nothing differentiated), a
// pending-review record and a skip are Valid-spelled but are not evidence, so the harness must decline
// all three, exactly like the AppellF1 branch of the same function, which already required Certifies().

func stubRubiVerifyCandidate(rec *VerificationResult) (restore func()) {
	prev := rubiVerifyCandidate
	rubiVerifyCandidate = func(string, string, string) *VerificationResult { return rec }
	return func() { rubiVerifyCandidate = prev }
}

func TestRubiHarnessAcceptsOnlyACertificate(t *testing.T) {
	cases := []struct {
		name string
		rec  *VerificationResult
		want bool
	}{
		{"verified", newVerified("ok"), true},
		{"route recomputation is circular", newRouteRecomputation("route recomputation: stub"), false},
		{"pending review", pendingReviewRecord("pending review: stub"), false},
		{"skipped", newSkipped("skipped: stub"), false},
		{"inconclusive", newInconclusive(nil, "undecided"), false},
		{"refuted", newRefuted(nil, "witness"), false},
		{"nil record", nil, false},
		// A bare literal that spells a skip the old way: Valid=true with Skipped=true.
		{"legacy skip literal", &VerificationResult{Valid: true, Skipped: true}, false},
	}
	// Both entry points reach the verification step for these plain pairs: the helper directly, and
	// RubiResultEquivalent after its string, display-form and family shortcuts decline.
	pairs := []struct{ integrand, result, expected string }{
		{"x", "x^2/2", "x^2/2 + 1"},
		{"cos(x)", "sin(x)", "sin(x) + 7"},
		{"exp(x)*x", "exp(x)*(x - 1)", "exp(x)*(x - 1) + 3"},
	}
	for _, tc := range cases {
		for _, p := range pairs {
			t.Run(tc.name+"/"+p.integrand, func(t *testing.T) {
				restore := stubRubiVerifyCandidate(tc.rec)
				defer restore()
				if got := rubiVerifiesIfCheap(p.integrand, p.result, "x"); got != tc.want {
					t.Errorf("rubiVerifiesIfCheap with a %v record = %v, want %v", tc.rec.Kind(), got, tc.want)
				}
				if got := RubiResultEquivalent(p.integrand, "x", p.result, p.expected); got != tc.want {
					t.Errorf("RubiResultEquivalent with a %v record = %v, want %v", tc.rec.Kind(), got, tc.want)
				}
			})
		}
	}
}

// Control: with the real verifier, a correct primitive is equivalent and a wrong one is not, so the
// stubbed cases above are the only thing that changed.
func TestRubiHarnessRealVerifierControl(t *testing.T) {
	good := []struct{ integrand, result, expected string }{
		{"cos(x)", "sin(x)", "sin(x) + 7"},
		{"x", "x^2/2", "x^2/2 + 1"},
		// The sqrt-arctan integration-by-parts route is one of the former route-recomputation hooks;
		// real differentiation certifies it now.
		{"sqrt(x)*arctan(x)", "(2/3)*x*sqrt(x)*arctan(x)-(4/3)*sqrt(x)+(2/(3*sqrt(2)))*arctan((x-1)/(sqrt(2)*sqrt(x)))+(1/(3*sqrt(2)))*log((x+sqrt(2)*sqrt(x)+1)/(x-sqrt(2)*sqrt(x)+1))", "other form"},
	}
	for _, p := range good {
		if !RubiResultEquivalent(p.integrand, "x", p.result, p.expected) {
			t.Errorf("a correct primitive of %s must be equivalent", p.integrand)
		}
	}
	bad := []struct{ integrand, result, expected string }{
		{"cos(x)", "sin(x) + x", "sin(x) + 7"},
		{"x", "x^2", "x^2/2 + 1"},
	}
	for _, p := range bad {
		if RubiResultEquivalent(p.integrand, "x", p.result, p.expected) {
			t.Errorf("a wrong primitive of %s must not be equivalent", p.integrand)
		}
	}
}
