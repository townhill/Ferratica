package polynomial

import "testing"

// Regressions from stress testing.
func TestStressFailures(t *testing.T) {
	cases := []struct {
		name           string
		expr           string
		wantElementary bool
	}{
		{"SinCosTan", "sin(x)*cos(x)*tan(x)", true},
		{"LogXPlus1", "log(x+1)", true},
		{"LogX2Plus1", "log(x^2+1)", true},
		{"LogRatio", "log(x)/log(x+1)", false}, // expected non-elementary
		{"Arctan2x", "arctan(2*x)", true},
		{"ExpXLogX", "exp(x)*log(x)", false}, // expected non-elementary (Ei)
		{"X2Plus1OverX4Plus1", "(x^2+1)/(x^4+1)", true},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			fNum, fDen, field := buildIntegrandForTest(t, tc.expr, "x")

			res, err := Integrate(fNum, fDen, field)
			if err != nil {
				if !tc.wantElementary {
					// Error is acceptable for non-elementary integrals
					t.Logf("Integrate(%q) error (acceptable for non-elementary): %v", tc.expr, err)
					return
				}
				t.Fatalf("Integrate(%q) error: %v", tc.expr, err)
			}
			if res == nil {
				t.Fatalf("Integrate(%q) returned nil result", tc.expr)
			}

			if tc.wantElementary {
				if !res.IsElementary {
					t.Fatalf("Integrate(%q) expected elementary, got non-elementary", tc.expr)
				}
				t.Logf("Result for %q: Rat=%s/%s LogParts=%d RealLogParts=%d ArctanParts=%d",
					tc.expr, res.RationalPartNum, res.RationalPartDen, len(res.LogParts), len(res.RealLogParts), len(res.ArctanParts))
				for i, lp := range res.LogParts {
					if lp.CoeffPoly == nil || lp.ArgPoly == nil {
						continue
					}
					t.Logf("  LogPart[%d]: CoeffPoly=%s ArgPoly=%s", i, lp.CoeffPoly, lp.ArgPoly)
				}
				ver := VerifyIntegrationResult(res, fNum, fDen, field, nil)
				if !ver.Valid {
					t.Fatalf("Verification failed for %q: %v\n%s", tc.expr, ver.Error, ver.Details)
				}
			} else {
				if res.IsElementary {
					ver := VerifyIntegrationResult(res, fNum, fDen, field, nil)
					if !ver.Valid {
						t.Fatalf("Expected elementary verification to succeed for %q, but got: %v\n%s", tc.expr, ver.Error, ver.Details)
					}
					t.Fatalf("Integrate(%q) expected non-elementary, but got elementary result", tc.expr)
				}
				// Non-elementary: verification is skipped by default.
			}
		})
	}
}
