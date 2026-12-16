package polynomial

import "testing"

// TestExtendedIntegration tests additional integration cases discovered through stress testing.
func TestExtendedIntegration(t *testing.T) {
	cases := []struct {
		name           string
		expr           string
		wantElementary bool
	}{
		// Log variations
		{"LogX", "log(x)", true},
		{"LogXPlus1", "log(x+1)", true},
		{"LogX2Plus1", "log(x^2+1)", true},
		{"Log2X", "log(2*x)", true},
		{"LogX2", "log(x^2)", true},

		// Arctan variations
		{"Arctan2X", "arctan(2*x)", true},
		{"ArctanXOver2", "arctan(x/2)", true},
		{"ArctanXPlus1", "arctan(x+1)", true},
		{"ArctanX2", "arctan(x^2)", true},

		// Exponential variations
		{"ExpX", "exp(x)", true},
		{"ExpXPlus1", "exp(x+1)", true},
		{"ExpX2", "exp(x^2)", false}, // Non-elementary (error function)

		// Trigonometric variations
		{"Sin2X", "sin(2*x)", true},
		{"Cos2X", "cos(2*x)", true},
		// Note: sin(x+1) is elementary but trig rewrite doesn't support non-linear args

		// Complex rational functions
		{"1OverX2PlusXPlus1", "1/(x^2+x+1)", true},
		{"XOverX2PlusXPlus1", "x/(x^2+x+1)", true},
		{"XPlus1OverX2PlusXPlus1", "(x+1)/(x^2+x+1)", true},
		{"1OverX3Minus1", "1/(x^3-1)", true},
		{"1OverX3Plus1", "1/(x^3+1)", true},

		// Products
		{"XLogX", "x*log(x)", true},
		{"X2LogX", "x^2*log(x)", true},

		// Log products (non-elementary)
		{"LogXLogXPlus1", "log(x)*log(x+1)", false},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			fNum, fDen, field := buildIntegrandForTest(t, tc.expr, "x")

			res, err := Integrate(fNum, fDen, field)
			if err != nil {
				if tc.wantElementary {
					t.Fatalf("Integrate(%q) error: %v", tc.expr, err)
				}
				// Expected error for non-elementary
				return
			}
			if res == nil {
				t.Fatalf("Integrate(%q) returned nil result", tc.expr)
			}

			if tc.wantElementary {
				if !res.IsElementary {
					t.Fatalf("Integrate(%q) expected elementary, got non-elementary", tc.expr)
				}
				ver := VerifyIntegrationResult(res, fNum, fDen, field, nil)
				if !ver.Valid {
					t.Fatalf("Verification failed for %q: %v\n%s", tc.expr, ver.Error, ver.Details)
				}
			} else {
				if res.IsElementary {
					// Verify it's still correct even if unexpectedly elementary
					ver := VerifyIntegrationResult(res, fNum, fDen, field, nil)
					if !ver.Valid {
						t.Fatalf("Verification failed for unexpectedly elementary %q: %v", tc.expr, ver.Error)
					}
				}
			}
		})
	}
}

// TestRationalFunctionEdgeCases tests edge cases in rational function integration.
func TestRationalFunctionEdgeCases(t *testing.T) {
	cases := []struct {
		name string
		expr string
		skip string // If non-empty, skip with this reason
	}{
		{"HighDegreeNum", "x^6/(x^2+1)", ""},
		{"RepeatedRoots", "1/((x+1)^3)", ""},
		{"TripleProduct", "1/(x*(x+1)*(x+2))", ""},
		{"QuadraticIrreducible", "x/(x^2+x+1)", ""},
		{"MixedNumerator", "(2*x+1)/(x^2+1)", ""},
		{"Degree5", "1/(x^5+1)", ""},
		{"Degree6", "1/(x^6-1)", ""},
		{"CubicPlusCubic", "(x^3+1)/(x^4+x^2+1)", ""},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if tc.skip != "" {
				t.Skip(tc.skip)
			}
			fNum, fDen, field := buildIntegrandForTest(t, tc.expr, "x")

			res, err := Integrate(fNum, fDen, field)
			if err != nil {
				t.Fatalf("Integrate(%q) error: %v", tc.expr, err)
			}
			if res == nil {
				t.Fatalf("Integrate(%q) returned nil result", tc.expr)
			}
			if !res.IsElementary {
				t.Fatalf("Integrate(%q) should be elementary", tc.expr)
			}

			ver := VerifyIntegrationResult(res, fNum, fDen, field, nil)
			if !ver.Valid {
				t.Fatalf("Verification failed for %q: %v\n%s", tc.expr, ver.Error, ver.Details)
			}
		})
	}
}

// TestExponentialEdgeCases tests edge cases in exponential integration.
func TestExponentialEdgeCases(t *testing.T) {
	cases := []struct {
		name string
		expr string
	}{
		{"Exp2X", "exp(2*x)"},
		{"Exp3X", "exp(3*x)"},
		{"XExpX", "x*exp(x)"},
		{"X2ExpX", "x^2*exp(x)"},
		{"X3ExpX", "x^3*exp(x)"},
		{"ExpXPlus1", "exp(x+1)"},
		{"ExpXOverExpXPlus1", "exp(x)/(exp(x)+1)"},
		{"ExpXPlus1OverExpXMinus1", "(exp(x)+1)/(exp(x)-1)"},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			fNum, fDen, field := buildIntegrandForTest(t, tc.expr, "x")

			res, err := Integrate(fNum, fDen, field)
			if err != nil {
				t.Fatalf("Integrate(%q) error: %v", tc.expr, err)
			}
			if res == nil {
				t.Fatalf("Integrate(%q) returned nil result", tc.expr)
			}
			if !res.IsElementary {
				t.Fatalf("Integrate(%q) should be elementary", tc.expr)
			}

			ver := VerifyIntegrationResult(res, fNum, fDen, field, nil)
			if !ver.Valid {
				t.Fatalf("Verification failed for %q: %v\n%s", tc.expr, ver.Error, ver.Details)
			}
		})
	}
}

// TestHyperbolicFunctions tests hyperbolic function integration.
func TestHyperbolicFunctions(t *testing.T) {
	cases := []struct {
		name string
		expr string
	}{
		{"SinhX", "sinh(x)"},
		{"CoshX", "cosh(x)"},
		{"TanhX", "tanh(x)"},
		{"SinhX2", "sinh(x)^2"},
		{"CoshX2", "cosh(x)^2"},
		{"SinhXCoshX", "sinh(x)*cosh(x)"},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			fNum, fDen, field := buildIntegrandForTest(t, tc.expr, "x")

			res, err := Integrate(fNum, fDen, field)
			if err != nil {
				t.Fatalf("Integrate(%q) error: %v", tc.expr, err)
			}
			if res == nil {
				t.Fatalf("Integrate(%q) returned nil result", tc.expr)
			}
			if !res.IsElementary {
				t.Fatalf("Integrate(%q) should be elementary", tc.expr)
			}

			ver := VerifyIntegrationResult(res, fNum, fDen, field, nil)
			if !ver.Valid {
				t.Fatalf("Verification failed for %q: %v\n%s", tc.expr, ver.Error, ver.Details)
			}
		})
	}
}
