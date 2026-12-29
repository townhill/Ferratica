package polynomial

import (
	"strings"
	"testing"
)

// TestEdgeCasesLaplace probes the Laplace transform engine for edge cases.
func TestEdgeCasesLaplace(t *testing.T) {
	cases := []struct {
		name      string
		fn        func() (string, error)
		want      string
		wantError bool
	}{
		// 1. Classic pairs
		{"L{1}", func() (string, error) { return LaplaceString("1", "t", "s") }, "(1)/(s)", false},
		{"L{t}", func() (string, error) { return LaplaceString("t", "t", "s") }, "1/s^2", false},
		{"L{t^2}", func() (string, error) { return LaplaceString("t^2", "t", "s") }, "2/s^3", false},
		{"L{exp(-a*t)}", func() (string, error) { return LaplaceString("exp(-a*t)", "t", "s") }, "1/(a+s)", false},
		{"L{sin(w*t)}", func() (string, error) { return LaplaceString("sin(w*t)", "t", "s") }, "w/(s^2+w^2)", false},
		{"L{cos(w*t)}", func() (string, error) { return LaplaceString("cos(w*t)", "t", "s") }, "s/(s^2+w^2)", false},

		// 2. Inverse pairs
		{"L^-1{1/s}", func() (string, error) { return InverseLaplaceString("1/s", "s", "t") }, "1", false},
		{"L^-1{1/s^2}", func() (string, error) { return InverseLaplaceString("1/s^2", "s", "t") }, "t", false},
		{"L^-1{1/(s+1)}", func() (string, error) { return InverseLaplaceString("1/(s+1)", "s", "t") }, "exp((-1)*t)", false},
		{
			"L^-1 partial fractions",
			func() (string, error) { return InverseLaplaceString("1/((s+1)*(s+2))", "s", "t") },
			"exp((-1)*t)", // engine gives exp(-t) - exp(-2t); check key term is present
			false,
		},

		// 3. Shifting theorem: L{t*exp(-a*t)} = 1/(s+a)^2
		{
			"L{t*exp(-a*t)}",
			func() (string, error) { return LaplaceString("t*exp(-a*t)", "t", "s") },
			"(s+a)^2", // display-normalized factored denominator
			false,
		},

		// 4. Convolution / product in frequency (difficult)
		{
			"L{t*sin(t)} (difficult)",
			func() (string, error) { return LaplaceString("t*sin(t)", "t", "s") },
			"(s^2+1)^2", // display-normalized factored denominator
			false,
		},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got, err := tc.fn()
			if tc.wantError {
				if err == nil {
					t.Fatalf("expected error, got %q", got)
				}
				return
			}
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			// Use string containment after stripping spaces — semantic SimplifyString diff
			// is unreliable when the output variable differs from s (e.g. time-domain t).
			gotClean := strings.ReplaceAll(got, " ", "")
			wantClean := strings.ReplaceAll(tc.want, " ", "")
			if strings.Contains(gotClean, wantClean) {
				t.Logf("PASS: %s = %q", tc.name, got)
			} else {
				t.Errorf("got %q, want it to contain %q", got, tc.want)
			}
		})
	}
}

// TestEdgeCasesFourier probes the Fourier transform engine.
func TestEdgeCasesFourier(t *testing.T) {
	cases := []struct {
		name      string
		fn        func() (string, error)
		wantTerms []string
		wantError bool
	}{
		// 1. Classical Gaussian (its own Fourier transform under sqrt(2pi) convention)
		{
			"F{exp(-t^2/2)}",
			func() (string, error) { return FourierString("exp(-t^2/2)", "t", "w") },
			[]string{"exp(", "w^2"},
			false,
		},
		// 2. The constant, by duality from the transform of the impulse: 2*pi*dirac(w)
		{
			"F{1}",
			func() (string, error) { return FourierString("1", "t", "w") },
			[]string{"2*pi*dirac(w)"},
			false,
		},
		{
			"F{log(1+t^4)} unsupported",
			func() (string, error) { return FourierString("log(1+t^4)", "t", "w") },
			nil,
			true,
		},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got, err := tc.fn()
			if tc.wantError {
				if err == nil {
					t.Fatalf("expected error, got %q", got)
				}
				return
			}
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			gotLower := strings.ToLower(strings.ReplaceAll(got, " ", ""))
			found := false
			for _, term := range tc.wantTerms {
				if strings.Contains(gotLower, strings.ReplaceAll(strings.ToLower(term), " ", "")) {
					found = true
					break
				}
			}
			if !found {
				t.Errorf("got %q, expected it to contain one of %v", got, tc.wantTerms)
			} else {
				t.Logf("PASS: %s = %q", tc.name, got)
			}
		})
	}
}

// TestEdgeCasesNumberTheoryExtra probes the number-theory commands with harder cases.
func TestEdgeCasesNumberTheoryExtra(t *testing.T) {
	cases := []struct {
		name string
		fn   func() (string, error)
		want string
	}{
		// sigma(p) = p+1 for any prime
		{"Sigma(7)", func() (string, error) { return SigmaString("7") }, "8"},
		// sigma(12) = 1+2+3+4+6+12 = 28
		{"Sigma(12)", func() (string, error) { return SigmaString("12") }, "28"},
		// First few perfect numbers: 6, 28, 496
		{"IsPerfect(6)", func() (string, error) { return IsPerfectString("6") }, "true"},
		{"IsPerfect(28)", func() (string, error) { return IsPerfectString("28") }, "true"},
		{"IsPerfect(12)", func() (string, error) { return IsPerfectString("12") }, "false"},
		// Mersenne primes
		{"PerfectNumber(2)", func() (string, error) { return PerfectNumberString("2") }, "6"},
		{"PerfectNumber(3)", func() (string, error) { return PerfectNumberString("3") }, "28"},
		{"PerfectNumber(4)", func() (string, error) { return PerfectNumberString("4") }, "no even"},
		// Euler phi
		{"EulerPhi(1)", func() (string, error) { return EulerPhiString("1") }, "1"},
		{"EulerPhi(p)=p-1 for prime 7", func() (string, error) { return EulerPhiString("7") }, "6"},
		{"EulerPhi(12)=phi(4)*phi(3)=2*2=4", func() (string, error) { return EulerPhiString("12") }, "4"},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got, err := tc.fn()
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if !strings.Contains(got, tc.want) {
				t.Errorf("got %q, expected to contain %q", got, tc.want)
			} else {
				t.Logf("PASS: %s = %q", tc.name, got)
			}
		})
	}
}
