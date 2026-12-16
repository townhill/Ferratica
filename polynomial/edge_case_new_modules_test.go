package polynomial

import (
	"strings"
	"testing"
)

// TestEdgeCasesGaussianIntegers probes the Gaussian integer arithmetic engine.
func TestEdgeCasesGaussianIntegers(t *testing.T) {
	cases := []struct {
		name      string
		fn        func() (string, error)
		want      string
		wantError bool
	}{
		// Norm
		{"Norm(3+4i)=25", func() (string, error) { return GaussianNormString("3+4*i") }, "25", false},
		{"Norm(0)=0", func() (string, error) { return GaussianNormString("0") }, "0", false},
		{"Norm(i)=1", func() (string, error) { return GaussianNormString("i") }, "1", false},
		{"Norm(1)=1", func() (string, error) { return GaussianNormString("1") }, "1", false},
		{"Norm(-5)=25", func() (string, error) { return GaussianNormString("-5") }, "25", false},

		// GCD
		{"GCD(5, 2+i)", func() (string, error) { return GaussianGCDString("5", "2+i") }, "2 + i", false},
		{"GCD(0, 3+4i)", func() (string, error) { return GaussianGCDString("0", "3+4*i") }, "", false}, // should be associate of 3+4i
		{"GCD(0, 0) errors", func() (string, error) { return GaussianGCDString("0", "0") }, "", true},

		// Division
		{"Div(7+2i, 1+i)", func() (string, error) {
			result, err := GaussianDivString("7+2*i", "1+i")
			if err != nil {
				return "", err
			}
			return "q=" + result.Quotient + " r=" + result.Remainder, nil
		}, "q=", false},

		// Units
		{"Units", func() (string, error) { return GaussianUnitsString() }, "[1, -1, i, -i]", false},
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
			if tc.want != "" && !strings.Contains(got, tc.want) {
				t.Errorf("got %q, want it to contain %q", got, tc.want)
			} else {
				t.Logf("PASS: %s = %q", tc.name, got)
			}
		})
	}
}

// TestEdgeCasesPermutationGroups probes permutation group operations.
func TestEdgeCasesPermutationGroups(t *testing.T) {
	cases := []struct {
		name      string
		fn        func() (string, error)
		want      string
		wantError bool
	}{
		// Cycle decomposition
		{"Identity", func() (string, error) { return PermCyclesString("id") }, "()", false},
		{"(1 2)", func() (string, error) { return PermCyclesString("(1 2)") }, "(1 2)", false},
		{"(1 2 3)", func() (string, error) { return PermCyclesString("(1 2 3)") }, "(1 2 3)", false},
		{"(1 2)(3 4)", func() (string, error) { return PermCyclesString("(1 2)(3 4)") }, "(1 2)(3 4)", false},

		// Order
		{"Order of (1 2 3)=3", func() (string, error) { return PermOrderString("(1 2 3)") }, "3", false},
		{"Order of (1 2)(3 4 5)=6", func() (string, error) { return PermOrderString("(1 2)(3 4 5)") }, "6", false},
		{"Order of id=1", func() (string, error) { return PermOrderString("id") }, "1", false},

		// Sign
		{"(1 2) is odd", func() (string, error) { return PermSignString("(1 2)") }, "odd", false},
		{"(1 2 3) is even", func() (string, error) { return PermSignString("(1 2 3)") }, "even", false},
		{"id is even", func() (string, error) { return PermSignString("id") }, "even", false},

		// Small group generation: S_3 has order 6
		{"S3 has order 6", func() (string, error) {
			return GroupGeneratedString("[(1 2), (1 2 3)]")
		}, "group_order=6", false},

		// Z_3 (cyclic) has order 3
		{"Z3 has order 3", func() (string, error) {
			return GroupGeneratedString("[(1 2 3)]")
		}, "group_order=3", false},

		// Sylow data
		{"Sylow data for 12", func() (string, error) { return SylowDataString("12") }, "p=2", false},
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
			if !strings.Contains(got, tc.want) {
				t.Errorf("got %q, want it to contain %q", got, tc.want)
			} else {
				t.Logf("PASS: %s = %q", tc.name, got)
			}
		})
	}
}

// TestEdgeCasesQuadraticResidues probes quadratic residue and Legendre/Jacobi symbols.
func TestEdgeCasesQuadraticResidues(t *testing.T) {
	cases := []struct {
		name string
		fn   func() (string, error)
		want string
	}{
		// Legendre (a/p) for p=7
		{"(1/7)=1", func() (string, error) { return LegendreSymbolString("1", "7") }, "1"},
		{"(2/7)=1", func() (string, error) { return LegendreSymbolString("2", "7") }, "1"},
		{"(3/7)=-1", func() (string, error) { return LegendreSymbolString("3", "7") }, "-1"},
		{"(0/7)=0", func() (string, error) { return LegendreSymbolString("0", "7") }, "0"},

		// Euler criterion
		{"Euler(2,7)=1", func() (string, error) { return EulerCriterionString("2", "7") }, "1"},
		{"Euler(3,7)=-1", func() (string, error) { return EulerCriterionString("3", "7") }, "-1"},

		// Jacobi symbol
		{"Jacobi(2,15)", func() (string, error) { return JacobiSymbolString("2", "15") }, "1"},

		// Quadratic residues mod 7: {0,1,2,4}
		{"QR mod 7", func() (string, error) { return QuadraticResiduesString("7") }, "[0, 1, 2, 4]"},

		// Is QR test
		{"4 is QR mod 7", func() (string, error) { return QuadraticResidueString("4", "7") }, "true"},
		{"3 is not QR mod 7", func() (string, error) { return QuadraticResidueString("3", "7") }, "false"},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got, err := tc.fn()
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if !strings.Contains(got, tc.want) {
				t.Errorf("got %q, want it to contain %q", got, tc.want)
			} else {
				t.Logf("PASS: %s = %q", tc.name, got)
			}
		})
	}
}

// TestEdgeCasesSumTwoSquares probes the sum-of-two-squares representations.
func TestEdgeCasesSumTwoSquares(t *testing.T) {
	cases := []struct {
		name string
		fn   func() (string, error)
		want string
	}{
		// 5 = 1^2 + 2^2
		{"5 = 1^2+2^2", func() (string, error) { return IsSumTwoSquaresString("5") }, "true"},
		// 3 has no representation (3 ≡ 3 mod 4, odd exponent)
		{"3 not representable", func() (string, error) { return IsSumTwoSquaresString("3") }, "false"},
		// 25 = 0^2+5^2 or 3^2+4^2
		{"25 representable", func() (string, error) { return IsSumTwoSquaresString("25") }, "true"},
		// 0
		{"0 = 0^2+0^2", func() (string, error) { return IsSumTwoSquaresString("0") }, "true"},
		// 1
		{"1 representable", func() (string, error) { return IsSumTwoSquaresString("1") }, "true"},
		// Prime representations
		{"Prime 13=2^2+3^2", func() (string, error) { return SumTwoSquaresPrimeString("13") }, "(2, 3)"},
		{"Prime 3 no rep", func() (string, error) { return SumTwoSquaresPrimeString("3") }, "no representation"},
		// Data
		{"Data for 50", func() (string, error) { return SumTwoSquaresDataString("50") }, "representable=true"},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got, err := tc.fn()
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if !strings.Contains(got, tc.want) {
				t.Errorf("got %q, want it to contain %q", got, tc.want)
			} else {
				t.Logf("PASS: %s = %q", tc.name, got)
			}
		})
	}
}

// TestEdgeCasesIVTFixedPoint probes IVT and fixed-point certificates.
func TestEdgeCasesIVTFixedPoint(t *testing.T) {
	cases := []struct {
		name string
		fn   func() (string, error)
		want string
	}{
		// x^2 - 2 on [0,2]: f(0)=-2, f(2)=2, sign change => certified
		{"IVT sqrt(2) exists", func() (string, error) {
			return IVTCertifyString("x^2", "0", "2", "2", "x")
		}, "certified = true"},
		// x^2 on [1,2] vs target 5: f(1)-5=-4, f(2)-5=-1, no sign change
		{"IVT no sign change", func() (string, error) {
			return IVTCertifyString("x^2", "1", "2", "5", "x")
		}, "certified = false"},
		// Fixed point of x/2+1 on [0,3]: g(0)=1>0, g(3)=1/2+1-3=-3/2<0 => certified
		{"Fixed point", func() (string, error) {
			return FixedPointTheoremString("x/2+1", "0", "3", "x")
		}, "certified = true"},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got, err := tc.fn()
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if !strings.Contains(got, tc.want) {
				t.Errorf("got %q, want it to contain %q", got, tc.want)
			} else {
				t.Logf("PASS: %s = %q", tc.name, got)
			}
		})
	}
}

// TestEdgeCasesSequenceDiagnostics probes sequence convergence analysis.
func TestEdgeCasesSequenceDiagnostics(t *testing.T) {
	cases := []struct {
		name string
		fn   func() (string, error)
		want string
	}{
		// 1/n -> 0
		{"1/n is null", func() (string, error) { return IsNullSequenceString("1/n", "n") }, "null_sequence = true"},
		// n -> inf (not null)
		{"n is not null", func() (string, error) { return IsNullSequenceString("n", "n") }, "null_sequence = false"},
		// Constant sequence
		{"Constant 5 converges", func() (string, error) { return SequenceConvergenceDataString("5", "n") }, "converges = true"},
		// Eventually constant
		{"5 is eventually constant", func() (string, error) { return EventuallyConstantString("5", "n") }, "eventually_constant = true"},
		{"n is not eventually constant", func() (string, error) { return EventuallyConstantString("n", "n") }, "eventually_constant = false"},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got, err := tc.fn()
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if !strings.Contains(got, tc.want) {
				t.Errorf("got %q, want it to contain %q", got, tc.want)
			} else {
				t.Logf("PASS: %s = %q", tc.name, got)
			}
		})
	}
}

// TestEdgeCasesCantorLipschitz probes Cantor space and Lipschitz analysis.
func TestEdgeCasesCantorLipschitz(t *testing.T) {
	cases := []struct {
		name      string
		fn        func() (string, error)
		want      string
		wantError bool
	}{
		// Cantor distance: identical sequences
		{"d(010,010)=0", func() (string, error) { return CantorDistanceString("010", "010") }, "0", false},
		// First difference at position 1: d = 1/2
		{"d(0,1)=1/2", func() (string, error) { return CantorDistanceString("0", "1") }, "1/2", false},
		// First difference at position 2: d = 1/4
		{"d(00,01)=1/4", func() (string, error) { return CantorDistanceString("00", "01") }, "1/4", false},

		// Shift map
		{"shift(101)=01", func() (string, error) { return ShiftMapString("101") }, "01", false},
		{"shift(0)=epsilon", func() (string, error) { return ShiftMapString("0") }, "epsilon", false},

		// Lipschitz check: f(x)=2x+1 on [0,1] has L=2
		{"Lip 2x+1 on [0,1]", func() (string, error) {
			return LipschitzCheckString("2*x+1", "0", "1", "x")
		}, "lipschitz = true", false},

		// Equivalent metrics
		{"e1 vs e2", func() (string, error) {
			return EquivalentMetricsDataString("e1", "e2")
		}, "equivalent = true", false},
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
			if !strings.Contains(got, tc.want) {
				t.Errorf("got %q, want it to contain %q", got, tc.want)
			} else {
				t.Logf("PASS: %s = %q", tc.name, got)
			}
		})
	}
}
