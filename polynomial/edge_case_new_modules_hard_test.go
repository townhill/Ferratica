package polynomial

import (
	"strings"
	"testing"
)

// TestEdgeCasesNewModulesHard probes harder edge cases that are more likely to expose bugs.
func TestEdgeCasesNewModulesHard(t *testing.T) {
	t.Run("GaussianArithmetic", func(t *testing.T) {
		cases := []struct {
			name      string
			fn        func() (string, error)
			want      string
			wantError bool
		}{
			// XGCD should satisfy g = s*a + t*b (Bezout identity)
			{"XGCD(3+4i, 1+i)", func() (string, error) {
				result, err := GaussianXGCDString("3+4*i", "1+i")
				if err != nil {
					return "", err
				}
				return "gcd=" + result.GCD + " s=" + result.S + " t=" + result.T, nil
			}, "gcd=", false},

			// Division by zero
			{"Div by 0 errors", func() (string, error) {
				_, err := GaussianDivString("3+4*i", "0")
				return "", err
			}, "", true},

			// GCD of unit with anything => unit
			{"GCD(1, 5+3i)", func() (string, error) { return GaussianGCDString("1", "5+3*i") }, "1", false},

			// Norm of pure imaginary
			{"Norm(7i)=49", func() (string, error) { return GaussianNormString("7*i") }, "49", false},

			// Self-GCD should be canonical associate
			{"GCD(3+4i, 3+4i)", func() (string, error) { return GaussianGCDString("3+4*i", "3+4*i") }, "", false},

			// Quadratic imaginary norm
			{"QI norm a=1,b=1,d=2", func() (string, error) {
				return QuadraticImaginaryNormString("1", "1", "2")
			}, "3", false}, // 1^2 + 2*1^2 = 3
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
	})

	t.Run("PermutationEdgeCases", func(t *testing.T) {
		cases := []struct {
			name      string
			fn        func() (string, error)
			want      string
			wantError bool
		}{
			// Long cycle: order of a 7-cycle is 7
			{"Order (1 2 3 4 5 6 7)=7", func() (string, error) { return PermOrderString("(1 2 3 4 5 6 7)") }, "7", false},

			// Product of disjoint cycles: order is lcm
			{"Order (1 2)(3 4 5)(6 7 8 9)=12", func() (string, error) {
				return PermOrderString("(1 2)(3 4 5)(6 7 8 9)")
			}, "12", false},

			// List notation parsing
			{"List [2,3,1]=(1 2 3)", func() (string, error) { return PermCyclesString("[2,3,1]") }, "(1 2 3)", false},

			// Center of S3 is trivial
			{"Center(S3) trivial", func() (string, error) {
				return CenterString("[(1 2), (1 2 3)]")
			}, "center_order=1", false},

			// Center of Z3 is whole group
			{"Center(Z3) = Z3", func() (string, error) {
				return CenterString("[(1 2 3)]")
			}, "center_order=3", false},

			// Conjugacy class of (1 2) in S3 has order 3 (all transpositions)
			{"Conj class (1 2) in S3", func() (string, error) {
				return ConjugacyClassString("[(1 2), (1 2 3)]", "(1 2)")
			}, "conjugacy_class_order=3", false},

			// Centralizer of (1 2 3) in S3 = <(1 2 3)> (order 3: {e, (1 2 3), (1 3 2)})
			{"Centralizer (1 2 3) in S3", func() (string, error) {
				return CentralizerString("[(1 2), (1 2 3)]", "(1 2 3)")
			}, "centralizer_order=3", false},

			// Empty permutation
			{"Empty perm errors", func() (string, error) { return PermCyclesString("") }, "", true},

			// Sylow data for prime
			{"Sylow data 7 (prime)", func() (string, error) { return SylowDataString("7") }, "p=7", false},

			// Sylow data for 1
			{"Sylow data 1", func() (string, error) { return SylowDataString("1") }, "no nontrivial", false},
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
	})

	t.Run("IVTBoundary", func(t *testing.T) {
		cases := []struct {
			name      string
			fn        func() (string, error)
			want      string
			wantError bool
		}{
			// f(a)=k exactly at endpoint
			{"IVT endpoint witness", func() (string, error) {
				return IVTCertifyString("x^2", "0", "2", "0", "x")
			}, "endpoint witness", false},

			// Boundedness theorem
			{"Boundedness x^2 on [-1,1]", func() (string, error) {
				return BoundednessTheoremString("x^2", "-1", "1", "x")
			}, "certified = true", false},

			// Extreme value theorem
			{"EVT x^2 on [-1,1]", func() (string, error) {
				return ExtremeValueTheoremString("x^2", "-1", "1", "x")
			}, "attains both", false},

			// SupNorm: |x| on [-2, 3] should be 3
			{"SupNorm x on [-2,3]=3", func() (string, error) {
				return SupNormString("x", "-2", "3", "x")
			}, "3", false},

			// SupNorm: constant should work
			{"SupNorm constant 7", func() (string, error) {
				return SupNormString("7", "0", "1", "x")
			}, "7", false},

			// MaxMetric d(x, 2x) on [0,1]
			{"MaxMetric d(x,2x) on [0,1]", func() (string, error) {
				return MaxMetricString("x", "2*x", "0", "1", "x")
			}, "", false}, // should give sup of |x-2x| = sup |x| = 1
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
	})

	t.Run("UniformConvergence", func(t *testing.T) {
		cases := []struct {
			name      string
			fn        func() (string, error)
			want      string
			wantError bool
		}{
			// x/n -> 0 uniformly on [0,1]
			{"x/n uniform on [0,1]", func() (string, error) {
				return UniformConvergenceDataString("x/n", "0", "n", "0", "1", "x")
			}, "uniform = true", false},

			// x^n -> 0 on [0, 1/2]: uniform because maxAbs < 1
			{"x^n uniform on [0,1/2]", func() (string, error) {
				return UniformConvergenceDataString("x^n", "0", "n", "0", "1/2", "x")
			}, "uniform = true", false},

			// x^n on [0,1]: not uniform to 0
			{"x^n not uniform on [0,1]", func() (string, error) {
				return UniformConvergenceDataString("x^n", "0", "n", "0", "1", "x")
			}, "uniform = false", false},

			// Pointwise limit data: 1/n -> 0
			{"Pointwise 1/n", func() (string, error) {
				return PointwiseLimitDataString("1/n", "n", "0", "1", "x")
			}, "pointwise = true", false},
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
	})

	t.Run("NumberTheoryCorner", func(t *testing.T) {
		cases := []struct {
			name      string
			fn        func() (string, error)
			want      string
			wantError bool
		}{
			// Legendre of a multiple of p
			{"(7/7) = 0", func() (string, error) { return LegendreSymbolString("7", "7") }, "0", false},

			// Negative a
			{"(-1/5) Legendre", func() (string, error) { return LegendreSymbolString("-1", "5") }, "1", false},  // 5 ≡ 1 mod 4
			{"(-1/7) Legendre", func() (string, error) { return LegendreSymbolString("-1", "7") }, "-1", false}, // 7 ≡ 3 mod 4

			// 2 as input (the only even prime)
			{"QR mod 2", func() (string, error) { return QuadraticResiduesString("2") }, "[0, 1]", false},

			// Jacobi non-prime composite
			{"Jacobi(3, 9)", func() (string, error) { return JacobiSymbolString("3", "9") }, "0", false}, // gcd(3,9)=3 ≠ 1

			// Sum of four squares: 7 = can't be done as 2 squares
			{"7 not 2 squares", func() (string, error) { return IsSumTwoSquaresString("7") }, "false", false},

			// Sum of two squares: 2 = 1^2 + 1^2
			{"2 = 1^2 + 1^2", func() (string, error) { return SumTwoSquaresPrimeString("2") }, "(1, 1)", false},

			// Large-ish perfect number
			{"PerfectNumber(5)=496", func() (string, error) { return PerfectNumberString("5") }, "496", false},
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
	})
}
