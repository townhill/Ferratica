package polynomial

import (
	"fmt"
	"strings"
	"testing"
)

// StressTestEntry defines a single integration test case
type StressTestEntry struct {
	Integrand string
	Category  string
	// Optional: expected substrings to validate the result form
	ExpectContains []string
	// Optional: if true, expect "Non-elementary" or symbolic sum
	IsNonElementary bool
	// Optional: if true, this is a known failure/panic (skip or expect fail)
	KnownFailure bool
}

func TestStressIntegrationSystem(t *testing.T) {
	// Comprehensive list of integrals for stress testing
	tests := []StressTestEntry{
		// === 1. Rational Functions ===
		{Integrand: "x^5", Category: "Rational", ExpectContains: []string{"x^6"}},
		{Integrand: "3*x^2 + 2*x + 1", Category: "Rational", ExpectContains: []string{"x^3", "x^2", "x"}},
		{Integrand: "1/(x^2+1)", Category: "Rational", ExpectContains: []string{"arctan"}},
		{Integrand: "1/(x^2-1)", Category: "Rational", ExpectContains: []string{"log"}},
		{Integrand: "x/(x^4+1)", Category: "Rational", ExpectContains: []string{"arctan"}},
		{Integrand: "1/((x-1)*(x-2))", Category: "Rational", ExpectContains: []string{"log"}},
		{Integrand: "1/(x^4+1)", Category: "Rational", ExpectContains: []string{"log", "arctan"}}, // Complex partial fractions

		// === 2. Trigonometric ===
		{Integrand: "sin(x)", Category: "Trigonometric", ExpectContains: []string{"cos"}},
		{Integrand: "cos(x)^2", Category: "Trigonometric", ExpectContains: []string{"sin", "x"}},
		{Integrand: "tan(x)", Category: "Trigonometric", ExpectContains: []string{"log"}},
		{Integrand: "sin(x)*cos(x)", Category: "Trigonometric", ExpectContains: []string{"sin"}}, // or cos
		{Integrand: "1/(1+sin(x))", Category: "Trigonometric", ExpectContains: []string{"tan"}},  // Weierstrass
		{Integrand: "1/(1+cos(x))", Category: "Trigonometric", ExpectContains: []string{"tan"}},
		{Integrand: "sec(x)", Category: "Trigonometric", ExpectContains: []string{"log"}},
		{Integrand: "sin(2*x)", Category: "Trigonometric", ExpectContains: []string{"cos"}},

		// === 3. Exponential/Logarithmic ===
		{Integrand: "exp(x)", Category: "Exponential", ExpectContains: []string{"exp"}},
		{Integrand: "x*exp(x)", Category: "Exponential", ExpectContains: []string{"x", "exp"}},
		{Integrand: "exp(x)*sin(x)", Category: "Exponential", ExpectContains: []string{"exp", "sin", "cos"}},
		{Integrand: "1/(1+exp(x))", Category: "Exponential", ExpectContains: []string{"x", "log"}},
		{Integrand: "log(x)", Category: "Logarithmic", ExpectContains: []string{"x", "log"}},
		{Integrand: "x*log(x)", Category: "Logarithmic", ExpectContains: []string{"2", "log"}},
		{Integrand: "log(x)/x", Category: "Logarithmic", ExpectContains: []string{"log"}},     // log(x)^2/2
		{Integrand: "1/(x*log(x))", Category: "Logarithmic", ExpectContains: []string{"log"}}, // log(log(x))

		// === 4. Algebraic (Radicals) ===
		{Integrand: "sqrt(x)", Category: "Algebraic", ExpectContains: []string{"x", "sqrt"}},
		{Integrand: "1/sqrt(x)", Category: "Algebraic", ExpectContains: []string{"sqrt"}}, // Recently fixed
		{Integrand: "sqrt(2*x+1)", Category: "Algebraic", ExpectContains: []string{"sqrt"}},
		{Integrand: "x*sqrt(1-x^2)", Category: "Algebraic", ExpectContains: []string{"1 - x^2"}},
		{Integrand: "1/sqrt(1-x^2)", Category: "Algebraic", ExpectContains: []string{"arcsin"}},
		{Integrand: "1/sqrt(x^2+1)", Category: "Algebraic", ExpectContains: []string{"arcsinh"}}, // log-equivalent form ok
		{Integrand: "1/sqrt(x^2-1)", Category: "Algebraic", ExpectContains: []string{"arccosh"}}, // log-equivalent form ok

		// === 5. Mixed / Tricky ===
		{Integrand: "exp(x^2)", Category: "Liouville", IsNonElementary: true},
		{Integrand: "sin(x^2)", Category: "Liouville", IsNonElementary: true},
		{Integrand: "exp(x)/x", Category: "Liouville", IsNonElementary: true}, // Ei
		{Integrand: "sin(x)/x", Category: "Liouville", IsNonElementary: true}, // Si
		{Integrand: "1/log(x)", Category: "Liouville", IsNonElementary: true}, // Li
		{Integrand: "log(log(x))", Category: "Liouville", IsNonElementary: true},

		// === 6. Edge Cases & Known Difficulties ===
		{Integrand: "1/sqrt(x^3+1)", Category: "Elliptic", IsNonElementary: true},
		{Integrand: "1/sqrt(1-x^4)", Category: "Elliptic", IsNonElementary: true},
		{Integrand: "sqrt(tan(x))", Category: "RadicalTrig", ExpectContains: []string{"log", "arctan", "sqrt"}}, // Trager Ex.
		{Integrand: "1/sqrt(tan(x))", Category: "RadicalTrig", ExpectContains: []string{"log", "arctan"}},
		{Integrand: "1/sqrt(sin(x))", Category: "RadicalTrig", ExpectContains: []string{"elliptic_f"}}, // Legendre F (integrate_trig_elliptic.go)
		{Integrand: "tan(x)/x", Category: "Mixed", IsNonElementary: true},
		{Integrand: "x/sin(x)", Category: "Mixed", ExpectContains: []string{"polylog(2"}}, // dilogarithm ladder (integrate_exp_polylog.go)
		{Integrand: "exp(x)*log(x)", Category: "Mixed", IsNonElementary: true},
		{Integrand: "sin(x)*log(x)", Category: "Mixed", IsNonElementary: true},
		{Integrand: "sqrt(x)*exp(x)", Category: "Mixed", IsNonElementary: true},

		// === 7. Nested Radicals (Test Robustness) ===
		{Integrand: "sqrt(1+sqrt(x))", Category: "NestedRadical", ExpectContains: []string{"sqrt"}},
		{Integrand: "1/sqrt(1+sqrt(x))", Category: "NestedRadical", ExpectContains: []string{"sqrt"}},
	}

	fmt.Printf("Starting Stress Test with %d integrals...\n", len(tests))

	passCount := 0
	failCount := 0
	nonElemCorrect := 0
	nonElemFail := 0

	for i, test := range tests {
		if test.KnownFailure {
			fmt.Printf("[%d] SKIPPED (Known Failure): %s\n", i, test.Integrand)
			continue
		}

		// Run in a safe closure to recover from panics
		func() {
			defer func() {
				if r := recover(); r != nil {
					fmt.Printf("[%d] PANIC: %s\nError: %v\n", i, test.Integrand, r)
					failCount++
				}
			}()

			res, err := IntegrateString(test.Integrand, "x")

			if err != nil {
				// Error usually means failed to integrate or parse
				fmt.Printf("[%d] ERROR: %s\nMessage: %v\n", i, test.Integrand, err)
				failCount++
				return
			}

			// Check results
			isNonElem := IsNoElementaryAnswerOutput(res) || strings.Contains(res, "Σ_") ||
				strings.Contains(res, "Ei(") || strings.Contains(res, "li(") ||
				strings.Contains(res, "Si(") || strings.Contains(res, "Ci(") ||
				strings.Contains(res, "erf(") || strings.Contains(res, "Li_2(") ||
				strings.Contains(res, "Hypergeometric1F1(") ||
				strings.Contains(res, "HypergeometricU(") ||
				strings.Contains(res, "Hypergeometric2F1(") ||
				strings.Contains(res, "WhittakerM(") ||
				strings.Contains(res, "WhittakerW(") ||
				strings.Contains(res, "BesselI(") ||
				strings.Contains(res, "BesselJ(") ||
				strings.Contains(res, "BesselK(") ||
				strings.Contains(res, "LaguerreL(") ||
				strings.Contains(res, "EllipticF(") || strings.Contains(res, "EllipticE(") ||
				strings.Contains(res, "FresnelS(") || strings.Contains(res, "FresnelC(") ||
				strings.Contains(res, "GammaInc(")

			if test.IsNonElementary {
				if isNonElem {
					nonElemCorrect++
					// fmt.Printf("[%d] PASS (Non-Elementary): %s\n", i, test.Integrand)
				} else {
					fmt.Printf("[%d] FAIL (Expected Non-Elementary): %s\nGot: %s\n", i, test.Integrand, res)
					nonElemFail++
				}
			} else {
				if isNonElem {
					fmt.Printf("[%d] FAIL (Expected Elementary): %s\nGot: %s\n", i, test.Integrand, res)
					failCount++
				} else {
					// Check for expected substrings
					allMatch := true
					for _, sub := range test.ExpectContains {
						if !stressContainsEquivalent(res, sub) {
							allMatch = false
							fmt.Printf("[%d] FAIL (Missing %s): %s\nGot: %s\n", i, sub, test.Integrand, res)
							break
						}
					}
					if allMatch {
						passCount++
						// fmt.Printf("[%d] PASS: %s\n", i, test.Integrand)
					} else {
						failCount++
					}
				}
			}
		}()
	}

	fmt.Printf("\n=== Stress Test Summary ===\n")
	fmt.Printf("Total Tests: %d\n", len(tests))
	fmt.Printf("Passed (Elementary): %d\n", passCount)
	fmt.Printf("Passed (Non-Elementary): %d\n", nonElemCorrect)
	fmt.Printf("Failed (Elementary): %d\n", failCount)
	fmt.Printf("Failed (Non-Elementary Detection): %d\n", nonElemFail)

	if failCount > 0 || nonElemFail > 0 {
		t.Errorf("Stress test failed with %d elementary errors and %d non-elementary detection errors", failCount, nonElemFail)
	}
}

func stressContainsEquivalent(res, sub string) bool {
	if strings.Contains(res, sub) {
		return true
	}
	compact := strings.ReplaceAll(res, " ", "")
	switch sub {
	case "1 - x^2":
		return strings.Contains(compact, "1+(-1)*x^2")
	case "arcsin":
		return strings.Contains(compact, "arctan((1+(-1)*x^2)^(1/2)/x^1)")
	case "arcsinh":
		return strings.Contains(compact, "log(") &&
			(strings.Contains(compact, "(1+x^2)^(1/2)") || strings.Contains(compact, "sqrt(1+x^2)"))
	case "arccosh":
		return strings.Contains(compact, "log(") &&
			(strings.Contains(compact, "(-1+x^2)^(1/2)") || strings.Contains(compact, "(x^2-1)^(1/2)") || strings.Contains(compact, "sqrt(x^2-1)"))
	default:
		return false
	}
}
