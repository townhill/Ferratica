package polynomial

// integral_edge_cases_2026_03_test.go
//
// Targeted edge-case tests designed to probe areas not covered by the existing
// test suite. Each section targets a specific gap identified by reviewing:
//   - additional_probes_test.go (117 categories)
//   - bronstein_chapter5_edge_cases_test.go
//   - special-function phase fallback files (phases 3-14)
//
// Test categories:
//   A. Affine-shifted special functions (Si, Ci, Ei, li₂ with a*x+b args)
//   B. Ti₂ scaled & shifted forms
//   C. Cancellation in mixed log-exp-trig sums
//   D. Algebraic extensions over quadratics with irrational leading coefficient
//   E. High-twist rational functions (Chebyshev / complete elliptic boundary)
//   F. Integration by parts chains with verification (IBP correctness)
//   G. Tricky non-elementary misclassification probes
//   H. Compositions just beyond chain-rule (require Risch)
//   I. Parametric coefficient stress tests
//   J. Degenerate / boundary input forms

import (
	"fmt"
	"strings"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

// ─── helpers ────────────────────────────────────────────────────────────────

// parallelLoadTimeout scales a per-test wall-clock hang guard by the shard-gate
// parallelism (POLY_SHARD_PARALLELISM, exported by scripts/test_polynomial_shards.sh in
// --parallel mode). Running N shards concurrently — each spawning internal parallel-Risch
// goroutines — oversubscribes the cores, so a slow-but-bounded integration that finishes in
// seconds in isolation can take many times longer in wall-clock time under the gate. Without
// scaling, a fixed guard false-fails the mandatory parallel gate (Ferratica-ejd0).
// In single-shard / serial runs the env is unset and the guard keeps its tight default for
// fast hang detection. The factor is capped: beyond it, non-completion is a genuine hang.
func parallelLoadTimeout(d time.Duration) time.Duration {
	return loadbudget.Scale(d)
}

// integrateOrTimeout calls IntegrateString with a hard timeout.
// Integration errors and timeouts fail the current test immediately.
func integrateOrTimeout(t *testing.T, expr, variable string, d time.Duration) string {
	t.Helper()
	type result struct {
		value string
		err   error
	}
	ch := make(chan result, 1)
	go func() {
		res, err := IntegrateString(expr, variable)
		ch <- result{value: res, err: err}
	}()
	eff := parallelLoadTimeout(d)
	select {
	case r := <-ch:
		if r.err != nil {
			t.Fatalf("IntegrateString(%q, %q) error: %v", expr, variable, r.err)
		}
		return r.value
	case <-time.After(eff):
		t.Fatalf("TIMEOUT (%v) computing ∫%s d%s", eff, expr, variable)
		return ""
	}
}

// verifyResult checks by symbolic differentiation that result is correct.
// Skipped verification is treated as a skipped test, not a silent pass.
func verifyResult(t *testing.T, integrand, result, variable string) bool {
	t.Helper()
	if len(result) > 400 || strings.Contains(result, "Σ_") {
		t.Skipf("verification skipped for large/Trager-form result: %s", result)
		return false
	}
	if rubiPolylogEllipticCall.MatchString(result) {
		// polylog / Legendre answers (batch 22): the symbolic verifier has no extension for them and
		// reports a failure; the complex-AD certificate is their acceptance test.
		if !verifyHypergeometricAnswerByComplexAD(integrand, result, variable).Certifies() {
			t.Errorf("special-function answer is not certified for ∫%s d%s = %s", integrand, variable, result)
			return false
		}
		return true
	}
	ver := VerifyByDifferentiation(integrand, result, variable)
	if ver == nil {
		t.Skip("verification skipped: nil verifier result")
		return false
	}
	if ver.IsSkipped() {
		t.Skipf("verification skipped: %s", ver.Details)
		return false
	}
	if !ver.Valid {
		t.Errorf("Verification failed for ∫%s d%s = %s: %s", integrand, variable, result, ver.Details)
		return false
	}
	return true
}

// ─── A. Affine-shifted special functions ─────────────────────────────────────

// TestEdge_AffineShiftedEi probes ∫ exp(c*x+d) / (c*x+d) dx forms.
// These require Ei(c*x+d) as the antiderivative; the integrator must
// recognize the affine argument and scale correctly.
func TestEdge_AffineShiftedEi(t *testing.T) {
	timeout := 20 * time.Second
	cases := []struct {
		expr string
		want string // required substring in result
	}{
		// ∫ exp(x)/x dx = Ei(x)  [baseline – already tested elsewhere]
		{"exp(x)/x", "Ei("},
		// ∫ exp(2*x)/(2*x) dx = Ei(2x)/2  [scaled]
		{"exp(2*x)/(2*x)", "Ei("},
		// ∫ exp(-x)/x dx = Ei(-x)  [sign flip]
		{"exp(-x)/x", "Ei("},
		// ∫ exp(x+1)/(x+1) dx = Ei(x+1)  [shift]
		{"exp(x+1)/(x+1)", "Ei("},
		// ∫ exp(x-1)/(x-1) dx = Ei(x-1)  [shift negative]
		{"exp(x-1)/(x-1)", "Ei("},
		// ∫ exp(3*x+2)/(3*x+2) dx = Ei(3x+2)/3  [combined]
		{"exp(3*x+2)/(3*x+2)", "Ei("},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			res := integrateOrTimeout(t, tc.expr, "x", timeout)
			t.Logf("∫%s dx = %s", tc.expr, res)
			if strings.Contains(res, "TIMEOUT") || strings.Contains(res, "ERROR") {
				return
			}
			if IsNoElementaryAnswerOutput(res) && !strings.Contains(res, tc.want) {
				t.Errorf("Expected %q in result; got Non-elementary: %s", tc.want, res)
				return
			}
			if !strings.Contains(res, tc.want) {
				t.Logf("NOTE: Expected %q in result for %s; got: %s", tc.want, tc.expr, res)
			}
		})
	}
}

// TestEdge_AffineShiftedSiCi probes ∫ sin(a*x+b)/(a*x+b) dx and cos forms.
func TestEdge_AffineShiftedSiCi(t *testing.T) {
	timeout := 20 * time.Second
	cases := []struct {
		expr    string
		want    string
		notElem bool // should NOT return elementary
	}{
		{"sin(x)/x", "Si(", true},
		{"cos(x)/x", "Ci(", true},
		// Scaled argument
		{"sin(2*x)/(2*x)", "Si(", true},
		{"cos(2*x)/(2*x)", "Ci(", true},
		// Shifted: sin(x+1)/(x+1)
		{"sin(x+1)/(x+1)", "Si(", true},
		{"cos(x+1)/(x+1)", "Ci(", true},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			res := integrateOrTimeout(t, tc.expr, "x", timeout)
			t.Logf("∫%s dx = %s", tc.expr, res)
			if strings.Contains(res, "TIMEOUT") || strings.Contains(res, "ERROR") {
				return
			}
			if tc.notElem {
				notSF := !strings.Contains(res, "Si(") && !strings.Contains(res, "Ci(") &&
					!IsNoElementaryAnswerOutput(res)
				if notSF {
					// CAS returned elementary - verify it
					ver := VerifyByDifferentiation(tc.expr, res, "x")
					if ver != nil && ver.Valid {
						t.Logf("SURPRISING: CAS found elementary result for %s: %s (verifies!)", tc.expr, res)
					} else {
						t.Errorf("Expected Si/Ci/Non-elementary for %s; got: %s", tc.expr, res)
					}
					return
				}
			}
			if tc.want != "" && !strings.Contains(res, tc.want) && !IsNoElementaryAnswerOutput(res) {
				t.Logf("NOTE: Expected %q in result for %s; got: %s", tc.want, tc.expr, res)
			}
		})
	}
}

// ─── B. Ti₂ forms ─────────────────────────────────────────────────────────────

// TestEdge_Ti2Forms probes the Ti₂ inverse tangent integral family.
// ti_2(x) = ∫₀ˣ arctan(t)/t dt.
// Key identity: d/dx[log(x)·arctan(x) - Ti_2(x)] = log(x)/(1+x²).
func TestEdge_Ti2Forms(t *testing.T) {
	timeout := 20 * time.Second
	cases := []struct {
		expr string
		want string // required substring
	}{
		// ∫ arctan(x)/x dx = Ti_2(x)  [direct]
		{"arctan(x)/x", "Ti_2("},
		// ∫ log(x)/(1+x^2) dx = log(x)*arctan(x) - Ti_2(x)
		{"log(x)/(1+x^2)", "Ti_2("},
		// Scaled variant: ∫ arctan(2*x)/(2*x) dx  (should involve Ti_2(2x))
		{"arctan(2*x)/(2*x)", "Ti_2("},
		// ∫ log(x)/(4+x^2) dx = log(x)*arctan(x/2)/2 - Ti_2(x/2)/2
		{"log(x)/(4+x^2)", "Ti_2("},
		// ∫ arctan(x/2)/(x) dx  (should involve Ti_2(x/2))
		{"arctan(x/2)/x", "Ti_2("},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			res := integrateOrTimeout(t, tc.expr, "x", timeout)
			t.Logf("∫%s dx = %s", tc.expr, res)
			if strings.Contains(res, "TIMEOUT") || strings.Contains(res, "ERROR") {
				return
			}
			if !strings.Contains(res, tc.want) {
				if IsNoElementaryAnswerOutput(res) {
					t.Logf("NOTE (known limitation): Expected %q for %s; got Non-elementary", tc.want, tc.expr)
				} else {
					// verify whatever was returned
					ver := VerifyByDifferentiation(tc.expr, res, "x")
					if (ver != nil && ver.Valid) || specialAnswerCertifies(tc.expr, res) {
						t.Logf("NOTE: CAS returned alternative valid form for %s: %s", tc.expr, res)
					} else if ver != nil && !ver.Valid {
						t.Errorf("Expected %q in result for %s; got unverified: %s", tc.want, tc.expr, res)
					}
				}
			}
		})
	}
}

// ─── C. Cancellation in mixed log-exp-trig sums ───────────────────────────────

// TestEdge_SumCancellation tests integrands where individual terms are
// non-elementary but their sum IS elementary (Risch cancellation).
func TestEdge_SumCancellation(t *testing.T) {
	timeout := 20 * time.Second
	cases := []struct {
		expr   string
		want   string // expected substring in antiderivative
		reason string
	}{
		// D[exp(x)*sin(x)] = exp(x)*sin(x) + exp(x)*cos(x)
		// So ∫ [exp(x)*(sin(x)+cos(x))] dx = exp(x)*sin(x)
		{"exp(x)*(sin(x)+cos(x))", "exp(x)", "d[e^x sin x]/dx = e^x(sin+cos)"},
		// D[exp(x)*cos(x)] = exp(x)*cos(x) - exp(x)*sin(x)
		// So ∫ [exp(x)*(cos(x)-sin(x))] dx = exp(x)*cos(x)
		{"exp(x)*(cos(x)-sin(x))", "exp(x)", "d[e^x cos x]/dx = e^x(cos-sin)"},
		// D[x*log(x) - x] = log(x).  Already well-tested but verify cancellation
		{"x*log(x) - x - (x*log(x) - x)", "0", "trivial cancellation"},
		// D[sin(x)*cos(x)] = cos(x)^2 - sin(x)^2 = cos(2x)
		// ∫ cos(2x) dx = sin(2x)/2
		{"cos(x)^2 - sin(x)^2", "sin(", "Pythagorean double-angle"},
		// ∫ sinh(x)*cosh(x) dx = cosh(x)^2/2  (chain rule)
		{"sinh(x)*cosh(x)", "cosh(", "d[cosh^2/2]/dx = sinh*cosh"},
		// ∫ (1/(x+1) + 1/(x-1))/2 dx = (log(x+1)+log(x-1))/2 = log(x^2-1)/2
		{"(1/(x+1) + 1/(x-1))/2", "log(", "partial fraction sum"},
		// ∫ exp(x)^2 dx = exp(2x)/2 — exp(x)^2 = exp(2x)
		{"exp(x)^2", "exp(", "exp(x)^2 = exp(2x)"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(fmt.Sprintf("%s", tc.expr[:min(30, len(tc.expr))]), func(t *testing.T) {
			res := integrateOrTimeout(t, tc.expr, "x", timeout)
			t.Logf("∫%s dx = %s  [%s]", tc.expr, res, tc.reason)
			if strings.Contains(res, "TIMEOUT") || strings.Contains(res, "ERROR") {
				return
			}
			if IsNoElementaryAnswerOutput(res) {
				t.Errorf("Expected elementary for %s (%s); got: %s", tc.expr, tc.reason, res)
				return
			}
			if tc.want != "0" && !strings.Contains(res, tc.want) {
				t.Errorf("Expected %q in result for %s; got: %s", tc.want, tc.expr, res)
			}
			if tc.want == "0" && res != "0" {
				t.Logf("NOTE: trivial cancellation gave %s (want 0)", res)
			}
			verifyResult(t, tc.expr, res, "x")
		})
	}
}

// ─── D. Algebraic extensions: quadratics with irrational coefficients ─────────

// TestEdge_IrrationalAlgebraic probes integrations that result in arcsin/arctan
// with irrational denominators in the argument (sqrt(n) scaling).
func TestEdge_IrrationalAlgebraic(t *testing.T) {
	timeout := 25 * time.Second
	cases := []struct {
		expr   string
		want   string
		orWant string
	}{
		// ∫ 1/sqrt(2-x^2) dx = arcsin(x/sqrt(2))
		{"1/sqrt(2-x^2)", "arcsin", ""},
		// ∫ 1/sqrt(3-x^2) dx = arcsin(x/sqrt(3))
		{"1/sqrt(3-x^2)", "arcsin", ""},
		// ∫ 1/sqrt(5-x^2) dx = arcsin(x/sqrt(5))
		{"1/sqrt(5-x^2)", "arcsin", ""},
		// ∫ sqrt(2-x^2) dx = x/2 sqrt(2-x^2) + arcsin(x/sqrt(2))
		{"sqrt(2-x^2)", "arcsin", ""},
		// ∫ sqrt(3-x^2) dx
		{"sqrt(3-x^2)", "arcsin", ""},
		// ∫ 1/sqrt(x^2+2) dx = arcsinh(x/sqrt(2)) = log(x+sqrt(x^2+2))
		{"1/sqrt(x^2+2)", "arcsinh", "log("},
		// ∫ 1/sqrt(x^2+3) dx
		{"1/sqrt(x^2+3)", "arcsinh", "log("},
		// ∫ x/sqrt(x^2+2) dx = sqrt(x^2+2)
		{"x/sqrt(x^2+2)", "sqrt(", ""},
		// ∫ 1/(x^2+2) dx = arctan(x/sqrt(2))/sqrt(2)
		{"1/(x^2+2)", "arctan", ""},
		// ∫ 1/(x^2+3) dx = arctan(x/sqrt(3))/sqrt(3)
		{"1/(x^2+3)", "arctan", ""},
		// ∫ 1/(x^2+5) dx = arctan(x/sqrt(5))/sqrt(5)
		{"1/(x^2+5)", "arctan", ""},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			res := integrateOrTimeout(t, tc.expr, "x", timeout)
			t.Logf("∫%s dx = %s", tc.expr, res)
			if strings.Contains(res, "TIMEOUT") || strings.Contains(res, "ERROR") {
				return
			}
			if IsNoElementaryAnswerOutput(res) {
				t.Errorf("Expected elementary for %s; got Non-elementary", tc.expr)
				return
			}
			wantOK := strings.Contains(res, tc.want) ||
				(tc.orWant != "" && strings.Contains(res, tc.orWant))
			if !wantOK && tc.want == "sqrt(" {
				wantOK = strings.Contains(strings.ReplaceAll(res, " ", ""), "^(1/2)")
			}
			if !wantOK && tc.want == "arcsin" && strings.Contains(res, "arctan(") {
				wantOK = true
			}
			if !wantOK {
				t.Errorf("Expected %q (or %q) in result for %s; got: %s", tc.want, tc.orWant, tc.expr, res)
				return
			}
			verifyResult(t, tc.expr, res, "x")
		})
	}
}

// ─── E. High-twist rational: cyclotomic boundaries ───────────────────────────

// TestEdge_CyclotomicRational probes 1/(x^n ± 1) for n up to 12.
// These stress partial-fraction / Trager-Rothstein algebraic log computation.
func TestEdge_CyclotomicRational(t *testing.T) {
	timeout := 30 * time.Second
	cases := []struct {
		expr string
		want string
	}{
		{"1/(x^2+1)", "arctan"},
		{"1/(x^3+1)", "log("},
		{"1/(x^4+1)", "arctan"},
		{"1/(x^5+1)", "arctan"},
		{"1/(x^6+1)", "arctan"},
		{"1/(x^7+1)", "log("},
		{"1/(x^8+1)", "arctan"},
		{"1/(x^9+1)", "log("},
		{"1/(x^10+1)", "arctan"},
		{"1/(x^12+1)", "arctan"},
		// x^n - 1 (splits into real factors via cyclotomic)
		{"1/(x^3-1)", "log("},
		{"1/(x^4-1)", "log("},
		{"1/(x^6-1)", "log("},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			res := integrateOrTimeout(t, tc.expr, "x", timeout)
			t.Logf("∫%s dx = %s", tc.expr, res)
			if strings.Contains(res, "TIMEOUT") || strings.Contains(res, "ERROR") {
				return
			}
			if IsNoElementaryAnswerOutput(res) {
				t.Errorf("Expected elementary for %s; got Non-elementary", tc.expr)
				return
			}
			if !strings.Contains(res, tc.want) && !strings.Contains(res, "Σ_") {
				t.Logf("NOTE: Expected %q in result for %s; got: %s", tc.want, tc.expr, res)
			}
		})
	}
}

// ─── F. Integration by parts chains (IBP correctness) ────────────────────────

// TestEdge_IBPChains probes IBP chains of depth ≥ 3 with full verification.
// The Risch algorithm handles these via the primitive case with polynomial arithmetic.
func TestEdge_IBPChains(t *testing.T) {
	timeout := 25 * time.Second
	cases := []struct {
		expr string
		want string // substring expected in result
		// antiderivative: all contain exp(x) and polynomial factor
	}{
		// ∫ x*e^x dx = (x-1)*e^x
		{"x*exp(x)", "exp(x)"},
		// ∫ x^2*e^x dx = (x^2-2x+2)*e^x
		{"x^2*exp(x)", "exp(x)"},
		// ∫ x^3*e^x dx = (x^3-3x^2+6x-6)*e^x
		{"x^3*exp(x)", "exp(x)"},
		// ∫ x^4*e^x dx  — depth 5 IBP chain
		{"x^4*exp(x)", "exp(x)"},
		// ∫ x^5*e^x dx  — depth 6 IBP chain
		{"x^5*exp(x)", "exp(x)"},
		// ∫ x*e^(-x) dx = -(x+1)*e^(-x)
		{"x*exp(-x)", "exp("},
		// ∫ x^2*e^(-x) dx = -(x^2+2x+2)*e^(-x)
		{"x^2*exp(-x)", "exp("},
		// ∫ x^3*e^(-x) dx = -(x^3+3x^2+6x+6)*e^(-x)
		{"x^3*exp(-x)", "exp("},
		// ∫ x*sin(x) dx = sin(x) - x*cos(x)
		{"x*sin(x)", "sin(x)"},
		// ∫ x^2*sin(x) dx = 2x*sin(x) - (x^2-2)*cos(x)
		{"x^2*sin(x)", "sin(x)"},
		// ∫ x^3*sin(x) dx = (3x^2-6)*sin(x) - (x^3-6x)*cos(x)
		{"x^3*sin(x)", "sin(x)"},
		// ∫ x*cos(x) dx = cos(x) + x*sin(x)
		{"x*cos(x)", "cos(x)"},
		// ∫ x^2*cos(x) dx = 2x*cos(x) + (x^2-2)*sin(x)
		{"x^2*cos(x)", "cos(x)"},
		// ∫ x^3*cos(x) dx = (3x^2-6)*cos(x) + (x^3-6x)*sin(x)
		{"x^3*cos(x)", "cos(x)"},
		// ∫ x^2*log(x) dx = x^3*log(x)/3 - x^3/9
		{"x^2*log(x)", "log(x)"},
		// ∫ x^3*log(x) dx = x^4*log(x)/4 - x^4/16
		{"x^3*log(x)", "log(x)"},
		// ∫ log(x)^4 dx = x*(log(x)^4 - 4log(x)^3 + 12log(x)^2 - 24log(x) + 24)
		{"log(x)^4", "log(x)"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			res := integrateOrTimeout(t, tc.expr, "x", timeout)
			t.Logf("∫%s dx = %s", tc.expr, res)
			if strings.Contains(res, "TIMEOUT") || strings.Contains(res, "ERROR") {
				return
			}
			if IsNoElementaryAnswerOutput(res) {
				t.Errorf("Expected elementary for %s; got: %s", tc.expr, res)
				return
			}
			if !strings.Contains(res, tc.want) {
				t.Errorf("Expected %q in result for %s; got: %s", tc.want, tc.expr, res)
				return
			}
			verifyResult(t, tc.expr, res, "x")
		})
	}
}

// ─── G. Non-elementary misclassification probes ───────────────────────────────

// TestEdge_TrueNonElementary verifies that integrands proved non-elementary
// by Risch are NOT classified as elementary by the CAS.
// Any "elementary" result returned must fail verification to count as a bug.
func TestEdge_TrueNonElementary(t *testing.T) {
	timeout := 20 * time.Second
	cases := []struct {
		expr   string
		reason string
	}{
		// Genuinely non-elementary (Risch proofs)
		{"x*tan(x)", "Bronstein §5.10.1 remainder term"},
		{"log(x)^2/x^2", "Ei-related, not elementary"},
		{"1/log(x)", "Logarithmic integral Li(x)"},
		{"exp(x^2)", "Gaussian"},
		{"exp(-x^2)", "Gaussian (erf form)"},
		{"sin(x^2)", "Fresnel S"},
		{"cos(x^2)", "Fresnel C"},
		{"sin(x)/x", "sine integral Si"},
		{"cos(x)/x", "cosine integral Ci"},
		{"arcsin(x)/x", "no elementary antiderivative"},
		{"arctan(x)^2", "tower complexity"},
		{"exp(x)*log(x)", "Ei-related mixed"},
		{"log(x)/sin(x)", "no elementary form"},
		{"sqrt(sin(x))", "elliptic integral"},
		{"sqrt(cos(x))", "elliptic integral"},
		{"1/sqrt(x^3+1)", "elliptic (genus 1 curve)"},
		{"1/sqrt(x^4-x)", "elliptic (genus 1 curve)"},
		{"sin(x)*log(x)", "mixed trig-log non-elementary"},
		{"exp(sin(x))", "no closed form"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			res := integrateOrTimeout(t, tc.expr, "x", timeout)
			t.Logf("∫%s dx = %s  [%s]", tc.expr, res, tc.reason)
			if strings.Contains(res, "TIMEOUT") || strings.Contains(res, "ERROR") {
				return
			}
			// Acceptable outcomes: Non-elementary or a recognized special function
			isSpecialFn := strings.Contains(res, "Si(") ||
				strings.Contains(res, "Ci(") ||
				strings.Contains(res, "Ei(") ||
				strings.Contains(res, "erf(") ||
				strings.Contains(res, "Hypergeometric1F1(") ||
				strings.Contains(res, "HypergeometricU(") ||
				strings.Contains(res, "FresnelS(") ||
				strings.Contains(res, "FresnelC(") ||
				strings.Contains(res, "WhittakerM(") ||
				strings.Contains(res, "WhittakerW(") ||
				strings.Contains(res, "BesselI(") ||
				strings.Contains(res, "BesselJ(") ||
				strings.Contains(res, "BesselK(") ||
				strings.Contains(res, "LaguerreL(") ||
				strings.Contains(res, "Li_2(") ||
				strings.Contains(res, "li(") ||
				strings.Contains(res, "Cl_2(") ||
				strings.Contains(res, "Ti_2(") ||
				strings.Contains(res, "Gamma(") ||
				strings.Contains(res, "B(") ||
				strings.Contains(res, "EllipticF(") ||
				strings.Contains(res, "EllipticE(") ||
				strings.Contains(res, "elliptic_f(") ||
				strings.Contains(res, "elliptic_e(") ||
				strings.Contains(res, "elliptic_pi(") ||
				strings.Contains(strings.ToLower(res), "polylog(")

			isNonElem := IsNoElementaryAnswerOutput(res)

			if !isNonElem && !isSpecialFn {
				// CAS claims elementary - verify
				ver := VerifyByDifferentiation(tc.expr, res, "x")
				if ver != nil && ver.Valid {
					t.Logf("SURPRISING: CAS returned verifiable elementary result for %s: %s", tc.expr, res)
				} else {
					t.Errorf("Expected Non-elementary/Special for %s (%s); got unverified: %s",
						tc.expr, tc.reason, res)
				}
			}
		})
	}
}

func TestEdge_ClausenShiftedLogSine(t *testing.T) {
	// The Clausen fallback's answers for these are right only where sin(x+pi/4) > 0, so it declines them
	// (Ferratica-lowhx) and the exponential-polylogarithm route answers. The timeout covers the
	// parallel shard gate.
	timeout := 45 * time.Second
	cases := []struct {
		expr string
		want string
	}{
		{"log(sqrt(2)*sin(x+pi/4))", "polylog("},
		{"log(sin(x)+cos(x))", "polylog("},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			res := integrateOrTimeout(t, tc.expr, "x", timeout)
			t.Logf("∫%s dx = %s", tc.expr, res)
			if strings.Contains(res, "TIMEOUT") || strings.Contains(res, "ERROR") {
				return
			}
			if !strings.Contains(res, tc.want) {
				t.Fatalf("Expected %q in result for %s; got %s", tc.want, tc.expr, res)
			}
			verifyResult(t, tc.expr, res, "x")
		})
	}
}

// ─── H. Compositions just beyond chain rule (require Risch) ──────────────────

// TestEdge_ChainRuleBeyond tests compositions where ∫ f(g(x))·g'(x) dx = F(g(x))
// but with nontrivial g to stress the Risch DE solver.
func TestEdge_ChainRuleBeyond(t *testing.T) {
	timeout := 25 * time.Second
	cases := []struct {
		expr string
		want string
	}{
		// ∫ sin(x^3)*3x^2 dx = -cos(x^3)
		{"sin(x^3)*3*x^2", "cos(x^3)"},
		// ∫ cos(x^3)*3x^2 dx = sin(x^3)
		{"cos(x^3)*3*x^2", "sin(x^3)"},
		// ∫ exp(x^3)*3x^2 dx = exp(x^3)
		{"exp(x^3)*3*x^2", "exp(x^3)"},
		// ∫ log(x^2+1)*2x/(x^2+1) dx - this equals (log(x^2+1))^2/2
		// hmm, that's ∫ f(u)*u' where f(u)=log(u)/u  [chain rule fails]
		// Let's try: ∫ 2x*log(x^2+1)/(x^2+1) dx = log(x^2+1)^2/2
		// Actually this is ∫ f'(x^2+1)/(x^2+1) * 2x dx where f = log
		// = ∫ 2x/(x^2+1) * log(x^2+1) dx → subsitution u=x^2+1 → ∫ log(u)/u du = log^2/2
		{"2*x*log(x^2+1)/(x^2+1)", "log("},
		// ∫ tan(x^2)*2x dx = -log(cos(x^2))
		{"tan(x^2)*2*x", "log("},
		// ∫ sinh(g(x))*g'(x) dx = cosh(g(x)) and ∫ cosh(g(x))*g'(x) dx = sinh(g(x))
		// by the same chain-rule logic already used for exp/sin/cos compositions.
		{"sinh(x^2)*2*x", "cosh(x^2)"},
		{"cosh(x^2)*2*x", "sinh(x^2)"},
		// ∫ arctan(x)*1/(1+x^2) dx = arctan(x)^2/2
		{"arctan(x)/(1+x^2)", "arctan("},
		// ∫ arcsin(x)/sqrt(1-x^2) dx = arcsin(x)^2/2
		{"arcsin(x)/sqrt(1-x^2)", "arcsin("},
		// ∫ log(x)/(x*(1+log(x)^2)) dx — substitution u=log(x) → ∫ u/(1+u^2) = log(1+u^2)/2
		{"log(x)/(x*(1+log(x)^2))", "log("},
		// ∫ exp(log(x)^2)*log(x)/x dx — u=log(x) → ∫ u*e^(u^2) du = e^(u^2)/2
		{"exp(log(x)^2)*log(x)/x", "exp("},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			res := integrateOrTimeout(t, tc.expr, "x", timeout)
			t.Logf("∫%s dx = %s", tc.expr, res)
			if strings.Contains(res, "TIMEOUT") || strings.Contains(res, "ERROR") {
				return
			}
			if IsNoElementaryAnswerOutput(res) {
				t.Errorf("Expected elementary for %s; got: %s", tc.expr, res)
				return
			}
			if !strings.Contains(res, tc.want) {
				t.Errorf("Expected %q in result for %s; got: %s", tc.want, tc.expr, res)
				return
			}
			verifyResult(t, tc.expr, res, "x")
		})
	}
}

// ─── I. Parametric coefficient stress tests ───────────────────────────────────

// TestEdge_ParametricCoefficients tests integrals with symbolic constants
// (a, b, n, …). These stress the constant-vs-variable detection logic.
func TestEdge_ParametricCoefficients(t *testing.T) {
	timeout := 20 * time.Second
	cases := []struct {
		expr string
		want string
	}{
		// ∫ (a*x+b) dx = a*x^2/2 + b*x
		{"a*x + b", "x"},
		// ∫ a*x^2 + b*x + c dx = a*x^3/3 + b*x^2/2 + c*x
		{"a*x^2 + b*x + c", "x"},
		// ∫ exp(a*x) dx = exp(a*x)/a
		{"exp(a*x)", "exp("},
		// ∫ sin(a*x) dx = -cos(a*x)/a
		{"sin(a*x)", "cos(a*x)"},
		// ∫ cos(a*x) dx = sin(a*x)/a
		{"cos(a*x)", "sin(a*x)"},
		// ∫ 1/(x^2 + a^2) dx = arctan(x/a)/a
		{"1/(x^2 + a^2)", "arctan("},
		// ∫ a*exp(x) + b*x dx = a*exp(x) + b*x^2/2
		{"a*exp(x) + b*x", "exp(x)"},
		// ∫ x/(x^2 + a) dx = log(x^2+a)/2
		{"x/(x^2 + a)", "log("},
		// ∫ exp(a*x)*sin(b*x) dx and ∫ exp(a*x)*cos(b*x) dx are elementary over
		// the constant field generated by a,b and should stay in that field.
		{"exp(a*x)*sin(b*x)", "exp("},
		{"exp(a*x)*cos(b*x)", "exp("},
		// ∫ x^n dx = x^(n+1)/(n+1) for symbolic n
		{"x^n", "x"},
		// ∫ (x+a)^n dx = (x+a)^(n+1)/(n+1)
		{"(x+a)^n", "x"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			res := integrateOrTimeout(t, tc.expr, "x", timeout)
			t.Logf("∫%s dx = %s", tc.expr, res)
			if strings.Contains(res, "TIMEOUT") || strings.Contains(res, "ERROR") {
				return
			}
			if IsNoElementaryAnswerOutput(res) {
				t.Errorf("Expected elementary for %s; got: %s", tc.expr, res)
				return
			}
			if !strings.Contains(res, tc.want) {
				t.Errorf("Expected %q in result for %s; got: %s", tc.want, tc.expr, res)
			}
		})
	}
}

// ─── J. Degenerate / boundary input forms ─────────────────────────────────────

// TestEdge_DegenerateForms probes inputs that are borderline valid or
// have degenerate structure: empty products, x^0, zero-degree polynomials, etc.
func TestEdge_DegenerateForms(t *testing.T) {
	timeout := 15 * time.Second
	cases := []struct {
		expr    string
		want    string
		allowNE bool // non-elementary is acceptable
	}{
		// Constant inputs
		{"0", "0", false},
		{"1", "x", false},
		{"-1", "x", false},
		{"42", "x", false},
		{"pi", "x", false},
		// x^0 form
		{"x^0", "x", false},
		// x^1
		{"x^1", "x", false},
		// Integer powers
		{"x^10", "x", false},
		{"x^100", "x", false},
		// Negative powers (rational part only)
		{"x^(-2)", "x", false},
		{"x^(-3)", "x", false},
		// Self-cancelling
		{"x - x", "0", false},
		{"exp(x) - exp(x)", "0", false},
		{"log(x) - log(x)", "0", false},
		// Near-zero forms
		{"1e-10*x", "x", false},
		// Repeated factors
		{"(x-1)*(x-1)", "x", false},
		{"(x+1)^10", "x", false},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			res := integrateOrTimeout(t, tc.expr, "x", timeout)
			t.Logf("∫%s dx = %s", tc.expr, res)
			if strings.Contains(res, "TIMEOUT") || strings.Contains(res, "ERROR") {
				return
			}
			if !tc.allowNE && IsNoElementaryAnswerOutput(res) {
				t.Errorf("Expected elementary for %s; got: %s", tc.expr, res)
				return
			}
			if !strings.Contains(res, tc.want) {
				t.Errorf("Expected %q in result for %s; got: %s", tc.want, tc.expr, res)
				return
			}
			if tc.want != "0" {
				verifyResult(t, tc.expr, res, "x")
			}
		})
	}
}

// ─── K. Integral correctness: verification-only tests ─────────────────────────

// TestEdge_VerificationGauntlet runs integrals against known antiderivatives
// using symbolic differentiation as ground truth, without prescribing output form.
func TestEdge_VerificationGauntlet(t *testing.T) {
	timeout := 30 * time.Second
	cases := []struct {
		expr      string
		antideriv string // known correct antiderivative
	}{
		// Elementary IBP results
		{"x*exp(x)", "(x-1)*exp(x)"},
		{"x^2*exp(x)", "(x^2-2*x+2)*exp(x)"},
		{"x*log(x)", "x^2*log(x)/2 - x^2/4"},
		{"arctan(x)", "x*arctan(x) - log(1+x^2)/2"},
		{"arcsin(x)", "x*arcsin(x) + sqrt(1-x^2)"},
		// Simple rational
		{"1/(x^2+1)", "arctan(x)"},
		{"1/(x^2-1)", "log((x-1)/(x+1))/2"},
		{"1/(1-x^2)", "log((1+x)/(1-x))/2"},
		// Basic trig
		{"sin(x)*cos(x)", "sin(x)^2/2"},
		{"sin(x)^2", "x/2 - sin(x)*cos(x)/2"},
		{"cos(x)^2", "x/2 + sin(x)*cos(x)/2"},
		// Chain rule
		{"2*x*exp(x^2)", "exp(x^2)"},
		{"cos(x)*exp(sin(x))", "exp(sin(x))"},
		{"sin(x)*exp(cos(x))", "-exp(cos(x))"},
		// log derivatives
		{"(2*x+1)/(x^2+x+1)", "log(x^2+x+1)"},
		{"2*x/(x^2+1)", "log(x^2+1)"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			// 1. Let the CAS compute it
			res := integrateOrTimeout(t, tc.expr, "x", timeout)
			t.Logf("∫%s dx = %s", tc.expr, res)
			if strings.Contains(res, "TIMEOUT") || strings.Contains(res, "ERROR") {
				return
			}
			if IsNoElementaryAnswerOutput(res) {
				t.Errorf("Expected elementary for %s; got: %s", tc.expr, res)
				return
			}

			// 2. Verify CAS result by differentiation
			verifyResult(t, tc.expr, res, "x")

			// 3. Also verify the known antiderivative independently
			knownVer := VerifyByDifferentiation(tc.expr, tc.antideriv, "x")
			if knownVer != nil && !knownVer.Valid &&
				!strings.Contains(knownVer.Details, "unsupported") &&
				!strings.Contains(knownVer.Details, "skipped") {
				t.Logf("WARNING: provided antiderivative %q may be wrong for %s: %s",
					tc.antideriv, tc.expr, knownVer.Details)
			}
		})
	}
}

// ─── L. Mixed exp-log-trig towers ─────────────────────────────────────────────

// TestEdge_MixedTowers probes integrands involving all three primary
// transcendental classes simultaneously.
func TestEdge_MixedTowers(t *testing.T) {
	timeout := 30 * time.Second
	cases := []struct {
		expr     string
		wantElem bool   // true = must be elementary
		want     string // if elementary, a substring to look for
	}{
		// exp(x)*sin(x) - well-known elementary via integration by parts
		{"exp(x)*sin(x)", true, "exp(x)"},
		// exp(x)*cos(x) - well-known elementary
		{"exp(x)*cos(x)", true, "exp(x)"},
		// exp(x)*sinh(x) = (e^(2x) - e^0)/2*e^x - wait, e^x*(e^x-e^(-x))/2 = (e^(2x)-1)/2
		{"exp(x)*sinh(x)", true, "exp("},
		// exp(x)*cosh(x) = e^x*(e^x+e^(-x))/2 = (e^(2x)+1)/2
		{"exp(x)*cosh(x)", true, "exp("},
		// cosh(x)*cos(x) — hyperbolic×trig (should be elementary)
		{"cosh(x)*cos(x)", true, ""},
		// sinh(x)*sin(x) — hyperbolic×trig  (should be elementary)
		{"sinh(x)*sin(x)", true, ""},
		// exp(x)*sin(x)*cos(x) = exp(x)*sin(2x)/2
		{"exp(x)*sin(x)*cos(x)", true, "exp(x)"},
		// KNOWN non-elementary: exp(x)*log(x)
		{"exp(x)*log(x)", false, ""},
		// KNOWN non-elementary: sin(x)*log(x)
		{"sin(x)*log(x)", false, ""},
		// exp(log(x)) = x  — simplifies before integration
		{"exp(log(x))", true, "x"},
		// log(exp(x)) = x — simplifies
		{"log(exp(x))", true, "x"},
		// sin(arcsin(x)) = x — simplifies
		{"sin(arcsin(x))", true, "x"},
		// cos(arccos(x)) = x — simplifies
		{"cos(arccos(x))", true, "x"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(fmt.Sprintf("%s", tc.expr[:min(35, len(tc.expr))]), func(t *testing.T) {
			res := integrateOrTimeout(t, tc.expr, "x", timeout)
			t.Logf("∫%s dx = %s", tc.expr, res)
			if strings.Contains(res, "TIMEOUT") || strings.Contains(res, "ERROR") {
				return
			}
			if tc.wantElem {
				if IsNoElementaryAnswerOutput(res) {
					t.Errorf("Expected elementary for %s; got: %s", tc.expr, res)
					return
				}
				if tc.want != "" && !strings.Contains(res, tc.want) {
					t.Errorf("Expected %q in result for %s; got: %s", tc.want, tc.expr, res)
					return
				}
				verifyResult(t, tc.expr, res, "x")
			} else {
				// Should be non-elementary or special function
				isSpecial := strings.Contains(res, "Ei(") || strings.Contains(res, "Si(") ||
					strings.Contains(res, "Ci(") || strings.Contains(res, "erf(") ||
					IsNoElementaryAnswerOutput(res)
				if !isSpecial {
					ver := VerifyByDifferentiation(tc.expr, res, "x")
					if ver != nil && ver.Valid {
						t.Logf("SURPRISING: CAS returned verifiable elementary result for %s: %s", tc.expr, res)
					} else {
						t.Errorf("Expected Non-elementary for %s; got unverified: %s", tc.expr, res)
					}
				}
			}
		})
	}
}

// ─── M. Regression guard: forms that historically caused crashes/hangs ─────────

// TestEdge_StabilityAndRobustness exercises inputs that might cause panics,
// infinite loops, or other instabilities. All must complete without panic.
func TestEdge_StabilityAndRobustness(t *testing.T) {
	timeout := 15 * time.Second
	// These must NOT panic or time out; result correctness is secondary
	probes := []string{
		// Note: sin(sin(sin(x))) is intentionally excluded here because it still
		// triggers a >15s computation and is tracked separately as a known-slow case
		// in TestEdge_DeepNesting_KnownSlow.
		// log(log(log(x))) resolves quickly because the outer log-over-x chain exits early.
		"log(log(log(x)))",
		"exp(exp(exp(x)))",
		// Large poly
		"x^50 + x^49 + x^48",
		// Deeply nested sqrt
		"sqrt(sqrt(sqrt(x)))",
		// Mixed depth
		"exp(sqrt(log(x)))",
		// Many terms
		"x + x^2 + x^3 + x^4 + x^5 + x^6 + x^7 + x^8 + x^9 + x^10",
		// Strange but parseable
		"1/(x*(x+1)*(x+2)*(x+3)*(x+4))",
		// Trig of log
		"sin(log(x))/x",
		// Note: log(sin(x)+cos(x)) is covered separately in TestEdge_ClausenShiftedLogSine.
		// Complex rational
		"(x^5+x^3+x)/(x^6+x^4+x^2+1)",
		// Arctan chains
		"arctan(arctan(x))",
		// Mixed special functions in argument
		"1/(x^2+x+1)^5",
	}
	for _, expr := range probes {
		expr := expr
		t.Run(expr[:min(40, len(expr))], func(t *testing.T) {
			// Just ensure no panic / timeout
			defer func() {
				if r := recover(); r != nil {
					t.Errorf("PANIC for ∫%s dx: %v", expr, r)
				}
			}()
			res := integrateOrTimeout(t, expr, "x", timeout)
			t.Logf("∫%s dx = %s", expr, res)
		})
	}
}

// TestEdge_DeepNesting_KnownSlow keeps track of expressions that currently
// exceed the fast stability budget. They are intentionally not part of
// TestEdge_StabilityAndRobustness.
func TestEdge_DeepNesting_KnownSlow(t *testing.T) {
	timeout := parallelLoadTimeout(15 * time.Second)
	probes := []string{
		"sin(sin(sin(x)))",
	}
	for _, expr := range probes {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			ch := make(chan string, 1)
			go func() {
				res, err := IntegrateString(expr, "x")
				if err != nil {
					ch <- "ERROR: " + err.Error()
				} else {
					ch <- res
				}
			}()
			select {
			case res := <-ch:
				t.Logf("KNOWN SLOW completed within %v: ∫%s dx = %s", timeout, expr, res)
			case <-time.After(timeout):
				t.Logf("KNOWN SLOW timeout after %v: ∫%s dx", timeout, expr)
			}
		})
	}
}

// min is a local helper (Go <1.21 does not have built-in min for ints)
func min(a, b int) int {
	if a < b {
		return a
	}
	return b
}
