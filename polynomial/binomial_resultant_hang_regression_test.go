package polynomial

import (
	"strings"
	"testing"
	"time"
)

func TestIntegrateRational_OneOverX105Plus1DoesNotHang(t *testing.T) {
	// Regression: 1/(x^105+1) previously triggered a combinatorial factor-recombination
	// blowup inside resultant factorization (Rothstein–Trager residue reduction).
	//
	// We don't assert an exact closed form; we only require it terminates and returns
	// a sensible Rothstein–Trager-style logarithmic answer.
	const expr = "1/(x^105+1)"

	got, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString(%q) error: %v", expr, err)
	}
	if IsNoElementaryAnswerOutput(got) {
		t.Fatalf("expected elementary/log form, got %q", got)
	}
	if !strings.Contains(got, "log(") {
		t.Fatalf("expected log(...) in output, got %q", got)
	}
	if !strings.Contains(got, "Σ_{") {
		// It might simplify to explicit logs for some degrees, but degree 105 should
		// remain in symbolic-sum form in this codebase.
		t.Fatalf("expected symbolic sum form (Σ_{...}), got %q", got)
	}
}

func TestIntegrateRational_OneOverX15Plus1_UsesSymbolicSumFastPath(t *testing.T) {
	const expr = "1/(x^15+1)"

	got, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString(%q) error: %v", expr, err)
	}
	if IsNoElementaryAnswerOutput(got) {
		t.Fatalf("expected elementary/log form, got %q", got)
	}
	if !strings.Contains(got, "Σ_{z:z^15+1=0}") {
		t.Fatalf("expected symbolic root-sum form, got %q", got)
	}
	if !strings.Contains(got, "log(x - z)") {
		t.Fatalf("expected log(x-z) summands, got %q", got)
	}
}

func TestIntegrateRational_OneOverX5Plus1_UsesSymbolicSumFastPath(t *testing.T) {
	const expr = "1/(x^5+1)"

	got, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString(%q) error: %v", expr, err)
	}
	if IsNoElementaryAnswerOutput(got) {
		t.Fatalf("expected elementary/log form, got %q", got)
	}
	if !strings.Contains(got, "Σ_{z:z^5+1=0}") {
		t.Fatalf("expected symbolic root-sum form, got %q", got)
	}
	if !strings.Contains(got, "log(x - z)") {
		t.Fatalf("expected log(x-z) summands, got %q", got)
	}
}

func TestIntegrateRational_PolynomialOverX5Plus1_UsesSymbolicSumFastPath(t *testing.T) {
	const expr = "(x^2+1)/(x^5+1)"

	got, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString(%q) error: %v", expr, err)
	}
	if IsNoElementaryAnswerOutput(got) {
		t.Fatalf("expected elementary/log form, got %q", got)
	}
	if !strings.Contains(got, "Σ_{z:z^5+1=0}") {
		t.Fatalf("expected symbolic root-sum form, got %q", got)
	}
	if !strings.Contains(got, "log(x - z)") {
		t.Fatalf("expected log(x-z) summands, got %q", got)
	}
	if !strings.Contains(got, "(1 + z^2)/(5*z^4)") && !strings.Contains(got, "(z^2 + 1)/(5*z^4)") {
		t.Fatalf("expected residue numerator P(z)/(5*z^4), got %q", got)
	}
}

func TestIntegrateRational_OneOverX300Plus1_UsesSymbolicSumFastPath(t *testing.T) {
	const expr = "1/(x^300+1)"

	got, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString(%q) error: %v", expr, err)
	}
	if IsNoElementaryAnswerOutput(got) {
		t.Fatalf("expected elementary/log form, got %q", got)
	}
	if !strings.Contains(got, "Σ_{z:z^300+1=0}") {
		t.Fatalf("expected symbolic root-sum form, got %q", got)
	}
	if !strings.Contains(got, "log(x - z)") {
		t.Fatalf("expected log(x-z) summands, got %q", got)
	}
}

// Ferratica-2hdo: process isolation replaces an unjoined goroutine raced against
// time.After. IntegrateString's TimeLimit is cooperative and cannot interrupt a single exact
// operation, so a timed-out worker used to keep running beside every later test.
func init() {
	BLRegisterSubprocCase("binomial-resultant/log-power-repeated", func(t *testing.T) {
		const expr = "1/(x*(x^5+1)^2)"

		got, err := IntegrateString(expr, "x")

		if err != nil {
			t.Fatalf("IntegrateString(%q) error: %v", expr, err)
		}
		if IsNoElementaryAnswerOutput(got) {
			t.Fatalf("IntegrateString(%q) returned non-elementary", expr)
		}
		if !strings.Contains(got, "log(") {
			t.Fatalf("IntegrateString(%q) = %q, want logarithmic output", expr, got)
		}
		ver := VerifyByDifferentiation(expr, got, "x")
		if ver == nil || !ver.Valid {
			t.Fatalf("verification failed for %q => %q: %+v", expr, got, ver)
		}
	})
}

func TestIntegrateRational_LogPowerRepeatedBinomialDoesNotHang(t *testing.T) {
	BLRunBounded(t, "binomial-resultant/log-power-repeated", parallelLoadTimeout(5*time.Second))
}

func TestIntegrateRational_LogPowerRationalSubstitutionVariant(t *testing.T) {
	const expr = "(x^6+1)/(x*(x^3+2))"

	got, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString(%q) error: %v", expr, err)
	}
	if IsNoElementaryAnswerOutput(got) {
		t.Fatalf("IntegrateString(%q) returned non-elementary", expr)
	}
	ver := VerifyByDifferentiation(expr, got, "x")
	if ver == nil || !ver.Valid {
		t.Fatalf("verification failed for %q => %q: %+v", expr, got, ver)
	}
}

func TestIntegrateRational_LogPowerExpandedCommonFactorRadical(t *testing.T) {
	tests := []string{
		"(1+2*x^8)*sqrt(1+x^8)/(x+2*x^9+x^17)",
		"(1+2*x^4)*sqrt(1+x^4)/(x+2*x^5+x^9)",
	}

	for _, expr := range tests {
		t.Run(expr, func(t *testing.T) {
			got, err := IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", expr, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) returned non-elementary", expr)
			}
			ver := VerifyByDifferentiation(expr, got, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q => %q: %+v", expr, got, ver)
			}
		})
	}
}
