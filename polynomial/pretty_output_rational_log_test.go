package polynomial

import (
	"ferratica/parser"
	"strings"
	"testing"
)

func TestPrettyPrintRationalMonomialCancellationAndLogQuotient(t *testing.T) {
	const expr = "(x^6-3x+4x)/((2x+9)*(5x^19))"

	got, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString(%q) error: %v", expr, err)
	}

	// Pretty-output contract:
	// 1) No symbolic-residue Σ output (should be explicit quotient log),
	// 2) Quotient log argument stays in normalized x/(2*x+9) form,
	// 3) Result verifies by exact differentiation.
	if strings.Contains(got, "Σ_{") {
		t.Fatalf("expected explicit log quotient output, got %q", got)
	}
	if !strings.Contains(got, "log(x/(2*x + 9))") && !strings.Contains(got, "log(x / (2*x + 9))") {
		t.Fatalf("expected log quotient log(x/(2*x+9)), got %q", got)
	}
	if ver := VerifyByDifferentiation(expr, got, "x"); ver == nil || !ver.Valid {
		if ver == nil {
			t.Fatalf("verification returned nil for output %q", got)
		}
		t.Fatalf("output failed differentiation check: valid=%v details=%q error=%v output=%q", ver.Valid, ver.Details, ver.Error, got)
	}
}

func TestInternalLogCombinerExtractsExplicitLinearTerms(t *testing.T) {
	const expr = "(x^6-3x+4x)/((2x+9)*(5x^19))"

	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("Parse(%q) errors: %v", expr, errs)
	}

	fb := NewFieldBuilder("x")
	num, den, err := fb.BuildFraction(parsed)
	if err != nil {
		t.Fatalf("BuildFraction(%q) error: %v", expr, err)
	}

	// Match IntegrateString: reduce by gcd before integrating.
	if gcd, gcdErr := PolyGCD(num, den); gcdErr == nil && shouldCancelGCDInIntegrateString(gcd) {
		qNum, rNum, eNum := PolyDivide(num, gcd)
		qDen, rDen, eDen := PolyDivide(den, gcd)
		if eNum == nil && eDen == nil && rNum.IsZero() && rDen.IsZero() {
			num = qNum
			den = qDen
		}
	}

	res, err := Integrate(num, den, fb.Field)
	if err != nil {
		t.Fatalf("Integrate(%q) error: %v", expr, err)
	}
	if res == nil {
		t.Fatalf("Integrate(%q) returned nil result", expr)
	}
	if len(res.LogParts) != 2 {
		t.Fatalf("expected 2 raw LogParts, got %d (%v)", len(res.LogParts), res.LogParts)
	}

	for i, lp := range res.LogParts {
		coeff, arg, ok := tryExtractExplicitLogTerm(lp)
		if !ok {
			t.Fatalf("tryExtractExplicitLogTerm failed for LogPart[%d]=%v", i, lp)
		}
		if coeff == nil || coeff.IsZero() {
			t.Fatalf("extracted coeff is nil/zero for LogPart[%d]=%v", i, lp)
		}
		if arg == nil || arg.IsZero() || arg.IsOne() {
			t.Fatalf("extracted arg is nil/zero/one for LogPart[%d]=%v", i, lp)
		}
	}
}

func TestPrettyPrintQuadraticResidueLog(t *testing.T) {
	const expr = "1/(x^2-x-1)"

	got, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString(%q) error: %v", expr, err)
	}
	if strings.Contains(got, "Σ_") {
		t.Fatalf("expected explicit log output, got %q", got)
	}
	if !strings.Contains(got, "sqrt(5)") {
		t.Fatalf("expected sqrt(5) in output, got %q", got)
	}
	if !strings.Contains(got, "log(") {
		t.Fatalf("expected log(...) in output, got %q", got)
	}
}
