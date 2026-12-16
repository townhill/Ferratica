package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// Regression tests for Ferratica-o88a: the hyperexponential exact-core
// "special pole" reduction must preserve the symbolic exponential rate η = Dt/t.
//
// Previously integrateRationalSpecialPole hardcoded η = 1 (i.e. assumed D(t) = t),
// so for t = exp(x/y) (η = 1/y) it dropped the symbolic scale y and, worse, accepted
// non-constant numerators — emitting unverifiable primitives such as -log(x/c)/exp(x/y)
// for integrals that are actually non-elementary (exponential-integral / Ei).
//
// Source: Bronstein, "Symbolic Integration I", §5.1 (identity D(b·t^m)=(Db+m·η·b)·t^m)
// and Theorem 5.9.1 / eq. (5.16)-(5.17) (IntegrateHyperexponentialPolynomial, p.161):
// the antiderivative of a_i·t^i is v_i·t^i with v_i solving Dv_i + i·η·v_i = a_i; if no
// such v_i ∈ k exists, the integral is non-elementary over k(t).

// buildExpOverYField builds k(x, y)(t) with t = exp(x/y), so η = Dt/t = 1/y.
func buildExpOverYField(t *testing.T) (*DifferentialField, string) {
	t.Helper()
	field := NewDifferentialField("x")
	xOverY := NewRationalFunc(NewPolyVar("x"), NewPolyVar("y"))
	if err := field.AddExpExtension(xOverY, "t"); err != nil {
		t.Fatalf("AddExpExtension failed: %v", err)
	}
	return field, "t"
}

// TestSpecialPole_SymbolicRate_ConstantNumeratorKeepsRate checks that
// ∫ 1/t dx with t = exp(x/y) gives -y/t (NOT -1/t): the η = 1/y factor is kept.
func TestSpecialPole_SymbolicRate_ConstantNumeratorKeepsRate(t *testing.T) {
	field, fieldVar := buildExpOverYField(t)
	D := field.DerivOp

	num := NewPolyOverFieldConst(NewRationalOne())            // 1
	den := NewPolyOverFieldMonomial(fieldVar, rationalOne, 1) // t

	res, err := integrateRationalSpecialPole(num, den, D, fieldVar)
	if err != nil {
		t.Fatalf("integrateRationalSpecialPole error: %v", err)
	}
	if res == nil {
		t.Fatalf("expected a rational antiderivative for constant numerator, got nil")
	}

	// Verify D(res.num/res.den) == num/den exactly.
	cand, err := polyOverFieldFracToRationalFuncMultivariate(res.num, res.den)
	if err != nil {
		t.Fatalf("convert candidate failed: %v", err)
	}
	integrand, err := polyOverFieldFracToRationalFuncMultivariate(num, den)
	if err != nil {
		t.Fatalf("convert integrand failed: %v", err)
	}
	diff := D.DerivRationalFunc(cand).Sub(integrand).Simplify()
	if diff == nil || !diff.IsZero() {
		t.Fatalf("D(antiderivative) != integrand: candidate=%s diff=%s", cand, diff)
	}

	// The antiderivative numerator must carry the symbolic y (rate 1/y preserved),
	// not collapse to a bare integer like -1 (which would be the η=1 bug).
	got := cand.String()
	if !strings.Contains(got, "y") {
		t.Fatalf("expected symbolic rate y in antiderivative, got %q", got)
	}
}

// TestSpecialPole_NonConstantNumeratorBails checks that a special pole with a
// non-constant numerator (D(num) != 0) has no rational antiderivative of monomial
// form and the helper bails (returns nil), so the caller can classify it as
// non-elementary instead of emitting a bogus primitive.
func TestSpecialPole_NonConstantNumeratorBails(t *testing.T) {
	field, fieldVar := buildExpOverYField(t)
	D := field.DerivOp

	// num = 1/x^2 (depends on x, hence not constant under D); den = t.
	num := NewPolyOverFieldConst(NewRationalFunc(polyOne, NewPolyVar("x").Mul(NewPolyVar("x"))))
	den := NewPolyOverFieldMonomial(fieldVar, rationalOne, 1)

	res, err := integrateRationalSpecialPole(num, den, D, fieldVar)
	if err != nil {
		t.Fatalf("integrateRationalSpecialPole error: %v", err)
	}
	if res != nil {
		t.Fatalf("expected nil (no rational antiderivative) for non-constant numerator, got num=%s den=%s", res.num, res.den)
	}
}

// TestIntegrate_SymbolicRateExpElementaryFamily verifies that elementary
// hyperexponential integrands with a symbolic exponential scale produce primitives
// that differentiate back to the integrand. A reverted rate (η treated as 1 or -1)
// would fail these verifications.
func TestIntegrate_SymbolicRateExpElementaryFamily(t *testing.T) {
	cases := []string{
		"1/e^(x/y)",
		"x/e^(x/y)",
		"x^2/e^(x/y)",
		"(x^2+x+1)/e^(x/y)",
		"x/e^(x/(a+b))",
		"(2*x+3)/e^(x/y)",
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			got, err := IntegrateString(expr, "x", NoOpTracer{})
			if err != nil {
				t.Fatalf("IntegrateString error: %v", err)
			}
			ver := VerifyByDifferentiation(expr, got, "x")
			if ver == nil || !ver.Valid || ver.Skipped {
				t.Fatalf("primitive failed verification: got=%q ver=%+v", got, ver)
			}
		})
	}
}

func TestEiPhase3DirectDeclinesPureExponentialCarrier(t *testing.T) {
	pureCarrier, errs := parser.Parse("1/e^(x/y)")
	if len(errs) > 0 || pureCarrier == nil {
		t.Fatalf("parse pure carrier: %v", errs)
	}
	if got, ok := tryIntegrateEiPhase3Direct(pureCarrier, "x"); ok {
		t.Fatalf("Ei phase-3 direct should decline pure exponential carrier, got %q", got)
	}
}

// TestIntegrate_SymbolicRateExpEiFamily verifies the non-elementary (Ei) members
// of the family are integrated correctly through the exact Ei/Laurent recurrence,
// with the symbolic rate preserved (and the result differentiates back).
func TestIntegrate_SymbolicRateExpEiFamily(t *testing.T) {
	cases := []string{
		"1/(x*e^(x/y))",
		"log(x/c)/e^(x/y)",
		"x*log(x/c)/e^(x/y)",
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			got, err := IntegrateString(expr, "x", NoOpTracer{})
			if err != nil {
				t.Fatalf("IntegrateString error: %v", err)
			}
			if !strings.Contains(got, "Ei(") {
				t.Fatalf("expected Ei in result, got %q", got)
			}
			ver := VerifyByDifferentiation(expr, got, "x")
			if ver == nil || !ver.Valid || ver.Skipped {
				t.Fatalf("primitive failed verification: got=%q ver=%+v", got, ver)
			}
		})
	}
}

// TestIntegrate_SymbolicRateExpNonElementaryNoBogusPrimitive ensures that a Laurent
// exp integrand with a non-constant coefficient that the public engine does not yet
// reduce to Ei is reported as non-elementary rather than as a wrong elementary
// primitive (the original o88a symptom).
func TestIntegrate_SymbolicRateExpNonElementaryNoBogusPrimitive(t *testing.T) {
	expr := "1/(x^2*e^(x/y))"
	got, err := IntegrateString(expr, "x", NoOpTracer{})
	if err != nil {
		t.Fatalf("IntegrateString error: %v", err)
	}
	// Either a verified primitive (if a future engine reduces it) or an honest
	// non-elementary report — but never an unverified elementary primitive.
	if IsNoElementaryAnswerOutput(got) {
		return
	}
	ver := VerifyByDifferentiation(expr, got, "x")
	if ver == nil || !ver.Valid {
		t.Fatalf("engine returned an unverified primitive for %q: got=%q ver=%+v", expr, got, ver)
	}
}
