package polynomial

import (
	"math/big"
	"strings"
	"testing"
	"time"
)

// Regression for Ferratica-kjrd.
//
// ApplyRiobooSimplification split a result's logarithmic terms into two lists without
// keeping them disjoint. It republished EVERY source term in result.LogParts and then
// OVERWROTE result.RealLogParts/ArctanParts with the real forms it had produced. But
// LogToReal converts only residues whose defining polynomial s_i(z) is constant — a RootSum
// residue is deliberately skipped and left for the symbolic-sum formatter. The consumers
// (VerifyIntegrationResult, formatLogPartsForResult) resolved the resulting overlap with a
// wholesale "a non-empty RealLogParts supersedes LogParts" rule, so the skipped RootSum
// residues were annihilated: present in neither representation.
//
// Mathematically the loss is invisible in the core. For ∫log(sin x)/(1+sin x) dx the
// Bronstein §5.8 primitive reduction succeeds exactly: on the u = tan(x/2) chart with
// t = log(sin x), eq. (5.13) a = Db + (m+1)c·Dt solves with c = 0 and b = -2/(1+u), giving
// q0 = -2t/(1+u), and the residual p - Dq0 = (1-u)/u lies in the lower field k = ℚ(x)(u).
// Its integral 2·log(u) - log(1+u²) - 2·arctan(u) is where the terms were lost: log(u) has
// a RootSum coefficient, so it was dropped, and the surviving fragment no longer
// differentiated back to the integrand — reporting a non-elementary integral.
//
// The fix is exclusive ownership plus a transactional, derivative-verified commit.

// tanHalfPrimitiveFamily are integrands whose primitive reduction leaves a lower-field
// residual that mixes convertible and RootSum residues — the general family, not just the
// reported instance.
var tanHalfPrimitiveFamily = []struct {
	name      string
	integrand string
}{
	{"kjrd-reported", "log(sin(x))/(1+sin(x))"},
	{"cos-variant", "log(cos(x))/(1+cos(x))"},
	{"sin-minus", "log(sin(x))/(1-sin(x))"},
	{"scaled-log", "log(sin(x))/(2+2*sin(x))"},
}

// TestRiobooLosslessPartition_PrimitiveFamilyIntegrates is the end-to-end acceptance check:
// each integrand must produce an elementary primitive that differentiates back to it.
func TestRiobooLosslessPartition_PrimitiveFamilyIntegrates(t *testing.T) {
	for _, tc := range tanHalfPrimitiveFamily {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got := integrateWithin(t, tc.integrand, 120*time.Second)
			if isNonElementaryOutputString(got) {
				t.Fatalf("%s: expected an elementary primitive, got %q", tc.integrand, got)
			}
			if containsExposedInternalVar(got, "x") {
				t.Fatalf("%s: primitive leaks an internal tower variable: %.200s", tc.integrand, got)
			}
			if !verifyAntiderivativeNumeric(tc.integrand, got, "x", nil) {
				t.Fatalf("%s: primitive failed the numeric derivative check: %.200s", tc.integrand, got)
			}
		})
	}
}

// TestRiobooLosslessPartition_ReportedIntegralKeepsEveryTerm pins the specific loss. The
// answer must retain the RootSum-derived log(tan(x/2)) term alongside the converted real
// log and arctangent; dropping any one of them still "looks" like a plausible answer, which
// is exactly how the bug stayed silent.
func TestRiobooLosslessPartition_ReportedIntegralKeepsEveryTerm(t *testing.T) {
	got := integrateWithin(t, "log(sin(x))/(1+sin(x))", 120*time.Second)
	if isNonElementaryOutputString(got) {
		t.Fatalf("expected an elementary primitive, got %q", got)
	}
	for _, want := range []string{"log(sin(x))", "tan((1/2)*x)", "arctan("} {
		if !strings.Contains(got, want) {
			t.Fatalf("primitive is missing %q: %s", want, got)
		}
	}
	// The RootSum residue at u = 0 contributes 2*log(tan(x/2)); it is the term the old
	// preference rule annihilated.
	if !strings.Contains(got, "log(tan((1/2)*x))") {
		t.Fatalf("primitive dropped the RootSum log term 2*log(tan(x/2)): %s", got)
	}
	if !verifyAntiderivativeNumeric("log(sin(x))/(1+sin(x))", got, "x", nil) {
		t.Fatalf("primitive failed the numeric derivative check: %s", got)
	}
}

// mixedRiobooResult builds a result holding one convertible residue (-1)*log(u^2+1) and one
// RootSum residue Σ_{z: -z+2 = 0} z*log(u) — the exact shape produced for the lower-field
// residual (1-u)/u of the reported integral.
func mixedRiobooResult() *IntegrationResult {
	convertible := LogPart{
		CoeffPoly: NewPolyOverFieldConst(NewRationalConst(big.NewRat(-1, 1))),
		ArgPoly: NewPolyOverFieldMonomial("u", rationalOne, 2).
			Add(NewPolyOverFieldConst(rationalOne)),
	}
	rootSum := LogPart{
		CoeffPoly: NewPolyOverFieldMonomial("z", NewRationalConst(big.NewRat(-1, 1)), 1).
			Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1)))),
		ArgPoly: NewPolyOverFieldMonomial("u", rationalOne, 1),
	}
	return &IntegrationResult{
		LogParts:     []LogPart{rootSum, convertible},
		IsElementary: true,
	}
}

// TestRiobooLosslessPartition_EveryTermHasExactlyOneOwner is the core invariant: a source
// term is either retained in LogParts or represented in RealLogParts/ArctanParts, never
// both and never neither.
func TestRiobooLosslessPartition_EveryTermHasExactlyOneOwner(t *testing.T) {
	res := mixedRiobooResult()
	if err := ApplyRiobooSimplification(res, "u"); err != nil {
		t.Fatalf("ApplyRiobooSimplification failed: %v", err)
	}

	produced := len(res.RealLogParts) + len(res.ArctanParts)
	if produced == 0 {
		t.Fatal("the convertible residue produced no real term at all")
	}
	if len(res.LogParts) != 1 {
		t.Fatalf("expected the RootSum residue to be retained verbatim, got %d LogParts", len(res.LogParts))
	}
	// The retained one must be the RootSum residue, not the convertible one.
	if riobooConvertibleLogPart(res.LogParts[0]) {
		t.Fatalf("a convertible residue was retained in LogParts as well as converted: %+v", res.LogParts[0])
	}
	// ...and the converted one must be gone from LogParts, or it is scored twice.
	for _, lp := range res.LogParts {
		if riobooConvertibleLogPart(lp) {
			t.Fatalf("converted residue still present in LogParts: %+v", lp)
		}
	}
}

// TestRiobooLosslessPartition_Idempotent guards the property that made the overlap harmful:
// applying the conversion twice must not convert, drop, or duplicate anything a second time.
func TestRiobooLosslessPartition_Idempotent(t *testing.T) {
	res := mixedRiobooResult()
	if err := ApplyRiobooSimplification(res, "u"); err != nil {
		t.Fatalf("first ApplyRiobooSimplification failed: %v", err)
	}
	logs, reals, arctans := len(res.LogParts), len(res.RealLogParts), len(res.ArctanParts)

	if err := ApplyRiobooSimplification(res, "u"); err != nil {
		t.Fatalf("second ApplyRiobooSimplification failed: %v", err)
	}
	if len(res.LogParts) != logs || len(res.RealLogParts) != reals || len(res.ArctanParts) != arctans {
		t.Fatalf("not idempotent: (%d,%d,%d) then (%d,%d,%d)",
			logs, reals, arctans, len(res.LogParts), len(res.RealLogParts), len(res.ArctanParts))
	}
}

// TestRiobooLosslessPartition_PreservesPreExistingRealParts covers the second way the old
// assignment lost terms: RealLogParts/ArctanParts merged in from a sub-integration by
// combineIntegrationResults were overwritten, and they have no LogParts representation to
// be recovered from.
func TestRiobooLosslessPartition_PreservesPreExistingRealParts(t *testing.T) {
	res := mixedRiobooResult()
	existingLog := &RealLogTerm{
		Coeff: NewRationalConst(big.NewRat(7, 1)),
		Arg:   NewRationalFunc(NewPolyVar("u"), polyOne),
	}
	existingArctan := &RealLogTerm{
		Coeff:    NewRationalConst(big.NewRat(5, 1)),
		Arg:      NewRationalFunc(NewPolyVar("u"), polyOne),
		IsArctan: true,
	}
	res.RealLogParts = []*RealLogTerm{existingLog}
	res.ArctanParts = []*RealLogTerm{existingArctan}

	if err := ApplyRiobooSimplification(res, "u"); err != nil {
		t.Fatalf("ApplyRiobooSimplification failed: %v", err)
	}

	foundLog, foundArctan := false, false
	for _, lt := range res.RealLogParts {
		if lt == existingLog {
			foundLog = true
		}
	}
	for _, lt := range res.ArctanParts {
		if lt == existingArctan {
			foundArctan = true
		}
	}
	if !foundLog {
		t.Fatal("a pre-existing RealLogPart was overwritten by the conversion")
	}
	if !foundArctan {
		t.Fatal("a pre-existing ArctanPart was overwritten by the conversion")
	}
}

// TestRiobooLosslessPartition_RejectsUnsoundConversion checks the transactional guard
// itself: a proposed conversion whose derivative does not match its sources must be
// rejected, leaving the originals in place rather than committing a wrong rewrite.
func TestRiobooLosslessPartition_RejectsUnsoundConversion(t *testing.T) {
	sources := []LogPart{{
		CoeffPoly: NewPolyOverFieldConst(rationalOne),
		ArgPoly: NewPolyOverFieldMonomial("u", rationalOne, 2).
			Add(NewPolyOverFieldConst(rationalOne)),
	}}
	faithful := []*RealLogTerm{{
		Coeff: NewRationalConst(big.NewRat(1, 1)),
		Arg: NewRationalFunc(
			NewPolyVar("u").Mul(NewPolyVar("u")).Add(NewPolyConst(big.NewRat(1, 1))),
			polyOne,
		),
	}}
	if !riobooConversionPreservesDerivative(sources, faithful, "u") {
		t.Fatal("an exact conversion log(u^2+1) -> log(u^2+1) was rejected")
	}

	// Same shape, wrong coefficient: must not be committed.
	wrong := []*RealLogTerm{{
		Coeff: NewRationalConst(big.NewRat(3, 1)),
		Arg: NewRationalFunc(
			NewPolyVar("u").Mul(NewPolyVar("u")).Add(NewPolyConst(big.NewRat(1, 1))),
			polyOne,
		),
	}}
	if riobooConversionPreservesDerivative(sources, wrong, "u") {
		t.Fatal("a conversion that triples the coefficient was accepted")
	}

	// Dropping the term entirely is the failure this bug actually shipped.
	if riobooConversionPreservesDerivative(sources, nil, "u") {
		t.Fatal("a conversion that drops the term entirely was accepted")
	}
}

// TestRiobooLosslessPartition_ConvertiblePredicateMatchesLogToReal keeps the partition
// predicate and LogToReal's own skip rule from drifting apart. If they ever disagree,
// ApplyRiobooSimplification would remove a source term from LogParts that LogToReal never
// produced a replacement for — silently dropping it again.
func TestRiobooLosslessPartition_ConvertiblePredicateMatchesLogToReal(t *testing.T) {
	cases := []LogPart{
		{
			CoeffPoly: NewPolyOverFieldConst(NewRationalConst(big.NewRat(-1, 1))),
			ArgPoly: NewPolyOverFieldMonomial("u", rationalOne, 2).
				Add(NewPolyOverFieldConst(rationalOne)),
		},
		{
			CoeffPoly: NewPolyOverFieldMonomial("z", NewRationalConst(big.NewRat(-1, 1)), 1).
				Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1)))),
			ArgPoly: NewPolyOverFieldMonomial("u", rationalOne, 1),
		},
		{
			CoeffPoly: NewPolyOverFieldMonomial("z", rationalOne, 2).
				Add(NewPolyOverFieldConst(rationalOne)),
			ArgPoly: NewPolyOverFieldMonomial("u", rationalOne, 1),
		},
	}
	for i, lp := range cases {
		terms, err := LogToReal([]LogPart{lp}, "u")
		if err != nil {
			t.Fatalf("case %d: LogToReal failed: %v", i, err)
		}
		if got, want := len(terms) > 0, riobooConvertibleLogPart(lp); got != want {
			t.Fatalf("case %d: LogToReal produced %d terms but riobooConvertibleLogPart=%v",
				i, len(terms), want)
		}
	}
}

// TestRiobooLosslessPartition_VerificationScoresBothLists covers the consumer side. With
// disjoint lists, VerifyIntegrationResult has to differentiate BOTH; the old rule preferred
// RealLogParts and discarded LogParts wholesale.
func TestRiobooLosslessPartition_VerificationScoresBothLists(t *testing.T) {
	D := NewDifferentialField("u").DerivOp

	rootSum := LogPart{
		CoeffPoly: NewPolyOverFieldMonomial("z", NewRationalConst(big.NewRat(-1, 1)), 1).
			Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1)))),
		ArgPoly: NewPolyOverFieldMonomial("u", rationalOne, 1),
	}
	num, den, err := differentiateLogParts([]LogPart{rootSum}, D)
	if err != nil {
		t.Fatalf("differentiateLogParts on a RootSum residue failed: %v", err)
	}
	if num == nil || num.IsZero() {
		t.Fatal("a retained RootSum residue differentiates to zero, so verification cannot see it")
	}
	if den == nil || den.IsZero() {
		t.Fatal("unexpected zero denominator for the RootSum residue derivative")
	}
}
