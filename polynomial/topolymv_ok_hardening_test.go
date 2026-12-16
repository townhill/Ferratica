package polynomial

import (
	"fmt"
	"math/big"
	"strings"
	"testing"
	"time"
)

// TestToPolyMVOK_RationalCoefficients is the foundational regression for
// Ferratica-fors: the recurring "ToPolyMV: non-polynomial coefficient"
// panic class. A PolyOverField in an extension variable can carry coefficients
// that are rational functions of the base variable with NON-constant denominators
// (e.g. .../(384*x^7) for the partial result of 1/(2-log(1+x^2))^5). ToPolyMV
// cannot represent such a coefficient as a multivariate polynomial.
//
// This test pins the contract of the hardening:
//   - ToPolyMVOK returns (nil, false) instead of panicking;
//   - the denominator-clearing helpers build the correct rational function;
//   - ToPolyMV still panics on genuine misuse (the invariant guard is preserved);
//   - on genuinely-polynomial input, ToPolyMVOK == ToPolyMV and the quotient helper
//     agrees with NewRationalFunc(ToPolyMV, den) (value preservation).
func TestToPolyMVOK_RationalCoefficients(t *testing.T) {
	x := NewPolyVar("x")
	t1 := NewPolyVar("t1")
	one := NewPolyConst(big.NewRat(1, 1))
	five := NewPolyConst(big.NewRat(5, 1))

	// p = ((x^2 - 1)/x) * t1 + 5  — a polynomial in t1 whose t1-coefficient is a
	// non-polynomial rational function of x (denominator x is not constant).
	x2minus1 := x.Mul(x).Sub(one)
	ratCoeff := NewRationalFunc(x2minus1, x) // (x^2 - 1)/x
	if ratCoeff.Den == nil || ratCoeff.Den.IsConstant() {
		t.Fatalf("test setup: expected a non-constant coefficient denominator, got den=%v", ratCoeff.Den)
	}
	p := NewPolyOverFieldMonomial("t1", ratCoeff, 1).
		Add(NewPolyOverFieldConst(NewRationalFunc(five, one)))

	// 1) ToPolyMVOK declines without panicking.
	if mv, ok := p.ToPolyMVOK(); ok {
		t.Fatalf("ToPolyMVOK should decline on a non-polynomial coefficient; got ok=true, mv=%v", mv)
	}

	// 2) ToPolyMV still panics (invariant guard preserved for genuine misuse).
	panicked, msg := capturePanic(func() { _ = p.ToPolyMV() })
	if !panicked {
		t.Fatalf("ToPolyMV should still panic on a non-polynomial coefficient")
	}
	if !strings.Contains(msg, "non-polynomial coefficient") {
		t.Fatalf("ToPolyMV panic message changed: %q", msg)
	}

	// 3) The quotient helper builds p faithfully as a rational function.
	//    p == ((x^2-1)*t1 + 5*x) / x.
	expectedNum := x2minus1.Mul(t1).Add(five.Mul(x))
	expected := NewRationalFunc(expectedNum, x)
	gotQuot := rationalFuncFromPolyOverFieldQuotient(p, polyOne)
	if gotQuot == nil || !gotQuot.Sub(expected).Simplify().IsZero() {
		t.Fatalf("rationalFuncFromPolyOverFieldQuotient(p,1) = %v, want %v", gotQuot, expected)
	}

	// 4) The ratio helper: p / x == ((x^2-1)*t1 + 5*x) / x^2.
	denPOF := NewPolyOverFieldConst(NewRationalFunc(x, one))
	expectedRatio := NewRationalFunc(expectedNum, x.Mul(x))
	gotRatio := rationalFuncFromPolyOverFieldRatio(p, denPOF)
	if gotRatio == nil || !gotRatio.Sub(expectedRatio).Simplify().IsZero() {
		t.Fatalf("rationalFuncFromPolyOverFieldRatio(p,x) = %v, want %v", gotRatio, expectedRatio)
	}

	// 5) Value preservation on genuinely-polynomial input:
	//    q = 3*t1^2 + (2*x)*t1 + 7  (all coefficients are polynomials).
	q := NewPolyOverFieldMonomial("t1", NewRationalFunc(NewPolyConst(big.NewRat(3, 1)), one), 2).
		Add(NewPolyOverFieldMonomial("t1", NewRationalFunc(x.Mul(NewPolyConst(big.NewRat(2, 1))), one), 1)).
		Add(NewPolyOverFieldConst(NewRationalFunc(NewPolyConst(big.NewRat(7, 1)), one)))

	mvOK, ok := q.ToPolyMVOK()
	if !ok || mvOK == nil {
		t.Fatalf("ToPolyMVOK should succeed on a polynomial PolyOverField; got ok=%v", ok)
	}
	mvPanic := q.ToPolyMV() // must not panic
	if !mvOK.Sub(mvPanic).IsZero() {
		t.Fatalf("ToPolyMVOK and ToPolyMV disagree on polynomial input: %v vs %v", mvOK, mvPanic)
	}
	// Quotient helper agrees with the legacy NewRationalFunc(ToPolyMV, den) value.
	legacy := NewRationalFunc(q.ToPolyMV(), polyOne)
	if got := rationalFuncFromPolyOverFieldQuotient(q, polyOne); got == nil || !got.Sub(legacy).Simplify().IsZero() {
		t.Fatalf("quotient helper diverged from legacy value on polynomial input: %v vs %v", got, legacy)
	}
}

// TestToPolyMVHardening_NoPanicAcrossFamilies exercises a spread of integrands
// that reach the hardened call sites (algebraic radical fractions, the Li
// fallback rational part, hyperbolic preprocessing, nonlinear/result conversion)
// with field elements that may carry rational-function coefficients. None may
// panic; each must finish in bounded time, and any returned closed form must
// verify by differentiation (a "Non-elementary integral" marker is acceptable).
var toPolyMVHardeningCases = []string{
	"1/(2-log(1+x^2))^5",      // Li Phase-15 fallback rational part (the reported bug)
	"1/(3-log(1+x^2))^4",      // Li family variation
	"1/(x*sqrt(1-x^2))",       // radical fraction -> RationalFunc
	"sqrt(x^2-1)/x",           // radical fraction -> RationalFunc
	"1/((1+x^2)*sqrt(1-x^2))", // mixed rational * radical
	"1/(exp(x)+exp(-x))",      // hyperbolic preprocessing
	"x/(2-log(x))^3",          // log-power rational part
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The table is hoisted so the registration
// and the test cannot drift apart. The bound is a LAST-RESORT HANG BOUND.
// The original worker caught panics and relayed them as a "PANIC:" string, because a panic on a
// non-test goroutine would take the whole process down instead of failing the subtest. In the
// child the panic fails that case and nothing else, so the recover is gone and the stack survives
// in the child's output.
func init() {
	for _, expr := range toPolyMVHardeningCases {
		expr := expr
		BLRegisterSubprocCase(blPolySubprocKey("topolymv-hardening", expr), func(t *testing.T) {
			got, err := IntegrateString(expr, "x", NoOpTracer{})
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", expr, err)
			}
			if strings.TrimSpace(got) == "" {
				t.Fatalf("IntegrateString(%q) returned no usable result: %q", expr, got)
			}
			if !IsNoElementaryAnswerOutput(got) {
				ver := VerifyByDifferentiation(expr, got, "x")
				if ver == nil || (!ver.Valid && !ver.IsSkipped()) {
					t.Fatalf("IntegrateString(%q) returned an unverified closed form: %q (ver=%+v)", expr, got, ver)
				}
			}
		})
	}
}

func TestToPolyMVHardening_NoPanicAcrossFamilies(t *testing.T) {
	for _, expr := range toPolyMVHardeningCases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("topolymv-hardening", expr),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
func capturePanic(f func()) (panicked bool, msg string) {
	defer func() {
		if r := recover(); r != nil {
			panicked = true
			msg = fmt.Sprintf("%v", r)
		}
	}()
	f()
	return false, ""
}
