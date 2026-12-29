package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"strings"
	"testing"
)

// casbench H 417 and 419: (c+d*x)^m*sec(a+b*x)*tan(a+b*x)^p and its csc/cot sibling ended with
//
//	integration error: IntegrateHyperexponential: the term (...)*t5^1 was not decided:
//	fallbackCoupledIntegrate: the subfield integral carries exp-weighted logarithms; cannot multiply them by t5^1
//
// The coupled integrator's decline wrapped no sentinel, so the request's top-level call did not convert it to the
// undecided outcome and the routes after the core never ran. It now wraps errCoreTermDeclined, which the OUTERMOST
// request reads as undecided (outermostCoreDeclineResult).

// TestHyperexpTermDeclineIsAlwaysUndecided: whatever stopped the coupled integrator, the term was not decided.
func TestHyperexpTermDeclineIsAlwaysUndecided(t *testing.T) {
	c := NewRationalConst(big.NewRat(1, 1))
	plain := errors.New("fallbackCoupledIntegrate: no subfield available")
	budget := fmt.Errorf("%w: %w", ErrRischDEUndecided, errPolynomialCoefficientWorkBudget)
	for name, cause := range map[string]error{"no cause": nil, "plain cause": plain, "undecided cause": budget} {
		err := hyperexpTermDeclined(c, 1, "t5", cause)
		if !errors.Is(err, ErrRischDEUndecided) && !errors.Is(err, errCoreTermDeclined) {
			t.Errorf("%s: the decline wraps neither ErrRischDEUndecided nor errCoreTermDeclined: %v", name, err)
		}
		if cause != nil && !errors.Is(err, cause) {
			t.Errorf("%s: the cause is lost: %v", name, err)
		}
		_, always := undecidedTopLevelResult(err)
		_, outermost := outermostCoreDeclineResult(err, true)
		if !always && !outermost {
			t.Errorf("%s: the outermost request would report this decline as an error: %v", name, err)
		}
		if _, nested := outermostCoreDeclineResult(err, false); nested {
			t.Errorf("%s: a nested request reads this decline as undecided: %v", name, err)
		}
		if n := strings.Count(err.Error(), ErrRischDEUndecided.Error()); cause != nil && errors.Is(cause, ErrRischDEUndecided) && n != 1 {
			t.Errorf("%s: the sentinel is printed %d times: %v", name, n, err)
		}
	}
	// A cause that names a work budget keeps naming it: the pipeline chooses the routes after the core by it.
	if err := hyperexpTermDeclined(c, 2, "t5", budget); !errors.Is(err, errPolynomialCoefficientWorkBudget) {
		t.Errorf("the work-budget sentinel is lost: %v", err)
	}
}

// TestCoreDeclineOfSymbolicPowerTrigProductIsUndecided runs the requests. None has a known elementary antiderivative
// (RUBI lists the arcsin row as unintegrable), so the outcome is a decline; an answer would have to be certified.
//
// The arcsin row is now decided. With th = arcsin(a*x) it is sin(th)^m*th^n up to a constant, so an elementary
// integral needs v in C(th, exp(i*th)) with v' + (m*cot(th) + n/th)*v = 1. For generic m and n a solution is
// th*sin(th)*w with w in C[th][exp(i*th), exp(-i*th)], and comparing the highest and the lowest power of exp(i*th)
// gives degree -1 and order 1, which is impossible.
func TestCoreDeclineOfSymbolicPowerTrigProductIsUndecided(t *testing.T) {
	if testing.Short() {
		t.Skip("each request runs the full pipeline (about 7 to 20 s)")
	}
	for expr, proved := range map[string]bool{
		"(c+d*x)^m*sec(a+b*x)*tan(a+b*x)^p": false,
		"(c+d*x)^m*csc(a+b*x)*cot(a+b*x)^p": false,
		"x^m*arcsin(a*x)^n/sqrt(1-a^2*x^2)": true, // RUBI 5.1 line 496, ERROR in the 8a7868fa0 baseline with the same text
	} {
		text, err := IntegrateString(expr, "x")
		if err != nil {
			t.Errorf("%s: a valid integrand ended with an error: %v", expr, err)
			continue
		}
		if proved != (IsNoElementaryAnswerOutput(text) && !strings.Contains(text, UndecidedIntegralText)) {
			t.Errorf("%s: proved non-elementary = %v, want %v: %.200s", expr, !proved, proved, text)
			continue
		}
		if proved || strings.Contains(text, UndecidedIntegralText) {
			continue
		}
		if v := verifyHypergeometricAnswerByComplexAD(expr, text, "x"); !v.Certifies() {
			t.Errorf("%s: answered %.120s without a certificate (%s)", expr, text, v.Details)
		}
	}
}
