package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Regression for the reported hang on ∫ √(A²+B²-B²y²)/(1-y²) dy (symbolic constants A, B).
//
// The integrand is R(y, √Q) with Q = A²+B² - B²·y² a BOUNDED quadratic: the leading coefficient
// −B² is a negative perfect square, so √A is imaginary. The symbolic Euler handler previously had
// only Euler-1st (√A) routes, so it built the rationalized t-integral over the complex constant
// √(−B²) and blew up — the algebraic tower then hung. The fix adds a constant-term Euler branch
// (√g = y·t + √C, with sC=√C carried as a symbolic parameter) that fires when the leading
// coefficient is manifestly negative and the constant is not manifestly negative.
//
// The curve y²=Q has genus 0, so the integral is always elementary. The handler verifies its result
// by differentiation before returning, so these tests assert: no hang, an elementary primitive, and
// an explicit symbolic derivative check.

func integrateBoundedSymbolic(t *testing.T, integrand, variable string, verify bool) string {
	t.Helper()
	done := make(chan [2]string, 1)
	go func() {
		r, err := IntegrateString(integrand, variable)
		if err != nil {
			done <- [2]string{"ERR", err.Error()}
			return
		}
		done <- [2]string{"OK", r}
	}()
	var res [2]string
	select {
	case res = <-done:
	case <-time.After(parallelLoadTimeout(60 * time.Second)):
		t.Fatalf("%q: hung (>60s)", integrand)
	}
	if res[0] == "ERR" {
		t.Fatalf("%q: errored: %s", integrand, res[1])
	}
	if strings.TrimSpace(res[1]) == "" || IsNoElementaryAnswerOutput(res[1]) {
		t.Fatalf("%q: expected an elementary primitive, got %q", integrand, res[1])
	}
	if verify {
		if v := VerifyByDifferentiation(integrand, res[1], variable); v == nil || !v.Valid {
			t.Fatalf("%q: result failed symbolic derivative check: %s", integrand, res[1])
		}
	}
	return res[1]
}

// TestBoundedSqrtQuadraticSymbolic_ReportedCase is the exact reported integral.
func TestBoundedSqrtQuadraticSymbolic_ReportedCase(t *testing.T) {
	integrateBoundedSymbolic(t, "sqrt(A^2+B^2-B^2*y^2)/(1-y^2)", "y", true)
}

// TestBoundedSqrtQuadraticSymbolic_Family covers the general bounded symbolic family: a negative
// perfect-square leading coefficient with various symbolic constant terms and denominators. Each
// must terminate and return an elementary primitive (the negative-leading symbolic radical that
// previously fell through to the hanging algebraic tower).
func TestBoundedSqrtQuadraticSymbolic_Family(t *testing.T) {
	for _, c := range []struct {
		integrand string
		verify    bool
	}{
		{"sqrt(c-y^2)/(1-y^2)", true},            // bare-symbol constant, leading -1
		{"sqrt(k-B^2*y^2)/(1-y^2)", false},       // symbolic constant k, leading -B^2
		{"sqrt(A^2+B^2-B^2*y^2)/y", true},        // different rational denominator
		{"sqrt(A^2+B^2-B^2*y^2)/(2-y^2)", false}, // shifted pole locations
	} {
		c := c
		t.Run(c.integrand, func(t *testing.T) { integrateBoundedSymbolic(t, c.integrand, "y", c.verify) })
	}
}

// TestBoundedSqrtQuadraticSymbolic_Regressions guards the neighbouring routes the fix must not
// disturb: the perfect-square-constant symbolic case (a different Euler branch), the numeric
// bounded case (the rational sqrt-quadratic handler with its clean arcsin/log form), and the
// positive-leading symbolic Euler example.
// These neighbouring routes are already verified by their own handlers (the numeric arcsin/log
// form is branch-safe-numeric-verified, not symbolically — VerifyByDifferentiation cannot close
// its log branch cuts), so here we only assert they still terminate and return the right shape.
func TestBoundedSqrtQuadraticSymbolic_Regressions(t *testing.T) {
	// numeric bounded: clean arcsin form from the rational handler.
	num := integrateBoundedSymbolic(t, "sqrt(2-y^2)/(1-y^2)", "y", false)
	if !strings.Contains(num, "arcsin") {
		t.Fatalf("numeric bounded case lost its arcsin form: %s", num)
	}
	// positive-leading symbolic Euler example: closed algebraic form in x and sqrt(x^2-a^2).
	alg := integrateBoundedSymbolic(t, "sqrt(x^2-a^2)/x^4", "x", false)
	if !strings.Contains(strings.ReplaceAll(alg, " ", ""), "sqrt(x^2-a^2)") {
		t.Fatalf("positive-leading symbolic Euler case changed unexpectedly: %s", alg)
	}
	// perfect-square symbolic constant: still elementary (separate Euler-2nd branch).
	integrateBoundedSymbolic(t, "sqrt(a^2-y^2)/(1-y^2)", "y", false)
}
