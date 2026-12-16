package polynomial

// Degenerate-binding rejection for RootSum verification.
//
// Rothstein-Trager formula (8) (Bronstein Thm 2.4.1) sums over the DISTINCT roots of the resultant
// R. A numerical root solver returns a multiset, so at a parameter binding where R is not squarefree
// the sum double-counts, and the split copies of a repeated root additionally cancel against each
// other. Measured on
//
//	(2*B+A*x)/((17-18*x+5*x^2)*sqrt(13-22*x+10*x^2))   at A=3/2, B=-3/4,
//
// the orbit polynomial specialises to 313600*w^2 + 10080*w + 81 = (560*w + 9)^2 in w = z^2 -- an
// exact perfect square. Durand-Kerner split each double root into a pair 2.7e-07 apart, the log
// arguments came out at |v| ~ 2e-4 with near-opposite values, and the derivative cancelled to ~1e-6
// against a true value of ~-0.04. The ANSWER is correct: the same expression verifies to 3.4e-10 at
// A=2, B=3.
//
// The correction is to reject such a binding before using it, not to deduplicate roots by distance.
// A fixed-distance tolerance cannot distinguish a genuine near-collision of distinct roots from a
// numerically split repeated root, and choosing one would silently decide correctness by a
// threshold. Squarefreeness is instead tested EXACTLY: the parameter values are substituted into
// the orbit polynomial as rational literals, the result is parsed as a univariate polynomial over Q,
// and gcd(R, R') is required to be a unit.

import (
	"fmt"
	"math/big"
	"strings"
	"testing"

	"ferratica/ast"
)

// rootSumBindingRejection explains why a candidate parameter binding is unusable, or is empty when
// the binding is sound.
func rootSumBindingRejection(b numericRootSumBlock, binds map[string]*big.Rat) string {
	expr := b.rootPoly
	for name, val := range binds {
		expr = substituteSymbolAST(expr, name, ast.NewNumberLiteral(new(big.Rat).Set(val)))
	}
	R, err := parseStandalonePoly(formatExpr(expr), b.zVar)
	if err != nil || R == nil {
		return fmt.Sprintf("orbit polynomial did not specialise to a univariate polynomial in %s: %v", b.zVar, err)
	}
	R = normalizePolyOverFieldInput(R)
	if R.IsZero() {
		return "orbit polynomial vanishes identically at this binding"
	}
	wantDeg := rootSumDegreeIn(b.rootPoly, b.zVar)
	if R.Degree() < 1 {
		return fmt.Sprintf("orbit polynomial degenerated to degree %d", R.Degree())
	}
	if R.Degree() < wantDeg {
		return fmt.Sprintf("leading coefficient vanished: degree dropped from %d to %d", wantDeg, R.Degree())
	}
	if lc := R.LeadingCoeff(); lc == nil || lc.IsZero() {
		return "leading coefficient vanished"
	}
	Rp, err := R.Differentiate()
	if err != nil {
		return fmt.Sprintf("could not differentiate the orbit polynomial: %v", err)
	}
	if Rp == nil || Rp.IsZero() {
		return "orbit polynomial has zero derivative (not squarefree)"
	}
	g, err := PolyGCD(R, Rp)
	if err != nil {
		return fmt.Sprintf("gcd(R, R') failed: %v", err)
	}
	if g != nil && g.Degree() > 0 {
		return fmt.Sprintf("orbit polynomial is NOT squarefree at this binding: deg gcd(R,R') = %d", g.Degree())
	}
	return ""
}

// rootSumBindingCandidates yields a deterministic sequence of parameter bindings.
func rootSumBindingCandidates(names []string, n int) []map[string]*big.Rat {
	// Deterministic, irregularly spaced, and not in arithmetic progression, so that a relation
	// accidentally satisfied by one tuple is unlikely to hold for the next.
	base := [][]int64{
		{2, 3, 5, 7, 11, 13, 17, 19},
		{3, 7, 2, 13, 5, 19, 11, 23},
		{5, 2, 11, 3, 17, 7, 23, 13},
		{7, 11, 3, 19, 2, 23, 5, 29},
		{11, 5, 17, 2, 23, 3, 29, 7},
		{13, 19, 7, 29, 3, 31, 2, 37},
		{4, 9, 25, 6, 49, 10, 15, 21},
		{6, 35, 4, 33, 8, 27, 14, 55},
	}
	out := make([]map[string]*big.Rat, 0, n)
	for i := 0; i < len(base) && len(out) < n; i++ {
		if len(base[i]) < len(names) {
			continue
		}
		m := map[string]*big.Rat{}
		for j, nm := range names {
			m[nm] = big.NewRat(base[i][j], 1)
		}
		out = append(out, m)
	}
	return out
}

// verifyRootSumOverNondegenerateBindings requires `wantSuccesses` bindings at which the orbit
// polynomial is squarefree AND the derivative matches. Degenerate bindings are skipped and do NOT
// count towards success, so the check cannot pass merely because every candidate was skipped.
func verifyRootSumOverNondegenerateBindings(t *testing.T, integrand, answer, variable string,
	paramNames []string, xs []float64, wantSuccesses, maxAttempts int) error {
	t.Helper()
	_, blocks, err := extractNumericRootSums(answer)
	if err != nil {
		return fmt.Errorf("could not read the root-sum answer: %v", err)
	}
	candidates := rootSumBindingCandidates(paramNames, maxAttempts)
	successes, attempted := 0, 0
	var skipped []string
	for _, ratBinds := range candidates {
		if successes >= wantSuccesses {
			break
		}
		attempted++
		degenerate := ""
		for _, b := range blocks {
			if why := rootSumBindingRejection(b, ratBinds); why != "" {
				degenerate = why
				break
			}
		}
		if degenerate != "" {
			skipped = append(skipped, fmt.Sprintf("%v: %s", ratBinds, degenerate))
			continue
		}
		floatBinds := map[string]float64{}
		for k, v := range ratBinds {
			f, _ := v.Float64()
			floatBinds[k] = f
		}
		worst, ok := verifyRenderedAnswerComplex(t, integrand, answer, variable, floatBinds, xs)
		if !ok {
			skipped = append(skipped, fmt.Sprintf("%v: could not be evaluated", ratBinds))
			continue
		}
		if worst > 1e-6 {
			return fmt.Errorf("derivative disagrees with the integrand at nondegenerate binding %v "+
				"(worst relative error %.3e)", ratBinds, worst)
		}
		successes++
		t.Logf("verified at %v: worst relative error %.3e", ratBinds, worst)
	}
	if successes < wantSuccesses {
		return fmt.Errorf("only %d of %d required nondegenerate bindings verified after %d attempts; "+
			"skipped: %s", successes, wantSuccesses, attempted, strings.Join(skipped, "; "))
	}
	if len(skipped) > 0 {
		t.Logf("skipped %d degenerate/unusable binding(s): %s", len(skipped), strings.Join(skipped, "; "))
	}
	return nil
}

// TestRootSumDegenerateBindingIsDetected pins the measured degeneracy exactly.
func TestRootSumDegenerateBindingIsDetected(t *testing.T) {
	const integrand = "(2*B+A*x)/((17-18*x+5*x^2)*sqrt(13-22*x+10*x^2))"
	answer, err := IntegrateStringWithParams(integrand, "x", []string{"A", "B"})
	if err != nil {
		t.Fatalf("integrate: %v", err)
	}
	_, blocks, err := extractNumericRootSums(answer)
	if err != nil || len(blocks) == 0 {
		t.Fatalf("expected a root-sum answer, got %q (%v)", answer, err)
	}

	degenerate := map[string]*big.Rat{"A": big.NewRat(3, 2), "B": big.NewRat(-3, 4)}
	why := rootSumBindingRejection(blocks[0], degenerate)
	if why == "" {
		t.Fatalf("A=3/2, B=-3/4 must be rejected: the orbit specialises to (560*w+9)^2 in w=z^2")
	}
	if !strings.Contains(why, "squarefree") {
		t.Errorf("expected a squarefreeness rejection, got %q", why)
	}
	t.Logf("degenerate binding correctly rejected: %s", why)

	sound := map[string]*big.Rat{"A": big.NewRat(2, 1), "B": big.NewRat(3, 1)}
	if why := rootSumBindingRejection(blocks[0], sound); why != "" {
		t.Fatalf("A=2, B=3 is nondegenerate but was rejected: %s", why)
	}
}

// TestRootSumVerificationSkipsDegenerateBindings is the end-to-end contract: the M0BS answer must
// verify over nondegenerate bindings, a corrupted answer must be rejected, and a run in which every
// binding was skipped must FAIL rather than pass vacuously.
func TestRootSumVerificationSkipsDegenerateBindings(t *testing.T) {
	const integrand = "(2*B+A*x)/((17-18*x+5*x^2)*sqrt(13-22*x+10*x^2))"
	answer, err := IntegrateStringWithParams(integrand, "x", []string{"A", "B"})
	if err != nil {
		t.Fatalf("integrate: %v", err)
	}
	xs := []float64{-0.4, 0.13, 0.37, 0.62}

	if err := verifyRootSumOverNondegenerateBindings(t, integrand, answer, "x",
		[]string{"A", "B"}, xs, 2, 8); err != nil {
		t.Fatalf("the M0BS answer failed verification over nondegenerate bindings: %v", err)
	}

	// Negative control: corrupting the root-sum coefficient must be caught.
	corrupted := strings.Replace(answer, "= 0} z*log(", "= 0} 2*z*log(", 1)
	if corrupted == answer {
		t.Fatal("could not construct the corrupted control")
	}
	if err := verifyRootSumOverNondegenerateBindings(t, integrand, corrupted, "x",
		[]string{"A", "B"}, xs, 2, 8); err == nil {
		t.Fatal("negative control FAILED: a corrupted root-sum coefficient was accepted")
	} else {
		t.Logf("corrupted answer correctly rejected: %v", err)
	}

	// Vacuous-pass control: demanding more successes than there are candidate bindings must fail
	// rather than silently succeed.
	if err := verifyRootSumOverNondegenerateBindings(t, integrand, answer, "x",
		[]string{"A", "B"}, xs, 3, 1); err == nil {
		t.Fatal("a run that could not reach the required number of bindings must fail, not pass")
	}
}
