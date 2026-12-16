package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"math/rand"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// Ferratica-gj4f1: isLogRationalWithoutLogDerivativeObstruction matched x^m*R(log x)
// (m != -1, non-monomial denominator in log x) and returned ProvedNonElementary WITHOUT proof.
// That is false whenever the Risch DE S' + (m+1) S = R has a solution in Q(u), u = log(x)
// (Bronstein Thm 5.9.1, pp.160-161): then x^{m+1} S(log x) is elementary. The classifier is now
// the exact decision decideLogRationalRDE (log_rational_rde.go), and only a PROVED "no solution"
// (simple pole / degree bound / inconsistent linear system) is a non-elementary verdict.

// gj4f1Elementary are integrands whose Risch DE has a solution, with an antiderivative that
// Maxima confirms. They used to print "Non-elementary integral".
var gj4f1Elementary = []struct {
	expr, antiderivative string
}{
	{"(log(x)^2+1)/(log(x)+1)^2", "x - 2*x/(log(x)+1)"},
	{"(log(x)-1)/(log(x)+1)^3", "x/(log(x)+1)^2"},
	{"x*(2*log(x)+3)/(log(x)+2)^2", "x^2/(log(x)+2)"},
	{"x*(2*log(x)+1)/(log(x)+1)^2", "x^2/(log(x)+1)"},
	{"x^2*(3*log(x)+1)/(log(x)+1)^3", "x^3/(log(x)+1)^2"},
	{"(log(x)-1)^2/(log(x)^2+1)^2", "x/(log(x)^2+1)"},
	{"(log(x)-1)/(2*sqrt(x)*(log(x)+1)^2)", "sqrt(x)/(log(x)+1)"},
}

// gj4f1Negatives have a PROVED empty solution set, and the proof step that shows it.
var gj4f1Negatives = []struct {
	expr string
	step logRationalRDEStep
}{
	// R has a simple pole.
	{"x/(log(x)+1)", logRationalRDEStepSimplePole},
	{"1/(log(x)+2)", logRationalRDEStepSimplePole},
	{"1/(log(x)^2 - 1)", logRationalRDEStepSimplePole},
	// A simple pole beside a repeated one.
	{"(log(x)+3)/((log(x)+1)^2*(log(x)-1))", logRationalRDEStepSimplePole},
	// No simple pole; the numerator of S would need negative degree.
	{"x^3/(log(x)+1)^2", logRationalRDEStepDegreeBound},
	{"x/(2-log(x))^3", logRationalRDEStepDegreeBound},
	{"x/(log(x)+1)^2", logRationalRDEStepDegreeBound},
	// No simple pole and a degree bound that allows P, but the coefficients of P are overdetermined.
	{"log(x)^2/(log(x)+1)^2", logRationalRDEStepInconsistent},
	// The 23vv "W1" integrand: x/(2*log(x)+3) is a WRONG answer for it (its derivative has
	// numerator 2*log(x)+1), and the DE S'+S = (2u+2)/(2u+3)^2 really has no solution.
	{"(2*log(x)+2)/(2*log(x)+3)^2", logRationalRDEStepInconsistent},
}

// gj4f1Integrate runs IntegrateExpr with the default options under a hang bound.
func gj4f1Integrate(t *testing.T, expr string) *IntegrationOutcome {
	t.Helper()
	type result struct {
		out *IntegrationOutcome
		err error
	}
	ch := make(chan result, 1)
	go func() {
		out, err := IntegrateExpr(expr, "x", DefaultIntegrateOptions())
		ch <- result{out, err}
	}()
	select {
	case r := <-ch:
		if r.err != nil {
			t.Fatalf("IntegrateExpr(%q) error: %v", expr, r.err)
		}
		if r.out == nil {
			t.Fatalf("IntegrateExpr(%q) returned a nil outcome", expr)
		}
		return r.out
	case <-time.After(parallelLoadTimeout(60 * time.Second)):
		t.Fatalf("IntegrateExpr(%q) hung (>60s)", expr)
		return nil
	}
}

// gj4f1ParseLogRational parses expr and runs the decision on it.
func gj4f1ParseLogRational(t *testing.T, expr string) (logRationalRDEVerdict, bool) {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) != 0 || parsed == nil {
		t.Fatalf("parse %q: %v", expr, errs)
	}
	return decideLogRationalRDE(parsed, "x")
}

// gj4f1RDEAnswer is x^{m+1} P(log x)/E(log x), the antiderivative a solvable verdict stands for.
func gj4f1RDEAnswer(v logRationalRDEVerdict) string {
	return fmt.Sprintf("x^(%s)*(%s)/(%s)", v.A.RatString(), uToString(v.P, "log(x)"), uToString(v.E, "log(x)"))
}

// gj4f1VerifiedExactly requires an exact (not skipped) verification that D(answer) = integrand.
func gj4f1VerifiedExactly(t *testing.T, integrand, answer string) {
	t.Helper()
	ver := VerifyByDifferentiation(integrand, answer, "x")
	if ver == nil || !ver.Valid || ver.IsSkipped() {
		t.Fatalf("D[%s] != %s: ver=%+v", answer, integrand, ver)
	}
}

func TestLogRationalRDEGj4f1ElementaryCasesAreNotNonElementary(t *testing.T) {
	for _, tc := range gj4f1Elementary {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			// The expected antiderivative is itself right.
			gj4f1VerifiedExactly(t, tc.expr, tc.antiderivative)

			out := gj4f1Integrate(t, tc.expr)
			if out.Status != IntegrationStatusSuccess {
				t.Fatalf("IntegrateExpr(%q) status = %q (formatted %q), want %q",
					tc.expr, out.Status, out.Formatted, IntegrationStatusSuccess)
			}
			if strings.Contains(strings.ToLower(out.Formatted), "non-elementary") {
				t.Fatalf("IntegrateExpr(%q) printed %q for an elementary integral", tc.expr, out.Formatted)
			}
			if out.Certificate != nil && out.Certificate.Method == "log-rational-without-log-derivative-obstruction" {
				t.Fatalf("IntegrateExpr(%q) was answered by the obstruction classifier: %+v", tc.expr, out.Certificate)
			}
			// The answer returned differentiates back to the integrand.
			gj4f1VerifiedExactly(t, tc.expr, out.Formatted)
		})
	}
}

// The decision itself finds a solution for every elementary row, and the closed form it stands
// for (x^{m+1} P/E) differentiates back to the integrand: the decision is a solver, not just a
// gate.
func TestLogRationalRDEGj4f1DecisionSolvesTheElementaryRows(t *testing.T) {
	for _, tc := range gj4f1Elementary {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			v, ok := gj4f1ParseLogRational(t, tc.expr)
			if !ok {
				t.Fatalf("decideLogRationalRDE(%q) did not match the log-rational shape", tc.expr)
			}
			if !v.Solvable || v.Step != logRationalRDEStepNone {
				t.Fatalf("decideLogRationalRDE(%q) = %+v, want Solvable", tc.expr, v)
			}
			gj4f1VerifiedExactly(t, tc.expr, gj4f1RDEAnswer(v))
		})
	}

	// Row 1 by hand: m=0, a=1, R=(u^2+1)/(u+1)^2, E=u+1, n=1, S=(u-1)/(u+1).
	v, ok := gj4f1ParseLogRational(t, "(log(x)^2+1)/(log(x)+1)^2")
	if !ok || !v.Solvable {
		t.Fatalf("row 1 not solved: %+v ok=%v", v, ok)
	}
	if v.A.Cmp(big.NewRat(1, 1)) != 0 || v.Degree != 1 {
		t.Fatalf("row 1: a=%v n=%d, want a=1 n=1", v.A, v.Degree)
	}
	if !uEqual(v.E, uPoly{big.NewRat(1, 1), big.NewRat(1, 1)}) { // u+1
		t.Fatalf("row 1: E=%s, want u+1", uToString(v.E, "u"))
	}
	if !uEqual(v.P, uPoly{big.NewRat(-1, 1), big.NewRat(1, 1)}) { // u-1
		t.Fatalf("row 1: P=%s, want u-1", uToString(v.P, "u"))
	}
}

func TestLogRationalRDEGj4f1ProvedNegativesStayNonElementary(t *testing.T) {
	for _, tc := range gj4f1Negatives {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			// The decision proves it, naming the step.
			v, ok := gj4f1ParseLogRational(t, tc.expr)
			if !ok {
				t.Fatalf("decideLogRationalRDE(%q) did not match the log-rational shape", tc.expr)
			}
			if v.Solvable || v.Step != tc.step {
				t.Fatalf("decideLogRationalRDE(%q) = solvable=%v step=%q, want step %q", tc.expr, v.Solvable, v.Step, tc.step)
			}

			// And the service reports it with that step in the reason.
			out := gj4f1Integrate(t, tc.expr)
			if out.Status != IntegrationStatusNonElementary || out.Semantics != IntegrationSemanticProvedNonElementary {
				t.Fatalf("IntegrateExpr(%q) = status %q semantics %q (%q), want proved non-elementary",
					tc.expr, out.Status, out.Semantics, out.Formatted)
			}
			if strings.TrimSpace(out.Formatted) != "Non-elementary integral" {
				t.Fatalf("IntegrateExpr(%q).Formatted = %q", tc.expr, out.Formatted)
			}
			if out.Certificate == nil || out.Certificate.Method != "log-rational-without-log-derivative-obstruction" {
				t.Fatalf("IntegrateExpr(%q) certificate = %+v, want the log-rational classifier", tc.expr, out.Certificate)
			}
			reason := out.Certificate.Reason
			for _, want := range []string{"Bronstein Thm 5.9.1 (pp.160-161)", "Lemma 6.1.1 (p.182)", string(tc.step)} {
				if !strings.Contains(reason, want) {
					t.Errorf("IntegrateExpr(%q) reason %q does not mention %q", tc.expr, reason, want)
				}
			}
			if strings.Contains(reason, "lacks the D(log x)=1/x factor") {
				t.Errorf("IntegrateExpr(%q) still carries the old unproved reason: %q", tc.expr, reason)
			}
		})
	}
}

// The elementary and the non-elementary sides are distinguished by the DE and nothing else: the
// same expression spelled as a sum and as a single quotient agree.
func TestLogRationalRDEGj4f1SpellingVariantsAgree(t *testing.T) {
	quotient := "(log(x)^2+1)/(log(x)+1)^2"
	sum := "log(x)^2/(log(x)+1)^2 + 1/(log(x)+1)^2"
	reversed := "1/(log(x)+1)^2 + log(x)^2/(log(x)+1)^2"
	scaled := "2*(log(x)^2+1)/(2*(log(x)+1)^2)"
	expanded := "(log(x)^2+1)/(log(x)^2+2*log(x)+1)"
	for _, expr := range []string{quotient, sum, reversed, scaled, expanded} {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			out := gj4f1Integrate(t, expr)
			if out.Status != IntegrationStatusSuccess || strings.Contains(strings.ToLower(out.Formatted), "non-elementary") {
				t.Fatalf("IntegrateExpr(%q) = status %q, %q; want an elementary answer", expr, out.Status, out.Formatted)
			}
			// Every spelling is the same function, so each answer verifies against the quotient.
			gj4f1VerifiedExactly(t, quotient, out.Formatted)
		})
	}
}

// Shapes outside the matcher are not decided: the decision declines and claims nothing.
func TestLogRationalRDEGj4f1OutOfShapeIsNotDecided(t *testing.T) {
	for _, expr := range []string{
		"1/(x*(log(x)^2-1))", // m = -1: the primitive-log substitution handlers own it
		"x/log(x)^2",         // monomial denominator in log(x)
		"x/(log(x)+1)^(1/2)", // non-integer power of a log polynomial
		"x/(log(x)+y)",       // a second symbol
		"exp(x)/(log(x)+1)",  // a transcendental factor of x
		"(log(x)^2+1)*x",     // no denominator
	} {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			if v, ok := gj4f1ParseLogRational(t, expr); ok {
				t.Fatalf("decideLogRationalRDE(%q) = %+v, want not decided", expr, v)
			}
		})
	}
}

// A numerator that is the zero polynomial in log(x) makes R = 0, for which S = 0 solves the DE:
// elementary (trivially), never non-elementary.
func TestLogRationalRDEGj4f1ZeroNumeratorIsSolvable(t *testing.T) {
	v, ok := gj4f1ParseLogRational(t, "x*(log(x)-log(x))/(log(x)+1)^2")
	if !ok || !v.Solvable {
		t.Fatalf("zero numerator: ok=%v verdict=%+v, want solvable", ok, v)
	}
}

// ---------------------------------------------------------------------------------------------
// The algebra, without the parser: S' + a S = N/D over Q(u).
// ---------------------------------------------------------------------------------------------

func gj4f1Poly(coeffs ...int64) uPoly {
	p := make(uPoly, len(coeffs))
	for i, c := range coeffs {
		p[i] = big.NewRat(c, 1)
	}
	return uTrim(p)
}

func gj4f1Residual(a *big.Rat, P, E uPoly) (num, den uPoly) {
	// S = P/E: S' + aS = (P'E - PE' + aPE)/E^2.
	num = uAdd(uSub(uMul(uDeriv(P), E), uMul(P, uDeriv(E))), uMul(uScale(P, a), E))
	return num, uMul(E, E)
}

func TestLogRationalRDEGj4f1SolverSteps(t *testing.T) {
	type step struct {
		name string
		a    *big.Rat
		N, D uPoly
		want logRationalRDEStep // empty: solvable
	}
	cases := []step{
		{"double pole, solvable", big.NewRat(1, 1), gj4f1Poly(1, 0, 1), gj4f1Poly(1, 2, 1), logRationalRDEStepNone},
		{"triple pole, solvable", big.NewRat(1, 1), gj4f1Poly(-1, 1), gj4f1Poly(1, 3, 3, 1), logRationalRDEStepNone},
		{"x u^2/(u+1)^2, solvable", big.NewRat(2, 1), gj4f1Poly(0, 0, 1), gj4f1Poly(1, 2, 1), logRationalRDEStepNone},
		{"polynomial R is always solvable", big.NewRat(3, 1), gj4f1Poly(1, 0, 1), gj4f1Poly(1), logRationalRDEStepNone},
		{"R = 0 is solvable (S = 0)", big.NewRat(1, 1), gj4f1Poly(), gj4f1Poly(1, 1), logRationalRDEStepNone},
		{"simple pole", big.NewRat(2, 1), gj4f1Poly(1), gj4f1Poly(1, 1), logRationalRDEStepSimplePole},
		{"simple pole at a root of a quadratic", big.NewRat(1, 1), gj4f1Poly(1), gj4f1Poly(-1, 0, 1), logRationalRDEStepSimplePole},
		{"degree bound (n = -1)", big.NewRat(4, 1), gj4f1Poly(1), gj4f1Poly(1, 2, 1), logRationalRDEStepDegreeBound},
		{"degree bound (cubic denominator)", big.NewRat(2, 1), gj4f1Poly(1), gj4f1Poly(8, -12, 6, -1), logRationalRDEStepDegreeBound},
		{"inconsistent linear system", big.NewRat(1, 1), gj4f1Poly(0, 0, 1), gj4f1Poly(1, 2, 1), logRationalRDEStepInconsistent},
		// A common factor is divided out first: (u+1)/(u+1)^2 has the same simple pole as 1/(u+1).
		{"lowest terms before step 1", big.NewRat(1, 1), gj4f1Poly(1, 1), gj4f1Poly(1, 2, 1), logRationalRDEStepSimplePole},
		// ... and a numerator that cancels the whole denominator leaves a polynomial.
		{"fully cancelling numerator", big.NewRat(1, 1), gj4f1Poly(1, 2, 1), gj4f1Poly(1, 2, 1), logRationalRDEStepNone},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			v, ok := solveLogRationalRDE(tc.a, tc.N, tc.D)
			if !ok {
				t.Fatalf("solveLogRationalRDE not decided")
			}
			if tc.want == logRationalRDEStepNone {
				if !v.Solvable {
					t.Fatalf("want solvable, got step %q", v.Step)
				}
				// S = P/E solves S' + aS = N/D exactly.
				num, den := gj4f1Residual(tc.a, v.P, v.E)
				if !uEqual(uMul(num, tc.D), uMul(tc.N, den)) {
					t.Fatalf("S = (%s)/(%s) does not solve S'+aS = N/D", uToString(v.P, "u"), uToString(v.E, "u"))
				}
				return
			}
			if v.Solvable || v.Step != tc.want {
				t.Fatalf("want step %q, got solvable=%v step=%q", tc.want, v.Solvable, v.Step)
			}
			if r := v.Reason(); !strings.Contains(r, string(tc.want)) || !strings.Contains(r, "Lemma 6.1.1 (p.182)") {
				t.Fatalf("reason %q does not name the step %q and its source", r, tc.want)
			}
		})
	}

	// Preconditions are not verdicts.
	if _, ok := solveLogRationalRDE(new(big.Rat), gj4f1Poly(1), gj4f1Poly(1, 1)); ok {
		t.Error("a = 0 must not be decided")
	}
	if _, ok := solveLogRationalRDE(big.NewRat(1, 1), gj4f1Poly(1), gj4f1Poly()); ok {
		t.Error("D = 0 must not be decided")
	}
}

// Every RDE built from a known S = P/E is solved back to exactly that S, and the same R plus one
// more simple pole is refuted at the simple-pole step. The family is the general one: random a,
// random repeated rational and irreducible-quadratic factors, random numerators.
func TestLogRationalRDEGj4f1SolverRecoversConstructedSolutions(t *testing.T) {
	rng := rand.New(rand.NewSource(20261007))
	as := []*big.Rat{
		big.NewRat(1, 1), big.NewRat(2, 1), big.NewRat(1, 2), big.NewRat(-1, 1),
		big.NewRat(3, 2), big.NewRat(-3, 1), big.NewRat(5, 3),
	}
	solved := 0
	for iter := 0; iter < 300; iter++ {
		a := as[rng.Intn(len(as))]
		E := gj4f1Poly(1)
		for i, nf := 0, 1+rng.Intn(2); i < nf; i++ {
			var f uPoly
			if rng.Intn(3) == 0 {
				f = gj4f1Poly(int64(1+rng.Intn(3)), 0, 1) // irreducible over Q
			} else {
				f = gj4f1Poly(int64(rng.Intn(7)-3), 1)
			}
			for j, k := 0, 1+rng.Intn(2); j < k; j++ {
				E = uMul(E, f)
			}
		}
		P := make(uPoly, 1+rng.Intn(3))
		for i := range P {
			P[i] = big.NewRat(int64(rng.Intn(7)-3), 1+int64(rng.Intn(2)))
		}
		P = uTrim(P)
		if uIsZero(P) {
			continue
		}
		N, D := gj4f1Residual(a, P, E)
		v, ok := solveLogRationalRDE(a, N, D)
		if !ok || !v.Solvable {
			t.Fatalf("a=%v S=(%s)/(%s): constructed RDE not solved (ok=%v step=%q)",
				a, uToString(P, "u"), uToString(E, "u"), ok, v.Step)
		}
		// Solutions are unique (the homogeneous equation has only e^{-au}): same rational function.
		if !uEqual(uMul(v.P, E), uMul(P, v.E)) {
			t.Fatalf("a=%v: recovered S=(%s)/(%s), want (%s)/(%s)", a,
				uToString(v.P, "u"), uToString(v.E, "u"), uToString(P, "u"), uToString(E, "u"))
		}
		solved++

		// Add 1/(u - r0) for r0 far from every root of E: a simple pole.
		r0 := gj4f1Poly(int64(10+rng.Intn(5)), 1)
		v2, ok2 := solveLogRationalRDE(a, uAdd(uMul(N, r0), D), uMul(D, r0))
		if !ok2 || v2.Solvable || v2.Step != logRationalRDEStepSimplePole {
			t.Fatalf("a=%v: R + 1/(u-r0) should have a simple pole, got ok=%v solvable=%v step=%q", a, ok2, v2.Solvable, v2.Step)
		}
	}
	if solved < 100 {
		t.Fatalf("only %d constructed RDEs exercised", solved)
	}
}

// Linear-algebra sentinel: a solution-free system is the only error that becomes a verdict.
func TestLogRationalRDEGj4f1InconsistentSystemIsASentinel(t *testing.T) {
	_, err := SolveLinearSystemBigRat(
		[][]*big.Rat{{big.NewRat(1, 1)}, {big.NewRat(1, 1)}},
		[]*big.Rat{big.NewRat(1, 1), big.NewRat(2, 1)})
	if !errors.Is(err, errBigRatSystemInconsistent) {
		t.Fatalf("SolveLinearSystemBigRat on x=1, x=2 returned %v, want errBigRatSystemInconsistent", err)
	}
	_, err = SolveLinearSystemBigRat([][]*big.Rat{{big.NewRat(1, 1)}}, []*big.Rat{big.NewRat(1, 1), big.NewRat(2, 1)})
	if err == nil || errors.Is(err, errBigRatSystemInconsistent) {
		t.Fatalf("a dimension mismatch must not look like an inconsistent system: %v", err)
	}
}
