package polynomial

import (
	"math/big"
	"os"
	"strings"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

// Ferratica-cz847 (HANG_INVESTIGATION.md, section 8 A): the Q(i) normalization
// (integrate_imaginary_constant_cancel.go) must PRESENT each coefficient over K = Q(i)(params),
// reduced modulo i^2+1, and only then take lowest terms. Before the fix it reduced the
// denominator only to test it for zero, ran the gcd on the unreduced forms, and returned the
// coefficient unchanged when that gcd was trivial. The Euler-chart image of
// 1/((e*sec(c+d*x))^(7/2)*(a+i*a*tan(c+d*x))) (RUBI 4.3.1.2 row 231) then reached the algebraic
// core with the denominator a*w^5*((i^2-1)*w^2 - (i^2+1)), which is -2*a*w^7 over K, so the core
// integrated a lift with i transcendental that has a spurious place at w^2 = (i^2+1)/(i^2-1);
// IntegrateViaRiemannRoch spent ~380 s per search on it and the row hit the 10-minute kill.
//
// Trager Ch.4, printed p.266 (Trager/images/Chapter 4/page_265.png): the integrand is
// sum A_i(z) w_i / D(z) with A_i, D polynomials over K, and the square-free factorization and the
// gcd conditions (4) are taken in K[z]. A representative with i^2 in it is a different D.

// cz847RequireEqualInK fails unless got == orig in K(x): got.Num*orig.Den - got.Den*orig.Num
// reduces to zero modulo i^2+1. A tampered copy (got + orig) must not, unless orig is zero in K.
func cz847RequireEqualInK(t *testing.T, got, orig *RationalFunc, field *DifferentialField) {
	t.Helper()
	cross := NewRationalFunc(got.Num.Mul(orig.Den).Sub(got.Den.Mul(orig.Num)), polyOne)
	red, err := ReduceRationalFuncModuloField(cross, field)
	if err != nil || red == nil || !red.IsZero() {
		t.Fatalf("result %v is not equal to %v in K(x): residual %v err=%v", got, orig, red, err)
	}
	if got.IsZero() {
		return
	}
	bad := NewRationalFunc(got.Num.Mul(orig.Den).Add(got.Den.Mul(orig.Num)), polyOne)
	if redBad, _ := ReduceRationalFuncModuloField(bad, field); redBad != nil && redBad.IsZero() {
		t.Fatalf("tamper control: got + orig reduced to zero")
	}
}

// cz847DegreeIn is the degree of a nonzero p in v, 0 when v does not occur (polyMVDegreeInVar
// returns -1 then).
func cz847DegreeIn(p *PolyMV, v string) int {
	if d := polyMVDegreeInVar(p, v); d > 0 {
		return d
	}
	return 0
}

// cz847Pow returns p^k.
func cz847Pow(p *PolyMV, k int) *PolyMV {
	out := polyOne
	for n := 0; n < k; n++ {
		out = out.Mul(p)
	}
	return out
}

// TestCancelCoefficientReducesModuloRelationsCz847: a coefficient whose representative carries a
// power i^k with k >= 2 is returned reduced (i at degree at most one), certified equal in K(x),
// whether or not anything cancels and whether or not numerator or denominator is free of x.
func TestCancelCoefficientReducesModuloRelationsCz847(t *testing.T) {
	field := klwpdImaginaryField(t)
	consts := constantFieldAlgebraicVariables(field)
	x, i, a, b := NewPolyVar("x"), NewPolyVar("i"), NewPolyVar("a"), NewPolyVar("b")
	one := polyOne
	minusOne := NewPolyConst(big.NewRat(-1, 1))
	i2 := i.Mul(i)
	xx1 := one.Add(x.Mul(x))
	onePlusIx := one.Add(i.Mul(x))

	for _, tc := range []struct {
		name             string
		num, den         *PolyMV
		wantNumDeg       int // degree in x of the result's numerator (-1: the result is zero)
		wantDenDeg       int // degree in x of the result's denominator
		wantImagUnitFree bool
	}{
		{"Euler image of RUBI 4.3.1.2 row 231",
			minusOne.Mul(cz847Pow(xx1, 4)),
			a.Mul(i2.Sub(one).Mul(cz847Pow(x, 7)).Sub(i2.Add(one).Mul(cz847Pow(x, 5)))),
			8, 7, true},
		{"leading coefficient vanishes", one, i2.Add(one).Mul(cz847Pow(x, 3)).Add(x), 0, 1, true},
		{"numerator free of x", a, i2.Sub(one).Mul(x.Mul(x)).Sub(i2.Add(one)), 0, 2, true},
		{"denominator free of x", i2.Add(one).Mul(x.Mul(x)).Add(x), a, 1, 0, true},
		{"second parameter, i^2 only in the numerator", i2.Mul(b).Mul(x).Add(a), x.Mul(x).Add(b), 1, 2, true},
		{"reduction exposes a common factor over Q", x, i2.Add(one).Mul(cz847Pow(x, 3)).Add(x), 0, 0, true},
		{"i survives at degree one", i2.Mul(x).Add(i.Mul(a)), xx1, 1, 2, false},
		{"over the gcd degree guard: reduced, not cancelled",
			a.Mul(cz847Pow(onePlusIx, imaginaryCancelMaxDegree+1)), xx1, imaginaryCancelMaxDegree + 1, 2, false},
		{"numerator vanishes modulo i^2+1", i2.Add(one).Mul(x), xx1, -1, 0, true},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			c := NewRationalFunc(tc.num, tc.den)
			got, changed, err := cancelCoefficientOverConstantField(c, "x", field, consts)
			if err != nil {
				t.Fatalf("cancel: %v", err)
			}
			if !changed {
				t.Fatalf("coefficient %v returned unchanged; its representative carries i^2", c)
			}
			cz847RequireEqualInK(t, got, c, field)
			if tc.wantNumDeg < 0 {
				if !got.IsZero() {
					t.Fatalf("got %v, want 0 (the numerator is a multiple of i^2+1)", got)
				}
				return
			}
			if polyMVDegreeInVar(got.Num, "i") > 1 || polyMVDegreeInVar(got.Den, "i") > 1 {
				t.Errorf("result %v still carries i at degree >= 2", got)
			}
			if free := !polyHasVariable(got.Num, "i") && !polyHasVariable(got.Den, "i"); free != tc.wantImagUnitFree {
				t.Errorf("result %v: free of i = %v, want %v", got, free, tc.wantImagUnitFree)
			}
			if d := cz847DegreeIn(got.Num, "x"); d != tc.wantNumDeg {
				t.Errorf("numerator degree in x = %d, want %d (result %v)", d, tc.wantNumDeg, got)
			}
			if d := cz847DegreeIn(got.Den, "x"); d != tc.wantDenDeg {
				t.Errorf("denominator degree in x = %d, want %d (result %v)", d, tc.wantDenDeg, got)
			}
		})
	}
}

// TestCancelCoefficientLeavesReducedFormsCz847: nothing to reduce and nothing to cancel, a
// denominator that vanishes modulo i^2+1 (the coefficient is undefined over K), and the gcd degree
// guard with i at degree one all return the coefficient as given.
func TestCancelCoefficientLeavesReducedFormsCz847(t *testing.T) {
	field := klwpdImaginaryField(t)
	consts := constantFieldAlgebraicVariables(field)
	x, i, a := NewPolyVar("x"), NewPolyVar("i"), NewPolyVar("a")
	one := polyOne
	onePlusIx := one.Add(i.Mul(x))
	xx1 := one.Add(x.Mul(x))

	for _, tc := range []struct {
		name     string
		num, den *PolyMV
	}{
		{"i at degree one, coprime", one, onePlusIx},
		{"denominator vanishes modulo i^2+1", one, i.Mul(i).Add(one).Mul(x)},
		// (1+ix) divides 1+x^2 over K, so only the guard keeps this coefficient as given.
		{"over the gcd degree guard, i at degree one",
			a.Mul(onePlusIx).Mul(cz847Pow(one.Add(x), imaginaryCancelMaxDegree)), xx1},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			c := NewRationalFunc(tc.num, tc.den)
			got, changed, _ := cancelCoefficientOverConstantField(c, "x", field, consts)
			if changed || got != c {
				t.Fatalf("changed=%v result=%v, want the coefficient returned as given", changed, got)
			}
		})
	}
}

// TestNormalizeIntegrandPresentsOverKCz847: the whole integrand, as the algebraic core receives the
// Euler image of row 231, comes back with a denominator of degree 7 in x and no i, equal in K(x, y);
// an integrand that is zero in K is declined, not replaced by 0.
func TestNormalizeIntegrandPresentsOverKCz847(t *testing.T) {
	field := klwpdImaginaryField(t)
	x, i, a := NewPolyVar("x"), NewPolyVar("i"), NewPolyVar("a")
	one := polyOne
	i2 := i.Mul(i)
	xx1 := one.Add(x.Mul(x))
	num := NewPolyConst(big.NewRat(-1, 1)).Mul(cz847Pow(xx1, 4))
	den := a.Mul(cz847Pow(x, 7).Sub(cz847Pow(x, 5)).Mul(i2).Sub(cz847Pow(x, 7)).Sub(cz847Pow(x, 5)))

	t.Run("Euler image of row 231", func(t *testing.T) {
		fNum := NewPolyOverFieldMonomial("y", NewRationalFunc(num, polyOne), 1)
		fDen := NewPolyOverFieldConst(NewRationalFunc(den, polyOne))
		n, d, changed := NormalizeIntegrandOverImaginaryUnit(fNum, fDen, "y", "x", field, nil)
		if !changed {
			t.Fatalf("the integrand was returned unchanged with i^2 in its denominator")
		}
		got, err := polyOverFieldFracToRationalFuncMultivariate(n, d)
		if err != nil {
			t.Fatalf("recombine: %v", err)
		}
		if deg := polyMVDegreeInVar(got.Den, "x"); deg != 7 {
			t.Errorf("denominator %v has degree %d in x, want 7", got.Den, deg)
		}
		if polyHasVariable(got.Num, "i") || polyHasVariable(got.Den, "i") {
			t.Errorf("result %v still mentions i", got)
		}
		orig := NewRationalFunc(num.Mul(NewPolyVar("y")), den)
		cz847RequireEqualInK(t, got, orig, field)
	})
	t.Run("integrand zero in K: declined", func(t *testing.T) {
		fNum := NewPolyOverFieldMonomial("y", NewRationalFunc(i2.Add(one).Mul(x), polyOne), 1)
		fDen := NewPolyOverFieldConst(NewRationalFunc(xx1, polyOne))
		n, d, changed := NormalizeIntegrandOverImaginaryUnit(fNum, fDen, "y", "x", field, nil)
		if changed || n != fNum || d != fDen {
			t.Fatalf("an integrand that is zero in K must be declined, got %v / %v", n, d)
		}
	})
}

// cz847ReproducerBudget bounds the minimal reproducer: about 0.65 s with the fix, more than 75 s
// (one 380 s Riemann-Roch search) before it. Scaled for shard load.
const cz847ReproducerBudget = 30 * time.Second

// cz847Outcome runs integrateStringOutcome under a load-scaled wall-clock bound.
func cz847Outcome(t *testing.T, expr, variable string, params []string, budget time.Duration) *IntegrationOutcome {
	t.Helper()
	type result struct {
		outcome *IntegrationOutcome
		err     error
	}
	done := make(chan result, 1)
	start := time.Now()
	go func() {
		o, err := integrateStringOutcome(expr, variable, params, AlgebraicLogDisplayExplicit)
		done <- result{o, err}
	}()
	select {
	case r := <-done:
		if r.err != nil {
			t.Fatalf("integrate %s: %v", expr, r.err)
		}
		t.Logf("%s: status %s in %v", expr, r.outcome.Status, time.Since(start).Round(time.Millisecond))
		return r.outcome
	case <-time.After(loadbudget.Scale(budget)):
		t.Fatalf("integrate %s did not finish in %v: the core is searching the free-i lift again", expr, budget)
	}
	return nil
}

// TestEulerImageReproducerFinishesCz847: the merged Euler-chart image of row 231, the report's
// minimal reproducer. Its antiderivative needs an elliptic integral (HANG_INVESTIGATION.md 5.2), so
// the only acceptable outcomes are a decline or a verified special-function answer; a "proved
// non-elementary" verdict would come from a Riemann-Roch search miss, which is not a proof.
func TestEulerImageReproducerFinishesCz847(t *testing.T) {
	const expr = "(((w^2 + 1)^3/w^4)/(a + i*a*((-i)*(w^2 - 1))/(2*w)*((w^2 + 1)/(2*w))^(-1))*sqrt((w^2 + 1)*w))/w"
	outcome := cz847Outcome(t, expr, "w", []string{"a"}, cz847ReproducerBudget)
	if outcome.Status == IntegrationStatusNonElementary {
		t.Fatalf("status %s: a search miss must decline, not decide (answer %q)", outcome.Status, outcome.Formatted)
	}
	if outcome.Status != IntegrationStatusSuccess {
		return
	}
	if v := verifyRenderedAnswerNumeric(expr, outcome.Formatted, "w"); v != renderedMatch {
		t.Fatalf("answer %q does not differentiate to the integrand (verdict %v)", outcome.Formatted, v)
	}
}

// TestSecantPowerTangentRowsCz847 runs RUBI 4.3.1.2 rows 229-231
// (test_suites/rubi_generated/rubi_4_trig_functions_4_3_tangent_4_3_1_2_d_sec_m_a_b_tan_n_special_test.go,
// lines 54-56): 1/((e*sec(c+d*x))^(k/2)*(a+i*a*tan(c+d*x))) for k = 3, 5, 7. Before the fix each ran
// past 150 s (row 231 past the batch's 10-minute kill); with it they finish in 7-15 s. Opt-in: each
// row costs seconds to tens of seconds.
//
// The answer is the pipeline's certified special-function answer (imaginary-unit conjugate split,
// checked against the original integrand). verifyRenderedAnswerNumeric cannot judge these rows: it
// reads the parameter e as Euler's number, and even with e renamed it finds no usable sample on any
// binding (it declines on a tampered answer too), so it is evidence of nothing here. On 2026-11-23
// the three answers were checked instead by an independent five-point numerical derivative with
// Gauss-Legendre elliptic integrals, at negative and complex a and e on cos(c+d*x) > 0: relative
// error 5e-12 to 7e-11 at every sample, 1e-2 for 101/100 times the answer.
func TestSecantPowerTangentRowsCz847(t *testing.T) {
	if os.Getenv("BL_SLOW_TESTS") == "" {
		t.Skip("set BL_SLOW_TESTS=1: each row takes 7-30 s")
	}
	for _, k := range []string{"3", "5", "7"} {
		expr := "1/((e*sec(c+d*x))^(" + k + "/2)*(a+i*a*tan(c+d*x)))"
		t.Run("power "+k+"/2", func(t *testing.T) {
			outcome := cz847Outcome(t, expr, "x", []string{"a", "c", "d", "e"}, 150*time.Second)
			if outcome.Status != IntegrationStatusSuccess ||
				outcome.Semantics != IntegrationSemanticCertifiedSpecialFunction {
				t.Fatalf("status %s / %s, want a certified special-function answer (answer %q)",
					outcome.Status, outcome.Semantics, outcome.Formatted)
			}
			if outcome.Certificate == nil || !outcome.Certificate.Verified {
				t.Fatalf("answer %q carries no verified certificate", outcome.Formatted)
			}
			// cos^(k/2+2) reduces to cos^(-1/2) (k = 3, 7: elliptic_f) or cos^(1/2) (k = 5:
			// elliptic_e); either way the integrand is not elementary.
			if !strings.Contains(outcome.Formatted, "elliptic_f") && !strings.Contains(outcome.Formatted, "elliptic_e") {
				t.Errorf("answer %q has no elliptic integral; the integrand is not elementary", outcome.Formatted)
			}
		})
	}
}
