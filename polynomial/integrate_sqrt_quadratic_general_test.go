package polynomial

import (
	"math/big"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

func rqg(n int64) *big.Rat { return big.NewRat(n, 1) }

// TestSqrtQuadPrimitivesGeneral verifies the per-pole and base primitives of the
// general ∫R(x,√Q) algorithm (Bronstein Ch. 5) numerically — VerifyByDifferentiation
// is unreliable on these arcsin/log forms, so we use the finite-difference check.
func TestSqrtQuadPrimitivesGeneral(t *testing.T) {
	// C2: ∫1/√Q (base integral), both sign regimes.
	c2 := []struct {
		a, b, c *big.Rat
		integ   string
	}{
		{rqg(-1), rqg(0), rqg(2), "1/sqrt(2-x^2)"},     // a<0 arcsin
		{rqg(1), rqg(0), rqg(1), "1/sqrt(x^2+1)"},      // a>0 log
		{rqg(-9), rqg(0), rqg(13), "1/sqrt(13-9*x^2)"}, // a<0
		{rqg(1), rqg(2), rqg(5), "1/sqrt(x^2+2*x+5)"},  // a>0, b≠0
	}
	for _, tc := range c2 {
		got, ok := sqrtQuadInverseSqrtIntegral(tc.a, tc.b, tc.c, "x")
		if !ok || !verifyAntiderivativeNumeric(tc.integ, got, "x", nil) {
			t.Errorf("C2 ∫%s failed (ok=%v): %q", tc.integ, ok, got)
		}
	}
	// C3: ∫1/((x-p)√Q), Q(p)>0 (log) and Q(p)<0 (atan).
	c3 := []struct {
		a, b, c, p *big.Rat
		integ      string
	}{
		{rqg(-1), rqg(0), rqg(2), rqg(1), "1/((x-1)*sqrt(2-x^2))"},  // Qp=1>0
		{rqg(-1), rqg(0), rqg(2), rqg(2), "1/((x-2)*sqrt(2-x^2))"},  // Qp=-2<0
		{rqg(-1), rqg(0), rqg(2), rqg(-2), "1/((x+2)*sqrt(2-x^2))"}, // pole left of real interval
		{rqg(-10), rqg(-1), rqg(3), big.NewRat(-2, 3), "1/((x+2/3)*sqrt(3-x-10*x^2))"},
		{rqg(-1), rqg(0), rqg(9), rqg(1), "1/((x-1)*sqrt(9-x^2))"}, // Qp=8>0
		{rqg(1), rqg(0), rqg(1), rqg(0), "1/(x*sqrt(x^2+1))"},      // a>0, Qp=1>0
	}
	for _, tc := range c3 {
		got, ok := sqrtQuadSimplePoleIntegral(tc.a, tc.b, tc.c, tc.p, "x")
		if !ok || !verifyAntiderivativeNumeric(tc.integ, got, "x", nil) {
			t.Errorf("C3 ∫%s failed (ok=%v): %q", tc.integ, ok, got)
		}
	}
}

// Certify the rational identities behind the atan primitive in Q[x]. The
// printed-answer tests below additionally verify the implementation and branches.
func TestSqrtQuadSimplePoleAtanIdentity(t *testing.T) {
	for _, coefficients := range [][4]int64{
		{-1, 0, 2, -2}, {-1, 0, 2, 2}, {-3, 2, 5, -3},
		{-3, 2, 5, 3}, {1, 0, -2, 0}, {2, -3, -1, 1},
	} {
		a, b, c, p := rqg(coefficients[0]), rqg(coefficients[1]), rqg(coefficients[2]), rqg(coefficients[3])
		Q := uPoly{c, b, a}
		qp := uEval(Q, p)
		if qp.Sign() >= 0 {
			t.Fatal("test requires Q(p)<0")
		}
		s := uPoly{new(big.Rat).Neg(p), rqg(1)}
		beta := new(big.Rat).Add(new(big.Rat).Mul(rqg(2), new(big.Rat).Mul(a, p)), b)
		N := uAdd(uScale(s, beta), uPoly{new(big.Rat).Mul(rqg(2), qp)})
		disc := new(big.Rat).Sub(new(big.Rat).Mul(b, b), new(big.Rat).Mul(rqg(4), new(big.Rat).Mul(a, c)))
		den := uSub(uMul(N, N), uScale(Q, new(big.Rat).Mul(rqg(4), qp)))
		if !uEqual(den, uScale(uMul(s, s), disc)) {
			t.Fatalf("atan denominator identity failed for %v", coefficients)
		}
		num := uSub(uScale(Q, beta), uScale(uMul(N, uDeriv(Q)), big.NewRat(1, 2)))
		if !uEqual(num, uScale(s, new(big.Rat).Quo(disc, rqg(2)))) {
			t.Fatalf("atan derivative numerator identity failed for %v", coefficients)
		}
	}
}

func TestSqrtQuadPrimitivesFormalNegativeDefinite(t *testing.T) {
	a, b, c := rqg(-5), rqg(0), rqg(-1)
	tests := []struct {
		name      string
		integrand string
		build     func() (string, bool)
	}{
		{
			name:      "C2 base differential",
			integrand: "1/sqrt(-1-5*x^2)",
			build: func() (string, bool) {
				return sqrtQuadInverseSqrtIntegral(a, b, c, "x")
			},
		},
		{
			name:      "C3 rational simple pole",
			integrand: "1/(x*sqrt(-1-5*x^2))",
			build: func() (string, bool) {
				return sqrtQuadSimplePoleIntegral(a, b, c, rqg(0), "x")
			},
		},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			got, ok := tc.build()
			if !ok || strings.TrimSpace(got) == "" {
				t.Fatalf("formal quadratic primitive declined: %q", got)
			}
			worst, checked := complexFDVerify(t, got, tc.integrand, []float64{0.2, 0.4, 0.7, 1.1})
			if checked == 0 || worst > 1e-6 {
				t.Fatalf("formal primitive failed complex verification (n=%d worst=%g): %s", checked, worst, got)
			}
		})
	}
}

// TestSqrtQuadGeneral_RealPoles is the gap-#2 regression: bounded-radicand (a<0)
// R(x,√Q) integrands with REAL off-curve poles that the rest of the pipeline returns
// "Non-elementary" on are now recovered, as verified elementary forms, by the general
// decomposition wired as a last resort. (Cases where the existing pipeline instead
// hangs or emits an unverified answer upstream are separate pre-existing issues,
// tracked under ymj7 — the last resort only fires on a clean non-elementary verdict.)
func TestSqrtQuadGeneral_RealPoles(t *testing.T) {
	cases := []string{
		"sqrt(2-x^2)/(1-x^2)",    // symmetric real poles ±1
		"sqrt(2-x^2)/(1-x)",      // single real pole + polynomial reduction (E deg 1)
		"sqrt(13-9*x^2)/(1-x^2)", // scaled radicand
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			done := make(chan struct {
				r string
				e error
			}, 1)
			go func() {
				r, e := IntegrateString(expr, "x", NoOpTracer{})
				done <- struct {
					r string
					e error
				}{r, e}
			}()
			select {
			case got := <-done:
				if got.e != nil {
					t.Fatalf("%s: error %v", expr, got.e)
				}
				if got.r == "" || IsNoElementaryAnswerOutput(got.r) {
					t.Fatalf("%s: expected elementary, got %q", expr, got.r)
				}
				if !verifyAntiderivativeNumeric(expr, got.r, "x", nil) {
					t.Fatalf("%s -> %q: result does not verify numerically", expr, got.r)
				}
			case <-time.After(parallelLoadTimeout(30 * time.Second)):
				t.Fatalf("%s: did not terminate within 30s", expr)
			}
		})
	}
}

// TestSqrtQuadGeneral_Phase3Preempt verifies the Phase-3 routing contract: after
// the cleaner first-kind handlers, supported bounded R(x,√Q) cases are solved by
// the certified quadratic-curve decomposition before the generic algebraic core.
func TestSqrtQuadGeneral_Phase3Preempt(t *testing.T) {
	cases := []string{
		"sqrt(3-x-10*x^2)/(2+3*x)",
		"sqrt(3-x-10*x^2)/(1+x)",
		"(1+x)*sqrt(3-x-10*x^2)/(2+3*x)",
		"sqrt(2-x^2)/(x^2+x+1)",
		"sqrt(3-x^2)/((x-2)*(x^2+x+1))",
		"(x+3)/((x^2+x+1)*sqrt(2-x^2))",
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			parsed, err := parser.Parse(expr)
			if err != nil {
				t.Fatalf("parse %q: %v", expr, err)
			}
			got, ok := tryIntegrateSqrtQuadraticCertifiedPreempt(parsed, "x")
			if !ok || strings.TrimSpace(got) == "" || strings.Contains(strings.ToLower(got), "non-elementary") {
				t.Fatalf("certified preempt did not solve %q: ok=%v got=%q", expr, ok, got)
			}
			assertExactSqrtQuadraticPrimitive(t, expr, got)
		})
	}
}

// TestSqrtQuadGeneral_NoRegression confirms previously-handled shapes still work.
func TestSqrtQuadGeneral_NoRegression(t *testing.T) {
	for _, expr := range []string{
		"sqrt(2-x^2)/(1+x^2)", // complex-pole denominator (canonical reduction / arctan)
		"sqrt(1-x^2)",         // simple holomorphic-ish
		"1/sqrt(1-x^2)",       // arcsin
		"x/sqrt(1-x^2)",       // -sqrt(1-x^2)
	} {
		res, err := IntegrateString(expr, "x", NoOpTracer{})
		if err != nil || res == "" || IsNoElementaryAnswerOutput(res) {
			t.Fatalf("%s: regression, got %q (err %v)", expr, res, err)
		}
		if !verifyAntiderivativeNumeric(expr, res, "x", nil) {
			t.Fatalf("%s -> %q: regression, does not verify", expr, res)
		}
	}
}

func TestSqrtQuadGeneral_ShiftedPolynomialOverSqrtRegression(t *testing.T) {
	cases := []string{
		"x/sqrt(2-x-x^2)",
		"(x+1)/sqrt(2-x-x^2)",
		"x^2/sqrt(2-x-x^2)",
		"(2*x+1)/sqrt(2-x-x^2)",
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			done := make(chan struct {
				r string
				e error
			}, 1)
			go func() {
				r, e := IntegrateString(expr, "x", NoOpTracer{})
				done <- struct {
					r string
					e error
				}{r, e}
			}()
			select {
			case got := <-done:
				if got.e != nil {
					t.Fatalf("%s: error %v", expr, got.e)
				}
				if got.r == "" || IsNoElementaryAnswerOutput(got.r) {
					t.Fatalf("%s: expected elementary, got %q", expr, got.r)
				}
				if !verifyAntiderivativeNumeric(expr, got.r, "x", nil) {
					t.Fatalf("%s -> %q: result does not verify numerically", expr, got.r)
				}
			case <-time.After(parallelLoadTimeout(30 * time.Second)):
				t.Fatalf("%s: did not terminate within 30s", expr)
			}
		})
	}
}

func TestSqrtQuadGeneral_Phase3CleanOutputPreference(t *testing.T) {
	got, err := IntegrateString("1/sqrt(1-x^2)", "x", NoOpTracer{})
	if err != nil {
		t.Fatalf("IntegrateString returned error: %v", err)
	}
	if !strings.Contains(got, "arcsin(") {
		t.Fatalf("expected canonical arcsin first-kind primitive, got %q", got)
	}
	got, err = IntegrateString("sqrt(1-x^2)", "x", NoOpTracer{})
	if err != nil {
		t.Fatalf("IntegrateString returned error: %v", err)
	}
	if strings.Contains(got, "Σ_{") || strings.Contains(got, "tEuler") {
		t.Fatalf("expected clean first-kind primitive, got %q", got)
	}
	if !verifyAntiderivativeNumeric("sqrt(1-x^2)", got, "x", nil) {
		t.Fatalf("sqrt(1-x^2) -> %q: result does not verify numerically", got)
	}
}

func TestSqrtQuadGeneral_Phase4InverseFunctionArgumentGrouping(t *testing.T) {
	cases := []struct {
		name string
		got  func(t *testing.T) string
	}{
		{
			name: "arcsinh rational denominator helper",
			got: func(t *testing.T) string {
				t.Helper()
				return "arcsinh(" + formatInverseFunctionQuotientArg("x", "3/2") + ")"
			},
		},
		{
			name: "arcsin shifted rational denominator",
			got: func(t *testing.T) string {
				t.Helper()
				parsed, err := parser.Parse("1/sqrt(2-x-x^2)")
				if err != nil {
					t.Fatalf("parse: %v", err)
				}
				got, ok := tryIntegrateSqrtQuadraticGeneral(parsed, "x")
				if !ok {
					t.Fatalf("tryIntegrateSqrtQuadraticGeneral declined")
				}
				return got
			},
		},
		{
			name: "shifted arcsin rational denominator",
			got: func(t *testing.T) string {
				t.Helper()
				parsed, err := parser.Parse("sqrt(2-x-x^2)")
				if err != nil {
					t.Fatalf("parse: %v", err)
				}
				got, ok := tryIntegrateSqrtNegQuadraticGeneral(parsed, "x")
				if !ok {
					t.Fatalf("tryIntegrateSqrtNegQuadraticGeneral declined")
				}
				return got
			},
		},
		{
			name: "sine-power recurrence base",
			got: func(t *testing.T) string {
				t.Helper()
				got, ok := monomialOverSqrtConstMinusXSquaredPrimitive(0, big.NewRat(9, 4), "sqrt(9/4-x^2)", "x", map[int]string{})
				if !ok {
					t.Fatalf("monomialOverSqrtConstMinusXSquaredPrimitive declined")
				}
				return got
			},
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got := tc.got(t)
			if strings.Contains(got, "/3/2") {
				t.Fatalf("ambiguous rational denominator in %q", got)
			}
			if !strings.Contains(got, "/(3/2)") {
				t.Fatalf("expected grouped rational denominator in %q", got)
			}
			if _, err := parser.Parse(got); err != nil {
				t.Fatalf("grouped output should parse cleanly, got %q: %v", got, err)
			}
		})
	}
}
