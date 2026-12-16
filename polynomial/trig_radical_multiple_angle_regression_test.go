package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// Regression (Ferratica-ts9y): trig-radical integrands mixing BASE and MULTIPLE
// angles over half-integer radical powers declined. Fixes: (1) exact Chebyshev
// multiple-angle expansion (cos kθ = T_k(cos θ), sin kθ = sin θ·U_{k−1}(cos θ)) before the
// odd-cofactor u = sin/cos substitution; (2) the substitution's radical gate accepts
// half-integer POWERS, not just sqrt calls; (3) parity-probe mode ordering so the odd
// cofactor's mode runs before the wall budget burns; (4) quotients with polynomial
// numerators expand to monomials over the common radical denominator in the additive
// fallback; (5) even sqrt powers collapse (sqrt(A)² → A) in normalization.
func TestTrigRadicalMultipleAngleFamily(t *testing.T) {
	// pendingRefuted lists the rows pinned to "no refuted answer ships" instead of "an elementary
	// primitive" (Ferratica-23vv, final round item 5b; follow-up bead hk1hu). Their only available
	// answer is the exact core's (exact-trig-carrier-algebraic-substitution) for sqrt(cos(x)^3*sin(x)),
	// which is wrong on the real axis (flagged by the 256-bit refuter at x = -6.3+0.1i), so the
	// acceptance gate and the final veto withhold it. See noRefutedAnswerShips23vv.
	pendingRefuted := map[string]string{
		"(cos(2*x)-sqrt(sin(2*x)))/sqrt(cos(x)^3*sin(x))": "hk1hu",
		"sqrt(sin(2*x))/sqrt(cos(x)^3*sin(x))":            "hk1hu",
		"(sin(2*x)-sqrt(sin(2*x)))/sqrt(cos(x)^3*sin(x))": "hk1hu",
	}
	cases := []struct {
		integrand string
		wantSub   string
	}{
		{"cos(x)*cos(2*x)/(2-5*sin(x)^2)^(3/2)", "sqrt(2 - 5*sin(x)^2)"},   // RUBI audit (Timofeev)
		{"sin(5*x)/(5*cos(x)^2+9*sin(x)^2)^(5/2)", "arcsin((2/3)*cos(x))"}, // RUBI audit (Timofeev)
		{"sin(x)*sin(2*x)/(3-2*cos(x)^2)^(3/2)", ""},                       // family variation
		// Negative half-integer powers of 1±sin/cos: the half-angle perfect squares give
		// base = 2·T(phase)², and the sign-carrying assembly T·(∫T^(−m))/sqrt(base) is a
		// globally valid antiderivative (certified by the numeric derivative gate inside
		// tryIntegrateHalfAngleSinCosHalfIntegerPower before it returns).
		{"1/sqrt(1+cos(2*x))", "sqrt(1 + cos(2*x))"},  // RUBI audit (Timofeev)
		{"1/sqrt(1-cos(2*x))", "sqrt(1 - cos(2*x))"},  // RUBI audit (Timofeev)
		{"1/(1-cos(3*x))^(3/2)", "1 + cos((3*x)/2)"},  // RUBI audit (Timofeev)
		{"1/sqrt(1+sin(x))", "sqrt(1 + sin(x))"},      // family: sin phase, m=1
		{"3/(1+cos(x))^(5/2)", ""},                    // family: constant multiple, m=5
		{"(1-cos(2*x))^(-1/2)", "sqrt(1 - cos(2*x))"}, // family: explicit negative power shape
		{"5/sqrt(1-cos(x/2))", "sqrt(1 - cos(x/2))"},  // family: fractional angle scale
		// Radical-of-radical quotients under t=tan(x), v=sqrt(t): a half-integer residual
		// (1+t²)-power delegates the algebraic v-problem R(v)·sqrt(1+v^(2D)) to the
		// pipeline, and numerator sums whose terms rationalize into different
		// half-integer classes split term-wise; both paths verify numerically.
		{"(cos(2*x)-sqrt(sin(2*x)))/sqrt(cos(x)^3*sin(x))", "sqrt(tan(x))"}, // RUBI audit (Timofeev)
		{"sqrt(sin(2*x))/sqrt(cos(x)^3*sin(x))", ""},                        // family: half-integer residual alone (√2·asinh(tan x))
		{"sqrt(sin(2*x))/sqrt(cos(x)*sin(x)^3)", ""},                        // family: sin-heavy mirror
		{"(sin(2*x)-sqrt(sin(2*x)))/sqrt(cos(x)^3*sin(x))", ""},             // family: sum-split variation
		// Scaled base angles (Ferratica-2mpi): the parity probe reflects at the
		// EXACT θ→−θ / θ→π−θ maps for θ=c·x+d, so odd-in-sin integrands with even or
		// rational c order the u=cos mode first instead of burning the wall budget;
		// homogeneousLinearCoeff peels constant denominators ((10*x)/3).
		{"sin(10*x)/(5*cos(2*x)^2+9*sin(2*x)^2)^(5/2)", ""},       // 2mpi reproducer: even scaled base
		{"sin(10*x/3)/(5*cos(2*x/3)^2+9*sin(2*x/3)^2)^(5/2)", ""}, // 2mpi: rational frequency
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			if _, pending := pendingRefuted[tc.integrand]; pending {
				noRefutedAnswerShips23vv(t, tc.integrand, nil, numericCheck23vv(tc.integrand, nil))
				return
			}
			done := make(chan string, 1)
			go func() {
				got, err := IntegrateString(tc.integrand, "x", NoOpTracer{})
				if err != nil {
					done <- "ERR:" + err.Error()
					return
				}
				done <- got
			}()
			select {
			case got := <-done:
				if IsNoElementaryAnswerOutput(got) || strings.HasPrefix(got, "ERR:") {
					t.Fatalf("expected an elementary primitive for %q, got %q", tc.integrand, got)
				}
				// Antiderivatives are compared semantically below. Requiring one RUBI
				// presentation component rejects exact equivalent forms produced by a
				// different conic chart (for example arcsin versus a rational arctan).
				if !verifyAntiderivativeNumeric(tc.integrand, got, "x", nil) {
					t.Fatalf("primitive for %q = %q failed numeric derivative check", tc.integrand, got)
				}
			case <-time.After(parallelLoadTimeout(240 * time.Second)):
				t.Fatalf("IntegrateString(%q) did not terminate within the no-hang budget", tc.integrand)
			}
		})
	}
}

// TestTrigParityProbeScaledBase pins the exact-reflection parity classification
// (Ferratica-2mpi): for base angle θ = c·x the cos-flip test must reflect at
// x → π/c − x, not the fixed x → π − x (which for even c flips sin instead and
// misclassifies odd-in-sin integrands as odd-in-cos too).
func TestTrigParityProbeScaledBase(t *testing.T) {
	cases := []struct {
		integrand        string
		scale            float64
		wantSin, wantCos bool
	}{
		{"sin(5*x)/(5*cos(x)^2+9*sin(x)^2)^(5/2)", 1, true, false},
		{"sin(10*x)/(5*cos(2*x)^2+9*sin(2*x)^2)^(5/2)", 2, true, false},
		{"sin(10*x/3)/(5*cos(2*x/3)^2+9*sin(2*x/3)^2)^(5/2)", 2.0 / 3.0, true, false},
		{"cos(x)*cos(2*x)/(2+5*sin(x)^2)^(3/2)", 1, false, true},
		{"cos(2*x)*cos(4*x)/(2+5*sin(2*x)^2)^(3/2)", 2, false, true},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.integrand)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse failed: %v", errs)
			}
			oddSin, oddCos, ok := trigParityProbe(parsed, "x", tc.scale, 0)
			if !ok {
				t.Fatalf("trigParityProbe(%q) declined", tc.integrand)
			}
			if oddSin != tc.wantSin || oddCos != tc.wantCos {
				t.Fatalf("trigParityProbe(%q) = (oddSin=%v, oddCos=%v), want (%v, %v)",
					tc.integrand, oddSin, oddCos, tc.wantSin, tc.wantCos)
			}
		})
	}
}
