package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// End-to-end tests for the Theorem 4.2 decision procedure and its wiring.
//
// Source: EXTENSION_OF_LIOUVILLE'S THEOREM/..._Page_17.png (journal p. 982) for section 7's
// ordering, _Page_20.png (p. 985) for the power-equating step.
//
// These go through IntegrateString, not through the stage APIs. Green stage tests prove nothing
// about production routing in this repository, so the assertions that matter here are the ones
// that exercise the CLI's own entry point.

// sscAssertIntegral checks that IntegrateString produces an answer containing want, and that the
// answer differentiates back to the integrand.
func sscAssertIntegral(t *testing.T, integrand, wantSubstring string) string {
	t.Helper()
	got, err := IntegrateString(integrand, "x")
	if err != nil {
		t.Fatalf("IntegrateString(%q): %v", integrand, err)
	}
	if isNonElementaryOutputString(got) {
		t.Fatalf("IntegrateString(%q) = %q, want an erf-elementary answer", integrand, got)
	}
	if wantSubstring != "" && !strings.Contains(got, wantSubstring) {
		t.Fatalf("IntegrateString(%q) = %q, want it to contain %q", integrand, got, wantSubstring)
	}
	// A decisive refutation fails the test. This used to be `== nil`, which can never fail (Ferratica-m3xp8).
	if VerifyByDifferentiation(integrand, got, "x").Refuted() {
		t.Fatalf("IntegrateString(%q) = %q, which does not differentiate back to the integrand",
			integrand, got)
	}
	return got
}

// The paper's two worked examples, through the CLI's own entry point.
//
//	Example 7.1, p. 983:  int exp(-exp(2x)+x) dx  = (sqrt(pi)/2) erf(exp(x))
//	Example 1.2,  p. 969:  int exp(-exp x + x/2) dx = sqrt(pi) erf(exp(x/2))
//
// Both returned "Non-elementary integral" before this stage.
func TestIntegrateStringPaperExamples(t *testing.T) {
	t.Run("Example 7.1", func(t *testing.T) {
		got := sscAssertIntegral(t, "exp(-exp(2*x)+x)", "erf(exp(x))")
		if !strings.Contains(got, "sqrt(pi)") {
			t.Fatalf("answer %q should carry the sqrt(pi) normalisation", got)
		}
	})
	t.Run("Example 1.2", func(t *testing.T) {
		// exp(x/2) is not in F; it is Proposition 5.4's F* that supplies it.
		sscAssertIntegral(t, "exp(-exp(x)+x/2)", "erf(exp(")
	})
}

// The family of u'*exp(-u^2) with u an exponential, which the pattern route could never reach
// because it only ever builds u affine in x.
func TestIntegrateStringExponentialErfFamily(t *testing.T) {
	cases := []struct {
		integrand string
		wantErf   string
	}{
		{"exp(-exp(2*x)+x)", "erf(exp(x))"},
		{"exp(x)*exp(-exp(2*x))", "erf(exp(x))"},
		{"exp(2*x)*exp(-exp(4*x))", "erf(exp(2*x))"},
		{"exp(3*x)*exp(-exp(6*x))", "erf(exp(3*x))"},
	}
	for _, tc := range cases {
		t.Run(tc.integrand, func(t *testing.T) {
			sscAssertIntegral(t, tc.integrand, tc.wantErf)
		})
	}
}

// The cases that already worked must keep working, and keep their existing shape: the pattern
// route runs first precisely so that nothing already answered changes.
func TestIntegrateStringGaussianFamilyUnchanged(t *testing.T) {
	cases := []struct {
		integrand string
		wantErf   bool
	}{
		{"exp(-x^2)", true},
		{"x^2*exp(-x^2)", true},
		{"exp(-x^2+x)", true},
		{"exp(-2*x^2+3*x-1)", true},
		// Elementary members of the family must NOT acquire an erf term.
		{"x*exp(-x^2)", false},
		{"x^3*exp(-x^2)", false},
		{"exp(x+exp(x))", false},
	}
	for _, tc := range cases {
		t.Run(tc.integrand, func(t *testing.T) {
			got := sscAssertIntegral(t, tc.integrand, "")
			hasErf := strings.Contains(got, "erf")
			if hasErf != tc.wantErf {
				t.Fatalf("IntegrateString(%q) = %q; erf present = %v, want %v",
					tc.integrand, got, hasErf, tc.wantErf)
			}
		})
	}
}

// The decision procedure must never invent an erf term for an integrand that is elementary.
// This is the failure mode a parametric solver that always returned a nonzero parameter would
// produce, and the odd Gaussian moments are where it would show up first.
func TestDecideErfElementaryDoesNotInventErfForElementaryIntegrands(t *testing.T) {
	for _, src := range []string{"x*exp(-x^2)", "x^3*exp(-x^2)", "x^5*exp(-x^2)"} {
		t.Run(src, func(t *testing.T) {
			builder, _ := sscFieldAndTower(t, src)
			gamma := sscBuildOver(t, builder, src)
			dec, err := DecideErfElementary(gamma, builder.Field)
			if err != nil {
				t.Fatalf("DecideErfElementary: %v", err)
			}
			if !dec.Decided || !dec.HasAntiderivative {
				t.Fatalf("expected a decided, positive answer, got %+v", dec)
			}
			if strings.Contains(dec.Answer, "erf") {
				t.Fatalf("%q is elementary but the answer %q carries an erf term", src, dec.Answer)
			}
		})
	}
}

// Theorem 4.2's hypothesis is a PURELY EXPONENTIAL extension of C(x). Anything else must come
// back undecided, never negative: reporting "no erf-elementary antiderivative" for a field the
// theorem does not cover would be asserting something never established.
func TestDecideErfElementaryRefusesOutsideItsHypothesis(t *testing.T) {
	for _, src := range []string{
		"exp(-log(x)^2)/x", // genuinely erf-elementary, but the field contains log x
		"log(x) + x",
		"tan(x)",
	} {
		t.Run(src, func(t *testing.T) {
			builder, gamma := sscBuildGamma(t, src)
			dec, err := DecideErfElementary(gamma, builder.Field)
			if err != nil {
				t.Fatalf("DecideErfElementary: %v", err)
			}
			if dec.Decided {
				t.Fatalf("%q is outside Theorem 4.2's hypothesis; the procedure must not decide it, got %+v",
					src, dec)
			}
			if len(dec.Undecided) == 0 {
				t.Fatal("an undecided outcome must carry a reason")
			}
		})
	}
}

// sscBuildGamma builds src once, returning both the builder that owns the field and the element
// itself. Building the same expression twice into one builder would try to re-adjoin its
// generators, which the field rejects.
func sscBuildGamma(t *testing.T, src string) (*FieldBuilder, *RationalFunc) {
	t.Helper()
	expr, errs := parser.Parse(src)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", src, errs)
	}
	builder := NewFieldBuilder("x")
	rf, err := builder.Build(expr)
	if err != nil {
		t.Fatalf("build %q: %v", src, err)
	}
	return builder, rf.Simplify()
}

// The wired fallback must decline cleanly on inputs it has no business touching, rather than
// erroring or returning junk.
func TestSSCErfDecisionFallbackDeclinesCleanly(t *testing.T) {
	if _, ok := trySSCErfDecisionFallback("x", "x", nil, nil, nil); ok {
		t.Fatal("a nil builder must be declined")
	}
	builder, _ := sscFieldAndTower(t, "exp(-x^2)")
	if _, ok := trySSCErfDecisionFallback("exp(-x^2)", "x", builder, nil, nil); ok {
		t.Fatal("nil numerator and denominator must be declined")
	}
}

// laurentInTheta underpins the power-equating step; a proper-fraction denominator in theta is
// the (7.4) part this driver does not handle and must refuse rather than silently drop.
func TestLaurentInThetaRefusesProperFractions(t *testing.T) {
	builder, tower := sscFieldAndTower(t, "exp(x) + exp(-exp(2*x)+x)")
	theta := tower.Levels[1][0].Var

	// A Laurent polynomial is fine, in both directions.
	for _, src := range []string{
		"exp(-exp(2*x)+x)",
		"1/exp(-exp(2*x)+x)",
		"exp(-exp(2*x)+x)^2 + 1/exp(-exp(2*x)+x)",
		"exp(x)",
	} {
		r := sscBuildOver(t, builder, src)
		if _, err := laurentInTheta(r, theta); err != nil {
			t.Fatalf("laurentInTheta(%q): %v", src, err)
		}
	}

	// 1/(theta + 1) is a proper fraction with an irreducible denominator other than theta.
	r := sscBuildOver(t, builder, "1/(exp(-exp(2*x)+x)+1)")
	if _, err := laurentInTheta(r, theta); err == nil {
		t.Fatal("a proper-fraction denominator in theta must be refused, not dropped")
	}
}

// The coefficients extracted by laurentInTheta must reassemble to the original element.
func TestLaurentInThetaRoundTrips(t *testing.T) {
	builder, tower := sscFieldAndTower(t, "exp(x) + exp(-exp(2*x)+x)")
	theta := tower.Levels[1][0].Var
	thetaRF := NewRationalFunc(NewPolyVar(theta), polyOne).Simplify()

	for _, src := range []string{
		"exp(-exp(2*x)+x)",
		"x^2*exp(-exp(2*x)+x)",
		"1/exp(-exp(2*x)+x)",
		"exp(-exp(2*x)+x)^3 + exp(x)*exp(-exp(2*x)+x)",
	} {
		t.Run(src, func(t *testing.T) {
			r := sscBuildOver(t, builder, src)
			coeffs, err := laurentInTheta(r, theta)
			if err != nil {
				t.Fatalf("laurentInTheta: %v", err)
			}
			recon := rationalZero
			for j, c := range coeffs {
				if rationalFuncDependsOnVar(c, theta) {
					t.Fatalf("coefficient for theta^%d still mentions theta: %s", j, c.String())
				}
				recon = recon.Add(c.Mul(powRationalFuncIntFromInt(thetaRF, j)))
			}
			if !recon.Simplify().Sub(r).Simplify().IsZero() {
				t.Fatalf("reassembled %s, want %s", recon.Simplify().String(), r.String())
			}
		})
	}
}
