package algebraic_test

// Self-tests for the RootSum-aware rendered-answer verifier (Ferratica-gaqc).
//
// A verifier nobody verified is worth nothing: this repo's recurring failure is precisely a
// GATE that is wrong about correct mathematics, or silent about wrong mathematics. So before
// the verifier is allowed to judge a production answer it must (a) reproduce closed-form
// derivatives that can be checked by hand, and (b) REJECT answers that are wrong in the exact
// way this repo has shipped before — a dropped or mis-scaled term.

import (
	"math"
	"math/cmplx"
	"strings"
	"testing"
)

// TestRootSumVerifier_KnownClosedForms: Σ forms whose value is elementary and known by hand.
func TestRootSumVerifier_KnownClosedForms(t *testing.T) {
	cases := []struct {
		name     string
		rendered string
		// want is the exact derivative of the rendered expression.
		want func(x complex128) complex128
	}{
		{
			// log(x−√2) + log(x+√2) = log(x²−2)  ⇒  2x/(x²−2)
			name:     "norm of a quadratic orbit",
			rendered: "Σ_{z: z^2-2 = 0} (1)*log(x-z)",
			want:     func(x complex128) complex128 { return 2 * x / (x*x - 2) },
		},
		{
			// i·log(x−i) − i·log(x+i)  ⇒  −2/(x²+1)
			name:     "conjugate pair with c(z) = z",
			rendered: "Σ_{z: z^2+1 = 0} (z)*log(x-z)",
			want:     func(x complex128) complex128 { return -2 / (x*x + 1) },
		},
		{
			// Σ_{z³=1} log(x−z) = log(x³−1) ⇒ 3x²/(x³−1)
			name:     "cube roots of unity, constant coefficient",
			rendered: "Σ_{z: z^3-1 = 0} (1)*log(x-z)",
			want:     func(x complex128) complex128 { return 3 * x * x / (x*x*x - 1) },
		},
		{
			// A quadratic orbit over K = Q(√3): roots ±√(1+√3), so the sum is
			// log(x²−1−√3) ⇒ 2x/(x²−1−√3). Exercises an irrational printed coefficient.
			name:     "orbit polynomial with sqrt(3) coefficients",
			rendered: "Σ_{z: z^2-1-sqrt(3) = 0} (1)*log(x-z)",
			want: func(x complex128) complex128 {
				return 2 * x / (x*x - complex(1+math.Sqrt(3), 0))
			},
		},
		{
			// c(z) genuinely of higher degree: Σ_{z⁴=1} z²·log(x−z)
			//   = log(x−1) − log(x−i) + log(x+1) − log(x+i)  (z² = ±1)
			//   ⇒ 1/(x−1) + 1/(x+1) − 1/(x−i) − 1/(x+i) = 2x/(x²−1) − 2x/(x²+1)
			name:     "quartic orbit with c(z) = z^2",
			rendered: "Σ_{z: z^4-1 = 0} (z^2)*log(x-z)",
			want: func(x complex128) complex128 {
				return 2*x/(x*x-1) - 2*x/(x*x+1)
			},
		},
		{
			// The Σ block must compose with ordinary surrounding structure.
			name:     "sigma block inside a larger expression",
			rendered: "x^2 + (1/2)*Σ_{z: z^2+1 = 0} (z)*log(x-z) - log(x)",
			want: func(x complex128) complex128 {
				return 2*x + complex(0.5, 0)*(-2/(x*x+1)) - 1/x
			},
		},
	}

	samples := []complex128{2.3, 3.7, 5.1, -4.2, complex(1.4, 0.6), complex(-2.7, 1.1)}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			for _, x := range samples {
				got, err := derivativeOfRendered(tc.rendered, x)
				if err != nil {
					t.Fatalf("at x=%v: %v", x, err)
				}
				want := tc.want(x)
				if d := cmplx.Abs(got - want); d > 1e-9*(1+cmplx.Abs(want)) {
					t.Fatalf("at x=%v: got %v want %v (|diff| = %g)", x, got, want, d)
				}
			}
		})
	}
}

// TestRootSumVerifier_RejectsWrongAnswers is the load-bearing test: the verifier must FAIL on
// answers corrupted in the ways this repo has actually shipped. If any of these passes, the
// verifier is decorative and every result it blesses is unsupported.
func TestRootSumVerifier_RejectsWrongAnswers(t *testing.T) {
	// Truth: d/dx [log(x−1) + Σ_{z²+z+1=0} log(x−z)] = d/dx log(x³−1) = 3x²/(x³−1).
	truth := func(x complex128) complex128 { return 3 * x * x / (x*x*x - 1) }

	corruptions := []struct {
		name     string
		rendered string
	}{
		{"a whole term dropped", "log(x-1)"},
		{"the sigma term dropped", "log(x-1) + 0*log(x)"},
		{"coefficient halved", "log(x-1) + Σ_{z: z^2+z+1 = 0} (1/2)*log(x-z)"},
		{"wrong sign on the sigma term", "log(x-1) - Σ_{z: z^2+z+1 = 0} (1)*log(x-z)"},
		{"orbit polynomial perturbed", "log(x-1) + Σ_{z: z^2+z+2 = 0} (1)*log(x-z)"},
		{"log argument perturbed", "log(x-1) + Σ_{z: z^2+z+1 = 0} (1)*log(x-2*z)"},
	}

	samples := []complex128{2.3, 3.7, 5.1, -4.2, complex(1.4, 0.6), complex(-2.7, 1.1)}

	// Control: the uncorrupted answer must pass, otherwise the rejections below prove nothing.
	good := "log(x-1) + Σ_{z: z^2+z+1 = 0} (1)*log(x-z)"
	for _, x := range samples {
		got, err := derivativeOfRendered(good, x)
		if err != nil {
			t.Fatalf("control: at x=%v: %v", x, err)
		}
		if d := cmplx.Abs(got - truth(x)); d > 1e-9*(1+cmplx.Abs(truth(x))) {
			t.Fatalf("control: the CORRECT answer was rejected at x=%v (|diff| = %g)", x, d)
		}
	}

	for _, c := range corruptions {
		t.Run(c.name, func(t *testing.T) {
			detected := false
			for _, x := range samples {
				got, err := derivativeOfRendered(c.rendered, x)
				if err != nil {
					detected = true // an error is also a rejection
					break
				}
				if d := cmplx.Abs(got - truth(x)); d > 1e-9*(1+cmplx.Abs(truth(x))) {
					detected = true
					break
				}
			}
			if !detected {
				t.Fatalf("the verifier ACCEPTED a corrupted answer (%s): %s", c.name, c.rendered)
			}
		})
	}
}

// TestRootSumVerifier_ExtractorIsStrict pins that unrecognized Σ shapes are errors, never
// silently dropped terms -- a skipped term would make the whole check vacuous.
func TestRootSumVerifier_ExtractorIsStrict(t *testing.T) {
	bad := []string{
		"Σ_{z: z^2-2 = 0} (1)*sin(x-z)", // not c*log(v)
		"Σ_{z: z^2-2 } (1)*log(x-z)",    // no "= 0"
		"Σ_{z^2-2 = 0} (1)*log(x-z)",    // no ':'
		"Σ_{z: z^2-2 = 0} (1)*log(x-z",  // unbalanced log(
		"Σ_{z: z^2-2 = 0 (1)*log(x-z)",  // unbalanced brace
		// This block has no *log( of its own, so an unguarded scan would run past it and steal
		// the NEXT term's log -- silently verifying an expression other than the one printed.
		"Σ_{z: z^2-2 = 0} 1 + 2*log(x)",
		"Σ_{z: z^2-2 = 0} 1 + Σ_{w: w^2-3 = 0} (1)*log(x-w)",
	}
	for _, s := range bad {
		if _, _, err := extractRenderedRootSums(s); err == nil {
			t.Fatalf("extractor accepted a malformed Σ form: %q", s)
		}
	}

	// A Σ condition that is not a polynomial in the bound variable must be REJECTED, not
	// silently interpolated: garbage roots would make every downstream comparison meaningless.
	for _, s := range []string{
		"Σ_{z: sqrt(z)-2 = 0} (1)*log(x-z)",
		"Σ_{z: exp(z)-1 = 0} (1)*log(x-z)",
		"Σ_{z: 1/z-2 = 0} (1)*log(x-z)",
	} {
		if _, err := derivativeOfRendered(s, complex(3.1, 0)); err == nil {
			t.Fatalf("verifier accepted a non-polynomial Σ condition: %q", s)
		}
	}

	// Two blocks in one answer are both captured, with independent z bindings.
	rewritten, blocks, err := extractRenderedRootSums(
		"Σ_{z: z^2+1 = 0} (z)*log(x-z) + Σ_{w: w^2-2 = 0} (1)*log(x-w)")
	if err != nil {
		t.Fatalf("extractor rejected a well-formed two-block answer: %v", err)
	}
	if len(blocks) != 2 {
		t.Fatalf("expected 2 Σ blocks, got %d", len(blocks))
	}
	if blocks[0].zVar != "z" || blocks[1].zVar != "w" {
		t.Fatalf("wrong bound variables: %q, %q", blocks[0].zVar, blocks[1].zVar)
	}
	if !strings.Contains(rewritten, "rsq(0)") || !strings.Contains(rewritten, "rsq(1)") {
		t.Fatalf("rewritten answer lost a placeholder: %q", rewritten)
	}

	// -2/(x²+1) from the first block, 2x/(x²−2) from the second.
	x := complex(3.3, 0)
	got, err := derivativeOfRendered(
		"Σ_{z: z^2+1 = 0} (z)*log(x-z) + Σ_{w: w^2-2 = 0} (1)*log(x-w)", x)
	if err != nil {
		t.Fatalf("two-block evaluation: %v", err)
	}
	want := -2/(x*x+1) + 2*x/(x*x-2)
	if d := cmplx.Abs(got - want); d > 1e-9 {
		t.Fatalf("two-block derivative: got %v want %v (|diff| = %g)", got, want, d)
	}
}

// TestRootSumVerifier_MixesCurveAndRootInsideLog pins the shape the Welz answer actually has:
// a log argument involving BOTH the curve's y and the summation variable z. The expected value
// is built here from hardcoded roots ±i and an explicit two-term sum, so the root finder, the
// z binding and the AD chain are each checked against a path that does not use them.
func TestRootSumVerifier_MixesCurveAndRootInsideLog(t *testing.T) {
	y := sqrtBinding("y", func(x cdual) cdual {
		return cdAdd(cdConst(1), cdMul(x, cdMul(x, x)))
	})
	rendered := "Σ_{z: z^2+1 = 0} (z)*log(y-z*x)"

	for _, xv := range []float64{0.6, 1.1, 1.9, 2.8, 3.7, 5.2} {
		x := complex(xv, 0)
		got, err := derivativeOfRendered(rendered, x, y)
		if err != nil {
			t.Fatalf("at x=%v: %v", xv, err)
		}
		// y = sqrt(1+x³), y' = 3x²/(2y). For each root z: d/dx z·log(y−z·x) = z(y'−z)/(y−z·x).
		yv := cmplx.Sqrt(1 + x*x*x)
		yp := 3 * x * x / (2 * yv)
		want := complex(0, 0)
		for _, z := range []complex128{complex(0, 1), complex(0, -1)} {
			want += z * (yp - z) / (yv - z*x)
		}
		if d := cmplx.Abs(got - want); d > 1e-10*(1+cmplx.Abs(want)) {
			t.Fatalf("at x=%v: got %v want %v (|diff| = %g)", xv, got, want, d)
		}
	}
}

// TestRootSumVerifier_HandlesAlgebraicBinding pins the curve binding used for answers that
// mention y directly (y² = 1+x³ for the Welz target).
func TestRootSumVerifier_HandlesAlgebraicBinding(t *testing.T) {
	y := sqrtBinding("y", func(x cdual) cdual {
		return cdAdd(cdConst(1), cdMul(x, cdMul(x, x)))
	})
	// d/dx log(y) = y'/y = (3x²/(2y))/y = 3x²/(2(1+x³)).
	for _, xv := range []float64{0.7, 1.3, 2.9, 4.1, 5.5, 6.2} {
		x := complex(xv, 0)
		got, err := derivativeOfRendered("log(y)", x, y)
		if err != nil {
			t.Fatalf("at x=%v: %v", xv, err)
		}
		want := 3 * x * x / (2 * (1 + x*x*x))
		if d := cmplx.Abs(got - want); d > 1e-12*(1+cmplx.Abs(want)) {
			t.Fatalf("at x=%v: got %v want %v", xv, got, want)
		}
	}
}
