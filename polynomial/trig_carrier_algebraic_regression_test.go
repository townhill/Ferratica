package polynomial

import (
	"math/big"
	"strings"
	"testing"
	"time"
)

// This corpus exercises one exact theorem route, not 21 table entries.  A common
// affine trig argument is replaced by u=sin(theta), cos(theta), or tan(theta);
// multiple angles are reduced by Chebyshev identities and the resulting algebraic
// differential is integrated in its exact simple-radical field.  See the repository
// source images Bronstein/Chapter 5/page_188.png--page_194.png and
// Trager/images/Appendix/page_286.png--page_292.png.
func TestTrigCarrierAlgebraicRubiCorpus(t *testing.T) {
	cases := []struct {
		name string
		expr string
	}{
		{"mixed-multiple-angle-negative-quadratic", "cos(x)*cos(2*x)*sin(3*x)/(-5+4*sin(x)^2)^(5/2)"},
		{"rational-plus-two-quadratic-fields", "(-2*cos(x)^3*(-1+sin(x))+cos(2*x)*sin(x))/(sin(x)^2*sqrt(-5+sin(x)^2))"},
		{"conjugate-quadratic-radical-denominator", "cos(3*x)/(-sqrt(-1+8*cos(x)^2)+sqrt(3*cos(x)^2-sin(x)^2))"},
		{"fifth-root-sine-pullback", "(2-3*sin(x)^2)^(3/5)*sin(4*x)"},
		{"cosine-cofactor-quadratic-root", "cos(x)*sqrt(cos(2*x))"},
		{"sine-cofactor-three-halves", "cos(2*x)^(3/2)*sin(x)"},
		{"quadratic-root-over-cosine-cube", "cos(2*x)^(3/2)/cos(x)^3"},
		{"power-descent-two-quadratic-roots", "(3*sin(x)^3-cos(x)*sin(4*x))/(cos(2*x)^(7/2)*csc(x)^2)"},
		{"secant-three-halves", "(4-5*sec(x)^2)^(3/2)"},
		{"reciprocal-secant-three-halves", "1/(4-5*sec(x)^2)^(3/2)"},
		{"cotangent-and-sine-quadratic-root", "(-2*cot(x)^2+sin(x))/(1+5*tan(x)^2)^(3/2)"},
		{"cotangent-radical-rational", "(-3+cos(2*x))/(cos(x)^4*sqrt(4-cot(x)^2))"},
		{"secant-quadratic-poles", "(3+sin(x)^2)*tan(x)^3/((-2+cos(x)^2)*(5-4*sec(x)^2)^(3/2))"},
		{"tangent-quadratic-log-part", "(sec(x)^2-3*sqrt(4*sec(x)^2+5*tan(x)^2)*tan(x))/(sin(x)^2*(4*sec(x)^2+5*tan(x)^2)^(3/2))"},
		{"cubic-tangent-radical", "tan(x)*(1-7*tan(x)^2)^(2/3)"},
		{"sixth-root-tangent-field", "tan(x)*((1-3*sec(x)^2)^(1/3)*sin(x)^2+3*tan(x)^2)/(cos(x)^2*(1-3*sec(x)^2)^(5/6)*(1-sqrt(1-3*sec(x)^2)))"},
		{"ninth-power-cosine-sixth-root", "(1+2*cos(x)^9)^(5/6)*tan(x)"},
		{"logarithmic-cubic-tangent-field", "cot(x)*(1+(1-8*tan(x)^2)^(1/3))/(cos(x)^2*(1-8*tan(x)^2)^(2/3))"},
		{"quartic-root-sine-field", "(5*cos(x)^2-sqrt(-1+5*sin(x)^2))*tan(x)/((-1+5*sin(x)^2)^(1/4)*(2+sqrt(-1+5*sin(x)^2)))"},
		{"third-root-double-angle", "cos(x)^4*cos(2*x)^(2/3)*tan(x)"},
		{"tangent-double-angle-square-root", "sqrt(tan(x)*tan(2*x))"},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			expr, err := parseStandaloneExpr(tc.expr)
			if err != nil {
				t.Fatalf("parse %q: %v", tc.expr, err)
			}
			got, ok := tryIntegrateTrigOddCofactorSubstitution(expr, "x")
			if !ok || strings.TrimSpace(got) == "" || isNonElementaryOutputString(got) {
				t.Fatalf("exact trig-carrier integration declined %q: %q", tc.expr, got)
			}
		})
	}
}

// Variations ensure the implementation remains a carrier/subfield algorithm rather
// than becoming coupled to the coefficients and exponents in the RUBI examples.
func TestTrigCarrierAlgebraicFamilies(t *testing.T) {
	for _, exprText := range []string{
		"cos(x)*(3-2*sin(x)^2)^(3/2)",
		"sin(x)*(2+3*cos(x)^2)^(5/2)",
		"tan(x)*(2-5*tan(x)^2)^(2/3)",
		"cot(x)*(1+(2-3*tan(x)^2)^(1/3))/(cos(x)^2*(2-3*tan(x)^2)^(2/3))",
	} {
		exprText := exprText
		t.Run(exprText, func(t *testing.T) {
			expr, err := parseStandaloneExpr(exprText)
			if err != nil {
				t.Fatal(err)
			}
			got, ok := tryIntegrateTrigOddCofactorSubstitution(expr, "x")
			if !ok || strings.TrimSpace(got) == "" || isNonElementaryOutputString(got) {
				t.Fatalf("family member declined: %s", exprText)
			}
		})
	}
}

// Odd half-integer reciprocal powers must be normalized to the canonical
// K(u,sqrt(Q_2)) basis before an Euler chart is considered. In that basis the direct
// quadratic-field Hermite/partial-fraction decomposition handles the pole structure
// exactly; routing the raw power through Euler rationalization caused the former
// 12-minute deadline exhaustion.
func TestTrigCarrierReciprocalThreeHalvesQuadraticField(t *testing.T) {
	for _, exprText := range []string{
		"1/(4-5*sec(x)^2)^(3/2)",
		"1/(9-5*sec(x)^2)^(3/2)",
		"1/(4-5*sec(2*x)^2)^(3/2)",
	} {
		exprText := exprText
		t.Run(exprText, func(t *testing.T) {
			expr, err := parseStandaloneExpr(exprText)
			if err != nil {
				t.Fatal(err)
			}
			got, ok := tryIntegrateTrigOddCofactorSubstitution(expr, "x")
			if !ok || strings.TrimSpace(got) == "" || isNonElementaryOutputString(got) {
				t.Fatalf("canonical quadratic-field route declined %q: %q", exprText, got)
			}
		})
	}
}

func TestTrigCarrierReciprocalThreeHalvesDirectQuadraticImage(t *testing.T) {
	for _, image := range []string{
		"sqrt(-1-5*u^2)/((1+u^2)*(-1-5*u^2)^2)",
		"sqrt(4-5*u^2)/((1+u^2)*(4-5*u^2)^2)",
	} {
		image := image
		t.Run(image, func(t *testing.T) {
			expr, err := parseStandaloneExpr(image)
			if err != nil {
				t.Fatal(err)
			}
			rf, ext, a, b, c, ok := sqrtQuadraticGeneralDataAnySign(expr, "u")
			if !ok {
				t.Fatalf("quadratic-field extraction declined %q", image)
			}
			got, ok := integrateSqrtQuadraticGeneralDecomposition(rf, ext, a, b, c, "u", expr)
			if !ok || strings.TrimSpace(got) == "" {
				t.Fatalf("direct quadratic-field decomposition declined %q", image)
			}
		})
	}
}

func TestSqrtQuadRamifiedHermiteReduction(t *testing.T) {
	for _, tc := range []struct {
		name        string
		q           uPoly
		wantA       *big.Rat
		wantReduced *big.Rat
	}{
		{
			name:        "negative-definite branch polynomial",
			q:           uPoly{big.NewRat(-1, 1), new(big.Rat), big.NewRat(-5, 1)},
			wantA:       big.NewRat(-5, 4),
			wantReduced: big.NewRat(1, 4),
		},
		{
			name:        "bounded branch polynomial",
			q:           uPoly{big.NewRat(4, 1), new(big.Rat), big.NewRat(-5, 1)},
			wantA:       big.NewRat(5, 36),
			wantReduced: big.NewRat(1, 9),
		},
	} {
		t.Run(tc.name, func(t *testing.T) {
			w := uPoly{big.NewRat(1, 1), new(big.Rat), big.NewRat(1, 1)}
			terms, reducedNum, reducedDen, ok := sqrtQuadRamifiedHermiteReduction(
				uOne(), uMul(w, tc.q), tc.q, "u",
			)
			if !ok {
				t.Fatal("ramified Hermite reduction declined an exact quadratic-field input")
			}
			if len(terms) != 1 || !strings.Contains(terms[0], "("+ratLit(tc.wantA)+")*u") {
				t.Fatalf("unexpected algebraic primitive term: %v", terms)
			}
			if !uEqual(reducedNum, uPoly{tc.wantReduced}) || !uEqual(reducedDen, w) {
				t.Fatalf("reduced differential = (%s)/(%s), want (%s)/(%s)",
					uToString(reducedNum, "u"), uToString(reducedDen, "u"),
					ratLit(tc.wantReduced), uToString(w, "u"))
			}
		})
	}
}

func TestTrigCarrierDoesNotReclassifyNonElementaryRadicals(t *testing.T) {
	for _, exprText := range []string{
		"sqrt(sin(x))",
		"sqrt(cos(x))",
		"1/sqrt(sin(x))",
	} {
		expr, err := parseStandaloneExpr(exprText)
		if err != nil {
			t.Fatal(err)
		}
		if got, ok := tryIntegrateTrigOddCofactorSubstitution(expr, "x"); ok {
			t.Fatalf("elementary trig-carrier route accepted non-elementary %q as %q", exprText, got)
		}
	}
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. The integrator's TimeLimit is cooperative and cannot interrupt a single exact
// operation, so a timed-out worker used to keep running beside every later test. The bound below
// is a LAST-RESORT HANG BOUND; any genuine speed assertion travels into the child with the work.
func init() {
	BLRegisterSubprocCase("trig-carrier-algebraic/PublicRouteCarriesExactCertificate", func(t *testing.T) {
		const expr = "(-2*cos(x)^3*(-1+sin(x))+cos(2*x)*sin(x))/(sin(x)^2*sqrt(-5+sin(x)^2))"
		opts := DefaultIntegrateOptions()
		opts.CollectTrace = false
		out, err := IntegrateExpr(expr, "x", opts)
		if err != nil {
			t.Fatal(err)
		}
		if out == nil || out.Certificate == nil {
			t.Fatal("public integration route returned no certificate")
		}
		if out.Certificate.Method != "exact-trig-carrier-algebraic-substitution" ||
			!out.Certificate.Verified {
			t.Fatalf("public route lost exact carrier certificate: %+v", out.Certificate)
		}
		if strings.TrimSpace(out.Formatted) == "" || isNonElementaryOutputString(out.Formatted) {
			t.Fatalf("public route declined elementary carrier integral: %q", out.Formatted)
		}
	})
}

func TestTrigCarrierAlgebraicPublicRouteCarriesExactCertificate(t *testing.T) {
	// Isolated runtime is about 15 seconds; the bound only has to catch the former unbounded
	// verifier rebuilding the whole trig/algebraic tower.
	BLRunBounded(t, "trig-carrier-algebraic/PublicRouteCarriesExactCertificate",
		parallelLoadTimeout(120*time.Second))
}
func TestTrigCarrierExactPresentationNormalization(t *testing.T) {
	expr, err := parseStandaloneExpr("(t/sqrt(1+t^2))^2")
	if err != nil {
		t.Fatal(err)
	}
	normalized := rewriteNeutralElements(normalizeExactIntegerPowersOfProducts(expr))
	if got := strings.TrimSpace(formatExpr(normalized)); got != "t^2/(1 + t^2)" {
		t.Fatalf("integer-power product normalization: got %q", got)
	}

	// The affine radical detector must compare exact Q(z) elements, not only their
	// surface syntax: 1-3*(1+z) and -2-3*z define the same sixth-root generator.
	radical, err := parseStandaloneExpr("((1-3*(1+z))^(1/3))/(sqrt(1-3*(1+z)))")
	if err != nil {
		t.Fatal(err)
	}
	if _, ok := tryIntegrateSingleAffineRadicalRational(radical, "z"); !ok {
		t.Fatal("single affine radical rationalization did not recognize an exact nested affine base")
	}
}

func TestQuadraticConicRationalPointChart(t *testing.T) {
	pointCases := []struct {
		name    string
		a, b, c *big.Rat
	}{
		{"integer point", big.NewRat(2, 1), big.NewRat(0, 1), big.NewRat(-1, 1)},
		{"affine point", big.NewRat(2, 1), big.NewRat(2, 1), big.NewRat(-3, 1)},
		{"rational point", big.NewRat(2, 1), big.NewRat(0, 1), big.NewRat(1, 2)},
	}
	for _, tc := range pointCases {
		x0, y0, ok := findBoundedExactRationalPointOnQuadratic(tc.a, tc.b, tc.c)
		if !ok {
			t.Fatalf("%s: exact rational point not found", tc.name)
		}
		value := new(big.Rat).Add(
			new(big.Rat).Add(new(big.Rat).Mul(tc.a, new(big.Rat).Mul(x0, x0)), new(big.Rat).Mul(tc.b, x0)),
			tc.c,
		)
		if value.Cmp(new(big.Rat).Mul(y0, y0)) != 0 {
			t.Fatalf("%s: (%s,%s) is not on the conic", tc.name, x0, y0)
		}
	}

	// y^2=3*x^2+2 has no Q-point (already used by the algebraic package's
	// mod-3 obstruction regression), so the bounded exact search must not invent one.
	if x0, y0, ok := findBoundedExactRationalPointOnQuadratic(
		big.NewRat(3, 1), big.NewRat(0, 1), big.NewRat(2, 1),
	); ok {
		t.Fatalf("false rational point on y^2=3*x^2+2: (%s,%s)", x0, y0)
	}

	for _, exprText := range []string{
		"1/sqrt(2*u^2-1)",
		"u^2/sqrt(2*u^2+2*u-3)",
		"1/sqrt(2*u^2+1/2)",
	} {
		expr, err := parseStandaloneExpr(exprText)
		if err != nil {
			t.Fatal(err)
		}
		primitive, ok := tryIntegrateRationalOfSqrtQuadraticImpl(expr, "u", true, newIntegrationRouteWork(), false)
		if !ok || strings.TrimSpace(primitive) == "" {
			t.Fatalf("exact rational-point chart declined %q", exprText)
		}
	}
}
