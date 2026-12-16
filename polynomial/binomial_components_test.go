package polynomial

// Tests for Ferratica-gc1u (binomial_components.go). See that file's header for the math
// (Trager thesis Ch.3 Theorems 3.4/3.6, Lang Algebra II Cor 2.2, Schultz Section 7 Lemma 7.4).

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/parser"
)

// binomialComponentTestXs are the sample points named in the task spec:
// x in {1.3+-0.1i, -1.7+-0.1i, 0.2+-1.5i, -0.3+-1.5i}.
var binomialComponentTestXs = []complex128{
	complex(1.3, 0.1), complex(1.3, -0.1),
	complex(-1.7, 0.1), complex(-1.7, -0.1),
	complex(0.2, 1.5), complex(0.2, -1.5),
	complex(-0.3, 1.5), complex(-0.3, -1.5),
}

func integrateOrFailBinomial(t *testing.T, expr string) *IntegrationOutcome {
	t.Helper()
	out, err := IntegrateExpr(expr, "x", nil)
	if err != nil {
		t.Fatalf("%s: IntegrateExpr error: %v", expr, err)
	}
	if out == nil || out.Status != IntegrationStatusSuccess {
		var status IntegrationStatus
		formatted := ""
		if out != nil {
			status = out.Status
			formatted = out.Formatted
		}
		t.Fatalf("%s: expected Success, got status=%q formatted=%q", expr, status, formatted)
	}
	if strings.Contains(strings.ToLower(out.Formatted), "non-elementary") {
		t.Fatalf("%s: got a Non-elementary answer: %q", expr, out.Formatted)
	}
	return out
}

func requireBinomialMethod(t *testing.T, expr string, out *IntegrationOutcome, want string) {
	t.Helper()
	got := ""
	if out.Certificate != nil {
		got = out.Certificate.Method
	}
	if got != want {
		t.Fatalf("%s: expected Method %q, got %q (Reason=%q)", expr, want, got, certificateReason(out))
	}
}

func certificateReason(out *IntegrationOutcome) string {
	if out == nil || out.Certificate == nil {
		return ""
	}
	return out.Certificate.Reason
}

// TestBinomialComponentsRepros reproduces the two measured defects from the task spec:
//   - (4*x^2)^(1/4)/(1+x): y^4 - 4*x^2 = (y^2-2*x)*(y^2+2*x), REDUCIBLE over Q(x) (d=2, two linear
//     Z^2-4 factors).
//   - (2*x^2)^(1/4)/(1+x): y^4 - 2*x^2 is irreducible over Q(x) but not ABSOLUTELY irreducible
//     (d=2, Z^2-2 stays irreducible over Q, a single degree-2 factor).
//
// Both must now integrate, agree with the original integrand under principal-branch complex AD at
// every sample, and carry Method "binomial-function-algebra-components" (this is exactly the
// integrand shape the new route exists for, so the normal pipeline's own failure -- an error in
// both cases, confirmed by the exploratory run this bead started from -- always falls through to it).
func TestBinomialComponentsRepros(t *testing.T) {
	for _, expr := range []string{
		"(4*x^2)^(1/4)/(1+x)",
		"(2*x^2)^(1/4)/(1+x)",
	} {
		out := integrateOrFailBinomial(t, expr)
		requireBinomialMethod(t, expr, out, "binomial-function-algebra-components")
		requireCorrectAt(t, expr, out.Formatted, nil, binomialComponentTestXs)
	}
}

// TestBinomialComponentsVariations covers the general family: a higher power of the same reducible
// radicand (3/4 instead of 1/4), a squarefree-block radicand with TWO distinct factors sharing one
// exponent (x^2*(x+1)^2), a parametric coefficient whose square class depends on the parameter's own
// sign (a^2*x^2 -- Z^2-a^2 is reducible in Q(a) itself, kappa = +-a, no fresh parameter needed at
// all), and a root index whose Z^d-c splits into a LINEAR and a QUADRATIC factor at once (8*x^3,
// Z^3-8 = (Z-2)*(Z^2+2*Z+4): one component uses a concrete kappa=2, the other a fresh parameter
// symbol standing in for a root of Z^2+2*Z+4).
//
// (9*x^2)^(1/4)/(1+x^2) is included too, per the spec, but it is NOT expected to carry the new
// Method: it already integrates successfully through the pre-existing
// "radical-rational-subfield-descent" route (tryIntegrateRadicalRationalPullback, which never builds
// an algebraic curve model at all and so never hits the reducibility defect). Per item 5 of the
// spec ("this leaves every currently successful answer untouched"), integrateOverBinomialComponents
// is wired as a FALLBACK that only runs once the normal path has already failed or returned a
// non-Success status -- it is never even attempted here, so asserting the new Method on this case
// would contradict the spec's own "leave successes untouched" requirement. Correctness is still
// checked.
func TestBinomialComponentsVariations(t *testing.T) {
	for _, tc := range []struct {
		expr       string
		params     []map[string]complex128
		wantMethod string
	}{
		{"(4*x^2)^(3/4)/(1+x)", nil, "binomial-function-algebra-components"},
		{"(9*x^2)^(1/4)/(1+x^2)", nil, "radical-rational-subfield-descent"},
		{"(x^2*(x+1)^2)^(1/4)/x", nil, "binomial-function-algebra-components"},
		{"(a^2*x^2)^(1/4)/(1+x)", []map[string]complex128{{"a": 2.3}, {"a": -1.3}}, "binomial-function-algebra-components"},
		{"(8*x^3)^(1/6)/(1+x)", nil, "binomial-function-algebra-components"},
	} {
		out := integrateOrFailBinomial(t, tc.expr)
		requireBinomialMethod(t, tc.expr, out, tc.wantMethod)
		requireCorrectAt(t, tc.expr, out.Formatted, tc.params, binomialComponentTestXs)
	}
}

// TestBinomialComponentsControlsUnchanged pins the three integrands that already succeeded before
// this bead (they are all absolutely irreducible: (x^2)^(1/4) and (4*x^2)^(1/4) trivially, since
// d==1 for x^2's own square-free factorization even though 4*x^2 = c*T^d with d=2 has a NONTRIVIAL
// binomial decomposition -- it is the pre-existing radical-rational-subfield-descent route's own
// genus-0 descent that already integrates it directly, without ever needing an algebraic curve
// model, so this bead's fallback is correctly never reached). Their Method must stay exactly what
// it was: this bead's hook only ever runs after the normal path has already failed.
func TestBinomialComponentsControlsUnchanged(t *testing.T) {
	for _, expr := range []string{
		"(4*x^2)^(1/4)",
		"(2*x^2)^(1/4)",
		"(x^2)^(1/4)",
	} {
		out, err := IntegrateExpr(expr, "x", nil)
		if err != nil {
			t.Fatalf("%s: unexpected error: %v", expr, err)
		}
		requireBinomialMethod(t, expr, out, "radical-rational-subfield-descent")
	}
}

// TestBinomialComponentDecompositionUnit checks the Trager Section 3.3 decomposition (d, m, T, c) directly
// against hand-verified values for the three named cases (Z^2-4, Z^2-2, Z^3-8's own radicands).
func TestBinomialComponentDecompositionUnit(t *testing.T) {
	for _, tc := range []struct {
		radicand     string
		n            int
		wantD, wantM int
		wantC        *big.Rat
		wantT        string
	}{
		// 4*x^2 = 4 * x^2: squarefree factor g_1 = x, e_1 = 2; d = gcd(4,2) = 2; m = 2; T = x^(2/2) = x; c = 4.
		{"4*x^2", 4, 2, 2, big.NewRat(4, 1), "x"},
		// 2*x^2: identical shape, c = 2 (NOT a perfect square in Q -- Z^2-2 stays irreducible).
		{"2*x^2", 4, 2, 2, big.NewRat(2, 1), "x"},
		// 8*x^3, root index n=6 (from the atom's own 1/6 exponent): g_1 = x, e_1 = 3;
		// d = gcd(6,3) = 3; m = 2; T = x^(3/3) = x; c = 8.
		{"8*x^3", 6, 3, 2, big.NewRat(8, 1), "x"},
	} {
		parsed, errs := parser.Parse(tc.radicand)
		if len(errs) > 0 {
			t.Fatalf("%s: parse error: %v", tc.radicand, errs)
		}
		fb := NewFieldBuilderWithParams("x", nil)
		rf, err := fb.BuildNormalized(parsed)
		if err != nil || rf == nil {
			t.Fatalf("%s: build error: %v", tc.radicand, err)
		}
		decomp, ok := computeBinomialDecomposition(rf.Simplify(), "x", tc.n)
		if !ok {
			t.Fatalf("%s (n=%d): decomposition declined", tc.radicand, tc.n)
		}
		if decomp.d != tc.wantD || decomp.m != tc.wantM {
			t.Fatalf("%s (n=%d): got d=%d m=%d, want d=%d m=%d", tc.radicand, tc.n, decomp.d, decomp.m, tc.wantD, tc.wantM)
		}
		cVal, numeric := ratValueIfConstant(decomp.c)
		if !numeric || cVal.Cmp(tc.wantC) != 0 {
			t.Fatalf("%s (n=%d): got c=%v, want %v", tc.radicand, tc.n, decomp.c, tc.wantC)
		}
		if got := strings.TrimSpace(decomp.T.Simplify().String()); got != tc.wantT {
			t.Fatalf("%s (n=%d): got T=%q, want %q", tc.radicand, tc.n, got, tc.wantT)
		}
	}
}

// TestBinomialComponentCRTIdempotentsUnit checks the CRT idempotents e_phi for Z^2-4 (two linear factors),
// Z^2-2 (one irreducible quadratic factor -- e = 1, no split needed), and Z^3-8 (one linear and one
// irreducible quadratic factor at once): e_phi^2 = e_phi mod Z^d-c for every factor, and the
// idempotents sum to 1 mod Z^d-c (Lang, Algebra II, GTM 211, Cor 2.2).
func TestBinomialComponentCRTIdempotentsUnit(t *testing.T) {
	for _, tc := range []struct {
		d         int
		c         *big.Rat
		wantCount int
	}{
		{2, big.NewRat(4, 1), 2},
		{2, big.NewRat(2, 1), 1},
		{3, big.NewRat(8, 1), 2},
	} {
		factors, ok := factorBinomialZPolynomial(tc.d, NewRationalConst(tc.c))
		if !ok {
			t.Fatalf("d=%d c=%v: factorBinomialZPolynomial declined", tc.d, tc.c)
		}
		if len(factors) != tc.wantCount {
			t.Fatalf("d=%d c=%v: got %d factors, want %d", tc.d, tc.c, len(factors), tc.wantCount)
		}
		idem, ok := binomialCRTIdempotents(factors)
		if !ok {
			t.Fatalf("d=%d c=%v: binomialCRTIdempotents declined", tc.d, tc.c)
		}
		modulus := NewPolyOverFieldMonomial(binomialZVar, rationalOne, tc.d).Sub(NewPolyOverFieldConst(NewRationalConst(tc.c)))
		if !binomialIdempotentsSound(idem, modulus) {
			t.Fatalf("d=%d c=%v: idempotents unsound (e_i^2 != e_i, or sum != 1, mod Z^%d - %v)", tc.d, tc.c, tc.d, tc.c)
		}
	}
}
