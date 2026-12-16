package polynomial

// End-to-end pins for integrands in K(x, sqrt(a+b/x)): a quadratic radical whose radicand is a
// RATIONAL function of x.
//
// int((c+d/x)^3/(a+b/x)^(5/2), x) hung (> 60 s, inside the Trager residue resultant over
// Q(a,b,c,d)), and its numeric twin int(1/(2+5/x)^(5/2), x) answered "Non-elementary integral".
// Both are elementary: the curve y^2 = a + b/x has genus 0. The gaps, each checked against
// Trager's thesis (Raab-Singer, "Integration in Finite Terms: Fundamental Sources"):
//
//  1. Model. The field builder presents sqrt(a+b/x) as y^2 = (ax+b)/x, so y is NOT integral
//     over K[x]. Trager Ch.2 (printed pp.245-246) requires the defining polynomial over K[x]
//     and monic, replacing y by ŷ = d·y otherwise. normalizeQuadraticSquarefree now moves the
//     odd denominator kernel into the generator (ŷ = x·y, ŷ^2 = x(ax+b)), and admits symbolic
//     constants in the radicand.
//  2. Integral basis. computeIntegralBasis started the Ford-Zassenhaus iteration from
//     [1, y]; the iteration only ever ENLARGES a module, so the non-integral start was never
//     repaired, and NormalizeIntegralBasisAtInfinity then multiplied x·y by x (Trager §2.3,
//     printed pp.253-254, only allows unimodular changes). Hermite reduction left non-simple
//     poles behind.
//  3. Post-Hermite smoothing. reduceQuadraticPolynomialRemainder subtracted D((x/2)·B·y) with
//     (x/2)·B·y not integral, putting a double pole back at the ramified place x = -b/a. The
//     pole denominator stopped being squarefree (Trager Ch.5 Thm 5.2, printed p.275, needs
//     simple roots of D), R(z) vanished identically -> false "Non-elementary"; over Q(a,b,c,d)
//     the same step blew the remainder up to degree 35 and the resultant never returned.
//  4. Hermite denominators. Over a parametric K the PolyMV cross-variable GCD does not cancel
//     (bd y1od), so Hermite measured a fake multiplicity and declared a stall; the coordinates
//     are now cancelled in K[x] (Trager Ch.4, printed p.266: sum A_i w_i / D with D ∈ K[x]).
//  5. The c = 0 rational parameterization then substituted x(t) through the per-variable PolyMV
//     recursion, which swelled over four parameters; it now composes in K[x].
//
// Every answer is checked independently by complex differentiation at points off the branch
// cuts, at parameter samples of BOTH signs (a symbolic sqrt(a) has no sign).

import (
	"strings"
	"testing"
	"time"
)

var rationalRadicandParamSets = []map[string]complex128{
	{"a": complex(2.3, 0), "b": complex(1.7, 0), "c": complex(0.9, 0), "d": complex(-1.1, 0)},
	{"a": complex(-1.3, 0), "b": complex(2.9, 0), "c": complex(-0.6, 0), "d": complex(0.8, 0)},
	{"a": complex(0.7, 0), "b": complex(-0.4, 0), "c": complex(1.3, 0), "d": complex(0.5, 0)},
}

var rationalRadicandSampleXs = []complex128{
	complex(0.7, 0.1), complex(1.9, 0.1), complex(3.1, 0.1), complex(-0.6, 0.1),
}

func assertRationalRadicandPrimitive(t *testing.T, integrand string, d time.Duration) {
	t.Helper()
	got := sqrtCompositumIntegrateOrFail(t, integrand, "x", d)
	if IsNoElementaryAnswerOutput(got) {
		t.Fatalf("int(%s, x) = %q; the curve has genus 0, the integral is elementary", integrand, got)
	}
	if strings.Contains(got, "∫") {
		t.Fatalf("int(%s, x) returned an unevaluated integral: %q", integrand, got)
	}
	for _, params := range rationalRadicandParamSets {
		v, err := verifyByComplexADAtRootSumAware(got, integrand, "x", params, rationalRadicandSampleXs)
		if err != nil {
			t.Fatalf("int(%s, x) = %q: complex-AD verification failed to run at %v: %v", integrand, got, params, err)
		}
		if v.checked == 0 {
			t.Fatalf("int(%s, x) = %q: no sample point was checked at %v (excluded: %v)", integrand, got, params, v.excluded)
		}
		// Central differences lose ~1e-6 to round-off on these large-coefficient answers (the
		// exact chain-rule check in algebraic/rational_radicand_quadratic_rendered_test.go
		// agrees to ~1e-12); a missing or wrong term is O(1), far above this bound.
		if v.worst > 1e-5 {
			t.Fatalf("int(%s, x) = %q: derivative mismatch %.3g at %v", integrand, got, v.worst, params)
		}
	}
}

// The reported case: hung before the fix.
func TestRationalRadicandQuadratic_ReportedCaseTerminatesAndVerifies(t *testing.T) {
	assertRationalRadicandPrimitive(t, "(c+d/x)^3/(a+b/x)^(5/2)", 60*time.Second)
}

// Same family, other exponents and numerators. Every one of these printed "Non-elementary
// integral" (or hung) before the fix.
func TestRationalRadicandQuadratic_FamilyVariations(t *testing.T) {
	for _, integrand := range []string{
		"1/(a+b/x)^(5/2)",
		"(c+d/x)/(a+b/x)^(5/2)",
		"(c+d/x)^2/(a+b/x)^(5/2)",
		"(c+d/x)^3/(a+b/x)^(3/2)",
		"(c+d/x)^3/(a+b/x)^(1/2)",
		"(c+d/x)^3*(a+b/x)^(1/2)",
		"(c+d/x)^3/(a+b/x)^(7/2)",
		"(c+d/x)^4/(a+b/x)^(5/2)",
		"(c+d/x)^2*(a+b/x)^(3/2)",
		"(a+b/x)^(3/2)",
		"x^2*(c+d/x)^3/(a+b/x)^(5/2)",
		"(c+d/x^2)/(a+b/x^2)^(3/2)",
		// Ferratica-1qub: the Hermite remainder keeps poles of order > 1 over x = ∞;
		// solved by moving a regular point to infinity (Trager §4.2).
		"(c+d/x)^3/(a+b/x^2)^(5/2)",
		"(3+2/x)^3/(2+5/x^2)^(5/2)",
		"(c+d/x)^2/(a+b/x^2)^(3/2)",
		"x*(c+d/x)^3/(a+b/x^2)^(5/2)",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			assertRationalRadicandPrimitive(t, integrand, 60*time.Second)
		})
	}
}

// Numeric twins: here the old route did not hang, it shipped a false "Non-elementary integral"
// (finite R(z) identically zero, no residues found at infinity; the true residues are
// ±25·sqrt(2)/32 at the two places over x = ∞ for the first one).
func TestRationalRadicandQuadratic_NumericTwinsAreElementary(t *testing.T) {
	for _, integrand := range []string{
		"1/(2+5/x)^(5/2)",
		"1/(2+5/x)^(7/2)",
		"(3+2/x)^3/(2+5/x)^(5/2)",
		"(3+2/x)^3/(2+5/x)^(7/2)",
		"(1+2/x)^3/(3-4/x)^(5/2)",
		"x^2/(2+5/x)^(5/2)",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			assertRationalRadicandPrimitive(t, integrand, 60*time.Second)
		})
	}
}

// The same integrands written directly in the normalised model y^2 = x(ax+b). The first used to
// answer via a later route only because Hermite stalled on the unreduced parametric denominator;
// once Hermite reduces (gap 4) the c = 0 parameterization runs and must not swell (gap 5).
func TestRationalRadicandQuadratic_NormalisedModelParametricHermite(t *testing.T) {
	for _, integrand := range []string{
		"x*(c*x+d)^3*sqrt(a*x^2+b*x)/(a*x+b)^3",
		"(c*x+d)^3*sqrt(a*x^2+b*x)/(a*x+b)^4",
		"(c*x+d)^3*sqrt(a*x^2+b*x)/(a*x+b)^5",
		"(c*x+2)^3*sqrt(a*x^2+b*x)/(a*x+b)^4",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			assertRationalRadicandPrimitive(t, integrand, 60*time.Second)
		})
	}
}

// polyMVQuoRem converts through PolyOverField in the main variable; the back-conversion used
// to drop every non-numeric coefficient, so (x·a + b) ÷ a^6 returned q = 0, rem = 0 and every
// caller took that for an exact division by 0 (Resultant, and so AlgebraicFunction.Norm,
// returned 0 for nonzero elements over Q(a, b)).
func TestPolyMVQuoRemKeepsMultivariateCoefficients(t *testing.T) {
	a, b, x := NewPolyVar("a"), NewPolyVar("b"), NewPolyVar("x")
	num := a.Mul(x).Add(b)
	for _, tc := range []struct {
		name string
		den  *PolyMV
	}{
		{"a^6", a.Mul(a).Mul(a).Mul(a).Mul(a).Mul(a)},
		{"a", a},
		{"b^2", b.Mul(b)},
		{"x", x},
	} {
		q, rem := polyMVQuoRem(num, tc.den)
		if q == nil || rem == nil {
			t.Fatalf("(%v) ÷ %s: nil quotient or remainder", num, tc.name)
		}
		if !q.Mul(tc.den).Add(rem).Sub(num).IsZero() {
			t.Fatalf("(%v) ÷ %s: q = %v, rem = %v do not reconstruct the dividend", num, tc.name, q, rem)
		}
		if rem.IsZero() {
			t.Fatalf("(%v) ÷ %s reported exact (rem = 0, q = %v); it is not", num, tc.name, q)
		}
	}
	// A genuine exact division still divides.
	if q, rem := polyMVQuoRem(num.Mul(a), a); rem == nil || !rem.IsZero() || !q.Sub(num).IsZero() {
		t.Fatalf("(a·(x·a + b)) ÷ a: q = %v, rem = %v", q, rem)
	}
}
