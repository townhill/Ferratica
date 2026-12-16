package algebraic

import (
	"strings"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
	"ferratica/polynomial"
)

// Ferratica-yp96g. Over K = Q(params) the residue resultant eliminated against the full
// pole denominator, radicand factor included. For x^10/((a+b*x^3)^(4/3)*(c+d*x^3)) that is a
// degree-6 target, 19 interpolation nodes, and a subresultant PRS per node whose coefficients
// reach degree ~100 in a..d: over three minutes per R(z), and the pipeline asks for R(z) several
// times, so the RUBI batch ran past 3m15s at 1.5 GB/s. parametricBranchFreeResidueTarget
// interpolates against the branch-free cofactor q and multiplies the dropped z^(n*deg g) back,
// so R(z) is unchanged up to a constant of K.

// pbrVar returns the variable v as a PolyMV.
func pbrVar(v string) *polynomial.PolyMV { return polynomial.NewPolyVar(v) }

// pbrCubicBinomial returns a + b*x^3.
func pbrCubicBinomial(a, b string) *polynomial.PolyMV {
	return pbrVar(a).Add(pbrVar(b).Mul(retXPow(3)))
}

// pbrScaledNumerator builds A = coeff * y^yExp (+ 1 at y^0 when withY0).
func pbrScaledNumerator(ext *AlgebraicExtension, coeff *polynomial.RationalFunc, yExp int, withY0 bool) *AlgebraicFunction {
	rep := polynomial.NewPolyOverFieldMonomial("y", coeff, yExp)
	if withY0 {
		rep = rep.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
	}
	return NewAlgebraicFunction(rep, ext)
}

func TestParametricBranchFreeResidueTargetFiresAndGuards(t *testing.T) {
	F := pbrCubicBinomial("a", "b")
	ext := retRadicalExt(F, 3)
	denom := retOverField(t, F.Mul(pbrCubicBinomial("c", "d")))
	DPrime, err := denom.Differentiate()
	if err != nil {
		t.Fatalf("Differentiate(denom): %v", err)
	}
	one := polynomial.NewRationalOne()

	t.Run("fires on y^3 = a+b*x^3", func(t *testing.T) {
		A := pbrScaledNumerator(ext, one, 2, false)
		q, zPower, ok := parametricBranchFreeResidueTarget(A, denom, DPrime, ext, nil)
		if !ok {
			t.Fatal("reduction must fire: pure radical, a_0 = 0, gcd(g, D') = 1, polynomial coefficients")
		}
		if q.Degree() != 3 || zPower != 9 {
			t.Fatalf("got target of degree %d and z^%d, want degree 3 and z^9 (n = 3, deg g = 3)", q.Degree(), zPower)
		}
		Fx := retOverField(t, F)
		if g, gerr := polynomial.PolyGCD(q, Fx); gerr != nil || g.Degree() != 0 {
			t.Fatalf("target %s still shares a factor with the radicand: gcd = %v (%v)", q, g, gerr)
		}
		if _, rem, derr := polynomial.PolyDivide(denom, q); derr != nil || !rem.IsZero() {
			t.Fatalf("target %s does not divide denom: remainder %v (%v)", q, rem, derr)
		}
	})

	t.Run("number-field gate unchanged", func(t *testing.T) {
		// reducedResidueEliminationTarget keeps the full denominator over Q(params); the pole
		// support it feeds (finite_place_orbit_certificate, residue_lattice_torsion) must not move.
		A := pbrScaledNumerator(ext, one, 2, false)
		if got := reducedResidueEliminationTarget(A, denom, DPrime, ext, nil); got.Degree() != denom.Degree() {
			t.Fatalf("reducedResidueEliminationTarget must keep the full parametric denominator, got %v", got)
		}
	})

	t.Run("a_0 nonzero", func(t *testing.T) {
		A := pbrScaledNumerator(ext, one, 2, true)
		if _, _, ok := parametricBranchFreeResidueTarget(A, denom, DPrime, ext, nil); ok {
			t.Fatal("a nonzero y^0 component carries residues at the branch places; the reduction must stand down")
		}
	})

	t.Run("coefficient pole on the radicand", func(t *testing.T) {
		// Precondition (4): a_2 = 1/(a+b*x^3) has a pole at every root of g, so the collapse
		// N(r, z) = (a_0(r) - z*D'(r))^n cannot be read off the coefficients.
		coeff := polynomial.NewRationalFunc(retConst(1), F)
		A := pbrScaledNumerator(ext, coeff, 2, false)
		if _, _, ok := parametricBranchFreeResidueTarget(A, denom, DPrime, ext, nil); ok {
			t.Fatal("a power-basis coefficient with a pole on g must keep the full denominator")
		}
	})

	t.Run("repeated radicand factor", func(t *testing.T) {
		// (3): (a+b*x^3)^2 makes D' vanish on g.
		sq := retOverField(t, F.Mul(F).Mul(pbrCubicBinomial("c", "d")))
		sqD, derr := sq.Differentiate()
		if derr != nil {
			t.Fatalf("Differentiate: %v", derr)
		}
		A := pbrScaledNumerator(ext, one, 2, false)
		if _, _, ok := parametricBranchFreeResidueTarget(A, sq, sqD, ext, nil); ok {
			t.Fatal("gcd(g, D') != 1 must keep the full denominator")
		}
	})

	t.Run("rational coefficients keep the historic path", func(t *testing.T) {
		Fq := retConst(1).Add(retConst(2).Mul(retXPow(3)))
		extQ := retRadicalExt(Fq, 3)
		denomQ := retOverField(t, Fq.Mul(retConst(3).Add(retConst(5).Mul(retXPow(3)))))
		dQ, derr := denomQ.Differentiate()
		if derr != nil {
			t.Fatalf("Differentiate: %v", derr)
		}
		A := pbrScaledNumerator(extQ, one, 2, false)
		if _, _, ok := parametricBranchFreeResidueTarget(A, denomQ, dQ, extQ, nil); ok {
			t.Fatal("over Q the reduction must stand down")
		}
	})

	t.Run("algebraic constants keep their own path", func(t *testing.T) {
		kField, _, _ := quadraticConstantField(t)
		A := pbrScaledNumerator(ext, one, 2, false)
		if _, _, ok := parametricBranchFreeResidueTarget(A, denom, DPrime, ext, kField); ok {
			t.Fatal("a field with algebraic constants must not take the Q(params) reduction")
		}
	})

	t.Run("square roots keep the full target", func(t *testing.T) {
		// Sec 7 scope: the reduction let the core reach a Risch DE that grinds on
		// (b+2*c*x)*sqrt(a+b*x+c*x^2)/(d+e*x)^5 (TestParametricHang47d15Terminates).
		Fq := pbrVar("a").Add(pbrVar("b").Mul(pbrVar("x"))).Add(pbrVar("c").Mul(retXPow(2)))
		extQ := retRadicalExt(Fq, 2)
		denomQ := retOverField(t, Fq.Mul(pbrVar("d").Add(pbrVar("e").Mul(pbrVar("x")))))
		dQ, derr := denomQ.Differentiate()
		if derr != nil {
			t.Fatalf("Differentiate: %v", derr)
		}
		A := pbrScaledNumerator(extQ, one, 1, false)
		if _, _, ok := branchFreeResidueSplit(A, denomQ, dQ, extQ); !ok {
			t.Fatal("test is vacuous: the shared preconditions must hold for the square root")
		}
		if _, _, ok := parametricBranchFreeResidueTarget(A, denomQ, dQ, extQ, nil); ok {
			t.Fatal("a square root must keep the full denominator")
		}
	})
}

// TestParametricBranchFreeResidueTargetPreservesResiduePolynomial checks the claim the reduction
// rests on, on curves small enough to interpolate the full target directly: the restored
// z^(n*deg g) * Res_x(N, q) equals Res_x(N, g*q) up to a nonzero constant of K. Variations cover
// cube and fourth roots, a linear and a quadratic radicand, and several y-powers in A.
func TestParametricBranchFreeResidueTargetPreservesResiduePolynomial(t *testing.T) {
	x := pbrVar("x")
	cases := []struct {
		name  string
		F     *polynomial.PolyMV // radicand
		n     int
		other *polynomial.PolyMV // branch-free pole factor
		yExp  int
		coeff *polynomial.PolyMV // coefficient of y^yExp in A
	}{
		{"cbrt, quadratic radicand, y", x.Mul(x).Add(pbrVar("a")), 3, x.Sub(pbrVar("c")), 1, retConst(1)},
		{"cbrt, quadratic radicand, y^2", x.Mul(x).Add(pbrVar("a")), 3, x.Sub(pbrVar("c")), 2, x.Add(pbrVar("c"))},
		{"cbrt, linear radicand, y^2", pbrVar("a").Add(pbrVar("b").Mul(x)), 3, pbrVar("c").Add(pbrVar("d").Mul(x)), 2, retConst(1)},
		{"cbrt, linear radicand, y", pbrVar("a").Add(pbrVar("b").Mul(x)), 3, pbrVar("c").Add(pbrVar("d").Mul(x)), 1, x},
		{"fourth root, linear radicand, y^3", pbrVar("a").Add(pbrVar("b").Mul(x)), 4, pbrVar("c").Add(pbrVar("d").Mul(x)), 3, retConst(1)},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			ext := retRadicalExt(tc.F, tc.n)
			basis, err := ComputeIntegralBasis(ext)
			if err != nil {
				t.Fatalf("ComputeIntegralBasis: %v", err)
			}
			denom := retOverField(t, tc.F.Mul(tc.other))
			A := pbrScaledNumerator(ext, polynomial.NewRationalFunc(tc.coeff, retConst(1)), tc.yExp, false)
			D := polynomial.CreateBaseDiffOperator("x")

			DPrime, reduced, err := computeResiduePolynomialFromNormInterpolation(A, denom, basis, D, nil)
			if err != nil {
				t.Fatalf("reduced R(z): %v", err)
			}
			if _, zPower, ok := parametricBranchFreeResidueTarget(A, denom, DPrime, ext, nil); !ok || zPower == 0 {
				t.Fatal("test is vacuous: the reduction did not fire")
			}
			full, err := residuePolynomialInterpolateCore(A, 1, DPrime, denom, basis, ext, nil)
			if err != nil {
				t.Fatalf("full-target R(z): %v", err)
			}
			if full.Degree() != reduced.Degree() {
				t.Fatalf("deg R(z): full target %d, reduced %d\nfull    = %s\nreduced = %s",
					full.Degree(), reduced.Degree(), full, reduced)
			}
			quo, rem, err := polynomial.PolyDivide(full, reduced)
			if err != nil || !rem.IsZero() || quo.Degree() != 0 || quo.IsZero() {
				t.Fatalf("R(z) changed by more than a constant: quotient %v, remainder %v (%v)\nfull    = %s\nreduced = %s",
					quo, rem, err, full, reduced)
			}
		})
	}
}

// The RUBI 1.1.3.4 rows x^m/((a+b*x^3)^(4/3)*(c+d*x^3)) with m = 1 (mod 3) have AppellF1 answers
// and no elementary one the earlier routes find; each spent minutes in the core's residue
// interpolation before the AppellF1 fallback could answer. Solo, each now takes 3-8 s, so
// the bound below is a hang bound, not a speed assertion.
var parametricCubeRootAppellRows = []string{
	"x^10/((a+b*x^3)^(4/3)*(c+d*x^3))", // the reported row
	"x/((a+b*x^3)^(4/3)*(c+d*x^3))",
	"1/(x^5*(a+b*x^3)^(4/3)*(c+d*x^3))",
}

func init() {
	for i, integrand := range parametricCubeRootAppellRows {
		integrand := integrand
		BLRegisterSubprocCase(blSubprocKey("yp96g-cbrt-appell", string(rune('a'+i))), func(t *testing.T) {
			got, err := polynomial.IntegrateStringWithParams(integrand, "x", []string{"a", "b", "c", "d"})
			if err != nil {
				t.Fatalf("∫%s dx: %v", integrand, err)
			}
			if polynomial.IsNoElementaryAnswerOutput(got) || !strings.Contains(got, "AppellF1(") {
				t.Fatalf("∫%s dx: want the certified AppellF1 antiderivative, got %s", integrand, got)
			}
		})
	}
}

func TestParametricCubeRootAppellRowsTerminate(t *testing.T) {
	for i, integrand := range parametricCubeRootAppellRows {
		key := blSubprocKey("yp96g-cbrt-appell", string(rune('a'+i)))
		t.Run(integrand, func(t *testing.T) {
			BLRunBounded(t, key, loadbudget.Scale(120*time.Second))
		})
	}
}

// Square-root rows of the same RUBI file that the target reduction, while it still applied to
// square roots, made SLOWER: against a+b*x^6 alone the PRS steps all stayed under the work cap
// and the unmetered correction R_k^4 cost ~10 s per node (x^14 0.6 s -> 2m17s, x^2 past 150 s).
// Square roots are now out of the reduction's scope and the correction is metered
// (polynomial subresultantResultantFromPRSMetered); these rows guard both. RUBI's answers are
// elementary, so this asserts an answer arrives, not its form.
var parametricSqrtBinomialSquareRows = []string{
	"x^14/((a+b*x^6)^2*sqrt(c+d*x^6))",
	"x^2/((a+b*x^6)^2*sqrt(c+d*x^6))",
	"x^13/((a+b*x^4)^2*sqrt(c+d*x^4))",
}

func init() {
	for i, integrand := range parametricSqrtBinomialSquareRows {
		integrand := integrand
		BLRegisterSubprocCase(blSubprocKey("yp96g-sqrt-binomial-square", string(rune('a'+i))), func(t *testing.T) {
			got, err := polynomial.IntegrateStringWithParams(integrand, "x", []string{"a", "b", "c", "d"})
			if err != nil {
				t.Fatalf("∫%s dx: %v", integrand, err)
			}
			if polynomial.IsNoElementaryAnswerOutput(got) || strings.TrimSpace(got) == "" {
				t.Fatalf("∫%s dx: want an antiderivative, got %q", integrand, got)
			}
		})
	}
}

func TestParametricSqrtBinomialSquareRowsTerminate(t *testing.T) {
	for i, integrand := range parametricSqrtBinomialSquareRows {
		key := blSubprocKey("yp96g-sqrt-binomial-square", string(rune('a'+i)))
		t.Run(integrand, func(t *testing.T) {
			BLRunBounded(t, key, loadbudget.Scale(120*time.Second))
		})
	}
}
