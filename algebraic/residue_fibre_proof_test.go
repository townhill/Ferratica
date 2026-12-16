package algebraic

import (
	"errors"
	"math/big"
	"strings"
	"testing"
	"time"

	"ferratica/polynomial"
)

// Tests for residue_fibre_proof.go (argument (1) at every would-be decline of a pure integrand) and
// for the labeled Kummer witness of residue_orbit_relation_module.go.

// TestKummerLabeledIndependence pins the labeled witness: it separates more fibres than F_p*/F_p*^n
// has classes, and it never separates a Q(ε)-dependent pair.
func TestKummerLabeledIndependence(t *testing.T) {
	mulAll := func(polys ...[]*big.Int) []*big.Int {
		out := bigInts(1)
		for _, p := range polys {
			out = intPolyMul(out, p)
		}
		return out
	}
	lin := func(a int64) []*big.Int { return bigInts(-a, 1) } // w − a
	type tc struct {
		name string
		S    []*big.Int
		n    int
		want bool
	}
	for _, c := range []tc{
		// Four rational fibres on y³ = x² + 1 (residues y(x₀) at x₀ = 2, 3, 4, 5): no ratio of 5, 10, 17,
		// 26 is a cube, so every pair separates; L = Q.
		{"four rational fibres, n=3", mulAll(lin(5), lin(10), lin(17), lin(26)), 3, true},
		// Two conjugate fibres (w² + w + 2, disc −7) next to two rational ones: L = Q(√−7).
		{"quadratic orbit plus two rational fibres, n=3", mulAll(bigInts(2, 1, 1), lin(5), lin(10)), 3, true},
		// Three square classes 6, 62, 123 for n = 2: more fibres than the two classes of F_p*/F_p*².
		{"three fibres, n=2", mulAll(lin(6), lin(62), lin(123)), 2, true},
		// DEPENDENT: 40 = 2³·5, so β₂ = 2β₁; the other two fibres are independent of everything.
		{"a_2 = 8·a_1 among four fibres, n=3", mulAll(lin(5), lin(40), lin(10), lin(17)), 3, false},
		// DEPENDENT through an irrational orbit: the roots ±√(3/2) of 2w² − 3 have ratio −1 = (−1)³.
		{"conjugate pair with ratio −1, n=3", mulAll(bigInts(-3, 0, 2), lin(5), lin(10)), 3, false},
		// DEPENDENT for n = 2: √8 = 2√2.
		{"a_2 = 4·a_1, n=2", mulAll(lin(2), lin(8), lin(3)), 2, false},
		// One S₃ orbit (L of degree 6). w³ − 2: the ratios ω^j of its roots are not cubes in Q(ω, ∛2)
		// (a cube root of ω is ζ₉), separated at primes p ≡ 4, 7 mod 9.
		{"w^3 - 2, n=3", bigInts(-2, 0, 0, 1), 3, true},
		// DEPENDENT S₃ orbit: a_k = 2·b_k³ for the roots b_k of b³ − b − 1, so every ratio is the cube of
		// b_k/b_l ∈ L. S = (w − 2)³ − 4(w − 2) − 8 = w³ − 6w² + 8w − 8.
		{"a_k = 2·b_k^3 over an S_3 cubic, n=3", bigInts(-8, 8, -6, 1), 3, false},
	} {
		t.Run(c.name, func(t *testing.T) {
			w, ok := kummerLabeledIndependence(c.S, c.n)
			if ok != c.want {
				t.Fatalf("ok=%v, want %v (witness %+v)", ok, c.want, w)
			}
			if !ok {
				return
			}
			if len(w.Primes) == 0 || w.FieldDegree < 1 {
				t.Fatalf("empty witness %+v", w)
			}
			for _, p := range w.Primes {
				if (p-1)%int64(c.n) != 0 {
					t.Fatalf("witness prime %d is not ≡ 1 mod %d", p, c.n)
				}
			}
			t.Logf("primes %v, field degree %d", w.Primes, w.FieldDegree)
		})
	}
}

// TestKummerLabeledIndependence_SinglePrimeCases: the labeled witness agrees with the single-prime
// one where both apply.
func TestKummerLabeledIndependence_SinglePrimeCases(t *testing.T) {
	if _, ok := kummerLabeledIndependence(bigInts(2, -49, 343), 3); !ok {
		t.Fatalf("343w²−49w+2 (the reference row): the labeled witness should separate its two fibres")
	}
	if _, ok := kummerLabeledIndependence(bigInts(8, -9, 1), 3); ok {
		t.Fatalf("(w−1)(w−8) is Q(ω)-dependent and must not separate")
	}
}

// TestSplitsIntoDistinctLinearModP pins the w^p ≡ w test.
func TestSplitsIntoDistinctLinearModP(t *testing.T) {
	// (w−1)(w−2)(w−3) = w³ − 6w² + 11w − 6 ≡ w³ + w² + 4w + 1 mod 7 splits; w² + 1 mod 7 does not
	// (−1 is a non-residue); (w−1)² = w² − 2w + 1 is not squarefree.
	if !splitsIntoDistinctLinearModP([]int64{1, 4, 1, 1}, 7) {
		t.Fatalf("(w-1)(w-2)(w-3) mod 7 should split")
	}
	if splitsIntoDistinctLinearModP([]int64{1, 0, 1}, 7) {
		t.Fatalf("w^2+1 mod 7 should not split")
	}
	if splitsIntoDistinctLinearModP([]int64{1, 5, 1}, 7) {
		t.Fatalf("(w-1)^2 mod 7 is not squarefree")
	}
}

// TestFibreClassNonTorsionAcrossPrimes: on y³ = x² + 1 (direct model Y² = X³ − 1), the place
// (x, y) = (3, z), z³ = 10, is a single fibre: its conjugates are T^j of one class, so the conjugate
// certificate can never fire (all conjugate reductions have one order), while the cross-prime one
// does. The torsion controls never certify: (0, ω) is the 2-torsion point (ω, 0) of E, and (0, 1)
// its rational member (1, 0).
func TestFibreClassNonTorsionAcrossPrimes(t *testing.T) {
	ext, _ := binomialCurve(t, 3, 1, 0, 1)
	model, ok := placeReductionModel(ext)
	if !ok || model.kind != g1ModelDirect {
		t.Fatalf("expected the direct model for y³ = x² + 1")
	}
	zRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("z"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	cst := func(v int64) *polynomial.RationalFunc { return polynomial.NewRationalConst(big.NewRat(v, 1)) }

	P := zPoly(-10, 0, 0, 1)
	if cert, fired := certifyResidueClassNonTorsionDeg2(P, model, cst(3), zRF); fired {
		t.Fatalf("the conjugate certificate fired on a single fibre (T^j-conjugates share one order): %s", cert.Description)
	}
	cert, fired := certifyFibreClassNonTorsionAcrossPrimes(P, model, cst(3), zRF)
	if !fired {
		t.Fatalf("the cross-prime certificate should show (3, 10^(1/3)) non-torsion")
	}
	if cert.PrimeB == 0 || cert.PrimeB == cert.Prime || !twoPrimeOrdersForceNonTorsion(cert.OrderA, cert.Prime, cert.OrderB, cert.PrimeB) {
		t.Fatalf("inconsistent cross-prime certificate %+v", cert)
	}
	t.Logf("%s", cert.Description)

	// Torsion controls.
	if c, f := certifyFibreClassNonTorsionAcrossPrimes(zPoly(1, 1, 1), model, cst(0), zRF); f {
		t.Fatalf("the 2-torsion point (ω, 0) was certified non-torsion: %s", c.Description)
	}
	if c, f := certifyFibreClassNonTorsionAcrossPrimes(zPoly(-1, 1), model, cst(0), cst(1)); f {
		t.Fatalf("the rational 2-torsion point (1, 0) was certified non-torsion: %s", c.Description)
	}
}

// pureOverPoles is y^e·Σ_i c_i/(x − x_i) on y^n = M.
func pureOverPoles(t *testing.T, n, e int, M []int64, poles []int64, weights []int64) (*AlgebraicFunction, *IntegralBasis) {
	t.Helper()
	ext, basis := binomialCurve(t, n, M...)
	x := polynomial.NewPolyVar("x")
	G := polynomial.NewRationalConst(big.NewRat(0, 1))
	for i, x0 := range poles {
		term := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(weights[i], 1)),
			x.Add(polynomial.NewPolyConst(big.NewRat(-x0, 1))))
		G = G.Add(term)
	}
	return NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", G, e), ext), basis
}

// integrateFibreRow runs IntegrateWithField on a pure row.
func integrateFibreRow(t *testing.T, f *AlgebraicFunction, basis *IntegralBasis) (*IntegrationResult, error) {
	t.Helper()
	return IntegrateWithField(f, basis, polynomial.CreateBaseDiffOperator("x"), polynomial.NewDifferentialField("x"))
}

func assertFibreProof(t *testing.T, res *IntegrationResult, err error, fibres int, labeled bool) {
	t.Helper()
	if err != nil {
		t.Fatalf("declined: %v", err)
	}
	if res == nil || res.IsElementary || res.Certificate == nil || !res.Certificate.provesNonElementary() {
		t.Fatalf("not proved non-elementary: %+v", res)
	}
	nc := res.Certificate.ResidueOrbitNonTorsion
	if nc == nil || nc.Proof != ResidueOrbitProofCyclicAutomorphism || nc.Relation == nil {
		t.Fatalf("not proved by the cyclic automorphism: %+v", res.Certificate)
	}
	w := nc.Relation
	if w.Fibers != fibres {
		t.Fatalf("fibres=%d, want %d (%s)", w.Fibers, fibres, w.Description)
	}
	if labeled != (len(w.KummerPrimes) > 0) {
		t.Fatalf("labeled witness=%v, want %v (%s)", len(w.KummerPrimes) > 0, labeled, w.Description)
	}
	for _, p := range append([]int64{w.KummerPrime}, w.KummerPrimes...) {
		if p != 0 && (p-1)%int64(w.RadicalDegree) != 0 {
			t.Fatalf("Kummer prime %d is not ≡ 1 mod %d", p, w.RadicalDegree)
		}
	}
	t.Logf("proved: %s", res.Certificate.Reason)
}

func assertNotProved(t *testing.T, res *IntegrationResult, err error) {
	t.Helper()
	if err != nil {
		var ne *NonElementaryLogPartError
		if errors.As(err, &ne) && ne.carriesProof() {
			t.Fatalf("a dependent control was proved: %v", err)
		}
		t.Logf("declined: %v", err)
		return
	}
	if res != nil && !res.IsElementary && res.Certificate != nil && res.Certificate.provesNonElementary() {
		t.Fatalf("a dependent control was PROVED non-elementary: %s", res.Certificate.Reason)
	}
	if res != nil && res.Certificate != nil && res.Certificate.ResidueOrbitNonTorsion != nil {
		t.Fatalf("a dependent control carries a relation-module proof: %s", res.Certificate.Reason)
	}
	t.Logf("not proved (elementary=%v)", res != nil && res.IsElementary)
}

// TestPureFibreProof_MultiOrbitRows: pure integrands whose R(z) has several orbits, so neither
// isolated-orbit gate opens. Each was a decline before (a failed exact verification of the assembled
// per-orbit candidate); a certified non-torsion fibre class now decides it.
func TestPureFibreProof_MultiOrbitRows(t *testing.T) {
	t.Run("y/(x-2) on y^3=x^2+1: one fibre, cross-prime class", func(t *testing.T) {
		// R(z) = z³ − 5 is a single fibre: its conjugate place classes are T^j of one class, so only the
		// cross-prime certificate can certify it. It used to decline before any certificate (follow-up 4
		// of docs/reviews/2026-10-19-isolated-orbit-relation-module.md). IntegrateExpr ships the
		// AppellF1 antiderivative first and is unchanged.
		f, basis := pureOverPoles(t, 3, 1, []int64{1, 0, 1}, []int64{2}, []int64{1})
		res, err := integrateFibreRow(t, f, basis)
		assertFibreProof(t, res, err, 1, false)
		if nc := res.Certificate.ResidueOrbitNonTorsion; nc.PrimeB == 0 {
			t.Fatalf("expected the cross-prime certificate, got %+v", nc)
		}
	})
	t.Run("y/((x-2)(x-3)) on y^3=x^2+1: two fibres, one prime", func(t *testing.T) {
		f, basis := pureOverPoles(t, 3, 1, []int64{1, 0, 1}, []int64{2, 3}, []int64{-1, 1})
		res, err := integrateFibreRow(t, f, basis)
		assertFibreProof(t, res, err, 2, false)
	})
	t.Run("four rational fibres on y^3=x^2+1: m > n, labeled", func(t *testing.T) {
		f, basis := pureOverPoles(t, 3, 1, []int64{1, 0, 1}, []int64{2, 3, 4, 5}, []int64{1, 1, 1, 1})
		res, err := integrateFibreRow(t, f, basis)
		assertFibreProof(t, res, err, 4, true)
	})
	t.Run("three fibres on y^2=x^3-2: m > n = 2, labeled", func(t *testing.T) {
		f, basis := pureOverPoles(t, 2, 1, []int64{-2, 0, 0, 1}, []int64{2, 4, 5}, []int64{1, 1, 1})
		res, err := integrateFibreRow(t, f, basis)
		assertFibreProof(t, res, err, 3, true)
	})
}

// TestPureFibreProof_DependentControls: Q(ε)-dependent fibre residues. The cyclic argument does not
// apply, so these must never be proved by it.
func TestPureFibreProof_DependentControls(t *testing.T) {
	t.Run("a_2 = 8·a_1: y(1/(x-2) + 2/(x+2)) on y^3=x^2+1", func(t *testing.T) {
		// Residues y(±2)·{1, 2} with y(±2)³ = 5: a = 5 and 40 = 2³·5, so β₂ = 2β₁.
		f, basis := pureOverPoles(t, 3, 1, []int64{1, 0, 1}, []int64{2, -2}, []int64{1, 2})
		res, err := integrateFibreRow(t, f, basis)
		assertNotProved(t, res, err)
	})
	t.Run("a_2 = 8·a_1 among four fibres (m > n)", func(t *testing.T) {
		f, basis := pureOverPoles(t, 3, 1, []int64{1, 0, 1}, []int64{2, -2, 3, 4}, []int64{1, 2, 1, 1})
		res, err := integrateFibreRow(t, f, basis)
		assertNotProved(t, res, err)
	})
	t.Run("n=2, a_2 = 4·a_1: y(1/x + 2/(x-1)) on y^2=x^3-x+3", func(t *testing.T) {
		// y² = 3 over both x = 0 and x = 1, so the fibres are ±√3 and ±2√3: β₂ = 2β₁. This reaches the
		// degree-2 completion's undecided result, the n = 2 hook.
		f, basis := pureOverPoles(t, 2, 1, []int64{3, -1, 0, 1}, []int64{0, 1}, []int64{1, 2})
		res, err := integrateFibreRow(t, f, basis)
		assertNotProved(t, res, err)
	})
	t.Run("y/((x^2+x+2)(x^2+3)): the fibres over x²+3 have ratio −1", func(t *testing.T) {
		ext, basis := binomialCurve(t, 3, 1, 0, 1)
		x := polynomial.NewPolyVar("x")
		c := func(v int64) *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(v, 1)) }
		den := x.Mul(x).Add(x).Add(c(2)).Mul(x.Mul(x).Add(c(3)))
		f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalFunc(c(1), den), 1), ext)
		// The cyclic-automorphism argument still cannot apply to this row (β and −β over x² + 3),
		// but the row is no longer undecided: the residue lattice of the common field proves it
		// (Ferratica-qf8ih). The proof must be that one and never the relation module.
		res, err := integrateFibreRow(t, f, basis)
		if err != nil {
			t.Fatalf("declined: %v", err)
		}
		if res == nil || res.IsElementary || res.Certificate == nil || !res.Certificate.provesNonElementary() {
			t.Fatalf("not proved non-elementary: %+v", res)
		}
		if res.Certificate.ResidueOrbitNonTorsion != nil || !strings.Contains(res.Certificate.Reason, "residue-lattice combination divisor") {
			t.Fatalf("proved by the wrong argument: %s", res.Certificate.Reason)
		}
	})
}

// TestPureFibreProof_RowsCrossIntegrateExpr: the rows this change decides are published
// proved_non_elementary through the polynomial bridge. Before it each was status=unsupported (a
// failed exact verification of the assembled per-orbit log part) or, on y² = M, an unproved
// partial residual.
func TestPureFibreProof_RowsCrossIntegrateExpr(t *testing.T) {
	for _, expr := range []string{
		"(x^2+1)^(1/3)/((x-2)*(x-3))",             // two rational fibres, one Kummer prime
		"(x^2+1)^(1/3)/((x-2)*(x-3)*(x-4)*(x-5))", // four fibres > n: labeled, L = Q
		"(x^2+1)^(1/3)/((x^2+x+2)*(x-2)*(x-3))",   // four fibres, two of them conjugate: L = Q(√−7)
		"(x^3-2)^(1/2)/((x-2)*(x-4)*(x-5))",       // y² = cubic, three fibres > n = 2
		// One rational fibre over x = 0 and three conjugate ones over the S₃ cubic x³ − x² − x − 3:
		// separated at p = 157 under the six embeddings of L (degree 6); the degree-9 orbit's class is
		// non-torsion (orders 8 and 6 at p = 23). It was the "plain decline" pin of
		// TestResidueDivisorProof_PlainDeclineStaysUndecidedThroughIntegrateExpr.
		"(x^2+2*x+1)*(x^2+3)^(1/3)/(x^4-x^3-x^2-3*x)",
	} {
		t.Run(expr, func(t *testing.T) {
			assertRelationModuleRowProved(t, expr)
		})
	}
}

// TestPureFibreProof_DependentRowsCrossIntegrateExpr: the Q(ε)-dependent controls stay unproved
// through the bridge.
func TestPureFibreProof_DependentRowsCrossIntegrateExpr(t *testing.T) {
	for _, expr := range []string{
		"(x^2+1)^(1/3)*(3*x-2)/((x-2)*(x+2))", // y(1/(x−2) + 2/(x+2)): a₂ = 8·a₁
		"(x^3-x+3)^(1/2)*(3*x-1)/(x*(x-1))",   // y(1/x + 2/(x−1)) on y² = x³ − x + 3: β₂ = 2β₁
	} {
		t.Run(expr, func(t *testing.T) {
			out := integrateExprBounded(t, expr, 300*time.Second)
			if out.Semantics == polynomial.IntegrationSemanticProvedNonElementary {
				t.Fatalf("%s: a Q(ε)-dependent row was published proved_non_elementary: %+v", expr, out.ExactResult)
			}
			if out.ExactResult != nil && strings.Contains(out.ExactResult.NonElementaryReason, string(ResidueOrbitProofCyclicAutomorphism)) {
				t.Fatalf("%s: the relation-module reason reached a dependent row: %s", expr, out.ExactResult.NonElementaryReason)
			}
			t.Logf("%s: status=%s semantics=%s", expr, out.Status, out.Semantics)
		})
	}
}
