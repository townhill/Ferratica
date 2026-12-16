package algebraic

// Stage B: construct the four GPE6 principal divisors D_j = n_j·C_j directly on the ORIGINAL
// curve and measure the resulting generators.
//
// This runs the real pipeline for ∫(1-x³)^(1/3)/(1-x+x²)dx up to the certified elementary
// generators, then rebuilds each D_j as a divisor of local places on y³ = 1 − x³ over the
// common residue field K, and solves for the generator there. Nothing is emitted; the point is
// the measurement.

import (
	"math/big"
	"testing"
	"time"

	"ferratica/polynomial"
)

type gpe6Fixture struct {
	ext      *AlgebraicExtension
	basis    *IntegralBasis
	lattice  *CommonResidueLatticeCertification
	divisors *CombinationDivisorCertification
	elem     *ElementaryGeneratorCertification
	model    *genus1WeierstrassModel
	denPoly  *polynomial.PolyOverField
}

// buildGPE6Fixture reproduces the pipeline state for the motivating integrand.
func buildGPE6Fixture(t *testing.T) *gpe6Fixture {
	t.Helper()
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	ext := cubicFermatExt(t)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("ComputeIntegralBasis: %v", err)
	}
	x := polynomial.NewPolyVar("x")
	den := x.Mul(x).Sub(x).Add(one) // x² − x + 1
	f := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalFunc(one, den), 1), ext)

	D := polynomial.CreateBaseDiffOperator("x")
	field := polynomial.NewDifferentialField("x")
	_, h, err := HermiteReduce(f, basis, D)
	if err != nil {
		t.Fatalf("HermiteReduce: %v", err)
	}
	coords, _ := getCoordinates(h, basis, polynomial.NoOpTracer{})
	denPoly, _, err := prepareHermiteData(coords, "x")
	if err != nil {
		t.Fatalf("prepareHermiteData: %v", err)
	}
	dMV := polyOverFieldToPolyMV(denPoly)
	A := h.Scale(polynomial.NewRationalFunc(dMV, one))
	DPrime, Rz, err := computeResiduePolynomialFromNormInterpolation(A, denPoly, basis, D, field)
	if err != nil {
		t.Fatalf("residue polynomial: %v", err)
	}
	t.Logf("R(z) = %s", Rz)

	lattice, status, ok, err, divField := certifyResidueLatticeForField(Rz, field, 120*time.Second)
	if err != nil || !ok || lattice == nil {
		t.Fatalf("residue lattice: status=%q ok=%v err=%v", status, ok, err)
	}
	divisors, status, ok, err := CertifyCombinationDivisorsOverK(lattice, A, DPrime, denPoly, h, basis, D, divField)
	if err != nil || !ok || divisors == nil {
		t.Fatalf("combination divisors: status=%q ok=%v err=%v", status, ok, err)
	}
	elem, status, ok, err := CertifyElementaryGenerators(lattice, divisors, basis)
	if err != nil || !ok || elem == nil {
		t.Fatalf("elementary generators: status=%q ok=%v err=%v", status, ok, err)
	}
	M, okM := extensionRadicand(ext)
	if !okM {
		t.Fatal("extensionRadicand failed")
	}
	model, okM := buildGenus1WeierstrassModelForDegree(M, ext.BaseVar, ext.MinimalPoly.Degree())
	if !okM {
		t.Fatal("weierstrass model failed")
	}
	return &gpe6Fixture{ext: ext, basis: basis, lattice: lattice, divisors: divisors, elem: elem, model: model, denPoly: denPoly}
}

func TestGPE6StageB_FixtureShape(t *testing.T) {
	fx := buildGPE6Fixture(t)
	sys := fx.divisors.System
	crf := fx.lattice.Field
	t.Logf("dim K = %d, residues = %d, rank = %d", crf.SF.Dim, len(crf.Roots), sys.Rank)
	t.Logf("finite orbit places = %d, infinity places = %d", len(sys.Places), len(sys.InfinityPlaces))
	t.Logf("generators = %d", len(fx.elem.Generators))
	for j, g := range fx.elem.Generators {
		t.Logf("  j=%d order=%v scale=%v millerFactors=%d",
			j, g.Order, g.Scale, len(compactECFactorsK(g.Gen.Factors)))
	}
	if crf.SF.Dim != 6 {
		t.Errorf("dim K = %d, want 6", crf.SF.Dim)
	}
	if len(fx.elem.Generators) != 4 {
		t.Errorf("generators = %d, want 4", len(fx.elem.Generators))
	}
	if len(sys.InfinityPlaces) != 3 {
		t.Errorf("infinity places = %d, want 3", len(sys.InfinityPlaces))
	}
}

// gpe6LocalPlaces builds the local places on the ORIGINAL curve: one per finite residue and one
// per infinite place, all over K.
func gpe6LocalPlaces(t *testing.T, fx *gpe6Fixture, terms int) (finite []*branchOverK, infinite []*branchOverK) {
	t.Helper()
	crf := fx.lattice.Field
	sys := fx.divisors.System
	sf := crf.SF
	K := splitFieldAdapter{sf: sf}

	// Finite: residuePlacePointOverK's own (ρ_k, r_k) in K, before any Weierstrass mapping.
	for k, root := range crf.Roots {
		var pd *OrbitPlaceData
		for i := range sys.Places {
			if sys.Places[i].OrbitIndex == root.OrbitIndex {
				pd = &sys.Places[i]
			}
		}
		if pd == nil || !pd.Built {
			t.Fatalf("residue %d: no orbit place", k)
		}
		rhoK, ok1 := sf.EvalUnivariateRationalFuncAtRoot(pd.Rho, root.Coords)
		rK, ok2 := sf.EvalUnivariateRationalFuncAtRoot(pd.R, root.Coords)
		if !ok1 || !ok2 {
			t.Fatalf("residue %d: could not evaluate the place in K", k)
		}
		br, ok := liftFiniteBranchOverK(fx.ext, K, rhoK, rK, terms)
		if !ok {
			t.Fatalf("residue %d: finite branch lift declined", k)
		}
		br.Label = "fin" + itoaLocal(k)
		finite = append(finite, br)
	}

	brs, ok := liftInfiniteBranchesOverK(fx.ext, sf, terms)
	if !ok {
		t.Fatal("infinite branches over K declined")
	}
	// Match each lifted branch to its InfinityPlaceData. On y³ = a₃x³+… with a₃ = s³ the model
	// records X = 4C·μ where y = s·μ·x + O(1); the branch has Y(0) = lim y/x = s·μ.
	fourC := new(big.Rat).Mul(big.NewRat(4, 1), fx.model.cC)
	fourCInv := new(big.Rat).Inv(fourC)
	sVal := big.NewRat(-1, 1) // a₃ = −1 for M = 1 − x³
	ordered := make([]*branchOverK, len(sys.InfinityPlaces))
	for i, ip := range sys.InfinityPlaces {
		mu := kVecScale(fourCInv, ip.Point.X)
		want := kVecScale(sVal, mu)
		for _, b := range brs {
			if K.IsZero(K.Sub(b.Y[0], want)) {
				ordered[i] = b
				break
			}
		}
		if ordered[i] == nil {
			t.Fatalf("infinity place %d: no lifted branch matches Y(0) = s·μ", i)
		}
		ordered[i].Label = "inf" + itoaLocal(i)
	}
	return finite, ordered
}

func itoaLocal(n int) string {
	if n == 0 {
		return "0"
	}
	var b []byte
	for n > 0 {
		b = append([]byte{byte('0' + n%10)}, b...)
		n /= 10
	}
	return string(b)
}

func TestGPE6StageB_ConstructFourDivisors(t *testing.T) {
	fx := buildGPE6Fixture(t)
	sys := fx.divisors.System
	K := splitFieldAdapter{sf: fx.lattice.Field.SF}
	const terms = 40

	finite, infinite := gpe6LocalPlaces(t, fx, terms)
	t.Logf("built %d finite and %d infinite local places over K (dim %d)",
		len(finite), len(infinite), K.Dim())
	t.Logf("ramification: all 9 places lifted (an invertible F_y is required), so all unramified")
	totalChars := 0

	for j, gen := range fx.elem.Generators {
		cd := sys.Combinations[gen.Direction]
		n := gen.Order

		// EVERY place carries a condition, including the multiplicity-zero ones: the candidate
		// span is allowed poles along the whole ℚ-prime under the residue places, so a place
		// with coefficient 0 must still be told "no pole here". Omitting them leaves those
		// poles unconstrained, which shows up as a nullity that grows with maxDegX.
		var D []gpe6DivisorTerm
		maxPole := 0
		for k := range finite {
			m := 0
			if k < len(cd.Coeffs) {
				v := new(big.Int).Mul(n, cd.Coeffs[k])
				if !v.IsInt64() {
					t.Fatalf("j=%d: finite coefficient too large", j)
				}
				m = int(v.Int64())
			}
			if -m > maxPole {
				maxPole = -m
			}
			D = append(D, gpe6DivisorTerm{Branch: finite[k], Mult: m})
		}
		for i := range infinite {
			m := 0
			if i < len(cd.InfinityCoeffs) {
				v := new(big.Int).Mul(n, cd.InfinityCoeffs[i])
				if !v.IsInt64() {
					t.Fatalf("j=%d: infinity coefficient too large", j)
				}
				m = int(v.Int64())
			}
			D = append(D, gpe6DivisorTerm{Branch: infinite[i], Mult: m})
		}
		// Allowed finite poles: the residue places all lie over the same ℚ-prime (the pole
		// denominator), so raising it to the worst pole order admits exactly the needed poles
		// at every conjugate, and the per-place conditions above cut the span back down.
		allowedDen := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
		for i := 0; i < maxPole; i++ {
			allowedDen = allowedDen.Mul(fx.denPoly)
		}

		deg := 0
		for _, term := range D {
			deg += term.Mult * term.Branch.residueDegree()
		}
		if deg != 0 {
			t.Errorf("j=%d: weighted deg(D) = %d, want 0", j, deg)
			continue
		}

		// Part 13: ramification. Every branch above lifted successfully, which requires an
		// invertible F_y at the point — i.e. the place is unramified. A ramified place would
		// have been declined by liftFiniteBranchOverK / liftInfiniteBranchesOverK.
		solved := false
		for _, maxDegX := range []int{2, 4, 6, 8, 10} {
			r := gpe6GeneratorReport{J: j, Order: int(n.Int64())}
			tStart := time.Now()
			cols, vec, ok := directGeneratorOverK(fx.ext, fx.basis, K, D, allowedDen, maxDegX, terms, &r)
			tSolve := time.Since(tStart)
			if !ok || vec == nil {
				t.Logf("j=%d maxDegX=%d: %s (declined)", j, maxDegX, r)
				continue
			}

			tRec := time.Now()
			raw, ok := reconstructKFunc(K, fx.ext, fx.basis, cols, vec, allowedDen)
			if !ok {
				t.Fatalf("j=%d: reconstruction failed", j)
			}
			recTime := time.Since(tRec)
			rawRender := renderKFunc(raw, fx.lattice.Field.SF)

			tNorm := time.Now()
			norm, ok := normalizeByKStar(raw)
			if !ok {
				t.Fatalf("j=%d: normalization failed", j)
			}
			normTime := time.Since(tNorm)

			// EXACT certificate at all nine places.
			tCert := time.Now()
			weighted := 0
			allOK := true
			t.Logf("j=%d certificate:", j)
			t.Logf("  %-8s %-9s %-8s %s", "place", "expected", "actual", "degree")
			for _, term := range D {
				v, ok := term.Branch.valuationKFunc(norm, terms)
				if !ok {
					t.Errorf("  %-8s valuation FAILED", term.Branch.describe())
					allOK = false
					continue
				}
				mark := ""
				if v != term.Mult {
					mark = "  <-- MISMATCH"
					allOK = false
				}
				t.Logf("  %-8s %-9d %-8d %d%s", term.Branch.describe(), term.Mult, v,
					term.Branch.residueDegree(), mark)
				weighted += v * term.Branch.residueDegree()
			}
			certTime := time.Since(tCert)
			if weighted != 0 {
				t.Errorf("j=%d: Σ deg(P)·v_P(f) = %d, want 0", j, weighted)
				allOK = false
			}
			if !allOK {
				t.Errorf("j=%d: divisor certificate FAILED", j)
			}

			tRender := time.Now()
			normRender := renderKFunc(norm, fx.lattice.Field.SF)
			renderTime := time.Since(tRender)
			prof := profileKFunc(norm, fx.lattice.Field.SF)

			t.Logf("j=%d MEASURED n=%d degD+=%d degD-=%d matrix=%dx%d nullity=%d maxDegX=%d",
				j, r.Order, r.DegPlus, r.DegMinus, r.Conditions, r.Candidates, r.Nullity, maxDegX)
			t.Logf("  degx per y-power = %v   nonzero terms = %v   den deg = %d",
				prof.DegX, prof.Terms, prof.DenDeg)
			t.Logf("  K complexity: nonRationalCoeffs=%d maxKSupport=%d totalRatCoords=%d",
				prof.NonRationalK, prof.MaxKSupport, prof.TotalRatCoord)
			t.Logf("  chars raw=%d normalized=%d", len(rawRender), len(normRender))
			t.Logf("  times: solve=%s reconstruct=%s normalize=%s certify=%s render=%s",
				tSolve, recTime, normTime, certTime, renderTime)
			if len(normRender) <= 4000 {
				t.Logf("  f_%d = %s", j, normRender)
			} else {
				t.Logf("  f_%d (first 800 chars) = %s...", j, normRender[:800])
			}
			totalChars += len(normRender)
			solved = true
			break
		}
		if !solved {
			t.Errorf("j=%d: no direct generator found", j)
		}
	}
	t.Logf("=== TOTAL normalized chars across f_0..f_3: %d ===", totalChars)
	t.Logf("=== baselines: default 20,153 chars | Weierstrass-reduced 252,834 chars ===")
}