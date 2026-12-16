package algebraic

import (
	"math/big"
	"testing"
	"time"

	"ferratica/polynomial"

	"ferratica/internal/loadbudget"
)

// Plan R3.2 sub-target 2 regressions: the K-divisor order ladder over K = Q[z]/(R) and the
// soundness facts it rests on. Model: the 3x3 corpus pieces (R = 343z^6+49z^3+4, den
// q = x^2+x+2). Hand-verified pairing: K contains sqrt(-7), q splits with roots
// rho0 = (49z^3+2)/3 (NOT residue-paired) and rho1 = -(49z^3+5)/3 (paired: the gcd
// gcd_y(F(rho1,y), A(rho1,y) - z*D'(rho1)) is linear with root r = -(98z^4+7z)/3, the
// hand-derived K-rational branch point).

func kLadderCorpusSetup(t *testing.T, caseName string) (
	*AlgebraicExtension, *IntegralBasis, *AlgebraicFunction, *AlgebraicFunction,
	*polynomial.PolyOverField, *polynomial.PolyOverField, *polynomial.PolyOverField,
) {
	t.Helper()
	for _, piece := range polynomial.R1PieceCorpusEntries() {
		if piece.Case != caseName {
			continue
		}
		one := polynomial.NewRationalConst(big.NewRat(1, 1))
		mRF := polynomial.NewRationalFunc(piece.MPoly.ToPolyMV(), polynomial.NewPolyConst(big.NewRat(1, 1)))
		minPoly := polynomial.NewPolyOverFieldMonomial("y", one, piece.D).
			Add(polynomial.NewPolyOverFieldConst(mRF.Neg()))
		ext := NewAlgebraicExtension(minPoly, "x", "y")
		basis, err := ComputeIntegralBasis(ext)
		if err != nil {
			t.Fatalf("basis: %v", err)
		}
		rep := polynomial.NewPolyOverFieldMonomial("y", piece.Coeff, 1)
		f := NewAlgebraicFunction(rep, ext)
		D := polynomial.CreateBaseDiffOperator("x")
		field := polynomial.NewDifferentialField("x")
		_, h, err := HermiteReduce(f, basis, D)
		if err != nil {
			t.Fatalf("hermite: %v", err)
		}
		coords, err := getCoordinates(h, basis, polynomial.NoOpTracer{})
		if err != nil {
			t.Fatalf("coords: %v", err)
		}
		den, _, err := prepareHermiteData(coords, "x")
		if err != nil {
			t.Fatalf("den: %v", err)
		}
		dMV := polyOverFieldToPolyMV(den)
		dRat := polynomial.NewRationalFunc(dMV, polynomial.NewPolyConst(big.NewRat(1, 1)))
		A := h.Scale(dRat)
		DPrime, Rz, err := computeResiduePolynomialFromNormInterpolation(A, den, basis, polynomial.CreateBaseDiffOperator("x"), field)
		if err != nil {
			t.Fatalf("residue poly: %v", err)
		}
		return ext, basis, h, A, DPrime, den, Rz
	}
	t.Fatalf("corpus case %q not found", caseName)
	return nil, nil, nil, nil, nil, nil, nil
}

func TestSubstituteZScaleHandlesTopLevelAndCoefficientVariables(t *testing.T) {
	z := polynomial.NewPolyOverFieldVar("z")
	topLevel := z.Mul(z).Mul(polynomial.NewPolyOverFieldConst(
		polynomial.NewRationalConst(big.NewRat(3, 1)),
	)).Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(5, 1))))
	got, err := substituteZScale(topLevel, "z", 2)
	if err != nil {
		t.Fatalf("top-level scale: %v", err)
	}
	want := z.Mul(z).Mul(polynomial.NewPolyOverFieldConst(
		polynomial.NewRationalConst(big.NewRat(12, 1)),
	)).Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(5, 1))))
	if got.Sub(want).IsZero() == false {
		t.Fatalf("P(2z) = %v, want %v", got, want)
	}

	coeffPoly := polynomial.NewPolyOverFieldMonomial(
		"y",
		polynomial.NewRationalFunc(polynomial.NewPolyVar("z"), polynomial.NewPolyConst(big.NewRat(1, 1))),
		1,
	)
	got, err = substituteZScale(coeffPoly, "z", 3)
	if err != nil {
		t.Fatalf("coefficient scale: %v", err)
	}
	want = polynomial.NewPolyOverFieldMonomial(
		"y",
		polynomial.NewRationalFunc(
			polynomial.NewPolyVar("z").Mul(polynomial.NewPolyConst(big.NewRat(3, 1))),
			polynomial.NewPolyConst(big.NewRat(1, 1)),
		),
		1,
	)
	if got.Sub(want).IsZero() == false {
		t.Fatalf("v(3z) = %v, want %v", got, want)
	}
}

// TestKBranchSeriesSatisfiesCurve pins the K-coefficient Newton series: the branch series
// y(t) at x = rho1 + t must satisfy F(rho1+t, y(t)) = 0 mod R to the computed order, and
// its constant term must be the hand-derived r = -(98z^4+7z)/3.
func TestKBranchSeriesSatisfiesCurve(t *testing.T) {
	ext, _, _, A, DPrime, den, Rz := kLadderCorpusSetup(t, "independent 3x3 cube-root sum [0 2]")
	k := &kArith{P: Rz, zVar: "z"}
	kFactors, err := polynomial.FactorOverNumberField(den, Rz, "z", "x")
	if err != nil || len(kFactors) != 2 {
		t.Fatalf("q over K: %v (err=%v)", kFactors, err)
	}
	zRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("z"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	paired := 0
	for _, lin := range kFactors {
		if lin.Degree() != 1 {
			t.Fatalf("non-linear K-factor: %v", lin)
		}
		rho := k.red(lin.Const.Neg())
		Frho, _ := substitutePolyOverFieldRF(ext.MinimalPoly, "x", rho)
		Arho, _ := substitutePolyOverFieldRF(A.Rep, "x", rho)
		dpRF, _ := polynomial.PolyOverFieldToRationalFuncMultivariate(DPrime)
		dpAtRho, _ := substituteRationalWithMap(dpRF, map[string]*polynomial.RationalFunc{"x": rho})
		zdp := k.red(zRF.Mul(dpAtRho))
		zTerm := polynomial.NewPolyOverFieldConst(zdp)
		zTerm = &polynomial.PolyOverField{Var: "y", Head: zTerm.Head, Const: zTerm.Const}
		diff := Arho.Sub(zTerm)
		ga, gerr := polynomial.PolyGCDInNumberFieldFull(Frho, diff, Rz, "z", "y")
		if gerr != nil {
			t.Fatalf("pairing gcd: %v", gerr)
		}
		if ga == nil || ga.Degree() != 1 {
			continue // the unpaired root
		}
		paired++
		gaM, _ := polynomial.MakeMonicInK(ga, Rz, "z", "y")
		r := k.red(gaM.Const.Neg())
		// Hand pin: r = -(98z^4+7z)/3 up to the K-reduction representative.
		z := polynomial.NewPolyVar("z")
		wantNum := z.Mul(z).Mul(z).Mul(z).Mul(polynomial.NewPolyConst(big.NewRat(-98, 3))).
			Add(z.Mul(polynomial.NewPolyConst(big.NewRat(-7, 3))))
		want := k.red(polynomial.NewRationalFunc(wantNum, polynomial.NewPolyConst(big.NewRat(1, 1))))
		if d := k.red(r.Sub(want)); d == nil || !d.IsZero() {
			t.Fatalf("paired branch root r = %v, want -(98z^4+7z)/3", r)
		}
		const terms = 5
		series, serr := kBranchSeries(ext.MinimalPoly, "x", "y", rho, r, k, terms)
		if serr != nil {
			t.Fatalf("branch series: %v", serr)
		}
		// The series must satisfy the curve: F(rho+t, y(t)) = 0 through t^{terms-1}.
		residual, rerr := kEvalAlongBranch(ext.MinimalPoly, "x", "y", rho, series, k, terms)
		if rerr != nil {
			t.Fatalf("residual eval: %v", rerr)
		}
		for i, c := range residual {
			if !k.isZero(c) {
				t.Fatalf("curve residual nonzero at t^%d: %v", i, c)
			}
		}
	}
	if paired != 1 {
		t.Fatalf("expected exactly ONE residue-paired K-root of q, got %d", paired)
	}
}

// TestGcdBlockCandidateMismatch pins the ywmd-class protection on the real corpus: the
// naive gcd-block candidate Σ_{R(z)=0} z·log(y - z·D'(x)) — whose argument carries 3
// spurious zeros of 4 — must be detected as an exact MISMATCH by the trace verifier
// (each spurious zero binds to a unique conjugate, so no cancellation is possible).
func TestGcdBlockCandidateMismatch(t *testing.T) {
	_, basis, h, _, DPrime, _, Rz := kLadderCorpusSetup(t, "independent 3x3 cube-root sum [0 2]")
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	zRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("z"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	dpRF, _ := polynomial.PolyOverFieldToRationalFuncMultivariate(DPrime)
	v := polynomial.NewPolyOverFieldMonomial("y", one, 1).
		Add(polynomial.NewPolyOverFieldConst(zRF.Mul(dpRF).Neg()))
	term := LogTerm{CoeffPoly: Rz, AlgArgument: v}
	D := polynomial.CreateBaseDiffOperator("x")
	verified, mismatch, verr := verifyLogPartDerivative(h, []LogTerm{term}, basis, D)
	if verr != nil {
		t.Fatalf("verifier error: %v", verr)
	}
	if verified || !mismatch {
		t.Fatalf("spurious-zero gcd block was NOT rejected (verified=%v mismatch=%v)", verified, mismatch)
	}
}

// TestKLadderCorpusMeasurement pins the current mathematical state of the 3x3 pieces
// (a measurement pin, like the decision-gate counts): the order ladder over K with the
// relative rung (B = l+1) finds NO trace-trivial class for l <= 12 — the residual zero's
// x-coordinate is never Q-rational — so the construction honestly returns not-found and
// the pieces remain typed declines. A future verified find MUST flip this test (and would
// be the first decided 3x3 integral).
// Ferratica-2hdo: the previous shape ran the ladder in a goroutine raced against
// time.After, neither cancelled nor joined on expiry, and called the setup helper's t.Fatalf
// from that non-test goroutine. kResidueLogTermForFactor takes no deadline, so the bound has
// to come from process isolation.
func init() {
	BLRegisterSubprocCase("k-ladder/corpus-measurement", func(t *testing.T) {
		_, basis, h, A, DPrime, den, Rz := kLadderCorpusSetup(t, "independent 3x3 cube-root sum [0 2]")
		D := polynomial.CreateBaseDiffOperator("x")
		term, ok, _ := kResidueLogTermForFactor(Rz, A, DPrime, den, h, basis, D)
		if ok {
			t.Fatalf("MEASUREMENT CHANGED: the 3x3 K-ladder now decides (term=%v) — update this pin and the plan log", term)
		}
	})
}

func TestKLadderCorpusMeasurement(t *testing.T) {
	BLRunBounded(t, "k-ladder/corpus-measurement", loadbudget.Scale(300*time.Second))
}
