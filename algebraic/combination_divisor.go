package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// Phase D of implementation_plan_mixed_piece_residue_lattice_certificate.md: construct each
// combination divisor
//
//	C_j = Σ_k m_kj · D_k,   D_k = δ(z_k)
//
// as an additive divisor with exact labels, from the residue ℚ-lattice (Phase C) and the curve's
// residue-place data. In the genus-1 model every residue z_k sits at a place P_k = (ρ(z_k), r(z_k))
// on the elliptic curve y² = M(x); its degree-zero residue divisor is D_k = P_k − O, so every
// C_j has degree zero automatically. No finite-field reduction happens here — Phase D stops once
// the exact C_j exist with verified on-curve, conjugate-count, and degree-zero invariants
// (soundness rule: "no finite-field reduction until the exact C_j exists").

// OrbitPlaceData is the residue-place datum of one orbit factor: the place functions ρ(z), r(z)
// over K = ℚ[z]/(Factor), with an exact on-curve verification.
type OrbitPlaceData struct {
	OrbitIndex int
	Factor     *polynomial.PolyOverField
	Rho        *polynomial.RationalFunc // x-coordinate of the residue place, in K = ℚ[z]/(Factor)
	R          *polynomial.RationalFunc // y-branch of the residue place, in K
	Built      bool                     // a single residue place was constructed for this orbit
	OnCurve    bool                     // r² ≡ M(ρ) exactly in K (verified)

	// Descent is set when the orbit lived over an algebraic constant field and its residue
	// field had to be presented with a single generator to be usable. Rho and R are then
	// expressed in that DESCENDED field — polynomials in the descent's residue variable, with
	// the constant already eliminated — not in ℚ[z]/(Factor). Consumers doing further
	// arithmetic with Rho/R must use Descent.Descended as the modulus, and must keep the same
	// embedding: Descent.ConstImage records which image of the constant is in force.
	Descent *ResidueFieldDescent
}

// InfinityPlaceData is one place above x=∞, represented in the common residue
// field and on the selected elliptic model. Cubic superelliptic presentations
// have several such places; Trager Ch.6 requires them in the completed
// degree-zero residue divisor before principality is tested.
type InfinityPlaceData struct {
	Residue    []*big.Rat // residue of f dx at the place, in the common-field basis
	BasisCoord []*big.Rat // residue = Σ_j BasisCoord[j] b_j
	Point      ecPointK   // image of the place on the exact Weierstrass model
	OnCurve    bool
}

// CombinationDivisor is one C_j: the integer coefficient of each residue's divisor D_k in basis
// direction j (already scaled by Scale to clear denominators), with cross-orbit labeling.
type CombinationDivisor struct {
	Direction      int        // basis direction j
	Scale          *big.Int   // denominator-clearing scale for direction j (from Phase C)
	Coeffs         []*big.Int // Coeffs[k] = m_kj · Scale (length = #residues)
	InfinityCoeffs []*big.Int // completed-support coefficients at InfinityPlaces
	OrbitsInvolved []int      // distinct orbit indices with a nonzero coefficient
	CrossOrbit     bool       // true iff residues from more than one orbit appear
}

// CombinationDivisorSystem is the Phase D output: the per-orbit places and the C_j combinations,
// with the verified invariants.
type CombinationDivisorSystem struct {
	Rank                int
	ResidueBasis        [][]*big.Rat // exact Q-basis values for all finite and infinity residues
	FiniteResidueCoords [][]*big.Rat // finite residue coordinates in ResidueBasis
	Places              []OrbitPlaceData
	InfinityPlaces      []InfinityPlaceData
	Combinations        []CombinationDivisor
	DegreeZero          bool // every C_j has total degree zero (D_k = P_k − O)
	ConjugateCountsOK   bool // each orbit contributes exactly deg(Factor) residues
	AllPlacesOnCurve    bool // every constructed place satisfies the curve equation exactly

	// InfinitySupportCompleted records that completeCubicInfinitySupport ran on the integrand and
	// succeeded, so InfinityPlaces lists EVERY place over x = ∞ with a nonzero residue. Without the
	// integrand (f == nil) the completion is skipped and an empty InfinityPlaces says nothing.
	InfinitySupportCompleted bool

	// ResiduePlacesInL is set only over a coefficient field K (crf.Emb != nil), and only when every
	// residue's place passed the exact checks of verifyResiduePlacesInL: entry k is the place of
	// crf.Roots[k] as a point over the common residue field under crf.Emb. Phase E reduces these
	// points, not Places[i].Rho/R, whenever they are present. nil claims nothing.
	ResiduePlacesInL []ResiduePlaceInL
}

// BuildCombinationDivisors constructs the Phase D combination divisors from the common residue
// field (Phase B/B′), the residue ℚ-lattice (Phase C), and the integrand/curve context. It builds
// each orbit's residue place, verifies it lies on the curve, then assembles each C_j with exact
// integer labels. Returns ok=false on a structural problem (e.g. no genus-1 curve model).
func BuildCombinationDivisors(
	crf *CommonResidueField,
	lat *ResidueLattice,
	A *AlgebraicFunction,
	DPrime, den *polynomial.PolyOverField,
	f *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
) (*CombinationDivisorSystem, bool, error) {
	return BuildCombinationDivisorsOverK(crf, lat, A, DPrime, den, f, basis, D, nil)
}

// BuildCombinationDivisorsOverK is BuildCombinationDivisors with the represented coefficient
// field threaded through, so that residue place-finding factors the pole denominator over K
// rather than over Q. Passing nil reproduces the historic Q-only behaviour exactly.
//
// The embedding recorded on crf (crf.Emb) is the authority for how K sits inside the residue
// field; place-finding must not re-derive it, or residues and places can end up under conjugate
// embeddings and describe different integrands.
func BuildCombinationDivisorsOverK(
	crf *CommonResidueField,
	lat *ResidueLattice,
	A *AlgebraicFunction,
	DPrime, den *polynomial.PolyOverField,
	f *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (*CombinationDivisorSystem, bool, error) {
	if crf == nil || lat == nil || basis == nil {
		return nil, false, fmt.Errorf("BuildCombinationDivisors: nil input")
	}
	M, okM := extensionRadicand(basis.Extension)
	if !okM || M == nil {
		return nil, false, nil // not a y^D = M(x) curve in scope
	}
	curveDeg := basis.Extension.MinimalPoly.Degree() // curve y^curveDeg = M(x)
	xVar := basis.Extension.BaseVar
	mRF := polynomial.NewRationalFunc(M, polynomial.NewPolyConst(big.NewRat(1, 1)))

	sys := &CombinationDivisorSystem{
		Rank:                lat.Rank,
		ResidueBasis:        make([][]*big.Rat, lat.Rank),
		FiniteResidueCoords: make([][]*big.Rat, len(crf.Roots)),
		Places:              make([]OrbitPlaceData, len(crf.Factors)),
		DegreeZero:          true, // D_k = P_k − O ⇒ every integer combination has degree 0
		ConjugateCountsOK:   true,
		AllPlacesOnCurve:    true,
	}
	for j, rootIndex := range lat.BasisResidue {
		if rootIndex < 0 || rootIndex >= len(crf.Roots) {
			return nil, false, fmt.Errorf("BuildCombinationDivisors: invalid basis residue %d", rootIndex)
		}
		sys.ResidueBasis[j] = cloneRatVector(crf.Roots[rootIndex].Coords)
	}
	for k := range lat.Coords {
		sys.FiniteResidueCoords[k] = cloneRatVector(lat.Coords[k])
	}

	// Residue count per orbit must equal the orbit's degree (its conjugate count).
	orbitResidueCount := make([]int, len(crf.Factors))
	for _, root := range crf.Roots {
		orbitResidueCount[root.OrbitIndex]++
	}

	for i, factor := range crf.Factors {
		pd := OrbitPlaceData{OrbitIndex: i, Factor: factor}
		if orbitResidueCount[i] != factor.Degree() {
			sys.ConjugateCountsOK = false
		}
		if factor.Degree() >= 1 && factor.Var != "" {
			kc := &kArith{P: factor, zVar: factor.Var, constField: field}
			places, okP := kResiduePlaces(factor, A, DPrime, den, basis, kc)
			// An orbit whose coefficients lie in K is invisible to the ladder above: it reduces
			// only modulo the orbit polynomial and treats the algebraic constant as a
			// transcendental parameter. Present the residue field with a single generator and
			// retry; the descent also fixes which embedding of K is in force, chosen as the one
			// whose residues actually have places on this curve.
			if (!okP || len(places) != 1) && field != nil && field.HasAlgebraicConstants() &&
				field.ConstField != nil && len(field.ConstField.AlgebraicConstants) == 1 {
				ac := field.ConstField.AlgebraicConstants[0]
				if ac != nil && ac.MinimalPoly != nil && ac.MinimalPoly.Var != "" {
					if minPoly, mErr := polynomial.PolyMVToPolyOverFieldByVar(
						ac.MinimalPoly, ac.MinimalPoly.Var); mErr == nil {
						if dPlaces, descent, dOK := residuePlacesViaDescent(
							factor, minPoly, ac.MinimalPoly.Var, A, DPrime, den, basis,
							constImageMatchesEmbedding(crf, i)); dOK && len(dPlaces) == 1 {
							places, okP = dPlaces, true
							// Curve membership must be checked in the SAME field the place was
							// found in, so switch to the descended arithmetic.
							kc = &kArith{P: descent.Descended, zVar: descent.Descended.Var, residueFieldCoeffs: true}
							pd.Descent = descent
						}
					}
				}
			}
			// A single K-rational place is the residue divisor only when the orbit really has one
			// place per root. By Trager Ch.5 (printed p.278, page_277.png) the multiplicity of the
			// orbit factor in R(Z) is the number of places carrying that residue, and
			// kResiduePlaces sees only the places over K-LINEAR factors of the pole denominator.
			// With several places per root the single place is a different divisor class, so it
			// is not built: Built stays false (the existing decline) and the caller reduces the
			// full divisors instead (Ferratica-lbk5). An unknown multiplicity (nil
			// OrbitMultiplicity) and a ramified place make no claim; see
			// residuePlacesMatchMultiplicity.
			orbitMult := 0
			if i < len(crf.OrbitMultiplicity) {
				orbitMult = crf.OrbitMultiplicity[i]
			}
			if okP && len(places) == 1 && residuePlacesMatchMultiplicity(places, orbitMult, kc) {
				pd.Rho = places[0].rho
				pd.R = places[0].r
				pd.Built = true
				pd.OnCurve = residuePlaceOnCurve(places[0].rho, places[0].r, mRF, xVar, curveDeg, kc)
				if !pd.OnCurve {
					sys.AllPlacesOnCurve = false
				}
			}
		}
		sys.Places[i] = pd
	}
	if crf.Emb != nil {
		if pts, okL := verifyResiduePlacesInL(crf, sys.Places, A, DPrime, den, basis); okL {
			sys.ResiduePlacesInL = pts
		}
	}

	n := len(crf.Roots)
	for j := 0; j < lat.Rank; j++ {
		cd := CombinationDivisor{
			Direction: j,
			Scale:     new(big.Int).Set(lat.Scale[j]),
			Coeffs:    make([]*big.Int, n),
		}
		orbitSet := map[int]bool{}
		for k := 0; k < n; k++ {
			c := new(big.Int).Set(lat.IntCoords[k][j])
			cd.Coeffs[k] = c
			if c.Sign() != 0 {
				orbitSet[crf.Roots[k].OrbitIndex] = true
			}
		}
		for oi := range orbitSet {
			cd.OrbitsInvolved = append(cd.OrbitsInvolved, oi)
		}
		sortIntsAsc(cd.OrbitsInvolved)
		cd.CrossOrbit = len(cd.OrbitsInvolved) > 1
		sys.Combinations = append(sys.Combinations, cd)
	}
	if f != nil {
		if !completeCubicInfinitySupport(crf, lat, sys, f, basis) {
			return nil, false, nil
		}
		sys.InfinitySupportCompleted = true
	}
	return sys, true, nil
}

// HasCrossOrbitCombination reports whether some C_j mixes residues from more than one orbit (the
// Schultz coupling that the per-orbit certificate cannot see).
func (s *CombinationDivisorSystem) HasCrossOrbitCombination() bool {
	for _, c := range s.Combinations {
		if c.CrossOrbit {
			return true
		}
	}
	return false
}

// residuePlaceOnCurve verifies r² ≡ M(ρ) exactly in K = ℚ[z]/(Factor) — i.e. the residue place
// (ρ, r) lies on the curve y² = M(x).
func residuePlaceOnCurve(rho, r *polynomial.RationalFunc, mRF *polynomial.RationalFunc, xVar string, curveDeg int, kc *kArith) bool {
	if rho == nil || r == nil || curveDeg < 1 {
		return false
	}
	mAtRho, err := substituteRationalWithMap(mRF, map[string]*polynomial.RationalFunc{xVar: rho})
	if err != nil || mAtRho == nil {
		return false
	}
	// r^curveDeg ≡ M(ρ) on the curve y^curveDeg = M(x).
	lhs := kc.red(r)
	for i := 1; i < curveDeg; i++ {
		lhs = kc.mul(lhs, r)
	}
	rhs := kc.red(mAtRho)
	if lhs == nil || rhs == nil {
		return false
	}
	return kc.isZero(kc.sub(lhs, rhs))
}

func sortIntsAsc(a []int) {
	for i := 1; i < len(a); i++ {
		for j := i; j > 0 && a[j-1] > a[j]; j-- {
			a[j-1], a[j] = a[j], a[j-1]
		}
	}
}
