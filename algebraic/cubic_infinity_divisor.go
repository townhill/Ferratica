package algebraic

import (
	"math/big"

	"ferratica/polynomial"
)

// completeCubicInfinitySupport completes the finite residue divisors with the
// simple poles above x=∞ for a cubic superelliptic presentation.
//
// For y^3=a_3 x^3+... with a_3=s^3, write y=s*mu*x+O(1),
// mu^3=1. If c_k(x)y^k dx is logarithmic at infinity, then
// deg(c_k)+k <= -1 and its residue at the mu-branch is
//
//	-lc_infinity(c_k) * s^k * mu^k.
//
// The three mu values are found exactly inside the already constructed common
// residue field. Their residues are expressed in the residue Q-basis, appended
// to every C_j, and the completed integer divisor is required to have degree
// zero. This is the missing infinity normalization in Trager Ch.6
// (Trager/images/Chapter 6/page_279.png and page_280.png); a finite-only P-O model is
// not valid for cubic presentations with several places at infinity.
func completeCubicInfinitySupport(
	crf *CommonResidueField,
	lat *ResidueLattice,
	sys *CombinationDivisorSystem,
	f *AlgebraicFunction,
	basis *IntegralBasis,
) bool {
	if crf == nil || crf.SF == nil || lat == nil || sys == nil || f == nil || f.Rep == nil ||
		basis == nil || basis.Extension == nil {
		return false
	}
	M, ok := extensionRadicand(basis.Extension)
	if !ok {
		return false
	}
	model, ok := buildGenus1WeierstrassModel(M, basis.Extension.BaseVar)
	if !ok || model == nil {
		return false
	}
	if model.kind != g1ModelCubic {
		return true
	}

	u := emissionRootVar(basis.Extension)
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	unityPoly := polynomial.NewPolyOverFieldMonomial(u, one, 3).
		Sub(polynomial.NewPolyOverFieldConst(one))
	mus, ok, err := crf.SF.RootsOfPolynomialInField(unityPoly, u)
	if err != nil || !ok || len(mus) != 3 {
		return false
	}

	type infinityBranch struct {
		mu      []*big.Rat
		residue []*big.Rat
	}
	branches := make([]infinityBranch, 0, len(mus))
	for _, mu := range mus {
		residue, ok := cubicInfinityResidue(f, basis.Extension, model, crf.SF, mu)
		if !ok {
			return false
		}
		if crf.SF.IsZeroVec(residue) {
			continue
		}
		branches = append(branches, infinityBranch{mu: mu, residue: residue})
	}
	if len(branches) == 0 {
		return true
	}

	fourC := new(big.Rat).Mul(big.NewRat(4, 1), model.cC)
	yInfinity := kConst(crf.SF, new(big.Rat).Mul(fourC, model.cB))
	for _, branch := range branches {
		point := ecPointK{
			X: kVecScale(fourC, branch.mu),
			Y: yInfinity,
		}
		if !ecOnCurveK(crf.SF, kConst(crf.SF, model.curveB), point) {
			return false
		}
		sys.InfinityPlaces = append(sys.InfinityPlaces, InfinityPlaceData{
			Residue: cloneRatVector(branch.residue),
			Point:   point,
			OnCurve: true,
		})
	}

	residues := make([][]*big.Rat, 0, len(crf.Roots)+len(sys.InfinityPlaces))
	for _, root := range crf.Roots {
		residues = append(residues, cloneRatVector(root.Coords))
	}
	for _, place := range sys.InfinityPlaces {
		residues = append(residues, cloneRatVector(place.Residue))
	}
	residueBasis, coords, scales, integerCoords, ok := exactResidueCoordinateDecomposition(residues, crf.SF)
	if !ok {
		return false
	}
	nFinite := len(crf.Roots)
	if len(coords) != nFinite+len(sys.InfinityPlaces) {
		return false
	}
	sys.Rank = len(residueBasis)
	sys.ResidueBasis = residueBasis
	sys.FiniteResidueCoords = make([][]*big.Rat, nFinite)
	for k := 0; k < nFinite; k++ {
		sys.FiniteResidueCoords[k] = cloneRatVector(coords[k])
	}
	for i := range sys.InfinityPlaces {
		sys.InfinityPlaces[i].BasisCoord = cloneRatVector(coords[nFinite+i])
	}

	sys.Combinations = make([]CombinationDivisor, 0, sys.Rank)
	for j := 0; j < sys.Rank; j++ {
		if scales[j] == nil || scales[j].Sign() <= 0 {
			return false
		}
		cd := CombinationDivisor{
			Direction:      j,
			Scale:          new(big.Int).Set(scales[j]),
			Coeffs:         make([]*big.Int, nFinite),
			InfinityCoeffs: make([]*big.Int, len(sys.InfinityPlaces)),
		}
		orbitSet := make(map[int]bool)
		total := new(big.Int)
		for k := 0; k < nFinite; k++ {
			cd.Coeffs[k] = new(big.Int).Set(integerCoords[k][j])
			total.Add(total, cd.Coeffs[k])
			if cd.Coeffs[k].Sign() != 0 {
				orbitSet[crf.Roots[k].OrbitIndex] = true
			}
		}
		for i := range sys.InfinityPlaces {
			cd.InfinityCoeffs[i] = new(big.Int).Set(integerCoords[nFinite+i][j])
			total.Add(total, cd.InfinityCoeffs[i])
		}
		if total.Sign() != 0 {
			return false
		}
		for orbit := range orbitSet {
			cd.OrbitsInvolved = append(cd.OrbitsInvolved, orbit)
		}
		sortIntsAsc(cd.OrbitsInvolved)
		cd.CrossOrbit = len(cd.OrbitsInvolved) > 1
		sys.Combinations = append(sys.Combinations, cd)
	}
	sys.DegreeZero = true
	return true
}

func exactResidueCoordinateDecomposition(
	residues [][]*big.Rat,
	sf *polynomial.SplitField,
) (basis [][]*big.Rat, coords [][]*big.Rat, scales []*big.Int, integerCoords [][]*big.Int, ok bool) {
	if sf == nil {
		return nil, nil, nil, nil, false
	}
	dimension := sf.Dim
	if len(residues) == 0 || dimension < 1 {
		return nil, nil, nil, nil, false
	}
	matrix := make([][]*big.Rat, dimension)
	for row := 0; row < dimension; row++ {
		matrix[row] = make([]*big.Rat, len(residues))
		for column, residue := range residues {
			if len(residue) != dimension {
				return nil, nil, nil, nil, false
			}
			if residue[row] == nil {
				matrix[row][column] = new(big.Rat)
			} else {
				matrix[row][column] = new(big.Rat).Set(residue[row])
			}
		}
	}
	_, pivots := ratRREF(matrix)
	if len(pivots) == 0 {
		return nil, nil, nil, nil, false
	}
	basis = make([][]*big.Rat, len(pivots))
	for j, pivot := range pivots {
		basis[j] = cloneRatVector(residues[pivot])
	}
	basis, ok = primitiveResidueBasis(sf, basis)
	if !ok {
		return nil, nil, nil, nil, false
	}
	basisMatrix := make([][]*big.Rat, dimension)
	for row := 0; row < dimension; row++ {
		basisMatrix[row] = make([]*big.Rat, len(basis))
		for j := range basis {
			basisMatrix[row][j] = new(big.Rat).Set(basis[j][row])
		}
	}
	coords = make([][]*big.Rat, len(residues))
	for k := range residues {
		coords[k], ok = solveRationalLinearSystem(basisMatrix, residues[k])
		if !ok || len(coords[k]) != len(basis) {
			return nil, nil, nil, nil, false
		}
		reconstructed := make([]*big.Rat, dimension)
		for row := 0; row < dimension; row++ {
			reconstructed[row] = new(big.Rat)
			for j := range basis {
				reconstructed[row].Add(
					reconstructed[row],
					new(big.Rat).Mul(coords[k][j], basis[j][row]),
				)
			}
			if reconstructed[row].Cmp(residues[k][row]) != 0 {
				return nil, nil, nil, nil, false
			}
		}
	}
	scales = make([]*big.Int, len(basis))
	integerCoords = make([][]*big.Int, len(residues))
	for k := range integerCoords {
		integerCoords[k] = make([]*big.Int, len(basis))
	}
	for j := range basis {
		scale := big.NewInt(1)
		for k := range coords {
			scale = lcmBigInt(scale, coords[k][j].Denom())
		}
		scales[j] = scale
		for k := range coords {
			scaled := new(big.Rat).Mul(coords[k][j], new(big.Rat).SetInt(scale))
			if scaled.Denom().Cmp(big.NewInt(1)) != 0 {
				return nil, nil, nil, nil, false
			}
			integerCoords[k][j] = new(big.Int).Set(scaled.Num())
		}
	}
	return basis, coords, scales, integerCoords, true
}

// primitiveResidueBasis replaces non-primitive basis values by exact elementary
// column operations b_j <- b_j+c*a, where a is a primitive anchor. In
// characteristic zero, for fixed b_j and primitive a, each pair of distinct
// embeddings excludes at most one rational c. Therefore d(d-1)/2+1 distinct
// integers guarantee a primitive choice. The operation preserves the residue
// span and basis independence exactly.
func primitiveResidueBasis(sf *polynomial.SplitField, basis [][]*big.Rat) ([][]*big.Rat, bool) {
	if sf == nil || len(basis) == 0 {
		return nil, false
	}
	out := make([][]*big.Rat, len(basis))
	anchor := -1
	for j, value := range basis {
		out[j] = cloneRatVector(value)
		if anchor < 0 && commonFieldElementPrimitive(sf, value) {
			anchor = j
		}
	}
	if sf.Dim == 1 {
		return out, true
	}
	if anchor < 0 {
		return nil, false
	}
	candidateBound := sf.Dim*(sf.Dim-1)/2 + 1
	for j := range out {
		if commonFieldElementPrimitive(sf, out[j]) {
			continue
		}
		found := false
		for c := 1; c <= candidateBound; c++ {
			candidate := kVecAdd(out[j], kVecScale(big.NewRat(int64(c), 1), out[anchor]))
			if commonFieldElementPrimitive(sf, candidate) {
				out[j] = candidate
				found = true
				break
			}
		}
		if !found {
			return nil, false
		}
	}
	return out, true
}

func commonFieldElementPrimitive(sf *polynomial.SplitField, value []*big.Rat) bool {
	if sf == nil || len(value) != sf.Dim {
		return false
	}
	powers, ok := kPowers(sf, value, sf.Dim)
	if !ok {
		return false
	}
	_, ok = kPowerBasisSolver(sf, powers)
	return ok
}

func cubicInfinityResidue(
	f *AlgebraicFunction,
	ext *AlgebraicExtension,
	model *genus1WeierstrassModel,
	sf *polynomial.SplitField,
	mu []*big.Rat,
) ([]*big.Rat, bool) {
	residue := make([]*big.Rat, sf.Dim)
	for i := range residue {
		residue[i] = new(big.Rat)
	}
	yScale := model.yScale
	if yScale == nil || yScale.Sign() == 0 {
		yScale = big.NewRat(1, 1)
	}
	apply := func(coeff *polynomial.RationalFunc, yExp int) bool {
		if coeff == nil || coeff.IsZero() {
			return true
		}
		degree, leading, ok := rationalFunctionInfinityLeading(coeff, ext.BaseVar)
		if !ok || degree+yExp > -1 {
			return false
		}
		if degree+yExp < -1 {
			return true
		}
		muPower := sf.One()
		for i := 0; i < yExp; i++ {
			var mulOK bool
			muPower, mulOK = sf.Mul(muPower, mu)
			if !mulOK {
				return false
			}
		}
		scale := new(big.Rat).Neg(leading)
		for i := 0; i < yExp; i++ {
			scale.Mul(scale, yScale)
		}
		term := kVecScale(scale, muPower)
		for i := range residue {
			residue[i].Add(residue[i], term[i])
		}
		return true
	}
	if !apply(f.Rep.Const, 0) {
		return nil, false
	}
	for term := f.Rep.Head; term != nil; term = term.Next {
		if !apply(term.Coeff, term.Exp) {
			return nil, false
		}
	}
	return residue, true
}

func rationalFunctionInfinityLeading(rf *polynomial.RationalFunc, variable string) (int, *big.Rat, bool) {
	if rf == nil || rf.IsZero() || rf.Num == nil || rf.Den == nil || variable == "" {
		return 0, nil, false
	}
	num, err := polynomial.PolyMVToPolyOverFieldByVar(rf.Num, variable)
	if err != nil || num == nil || num.IsZero() {
		return 0, nil, false
	}
	den, err := polynomial.PolyMVToPolyOverFieldByVar(rf.Den, variable)
	if err != nil || den == nil || den.IsZero() {
		return 0, nil, false
	}
	numLC, ok := ratFromConstRationalFunc(num.LeadingCoeff())
	if !ok {
		return 0, nil, false
	}
	denLC, ok := ratFromConstRationalFunc(den.LeadingCoeff())
	if !ok || denLC.Sign() == 0 {
		return 0, nil, false
	}
	return num.Degree() - den.Degree(), new(big.Rat).Quo(numLC, denLC), true
}

func cloneRatVector(in []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(in))
	for i, value := range in {
		if value == nil {
			out[i] = new(big.Rat)
		} else {
			out[i] = new(big.Rat).Set(value)
		}
	}
	return out
}
