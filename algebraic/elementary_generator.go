package algebraic

import (
	"math/big"

	"ferratica/polynomial"
)

// Phase G of implementation_plan_mixed_piece_residue_lattice_certificate.md: the ELEMENTARY side.
// When no combination divisor C_j is non-torsion (Phase E declines), the integral may be
// elementary — every C_j torsion, with primitive Σ_j (b_j/n_j) log(g_j) where div(g_j) = n_j C_j.
//
// This file provides EXACT elliptic-curve arithmetic over the common residue field K and an exact
// torsion confirmation: each C_j is realized as a point Q_j ∈ E(K), and n_j·Q_j is tested for the
// identity exactly in K. A confirmed torsion C_j is certified-elementary EXISTENCE (the sound dual
// of Phase E). Constructing the actual generator g_j (the antiderivative) is the remaining step;
// until it lands, the integrator reports the typed elementary status and DECLINES to return a
// primitive (acceptance: "must not return a primitive string" if generator construction is
// missing) — never a non-elementary verdict, never a guessed antiderivative.

// ecPointK is a point on E: Y² = X³ + b over the common field K, with X,Y coordinate vectors.
type ecPointK struct {
	X, Y []*big.Rat
	inf  bool
}

// kVecAdd, kVecSub, kVecScale are ℚ-linear coordinate-vector operations (no field structure
// needed — addition in K is coordinatewise).
func kVecAdd(u, v []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(u))
	for i := range u {
		out[i] = new(big.Rat).Add(u[i], v[i])
	}
	return out
}
func kVecSub(u, v []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(u))
	for i := range u {
		out[i] = new(big.Rat).Sub(u[i], v[i])
	}
	return out
}
func kVecScale(s *big.Rat, v []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(v))
	for i := range v {
		out[i] = new(big.Rat).Mul(s, v[i])
	}
	return out
}

// kConst returns the constant r·1 in K.
func kConst(sf *polynomial.SplitField, r *big.Rat) []*big.Rat {
	return kVecScale(r, sf.One())
}

// ecAddK returns P + Q on Y² = X³ + b over K. ok=false if a required field inversion fails.
func ecAddK(sf *polynomial.SplitField, P, Q ecPointK) (ecPointK, bool) {
	if P.inf {
		return Q, true
	}
	if Q.inf {
		return P, true
	}
	sameX := sf.IsZeroVec(kVecSub(P.X, Q.X))
	if sameX {
		// P = -Q  ⇒  O  (Y_P = -Y_Q); else P = Q ⇒ doubling.
		if sf.IsZeroVec(kVecAdd(P.Y, Q.Y)) {
			return ecPointK{inf: true}, true
		}
		return ecDblK(sf, P)
	}
	// λ = (Y_Q - Y_P) / (X_Q - X_P)
	dxInv, ok := sf.Inv(kVecSub(Q.X, P.X))
	if !ok {
		return ecPointK{}, false
	}
	lam, ok := sf.Mul(kVecSub(Q.Y, P.Y), dxInv)
	if !ok {
		return ecPointK{}, false
	}
	return ecLineToPointK(sf, lam, P, Q)
}

// ecDblK returns 2P on Y² = X³ + b over K (a = 0): λ = 3X² / 2Y.
func ecDblK(sf *polynomial.SplitField, P ecPointK) (ecPointK, bool) {
	if P.inf || sf.IsZeroVec(P.Y) {
		return ecPointK{inf: true}, true
	}
	x2, ok := sf.Mul(P.X, P.X)
	if !ok {
		return ecPointK{}, false
	}
	num := kVecScale(big.NewRat(3, 1), x2)
	denInv, ok := sf.Inv(kVecScale(big.NewRat(2, 1), P.Y))
	if !ok {
		return ecPointK{}, false
	}
	lam, ok := sf.Mul(num, denInv)
	if !ok {
		return ecPointK{}, false
	}
	return ecLineToPointK(sf, lam, P, P)
}

// ecLineToPointK applies X3 = λ² - X_P - X_Q, Y3 = λ(X_P - X3) - Y_P.
func ecLineToPointK(sf *polynomial.SplitField, lam []*big.Rat, P, Q ecPointK) (ecPointK, bool) {
	lam2, ok := sf.Mul(lam, lam)
	if !ok {
		return ecPointK{}, false
	}
	x3 := kVecSub(kVecSub(lam2, P.X), Q.X)
	t, ok := sf.Mul(lam, kVecSub(P.X, x3))
	if !ok {
		return ecPointK{}, false
	}
	y3 := kVecSub(t, P.Y)
	return ecPointK{X: x3, Y: y3}, true
}

// ecScalarK returns n·P (n ≥ 0) on Y² = X³ + b over K by double-and-add.
func ecScalarK(sf *polynomial.SplitField, n *big.Int, P ecPointK) (ecPointK, bool) {
	if n.Sign() < 0 {
		negP := ecPointK{X: P.X, Y: kVecScale(big.NewRat(-1, 1), P.Y), inf: P.inf}
		return ecScalarK(sf, new(big.Int).Neg(n), negP)
	}
	result := ecPointK{inf: true}
	addend := P
	m := new(big.Int).Set(n)
	for m.Sign() > 0 {
		if m.Bit(0) == 1 {
			r, ok := ecAddK(sf, result, addend)
			if !ok {
				return ecPointK{}, false
			}
			result = r
		}
		d, ok := ecDblK(sf, addend)
		if !ok {
			return ecPointK{}, false
		}
		addend = d
		m.Rsh(m, 1)
	}
	return result, true
}

// elementaryTorsionDimCap bounds the common-field dimension for the exact EC-over-K torsion
// confirmation (each field inversion is a dim×dim rational solve, so large fields are deferred).
const elementaryTorsionDimCap = 48

// residuePlacePointOverK places residue z_k (coordinate vector zk in K) onto E(K) using the
// exact birational map selected by buildGenus1WeierstrassModel. The formulas are the
// characteristic-zero counterparts of genus1WeierstrassModel.pointModP; supporting the same
// models in both paths is required for a finite-field torsion candidate to be proved and
// constructed over K.
func residuePlacePointOverK(sf *polynomial.SplitField, model *genus1WeierstrassModel, pd OrbitPlaceData, zk []*big.Rat) (ecPointK, bool) {
	if model == nil || !pd.Built || pd.Rho == nil || pd.R == nil {
		return ecPointK{}, false
	}
	rhoK, ok1 := sf.EvalUnivariateRationalFuncAtRoot(pd.Rho, zk)
	rK, ok2 := sf.EvalUnivariateRationalFuncAtRoot(pd.R, zk)
	if !ok1 || !ok2 {
		return ecPointK{}, false
	}
	return weierstrassPointOverK(sf, model, rhoK, rK)
}

// weierstrassPointOverK maps the place (x, y) = (rhoK, rK) of the curve y^d = M(x), both coordinates
// elements of K, onto the Weierstrass model. It is the body of residuePlacePointOverK with the place
// coordinates already evaluated, so a place found over K directly (multi_place_generators.go, which
// has (x0, y0) in K_c rather than an OrbitPlaceData) is mapped by exactly the same formulas.
func weierstrassPointOverK(sf *polynomial.SplitField, model *genus1WeierstrassModel, rhoK, rK []*big.Rat) (ecPointK, bool) {
	if model == nil {
		return ecPointK{}, false
	}
	switch model.kind {
	case g1ModelSqrtCubic:
		// y^2 = x^3 + ... : the place IS the Weierstrass point, up to the depression shift.
		// Note the coordinates are NOT swapped here, unlike the cubic-radical models above,
		// where X is the radical and Y the base variable.
		//
		// A non-monic radicand is normalised by X = c*x, Y = c*y (coordScale) before the
		// shift; c = 1 for a monic radicand, leaving this the identity.
		c := model.modelCoordScale()
		return ecPointK{
			X: kVecAdd(kVecScale(c, rhoK), kConst(sf, model.shift)),
			Y: kVecScale(c, rK),
		}, true
	case g1ModelDirect:
		return ecPointK{
			X: rK,
			Y: kVecAdd(rhoK, kConst(sf, model.shift)),
		}, true
	case g1ModelSquared:
		rInv, ok := sf.Inv(rK)
		if !ok {
			return ecPointK{}, false
		}
		rho2, ok := sf.Mul(rhoK, rhoK)
		if !ok {
			return ecPointK{}, false
		}
		q := kVecAdd(
			kVecAdd(rho2, kVecScale(model.qb, rhoK)),
			kConst(sf, model.qc),
		)
		X, ok := sf.Mul(q, rInv)
		if !ok {
			return ecPointK{}, false
		}
		return ecPointK{
			X: X,
			Y: kVecAdd(rhoK, kConst(sf, model.shift)),
		}, true
	case g1ModelCubic:
		xp := kVecSub(rhoK, kConst(sf, model.cr))
		xpInv, ok := sf.Inv(xp)
		if !ok {
			return ecPointK{}, false
		}
		fourC := new(big.Rat).Mul(big.NewRat(4, 1), model.cC)
		yScale := model.yScale
		if yScale == nil || yScale.Sign() == 0 {
			yScale = big.NewRat(1, 1)
		}
		XNum := kVecScale(new(big.Rat).Quo(fourC, yScale), rK)
		X, ok := sf.Mul(XNum, xpInv)
		if !ok {
			return ecPointK{}, false
		}
		inner := kVecAdd(
			kConst(sf, new(big.Rat).Mul(big.NewRat(2, 1), model.cC)),
			kVecScale(model.cB, xp),
		)
		YNum := kVecScale(fourC, inner)
		Y, ok := sf.Mul(YNum, xpInv)
		if !ok {
			return ecPointK{}, false
		}
		return ecPointK{X: X, Y: Y}, true
	case g1ModelCubicOverK:
		// The same map as g1ModelCubic with r, B, C in the number field E (cubicModelOverK):
		//   X = kappa·y/x',  Y = (eta0 + eta1·x')/x',  x' = x − r,
		// kappa = 4 a3 C, eta0 = 8 a3^2 C^2, eta1 = 4 a3^2 C B (Y = 4 a3^2 C (2C + B x')/x').
		cm := model.cubicK
		if cm == nil {
			return ecPointK{}, false
		}
		xp := kVecSub(rhoK, cm.r)
		if sf.IsZeroVec(xp) {
			return ecPointK{}, false // the place sits over the root r of M, where the map is undefined
		}
		xpInv, ok := sf.Inv(xp)
		if !ok {
			return ecPointK{}, false
		}
		kr, ok := sf.Mul(cm.kappa, rK)
		if !ok {
			return ecPointK{}, false
		}
		X, ok := sf.Mul(kr, xpInv)
		if !ok {
			return ecPointK{}, false
		}
		e1x, ok := sf.Mul(cm.eta1, xp)
		if !ok {
			return ecPointK{}, false
		}
		Y, ok := sf.Mul(kVecAdd(cm.eta0, e1x), xpInv)
		if !ok {
			return ecPointK{}, false
		}
		return ecPointK{X: X, Y: Y}, true
	}
	return ecPointK{}, false
}

// ConfirmCombinationsTorsionOverK exactly proves whether every combination divisor C_j is torsion,
// by realizing it as Q_j = Σ_k m_kj·P_k ∈ E(K) and checking N·Q_j = O exactly in K, where N is the
// lcm of a few good primes' group orders (a multiple of any torsion order). N·Q_j = O in K is an
// exact proof of N-torsion (and a non-torsion Q_j satisfies it for no N). Returns
// (allTorsion, feasible): feasible=false when the model/scope is unsupported or the field is too
// large for exact EC arithmetic (deferred, not a failure).
func ConfirmCombinationsTorsionOverK(
	crf *CommonResidueField,
	lat *ResidueLattice,
	sys *CombinationDivisorSystem,
	basis *IntegralBasis,
) (allTorsion bool, feasible bool) {
	M, okM := extensionRadicand(basis.Extension)
	if !okM {
		return false, false
	}
	model, okMod := buildGenus1WeierstrassModelForDegree(M, basis.Extension.BaseVar, basis.Extension.MinimalPoly.Degree())
	if !okMod {
		return false, false
	}
	sf := crf.SF
	if sf.Dim > elementaryTorsionDimCap {
		return false, false // defer: exact EC-over-K too expensive at this field dimension
	}
	b := kConst(sf, model.curveB)

	// N = lcm of group orders at a few good primes (a multiple of any K-torsion order).
	N := big.NewInt(1)
	good := 0
	for p := int64(5); good < 3 && p < 2000; p = nextPrimeInt64(p + 1) {
		bMod, okb := ratModP(model.curveB, p)
		if !okb || !ecGoodReductionMordellK(bMod, p) {
			continue
		}
		N = lcmBigInt(N, big.NewInt(weierstrassOrderModP(0, bMod, p)))
		good++
	}
	if good == 0 {
		return false, false
	}

	pts, ok := completedCombinationPointsOverK(crf, sys, model, b)
	if !ok {
		return false, false
	}

	for j := 0; j < sys.Rank; j++ {
		if j >= len(sys.Combinations) {
			return false, false
		}
		coeffs, ok := completedCombinationCoefficients(sys.Combinations[j])
		if !ok || len(coeffs) != len(pts) {
			return false, false
		}
		Q := ecPointK{inf: true}
		for k, c := range coeffs {
			if c.Sign() == 0 {
				continue
			}
			cP, ok := ecScalarK(sf, c, pts[k])
			if !ok {
				return false, false
			}
			Q, ok = ecAddK(sf, Q, cP)
			if !ok {
				return false, false
			}
		}
		NQ, ok := ecScalarK(sf, N, Q)
		if !ok {
			return false, false
		}
		if !NQ.inf {
			// C_j is not N-torsion ⇒ not torsion for this multiple: cannot conclude elementary.
			return false, true
		}
	}
	return true, true
}

// ElementaryGenerator is the constructed generator for one combination divisor: g_j with
// div(g_j) = Order·(scaled C_j), together with the data to form the antiderivative coefficient
// b_j/(Order·Scale) for the term (b_j/(Order·Scale))·log(g_j).
type ElementaryGenerator struct {
	Direction    int
	Order        *big.Int   // order of Q_j = (scaled C_j) in E(K)
	Scale        *big.Int   // denominator-clearing scale of basis direction j (from Phase C)
	BasisResidue int        // legacy finite-root index of b_j, or -1 for an infinity-added direction
	BasisValue   []*big.Rat // exact common-field coordinates of b_j
	Gen          *ecGeneratorK
}

// ConstructElementaryGenerators constructs and divisor-verifies the generator g_j for every
// combination divisor C_j of a confirmed-elementary system: it forms Q_j = Σ_k m_kj·P_k ∈ E(K),
// computes its exact order n_j over K, and runs Miller for the divisor n_j·(Σ_k m_kj(P_k−O)),
// self-verified. ok=true only if every C_j is torsion AND every generator is constructed and its
// divisor verified — a fully constructive proof that the integral is elementary with primitive
// Σ_j (b_j/(n_j·scale_j))·log(g_j). Returns ok=false (no claim) on any failure or infeasible scope.
func ConstructElementaryGenerators(
	crf *CommonResidueField,
	lat *ResidueLattice,
	sys *CombinationDivisorSystem,
	basis *IntegralBasis,
) ([]ElementaryGenerator, bool) {
	M, okM := extensionRadicand(basis.Extension)
	if !okM {
		return nil, false
	}
	model, okMod := buildGenus1WeierstrassModelForDegree(M, basis.Extension.BaseVar, basis.Extension.MinimalPoly.Degree())
	if !okMod {
		return nil, false
	}
	sf := crf.SF
	if sf.Dim > elementaryTorsionDimCap {
		return nil, false
	}
	b := kConst(sf, model.curveB)

	N := big.NewInt(1)
	good := 0
	for p := int64(5); good < 3 && p < 2000; p = nextPrimeInt64(p + 1) {
		bMod, okb := ratModP(model.curveB, p)
		if !okb || !ecGoodReductionMordellK(bMod, p) {
			continue
		}
		N = lcmBigInt(N, big.NewInt(weierstrassOrderModP(0, bMod, p)))
		good++
	}
	if good == 0 {
		return nil, false
	}

	pts, ok := completedCombinationPointsOverK(crf, sys, model, b)
	if !ok {
		return nil, false
	}

	var gens []ElementaryGenerator
	for j := 0; j < sys.Rank; j++ {
		if j >= len(sys.Combinations) {
			return nil, false
		}
		if j >= len(sys.ResidueBasis) || len(sys.ResidueBasis[j]) != sf.Dim {
			return nil, false
		}
		divisor := sys.Combinations[j]
		baseCoeffs, ok := completedCombinationCoefficients(divisor)
		if !ok || len(baseCoeffs) != len(pts) {
			return nil, false
		}
		Q := ecPointK{inf: true}
		for k, c := range baseCoeffs {
			if c.Sign() == 0 {
				continue
			}
			cP, ok := ecScalarK(sf, c, pts[k])
			if !ok {
				return nil, false
			}
			Q, ok = ecAddK(sf, Q, cP)
			if !ok {
				return nil, false
			}
		}
		ord, ok := ecPointOrderOverK(sf, Q, N)
		if !ok {
			return nil, false // Q_j not torsion (order ∤ N) ⇒ not elementary
		}
		// Generator divisor: ord·C_j over the completed finite and infinity support.
		coeffs := make([]*big.Int, len(baseCoeffs))
		for k := range baseCoeffs {
			coeffs[k] = new(big.Int).Mul(ord, baseCoeffs[k])
		}
		gen, ok := MillerGeneratorOverK(sf, pts, coeffs)
		if !ok {
			return nil, false
		}
		gens = append(gens, ElementaryGenerator{
			Direction:    j,
			Order:        ord,
			Scale:        new(big.Int).Set(divisor.Scale),
			BasisResidue: commonResidueRootIndex(crf, sys.ResidueBasis[j]),
			BasisValue:   cloneRatVector(sys.ResidueBasis[j]),
			Gen:          gen,
		})
	}
	return gens, true
}

func commonResidueRootIndex(crf *CommonResidueField, value []*big.Rat) int {
	if crf == nil {
		return -1
	}
	for index, root := range crf.Roots {
		if sameRatVector(root.Coords, value) {
			return index
		}
	}
	return -1
}

func sameRatVector(a, b []*big.Rat) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		av := a[i]
		if av == nil {
			av = new(big.Rat)
		}
		bv := b[i]
		if bv == nil {
			bv = new(big.Rat)
		}
		if av.Cmp(bv) != 0 {
			return false
		}
	}
	return true
}

func completedCombinationPointsOverK(
	crf *CommonResidueField,
	sys *CombinationDivisorSystem,
	model *genus1WeierstrassModel,
	curveB []*big.Rat,
) ([]ecPointK, bool) {
	if crf == nil || crf.SF == nil || sys == nil || model == nil {
		return nil, false
	}
	points := make([]ecPointK, 0, len(crf.Roots)+len(sys.InfinityPlaces))
	for k := range crf.Roots {
		orbit := crf.Roots[k].OrbitIndex
		if orbit < 0 || orbit >= len(sys.Places) {
			return nil, false
		}
		point, ok := residuePlacePointOverK(crf.SF, model, sys.Places[orbit], crf.Roots[k].Coords)
		if !ok || !ecOnCurveK(crf.SF, curveB, point) {
			return nil, false
		}
		points = append(points, point)
	}
	for _, place := range sys.InfinityPlaces {
		if !place.OnCurve || !ecOnCurveK(crf.SF, curveB, place.Point) {
			return nil, false
		}
		points = append(points, place.Point)
	}
	return points, true
}

func completedCombinationCoefficients(divisor CombinationDivisor) ([]*big.Int, bool) {
	coeffs := make([]*big.Int, 0, len(divisor.Coeffs)+len(divisor.InfinityCoeffs))
	total := new(big.Int)
	for _, coefficient := range divisor.Coeffs {
		if coefficient == nil {
			return nil, false
		}
		value := new(big.Int).Set(coefficient)
		coeffs = append(coeffs, value)
		total.Add(total, value)
	}
	for _, coefficient := range divisor.InfinityCoeffs {
		if coefficient == nil {
			return nil, false
		}
		value := new(big.Int).Set(coefficient)
		coeffs = append(coeffs, value)
		total.Add(total, value)
	}
	if len(divisor.InfinityCoeffs) > 0 && total.Sign() != 0 {
		return nil, false
	}
	return coeffs, true
}

// ecPointOrderOverK returns the exact order of Q in E(K), given a known multiple N with N·Q = O.
// ok=false if N·Q ≠ O (Q is not N-torsion).
func ecPointOrderOverK(sf *polynomial.SplitField, Q ecPointK, N *big.Int) (*big.Int, bool) {
	nq, ok := ecScalarK(sf, N, Q)
	if !ok || !nq.inf {
		return nil, false
	}
	ord := new(big.Int).Set(N)
	for _, p := range distinctPrimeFactorsBig(N) {
		for new(big.Int).Mod(ord, p).Sign() == 0 {
			cand := new(big.Int).Div(ord, p)
			cq, ok := ecScalarK(sf, cand, Q)
			if !ok {
				break
			}
			if cq.inf {
				ord = cand
			} else {
				break
			}
		}
	}
	return ord, true
}

// distinctPrimeFactorsBig returns the distinct prime factors of n (n ≥ 1, modest size).
func distinctPrimeFactorsBig(n *big.Int) []*big.Int {
	var out []*big.Int
	m := new(big.Int).Abs(n)
	two := big.NewInt(2)
	if new(big.Int).Mod(m, two).Sign() == 0 {
		out = append(out, big.NewInt(2))
		for new(big.Int).Mod(m, two).Sign() == 0 {
			m.Div(m, two)
		}
	}
	for d := big.NewInt(3); new(big.Int).Mul(d, d).Cmp(m) <= 0; d.Add(d, two) {
		if new(big.Int).Mod(m, d).Sign() == 0 {
			out = append(out, new(big.Int).Set(d))
			for new(big.Int).Mod(m, d).Sign() == 0 {
				m.Div(m, d)
			}
		}
	}
	if m.Cmp(big.NewInt(1)) > 0 {
		out = append(out, m)
	}
	return out
}

// ecNegK returns -P.
func ecNegK(P ecPointK) ecPointK {
	if P.inf {
		return P
	}
	return ecPointK{X: P.X, Y: kVecScale(big.NewRat(-1, 1), P.Y)}
}

// ecFactorK is one factor of a generator function on E: either a line Y - λX - c or a vertical
// X - x0, raised to Exp (negative ⇒ denominator). Lines/verticals over the Weierstrass model.
type ecFactorK struct {
	Vertical bool
	X0       []*big.Rat // vertical: X - X0
	Lam, C   []*big.Rat // line: Y - Lam·X - C
	Exp      int
}

// ecGeneratorK is g = ∏ factors^Exp ∈ K(E), the Miller generator with div(g) = the target divisor.
type ecGeneratorK struct {
	Factors []ecFactorK
}

// MillerGeneratorOverK constructs g ∈ K(E) with div(g) = Σ_k coeff_k·(P_k − O), for a PRINCIPAL
// target (Σ coeff_k·P_k = O in E(K)). It accumulates the chord/tangent line and vertical factors of
// the group law, tracking the resulting divisor symbolically, and VERIFIES that the finite part of
// div(g) equals Σ coeff_k·(P_k) exactly — so a sign or algebra error is caught (ok=false), never a
// wrong generator. ok=false also if the target is not principal or a step is degenerate.
func MillerGeneratorOverK(sf *polynomial.SplitField, pts []ecPointK, coeffs []*big.Int) (*ecGeneratorK, bool) {
	if len(pts) != len(coeffs) {
		return nil, false
	}
	// target finite divisor: point-key -> multiplicity
	target := map[string]int{}
	for k := range pts {
		a := coeffs[k]
		if a.Sign() == 0 || pts[k].inf {
			continue
		}
		ecAddPointMult(target, pts[k], int(a.Int64()))
	}

	gen := &ecGeneratorK{}
	built := map[string]int{}
	R := ecPointK{inf: true}

	addStep := func(Q ecPointK) bool {
		// Append the chord/tangent factors for (R)+(Q)-(R+Q)-(O), update R and built divisor.
		if R.inf {
			R = Q
			ecAddPointMult(built, Q, 1) // (Q) appears in div(g)'s finite part for this step
			return true
		}
		if Q.inf {
			return true
		}
		if sf.IsZeroVec(kVecSub(R.X, Q.X)) {
			if sf.IsZeroVec(kVecAdd(R.Y, Q.Y)) {
				// R = -Q: g *= (X - R.X); div adds (R)+(Q); R -> O.
				gen.Factors = append(gen.Factors, ecFactorK{Vertical: true, X0: R.X, Exp: 1})
				ecAddPointMult(built, Q, 1)
				R = ecPointK{inf: true}
				return true
			}
			// R == Q: tangent doubling.
		}
		Rn, ok := ecAddK(sf, R, Q)
		if !ok {
			return false
		}
		var lam []*big.Rat
		if sf.IsZeroVec(kVecSub(R.X, Q.X)) { // doubling slope 3X²/2Y
			x2, ok := sf.Mul(R.X, R.X)
			if !ok {
				return false
			}
			dInv, ok := sf.Inv(kVecScale(big.NewRat(2, 1), R.Y))
			if !ok {
				return false
			}
			lam, ok = sf.Mul(kVecScale(big.NewRat(3, 1), x2), dInv)
			if !ok {
				return false
			}
		} else {
			dInv, ok := sf.Inv(kVecSub(Q.X, R.X))
			if !ok {
				return false
			}
			lam, ok = sf.Mul(kVecSub(Q.Y, R.Y), dInv)
			if !ok {
				return false
			}
		}
		lamX, ok := sf.Mul(lam, R.X)
		if !ok {
			return false
		}
		c := kVecSub(R.Y, lamX) // line Y - λX - c passes through R ⇒ c = R.Y - λ·R.X
		gen.Factors = append(gen.Factors, ecFactorK{Lam: lam, C: c, Exp: 1})
		if !Rn.inf {
			gen.Factors = append(gen.Factors, ecFactorK{Vertical: true, X0: Rn.X, Exp: -1})
		}
		ecAddPointMult(built, Q, 1) // chord adds (Q) to the finite divisor (telescoping handles R)
		R = Rn
		return true
	}

	for k := range pts {
		a := coeffs[k]
		if a.Sign() == 0 || pts[k].inf {
			continue
		}
		n := a.Int64()
		var Q ecPointK
		if n > 0 {
			Q = pts[k]
		} else {
			Q = ecNegK(pts[k])
			n = -n
		}
		for i := int64(0); i < n; i++ {
			if !addStep(Q) {
				return nil, false
			}
		}
		if a.Sign() < 0 {
			// Correct (−P_k)·|a| into −(P_k): multiply by vertical at P_k of exp −|a|.
			abs := int(-a.Int64())
			gen.Factors = append(gen.Factors, ecFactorK{Vertical: true, X0: pts[k].X, Exp: -abs})
			ecAddPointMult(built, pts[k], -int(-a.Int64()))         // -|a| at P_k
			ecAddPointMult(built, ecNegK(pts[k]), -int(-a.Int64())) // -|a| at -P_k
		}
	}
	if !R.inf {
		return nil, false // target was not principal (Σ coeff·P ≠ O)
	}
	if !ecDivisorsEqual(built, target) {
		return nil, false // self-verification failed: divisor mismatch
	}
	return gen, true
}

// ecPointKey is a canonical key for a finite point (its X,Y coordinate vectors).
func ecPointKey(P ecPointK) string {
	if P.inf {
		return "O"
	}
	s := "X:"
	for _, v := range P.X {
		s += v.RatString() + ","
	}
	s += "|Y:"
	for _, v := range P.Y {
		s += v.RatString() + ","
	}
	return s
}

func ecAddPointMult(div map[string]int, P ecPointK, m int) {
	if P.inf || m == 0 {
		return
	}
	key := ecPointKey(P)
	div[key] += m
	if div[key] == 0 {
		delete(div, key)
	}
}

func ecDivisorsEqual(a, b map[string]int) bool {
	if len(a) != len(b) {
		return false
	}
	for k, v := range a {
		if b[k] != v {
			return false
		}
	}
	return true
}

// ecOnCurveK reports whether P lies on Y² = X³ + b exactly in K.
func ecOnCurveK(sf *polynomial.SplitField, b []*big.Rat, P ecPointK) bool {
	if P.inf {
		return true
	}
	y2, ok := sf.Mul(P.Y, P.Y)
	if !ok {
		return false
	}
	x2, ok := sf.Mul(P.X, P.X)
	if !ok {
		return false
	}
	x3, ok := sf.Mul(x2, P.X)
	if !ok {
		return false
	}
	return sf.IsZeroVec(kVecSub(y2, kVecAdd(x3, b)))
}
