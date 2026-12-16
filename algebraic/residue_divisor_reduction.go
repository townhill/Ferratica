package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// Full-residue-divisor reduction (Ferratica-lbk5): Phase E of the Schultz residue-lattice
// certificate WITHOUT Phase D's single-place-per-orbit divisors.
//
// Why. Phase D (combination_divisor.go) represents the divisor of the residue z_k by ONE place
// (ρ, r) over K = Q[z]/(orbit factor), found over a K-linear factor of the pole denominator. But
// the divisor Trager's criterion needs is the sum of ALL places where the integrand has residue
// z_k: Prop 5.3 (printed p.277, Trager/images/Chapter 5/page_276.png) says those are exactly the
// places over the roots of B where G − r·D' vanishes, and the multiplicity statement on printed
// p.278 (page_277.png) says the multiplicity of r as a root of R(Z) is their number (unramified
// case). For ∫ (1+x³)^(1/3)/(1+3x³)² dx on y³ = 1+x³ every residue value sits at THREE places, the
// points (x₀, y) over the three roots of the pole denominator, and over K only one of them lies
// over a K-linear factor. A single-place divisor is then the wrong divisor class, so a torsion
// verdict computed from it means nothing.
//
// What. Reduce the full divisors instead. At a prime p that splits completely in the common residue
// field K_c (one compatible embedding of the whole tower, as in Phase E) and at which the pole
// denominator splits into distinct linear factors, the places over its roots are enumerated
// directly in F_p; the residue at an unramified place is G/D' evaluated there (Thm 5.2, printed
// p.275), and the place is assigned to the root z̄_k it equals. Summing the Weierstrass images of
// the places assigned to z_k gives the class of D_k in E(F_p), and Phase E's loop then forms
// Q_j = Σ_k m_kj·pts[k] and applies twoPrimeOrdersForceNonTorsion (Trager Ch.6, printed
// pp.282-285: good reduction preserves the prime-to-p part of a torsion order).
//
// Degree zero. When the residues at the places over x = ∞ are all zero, every place carrying a
// nonzero residue is finite, and the residue theorem Σ_P res_P = 0 together with the Q-linear
// independence of the basis b_j gives deg C_j = Σ_k m_kj·n_k = 0 for every j, where n_k is the
// place count of z_k. The class of C_j is then independent of the base point of the Weierstrass
// model. The caller must establish the infinity hypothesis; it is a parameter, not a guess.
//
// Poles over branch points. The pole denominator may contain factors of the radicand M (for
// y³ = 1+x³ the Hermite remainder of the reproducer has denominator (1+3x³)(1+x³)), and the
// places over those roots are ramified. They are not enumerated: modulo p such a root is a root of
// M, and it is SKIPPED. That is sound because of the completeness check below. R = R_u·R_b with R_u
// the product over the unramified poles and R_b over the branch poles, so mult_R(z_k) =
// (#unramified places with residue z_k) + mult_{R_b}(z_k). The prime is used only if the reduced
// unramified places account for the FULL multiplicity of every nonzero root, which forces
// mult_{R_b}(z_k) = 0: the branch poles carry no nonzero residue (the residue there is
// e·a₀(x₀)/D'(x₀), zero exactly when R_b has only the root 0), and any unramified place lost to a
// bad reduction is also detected, because it too would make the count fall short.

// PlaceReductionOrder is the order of one combination divisor C_j reduced at one prime.
type PlaceReductionOrder struct {
	Prime     int64
	Direction int
	Order     int64 // 1 means C_j reduces to the identity, which carries no order information
}

// placeReductionScan is the full record of one reduction scan: every order computed at every
// usable prime, and the certificate when two of them are incompatible. The orders are kept for
// the callers that must inspect them when NO certificate results (a torsion control).
type placeReductionScan struct {
	Orders      []PlaceReductionOrder
	Certificate *MixedResidueCertificate
}

const (
	placeReductionPrimeBudget  = 12    // distinct usable primes
	placeReductionPrimeScanCap = 30000 // upper bound on primes scanned
)

// CertifyResidueLatticeNonTorsionByPlaceReduction certifies that some combination divisor C_j is
// non-torsion (hence the integral non-elementary) by reducing the FULL residue divisors, place by
// place, at totally split good primes. A is the numerator the log part uses (the one for which the
// residue at an unramified place is A/DPrime, so R(z) = Res_x(Norm(A − z·DPrime), den)), and
// infinityResiduesZero must be true only when the residues at every place over x = ∞ are proved
// zero. ok=false is always a decline, never "elementary" and never a verdict either way.
func CertifyResidueLatticeNonTorsionByPlaceReduction(
	crf *CommonResidueField,
	lat *ResidueLattice,
	A *AlgebraicFunction,
	DPrime, den *polynomial.PolyOverField,
	basis *IntegralBasis,
	Rz *polynomial.PolyOverField,
	infinityResiduesZero bool,
) (*MixedResidueCertificate, bool) {
	scan := scanResidueDivisorReduction(crf, lat, A, DPrime, den, basis, Rz, infinityResiduesZero)
	return scan.Certificate, scan.Certificate != nil
}

// scanResidueDivisorReduction runs the prime scan and returns everything it computed. See the
// file comment for the mathematics; each `continue` below SKIPS the prime (never errors, never
// yields a verdict).
func scanResidueDivisorReduction(
	crf *CommonResidueField,
	lat *ResidueLattice,
	A *AlgebraicFunction,
	DPrime, den *polynomial.PolyOverField,
	basis *IntegralBasis,
	Rz *polynomial.PolyOverField,
	infinityResiduesZero bool,
) *placeReductionScan {
	scan := &placeReductionScan{}
	if !infinityResiduesZero || crf == nil || crf.SF == nil || lat == nil || A == nil || A.Rep == nil ||
		DPrime == nil || den == nil || basis == nil || basis.Extension == nil ||
		basis.Extension.MinimalPoly == nil || Rz == nil {
		return scan
	}
	if crf.Emb != nil {
		return scan // a nontrivial coefficient field K: the residues are not reduced by a Q-embedding
	}
	ext := basis.Extension
	xVar := ext.BaseVar
	mp := ext.MinimalPoly
	d := mp.Degree()
	// The Q-model when the radicand admits one (kept byte-identical for every case it covers);
	// otherwise, for a cubic radicand y^3 = M(x) with deg M = 3, a model built separately at each
	// prime below (Ferratica-37zj).
	model, okMod := placeReductionModel(ext)
	var cubicRadicand [4]*big.Rat
	if !okMod {
		var okPer bool
		cubicRadicand, okPer = placeReductionCubicRadicand(ext)
		if !okPer {
			return scan
		}
	}
	// Every datum must be a function of x alone: a parameter or an algebraic constant in a
	// coefficient cannot be reduced by the integer assignment used below.
	degDen := den.Degree()
	if degDen < 1 || den.Var != xVar || DPrime.IsZero() ||
		!polyOverFieldCoeffVarsWithin(den, xVar) || !polyOverFieldCoeffVarsWithin(DPrime, xVar) ||
		!polyOverFieldCoeffVarsWithin(A.Rep, xVar) || !polyOverFieldCoeffVarsWithin(mp, xVar) {
		return scan
	}
	mult, okMult := orbitMultiplicities(crf, Rz)
	if !okMult {
		return scan
	}

	sf := crf.SF
	n := len(crf.Roots)
	rank := lat.Rank
	type primeOrder struct{ p, ord int64 }
	collected := make([][]primeOrder, rank)

	usable := 0
	for p := int64(5); usable < placeReductionPrimeBudget && p < placeReductionPrimeScanCap; p = nextPrimeInt64(p + 1) {
		pm := model
		if pm == nil {
			// Per-prime model, used at this prime only (Ferratica-37zj).
			var okPM bool
			pm, okPM = perPrimeCubicModel(cubicRadicand, p)
			if !okPM {
				continue
			}
		}
		bMod, okb := ratModP(pm.curveB, p)
		if !okb || !ecGoodReductionMordellK(bMod, p) {
			continue
		}
		abar, okT := reduceTowerCompatibleModP(sf, p)
		if !okT {
			continue // p does not split completely in K_c: no compatible degree-1 reduction
		}

		// (d) The reduced residue roots: nonzero, pairwise distinct, and roots of their orbit factor.
		zetaIndex := make(map[int64]int, n)
		bad := false
		for k := 0; k < n; k++ {
			zbar, okz := reduceResidueCoordModP(crf.Roots[k].Coords, sf, abar, p)
			if !okz || zbar == 0 {
				bad = true
				break
			}
			if _, dup := zetaIndex[zbar]; dup {
				bad = true
				break
			}
			if !polyOverFieldRationalRootModP(crf.Factors[crf.Roots[k].OrbitIndex], zbar, p) {
				bad = true
				break
			}
			zetaIndex[zbar] = k
		}
		if bad {
			continue
		}

		// (a) The pole denominator splits into deg(den) distinct linear factors over F_p, with its
		// degree unchanged, so its roots reduce injectively.
		denC, okd := polyOverFieldCoeffsModP(den, nil, p)
		dpC, okdp := polyOverFieldCoeffsModP(DPrime, nil, p)
		if !okd || !okdp || modFp(denC[degDen], p) == 0 {
			continue
		}
		var poleRoots []int64
		for x := int64(0); x < p; x++ {
			if evalCoeffsModP(denC, x, p) == 0 {
				poleRoots = append(poleRoots, x)
			}
		}
		if len(poleRoots) != degDen {
			continue
		}

		pts := make([]ecPointFp, n)
		for k := range pts {
			pts[k] = ecInfinityFp()
		}
		placeCount := make([]int, n)
		for _, xbar := range poleRoots {
			assign := map[string]int64{xVar: xbar}
			fC, okf := polyOverFieldCoeffsModP(mp, assign, p)
			if !okf {
				bad = true
				break
			}
			if modFp(fC[0], p) == 0 {
				// Branch pole: xbar is a root of M. Skipped; the completeness check below is what
				// makes that sound (see the file comment).
				continue
			}
			// (b) The fibre F(xbar, Y) splits into d distinct linear factors over F_p.
			var yRoots []int64
			for y := int64(0); y < p; y++ {
				if evalCoeffsModP(fC, y, p) == 0 {
					yRoots = append(yRoots, y)
				}
			}
			if len(yRoots) != d {
				bad = true
				break
			}
			// (c) D'(xbar) is invertible and A(xbar, Y) is well defined.
			dpInv, okInv := modInverseFp(evalCoeffsModP(dpC, xbar, p), p)
			aC, okA := polyOverFieldCoeffsModP(A.Rep, assign, p)
			if !okInv || !okA {
				bad = true
				break
			}
			for _, ybar := range yRoots {
				rbar := modFp(evalCoeffsModP(aC, ybar, p)*dpInv, p)
				if rbar == 0 {
					continue // a zero-residue place: it carries no logarithm
				}
				k, known := zetaIndex[rbar]
				if !known {
					bad = true // a residue that is neither 0 nor any reduced root: inconsistent reduction
					break
				}
				pt, okPt := pm.pointModP(xbar, ybar, p)
				if !okPt || !ecIsOnCurveFp(pt, 0, bMod, p) {
					bad = true
					break
				}
				pts[k] = ecAddFp(pts[k], pt, 0, p)
				placeCount[k]++
			}
			if bad {
				break
			}
		}
		if bad {
			continue
		}
		// Completeness (Trager p.278): each root must receive exactly as many places as its
		// multiplicity in R. A shortfall means a place was lost or a branch pole carries a nonzero
		// residue; either way the reduced divisor is not the divisor of the integrand.
		for k := 0; k < n; k++ {
			if placeCount[k] != mult[crf.Roots[k].OrbitIndex] {
				bad = true
				break
			}
		}
		if bad {
			continue
		}
		usable++

		groupN := weierstrassOrderModP(0, bMod, p)
		for j := 0; j < rank; j++ {
			Q := ecInfinityFp()
			for k := 0; k < n; k++ {
				c := lat.IntCoords[k][j]
				if c.Sign() == 0 {
					continue
				}
				cRed := new(big.Int).Mod(c, big.NewInt(groupN)).Int64()
				if cRed == 0 {
					continue
				}
				Q = ecAddFp(Q, ecScalarMulFp(cRed, pts[k], 0, p), 0, p)
			}
			ord, okO := ecPointOrderFp(Q, 0, bMod, p)
			if !okO {
				continue
			}
			scan.Orders = append(scan.Orders, PlaceReductionOrder{Prime: p, Direction: j, Order: ord})
			mrlDebugf("place-reduction p=%d direction=%d order=%d", p, j, ord)
			if ord <= 1 {
				continue // identity at this prime: no order information
			}
			for _, prev := range collected[j] {
				if twoPrimeOrdersForceNonTorsion(prev.ord, prev.p, ord, p) {
					cross := placeReductionCrossOrbit(crf, lat, j)
					scan.Certificate = &MixedResidueCertificate{
						Status:     "non_elementary",
						Direction:  j,
						CrossOrbit: cross,
						PrimeP:     prev.p,
						PrimeQ:     p,
						OrderP:     prev.ord,
						OrderQ:     ord,
						Description: fmt.Sprintf(
							"the residue-lattice combination divisor C_%d (a Q-linear combination of the FULL residue divisors, cross-orbit=%v) was reduced place by place: by Trager Prop 5.3 (printed p.277) the places where the integrand has residue z_k are the places over the roots of the pole denominator where G - z_k*D' vanishes, and by p.278 there are as many of them as z_k's multiplicity in R(Z) (each found and counted at the prime). It reduces to a point of order %d in E(F_%d) and of order %d in E(F_%d) at the totally split good primes %d and %d; these orders are incompatible with any common finite torsion order (a torsion order's prime-to-p part is preserved under good reduction, Trager Ch.6), so C_%d is NON-TORSION. By Schultz's residue-lattice criterion the algebraic logarithmic part cannot be elementary.",
							j, cross, prev.ord, prev.p, ord, p, prev.p, p, j),
						PrimeOrders: append([]PlaceReductionOrder(nil), scan.Orders...),
						// Every hypothesis of Trager's criterion was checked above: the residues at
						// infinity are proved zero (deg C_j = 0), every place carrying a nonzero
						// residue was enumerated and counted against its multiplicity (p.278), and
						// both orders are of the same C_j reduced through primes of K_c (p.283).
						Proof: ResidueDivisorProofFullDivisor,
					}
					return scan
				}
			}
			collected[j] = append(collected[j], primeOrder{p: p, ord: ord})
		}
	}
	return scan
}

// placeReductionModel returns the genus-1 Weierstrass model of the monic binomial curve
// y^d = M(x) for d = 2 (y² = cubic, the sqrt-cubic model) or d = 3 (the cubic-radical models). The
// model builder is told the degree, because the cubic-radical models are wrong for a square root.
// ok=false is a decline: any other degree, a non-binomial or non-monic minimal polynomial, or a
// radicand no supported model covers.
func placeReductionModel(ext *AlgebraicExtension) (*genus1WeierstrassModel, bool) {
	if ext == nil || ext.MinimalPoly == nil {
		return nil, false
	}
	mp := ext.MinimalPoly
	d := mp.Degree()
	if d != 2 && d != 3 {
		return nil, false
	}
	M, okM := extensionRadicand(ext)
	if !okM || mp.Head == nil || mp.Head.Exp != d || mp.Head.Coeff == nil || !mp.Head.Coeff.IsOne() {
		return nil, false // not the monic binomial y^d − M(x) the radicand extraction and the model assume
	}
	model, okMod := buildGenus1WeierstrassModelForDegree(M, ext.BaseVar, d)
	if !okMod || model == nil {
		return nil, false
	}
	return model, true
}

// placeReductionModelAvailable reports whether the reduction has a model for ext: either the Q-model
// of placeReductionModel or, for a cubic radicand of degree exactly 3, the per-prime model of
// perPrimeCubicModel (Ferratica-37zj). It is only the cheap structural precondition; the
// per-prime model can still decline at every prime.
func placeReductionModelAvailable(ext *AlgebraicExtension) bool {
	if _, ok := placeReductionModel(ext); ok {
		return true
	}
	_, ok := placeReductionCubicRadicand(ext)
	return ok
}

// placeReductionModelPossibleForShape reports whether placeReductionModelAvailable can hold for SOME
// curve y^d = M(x) with M over Q, squarefree, of x-degree exactly degM (Ferratica-itcno).
// false is a proof that it holds for none, read off every success path of the two functions it
// calls (keep this in step with them and with buildGenus1WeierstrassModelForDegree):
//   - d = 2: buildGenus1WeierstrassModelForDegree(M, x, 2) has the one branch
//     weierstrassSqrtCubicModel, which needs every exponent of M at most 3 and a_3 != 0, so
//     deg M = 3. placeReductionCubicRadicand needs a cubic minimal polynomial (d = 3).
//   - d = 3: weierstrassDeg2Model needs deg M = 2; monicQuadraticSqrt needs M = (x^2+bx+c)^2,
//     never squarefree (it rejects every term of degree > 4: before the itcno review it checked
//     only degrees 5..8 and modeled x^9 + (x^2+1)^2 as a square); normalizeCubicLeadingCube and
//     placeReductionCubicRadicand need deg M = 3.
//   - any other d: placeReductionModel and placeReductionCubicRadicand both decline.
//
// true only means a model is possible; whether it exists depends on the coefficients (the depressed
// linear term of weierstrassSqrtCubicModel, a rational cube for the cubic Q-model).
func placeReductionModelPossibleForShape(d, degM int) bool {
	switch d {
	case 2:
		return degM == 3
	case 3:
		return degM == 2 || degM == 3
	default:
		return false
	}
}

// sqrtCubicModelImpossibleAtPositiveSigma reports whether NO substitution of positive integers for
// params gives the curve y^2 = M(x) a place-reduction model, for M of x-degree exactly 3 with
// coefficients in Q[params] (Ferratica-b0o0q). true is a proof; false says nothing.
//
// For a degree-2 extension the only model is weierstrassSqrtCubicModel (see
// placeReductionModelPossibleForShape). Write M = a3*x^3 + a2*x^2 + a1*x + a0. At a sigma that keeps
// deg M = 3 (the scan's G2) that function scales by a3, depresses, and succeeds exactly when
//
//	a1(sigma)*a3(sigma) - a2(sigma)^2/3 = 0,   i.e.   N(sigma) = 0,   N = 3*a1*a3 - a2^2,
//
// because substituting sigma is a ring homomorphism Q[params] -> Q, so the coefficients of the
// specialized radicand are the a_i(sigma). (Keep this in step with weierstrassSqrtCubicModel; the
// b0o0q test compares the two at every point of the scan's box.)
//
// N is a polynomial in the parameters alone. When it is nonzero and all its coefficients have one
// sign, every monomial takes that sign at a point with positive coordinates, so N has no zero
// there. That is the only case decided: a nonzero N with coefficients of both signs can vanish at
// integer points (3*a - 3*b at a = b), and those sigmas have the model.
//
// The reason string renders N for the decline message.
func sqrtCubicModelImpossibleAtPositiveSigma(M *polynomial.PolyMV, xVar string, params []string) (bool, string) {
	if M == nil || M.IsZero() || polyMVDegreeInVarLocal(M, xVar) != 3 {
		return false, ""
	}
	MPoly := polynomial.PolyMVToPolyOverField(M, xVar)
	if MPoly == nil || MPoly.Degree() != 3 {
		return false, ""
	}
	coeff := make([]*polynomial.RationalFunc, 4)
	for t := MPoly.Head; t != nil; t = t.Next {
		if t.Exp < 0 || t.Exp > 3 {
			return false, ""
		}
		coeff[t.Exp] = t.Coeff
	}
	for i := 1; i <= 3; i++ {
		if coeff[i] == nil {
			coeff[i] = polynomial.NewRationalConst(new(big.Rat))
		}
	}
	three := polynomial.NewRationalConst(big.NewRat(3, 1))
	nRF := three.Mul(coeff[1]).Mul(coeff[3]).Sub(coeff[2].Mul(coeff[2]))
	if nRF == nil || nRF.IsZero() || nRF.Num == nil || nRF.Den == nil || !nRF.Den.IsConstant() {
		return false, "" // N = 0 identically (every sigma has the model), or not a polynomial
	}
	isParam := make(map[string]bool, len(params))
	for _, name := range params {
		isParam[name] = true
	}
	for _, v := range collectPolyMVVars(nRF.Num) {
		if !isParam[v] {
			return false, "" // a symbol sigma does not substitute: nothing is known about N there
		}
	}
	sign := nRF.Den.Sign()
	if sign == 0 || !polyMVCoefficientsHaveOneSign(nRF.Num) {
		return false, ""
	}
	return true, fmt.Sprintf("3*a1*a3 - a2^2 = %s", nRF.String())
}

// polyMVCoefficientsHaveOneSign reports whether p is nonzero and its rational coefficients are all
// positive or all negative. PolyMV is canonical (one leaf per monomial, no zero coefficient), so the
// leaves are exactly the monomial coefficients.
func polyMVCoefficientsHaveOneSign(p *polynomial.PolyMV) bool {
	want := 0
	var walk func(q *polynomial.PolyMV) bool
	walk = func(q *polynomial.PolyMV) bool {
		if q == nil || q.IsZero() {
			return false
		}
		if q.IsConstant() {
			s := q.Const.Sign()
			if want == 0 {
				want = s
			}
			return s != 0 && s == want
		}
		for t := q.Head; t != nil; t = t.Next {
			if !walk(t.Coeff) {
				return false
			}
		}
		return true
	}
	return walk(p)
}

// placeReductionCubicRadicand returns the rational coefficients a_0..a_3 (index = exponent) of the
// radicand of the monic binomial curve y^3 = M(x) when deg M is EXACTLY 3, the shape perPrimeCubicModel
// handles. ok=false for every other shape (another extension degree, a non-binomial or non-monic
// minimal polynomial, a radicand not over Q or of another degree): degree-2 radicands keep the
// Q-models of buildGenus1WeierstrassModelForDegree.
func placeReductionCubicRadicand(ext *AlgebraicExtension) ([4]*big.Rat, bool) {
	var out [4]*big.Rat
	if ext == nil || ext.MinimalPoly == nil {
		return out, false
	}
	mp := ext.MinimalPoly
	if mp.Degree() != 3 || mp.Head == nil || mp.Head.Exp != 3 || mp.Head.Coeff == nil || !mp.Head.Coeff.IsOne() {
		return out, false
	}
	M, okM := extensionRadicand(ext)
	if !okM {
		return out, false
	}
	coeffs, okc := polyCoeffsOverQ(M, ext.BaseVar)
	if !okc {
		return out, false
	}
	for deg, c := range coeffs {
		if deg > 3 && c != nil && c.Sign() != 0 {
			return out, false
		}
	}
	for i := 0; i <= 3; i++ {
		if c := coeffs[i]; c != nil {
			out[i] = new(big.Rat).Set(c)
		} else {
			out[i] = new(big.Rat)
		}
	}
	if out[3].Sign() == 0 {
		return out, false
	}
	return out, true
}

// perPrimeCubicModel builds, at the single prime p, the g1ModelCubic Weierstrass model of
// y^3 = M(x) reduced mod p, for a radicand M = a_3 x^3 + a_2 x^2 + a_1 x + a_0 whose Q-model does
// not exist (no rational root, or a leading coefficient that is not a rational cube). The returned
// model's big.Rat fields hold the integer representatives in [0, p) of the F_p values, so ratModP
// and pointModP give the right values AT THIS PRIME; it must not be used at any other prime.
//
// Why a model per prime is sound. The scan uses the model only modulo p (curveB via ratModP and
// pointModP), and every combination divisor has degree 0. A birational map from the reduced curve
// to a Weierstrass curve is unique up to composition with an automorphism of the genus-1 curve
// E_p (a group automorphism composed with a translation); on a degree-0 divisor the translation
// contributes (sum of the coefficients) * t = 0, so the resulting point in E_p is determined up to
// a group isomorphism and its ORDER does not depend on the model or on the base point
// (Trager Ch.6: the order of the reduced divisor class is intrinsic to the reduced curve).
//
// The steps mirror normalizeCubicLeadingCube + monicCubicRationalRoot, done in F_p:
//   - a_3 mod p must be a nonzero cube s^3, and M_n = M/a_3 is monic; y = s*y_n (an isomorphism);
//   - M mod p must be squarefree (nonzero discriminant), else the reduced curve is singular;
//   - M_n needs a root rb in F_p; with M_n = x^3 + b2 x^2 + b1 x + b0, B = 3 rb + b2 and
//     C = 3 rb^2 + 2 b2 rb + b1 (C = M_n'(rb) != 0 as rb is a simple root), curveB = 16 C^2 (B^2 - 4C).
//
// ok=false skips the prime: a denominator divisible by p, a_3 not a cube, M singular, or no root.
// It is never a verdict. The smallest root and the smallest cube root are taken, so the model is
// deterministic; any other choice differs by an automorphism of E_p and gives the same orders.
func perPrimeCubicModel(a [4]*big.Rat, p int64) (*genus1WeierstrassModel, bool) {
	if p < 5 {
		return nil, false
	}
	var c [4]int64
	for i := range c {
		v, ok := ratModP(a[i], p)
		if !ok {
			return nil, false
		}
		c[i] = v
	}
	if c[3] == 0 {
		return nil, false // the degree of M drops mod p
	}
	// s with s^3 = a_3.
	s := int64(0)
	for t := int64(1); t < p; t++ {
		if modFp(modFp(t*t, p)*t, p) == c[3] {
			s = t
			break
		}
	}
	if s == 0 {
		return nil, false
	}
	inv, ok := modInverseFp(c[3], p)
	if !ok {
		return nil, false
	}
	b2, b1, b0 := modFp(c[2]*inv, p), modFp(c[1]*inv, p), modFp(c[0]*inv, p)
	// Squarefree mod p: the discriminant of x^3 + b2 x^2 + b1 x + b0 is
	// b2^2 b1^2 - 4 b1^3 - 4 b2^3 b0 - 27 b0^2 + 18 b2 b1 b0.
	mul := func(vs ...int64) int64 {
		acc := int64(1)
		for _, v := range vs {
			acc = modFp(acc*modFp(v, p), p)
		}
		return acc
	}
	disc := modFp(mul(b2, b2, b1, b1)-4*mul(b1, b1, b1)-4*mul(b2, b2, b2, b0)-27*mul(b0, b0)+18*mul(b2, b1, b0), p)
	if disc == 0 {
		return nil, false
	}
	rb := int64(-1)
	for x := int64(0); x < p; x++ {
		if modFp(mul(x, x, x)+mul(b2, x, x)+mul(b1, x)+b0, p) == 0 {
			rb = x
			break
		}
	}
	if rb < 0 {
		return nil, false
	}
	B := modFp(3*rb+b2, p)
	C := modFp(3*mul(rb, rb)+2*mul(b2, rb)+b1, p)
	if C == 0 {
		return nil, false // not reachable with disc != 0; the model needs C invertible
	}
	curveB := mul(16, C, C, modFp(mul(B, B)-4*C, p))
	return &genus1WeierstrassModel{
		kind:   g1ModelCubic,
		curveB: new(big.Rat).SetInt64(curveB),
		yScale: new(big.Rat).SetInt64(s),
		cr:     new(big.Rat).SetInt64(rb),
		cB:     new(big.Rat).SetInt64(B),
		cC:     new(big.Rat).SetInt64(C),
	}, true
}

// placeReductionAttempt is the record of one placeReductionFallback attempt: the scan (its orders
// are what the elementary-side construction of multi_place_generators.go gates on) and the
// infinity-residue proof the scan ran under.
type placeReductionAttempt struct {
	Scan         *placeReductionScan
	InfinityZero bool
}

// placeReductionAttemptFor runs the reduction scan under the same structural preconditions as
// placeReductionFallback and returns everything it computed. nil means the preconditions failed and
// nothing ran.
func placeReductionAttemptFor(
	latticeBundle *CommonResidueLatticeCertification,
	A *AlgebraicFunction,
	DPrime, den *polynomial.PolyOverField,
	f *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
	Rz *polynomial.PolyOverField,
) *placeReductionAttempt {
	if latticeBundle == nil || latticeBundle.Field == nil || latticeBundle.Lattice == nil ||
		latticeBundle.Field.Emb != nil || basis == nil {
		return nil
	}
	if !placeReductionModelAvailable(basis.Extension) {
		return nil
	}
	infinityZero := newInfinityResidueProbe(f, basis, D, field).provedNoNonzeroResidues()
	return &placeReductionAttempt{
		Scan: scanResidueDivisorReduction(
			latticeBundle.Field, latticeBundle.Lattice, A, DPrime, den, basis, Rz, infinityZero),
		InfinityZero: infinityZero,
	}
}

// placeReductionFallback is the call site's entry into the reduction from Phase D's decline. It
// tests the cheap structural preconditions BEFORE paying for the residues at infinity (deg+1
// norms), then hands the proved-zero flag to CertifyResidueLatticeNonTorsionByPlaceReduction.
func placeReductionFallback(
	latticeBundle *CommonResidueLatticeCertification,
	A *AlgebraicFunction,
	DPrime, den *polynomial.PolyOverField,
	f *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
	Rz *polynomial.PolyOverField,
) (*MixedResidueCertificate, bool) {
	attempt := placeReductionAttemptFor(latticeBundle, A, DPrime, den, f, basis, D, field, Rz)
	if attempt == nil || attempt.Scan == nil {
		return nil, false
	}
	return attempt.Scan.Certificate, attempt.Scan.Certificate != nil
}

// placeReductionCrossOrbit reports whether direction j couples residues from more than one orbit.
func placeReductionCrossOrbit(crf *CommonResidueField, lat *ResidueLattice, j int) bool {
	seen := map[int]bool{}
	for k := range crf.Roots {
		if lat.IntCoords[k][j].Sign() != 0 {
			seen[crf.Roots[k].OrbitIndex] = true
		}
	}
	return len(seen) > 1
}

// orbitMultiplicities returns, for each orbit factor of crf, its multiplicity in Rz (the number of
// places with that residue, Trager p.278). The multiplicity recorded when the common field was
// built is used when present; otherwise it is counted from Rz, which must then have rational
// coefficients. ok=false means the multiplicities are unknown or inconsistent — never "1".
func orbitMultiplicities(crf *CommonResidueField, Rz *polynomial.PolyOverField) ([]int, bool) {
	if crf == nil || len(crf.Factors) == 0 {
		return nil, false
	}
	if len(crf.OrbitMultiplicity) == len(crf.Factors) {
		out := append([]int(nil), crf.OrbitMultiplicity...)
		for _, m := range out {
			if m < 1 {
				return nil, false
			}
		}
		return out, true
	}
	out := make([]int, len(crf.Factors))
	for i, orb := range crf.Factors {
		m, ok := residueFactorMultiplicity(Rz, orb)
		if !ok || m < 1 {
			return nil, false
		}
		out[i] = m
	}
	return out, true
}

// residueFactorMultiplicity counts how many times the irreducible factor f occurs in Rz, up to a
// nonzero scalar. FactorUnivariateQ returns one entry per multiplicity, so the count is the number
// of entries associate to f. ok=false when Rz is not over Q or cannot be factored.
func residueFactorMultiplicity(Rz, f *polynomial.PolyOverField) (int, bool) {
	if Rz == nil || f == nil || f.Degree() < 1 || !polynomial.PolyOverFieldHasRationalCoeffs(Rz) {
		return 0, false
	}
	factors, err := polynomial.FactorUnivariateQ(Rz)
	if err != nil {
		return 0, false
	}
	count := 0
	for _, g := range factors {
		if g != nil && g.Degree() == f.Degree() && monicPolyOverFieldEqual(g, f) {
			count++
		}
	}
	return count, true
}

// residuePlacesMatchMultiplicity is the soundness guard for every path that represents the divisor
// of an orbit's residue by the K-rational places kResiduePlaces found. By Trager Ch.5 (printed
// p.278) an UNRAMIFIED orbit with multiplicity m in R(Z) has m places per root, so a K-place set
// of any other size is not the residue divisor and a torsion verdict computed from it tests the
// wrong divisor class (Ferratica-lbk5). Returns false only when a shortfall is PROVED:
//   - mult <= 0 means the multiplicity is unknown, and no claim is made;
//   - a place on a branch point (y = 0 on y^d = M) is ramified, its Norm contributes e copies of
//     one root, so the multiplicity is no longer a place count and no claim is made.
func residuePlacesMatchMultiplicity(places []kResiduePlace, mult int, kc *kArith) bool {
	if mult <= 0 || kc == nil {
		return true
	}
	for _, pl := range places {
		if pl.r == nil {
			return true
		}
		r := kc.red(pl.r)
		if r == nil || r.IsZero() {
			return true
		}
	}
	return len(places) == mult
}

// singleResiduePlaceCoversOrbit applies residuePlacesMatchMultiplicity with the multiplicity of the
// orbit factor read from Rz; an Rz over a nontrivial coefficient field, whose multiplicity cannot
// be counted here, makes no claim.
func singleResiduePlaceCoversOrbit(places []kResiduePlace, Rz, factor *polynomial.PolyOverField, kc *kArith) bool {
	mult, ok := residueFactorMultiplicity(Rz, factor)
	if !ok {
		mult = 0
	}
	return residuePlacesMatchMultiplicity(places, mult, kc)
}

// polyOverFieldCoeffsModP returns the coefficients of f indexed by exponent, each RationalFunc
// coefficient evaluated at assign modulo the prime. ok=false when a coefficient involves a
// variable not in assign, or its denominator vanishes mod p.
func polyOverFieldCoeffsModP(f *polynomial.PolyOverField, assign map[string]int64, p int64) ([]int64, bool) {
	deg := f.Degree()
	if deg < 0 {
		return []int64{0}, true
	}
	coeffs := make([]int64, deg+1)
	if f.Const != nil {
		c, ok := evalRationalFuncAtIntsModP(f.Const, assign, p)
		if !ok {
			return nil, false
		}
		coeffs[0] = c
	}
	for t := f.Head; t != nil; t = t.Next {
		if t.Exp < 0 || t.Exp > deg {
			return nil, false
		}
		c, ok := evalRationalFuncAtIntsModP(t.Coeff, assign, p)
		if !ok {
			return nil, false
		}
		coeffs[t.Exp] = c
	}
	return coeffs, true
}

// polyOverFieldCoeffVarsWithin reports whether every variable occurring in a coefficient of f is
// the one named.
func polyOverFieldCoeffVarsWithin(f *polynomial.PolyOverField, allowed string) bool {
	within := func(rf *polynomial.RationalFunc) bool {
		if rf == nil {
			return true
		}
		for _, v := range collectPolyMVVars(rf.Num) {
			if v != allowed {
				return false
			}
		}
		for _, v := range collectPolyMVVars(rf.Den) {
			if v != allowed {
				return false
			}
		}
		return true
	}
	if f == nil {
		return true
	}
	if !within(f.Const) {
		return false
	}
	for t := f.Head; t != nil; t = t.Next {
		if !within(t.Coeff) {
			return false
		}
	}
	return true
}
