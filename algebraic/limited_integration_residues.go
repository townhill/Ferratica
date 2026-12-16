package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// Residue obstruction for limited integration over an algebraic function field
// (Ferratica-3x01z).
//
// Problem (Bronstein (5.13), printed p.158): given a, w in F = K(x)[y]/(F(y)), decide whether
//
//	a = Dv + c·w  for some v in F and a constant c.
//
// This file decides the NEGATIVE answer from residues alone. Sources:
//
//   - Trager Ch.4, printed p.269 (`Trager/images/Chapter 4/page_268.png`): "the derivative of
//     any algebraic function has zero residue everywhere". So res_P(Dv dx) = 0 at every place P,
//     and a = Dv + c·w gives res_P(a dx) = c·res_P(w dx).
//   - Hermite reduction (Trager Ch.4 Thm 4.5 / Cor 4.6, printed p.270, `page_269.png`): the
//     remainder h of a has only simple poles in the finite plane, and a - h is a derivative, so
//     a dx and h dx have the same residues.
//   - Trager Ch.5 formula (7), printed p.276 (`Trager/images/Chapter 5/page_275.png`): the
//     residue polynomial R(z) = Res_X(Res_Y(Z·D'(X) - g(X,Y), F(X,Y)), D(X)) of a simple-pole
//     differential g/D dx, whose "roots are nonzero rational multiples of the residues" at the
//     places over the roots of D. R is computed by the same exact norm interpolation the log part
//     uses (computeResiduePolynomialWithRamification, with Schultz's eq (4.10) factor on the
//     ramified classes), so R(z) = λ·z^N exactly when every finite residue of a dx vanishes.
//
// The obstruction: let D_a and D_w be the pole denominators (in K[x]) of the Hermite remainders
// of a and w in the integral basis. Over a root of D_a that is not a root of D_w the remainder of
// w is integral, so res_P(w dx) = 0 and res_P(a dx) must vanish for EVERY c. When gcd(D_a, D_w)
// = 1 and R_a(z) has a nonzero root, some such place carries a nonzero residue of a dx, and
// (5.13) has no solution: for the primitive case that is Bronstein Thm 5.8.1's "p has no
// elementary integral over k(t)".
//
// What is NOT decided here: a shared pole support (the residues of a and w at the same place
// could cancel for one c; that needs per-place residues, not R alone), a residue polynomial
// whose coefficients are not constants (Trager's setting violated upstream), a degenerate R, or
// any error on the way. Each of those returns (false, why, nil) and the caller stays undecided.
// A positive answer is never produced here: when every finite residue of a vanishes the integral
// may still be obstructed at infinity or by a second-kind class, and that is for the search.

func init() {
	polynomial.RegisterAlgebraicLimitedIntegrationObstruction(limitedIntegrationResidueObstruction)
}

// limitedIntegrationResidueObstruction is the registered polynomial.AlgebraicLimitedIntegrationObstruction.
func limitedIntegrationResidueObstruction(aNum, aDen, wNum, wDen, minimalPoly *polynomial.PolyOverField, baseVar, extVar string, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (bool, string, error) {
	if aNum == nil || aDen == nil || wNum == nil || wDen == nil || minimalPoly == nil || baseVar == "" || extVar == "" || D == nil {
		return false, "missing inputs", nil
	}
	if aNum.IsZero() || aDen.IsZero() || wDen.IsZero() {
		return false, "zero numerator or denominator", nil
	}
	ext := NewAlgebraicExtension(minimalPoly, baseVar, extVar)
	if _, normalizes := planRadicalExponentNormalization(ext, D); normalizes {
		// integrateFromPolynomial integrates such a model on a normalized curve; the residue data
		// below is about THIS model's integral basis, which it does not build.
		return false, "the radical model is integrated on a normalized curve", nil
	}
	basis, err := ComputeIntegralBasis(ext)
	if err != nil || basis == nil {
		return false, fmt.Sprintf("no integral basis: %v", err), nil
	}
	a, err := rationalToAlgebraicFunction(aNum, aDen, ext)
	if err != nil {
		return false, fmt.Sprintf("a is not a field element: %v", err), nil
	}
	w, err := rationalToAlgebraicFunction(wNum, wDen, ext)
	if err != nil {
		return false, fmt.Sprintf("w is not a field element: %v", err), nil
	}

	// Hermite remainders: simple finite poles, same residues as a and w.
	_, ha, err := HermiteReduceWithField(a, basis, D, field)
	if err != nil {
		return false, fmt.Sprintf("Hermite reduction of a failed: %v", err), nil
	}
	_, hw, err := HermiteReduceWithField(w, basis, D, field)
	if err != nil {
		return false, fmt.Sprintf("Hermite reduction of w failed: %v", err), nil
	}
	denomA, A, err := finitePoleData(ha, basis, field)
	if err != nil {
		return false, fmt.Sprintf("pole data of a: %v", err), nil
	}
	if denomA == nil || denomA.Degree() < 1 {
		return false, "the Hermite remainder of a has no finite poles", nil
	}
	denomW, _, err := finitePoleData(hw, basis, field)
	if err != nil {
		return false, fmt.Sprintf("pole data of w: %v", err), nil
	}

	// D' of the FULL pole denominator: the residue at a place over a root of D_a is a nonzero
	// multiple of (A/D')(place) (formula (7), and eq (4.10) in Schultz for the ramified places).
	DPrime, err := D.DerivPolyOverField(denomA)
	if err != nil {
		return false, fmt.Sprintf("D' failed: %v", err), nil
	}
	if DPrime == nil || DPrime.IsZero() {
		return false, "D' is zero", nil
	}
	// The simple-pole precondition of formula (7): D_a squarefree.
	if sq, sqErr := polynomial.PolyGCD(denomA, DPrime); sqErr != nil || sq == nil || sq.Degree() > 0 {
		return false, fmt.Sprintf("the pole denominator %s of the Hermite remainder is not squarefree", denomA), nil
	}

	// The elimination target: the roots of D_a that are NOT roots of D_w. Over them the remainder
	// of w is integral, so res_P(w dx) = 0 and (5.13) needs res_P(a dx) = 0 for every c. The
	// resultant in formula (7) is multiplicative in its second argument, so restricting it to this
	// factor of D_a gives exactly the residues at those places. (A coordinate denominator may carry
	// a factor at which the FUNCTION has no pole, e.g. the radicand under a basis element that
	// vanishes there; such roots contribute the root 0 only, which is harmless either way.)
	target := denomA
	if denomW != nil && denomW.Degree() > 0 {
		g, gerr := polynomial.PolyGCD(denomA, denomW)
		if gerr != nil {
			return false, fmt.Sprintf("gcd of the pole denominators failed: %v", gerr), nil
		}
		if g != nil && g.Degree() > 0 {
			q, rem, derr := polynomial.PolyDivide(denomA, g)
			if derr != nil || q == nil || rem == nil || !rem.IsZero() {
				return false, fmt.Sprintf("cannot divide the pole denominator %s by the shared support %s", denomA, g), nil
			}
			target = q
			if field != nil {
				if target, err = reducePolyOverFieldInField(target, field); err != nil {
					return false, fmt.Sprintf("target reduction failed: %v", err), nil
				}
			}
			// D_a is squarefree, so D_a/g is coprime to g and hence to D_w.
			if chk, cerr := polynomial.PolyGCD(target, denomW); cerr != nil || chk == nil || chk.Degree() > 0 {
				return false, fmt.Sprintf("the target %s still shares support with %s", target, denomW), nil
			}
		}
	}
	if target == nil || target.Degree() < 1 {
		return false, fmt.Sprintf("every pole of a (%s) is a pole of w (%s); per-place residues are needed", denomA, denominatorText(denomW)), nil
	}

	// Trager's residue polynomial of a dx over the target. The ramification factor only rescales
	// the roots by a nonzero rational (eq (4.10)), and only "nonzero root or not" is read below,
	// so the unramified form (r = 1) is used for every place.
	Rz, err := residuePolynomialInterpolateCore(A, 1, DPrime, target, basis, extensionForResidueWork(A, basis), field)
	if err != nil {
		return false, fmt.Sprintf("residue polynomial of a failed: %v", err), nil
	}
	if Rz == nil || Rz.IsZero() {
		return false, "degenerate residue polynomial", nil
	}
	if badVar, bad := residuePolynomialNonConstantVar(Rz, baseVar, D, field); bad {
		return false, fmt.Sprintf("residue polynomial coefficients involve the non-constant %s", badVar), nil
	}
	if field != nil {
		Rz, err = reducePolyOverFieldInField(Rz, field)
		if err != nil {
			return false, fmt.Sprintf("residue polynomial reduction failed: %v", err), nil
		}
	}
	Rz = simplifyPolyOverFieldCoeffs(Rz)
	nonzero := residuePolynomialNonzeroExponents(Rz, field)
	if len(nonzero) < 2 {
		// R = λ·z^N: every finite residue of a dx is zero. Not an obstruction (and not a proof
		// of anything positive either).
		return false, fmt.Sprintf("every finite residue of a vanishes (R(z) = %s)", Rz), nil
	}
	why := fmt.Sprintf("the Hermite remainder of a has pole denominator %s and Trager's residue polynomial R(z) = %s over its factor %s (Ch.5 formula (7), printed p.276) has a nonzero root, so a dx has a nonzero residue at a finite place over a root of %s; the Hermite remainder of D(t) has pole denominator %s, coprime to that factor, so D(t) dx has residue 0 there; a derivative has residue 0 at every place (Trager Ch.4, printed p.269), hence a = Db + c·D(t) fails for every constant c",
		denomA, Rz, target, target, denominatorText(denomW))
	return true, why, nil
}

// finitePoleData writes the Hermite remainder h in the integral basis, h = (Σ A_i ω_i)/denom with
// denom ∈ K[x] the least common denominator of the coordinates, and returns denom and the
// numerator A = h·denom as an algebraic function. It is the pole analysis of integrateLogPartCore
// (log_part.go) restricted to function poles (D(x) = 1): the coordinate denominators are cancelled
// over the coefficient field before the LCM, and with algebraic constants present A is rebuilt from
// the reduced coordinates rather than by raw multiplication (see the comments there).
func finitePoleData(h *AlgebraicFunction, basis *IntegralBasis, field *polynomial.DifferentialField) (*polynomial.PolyOverField, *AlgebraicFunction, error) {
	if h == nil || h.Rep == nil || basis == nil || basis.Extension == nil {
		return nil, nil, fmt.Errorf("missing remainder or basis")
	}
	baseVar := basis.Extension.BaseVar
	coords, err := getCoordinates(h, basis, nil)
	if err != nil {
		return nil, nil, fmt.Errorf("coordinates: %w", err)
	}
	coords, err = normalizeCoordinatesOverField(coords, baseVar, field)
	if err != nil {
		return nil, nil, err
	}
	var denoms []*polynomial.PolyOverField
	for _, c := range coords {
		if c == nil || c.Den == nil || c.Den.IsOne() {
			continue
		}
		if kd, ok, kerr := polynomial.CancelledDenominatorModuloField(c, baseVar, field); kerr == nil && ok && kd != nil && !kd.IsZero() {
			denoms = append(denoms, kd)
			continue
		}
		d, derr := polyMVToPolyOverField(c.Den, baseVar)
		if derr != nil {
			return nil, nil, derr
		}
		denoms = append(denoms, d)
	}
	denomPoly, _ := polynomial.PolyLCMList(denoms)
	if denomPoly == nil {
		denomPoly = polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	}
	if field != nil {
		denomPoly, err = reducePolyOverFieldInField(denomPoly, field)
		if err != nil {
			return nil, nil, err
		}
	}
	if denomPoly.Degree() < 1 {
		return denomPoly, h, nil
	}
	var A *AlgebraicFunction
	if field != nil && field.HasAlgebraicConstants() {
		if scaled, serr := scaledIntegralBasisNumerator(coords, basis, denomPoly, field); serr == nil {
			A = scaled
		}
	}
	if A == nil {
		dMV, ok := denomPoly.ToPolyMVOK()
		if !ok {
			return nil, nil, fmt.Errorf("pole denominator %s is not a polynomial over the constant field", denomPoly)
		}
		A = h.Scale(polynomial.NewRationalFunc(dMV, polynomial.NewPolyConst(big.NewRat(1, 1))))
	}
	return denomPoly, A, nil
}

// residuePolynomialNonzeroExponents lists the exponents of R(z) whose coefficient is nonzero in the
// coefficient field (the constant term included). Two or more of them mean R has a nonzero root.
func residuePolynomialNonzeroExponents(Rz *polynomial.PolyOverField, field *polynomial.DifferentialField) []int {
	if Rz == nil {
		return nil
	}
	isZero := func(r *polynomial.RationalFunc) bool {
		if r == nil || r.IsZero() {
			return true
		}
		if field != nil {
			return polynomial.IsZeroInField(r, field)
		}
		return polynomial.IsZeroConstant(r)
	}
	seen := map[int]bool{}
	var exps []int
	if Rz.Const != nil && !isZero(Rz.Const) {
		seen[0] = true
		exps = append(exps, 0)
	}
	for t := Rz.Head; t != nil; t = t.Next {
		if t.Exp <= 0 || seen[t.Exp] || isZero(t.Coeff) {
			continue
		}
		seen[t.Exp] = true
		exps = append(exps, t.Exp)
	}
	return exps
}

func denominatorText(p *polynomial.PolyOverField) string {
	if p == nil || p.Degree() < 1 {
		return "1"
	}
	return p.String()
}
