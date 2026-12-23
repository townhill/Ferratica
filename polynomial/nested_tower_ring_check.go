package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// nested_tower_ring_check.go (Ferratica-6nbz4): an exact check of a result against its
// integrand in the tower RING, for the results of the legacy call on a nested tower.
//
// WHY. The legacy call (the algebraic core on K(y_{m-1})[y_m]) can return a correct answer that the
// service then reports as unverified. Measured on the reducible control
// sqrt(x^2+log(x)+2*x*sqrt(log(x)))/x: the core's own differentiation check passed and set only its
// trace label (algebraic.IntegrationResult.verifiedInCore, deliberately not exported), none of the
// exporting certificates applies on a curve whose base variable is algebraic, and the service's
// VerifyIntegrationResult skips every field with an algebraic extension ("algebraic extension requires
// reduction by minimal polynomial"). The public string certificate for nested towers covers towers
// that are FIELDS and declines this one, where y3^2 = (x+y2)^2.
//
// THE CHECK. With R = k(theta)[y_1..y_m]/(P_1..P_m) the tower ring and D its derivation
// (checkDerivationDescends), the claim is
//
//	D(G) + sum_i c_i*D(v_i)/v_i - f = 0   in R,
//
// for the rational part G, the log terms c_i*log(v_i) with constant c_i, and the integrand f. The left
// side E is formed with the formal derivation on fractions of polynomials. It is the image in R of
// that formal expression exactly when every denominator that occurs is a unit of R, so the check
// PROVES invertible (isTowerUnit, nested_tower_unit.go) the denominators of
// G and f and the numerator and denominator of every v_i; the denominators of the D(y_l) were proved
// units when the representation was built. The reduced denominator of E divides a product of those
// units, so it is a unit, and E = 0 in R exactly when the numerator of E has normal form zero.
//
// NO COMPONENT IS PICKED. R is isomorphic to k(theta)[Y]/(F) with F squarefree, a product of fields,
// one per irreducible factor of F (Lang, Algebra, Ch. II Thm 2.1 and Cor 2.2, printed pp.94-95). An
// identity in R holds in every one of them. For the control, R = K(y2)[y3]/(y3^2 - b^2) with
// b = x + y2 a unit, and the identity holds under both y3 -> b and y3 -> -b; the check never chooses.
// A zero divisor in a denominator fails the check instead of being divided by.
//
// SCOPE AND USE. Rational part plus log terms with constant rational-function coefficients; a root
// sum, an arctangent or an algebraic-number coefficient is not checked. The check only ever ADDS a
// certificate: a failure, or a result outside its scope, leaves the result exactly as it was.

// verifyResultInTowerRing reports whether res is proved, by the check above, to be an antiderivative
// of fNum/fDen in the tower ring. why names what stopped a check that did not pass.
func (rep *nestedTowerRepresentation) verifyResultInTowerRing(res *IntegrationResult, fNum, fDen *PolyOverField) (ok bool, why string) {
	if res == nil || !res.IsElementary {
		return false, "the result is not an elementary antiderivative"
	}
	if len(res.ExpLogParts) > 0 || len(res.RealLogParts) > 0 || len(res.ArctanParts) > 0 {
		return false, "the result has terms other than a rational part and logarithms"
	}
	D := rep.source.DerivOp
	f, err := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen)
	if err != nil {
		return false, "the integrand is not a fraction of polynomials"
	}
	num, den := res.RationalPartNum, res.RationalPartDen
	if num == nil {
		num = NewPolyOverFieldZero()
	}
	if den == nil {
		den = NewPolyOverFieldConst(rationalOne)
	}
	g, err := polyOverFieldFracToRationalFuncMultivariate(num, den)
	if err != nil {
		return false, "the rational part is not a fraction of polynomials"
	}
	if !rep.isTowerUnit(f.Den) || !rep.isTowerUnit(g.Den) {
		return false, "a denominator of the integrand or of the rational part is not a proved unit of the tower ring"
	}
	e := D.DerivRationalFunc(g).Sub(f)
	for _, lp := range res.LogParts {
		c, v, why := rep.constantLogTerm(lp)
		if why != "" {
			return false, why
		}
		if !rep.isTowerUnit(v.Num) || !rep.isTowerUnit(v.Den) {
			return false, "a logarithm's argument is not a proved unit of the tower ring"
		}
		e = e.Add(c.Mul(D.DerivRationalFunc(v)).Div(v))
	}
	if !rep.symbolsInTower(e.Num) {
		return false, "the difference involves a symbol outside the tower"
	}
	if !towerElemIsZero(rep.tower.fromPolyMV(e.Num)) {
		return false, "the derivative of the result differs from the integrand in the tower ring"
	}
	return true, ""
}

// constantLogTerm reads a log term c*log(v) with c a constant of the tower (D(c) = 0, no generator of
// the block in it) and v a nonzero fraction.
func (rep *nestedTowerRepresentation) constantLogTerm(lp LogPart) (c, v *RationalFunc, why string) {
	if lp.IsArctan || lp.HasAlgebraicCoeff() || lp.RootCoeffPoly != nil || lp.CoeffPoly == nil || lp.CoeffPoly.Degree() > 0 {
		return nil, nil, "a logarithmic term is a root sum or an arctangent, which this check does not cover"
	}
	c = coeffAtPolyOverField(lp.CoeffPoly, 0)
	if !rep.tower.freeOfGens(c.Num) || !rep.tower.freeOfGens(c.Den) || !rep.source.DerivOp.DerivRationalFunc(c).IsZero() {
		return nil, nil, "a logarithm's coefficient is not a constant"
	}
	v, err := polyOverFieldToRationalFuncMultivariate(lp.ArgPoly)
	if err != nil || v == nil || v.IsZero() {
		return nil, nil, "a logarithm's argument is not a nonzero fraction of polynomials"
	}
	return c, v, ""
}

// reducibilityWitness returns monic factors F_1, ..., F_r of F over k(theta) with r >= 2 and
// F = F_1*...*F_r, or nil. The factors come from the repository's exact factorizer over Q in all the
// symbols (sparse_factor.go; by Gauss's lemma a factorization of the cleared polynomial in
// Q[x, .., theta][Y] with factors of positive Y-degree is one over the fraction field), and the product
// is recomputed and compared with F here, so a non-nil answer is a PROOF that F is reducible and the
// tower is not a field. nil proves nothing: it covers an irreducible F and a factorizer that declined
// alike, and no caller may read it as "the tower is a field".
func (rep *nestedTowerRepresentation) reducibilityWitness() []*PolyOverField {
	whole, err := polyOverFieldToRationalFuncMultivariate(rep.minimalPoly)
	if err != nil || whole == nil || whole.IsZero() {
		return nil
	}
	if rep.irreducibleAtSomePoint() {
		return nil // no witness exists; the factorization below would only search for one at length
	}
	gens := newSpGens()
	sp, err := spFromPolyMV(whole.Num, gens)
	if err != nil {
		return nil
	}
	_, parts, err := spFactorize(sp, gens)
	if err != nil {
		return nil
	}
	var factors []*PolyOverField
	product := NewPolyOverFieldConst(rationalOne)
	for _, part := range parts {
		p, err := polyMVToPolyOverFieldByVar(spToPolyMV(part.poly, gens), rep.curveVar)
		if err != nil {
			return nil
		}
		if p.Degree() < 1 {
			continue // a factor of the cleared denominator, a unit of k(theta)
		}
		monic := polyOverFieldScaled(p, p.LeadingCoeff().Inv())
		for k := 0; k < part.mult; k++ {
			factors = append(factors, monic)
			product = product.Mul(monic)
		}
	}
	if len(factors) < 2 || !polyOverFieldCoefficientsEqual(product, rep.minimalPoly) {
		return nil
	}
	return factors
}

// irreducibleAtSomePoint reports whether F has an irreducible image at one of a few rational points
// where its coefficients are regular. F is monic in Y, so a factorization over k(theta) has factors
// with coefficients regular at such a point (Gauss's lemma over the local ring of the point, a unique
// factorization domain) and maps to a factorization of the image: an irreducible image shows that F
// has no proper factor. It is used ONLY to skip the search for a reducibility witness, which on an
// irreducible sextic took 40 s; nothing is certified or reported from it.
func (rep *nestedTowerRepresentation) irreducibleAtSomePoint() bool {
	vars := map[string]bool{}
	rep.curve.symbols(vars)
	symbols := make([]string, 0, len(vars))
	for v := range vars {
		symbols = append(symbols, v)
	}
	sort.Strings(symbols)
	y := NewPolyVar(rep.curveVar)
	for k := 0; k < nestedTowerUnitPoints; k++ {
		point := nestedTowerUnitPoint(symbols, k)
		image, pw, regular := NewPolyConst(new(big.Rat)), polyOne, true
		for j := 0; j <= rep.degree() && regular; j++ {
			c, ok := rationalFuncAt(coeffAtPolyOverField(rep.minimalPoly, j), point)
			if regular = ok; ok {
				image = image.Add(c.Num.Mul(pw))
				pw = pw.Mul(y)
			}
		}
		if !regular {
			continue
		}
		gens := newSpGens()
		sp, err := spFromPolyMV(image, gens)
		if err != nil {
			continue
		}
		if _, parts, err := spFactorize(sp, gens); err == nil && len(parts) == 1 && parts[0].mult == 1 {
			return true
		}
	}
	return false
}

// polyOverFieldScaled is c*p.
func polyOverFieldScaled(p *PolyOverField, c *RationalFunc) *PolyOverField {
	coeffs := make([]*RationalFunc, p.Degree()+1)
	for j := range coeffs {
		coeffs[j] = coeffAtPolyOverField(p, j).Mul(c)
	}
	return polyOverFieldFromCoeffs(p.Var, coeffs)
}

// polyOverFieldCoefficientsEqual compares two polynomials coefficient by coefficient, exactly.
func polyOverFieldCoefficientsEqual(a, b *PolyOverField) bool {
	n := a.Degree()
	if b.Degree() > n {
		n = b.Degree()
	}
	for j := 0; j <= n; j++ {
		if !coeffAtPolyOverField(a, j).Sub(coeffAtPolyOverField(b, j)).IsZero() {
			return false
		}
	}
	return true
}

// towerStructureNote says, for a trace, what is PROVED about the tower: reducible with the witness, or
// only that F is squarefree.
func (rep *nestedTowerRepresentation) towerStructureNote() string {
	factors := rep.reducibilityWitness()
	if len(factors) == 0 {
		return fmt.Sprintf("F = %s is squarefree (its derivative was proved a unit modulo F), so the tower ring is a product of fields; nothing further about its factorization was needed or proved here.",
			rep.minimalPoly.String())
	}
	parts := make([]string, len(factors))
	for i, f := range factors {
		parts[i] = "(" + f.String() + ")"
	}
	return fmt.Sprintf("The tower is REDUCIBLE: F = %s, checked by multiplying the factors out. The tower ring is the product of the %d fields k(%s)[%s]/(F_i) (Lang, Algebra, Ch. II Thm 2.1 and Cor 2.2), and the identity was proved in the ring, hence in every one of them.",
		strings.Join(parts, "*"), len(factors), rep.block.theta.Var, rep.curveVar)
}
