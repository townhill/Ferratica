package polynomial

import (
	"errors"
	"fmt"
	"math/big"
)

// Squarefree factorization and partial fractions over K = Q(i)(params) (Ferratica-klwpd).
//
// THE DEFECT. Hermite reduction and the Rothstein-Trager construction need the SQUAREFREE
// FACTORIZATION of the denominator, and the core computes it (and every gcd behind it) with the
// imaginary unit as a FREE symbol. A multiplicity that exists only modulo i^2+1 is then invisible:
//
//	a (1 + i u) (1 + u^2)  =  a * i * (u - i)^2 * (u + i)  over K = Q(i)(a),
//
// but as a polynomial in the indeterminate i the three factors (1+iu), (1+u^2) are pairwise
// coprime and the product is squarefree. The Hermite step then leaves a double pole in the
// remainder, the residue polynomial R(z) acquires roots z = 0 whose logarithm argument is 0
// (a multiple of i^2+1), and the root sum printed for (1+i*x^3)/(1+x^6) or
// sqrt(x)/((1+i*x)*(1+x^2)) is degenerate. The same thing happens when a numerator shares a factor
// with the denominator only modulo i^2+1 (the lowest-terms defect that
// integrate_imaginary_constant_cancel.go repairs for algebraic integrands).
//
// THE MATHEMATICS. Let K be the coefficient field (Q(i)(params)) and R = N/D in K(x) with D != 0.
//
//  1. Lowest terms: g = gcd_K(N, D) in K[x] (Euclid over K, i.e. modulo i^2+1); replace N, D by
//     N/g, D/g. This does not change R.
//  2. Division with remainder in K[x]: N = P*D + S, deg S < deg D.
//  3. Squarefree factorization OVER K (Yun's algorithm with every gcd taken in K[x]; Bronstein,
//     Symbolic Integration I, section 1.7, Definition 1.7.2 and Lemma 1.7.2, pp.28-31; Musser /
//     Yun, ibid. p.29 and p.32): the monic D = prod_k D_k^k with each D_k squarefree and the D_k
//     pairwise coprime in K[x].
//  4. Chinese remainder / partial fractions (Bronstein section 2.2, "Partial fraction
//     decomposition", and Hermite reduction section 2.3, which is built on exactly this
//     decomposition; Trager Ch.4 runs the same step on the integral-basis coefficients): with
//     E_k = D_k^k, Q_k = D/E_k and v_k = Q_k^{-1} mod E_k (extended Euclid in K[x]; Q_k and E_k are
//     coprime because the D_l are), a_k = S * v_k mod E_k satisfies
//
//     S/D = sum_k a_k / E_k,   deg a_k < deg E_k,
//
//     since sum_k a_k Q_k = S (mod E_l) for every l and both sides have degree < deg D.
//
// By linearity of the integral, the integral of R is the integral of P plus the integrals of the
// pieces a_k/E_k. Each piece has a pure-power denominator whose base D_k is squarefree over K, and
// a_k is coprime to D_k over K (a_k = S v_k mod E_k with v_k a unit mod E_k, and gcd(S, D) = 1 by
// step 1). Both properties transfer to the free-i view:
//
//	Res_x(D_k, D_k') and Res_x(D_k, a_k) are nonzero elements of K, hence nonzero polynomials in i
//	(a nonzero residue modulo i^2+1 is not the zero polynomial),
//
// so D_k is squarefree and coprime to a_k with i an indeterminate as well. The core's ordinary
// Hermite step and Rothstein-Trager residue polynomial are therefore correct on each piece, and
// the residue polynomial of a piece has nonzero leading and constant coefficient modulo i^2+1.
//
// REPRESENTATION. The power E_k must reach the core as the PRODUCT D_k * ... * D_k computed in the
// free polynomial ring, not as the canonical representative modulo i^2+1: (x-i)^3 canonicalizes to
// x^3 - 3i x^2 - 3x + i, which as a polynomial in the indeterminate i has no repeated factor.
// (This is also why reducing the denominator "to lowest terms" is not enough on its own: the
// canonical quotient of integrate_imaginary_constant_cancel.go forgets the multiplicity.)
//
// SCOPE AND SAFETY.
//   - Active only when the constant field contains sqrt(-1) AND the integrand mentions it AND the
//     K-structure differs from the free-i structure: the K-gcd of numerator and denominator has a
//     higher degree than the free gcd, or the K-gcd of D and D' has a higher degree than the free
//     gcd of D and D' (imaginaryDecompositionNeeded). Otherwise the ordinary code runs unchanged.
//   - The decomposition is certified before use: the pieces are recombined and the difference with
//     the integrand is checked to vanish modulo i^2+1 (certifyKDecomposition). Any error, a failed
//     certificate, or a piece the integrator cannot finish returns "not handled": the caller then
//     runs the ordinary code, exactly as before. Declining is not a proof of anything.
//   - CLAUDE.md section 7 override: degrees above imaginaryCancelMaxDegree decline (the
//     Euclidean algorithm over K(params)[x] swells with the degree). The correct version has no cap
//     and runs the same gcds under a bit-metered work budget (fieldWorkMeter).

// kArith is exact K[x] arithmetic over the algebraic constants of a field, here K = Q(i)(params):
// every result is reduced modulo the constants' relations (CanonicalizePolyOverFieldInConstantField),
// so a zero test is a literal zero test. integrate_constant_field_split.go uses it over any algebraic
// constants, with a work budget; a nil meter never declines.
type kArith struct {
	field   *DifferentialField
	baseVar string
	meter   *fieldWorkMeter
}

// newKArith returns the K[x] arithmetic of a field whose constants contain sqrt(-1), or nil.
// The arithmetic field carries the constant field of `field` and no extensions, so the
// base-variable polynomials are reduced by the constant relations only.
func newKArith(field *DifferentialField, baseVar string) *kArith {
	if field == nil || baseVar == "" || !constantFieldContainsImaginaryUnit(field) {
		return nil
	}
	af := NewDifferentialField(baseVar)
	af.ConstField = field.ConstField
	return &kArith{field: af, baseVar: baseVar}
}

func (k *kArith) canon(p *PolyOverField) (*PolyOverField, error) {
	if p == nil {
		return NewPolyOverFieldZero(), nil
	}
	return reducePolyOverFieldModuloFieldOpt(p, k.field, true, k.meter)
}

func (k *kArith) mul(a, b *PolyOverField) (*PolyOverField, error) { return k.canon(a.Mul(b)) }
func (k *kArith) sub(a, b *PolyOverField) (*PolyOverField, error) { return k.canon(a.Sub(b)) }
func (k *kArith) add(a, b *PolyOverField) (*PolyOverField, error) { return k.canon(a.Add(b)) }

// inv inverts a nonzero element of K(params): the canonical power-basis representative of 1/c.
func (k *kArith) inv(c *RationalFunc) (*RationalFunc, error) {
	if c == nil || c.IsZero() {
		return nil, errors.New("constant-field arithmetic: inverse of zero")
	}
	out, err := reduceRationalFuncModuloFieldOpt(c.Inv(), k.field, true, k.meter)
	if err != nil {
		return nil, err
	}
	if out == nil || out.IsZero() {
		return nil, errors.New("constant-field arithmetic: coefficient is not invertible modulo the relations")
	}
	return out, nil
}

// scale multiplies p by the constant c of K(params).
func (k *kArith) scale(p *PolyOverField, c *RationalFunc) (*PolyOverField, error) {
	return k.canon(p.Mul(NewPolyOverFieldConst(c)))
}

// monic returns p / lc(p) and lc(p).
func (k *kArith) monic(p *PolyOverField) (*PolyOverField, *RationalFunc, error) {
	lead := p.LeadingCoeff()
	leadInv, err := k.inv(lead)
	if err != nil {
		return nil, nil, err
	}
	m, err := k.scale(p, leadInv)
	return m, lead, err
}

// monicFraction writes num/den canonically modulo i^2+1 with a monic denominator: (num/lc(den)) /
// (den/lc(den)). ok = false when den is zero or a step fails.
func (k *kArith) monicFraction(num, den *PolyOverField) (*PolyOverField, *PolyOverField, bool) {
	if num == nil || den == nil {
		return nil, nil, false
	}
	n, err := k.canon(num)
	if err != nil {
		return nil, nil, false
	}
	d, err := k.canon(den)
	if err != nil || d.IsZero() {
		return nil, nil, false
	}
	dm, lead, err := k.monic(d)
	if err != nil {
		return nil, nil, false
	}
	leadInv, err := k.inv(lead)
	if err != nil {
		return nil, nil, false
	}
	nm, err := k.scale(n, leadInv)
	if err != nil {
		return nil, nil, false
	}
	return nm, dm, true
}

// divmod is Euclidean division in K[x].
func (k *kArith) divmod(a, b *PolyOverField) (q, r *PolyOverField, err error) {
	q, r, err = polyDivideModuloFieldMetered(a, b, k.field, k.meter)
	if err != nil {
		return nil, nil, err
	}
	if q == nil || r == nil {
		return nil, nil, errors.New("constant-field arithmetic: division returned nil")
	}
	return q, r, nil
}

// exactDiv divides a by b and fails unless the remainder is zero.
func (k *kArith) exactDiv(a, b *PolyOverField) (*PolyOverField, error) {
	q, r, err := k.divmod(a, b)
	if err != nil {
		return nil, err
	}
	if !r.IsZero() {
		return nil, errors.New("constant-field arithmetic: division is not exact")
	}
	return q, nil
}

// gcd is the monic gcd in K[x] (a nonzero constant gives 1).
func (k *kArith) gcd(a, b *PolyOverField) (*PolyOverField, error) {
	if a.IsZero() {
		return k.monicOrZero(b)
	}
	if b.IsZero() {
		return k.monicOrZero(a)
	}
	return polyGCDModuloFieldMetered(a, b, k.field, k.meter)
}

func (k *kArith) monicOrZero(p *PolyOverField) (*PolyOverField, error) {
	if p.IsZero() {
		return NewPolyOverFieldZero(), nil
	}
	if p.Degree() == 0 {
		return NewPolyOverFieldConst(NewRationalOne()), nil
	}
	m, _, err := k.monic(p)
	return m, err
}

func (k *kArith) deriv(p *PolyOverField) (*PolyOverField, error) {
	d, err := p.Differentiate()
	if err != nil {
		return nil, err
	}
	return k.canon(d)
}

// pow is p^n reduced modulo i^2+1 (n >= 1).
func (k *kArith) pow(p *PolyOverField, n int) (*PolyOverField, error) {
	out := p
	var err error
	for j := 1; j < n; j++ {
		out, err = k.mul(out, p)
		if err != nil {
			return nil, err
		}
	}
	return out, nil
}

// freePow is p^n in the free polynomial ring, i an INDETERMINATE: the representation under which
// the multiplicity of the base survives for the core (see REPRESENTATION above).
func freePow(p *PolyOverField, n int) *PolyOverField {
	out := p
	for j := 1; j < n; j++ {
		out = out.Mul(p)
	}
	return out
}

// kSquarefreeLayer is one factor D_k^k of a squarefree factorization over K.
type kSquarefreeLayer struct {
	base *PolyOverField // D_k, monic, squarefree over K
	mult int            // k
}

// squarefreeLayers is Yun's algorithm for a monic a in K[x] with every gcd taken in K[x]
// (Bronstein, Symbolic Integration I, Yun's Squarefree, p.32): with b_1 = a / gcd(a, a'),
// d_1 = a'/gcd(a, a') - b_1', the layers are D_i = gcd(b_i, d_i), b_{i+1} = b_i / D_i,
// d_{i+1} = d_i / D_i - b_{i+1}'. The product of D_i^i is checked to equal a.
func (k *kArith) squarefreeLayers(a *PolyOverField) ([]kSquarefreeLayer, error) {
	da, err := k.deriv(a)
	if err != nil {
		return nil, err
	}
	c, err := k.gcd(a, da)
	if err != nil {
		return nil, err
	}
	w, err := k.exactDiv(a, c)
	if err != nil {
		return nil, err
	}
	y, err := k.exactDiv(da, c)
	if err != nil {
		return nil, err
	}
	var layers []kSquarefreeLayer
	for i := 1; w.Degree() > 0; i++ {
		if i > a.Degree()+1 {
			return nil, errors.New("constant-field squarefree factorization did not terminate")
		}
		dw, derr := k.deriv(w)
		if derr != nil {
			return nil, derr
		}
		z, zerr := k.sub(y, dw)
		if zerr != nil {
			return nil, zerr
		}
		g, gerr := k.gcd(w, z)
		if gerr != nil {
			return nil, gerr
		}
		if g.Degree() > 0 {
			layers = append(layers, kSquarefreeLayer{base: g, mult: i})
			if w, err = k.exactDiv(w, g); err != nil {
				return nil, err
			}
			if y, err = k.exactDiv(z, g); err != nil {
				return nil, err
			}
		} else {
			y = z
		}
	}
	// Certificate: the layers multiply back to a.
	prod := NewPolyOverFieldConst(NewRationalOne())
	for _, l := range layers {
		pw, perr := k.pow(l.base, l.mult)
		if perr != nil {
			return nil, perr
		}
		if prod, perr = k.mul(prod, pw); perr != nil {
			return nil, perr
		}
	}
	diff, err := k.sub(prod, a)
	if err != nil {
		return nil, err
	}
	if !diff.IsZero() {
		return nil, errors.New("constant-field squarefree factorization: layers do not multiply back")
	}
	return layers, nil
}

// invMod returns v in K[x] with v*q = 1 (mod e), by the extended Euclidean algorithm in K[x].
// q and e must be coprime and e non-constant.
func (k *kArith) invMod(q, e *PolyOverField) (*PolyOverField, error) {
	_, r1, err := k.divmod(q, e)
	if err != nil {
		return nil, err
	}
	r0 := e
	v0 := NewPolyOverFieldZero()
	v1 := NewPolyOverFieldConst(NewRationalOne())
	for step := 0; !r1.IsZero(); step++ {
		if step > e.Degree()+q.Degree()+4 {
			return nil, errors.New("constant-field extended Euclid did not terminate")
		}
		quo, r2, derr := k.divmod(r0, r1)
		if derr != nil {
			return nil, derr
		}
		qv, merr := k.mul(quo, v1)
		if merr != nil {
			return nil, merr
		}
		v2, serr := k.sub(v0, qv)
		if serr != nil {
			return nil, serr
		}
		r0, r1 = r1, r2
		v0, v1 = v1, v2
	}
	if r0.IsZero() || r0.Degree() != 0 {
		return nil, errors.New("constant-field partial fractions: factors are not coprime")
	}
	cInv, err := k.inv(r0.LeadingCoeff())
	if err != nil {
		return nil, err
	}
	v, err := k.scale(v0, cInv)
	if err != nil {
		return nil, err
	}
	_, v, err = k.divmod(v, e)
	return v, err
}

// kRationalPiece is a_k / D_k^k with the denominator in the FREE product form.
type kRationalPiece struct {
	num  *PolyOverField // a_k, canonical modulo i^2+1
	den  *PolyOverField // D_k * ... * D_k (k factors), free product
	base *PolyOverField // D_k
	mult int
}

// kRationalDecomposition is R = poly + sum_k pieces[k].num / pieces[k].den.
type kRationalDecomposition struct {
	poly   *PolyOverField
	pieces []kRationalPiece
}

// decomposeRationalOverK computes the decomposition of the module header for num/den in K(x)
// and certifies it (certifyKDecomposition).
func (k *kArith) decomposeRationalOverK(num0, den0 *PolyOverField) (*kRationalDecomposition, error) {
	num0, err := k.canon(num0)
	if err != nil {
		return nil, err
	}
	den0, err = k.canon(den0)
	if err != nil {
		return nil, err
	}
	if den0.IsZero() {
		return nil, errors.New("constant-field partial fractions: zero denominator")
	}
	if num0.IsZero() {
		return &kRationalDecomposition{poly: NewPolyOverFieldZero()}, nil
	}
	// 1. lowest terms over K
	g, err := k.gcd(num0, den0)
	if err != nil {
		return nil, err
	}
	numK, denK := num0, den0
	if g.Degree() > 0 {
		if numK, err = k.exactDiv(num0, g); err != nil {
			return nil, err
		}
		if denK, err = k.exactDiv(den0, g); err != nil {
			return nil, err
		}
	}
	// 2. division with remainder
	quo, rem, err := k.divmod(numK, denK)
	if err != nil {
		return nil, err
	}
	dec := &kRationalDecomposition{poly: quo}
	if rem.IsZero() {
		return dec, k.certifyKDecomposition(num0, den0, g, numK, denK, dec, nil)
	}
	// 3. squarefree factorization of the monic denominator over K
	denM, lead, err := k.monic(denK)
	if err != nil {
		return nil, err
	}
	leadInv, err := k.inv(lead)
	if err != nil {
		return nil, err
	}
	remM, err := k.scale(rem, leadInv)
	if err != nil {
		return nil, err
	}
	layers, err := k.squarefreeLayers(denM)
	if err != nil {
		return nil, err
	}
	if len(layers) == 0 {
		return nil, errors.New("constant-field partial fractions: constant denominator after division")
	}
	// 4. partial fractions by the Chinese remainder theorem
	cofactors := make([]*PolyOverField, len(layers))
	for idx, l := range layers {
		e, perr := k.pow(l.base, l.mult)
		if perr != nil {
			return nil, perr
		}
		qk, qerr := k.exactDiv(denM, e)
		if qerr != nil {
			return nil, qerr
		}
		cofactors[idx] = qk
		var ak *PolyOverField
		if len(layers) == 1 {
			ak = remM
		} else {
			vk, verr := k.invMod(qk, e)
			if verr != nil {
				return nil, verr
			}
			prod, merr := k.mul(remM, vk)
			if merr != nil {
				return nil, merr
			}
			_, ak, merr = k.divmod(prod, e)
			if merr != nil {
				return nil, merr
			}
		}
		if ak.IsZero() {
			continue
		}
		dec.pieces = append(dec.pieces, kRationalPiece{
			num: ak, den: freePow(l.base, l.mult), base: l.base, mult: l.mult,
		})
	}
	return dec, k.certifyKDecomposition(num0, den0, g, numK, denK, dec, cofactors)
}

// certifyKDecomposition checks, modulo i^2+1, that (i) the lowest-terms pair satisfies
// numK*g = num0 and denK*g = den0, and (ii) numK = P*denK + lc(denK) * sum_k a_k Q_k with Q_k =
// D / E_k, i.e. that the pieces recombine to the integrand.
func (k *kArith) certifyKDecomposition(
	num0, den0, g, numK, denK *PolyOverField,
	dec *kRationalDecomposition,
	cofactors []*PolyOverField,
) error {
	chk := func(a, b *PolyOverField) error {
		d, err := k.sub(a, b)
		if err != nil {
			return err
		}
		if !d.IsZero() {
			return errors.New("constant-field partial fractions: certificate failed")
		}
		return nil
	}
	ng, err := k.mul(numK, g)
	if err != nil {
		return err
	}
	if err = chk(ng, num0); err != nil {
		return err
	}
	dg, err := k.mul(denK, g)
	if err != nil {
		return err
	}
	if err = chk(dg, den0); err != nil {
		return err
	}
	// numK = P*denK + lead * sum a_k Q_k
	rhs, err := k.mul(dec.poly, denK)
	if err != nil {
		return err
	}
	if len(dec.pieces) > 0 {
		denM, lead, merr := k.monic(denK)
		if merr != nil {
			return merr
		}
		sum := NewPolyOverFieldZero()
		for _, p := range dec.pieces {
			e, perr := k.pow(p.base, p.mult)
			if perr != nil {
				return perr
			}
			qk, qerr := k.exactDiv(denM, e)
			if qerr != nil {
				return qerr
			}
			term, terr := k.mul(p.num, qk)
			if terr != nil {
				return terr
			}
			if sum, terr = k.add(sum, term); terr != nil {
				return terr
			}
		}
		scaled, serr := k.scale(sum, lead)
		if serr != nil {
			return serr
		}
		if rhs, err = k.add(rhs, scaled); err != nil {
			return err
		}
	}
	return chk(rhs, numK)
}

// polyOverFieldMentionsAny reports whether a coefficient of p depends on a variable in names.
func polyOverFieldMentionsAny(p *PolyOverField, names map[string]bool) bool {
	if p == nil {
		return false
	}
	has := func(rf *RationalFunc) bool {
		return rf != nil && (polyMVMentionsAny(rf.Num, names) || polyMVMentionsAny(rf.Den, names))
	}
	if has(p.Const) {
		return true
	}
	for t := p.Head; t != nil; t = t.Next {
		if has(t.Coeff) {
			return true
		}
	}
	return false
}

// imaginaryDecompositionNeeded reports whether the K-structure of num/den differs from the
// free-i structure the core will see: the gcd over K of numerator and denominator (lowest
// terms), or of the denominator and its derivative (squarefreeness), has a higher degree than the
// gcd computed with i an indeterminate. The K-gcds use the canonical representatives, the free
// gcds the integrand as presented. A free gcd that fails to compute counts as trivial.
func (k *kArith) imaginaryDecompositionNeeded(num, den *PolyOverField) (bool, error) {
	numK, err := k.canon(num)
	if err != nil {
		return false, err
	}
	denK, err := k.canon(den)
	if err != nil {
		return false, err
	}
	if numK.IsZero() || denK.IsZero() || denK.Degree() < 1 {
		return false, nil
	}
	// A leading coefficient that vanishes modulo i^2+1 (the Mobius image of sqrt(u)/((a+i*a*u)^(5/2)*
	// (1+u^2)) has the denominator (i^2+1)*a^2*D*v^4 - 2*i*a*D*v^2 + D, quadratic over K) makes the
	// free-i presentation claim the wrong degree: Hermite and Rothstein-Trager then work with spurious
	// poles at infinity. The K-presentation is needed whenever reduction changes a degree.
	if numK.Degree() != num.Degree() || denK.Degree() != den.Degree() {
		return true, nil
	}
	freeDeg := func(a, b *PolyOverField) int {
		g, gerr := PolyGCD(a, b)
		if gerr != nil || g == nil || g.IsZero() {
			return 0
		}
		return g.Degree()
	}
	dK, err := k.deriv(denK)
	if err != nil {
		return false, err
	}
	// Specialize, then certify: a parametric gcd modulo i^2+1 does not finish with eight parameters
	// ((c+d*x+...+i*x^6)/(a-b*x^4), RUBI's parameter i read as the imaginary unit). Under a
	// substitution of numbers for the parameters that keeps both leading coefficients nonzero, a
	// common factor g of degree d specializes to a common factor of degree d (lc(g) divides the
	// nonzero specialized leading coefficient), so deg gcd at the point >= deg of the generic gcd;
	// likewise a repeated factor of den stays repeated. A trivial gcd at the point therefore proves
	// the generic one trivial, and only a nontrivial one sends the check to the parametric gcd.
	coprimeAtPoint, squarefreeAtPoint := false, false
	if spec, atPoint, ok := k.specializeParameters(numK, denK, dK); ok {
		if g, gErr := atPoint.gcd(spec[0], spec[1]); gErr == nil && g.Degree() == 0 {
			coprimeAtPoint = true
		}
		if spec[2].IsZero() {
			squarefreeAtPoint = false
		} else if g, gErr := atPoint.gcd(spec[1], spec[2]); gErr == nil && g.Degree() == 0 {
			squarefreeAtPoint = true
		}
	}
	if !coprimeAtPoint {
		gK, gErr := k.gcd(numK, denK)
		if gErr != nil {
			return false, gErr
		}
		if gK.Degree() > freeDeg(num, den) {
			return true, nil
		}
	}
	if dK.IsZero() || squarefreeAtPoint {
		return false, nil
	}
	sK, err := k.gcd(denK, dK)
	if err != nil {
		return false, err
	}
	if sK.Degree() <= 0 {
		return false, nil
	}
	dF, err := den.Differentiate()
	if err != nil {
		return false, err
	}
	return sK.Degree() > freeDeg(den, dF), nil
}

// specializeParameters substitutes small primes for the parameters of K = Q(i)(params) in polys (all
// polynomials in the base variable) and returns the specializations, canonical modulo the specialized
// relations, with the arithmetic of the point. ok = false when there is no parameter, or when no tried
// point keeps every coefficient defined, every degree and every leading coefficient nonzero (the
// degree-preserving condition of imaginaryDecompositionNeeded).
func (k *kArith) specializeParameters(polys ...*PolyOverField) ([]*PolyOverField, *kArith, bool) {
	for attempt := 0; attempt < constantFieldPointAttempts(k.field); attempt++ {
		if pt, ok := constantFieldPointAt(attempt, k.baseVar, k.field, polys...); ok {
			return pt.polys, &kArith{field: pt.field, baseVar: k.baseVar}, true
		}
	}
	return nil, nil, false
}

// specializePolyOverFieldCoeffs substitutes the rational values of assign into every coefficient of p;
// ok = false when a coefficient denominator vanishes.
func specializePolyOverFieldCoeffs(p *PolyOverField, assign map[string]*big.Rat) (*PolyOverField, bool) {
	if p == nil {
		return nil, false
	}
	spec := func(c *RationalFunc) (*RationalFunc, bool) {
		if c == nil {
			return nil, true
		}
		den := substituteRatAssignmentPolyMV(c.Den, assign)
		if den == nil || den.IsZero() {
			return nil, false
		}
		return NewRationalFunc(substituteRatAssignmentPolyMV(c.Num, assign), den), true
	}
	out := &PolyOverField{Var: p.Var}
	var ok bool
	if out.Const, ok = spec(p.Const); !ok {
		return nil, false
	}
	var tail *TermOverField
	for t := p.Head; t != nil; t = t.Next {
		c, cOK := spec(t.Coeff)
		if !cOK {
			return nil, false
		}
		nt := &TermOverField{Coeff: c, Exp: t.Exp}
		if out.Head == nil {
			out.Head = nt
		} else {
			tail.Next = nt
		}
		tail = nt
	}
	return normalizePolyOverFieldInput(out), true
}

// tryIntegrateRationalOverImaginaryUnit integrates num/den in K(x) piece by piece when the
// squarefree structure over K = Q(i)(params) differs from the free-i one (see the header). The
// pieces are integrated by `integrate` (the ordinary base-case integrator without this step).
// ok = false means "not handled": the caller runs its ordinary code. Never a verdict.
func tryIntegrateRationalOverImaginaryUnit(
	fNum, fDen *PolyOverField,
	field *DifferentialField,
	tracer Tracer,
	integrate func(num, den *PolyOverField) (*IntegrationResult, error),
) (*IntegrationResult, bool) {
	if field == nil || field.BaseVar == "" || fNum == nil || fDen == nil || fNum.IsZero() || fDen.IsZero() {
		return nil, false
	}
	baseVar := field.BaseVar
	if fDen.Var != baseVar || fDen.Degree() < 1 ||
		fDen.Degree() > imaginaryCancelMaxDegree || fNum.Degree() > imaginaryCancelMaxDegree ||
		(fNum.Var != "" && fNum.Var != baseVar) {
		return nil, false
	}
	consts := constantFieldAlgebraicVariables(field)
	if len(consts) == 0 || !constantFieldContainsImaginaryUnit(field) ||
		(!polyOverFieldMentionsAny(fNum, consts) && !polyOverFieldMentionsAny(fDen, consts)) {
		return nil, false
	}
	k := newKArith(field, baseVar)
	if k == nil {
		return nil, false
	}
	needed, err := k.imaginaryDecompositionNeeded(fNum, fDen)
	if err != nil || !needed {
		return nil, false
	}
	dec, err := k.decomposeRationalOverK(fNum, fDen)
	if err != nil || dec == nil {
		return nil, false
	}
	var result *IntegrationResult
	if dec.poly != nil && !dec.poly.IsZero() {
		pr, perr := integratePolynomial(dec.poly, baseVar, field.DerivOp)
		if perr != nil || pr == nil {
			return nil, false
		}
		result = pr
	}
	for _, p := range dec.pieces {
		pr, perr := integrate(p.num, p.den)
		if perr != nil || pr == nil || !pr.IsElementary ||
			(pr.NonElementaryPart != nil && !pr.NonElementaryPart.IsZero()) {
			return nil, false
		}
		if result == nil {
			result = pr
		} else {
			result = combineIntegrationResults(result, pr)
		}
	}
	if result == nil {
		result = &IntegrationResult{
			RationalPartNum: NewPolyOverFieldZero(),
			RationalPartDen: NewPolyOverFieldConst(rationalOne),
			IsElementary:    true,
		}
	}
	if tracer != nil {
		tracer.AddStep("Squarefree partial fractions over Q(i)",
			"The constant field contains sqrt(-1), and the squarefree structure of the integrand over K = Q(i)(params) "+
				"(gcds taken in K[x], modulo i^2+1) differs from the one seen with i as an indeterminate. "+
				"The integrand is put into lowest terms over K, split as P + sum_k a_k/D_k^k with D = prod D_k^k "+
				"the squarefree factorization over K (Yun) and a_k by the Chinese remainder theorem "+
				"(Bronstein, Symbolic Integration I, sections 1.7, 2.2 and 2.3), the decomposition is certified modulo i^2+1, "+
				"and each piece (a squarefree base, coprime numerator) is integrated separately. Ferratica-klwpd.",
			fmt.Sprintf("%d piece(s), polynomial part: %v", len(dec.pieces), dec.poly != nil && !dec.poly.IsZero()))
	}
	return result, true
}

// ImaginaryUnitConstantFieldSpec returns a constant-field specification holding ONLY the imaginary
// unit of field's constants, or nil when field is nil or its constants do not contain sqrt(-1).
// A caller that integrates a rational image of an integrand of field (the genus-0 pullback of the
// algebraic package) passes it as the image field's ConstField so the base-case integrator knows
// that i^2 + 1 = 0; other algebraic constants stay indeterminates there, as before
// (Ferratica-klwpd).
func ImaginaryUnitConstantFieldSpec(field *DifferentialField) *ConstantFieldSpec {
	if field == nil || field.ConstField == nil {
		return nil
	}
	for _, ac := range field.ConstField.AlgebraicConstants {
		if ac == nil || ac.MinimalPoly == nil || !polyMVIsXSquaredPlusOne(ac.MinimalPoly) {
			continue
		}
		return &ConstantFieldSpec{AlgebraicConstants: []*AlgebraicNumber{ac}, ConstVar: ac.MinimalPoly.Var}
	}
	return nil
}

// integrateTangentPhaseOverImaginaryUnit is the tangent phase (integrateTangentExtensionPhase)
// for an integrand f(t) that mentions the imaginary unit, t = tan(operand) with D(t) = alpha(1+t^2),
// alpha a CONSTANT of the field (a number or a parameter, not necessarily a rational number).
// Integrate calls it as the FALLBACK of the change of monomial to the hyperexponential
// theta = (i-t)/(i+t) (integrateHypertangentOverImaginaryUnit): only when that route errors or
// reports a non-elementary result, which for a rational function of t with constant coefficients
// is the route giving up, never a fact about the integrand. Measured on the RUBI 4.3.2.1 rows with
// (a+i*a*tan)^n and (c+d*tan)^m: the hyperexponential route finishes about 40 rows in under a few
// seconds each where this one takes 5-20x longer, so this one must not run first.
// The phase rewrites int f dx = int f(t)/(alpha(1+t^2)) dt and integrates that rational function of
// t over K = Q(i)(params) with the squarefree/partial-fraction step of this file
// (tryIntegrateRationalOverImaginaryUnit). It is handled ONLY through that step: if the step does
// not apply (nothing to repair, a failed certificate, a piece the base case cannot finish) or any
// precondition fails, ok = false and the caller proceeds exactly as before (the phase declines).
//
// Why the phase declined: integrateTangentWithAlpha integrates over Q with i a free symbol, which
// made 1/(tan(x)-i) a root sum degenerate at i^2 = -1 (Ferratica-7fec); with the step the
// pieces have a squarefree base over K and a coprime numerator, so the free-i base-case code is
// correct on each. Only i may occur among the algebraic constants the integrand uses: any other
// algebraic constant is an indeterminate there, as before.
func integrateTangentPhaseOverImaginaryUnit(
	fNum, fDen *PolyOverField,
	field *DifferentialField,
	topExt *Extension,
	topVar string,
	tracer Tracer,
) (*IntegrationResult, bool) {
	if field == nil || topExt == nil || topExt.Type != ExtensionTan || topExt.Deriv == nil ||
		topVar == "" || !constantFieldContainsImaginaryUnit(field) {
		return nil, false
	}
	spec := ImaginaryUnitConstantFieldSpec(field)
	if spec == nil {
		return nil, false
	}
	for _, ac := range field.ConstField.AlgebraicConstants {
		if ac == nil || ac.MinimalPoly == nil || ac.MinimalPoly.Var == "" || ac.MinimalPoly.Var == spec.ConstVar {
			continue
		}
		if polyOverFieldDependsOnVar(fNum, ac.MinimalPoly.Var) || polyOverFieldDependsOnVar(fDen, ac.MinimalPoly.Var) {
			return nil, false
		}
	}
	// alpha = D(t)/(1+t^2) must be a constant of the field (D(alpha) = 0, free of t and of x).
	alpha := topExt.Deriv.Div(NewRationalFunc(createTSquaredPlusOnePolyMV(topVar), polyOne)).Simplify()
	if alpha == nil || alpha.IsZero() || rationalFuncDependsOnVar(alpha, topVar) ||
		(field.BaseVar != "" && rationalFuncDependsOnVar(alpha, field.BaseVar)) ||
		!IsConstantWithDerivation(alpha, field.DerivOp) {
		return nil, false
	}
	if !polyOverFieldCoeffsAreConstant(fNum, field.DerivOp) || !polyOverFieldCoeffsAreConstant(fDen, field.DerivOp) {
		return nil, false
	}
	newNum := fNum.Mul(NewPolyOverFieldConst(alpha.Inv()))
	newDen := fDen.Mul(createTSquaredPlusOne(topVar))
	if rat, ok := polyOverFieldFractionToRationalFuncCleared(newNum, newDen); ok {
		rat = rat.Simplify()
		newNum = convertPolyMVToPolyOverField(rat.Num, topVar)
		newDen = convertPolyMVToPolyOverField(rat.Den, topVar)
	}
	fieldT := NewDifferentialField(topVar)
	fieldT.ConstField = spec
	res, ok := tryIntegrateRationalOverImaginaryUnit(newNum, newDen, fieldT, tracer,
		func(num, den *PolyOverField) (*IntegrationResult, error) {
			return integrateBaseCaseOpt(num, den, fieldT, NoOpTracer{}, false)
		})
	if !ok || res == nil {
		return nil, false
	}
	if res.IsElementary && len(res.LogParts) > 0 {
		_ = ApplyRiobooSimplification(res, topVar)
	}
	if tracer != nil {
		tracer.AddStep("Tangent substitution over Q(i)",
			fmt.Sprintf("t = tan(...) with D(t) = alpha(1+t^2), alpha a constant: int f dx = int f(t)/(alpha(1+t^2)) dt, a rational function of t over K = Q(i)(params), "+
				"integrated with the squarefree partial fractions over K (Ferratica-klwpd, replacing the decline of Ferratica-7fec for integrands that mention i). alpha = %s.", alpha.String()), "")
	}
	return res, true
}
