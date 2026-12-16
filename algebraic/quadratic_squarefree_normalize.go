package algebraic

import (
	"ferratica/polynomial"
	"fmt"
	"math/big"
)

// normalizeQuadraticSquarefree rewrites a quadratic (simple radical) extension y^2 = f
// into an equivalent one y^2 = f_sf where f_sf has no square factors, by scaling y.
//
// If f = s^2 * f_sf in the base field, set y_old = s * y_new. Then K(x, y_old) and
// K(x, y_new) are the same function field, and elements/integrals can be transferred
// between the two representations by substituting y_old <-> s*y_new.
//
// Source: Trager/images/Appendix/page_287.png (Appendix A.2, "A Generalized Risch Algorithm"):
// we may assume y^n = P(...) where P has no factors of multiplicity >= n; for n=2,
// this means extracting square factors from the radicand.
//
// The radicand must also be a POLYNOMIAL. Trager Ch.2, printed p.246
// (Trager/images/Chapter 2/page-248.png), takes the defining polynomial "over K[x]" and monic,
// replacing y by ŷ = a·y otherwise, so that y is integral; every later stage relies on it (the
// integral basis starts from [1, y], the residues at infinity need a monic reciprocal model).
// For f = sNum²·kNum / (sDen²·kDen) with kDen non-constant the new generator is
// y_new = sDen·kDen·y_old/sNum, so y_new² = kNum·kDen: sqrt(2+5/x) has y² = (2x+5)/x and
// becomes y_new = x·y_old with y_new² = x(2x+5).
//
// D decides which extra variables may appear in f: symbolic constants (no derivation or a zero
// one) are part of the constant field K and are allowed; anything else (another tower
// generator) is not. With D == nil only the base variable is allowed.
func normalizeQuadraticSquarefree(ext *AlgebraicExtension, D *polynomial.DiffOperator) (scale *polynomial.RationalFunc, newExt *AlgebraicExtension, ok bool, err error) {
	if ext == nil || ext.MinimalPoly == nil {
		return nil, nil, false, nil
	}
	min := ext.MinimalPoly
	if min.Degree() != 2 || min.Head == nil || min.Head.Exp != 2 || min.Head.Coeff == nil || !min.Head.Coeff.IsOne() {
		return nil, nil, false, nil
	}
	// Only handle y^2 + c(x) = 0 (no linear term).
	if min.Head.Next != nil || min.Const == nil || min.Const.IsZero() {
		return nil, nil, false, nil
	}

	// f = -const term of y^2 - f = 0.
	f := min.Const.Neg().Simplify()

	// Require f in K(x): the base variable and symbolic constants only (no y, no other
	// generator of the tower).
	if f == nil || f.IsZero() {
		return nil, nil, false, nil
	}
	admissible := func(v string) bool {
		if v == ext.BaseVar {
			return true
		}
		if D == nil || v == ext.ExtVar {
			return false
		}
		deriv, has := D.VarDeriv[v]
		return !has || deriv == nil || deriv.IsZero()
	}
	for _, side := range []*polynomial.PolyMV{f.Num, f.Den} {
		for v := range polyMVVars(side) {
			if !admissible(v) {
				return nil, nil, false, nil
			}
		}
	}

	// Convert numerator/denominator to univariate polys in the base variable.
	num := polynomial.PolyMVToPolyOverField(f.Num, ext.BaseVar)
	den := polynomial.PolyMVToPolyOverField(f.Den, ext.BaseVar)
	if den.IsZero() {
		return nil, nil, false, fmt.Errorf("normalize quadratic: radicand denominator is zero")
	}

	sNum, kNum, err := splitSquareAndOddKernel(num)
	if err != nil {
		return nil, nil, false, err
	}
	sDen, kDen, err := splitSquareAndOddKernel(den)
	if err != nil {
		return nil, nil, false, err
	}

	// scale = sNum/sDen and f_sf = kNum/kDen when kDen is a constant; otherwise the odd
	// denominator kernel moves into the generator, scale = sNum/(sDen·kDen) and
	// f_sf = kNum·kDen, a polynomial (Trager Ch.2 p.246).
	//
	// Every conversion to a PolyMV goes through ToPolyMVOK and DECLINES (ok = false) when a
	// coefficient is not a polynomial in the parameters, instead of panicking as ToPolyMV does
	// (Ferratica-ol8n). splitSquareAndOddKernel already returns Q[params]-polynomial
	// pieces and their products stay polynomial, so this is a guard, not an expected branch: a
	// panic here would take the whole integration down for one unnormalizable radicand.
	var scaleNumP, scaleDenP, fsfNumP, fsfDenP *polynomial.PolyOverField
	if kDen.Degree() >= 1 {
		scaleNumP, scaleDenP = sNum, sDen.Mul(kDen)
		fsfNumP, fsfDenP = kNum.Mul(kDen), polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	} else {
		scaleNumP, scaleDenP = sNum, sDen
		fsfNumP, fsfDenP = kNum, kDen
	}
	scaleNumMV, okNS := scaleNumP.ToPolyMVOK()
	scaleDenMV, okDS := scaleDenP.ToPolyMVOK()
	fsfNumMV, okNF := fsfNumP.ToPolyMVOK()
	fsfDenMV, okDF := fsfDenP.ToPolyMVOK()
	if !okNS || !okDS || !okNF || !okDF {
		return nil, nil, false, nil
	}
	scale = polynomial.NewRationalFunc(scaleNumMV, scaleDenMV).Simplify()
	fsf := polynomial.NewRationalFunc(fsfNumMV, fsfDenMV).Simplify()
	if scale.IsZero() || fsf.IsZero() {
		return nil, nil, false, nil
	}
	if scale.IsOne() {
		return nil, nil, false, nil
	}

	y2 := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), 2)
	minNew := y2.Add(polynomial.NewPolyOverFieldConst(fsf.Neg()))
	newExt = NewAlgebraicExtension(minNew, ext.BaseVar, ext.ExtVar)
	return scale, newExt, true, nil
}

// quadraticConstantSubextensionRadicand reports whether the quadratic model y^2 = f hides a
// CONSTANT-FIELD extension: f = u*s(x)^2 with u free of the base variable (e.g. f = c*x^2, where
// y/x = sqrt(c) is a new constant). Trager's single-field algorithm assumes the coefficient field
// is the exact constant field of the function field, so such models are out of contract -- the
// correct function field is K(sqrt(u))(x) (genus 0 over extended constants) and the integral must
// be computed there (currently: by the polynomial-side degenerate handlers after a typed decline).
//
// This mirrors normalizeQuadraticSquarefree's extraction of f but WITHOUT its base-var-only
// variable gate: parametric coefficients are exactly the case that matters here (a numeric u is
// either a rational square, absorbed as a unit, or handled natively by the numeric routes).
func quadraticConstantSubextensionRadicand(ext *AlgebraicExtension) bool {
	if ext == nil || ext.MinimalPoly == nil {
		return false
	}
	min := ext.MinimalPoly
	if min.Degree() != 2 || min.Head == nil || min.Head.Exp != 2 || min.Head.Coeff == nil || !min.Head.Coeff.IsOne() {
		return false
	}
	// Only y^2 + c(x) = 0 (no linear term).
	if min.Head.Next != nil || min.Const == nil || min.Const.IsZero() {
		return false
	}

	// f = -const term of y^2 - f = 0.
	f := min.Const.Neg().Simplify()
	if f == nil || f.IsZero() {
		return false
	}

	// Deliberately no base-var-only variable gate here: parametric coefficients (e.g. "c" in
	// c*x^2) are exactly the case this detector must see.
	num := polynomial.PolyMVToPolyOverField(f.Num, ext.BaseVar)
	den := polynomial.PolyMVToPolyOverField(f.Den, ext.BaseVar)
	if den == nil || den.IsZero() {
		return false
	}

	// An x-free radicand entirely (deg_x == 0 on both num and den) is a pure constant
	// extension handled/declined elsewhere; leave its path unchanged here.
	if num.Degree() < 1 && den.Degree() < 1 {
		return false
	}

	sNum, kNum, err := splitSquareAndOddKernel(num)
	if err != nil {
		return false
	}
	sDen, kDen, err := splitSquareAndOddKernel(den)
	if err != nil {
		return false
	}

	// Constant subextension iff all x-dependence sits inside perfect squares (the odd
	// kernels are x-free) while at least one genuine square factor is present (so plain
	// x-free constants, already excluded above, don't spuriously match).
	return kNum.Degree() < 1 && kDen.Degree() < 1 && (sNum.Degree() >= 1 || sDen.Degree() >= 1)
}

func polyMVVars(p *polynomial.PolyMV) map[string]bool {
	vars := make(map[string]bool)
	var rec func(*polynomial.PolyMV)
	rec = func(q *polynomial.PolyMV) {
		if q == nil || q.IsZero() {
			return
		}
		if q.Var != "" {
			vars[q.Var] = true
		}
		for t := q.Head; t != nil; t = t.Next {
			rec(t.Coeff)
		}
	}
	rec(p)
	return vars
}

// splitSquareAndOddKernel returns (S, K) with p = S^2 * K EXACTLY, S the product of the layers'
// even halves, prod_{i>=2} A_i^floor(i/2), and K = c * prod_{i odd} A_i, where [c, A_1, ..., A_m]
// = Squarefree(p). Squarefree's identity p = c * prod A_i^i is exact (Ferratica-ol8n), and
// the constant c, the unit the layers leave over, is folded into K: only polynomial squares are
// extracted here, never a constant one. The old Squarefree returned c = 1 for (2x+1)^2 (x+3), so
// S = 4x+2, K = x+3 and S^2 K was 4p, wrong by the leftover unit 4; and for -(x-1)^2 (x-2) it lost
// the sign.
//
// Over Q(params) the pieces can have RATIONAL-FUNCTION coefficients even though p has polynomial
// ones: p = (a*x+1)^2 (x^3+1) has c = 1/a^2, so K = (x^3+1)/a^2, and an A_i may be x + 1/a. The
// callers need Q[params]-coefficient pieces (PolyMV cannot hold a denominator), so when either
// piece fails ToPolyMVOK they are renormalized over the polynomial ring Q[params], which is a UFD:
//
//	S := the primitive part of S0 over Q[params] (clear the coefficient denominators by their lcm,
//	     then divide by the content, the gcd of the coefficients),
//	K := p / S^2 by EXACT division in Q(params)[x].
//
// By Gauss's lemma (Lang, Algebra, GTM 211, Ch. IV Sec 2 Thm 2.1, p.181) a product of primitive
// polynomials is primitive, so S primitive with S^2 | p in Q(params)[x] and p in Q[params][x]
// forces K into Q[params][x]. For the example S = a*x+1 and K = x^3+1. An error, never a
// panic, is returned when the division is not exact or a piece still has a denominator.
// Pieces that are already Q[params]-polynomials are returned exactly as the identity above gives
// them, so every Q-coefficient result is unchanged.
func splitSquareAndOddKernel(p *polynomial.PolyOverField) (*polynomial.PolyOverField, *polynomial.PolyOverField, error) {
	if p == nil || p.IsZero() {
		one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
		return one, polynomial.NewPolyOverFieldZero(), nil
	}
	factors, err := polynomial.Squarefree(p)
	if err != nil {
		return nil, nil, err
	}

	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	square := one
	kernel := one

	// The unit c (Squarefree's element 0) stays in kernel (we only extract polynomial squares here).
	if len(factors) > 0 && factors[0] != nil && !factors[0].IsOne() {
		kernel = kernel.Mul(factors[0])
	}

	for i := 1; i < len(factors); i++ {
		fi := factors[i]
		if fi == nil || fi.IsOne() {
			continue
		}
		if i%2 == 1 {
			kernel = kernel.Mul(fi)
		}
		if i >= 2 {
			exp := i / 2
			pow := one
			for j := 0; j < exp; j++ {
				pow = pow.Mul(fi)
			}
			square = square.Mul(pow)
		}
	}

	if _, okS := square.ToPolyMVOK(); okS {
		if _, okK := kernel.ToPolyMVOK(); okK {
			return square, kernel, nil
		}
	}
	return renormalizeSquareAndKernelOverParameterRing(p, square)
}

// renormalizeSquareAndKernelOverParameterRing implements the Q[params] renormalization of
// splitSquareAndOddKernel (Ferratica-ol8n): S = primitive part of s0 over Q[params],
// K = p / S^2 exactly.
func renormalizeSquareAndKernelOverParameterRing(p, s0 *polynomial.PolyOverField) (*polynomial.PolyOverField, *polynomial.PolyOverField, error) {
	// Clear the denominators of s0's coefficients by their lcm. The coefficient denominators are
	// PolyMV in the parameters.
	lcm := polynomial.NewPolyConst(big.NewRat(1, 1))
	addDen := func(c *polynomial.RationalFunc) error {
		if c == nil || c.IsZero() || c.Den.IsOne() {
			return nil
		}
		g := polynomial.PolyMVGCD(lcm, c.Den)
		quo, err := polynomial.PolyMVExactDiv(c.Den, g)
		if err != nil {
			return fmt.Errorf("normalize quadratic: lcm of coefficient denominators: %w", err)
		}
		lcm = lcm.Mul(quo)
		return nil
	}
	if err := addDen(s0.Const); err != nil {
		return nil, nil, err
	}
	for t := s0.Head; t != nil; t = t.Next {
		if err := addDen(t.Coeff); err != nil {
			return nil, nil, err
		}
	}
	scaled := s0
	if !lcm.IsOne() {
		scaled = s0.Mul(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(lcm, polynomial.NewPolyConst(big.NewRat(1, 1)))))
	}
	if _, ok := scaled.ToPolyMVOK(); !ok {
		return nil, nil, fmt.Errorf("normalize quadratic: square part %v still has coefficient denominators after clearing them by their lcm", s0)
	}
	// PrimitivePart divides by Content, the gcd of the (now polynomial) coefficient numerators.
	S, err := scaled.PrimitivePart()
	if err != nil {
		return nil, nil, err
	}
	if _, ok := S.ToPolyMVOK(); !ok {
		return nil, nil, fmt.Errorf("normalize quadratic: primitive square part %v is not a polynomial in the parameters", S)
	}
	K, rem, err := polynomial.PolyDivide(p, S.Mul(S))
	if err != nil {
		return nil, nil, err
	}
	if rem != nil && !rem.IsZero() {
		return nil, nil, fmt.Errorf("normalize quadratic: square part %v does not divide the radicand %v exactly (remainder %v)", S, p, rem)
	}
	if _, ok := K.ToPolyMVOK(); !ok {
		return nil, nil, fmt.Errorf("normalize quadratic: kernel %v of radicand %v is not a polynomial in the parameters", K, p)
	}
	return S, K, nil
}

func powRationalFunc(r *polynomial.RationalFunc, n int) *polynomial.RationalFunc {
	if n <= 0 {
		return polynomial.NewRationalOne()
	}
	if n == 1 {
		return r
	}
	res := polynomial.NewRationalOne()
	base := r
	for n > 0 {
		if n&1 == 1 {
			res = res.Mul(base)
		}
		n >>= 1
		if n > 0 {
			base = base.Mul(base)
		}
	}
	return res
}

func scalePolyVar(p *polynomial.PolyOverField, scale *polynomial.RationalFunc) *polynomial.PolyOverField {
	if p == nil || p.IsZero() {
		return p
	}
	v := p.Var
	if v == "" {
		return p
	}
	res := polynomial.NewPolyOverFieldZero()
	if p.Const != nil && !p.Const.IsZero() {
		res = res.Add(polynomial.NewPolyOverFieldConst(p.Const))
	}
	for t := p.Head; t != nil; t = t.Next {
		c := t.Coeff
		if c == nil || c.IsZero() {
			continue
		}
		f := powRationalFunc(scale, t.Exp)
		res = res.Add(polynomial.NewPolyOverFieldMonomial(v, c.Mul(f), t.Exp))
	}
	return res
}
