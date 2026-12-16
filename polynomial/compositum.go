package polynomial

import (
	"fmt"
	"math/big"
	"time"
)

// Phase B′ of implementation_plan_mixed_piece_residue_lattice_certificate.md: build the
// compositum of two number fields as a SINGLE simple extension via a primitive-element
// resultant, instead of iterated tower-norm factorization.
//
// Why: the tower builder's bottleneck is the repeated multi-level norm `computeTowerNorm`, whose
// degree climbs to ~(deg·dim) (≈216 for the mixed 2x3 corpus) with severe coefficient swell —
// it does not finish in 10+ minutes. A single ℚ-factorization of even a degree-144 polynomial
// takes ~5s, so replacing the iterated tower norm by ONE bivariate resultant per merge + ONE
// ℚ-factorization is the documented fix (van der Waerden / PARI rnfequation).
//
// Soundness: this is SELF-VERIFYING. For the chosen irreducible factor g of the resultant, the
// recovered embeddings α(θ), β(θ) are accepted only after checking p_α(α(θ)) ≡ 0 and
// p_β(β(θ)) ≡ 0 exactly in ℚ[θ]/(g). A bad primitive-element shift or a wrong factor fails the
// check and is rejected; the routine declines rather than returning an unverified field.
//
// Field arithmetic in L = ℚ[t]/(g) is done with plain ℚ-polynomials reduced mod g (lField):
// multiplication is ℚ-polynomial multiply + remainder, inversion is the extended Euclidean
// algorithm over ℚ. This avoids AlgebraicNumber's resultant/norm-based zero test, which makes
// the gcd inner loop blow up at moderate field degree.

// CompositumResult describes ℚ(α,β) presented as the simple extension ℚ[t]/(MinPoly), together
// with exact embeddings of the two source generators (as polynomials in t of degree < Degree).
type CompositumResult struct {
	MinPoly  *PolyOverField // minimal polynomial of the primitive element θ = β + c·α, in var "t"
	Degree   int            // [ℚ(α,β):ℚ] = deg(MinPoly)
	Shift    int            // the primitive-element shift c (θ = β + c·α)
	AlphaRep *PolyOverField // α as an element of ℚ[t]/(MinPoly)
	BetaRep  *PolyOverField // β as an element of ℚ[t]/(MinPoly)
}

// Compositum builds ℚ(α,β) as a simple extension, where α is a root of pAlpha and β a root of
// pBeta (both irreducible over ℚ with rational coefficients). It returns ok=false (a typed
// decline, never a guess) if no verified primitive element is found within the shift budget or
// the compositum degree exceeds dimBudget. The construction is exact and self-verified.
func Compositum(pAlpha, pBeta *PolyOverField, dimBudget int) (*CompositumResult, bool, error) {
	aCoef, _, okA := rationalCoeffsByDegree(pAlpha)
	bCoef, n, okB := rationalCoeffsByDegree(pBeta)
	if !okA || !okB {
		return nil, false, fmt.Errorf("Compositum: non-rational coefficient in a minimal polynomial")
	}
	m := pAlpha.Degree()
	if m < 1 || n < 1 {
		return nil, false, fmt.Errorf("Compositum: minimal polynomials must have degree ≥ 1")
	}
	if dimBudget < 1 || m > dimBudget/n {
		return nil, false, nil
	}
	pAlphaE := RenameMainVarPolyOverField(pAlpha, "e") // elimination variable (alphabetically < "x")

	const maxShift = 12
	for c := 1; c <= maxShift; c++ {
		// qsub(e) = pBeta(x − c·e), a polynomial in e with coefficients in ℚ[x].
		qsub := buildShiftedPoly(bCoef, c)
		resRaw, err := Resultant(pAlphaE, qsub)
		if err != nil {
			return nil, false, fmt.Errorf("Compositum: resultant: %w", err)
		}
		resCoef, okR := resultantUnivariateCoeffs(resRaw)
		if !okR {
			continue
		}
		res := ratCoeffsToPolyOverField(resCoef, "t")
		if res.Degree() != m*n {
			continue // c collapsed the degree: not a primitive-element shift, try another
		}
		// Need a squarefree resultant for c to be a good primitive-element shift.
		if !isSquarefreeOverQ(res) {
			continue
		}
		factors, err := FactorUnivariateQ(res)
		if err != nil {
			return nil, false, fmt.Errorf("Compositum: factor resultant: %w", err)
		}
		// Try larger-degree factors first: the full compositum is the maximal verified factor.
		for _, g := range sortFactorsDescDegree(factors) {
			if g.Degree() < 1 || g.Degree() > dimBudget {
				continue
			}
			L := &lField{g: g, tvar: "t"}
			alpha, ok := recoverAlphaInTheta(aCoef, bCoef, c, L)
			if !ok {
				continue
			}
			// β = θ − c·α.
			beta := L.reduce(L.theta().Sub(alpha.Mul(L.cst(big.NewRat(int64(c), 1)))))
			// Exact self-verification in ℚ[t]/(g).
			if !L.evalRat(aCoef, alpha).IsZero() {
				continue
			}
			if !L.evalRat(bCoef, beta).IsZero() {
				continue
			}
			return &CompositumResult{
				MinPoly:  g,
				Degree:   g.Degree(),
				Shift:    c,
				AlphaRep: alpha,
				BetaRep:  beta,
			}, true, nil
		}
	}
	return nil, false, nil // no verified primitive element within budget
}

// CompositumWithDeadline is retained for source compatibility. The deadline no
// longer selects a primitive-element presentation: exact dimension and downstream
// coefficient-work bounds govern the finite construction deterministically.
func CompositumWithDeadline(
	pAlpha, pBeta *PolyOverField,
	dimBudget int,
	deadline time.Time,
) (*CompositumResult, bool, error) {
	_ = deadline
	return Compositum(pAlpha, pBeta, dimBudget)
}

// buildShiftedPoly returns pBeta(x − c·e) as a PolyOverField in "e" with coefficients in ℚ[x].
func buildShiftedPoly(bCoef []*big.Rat, c int) *PolyOverField {
	negC := NewRationalConst(big.NewRat(int64(-c), 1))
	xRF := NewRationalFunc(NewPolyVar("x"), NewPolyConst(big.NewRat(1, 1)))
	base := NewPolyOverFieldMonomial("e", negC, 1).Add(NewPolyOverFieldConst(xRF)) // x − c·e

	acc := NewPolyOverFieldZero()
	powK := NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1)))
	for k := 0; k < len(bCoef); k++ {
		if k > 0 {
			powK = powK.Mul(base)
		}
		if bCoef[k] == nil || bCoef[k].Sign() == 0 {
			continue
		}
		acc = acc.Add(powK.Mul(NewPolyOverFieldConst(NewRationalConst(new(big.Rat).Set(bCoef[k])))))
	}
	return acc
}

// isSquarefreeOverQ reports whether p (rational coefficients) is squarefree over ℚ.
//
// The verdict is read off modular images first (squarefreeOverQByModularImages). The rational
// Euclidean gcd is kept only as the fallback for an input the modular route cannot decide: on one
// tower norm it took 62 s for coefficient swell alone (Ferratica-15kw1).
func isSquarefreeOverQ(p *PolyOverField) bool {
	dp, err := formalDerivativePolyOverFieldInVar(p, p.Var)
	if err != nil || dp == nil || dp.IsZero() {
		return false
	}
	if squarefree, decided := squarefreeOverQByModularImages(p, dp); decided {
		return squarefree
	}
	g, err := PolyGCD(p, dp)
	if err != nil || g == nil {
		return false
	}
	return g.Degree() == 0
}

// squarefreeOverQByModularImages decides whether gcd(p, dp) is constant from images modulo
// primes, where dp is the derivative of p. decided = false means no verdict; it is never a
// verdict of its own, and the caller must then compute the gcd exactly.
//
// Both verdicts are proofs (Brown 1971, Algorithm M, pp.490-491):
//   - squarefree: for a prime that divides neither leading coefficient, the gcd of the images has
//     degree at least deg gcd(p, dp) (p.490), so an image gcd of degree 0 proves the two coprime
//     (step (9)).
//   - not squarefree: the reconstructed candidate is accepted only after it divides both p and dp
//     exactly (steps (12)-(13)), and a common divisor of positive degree is a repeated factor.
func squarefreeOverQByModularImages(p, dp *PolyOverField) (squarefree, decided bool) {
	g, ok, err := polyGCDModularReconstruct(p, dp)
	if err != nil || !ok || g == nil || g.IsZero() {
		return false, false
	}
	return g.Degree() == 0, true
}

// recoverAlphaInTheta finds α as an element of L = ℚ[t]/(g) via the gcd
// gcd_L[y](pAlpha(y), pBeta(θ − c·y)) = (y − α). Returns ok=false if that gcd is not linear.
func recoverAlphaInTheta(aCoef, bCoef []*big.Rat, c int, L *lField) (*PolyOverField, bool) {
	// pAlpha(y) as a poly in y over L (constant coefficients).
	polyA := make([]*PolyOverField, len(aCoef))
	for i, a := range aCoef {
		polyA[i] = L.cst(a)
	}
	polyA = trimLPoly(polyA)
	// pBeta(θ − c·y) as a poly in y over L: Σ_k bCoef[k]·(θ − c·y)^k.
	base := []*PolyOverField{L.theta(), L.cst(big.NewRat(int64(-c), 1))} // θ + (−c)·y
	polyB := []*PolyOverField{L.zero()}
	powK := []*PolyOverField{L.one()}
	for k := 0; k < len(bCoef); k++ {
		if k > 0 {
			powK = L.mulPoly(powK, base)
		}
		if bCoef[k] == nil || bCoef[k].Sign() == 0 {
			continue
		}
		polyB = L.addPoly(polyB, L.scalePoly(powK, L.cst(bCoef[k])))
	}
	polyB = trimLPoly(polyB)

	gcdP := L.gcdPoly(polyA, polyB)
	if len(gcdP) != 2 { // must be linear: (lead)·y + const
		return nil, false
	}
	leadInv, ok := L.inv(gcdP[1])
	if !ok {
		return nil, false
	}
	// y − α  ⇒  α = −const/lead.
	alpha := L.mul(gcdP[0].Mul(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-1, 1)))), leadInv)
	return alpha, true
}

// ---- L = ℚ[t]/(g): field arithmetic with ℚ-polynomials reduced mod g ----

type lField struct {
	g    *PolyOverField
	tvar string
}

func (L *lField) zero() *PolyOverField { return NewPolyOverFieldZero() }
func (L *lField) one() *PolyOverField {
	return NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1)))
}
func (L *lField) theta() *PolyOverField {
	return NewPolyOverFieldMonomial(L.tvar, NewRationalConst(big.NewRat(1, 1)), 1)
}
func (L *lField) cst(r *big.Rat) *PolyOverField {
	if r == nil || r.Sign() == 0 {
		return NewPolyOverFieldZero()
	}
	return NewPolyOverFieldConst(NewRationalConst(new(big.Rat).Set(r)))
}
func (L *lField) reduce(p *PolyOverField) *PolyOverField {
	if p == nil || p.IsZero() {
		return NewPolyOverFieldZero()
	}
	_, r, err := PolyDivide(p, L.g)
	if err != nil || r == nil {
		return p
	}
	return r
}
func (L *lField) mul(a, b *PolyOverField) *PolyOverField { return L.reduce(a.Mul(b)) }
func (L *lField) inv(a *PolyOverField) (*PolyOverField, bool) {
	a = L.reduce(a)
	if a.IsZero() {
		return nil, false
	}
	inv, err := modularInversePoly(a, L.g)
	if err != nil || inv == nil {
		return nil, false
	}
	return L.reduce(inv), true
}

// evalRat evaluates a rational-coefficient polynomial (coeffs by degree) at θ ∈ L via Horner.
func (L *lField) evalRat(coef []*big.Rat, x *PolyOverField) *PolyOverField {
	acc := L.zero()
	for i := len(coef) - 1; i >= 0; i-- {
		acc = L.mul(acc, x)
		if coef[i] != nil && coef[i].Sign() != 0 {
			acc = acc.Add(L.cst(coef[i]))
		}
	}
	return L.reduce(acc)
}

// ---- polynomials in one variable y with coefficients in L (indexed by degree in y) ----

func trimLPoly(p []*PolyOverField) []*PolyOverField {
	i := len(p) - 1
	for i > 0 && (p[i] == nil || p[i].IsZero()) {
		i--
	}
	return p[:i+1]
}

func degLPoly(p []*PolyOverField) int {
	p = trimLPoly(p)
	if len(p) == 1 && (p[0] == nil || p[0].IsZero()) {
		return -1
	}
	return len(p) - 1
}

func (L *lField) addPoly(a, b []*PolyOverField) []*PolyOverField {
	nMax := len(a)
	if len(b) > nMax {
		nMax = len(b)
	}
	out := make([]*PolyOverField, nMax)
	for i := 0; i < nMax; i++ {
		var x, y *PolyOverField
		if i < len(a) && a[i] != nil {
			x = a[i]
		} else {
			x = L.zero()
		}
		if i < len(b) && b[i] != nil {
			y = b[i]
		} else {
			y = L.zero()
		}
		out[i] = x.Add(y)
	}
	return trimLPoly(out)
}

func (L *lField) scalePoly(a []*PolyOverField, s *PolyOverField) []*PolyOverField {
	out := make([]*PolyOverField, len(a))
	for i, x := range a {
		if x == nil {
			out[i] = L.zero()
			continue
		}
		out[i] = L.mul(x, s)
	}
	return trimLPoly(out)
}

func (L *lField) mulPoly(a, b []*PolyOverField) []*PolyOverField {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	out := make([]*PolyOverField, len(a)+len(b)-1)
	for i := range out {
		out[i] = L.zero()
	}
	for i, x := range a {
		if x == nil || x.IsZero() {
			continue
		}
		for j, y := range b {
			if y == nil || y.IsZero() {
				continue
			}
			out[i+j] = out[i+j].Add(L.mul(x, y))
		}
	}
	return trimLPoly(out)
}

// gcdPoly computes a monic gcd of two polynomials over the field L (Euclidean algorithm).
func (L *lField) gcdPoly(a, b []*PolyOverField) []*PolyOverField {
	a = trimLPoly(a)
	b = trimLPoly(b)
	for degLPoly(b) >= 0 {
		r := L.remPoly(a, b)
		a, b = b, trimLPoly(r)
	}
	return L.monicPoly(a)
}

// remPoly returns a mod b (polynomial remainder over the field L).
func (L *lField) remPoly(a, b []*PolyOverField) []*PolyOverField {
	a = append([]*PolyOverField(nil), trimLPoly(a)...)
	b = trimLPoly(b)
	db := degLPoly(b)
	if db < 0 {
		return a
	}
	bLeadInv, ok := L.inv(b[db])
	if !ok {
		return a
	}
	for {
		da := degLPoly(a)
		if da < db {
			return trimLPoly(a)
		}
		factor := L.mul(a[da], bLeadInv)
		shift := da - db
		for j := 0; j <= db; j++ {
			a[j+shift] = a[j+shift].Sub(L.mul(factor, b[j]))
		}
		a = trimLPoly(a)
		if degLPoly(a) == da { // leading term failed to cancel: force it and bail to avoid a loop
			a[da] = L.zero()
			a = trimLPoly(a)
		}
	}
}

func (L *lField) monicPoly(a []*PolyOverField) []*PolyOverField {
	a = trimLPoly(a)
	d := degLPoly(a)
	if d < 0 {
		return a
	}
	inv, ok := L.inv(a[d])
	if !ok {
		return a
	}
	return L.scalePoly(a, inv)
}

// ---- resultant / coefficient plumbing ----

// resultantUnivariateCoeffs extracts the coefficients (by degree) of a univariate resultant.
// `Resultant` may return its answer collapsed into Const (Var==""), with the actual polynomial
// living inside the RationalFunc's PolyMV numerator; this normalizes both forms.
func resultantUnivariateCoeffs(res *PolyOverField) ([]*big.Rat, bool) {
	if res == nil {
		return []*big.Rat{new(big.Rat)}, true
	}
	if res.Var != "" {
		coef, _, ok := rationalCoeffsByDegree(res)
		return coef, ok
	}
	rf := res.Const
	if rf == nil || rf.Num == nil {
		return []*big.Rat{new(big.Rat)}, true
	}
	if rf.Den == nil || !rf.Den.IsConstant() || rf.Den.Const == nil || rf.Den.Const.Sign() == 0 {
		return nil, false
	}
	num, ok := polyMVUnivariateRatCoeffs(rf.Num)
	if !ok {
		return nil, false
	}
	invDen := new(big.Rat).Inv(rf.Den.Const)
	for i := range num {
		num[i] = new(big.Rat).Mul(num[i], invDen)
	}
	return num, true
}

// polyMVUnivariateRatCoeffs extracts rational coefficients (by degree) of a PolyMV that is
// univariate with rational-constant coefficients; ok=false otherwise.
func polyMVUnivariateRatCoeffs(p *PolyMV) ([]*big.Rat, bool) {
	if p == nil {
		return []*big.Rat{new(big.Rat)}, true
	}
	if p.Var == "" {
		c := new(big.Rat)
		if p.Const != nil {
			c.Set(p.Const)
		}
		return []*big.Rat{c}, true
	}
	deg := p.Degree()
	out := make([]*big.Rat, deg+1)
	for i := range out {
		out[i] = new(big.Rat)
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp < 0 || t.Exp > deg {
			return nil, false
		}
		if t.Coeff == nil || t.Coeff.Var != "" || t.Coeff.Const == nil {
			return nil, false // multivariate coefficient
		}
		out[t.Exp] = new(big.Rat).Set(t.Coeff.Const)
	}
	return out, true
}

// ratCoeffsToPolyOverField builds Σ coef[i]·var^i as a PolyOverField with rational coefficients.
func ratCoeffsToPolyOverField(coef []*big.Rat, varName string) *PolyOverField {
	acc := NewPolyOverFieldZero()
	for i, c := range coef {
		if c == nil || c.Sign() == 0 {
			continue
		}
		rc := NewRationalConst(new(big.Rat).Set(c))
		if i == 0 {
			acc = acc.Add(NewPolyOverFieldConst(rc))
		} else {
			acc = acc.Add(NewPolyOverFieldMonomial(varName, rc, i))
		}
	}
	return acc
}

func sortFactorsDescDegree(factors []*PolyOverField) []*PolyOverField {
	out := append([]*PolyOverField(nil), factors...)
	for i := 1; i < len(out); i++ {
		for j := i; j > 0 && out[j-1].Degree() < out[j].Degree(); j-- {
			out[j-1], out[j] = out[j], out[j-1]
		}
	}
	return out
}
