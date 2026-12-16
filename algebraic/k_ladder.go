// algebraic/k_ladder.go
//
// K-divisor log-term construction for irreducible residue factors (plan R3.2 sub-target 2,
// the sound replacement for the spurious-zero gcd blocks).
//
// Setting: an irreducible factor P(z) of the residue polynomial R(z), with residues α (the
// roots of P) living at places above an irreducible denominator prime q(x). Working over
// K = Q[z]/(P), q acquires a K-rational root ρ(z) (Galois equivariance of the residue↔pole
// pairing; established by the R3.2 measurement), and the residue branch is the K-rational
// point (ρ, r) where gcd_y(F(ρ,y), A(ρ,y) − z·D'(ρ)) is linear with root r(z).
//
// The log term is then Σ_{P(α)=0} (α/l)·log u(x,y;α) where u ∈ L(l·∞ − l·P_z) over K for
// the smallest order l ≥ 1 — found by the same Riemann-Roch ladder as the rational R1.3
// case, with all linear algebra over K (exact arithmetic mod P via MultiplyInK/InvertInK)
// and the required zeros imposed through t-series coefficients of the candidates at the
// K-point (Newton iteration in K[[t]], t = x − ρ; the branch is unramified since F_y ≠ 0
// at (ρ, r)).
//
// SOUNDNESS: the emitted term is accepted ONLY after the exact trace verification
// (verifyLogPartDerivative) reproduces the reduced remainder h — the construction itself
// needs no global divisor pinning, because the verifier carries the proof. The Mazur bound
// does NOT apply over K (a number field), so the ladder limit is a BUDGET: exhaustion is an
// honest not-found (typed decline upstream), never a non-torsion certificate.
package algebraic

import (
	"fmt"
	"math/big"
	"os"

	"ferratica/polynomial"
)

// kArith bundles exact arithmetic in K = Q[z]/(P) on *polynomial.RationalFunc values whose
// only variable is zVar.
type kArith struct {
	P    *polynomial.PolyOverField
	zVar string

	// constField carries the represented coefficient field K when the caller has one, so the
	// pole denominator can be factored over K rather than Q. Optional: nil keeps the historic
	// Q-only behaviour for callers that have no algebraic constants.
	constField *polynomial.DifferentialField

	// residueFieldCoeffs marks the DESCENDED presentation, where an algebraic constant has been
	// eliminated in favour of the residue variable, so the pole denominator genuinely lives in
	// Q[z]/(P)[x] and must be factored there.
	//
	// This must be set explicitly and never inferred from "the denominator mentions z". That
	// inference is true in ordinary Q flows as well, and acting on it sends every such call
	// through FactorOverNumberField — measured as taking the algebraic suite from ~500s to its
	// 3600s timeout, plus a cmd regression.
	residueFieldCoeffs bool

	// eliminationWork, when set, meters the arithmetic (mul, add, sub and the elimination) and makes
	// kNullspaceBasis choose the sparsest pivot in each column (quadratic_torsion_parametric.go).
	// Over Q(params) this is the cost that grows without bound in the number of parameters. A spent
	// budget turns into the nil result every caller already treats as failure. nil keeps the
	// historic behaviour.
	eliminationWork *kWorkBudget
}

// chargeElimination deducts the cost of one product in the elimination, the product of the entries'
// term counts. ok=false when the budget is spent.
func (k *kArith) chargeElimination(a, b *polynomial.RationalFunc) bool {
	if k.eliminationWork == nil {
		return true
	}
	return k.eliminationWork.charge(kEntryTerms(a) * kEntryTerms(b))
}

// kEntryTerms is the total term count of a coefficient, numerator and denominator, at least 1.
func kEntryTerms(a *polynomial.RationalFunc) int {
	if a == nil {
		return 1
	}
	n, d := polynomial.RationalFuncTermCounts(a)
	if n+d < 1 {
		return 1
	}
	return n + d
}

func (k *kArith) red(a *polynomial.RationalFunc) *polynomial.RationalFunc {
	if a == nil {
		return polynomial.NewRationalZero()
	}
	if polyMVContainsVar(a.Den, k.zVar) {
		// constField bounds the CONSTANT's degree during the inversion. Without it, a P whose
		// coefficients live in K makes the multiplication matrix and the elimination accumulate
		// powers of K's generator without bound (Ferratica-0e20, gap G8).
		denInv, err := polynomial.InvertInK(
			polynomial.NewRationalFunc(a.Den, polynomial.NewPolyConst(big.NewRat(1, 1))), k.P, k.zVar,
			k.constField)
		if err != nil {
			return nil
		}
		numRF := polynomial.NewRationalFunc(a.Num, polynomial.NewPolyConst(big.NewRat(1, 1)))
		return polynomial.MultiplyInK(numRF, denInv, k.P, k.zVar)
	}
	// A z-polynomial of degree below deg(P), over a z-free denominator, is
	// already the unique power-basis representative of its residue class.
	// Re-entering MultiplyInK for such an element only reconstructs and GCD-
	// simplifies the same multivariate rational function.
	if degreeInVar(a.Num, k.zVar) < k.P.Degree() {
		return a
	}
	return polynomial.MultiplyInK(a, polynomial.NewRationalOne(), k.P, k.zVar)
}

func polyMVPowerBasisNumerators(
	p *polynomial.PolyMV,
	zVar string,
	d int,
) ([]*polynomial.PolyMV, bool) {
	if d < 1 {
		return nil, false
	}
	out := make([]*polynomial.PolyMV, d)
	for i := range out {
		out[i] = polynomial.NewPolyConst(big.NewRat(0, 1))
	}
	if p == nil || p.IsZero() {
		return out, true
	}
	if p.Var == "" {
		out[0] = p
		return out, true
	}
	if p.Const != nil && p.Const.Sign() != 0 {
		out[0] = polynomial.NewPolyConst(p.Const)
	}
	for term := p.Head; term != nil; term = term.Next {
		sub, ok := polyMVPowerBasisNumerators(term.Coeff, zVar, d)
		if !ok {
			return nil, false
		}
		if p.Var == zVar {
			for i, coeff := range sub {
				if coeff == nil || coeff.IsZero() {
					continue
				}
				target := i + term.Exp
				if target < 0 || target >= d {
					return nil, false
				}
				out[target] = out[target].Add(coeff)
			}
			continue
		}
		varPower := polynomial.NewPolyConst(big.NewRat(1, 1))
		varPoly := polynomial.NewPolyVar(p.Var)
		for i := 0; i < term.Exp; i++ {
			varPower = varPower.Mul(varPoly)
		}
		for i, coeff := range sub {
			if coeff == nil || coeff.IsZero() {
				continue
			}
			out[i] = out[i].Add(coeff.Mul(varPower))
		}
	}
	return out, true
}

func (k *kArith) powerBasisCoeffs(a *polynomial.RationalFunc) ([]*polynomial.RationalFunc, bool) {
	d := k.P.Degree()
	if a == nil || d < 1 || polyMVContainsVar(a.Den, k.zVar) ||
		degreeInVar(a.Num, k.zVar) >= d {
		return nil, false
	}
	out := make([]*polynomial.RationalFunc, d)
	for i := range out {
		out[i] = polynomial.NewRationalZero()
	}
	if !polyMVContainsVar(a.Num, k.zVar) {
		out[0] = a
		return out, true
	}
	numCoeffs, ok := polyMVPowerBasisNumerators(a.Num, k.zVar, d)
	if !ok {
		return nil, false
	}
	for i, numerator := range numCoeffs {
		if numerator == nil || numerator.IsZero() {
			continue
		}
		out[i] = polynomial.NewRationalFunc(numerator, a.Den)
	}
	return out, true
}

func (k *kArith) fromPowerBasisCoeffs(coeffs []*polynomial.RationalFunc) *polynomial.RationalFunc {
	out := polynomial.NewRationalZero()
	zPower := polynomial.NewRationalOne()
	z := polynomial.NewRationalFunc(
		polynomial.NewPolyVar(k.zVar),
		polynomial.NewPolyConst(big.NewRat(1, 1)),
	)
	for i, coeff := range coeffs {
		if coeff != nil && !coeff.IsZero() {
			out = out.Add(coeff.Mul(zPower))
		}
		if i+1 < len(coeffs) {
			zPower = zPower.Mul(z)
		}
	}
	return out
}

// mulPowerBasis multiplies two canonical power-basis representatives directly
// in Q(x)[z]/(P). It avoids first materializing a high-degree multivariate
// numerator only to decompose it again during modular reduction.
func (k *kArith) mulPowerBasis(a, b *polynomial.RationalFunc) (*polynomial.RationalFunc, bool) {
	ac, ok := k.powerBasisCoeffs(a)
	if !ok {
		return nil, false
	}
	bc, ok := k.powerBasisCoeffs(b)
	if !ok {
		return nil, false
	}
	d := k.P.Degree()
	product := make([]*polynomial.RationalFunc, 2*d-1)
	for i := range product {
		product[i] = polynomial.NewRationalZero()
	}
	for i, ai := range ac {
		if ai == nil || ai.IsZero() {
			continue
		}
		for j, bj := range bc {
			if bj == nil || bj.IsZero() {
				continue
			}
			product[i+j] = product[i+j].Add(ai.Mul(bj))
		}
	}

	pCoeffs := make([]*polynomial.RationalFunc, d+1)
	for i := range pCoeffs {
		pCoeffs[i] = polynomial.NewRationalZero()
	}
	if k.P.Const != nil {
		pCoeffs[0] = k.P.Const
	}
	for term := k.P.Head; term != nil; term = term.Next {
		if term.Exp < 0 || term.Exp > d {
			return nil, false
		}
		pCoeffs[term.Exp] = term.Coeff
	}
	if pCoeffs[d] == nil || pCoeffs[d].IsZero() {
		return nil, false
	}
	leadingInv := pCoeffs[d].Inv()
	for degree := len(product) - 1; degree >= d; degree-- {
		if product[degree] == nil || product[degree].IsZero() {
			continue
		}
		q := product[degree].Mul(leadingInv)
		shift := degree - d
		for i := 0; i < d; i++ {
			product[shift+i] = product[shift+i].Sub(q.Mul(pCoeffs[i]))
		}
		product[degree] = polynomial.NewRationalZero()
	}
	return k.fromPowerBasisCoeffs(product[:d]), true
}

func (k *kArith) mul(a, b *polynomial.RationalFunc) *polynomial.RationalFunc {
	if !k.chargeElimination(a, b) {
		return nil
	}
	if product, ok := k.mulPowerBasis(a, b); ok {
		return product
	}
	return k.red(a.Mul(b))
}

func (k *kArith) add(a, b *polynomial.RationalFunc) *polynomial.RationalFunc {
	if !k.chargeElimination(a, b) {
		return nil
	}
	return k.red(a.Add(b))
}

func (k *kArith) sub(a, b *polynomial.RationalFunc) *polynomial.RationalFunc {
	if !k.chargeElimination(a, b) {
		return nil
	}
	return k.red(a.Sub(b))
}

// kEliminationInversionWork caps ONE inversion in E = K[z]/(P) under an elimination budget, in the
// work units of polynomial.InvertInKWithWorkLimit (CLAUDE.md §7 guardrail, a cost limit and never a
// verdict). MEASURED: over the parametric torsion tests (RUBI 1.3.2 rows, Tate N = 5 and 7, the
// genus-2 family, the umy91 even quartics) 6069 inversions spend 1932 units in all, at most 143 in
// one. The inversion that hung coth(x)/sqrt(a+b*tanh(x)^2+c*tanh(x)^4) spends more than the whole
// 2^25 elimination budget; the cap, about 450 times the largest measured, declines it at once. The correct version needs no cap: it splits the orbit P over K
// first (here P = (a*z^2 - 1)*(4*(a+b+c)*z^2 - 1) is reducible) and takes the gcd by a
// fraction-free remainder sequence (Ferratica-jmueb).
const kEliminationInversionWork = 1 << 16

func (k *kArith) inv(a *polynomial.RationalFunc) (*polynomial.RationalFunc, error) {
	r := k.red(a)
	if r == nil || r.IsZero() {
		return nil, fmt.Errorf("kArith: inverting zero")
	}
	if k.eliminationWork == nil {
		return polynomial.InvertInK(r, k.P, k.zVar, k.constField)
	}
	// Over Q(params) the inversion is the multiplication-matrix solve over K, and its cost is not
	// bounded by the size of r: the leading coefficients of a remainder sequence over E[x] swell
	// step by step (Ferratica-r0v2w). It is charged to the same budget as the rest of the
	// arithmetic; a spent budget is the error every caller already treats as "not invertible here",
	// a decline and never a verdict.
	if k.eliminationWork.remaining <= 0 {
		return nil, fmt.Errorf("kArith: elimination work budget spent before an inversion")
	}
	var fields []*polynomial.DifferentialField
	if k.constField != nil {
		fields = append(fields, k.constField)
	}
	limit := min(k.eliminationWork.remaining, kEliminationInversionWork)
	inv, spent, err := polynomial.InvertInKWithWorkLimit(r, k.P, k.zVar, limit, fields...)
	k.eliminationWork.charge(spent)
	if err != nil {
		return nil, err
	}
	return inv, nil
}

func (k *kArith) isZero(a *polynomial.RationalFunc) bool {
	r := k.red(a)
	return r == nil || r.IsZero()
}

// kSeries is a truncated power series Σ c_i t^i with coefficients in K.
type kSeries []*polynomial.RationalFunc

func (k *kArith) seriesMul(a, b kSeries, terms int) kSeries {
	out := make(kSeries, terms)
	for i := range out {
		out[i] = polynomial.NewRationalZero()
	}
	for i, ai := range a {
		if i >= terms || ai == nil || ai.IsZero() {
			continue
		}
		for j, bj := range b {
			if i+j >= terms || bj == nil || bj.IsZero() {
				continue
			}
			out[i+j] = k.add(out[i+j], ai.Mul(bj))
		}
	}
	for i := range out {
		out[i] = k.red(out[i])
		if out[i] == nil {
			return nil
		}
	}
	return out
}

func (k *kArith) seriesAdd(a, b kSeries, terms int) kSeries {
	out := make(kSeries, terms)
	for i := range out {
		var x, y *polynomial.RationalFunc
		if i < len(a) {
			x = a[i]
		}
		if i < len(b) {
			y = b[i]
		}
		switch {
		case x == nil && y == nil:
			out[i] = polynomial.NewRationalZero()
		case x == nil:
			out[i] = y
		case y == nil:
			out[i] = x
		default:
			out[i] = k.add(x, y)
		}
	}
	return out
}

// seriesInv inverts a series with invertible constant term (geometric iteration).
func (k *kArith) seriesInv(a kSeries, terms int) (kSeries, error) {
	if len(a) == 0 || a[0] == nil || k.isZero(a[0]) {
		return nil, fmt.Errorf("kArith: series has non-invertible constant term")
	}
	c0Inv, err := k.inv(a[0])
	if err != nil {
		return nil, err
	}
	out := make(kSeries, terms)
	out[0] = c0Inv
	for i := 1; i < terms; i++ {
		// out[i] = -c0Inv * Σ_{j=1..i} a[j]*out[i-j]
		acc := polynomial.NewRationalZero()
		for j := 1; j <= i; j++ {
			var aj *polynomial.RationalFunc
			if j < len(a) {
				aj = a[j]
			}
			if aj == nil || aj.IsZero() || out[i-j] == nil {
				continue
			}
			acc = k.add(acc, aj.Mul(out[i-j]))
		}
		out[i] = k.mul(acc.Neg(), c0Inv)
		if out[i] == nil {
			return nil, fmt.Errorf("kArith: series inversion failed at term %d", i)
		}
	}
	return out, nil
}

// xPolyToSeriesAtRho expands a polynomial in xVar (rational coefficients; may already carry
// zVar) as a t-series at x = ρ + t: c(ρ+t) = Σ_i (Horner shift with K-arithmetic).
func (k *kArith) xPolyToSeriesAtRho(p *polynomial.PolyMV, xVar string, rho *polynomial.RationalFunc, terms int) (kSeries, error) {
	pof, err := polynomial.PolyMVToPolyOverFieldByVar(p, xVar)
	if err != nil {
		return nil, err
	}
	deg := pof.Degree()
	coeffs := make([]*polynomial.RationalFunc, deg+1)
	if pof.Const != nil && !pof.Const.IsZero() {
		coeffs[0] = pof.Const
	}
	for t := pof.Head; t != nil; t = t.Next {
		if t.Exp >= 0 && t.Exp <= deg {
			coeffs[t.Exp] = t.Coeff
		}
	}
	// Horner: out = ((c_deg)·(ρ+t) + c_{deg-1})·(ρ+t) + ...
	out := make(kSeries, terms)
	for i := range out {
		out[i] = polynomial.NewRationalZero()
	}
	for i := deg; i >= 0; i-- {
		// out = out*(ρ+t)
		next := make(kSeries, terms)
		for j := range next {
			next[j] = polynomial.NewRationalZero()
		}
		for j := 0; j < terms; j++ {
			if out[j] == nil || out[j].IsZero() {
				continue
			}
			next[j] = k.add(next[j], out[j].Mul(rho))
			if j+1 < terms {
				next[j+1] = k.add(next[j+1], out[j])
			}
		}
		out = next
		if coeffs[i] != nil && !coeffs[i].IsZero() {
			out[0] = k.add(out[0], coeffs[i])
		}
	}
	return out, nil
}

// rationalFuncToSeriesAtRho expands a rational function of xVar at x = ρ + t (the
// denominator must be a unit at ρ).
func (k *kArith) rationalFuncToSeriesAtRho(c *polynomial.RationalFunc, xVar string, rho *polynomial.RationalFunc, terms int) (kSeries, error) {
	if c == nil || c.IsZero() {
		out := make(kSeries, terms)
		for i := range out {
			out[i] = polynomial.NewRationalZero()
		}
		return out, nil
	}
	num, err := k.xPolyToSeriesAtRho(c.Num, xVar, rho, terms)
	if err != nil {
		return nil, err
	}
	if c.Den == nil || c.Den.IsOne() {
		return num, nil
	}
	den, err := k.xPolyToSeriesAtRho(c.Den, xVar, rho, terms)
	if err != nil {
		return nil, err
	}
	denInv, err := k.seriesInv(den, terms)
	if err != nil {
		return nil, err
	}
	return k.seriesMul(num, denInv, terms), nil
}

// kBranchSeries computes the y-series of the unramified K-rational branch (ρ, r) of
// F(x,y) = 0 by Newton iteration in K[[t]]: y(t) = r + y_1 t + ... with F(ρ+t, y(t)) = 0.
func kBranchSeries(
	F *polynomial.PolyOverField,
	xVar, yVar string,
	rho, r *polynomial.RationalFunc,
	k *kArith,
	terms int,
) (kSeries, error) {
	if terms < 1 {
		terms = 1
	}
	// Expand each y-coefficient of F as a t-series.
	type yTerm struct {
		exp    int
		series kSeries
	}
	var fTerms []yTerm
	if F.Const != nil && !F.Const.IsZero() {
		s, err := k.rationalFuncToSeriesAtRho(F.Const, xVar, rho, terms)
		if err != nil {
			return nil, err
		}
		fTerms = append(fTerms, yTerm{0, s})
	}
	maxYExp := 0
	for t := F.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		s, err := k.rationalFuncToSeriesAtRho(t.Coeff, xVar, rho, terms)
		if err != nil {
			return nil, err
		}
		fTerms = append(fTerms, yTerm{t.Exp, s})
		if t.Exp > maxYExp {
			maxYExp = t.Exp
		}
	}
	// F_y(ρ, r) for the Newton denominator.
	fyAtPoint := polynomial.NewRationalZero()
	for _, ft := range fTerms {
		if ft.exp == 0 {
			continue
		}
		// d/dy of c·y^e at y=r: e·c(ρ)·r^{e-1}
		c0 := ft.series[0]
		pow := polynomial.NewRationalOne()
		for i := 0; i < ft.exp-1; i++ {
			pow = k.mul(pow, r)
		}
		piece := k.mul(c0, pow)
		piece = k.mul(piece, polynomial.NewRationalConst(big.NewRat(int64(ft.exp), 1)))
		fyAtPoint = k.add(fyAtPoint, piece)
	}
	fyInv, err := k.inv(fyAtPoint)
	if err != nil {
		return nil, fmt.Errorf("kBranchSeries: branch is ramified or invalid (F_y = 0 at point): %w", err)
	}

	evalF := func(y kSeries) (kSeries, error) {
		// Σ c_e(t)·y(t)^e truncated.
		out := make(kSeries, terms)
		for i := range out {
			out[i] = polynomial.NewRationalZero()
		}
		// Precompute powers of y.
		pows := make([]kSeries, maxYExp+1)
		one := make(kSeries, terms)
		one[0] = polynomial.NewRationalOne()
		for i := 1; i < terms; i++ {
			one[i] = polynomial.NewRationalZero()
		}
		pows[0] = one
		for e := 1; e <= maxYExp; e++ {
			pows[e] = k.seriesMul(pows[e-1], y, terms)
			if pows[e] == nil {
				return nil, fmt.Errorf("kBranchSeries: series multiplication failed")
			}
		}
		for _, ft := range fTerms {
			out = k.seriesAdd(out, k.seriesMul(ft.series, pows[ft.exp], terms), terms)
		}
		return out, nil
	}

	y := make(kSeries, terms)
	y[0] = k.red(r)
	for i := 1; i < terms; i++ {
		y[i] = polynomial.NewRationalZero()
	}
	for n := 1; n < terms; n++ {
		res, err := evalF(y)
		if err != nil {
			return nil, err
		}
		// Residual must vanish to order n; the t^n coefficient determines y_n.
		for i := 0; i < n; i++ {
			if !k.isZero(res[i]) {
				return nil, fmt.Errorf("kBranchSeries: Newton residual nonzero at order %d", i)
			}
		}
		y[n] = k.mul(res[n].Neg(), fyInv)
		if y[n] == nil {
			return nil, fmt.Errorf("kBranchSeries: Newton step failed at order %d", n)
		}
	}
	return y, nil
}

// kEvalAlongBranch expands a function g (PolyOverField in yVar with x-rational, z-free or
// K-bearing coefficients) along the branch series at x = ρ + t.
func kEvalAlongBranch(
	g *polynomial.PolyOverField,
	xVar, yVar string,
	rho *polynomial.RationalFunc,
	ySeries kSeries,
	k *kArith,
	terms int,
) (kSeries, error) {
	out := make(kSeries, terms)
	for i := range out {
		out[i] = polynomial.NewRationalZero()
	}
	maxExp := 0
	type gTerm struct {
		exp    int
		series kSeries
	}
	var gTerms []gTerm
	if g.Const != nil && !g.Const.IsZero() {
		s, err := k.rationalFuncToSeriesAtRho(g.Const, xVar, rho, terms)
		if err != nil {
			return nil, err
		}
		gTerms = append(gTerms, gTerm{0, s})
	}
	for t := g.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		s, err := k.rationalFuncToSeriesAtRho(t.Coeff, xVar, rho, terms)
		if err != nil {
			return nil, err
		}
		gTerms = append(gTerms, gTerm{t.Exp, s})
		if t.Exp > maxExp {
			maxExp = t.Exp
		}
	}
	pows := make([]kSeries, maxExp+1)
	one := make(kSeries, terms)
	one[0] = polynomial.NewRationalOne()
	for i := 1; i < terms; i++ {
		one[i] = polynomial.NewRationalZero()
	}
	pows[0] = one
	for e := 1; e <= maxExp; e++ {
		pows[e] = k.seriesMul(pows[e-1], ySeries, terms)
		if pows[e] == nil {
			return nil, fmt.Errorf("kEvalAlongBranch: series multiplication failed")
		}
	}
	for _, gt := range gTerms {
		out = k.seriesAdd(out, k.seriesMul(gt.series, pows[gt.exp], terms), terms)
	}
	return out, nil
}

// kNullspaceBasis computes a basis of {v in K^n : M v = 0} by Gauss-Jordan with exact
// K-arithmetic.
func kNullspaceBasis(rows [][]*polynomial.RationalFunc, nCols int, k *kArith) ([][]*polynomial.RationalFunc, error) {
	m := len(rows)
	mat := make([][]*polynomial.RationalFunc, m)
	for i := range rows {
		mat[i] = make([]*polynomial.RationalFunc, nCols)
		for j := 0; j < nCols; j++ {
			if j < len(rows[i]) && rows[i][j] != nil {
				mat[i][j] = k.red(rows[i][j])
				if mat[i][j] == nil {
					return nil, fmt.Errorf("kNullspaceBasis: reduction failed")
				}
			} else {
				mat[i][j] = polynomial.NewRationalZero()
			}
		}
	}
	pivotCols := make([]int, 0, m)
	row := 0
	for col := 0; col < nCols && row < m; col++ {
		pivot := -1
		pivotTerms := 0
		for r := row; r < m; r++ {
			if mat[r][col].IsZero() {
				continue
			}
			if k.eliminationWork == nil {
				pivot = r
				break
			}
			if t := kEntryTerms(mat[r][col]); pivot < 0 || t < pivotTerms {
				pivot, pivotTerms = r, t
			}
		}
		if pivot < 0 {
			continue
		}
		mat[row], mat[pivot] = mat[pivot], mat[row]
		inv, err := k.inv(mat[row][col])
		if err != nil {
			return nil, err
		}
		for j := col; j < nCols; j++ {
			if !k.chargeElimination(mat[row][j], inv) {
				return nil, fmt.Errorf("kNullspaceBasis: elimination work budget spent")
			}
			mat[row][j] = k.mul(mat[row][j], inv)
			if mat[row][j] == nil {
				return nil, fmt.Errorf("kNullspaceBasis: reduction failed")
			}
		}
		for r := 0; r < m; r++ {
			if r == row || mat[r][col].IsZero() {
				continue
			}
			factor := mat[r][col]
			for j := col; j < nCols; j++ {
				if !k.chargeElimination(factor, mat[row][j]) {
					return nil, fmt.Errorf("kNullspaceBasis: elimination work budget spent")
				}
				mat[r][j] = k.sub(mat[r][j], factor.Mul(mat[row][j]))
				if mat[r][j] == nil {
					return nil, fmt.Errorf("kNullspaceBasis: reduction failed")
				}
			}
		}
		pivotCols = append(pivotCols, col)
		row++
	}
	isPivot := make([]bool, nCols)
	for _, c := range pivotCols {
		isPivot[c] = true
	}
	var basisOut [][]*polynomial.RationalFunc
	for free := 0; free < nCols; free++ {
		if isPivot[free] {
			continue
		}
		vec := make([]*polynomial.RationalFunc, nCols)
		for j := range vec {
			vec[j] = polynomial.NewRationalZero()
		}
		vec[free] = polynomial.NewRationalOne()
		for r, c := range pivotCols {
			vec[c] = k.red(mat[r][free].Neg())
		}
		basisOut = append(basisOut, vec)
	}
	return basisOut, nil
}

// substituteZScale replaces z -> l*z in a PolyOverField's coefficients (used to express the
// coefficient α/l with the existing LogTerm semantics: if CoeffPoly roots scale by 1/l, the
// argument must be rewritten in the scaled root variable).
func substituteZScale(p *polynomial.PolyOverField, zVar string, l int64) (*polynomial.PolyOverField, error) {
	if p == nil || p.IsZero() || l == 1 {
		return p, nil
	}
	sub := polynomial.NewRationalFunc(
		polynomial.NewPolyVar(zVar).Mul(polynomial.NewPolyConst(big.NewRat(l, 1))),
		polynomial.NewPolyConst(big.NewRat(1, 1)))
	subs := map[string]*polynomial.RationalFunc{zVar: sub}
	res := &polynomial.PolyOverField{Var: p.Var, Const: polynomial.NewRationalZero()}
	if p.Const != nil && !p.Const.IsZero() {
		c0, err := substituteRationalWithMap(p.Const, subs)
		if err != nil {
			return nil, err
		}
		res.Const = c0
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		c, err := substituteRationalWithMap(t.Coeff, subs)
		if err != nil {
			return nil, err
		}
		// PolyOverField stores its main variable in the term exponent, not inside
		// the RationalFunc coefficient. Therefore a top-level z^e must contribute
		// the factor l^e under z -> l*z. This is essential when scaling the residue
		// polynomial P: its new roots are alpha/l, matching the coefficient
		// (alpha/l) in the principal-multiple logarithm.
		if p.Var == zVar {
			scale := big.NewRat(1, 1)
			for i := 0; i < t.Exp; i++ {
				scale.Mul(scale, big.NewRat(l, 1))
			}
			c = c.Mul(polynomial.NewRationalConst(scale))
		}
		res = res.Add(polynomial.NewPolyOverFieldMonomial(p.Var, c, t.Exp))
	}
	return res, nil
}

// kResiduePlace is a branch-resolved place (ρ, r) hosting the residues of a factor P over
// K = Q[z]/(P): x = ρ (a K-element) and the curve branch y = r there.
type kResiduePlace struct {
	rho *polynomial.RationalFunc
	r   *polynomial.RationalFunc
}

// kResiduePlaces finds every branch-resolved place over K = Q[z]/(P) that hosts the
// residues of factor P, by pairing each K-rational x-coordinate of a denominator prime with
// the linear gcd_y(F(ρ,y), A(ρ,y) − z·D'(ρ)). Linear and non-linear denominator primes are
// both handled (a linear prime contributes its rational root directly; a non-linear one
// contributes each of its linear factors over K — e.g. the ζ_3 branch above x = 0 lives
// over the linear prime x with a K-rational branch r). ok=false signals a structural
// problem the caller treats as unsupported.
// factorPoleDenominatorOverK factors the pole denominator into primes. When the coefficient
// field K contains algebraic constants the denominator genuinely lives in K[x] and
// FactorUnivariateQ cannot see it at all -- it fails outright with "coefficients must be
// constant", which made kResiduePlaces bail before finding a single place. For
// int(x/((10+x^3+6*sqrt(3))*sqrt(1+x^3))) the denominator (x^3+1)(x^3+10+6*sqrt(3)) factors
// over K = Q(sqrt(3)) as
//
//	(x + 1 + sqrt(3)) * (x^2 - (1+sqrt(3))*x + (4+2*sqrt(3))) * (x + 1) * (x^2 - x + 1)
//
// which is exactly the place structure the residue construction needs.
func factorPoleDenominatorOverK(
	den *polynomial.PolyOverField,
	k *kArith,
) ([]*polynomial.PolyOverField, error) {
	// When the denominator's coefficients involve the RESIDUE variable, it lives in
	// K'[x] with K' = Q[z]/(P) — that is the case after an algebraic constant has been
	// eliminated in favour of z by the single-generator descent. Factor it over K' itself;
	// FactorUnivariateQ cannot see such coefficients at all and fails with "coefficients must
	// be constant", which makes the whole place search bail before examining a single prime.
	if k != nil && k.residueFieldCoeffs && k.P != nil && k.P.Degree() >= 1 && k.zVar != "" &&
		den != nil && polyOverFieldCoeffsInvolveVar(den, k.zVar) {
		if facs, err := polynomial.FactorOverNumberField(den, k.P, k.zVar, den.Var); err == nil && len(facs) > 0 {
			return facs, nil
		}
	}
	if k != nil && k.constField != nil && k.constField.HasAlgebraicConstants() &&
		k.constField.ConstField != nil && len(k.constField.ConstField.AlgebraicConstants) == 1 {
		ac := k.constField.ConstField.AlgebraicConstants[0]
		if ac != nil && ac.MinimalPoly != nil && ac.MinimalPoly.Var != "" {
			if minPoly, convErr := polynomial.PolyMVToPolyOverFieldByVar(
				ac.MinimalPoly, ac.MinimalPoly.Var); convErr == nil {
				if facs, ferr := polynomial.FactorOverNumberField(
					den, minPoly, ac.MinimalPoly.Var, den.Var); ferr == nil && len(facs) > 0 {
					return facs, nil
				}
			}
		}
	}
	return polynomial.FactorUnivariateQ(den)
}

func kResiduePlaces(
	P *polynomial.PolyOverField,
	A *AlgebraicFunction,
	DPrime *polynomial.PolyOverField,
	den *polynomial.PolyOverField,
	basis *IntegralBasis,
	k *kArith,
) ([]kResiduePlace, bool) {
	ext := basis.Extension
	zVar := P.Var
	denFactors, err := factorPoleDenominatorOverK(den, k)
	if err != nil || len(denFactors) == 0 {
		return nil, false
	}
	dpRF, err := polynomial.PolyOverFieldToRationalFuncMultivariate(DPrime)
	if err != nil || dpRF == nil {
		return nil, false
	}
	zRF := polynomial.NewRationalFunc(polynomial.NewPolyVar(zVar), polynomial.NewPolyConst(big.NewRat(1, 1)))

	var places []kResiduePlace
	for _, q := range denFactors {
		if q == nil || q.Degree() <= 0 {
			continue
		}
		// K-rational x-coordinates of this prime.
		var rhos []*polynomial.RationalFunc
		if q.Degree() == 1 {
			roots, rerr := extractRootsOfFactor(q)
			if rerr != nil || len(roots) == 0 {
				continue
			}
			rhos = append(rhos, k.red(roots[0]))
		} else {
			kFactors, ferr := polynomial.FactorOverNumberField(q, P, zVar, ext.BaseVar)
			if ferr != nil {
				continue
			}
			for _, lin := range kFactors {
				if lin == nil || lin.Degree() != 1 || lin.Const == nil {
					continue
				}
				rhos = append(rhos, k.red(lin.Const.Neg()))
			}
		}
		for _, rho := range rhos {
			if rho == nil {
				continue
			}
			Frho, e1 := substitutePolyOverFieldRF(ext.MinimalPoly, ext.BaseVar, rho)
			Arho, e2 := substitutePolyOverFieldRF(A.Rep, ext.BaseVar, rho)
			dpAtRho, e3 := substituteRationalWithMap(dpRF, map[string]*polynomial.RationalFunc{ext.BaseVar: rho})
			if e1 != nil || e2 != nil || e3 != nil {
				continue
			}
			zdp := k.red(zRF.Mul(dpAtRho))
			if zdp == nil {
				continue
			}
			zTerm := polynomial.NewPolyOverFieldConst(zdp)
			zTerm = &polynomial.PolyOverField{Var: ext.ExtVar, Head: zTerm.Head, Const: zTerm.Const}
			diff := Arho.Sub(zTerm)
			ga, gerr := polynomial.PolyGCDInNumberFieldFull(Frho, diff, P, zVar, ext.ExtVar)
			if gerr != nil || ga == nil || ga.Degree() != 1 {
				continue // no (or non-simple) residue branch here
			}
			gaMonic, merr := polynomial.MakeMonicInK(ga, P, zVar, ext.ExtVar)
			if merr != nil || gaMonic == nil || gaMonic.Const == nil {
				continue
			}
			r := k.red(gaMonic.Const.Neg())
			if r == nil {
				continue
			}
			places = append(places, kResiduePlace{rho: rho, r: r})
		}
	}
	return places, true
}

// kResidueLogTermForFactor attempts the full K-divisor construction for ONE irreducible
// residue factor P(z) that constitutes the ENTIRE residue polynomial of h (single-factor
// case: the term IS the whole log part, so it is verified in-construction). The term is
// returned ONLY when exact trace verification reproduces h. ok=false means unsupported or
// not-found-in-budget — the caller keeps its decline path (never a verdict).
func kResidueLogTermForFactor(
	P *polynomial.PolyOverField,
	A *AlgebraicFunction,
	DPrime *polynomial.PolyOverField,
	den *polynomial.PolyOverField,
	h *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	fields ...*polynomial.DifferentialField,
) (*LogTerm, bool, error) {
	if P == nil || P.Degree() < 2 || P.Var == "" || basis == nil || basis.Extension == nil || h == nil {
		return nil, false, nil
	}
	if !polyOverFieldCoeffsInQOfVar(P, P.Var) {
		return nil, false, nil
	}
	k := &kArith{P: P, zVar: P.Var}
	// Divisor-sum construction first (order 1): kResiduePlaces only sees K-rational
	// x-coordinates, so residue places over primes that stay NONLINEAR over K (e.g. x²+x+1
	// over K = Q(3^(1/3)) for ∫dx/((x³−1)(x³+2)^(1/3))) are invisible to the single-place
	// ladder — its partial divisor is then not principal and it burns its whole budget on a
	// hopeless search. The divisor-sum search realizes the FULL residue divisor at once via
	// branch blocks computed in L = K[x]/(q), is cheap (small exact linear algebra, one
	// trace verification), and the emitted term is trace-verified before acceptance.
	if term, found := kDivisorSumLogTermL1(P, A, DPrime, den, h, basis, D, newKWorkBudget(kStructuralWorkAllowance(basis)), true, fields...); found {
		return term, true, nil
	}
	// Single-K-rational-place order ladder: covers the l > 1 torsion/relative rungs the
	// order-1 divisor-sum construction cannot reach.
	const kLadderBudget = 12
	work := newKWorkBudget(kStructuralWorkAllowance(basis))
	places, ok := kResiduePlaces(P, A, DPrime, den, basis, k)
	if ok && len(places) == 1 {
		term, found, err := kLadderSearch(P, places[0].rho, places[0].r, h, basis, D, k, kLadderBudget, work, true, fields...)
		if err != nil {
			return nil, false, err
		}
		if found {
			return term, true, nil
		}
	}
	return nil, false, nil
}

// kPlaceIsFlexOfCubic reports whether the place with x-coordinate rho is a flex of the
// plane cubic y^3 = mp(x), deg mp = 2. It evaluates the Hessian flex locus derived in the
// comment on cubicResidueTangentLogTerm,
//
//	Phi(x) = m2^2*x^2 + m2*m1*x + (m1^2 - 3*m2*m0),
//
// at rho and reduces the value in the residue field. Only an exactly zero reduced value
// passes: this decides applicability, so "could not tell" must read as "does not apply".
// The branch places y = 0 are the other factor of the Hessian and are not flexes of the
// affine model we build a tangent on; they never reach here because a residue place of a
// nonzero orbit is not a zero of y.
func kPlaceIsFlexOfCubic(
	mp *polynomial.PolyOverField,
	rho *polynomial.RationalFunc,
	baseVar string,
	k *kArith,
) bool {
	if mp == nil || rho == nil || k == nil || mp.Degree() != 2 {
		return false
	}
	coeff := func(deg int) *polynomial.RationalFunc {
		if deg == 0 {
			if mp.Const == nil {
				return polynomial.NewRationalConst(big.NewRat(0, 1))
			}
			return mp.Const
		}
		for t := mp.Head; t != nil; t = t.Next {
			if t.Exp == deg && t.Coeff != nil {
				return t.Coeff
			}
		}
		return polynomial.NewRationalConst(big.NewRat(0, 1))
	}
	m2, m1, m0 := coeff(2), coeff(1), coeff(0)
	three := polynomial.NewRationalConst(big.NewRat(3, 1))
	// Phi(rho) = m2^2*rho^2 + m2*m1*rho + m1^2 - 3*m2*m0, reduced in K.
	phi := k.add(
		k.add(
			k.mul(k.mul(m2, m2), k.mul(rho, rho)),
			k.mul(k.mul(m2, m1), rho),
		),
		k.add(k.mul(m1, m1), k.mul(three, k.mul(m2, m0)).Neg()),
	)
	phi = k.red(phi)
	return phi != nil && phi.IsZero()
}

// cubicResidueTangentLogTerm realizes a flex divisor on y^3 = M(x), deg M = 2.
// Trager Ch.5 §5.3 (printed pp.276-277) asks for a principal MULTIPLE of the residue
// divisor; its generator is the log argument. This supplies that generator in the one
// case where it is a line.
//
// WHY A FLEX, AND WHY THE COEFFICIENT IS z/3. y^3 = M(x) with deg M = 2 is a PLANE CUBIC,
// so a line L meets it in three points counted with multiplicity and div(L) = sum of those
// three minus 3*(the single place at infinity) -- gcd(2,3)=1 makes infinity totally
// ramified, so there is exactly one such place. When the three intersection points
// coincide at a flex P, that collapses to
//
//	div(tangent at P) = 3*(P) - 3*(infinity),
//
// a principal divisor supported at ONE finite place. The residue divisor of a sole-orbit
// residue z at P is (P) - (infinity) up to the usual scaling, i.e. exactly one THIRD of
// the tangent's divisor -- hence RootCoeffPoly = z/3. At an ordinary point the tangent
// meets the curve at a second finite point as well, div = 2*(P) + (P') - 3*(infinity), and
// no multiple of it equals the residue divisor, so the construction does not apply.
//
// THE APPLICABILITY GUARD IS THE FLEX CONDITION, and it is exact. Homogenizing
// F = Y^3 - (m2*X^2 + m1*X*Z + m0*Z^2)*Z ... written as the degree-3 form
// F = Y^3 - m2*X^2*Z - m1*X*Z^2 - m0*Z^3, the Hessian determinant is
//
//	H = -24*Y * ( m2^2*X^2 + m2*m1*X*Z + (m1^2 - 3*m2*m0)*Z^2 ),
//
// so away from the branch places Y = 0 the finite flexes are the roots of
//
//	Phi(x) = m2^2*x^2 + m2*m1*x + (m1^2 - 3*m2*m0).
//
// For the RUBI Welz case int((a+b*x)/((1-x^2)^(1/3)*(3+x^2)), x) -- Ferratica-v788 --
// M = 1-x^2 gives Phi = x^2 + 3, which is EXACTLY the pole quadratic. That is why 3 is not
// an arbitrary constant in that integrand and why the neighbouring c in (1,2,4,5,6,7,8,12)
// are not elementary by this route: measured, every one of them declines here.
//
// The guard is checked below by substituting the pole place's x-coordinate into Phi and
// reducing in the residue field, BEFORE the expensive verification. It is necessary, not
// sufficient -- the exact trace verification still gates every emitted term, and a
// non-verifying candidate falls through to constructAlgebraicLogTerm rather than
// suppressing it (log-route-first WITH fallback). Both belts matter here: an earlier
// tangent construction for the sqrt case shipped a WRONG answer because it applied a
// residue halving where the tangency did not hold and was graded by a verifier that
// shared the assumption (Ferratica-gpe6, reverted in 63478c100). The guard here is
// derived from the curve's Hessian and the verifier is the pre-existing generic one, so
// they are independent.
func cubicResidueTangentLogTerm(P *polynomial.PolyOverField, A *AlgebraicFunction, dp, den *polynomial.PolyOverField, h *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (*LogTerm, bool) {
	ext := basis.Extension
	if ext.MinimalPoly.Degree() != 3 {
		return nil, false
	}
	M, ok := extensionRadicand(ext)
	if !ok {
		return nil, false
	}
	mp, err := polynomial.PolyMVToPolyOverFieldByVar(M, ext.BaseVar)
	if err != nil || mp.Degree() != 2 {
		return nil, false
	}
	k := &kArith{P: P, zVar: P.Var, constField: field}
	places, ok := kResiduePlaces(P, A, dp, den, basis, k)
	if !ok || len(places) != 1 {
		return nil, false
	}
	rho, r := places[0].rho, places[0].r
	if !kPlaceIsFlexOfCubic(mp, rho, ext.BaseVar, k) {
		return nil, false
	}
	md, err := mp.Differentiate()
	if err != nil {
		return nil, false
	}
	mdrf, err := polynomial.PolyOverFieldToRationalFuncMultivariate(md)
	if err != nil {
		return nil, false
	}
	fx, err := substituteRationalWithMap(mdrf, map[string]*polynomial.RationalFunc{ext.BaseVar: rho})
	if err != nil {
		return nil, false
	}
	fx = k.red(fx.Neg())
	fy := k.mul(polynomial.NewRationalConst(big.NewRat(3, 1)), k.mul(r, r))
	if fx == nil || fy == nil {
		return nil, false
	}
	x := polynomial.NewRationalFunc(polynomial.NewPolyVar(ext.BaseVar), polynomial.NewPolyConst(big.NewRat(1, 1)))
	c := fx.Mul(x).Sub(k.add(k.mul(fx, rho), k.mul(fy, r)))
	arg := polynomial.NewPolyOverFieldMonomial(ext.ExtVar, fy, 1).Add(polynomial.NewPolyOverFieldConst(c))
	term := LogTerm{CoeffPoly: P, AlgArgument: arg, RootCoeffPoly: polynomial.NewPolyOverFieldMonomial(P.Var, polynomial.NewRationalConst(big.NewRat(1, 3)), 1)}
	verified, _, err := verifyLogPartDerivative(h, []LogTerm{term}, basis, D, field)
	return &term, err == nil && verified
}

// kMultiFactorLogPartFirst assembles the COMPLETE logarithmic part of h when its residue
// polynomial Rz factors over Q into several pieces (the mixed-corpus shape; plan R1.4).
// Each factor contributes one term — rational roots via the existing residue-divisor path,
// irreducible factors via the K-ladder in candidate mode (smallest-l relative-rung
// candidate, NOT standalone-verified, since no single term is the whole part) — and the
// ASSEMBLED SUM is verified exactly against h. The sum-verification is the sole soundness
// gate: per-factor candidate selection only affects completeness, never correctness. ok is
// returned true only on a verified sum; any missing/declined factor or a failed sum
// verification yields ok=false and the caller keeps its existing decline.
// ramParts attributes each residue factor to the ramification class its roots live on, so the
// per-factor constructions below can be handed eq (4.10)'s numerator for THAT class. A itself
// arrives unscaled; the residue-divisor route scales per class internally
// (Ferratica-z5oz). A nil ramParts means every factor is treated as unramified, which
// is Trager's original.
// The third result requests a candidate retry; false means an orbit already
// exhausted the larger ordinary search or the input is unsupported.
func kMultiFactorLogPartFirst(
	A *AlgebraicFunction,
	DPrime *polynomial.PolyOverField,
	den *polynomial.PolyOverField,
	h *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	factors []*polynomial.PolyOverField,
	ramParts *residueRamificationParts,
	work *kWorkBudget,
	fields ...*polynomial.DifferentialField,
) ([]LogTerm, bool, bool) {
	if basis == nil || basis.Extension == nil || h == nil || len(factors) < 2 {
		return nil, false, false
	}
	var terms []LogTerm
	for _, P := range factors {
		if P == nil || P.Degree() <= 0 {
			continue
		}
		orbitA := eq410Numerator(A, ramParts.forFactor(P))
		if P.Degree() == 1 {
			c, ok := rationalRootOfLinear(P)
			if !ok {
				return nil, false, false
			}
			if c.Sign() == 0 {
				continue // zero residue contributes no log term
			}
			t, ok, err := logTermFromResidueDivisor(A, DPrime, den, basis, polynomial.NewRationalConst(c), D)
			if os.Getenv("ALG34") != "" {
				fmt.Printf("KM34 linear root %s: divisorTerm ok=%v err=%v\n", c.RatString(), ok, err)
			}
			if err == nil && ok {
				terms = append(terms, t)
				continue
			}
			// Divisor-sum fallback over K = Q[z]/(z − c) ≅ Q: the branch-aware order-1
			// construction also applies to a single rational residue whose branch the
			// residue-divisor path could not realize (candidate mode; the assembled sum
			// below is the verification gate).
			if cand, found := kDivisorSumLogTermL1(P, orbitA, DPrime, den, h, basis, D, work, false, fields...); found && cand != nil {
				if os.Getenv("ALG34") != "" {
					fmt.Printf("KM34 linear root %s: divsum candidate %.160v\n", c.RatString(), cand.String())
				}
				terms = append(terms, *cand)
				continue
			}
			if os.Getenv("ALG34") != "" {
				fmt.Printf("KM34 linear root %s: divsum declined\n", c.RatString())
			}
			return nil, false, true // rational orbit has not yet tried the ladder
		}
		if !polyOverFieldCoeffsInQOfVar(P, P.Var) {
			return nil, false, false
		}
		k := &kArith{P: P, zVar: P.Var}
		const kLadderBudget = 12
		if !work.charge(1) {
			return nil, false, false
		}
		var cand *LogTerm
		// Divisor-sum first (order 1, nonlinear primes included, cheap); candidate mode —
		// the assembled sum below is the verification gate.
		if c, found := kDivisorSumLogTermL1(P, orbitA, DPrime, den, h, basis, D, work, false, fields...); found && c != nil {
			cand = c
		}
		if cand == nil {
			places, ok := kResiduePlaces(P, orbitA, DPrime, den, basis, k)
			if ok && len(places) == 1 {
				c, found, err := kLadderSearch(P, places[0].rho, places[0].r, h, basis, D, k, kLadderBudget, work, false, fields...)
				if err == nil && found && c != nil {
					cand = c
				}
			}
		}
		if cand == nil {
			return nil, false, false
		}
		terms = append(terms, *cand)
	}
	if len(terms) == 0 {
		return nil, false, false
	}
	verified, _, verr := verifyLogPartDerivative(h, terms, basis, D, fields...)
	if os.Getenv("ALG34") != "" {
		fmt.Printf("KM34 sum verify: verified=%v verr=%v terms=%d\n", verified, verr, len(terms))
	}
	if verr != nil || !verified {
		return nil, false, true
	}
	return terms, true, false
}

// rationalRootOfLinear extracts the rational root −b/a of a linear factor a·z + b with bare
// rational-constant coefficients.
func rationalRootOfLinear(P *polynomial.PolyOverField) (*big.Rat, bool) {
	if P == nil || P.Degree() != 1 {
		return nil, false
	}
	lcRF := P.LeadingCoeff()
	if lcRF == nil || lcRF.Num == nil || lcRF.Num.Const == nil || lcRF.Den == nil || !lcRF.Den.IsOne() {
		return nil, false
	}
	lc := lcRF.Num.Const
	if lc.Sign() == 0 {
		return nil, false
	}
	constTerm := big.NewRat(0, 1)
	if cRF := P.Const; cRF != nil && cRF.Num != nil {
		if cRF.Den == nil || !cRF.Den.IsOne() {
			return nil, false
		}
		if cRF.Num.Const != nil {
			constTerm = cRF.Num.Const
		} else if !cRF.Num.IsZero() {
			return nil, false
		}
	}
	root := new(big.Rat).Neg(constTerm)
	root.Quo(root, lc)
	return root, true
}

// kLadderSearch runs the Riemann-Roch order ladder over K at the place (ρ, r): for each
// l = 1..budget it intersects the integral-function candidate span (bounded poles at
// infinity by l) with the l zero-conditions at the K-point, and trace-verifies each
// resulting candidate as Σ (α/l)·log u. The Mazur bound does not apply over K: budget
// exhaustion returns found=false with NO verdict.
func kLadderSearch(
	P *polynomial.PolyOverField,
	rho, r *polynomial.RationalFunc,
	h *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	k *kArith,
	budget int,
	work *kWorkBudget,
	requireVerify bool,
	fields ...*polynomial.DifferentialField,
) (*LogTerm, bool, error) {
	return kLadderSearchWithCandidates(P, rho, r, h, basis, D, k, budget, work, requireVerify, false, nil, fields...)
}

func kLadderSearchWithCandidates(
	P *polynomial.PolyOverField,
	rho, r *polynomial.RationalFunc,
	h *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	k *kArith,
	budget int,
	work *kWorkBudget,
	requireVerify bool,
	torsionOnly bool,
	accept func(*LogTerm) bool,
	fields ...*polynomial.DifferentialField,
) (*LogTerm, bool, error) {
	ext := basis.Extension
	zVar := k.zVar
	if len(basis.Elements) == 0 {
		return nil, false, nil
	}

	// Branch series once, deep enough for the largest rung.
	series, err := kBranchSeries(ext.MinimalPoly, ext.BaseVar, ext.ExtVar, rho, r, k, budget+3)
	if err != nil {
		return nil, false, nil
	}

	infPl := InfinitePlace(ext)
	normVals := basisNormValuations{} // one norm per basis element for every bound (Ferratica-vr98d)
	for l := 1; l <= budget; l++ {
		if !work.charge(1) {
			return nil, false, nil // structural budget exhausted: honest not-found
		}
		// Two rungs per order l (B = pole budget at infinity):
		//   B = l   — the torsion case: div(u) = l·P_z − l·∞;
		//   B = l+1 — the RELATIVE case (the Schultz residue-lattice subtlety in trace
		//             form): div(u) = l·P_z + Z − (l+1)·∞ with one residual zero Z. The
		//             emitted Σ (α/l)·log u_α verifies iff the Z-contributions cancel in
		//             the trace (Z effectively Q-rational / Tr-trivial) — equivalently
		//             l·[P_z − ∞] lies in the Q-rational subgroup, a strictly weaker and
		//             more correct condition than torsion over K. Riemann-Roch makes this
		//             space exactly 1-dimensional (genus 1, degree 1), so the single
		//             nullspace vector is the only candidate and the verifier decides.
		for B := l; B <= l+1; B++ {
			// The relative rung buys its extra pole with a residual zero Z that has to cancel
			// IN THE TRACE. Over a degree-one orbit there is a single embedding and so no trace
			// to cancel in: Z survives as a residue the integrand has not got, and no candidate
			// from that rung can be a generator. Multi-orbit retries also use this search
			// for degree-one factors.
			if B > l && (P.Degree() == 1 || torsionOnly) {
				continue
			}
			// Candidate span: x^j * b_i with pole order at infinity <= B (exact filter; the
			// generation bound is also the weighted-degree cap so the span is finite).
			var cands []*AlgebraicFunction
			maxDegX := B + 2*Genus(basis) + ext.MinimalPoly.Degree() + 1
			for _, b := range basis.Elements {
				if b == nil || b.Rep == nil || b.Rep.IsZero() {
					continue
				}
				for j := 0; j <= maxDegX; j++ {
					var xPow *polynomial.RationalFunc
					if j == 0 {
						xPow = polynomial.NewRationalOne()
					} else {
						xp := polynomial.NewPolyVar(ext.BaseVar)
						for i := 1; i < j; i++ {
							xp = xp.Mul(polynomial.NewPolyVar(ext.BaseVar))
						}
						xPow = polynomial.NewRationalFunc(xp, polynomial.NewPolyConst(big.NewRat(1, 1)))
					}
					cand := b.Scale(xPow)
					val, verr := normVals.candidateValuation(b, j, infPl, basis)
					if verr != nil || val < -B {
						continue
					}
					cands = append(cands, cand)
				}
			}
			if len(cands) == 0 {
				continue
			}

			// Zero conditions: the t^0..t^{l-1} series coefficients at the K-point vanish.
			probe := l + 2
			rows := make([][]*polynomial.RationalFunc, l)
			for e := range rows {
				rows[e] = make([]*polynomial.RationalFunc, len(cands))
			}
			seriesOK := true
			for i, cand := range cands {
				cs, cerr := kEvalAlongBranch(cand.Rep, ext.BaseVar, ext.ExtVar, rho, series, k, probe)
				if cerr != nil {
					seriesOK = false
					break
				}
				for e := 0; e < l; e++ {
					rows[e][i] = cs[e]
				}
			}
			if !seriesOK {
				continue
			}
			null, nerr := kNullspaceBasis(rows, len(cands), k)
			if nerr != nil {
				continue
			}
			for _, vec := range null {
				var combo *polynomial.PolyOverField
				for i, c := range vec {
					if c == nil || c.IsZero() {
						continue
					}
					piece := cands[i].Scale(c).Rep
					if combo == nil {
						combo = piece
					} else {
						combo = combo.Add(piece)
					}
				}
				if combo == nil || combo.IsZero() {
					continue
				}
				// Cheap exact pre-filter for the relative rung (B > l): the residual zero Z
				// of u must be TRACE-TRIVIAL for Σ (α/l)·log u_α to verify, which forces its
				// coordinates to be fixed by conjugation, i.e. x(Z) ∈ Q. Computing x(Z)
				// (small resultant + exact K[x] division) costs milliseconds, while the full
				// trace verification grows ~35x per rung from coefficient swell — without
				// this filter the l <= 12 ladder is infeasible (measured: l=3 verify ~59s).
				if B > l {
					if ok := residualZeroXIsRational(combo, ext, rho, l, k); !ok {
						continue
					}
				} else if !kCandidateFiniteDivisorIsExact(combo, ext, rho, l, k) {
					// TORSION RUNG (B = l): div(u) must be exactly l*P_z - l*inf, so u's FINITE
					// divisor is l*P_z and nothing else. The nullspace only imposes that u VANISH
					// to order >= l at P_z, which every function with a bigger or a wider zero
					// also satisfies, and the first vector returned is routinely one of those --
					// on y^3 = 1-x^3 at the place (0,1) the l = 1 nullspace offers x before y-1,
					// and x vanishes at all three places over x = 0. Emitting it gives a term
					// whose residues are not the integrand's. See kCandidateFiniteDivisorIsExact.
					continue
				}
				// Candidate term Σ_{P(α)=0} (α/l)·log(combo(α)): expressed exactly by scaling
				// the coefficient polynomial's roots (CoeffPoly P_l with P_l(β)=0 <=> β=α/l)
				// and rewriting the argument in the scaled variable (z -> l·z).
				coeffPoly := P
				argPoly := combo
				if l > 1 {
					scaled, serr := substituteZScale(P, zVar, int64(l))
					if serr != nil || scaled == nil {
						continue
					}
					coeffPoly = scaled
					argScaled, aerr := substituteZScale(combo, zVar, int64(l))
					if aerr != nil || argScaled == nil {
						continue
					}
					argPoly = argScaled
				}
				term := LogTerm{CoeffPoly: coeffPoly, AlgArgument: argPoly}
				if !requireVerify {
					// Multi-factor assembly: this term is only PART of the log part, so it
					// cannot verify standalone. Return the smallest-l, pre-filter-passing
					// candidate (canonical: the relative space is 1-dimensional); the
					// assembled SUM is verified by the caller.
					if accept == nil || accept(&term) {
						return &term, true, nil
					}
					continue
				}
				verified, _, verr := verifyLogPartDerivative(h, []LogTerm{term}, basis, D, fields...)
				if verr == nil && verified {
					return &term, true, nil
				}
			}
		}
	}
	return nil, false, nil
}

// kCandidateFiniteDivisorIsExact reports whether u's FINITE divisor is exactly l*P_z, where P_z is
// the residue place at x = rho -- the condition the torsion rung (B = l) needs and the nullspace
// does not impose.
//
// The l zero conditions only force ord_{P_z}(u) >= l. They say nothing about the OTHER places over
// x = rho, nor about zeros anywhere else, so the nullspace routinely contains functions with the
// right order at P_z whose divisor is not l*P_z. On y^3 = 1-x^3 at the place (0,1) the l = 1
// nullspace offers x before y-1: x does vanish to order one there, but its divisor is the whole
// fibre P_0+P_1+P_2 - (Q_0+Q_1+Q_2), so Sum (alpha/l) log u would carry residues at P_1 and P_2
// that the integrand has not got. The generator is y-1 at l = 3, where
// div(y-1) = 3*P_0 - (Q_0+Q_1+Q_2) and the coefficient 1/3 is right as well.
//
// THE NORM DECIDES IT, TOGETHER WITH THE NULLSPACE. v_q(Norm(u)) = Sum over P|q of f_P*v_P(u)
// counts every place above q -- including, here, the two the Puiseux enumeration cannot represent,
// y = w and y = w^2 having irrational leading coefficients. So
//
//	Norm(u) = c * (x - rho)^l,   c a nonzero constant of K,
//
// says u has exactly l finite zeros counted over all places above x = rho and none elsewhere, the
// residue places kResiduePlaces produces being K-rational (f = 1). That is NECESSARY on its own and
// becomes SUFFICIENT here, because u comes from the nullspace and so already vanishes to order
// >= l at P_z: l zeros in total with at least l of them at P_z leaves exactly l at P_z and none
// elsewhere. (Judged in isolation the condition is weaker -- x satisfies it at l = 3, since
// Norm(x) = x^3 -- but x is not an l = 3 candidate, having order one there.)
//
// It rejects x at l = 1 (Norm = x^3, not c*x) and y-1 at l = 1 and l = 2 for the same reason, and
// accepts y-1 at l = 3. On the l = 3 rung of that curve it leaves exactly one candidate out of six:
// the norms are x^9, -x^3, -x^6, -x^9, x^6-2x^3 and x^9-2x^6.
//
// Applied ONLY on the torsion rung. The relative rung (B = l+1) deliberately allows one residual
// zero, so its norm carries an extra factor by design and residualZeroXIsRational is the condition
// there instead. Inconclusive cases return true (no objection): this is a filter on a search, and
// refusing to judge must not remove a candidate the verifier would have accepted.
func kCandidateFiniteDivisorIsExact(
	u *polynomial.PolyOverField,
	ext *AlgebraicExtension,
	rho *polynomial.RationalFunc,
	l int,
	k *kArith,
) bool {
	if u == nil || ext == nil || rho == nil || l < 1 || k == nil {
		return true
	}
	// The norm in K[x] by evaluation and interpolation (k_norm.go, Ferratica-vr98d).
	normPoly, ok := k.normForJudging(u, ext)
	if !ok {
		return true // cannot judge
	}
	if k.kxDeg(normPoly) != l {
		return false // the wrong number of finite zeros, counted with multiplicity
	}
	// Expand c*(x - rho)^l in K[x] and compare coefficient by coefficient in K.
	want := kxPoly{k.kxAt(normPoly, l)}
	linear := kxPoly{k.red(rho.Neg()), polynomial.NewRationalOne()}
	for i := 0; i < l; i++ {
		if want = k.kxMul(want, linear); want == nil {
			return true // cannot judge
		}
	}
	for e := 0; e <= l; e++ {
		if !k.isZero(k.sub(k.kxAt(normPoly, e), k.kxAt(want, e))) {
			return false
		}
	}
	return true
}

// kCoeffAtExp reads the coefficient of the main variable to the power e, or zero when absent.
func kCoeffAtExp(p *polynomial.PolyOverField, e int) *polynomial.RationalFunc {
	if p == nil {
		return polynomial.NewRationalConst(big.NewRat(0, 1))
	}
	if e == 0 {
		if p.Const == nil {
			return polynomial.NewRationalConst(big.NewRat(0, 1))
		}
		return p.Const
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp == e && t.Coeff != nil {
			return t.Coeff
		}
	}
	return polynomial.NewRationalConst(big.NewRat(0, 1))
}

// residualZeroXIsRational reports whether the x-coordinates of u's curve zeros BEYOND the
// l-fold zero at x = ρ are Q-rational (z-free) — the cheap necessary condition for the
// relative rung's trace cancellation. R_u(x) = Res_y(u, F) vanishes exactly at the
// x-coordinates of u's zeros on the curve; exact division by (x−ρ)^l in K[x] removes the
// intended part, and the monic residual factor must be free of the residue variable.
// Conservative: any structural surprise returns false (the candidate is just skipped).
func residualZeroXIsRational(
	u *polynomial.PolyOverField,
	ext *AlgebraicExtension,
	rho *polynomial.RationalFunc,
	l int,
	k *kArith,
) bool {
	if u == nil || u.IsZero() || ext == nil || ext.MinimalPoly == nil {
		return false
	}
	xVar := ext.BaseVar
	zVar := k.zVar

	// R_u(x): eliminate y. For y-free u the zeros are the roots of u itself.
	var Ru *polynomial.PolyOverField
	if u.Degree() == 0 {
		rf := u.Const
		if rf == nil || rf.IsZero() {
			return false
		}
		if polyMVContainsVar(rf.Den, xVar) {
			return false
		}
		pof, err := polynomial.PolyMVToPolyOverFieldByVar(rf.Num, xVar)
		if err != nil {
			return false
		}
		Ru = pof
	} else {
		res, err := polynomial.Resultant(u, ext.MinimalPoly)
		if err != nil || res == nil || res.IsZero() {
			return false
		}
		rf, err := polynomial.PolyOverFieldToRationalFuncMultivariate(res)
		if err != nil || rf == nil || rf.IsZero() {
			return false
		}
		if polyMVContainsVar(rf.Den, xVar) {
			return false
		}
		pof, err := polynomial.PolyMVToPolyOverFieldByVar(rf.Num, xVar)
		if err != nil {
			return false
		}
		Ru = pof
	}
	if Ru == nil || Ru.IsZero() {
		return false
	}

	// Exact division by (x − ρ)^l in K[x].
	xMinusRho := polynomial.NewPolyOverFieldMonomial(xVar, polynomial.NewRationalOne(), 1).
		Add(polynomial.NewPolyOverFieldConst(k.red(rho.Neg())))
	for i := 0; i < l; i++ {
		if Ru.Degree() < 1 {
			return false
		}
		quo, rem, err := polynomial.PolyDivideInKFull(Ru, xMinusRho, k.P, zVar, xVar)
		if err != nil || quo == nil {
			return false
		}
		if rem != nil && !rem.IsZero() {
			// The remainder must vanish in K; a nonzero representative may still reduce
			// to zero mod P.
			remRF, rerr := polynomial.PolyOverFieldToRationalFuncMultivariate(rem)
			if rerr != nil || !k.isZero(remRF) {
				return false
			}
		}
		Ru = quo
	}
	if Ru.Degree() == 0 {
		return true // no residual finite zero to obstruct
	}
	monic, err := polynomial.MakeMonicInK(Ru, k.P, zVar, xVar)
	if err != nil || monic == nil || monic.IsZero() {
		return false
	}
	coeffIsZFree := func(c *polynomial.RationalFunc) bool {
		if c == nil || c.IsZero() {
			return true
		}
		r := k.red(c)
		if r == nil {
			return false
		}
		return !polyMVContainsVar(r.Num, zVar) && !polyMVContainsVar(r.Den, zVar)
	}
	if !coeffIsZFree(monic.Const) {
		return false
	}
	for t := monic.Head; t != nil; t = t.Next {
		if !coeffIsZFree(t.Coeff) {
			return false
		}
	}
	return true
}

// substitutePolyOverFieldRF substitutes varName -> value (a rational function, e.g. a
// K-element in z) into every coefficient of p.
func substitutePolyOverFieldRF(p *polynomial.PolyOverField, varName string, value *polynomial.RationalFunc) (*polynomial.PolyOverField, error) {
	if p == nil || p.IsZero() {
		return polynomial.NewPolyOverFieldZero(), nil
	}
	subs := map[string]*polynomial.RationalFunc{varName: value}
	res := &polynomial.PolyOverField{Var: p.Var, Const: polynomial.NewRationalZero()}
	if p.Const != nil && !p.Const.IsZero() {
		c0, err := substituteRationalWithMap(p.Const, subs)
		if err != nil {
			return nil, err
		}
		res.Const = c0
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		c, err := substituteRationalWithMap(t.Coeff, subs)
		if err != nil {
			return nil, err
		}
		res = res.Add(polynomial.NewPolyOverFieldMonomial(p.Var, c, t.Exp))
	}
	return res, nil
}

// polyOverFieldCoeffsInvolveVar reports whether any coefficient of p mentions varName.
func polyOverFieldCoeffsInvolveVar(p *polynomial.PolyOverField, varName string) bool {
	if p == nil || varName == "" {
		return false
	}
	involves := func(rf *polynomial.RationalFunc) bool {
		if rf == nil {
			return false
		}
		return polyMVContainsVar(rf.Num, varName) || polyMVContainsVar(rf.Den, varName)
	}
	if involves(p.Const) {
		return true
	}
	for t := p.Head; t != nil; t = t.Next {
		if involves(t.Coeff) {
			return true
		}
	}
	return false
}

// residuePlacesViaDescent locates the residue places of an orbit whose coefficients lie in an
// algebraic constant field K, by presenting the residue field with a SINGLE generator.
//
// The k-ladder reduces only modulo the orbit polynomial in the residue variable and treats an
// algebraic constant as a transcendental parameter, so it finds nothing for an orbit over K.
// Descending to Q[z]/(Norm(P)) and rewriting the constant as a polynomial in z puts every
// input — the orbit, the Trager numerator, D' and the pole denominator — over Q, after which the
// existing machinery applies unchanged.
//
// BRANCH SELECTION. The constant has one image per embedding of K, and they are
// Galois-conjugate. The correct one is not a matter of taste: the conjugate image describes the
// CONJUGATE integrand, whose residues do not have places on our curve. So the branches are tried
// and the one that actually yields places is taken — a self-validating criterion, and the same
// exact-verification principle used elsewhere rather than an assumption about branch order.
// (Branch indices are NOT comparable between orbits: each orbit descends into its own field, so
// one orbit may resolve on branch 0 and another on branch 1.)
//
// Returns ok=false when no branch produces places, leaving the caller's decline path intact.
func residuePlacesViaDescent(
	orbit, minPoly *polynomial.PolyOverField,
	constVar string,
	A *AlgebraicFunction,
	DPrime, den *polynomial.PolyOverField,
	basis *IntegralBasis,
	consistent func(*ResidueFieldDescent) bool,
) ([]kResiduePlace, *ResidueFieldDescent, bool) {
	if orbit == nil || minPoly == nil || constVar == "" || A == nil || basis == nil {
		return nil, nil, false
	}
	probe, ok, err := DescendResidueFieldToQ(orbit, minPoly, constVar, 0)
	if err != nil || !ok || probe == nil {
		return nil, nil, false
	}
	for branch := 0; branch < probe.Branches; branch++ {
		d, ok, err := DescendResidueFieldToQ(orbit, minPoly, constVar, branch)
		if err != nil || !ok || d == nil {
			continue
		}
		if !d.VerifyConstImage(minPoly) {
			continue // the image must satisfy the constant's minimal polynomial exactly
		}
		if consistent != nil && !consistent(d) {
			continue // this branch disagrees with the embedding the residues were built under
		}
		aSub, e1 := polynomial.SubstituteConstantInPolyOverField(A.Rep, constVar, d.ConstImage)
		dpSub, e2 := polynomial.SubstituteConstantInPolyOverField(DPrime, constVar, d.ConstImage)
		denSub, e3 := polynomial.SubstituteConstantInPolyOverField(den, constVar, d.ConstImage)
		if e1 != nil || e2 != nil || e3 != nil || aSub == nil || dpSub == nil || denSub == nil {
			continue
		}
		k := &kArith{P: d.Descended, zVar: d.Descended.Var, residueFieldCoeffs: true}
		places, okP := kResiduePlaces(
			d.Descended, NewAlgebraicFunction(aSub, basis.Extension), dpSub, denSub, basis, k)
		if okP && len(places) > 0 {
			return places, d, true
		}
	}
	return nil, nil, false
}

// constImageMatchesEmbedding builds the consistency predicate for residuePlacesViaDescent.
//
// Each orbit descends into its OWN residue field, so descent branch indices are not comparable
// between orbits: one orbit may resolve on branch 0 and another on branch 1 and still agree.
// What must agree is the VALUE of the algebraic constant. Evaluating a descent's ConstImage at
// that orbit's residues — which are elements of the common field L — gives the constant as an
// element of L, and every orbit must produce the SAME element, namely the image recorded on the
// common residue field's embedding.
//
// Without this, residues and places can be built under conjugate embeddings: every shape and
// degree still matches, the places are individually on their own curve, and the assembled
// divisor describes neither the integrand nor its conjugate. That is the silent failure mode
// the ConstEmbedding documentation warns about, made checkable here.
func constImageMatchesEmbedding(crf *CommonResidueField, orbitIndex int) func(*ResidueFieldDescent) bool {
	if crf == nil || crf.SF == nil || crf.Emb == nil {
		return nil
	}
	return func(d *ResidueFieldDescent) bool {
		if d == nil || d.ConstImage == nil {
			return false
		}
		for _, root := range crf.Roots {
			if root.OrbitIndex != orbitIndex {
				continue
			}
			val, ok := crf.SF.EvalRationalPolyAtRoot(d.ConstImage, root.Coords)
			if !ok {
				return false
			}
			diff := make([]*big.Rat, len(val))
			for i := range val {
				diff[i] = new(big.Rat).Sub(val[i], crf.Emb.Image[i])
			}
			if !crf.SF.IsZeroVec(diff) {
				return false
			}
		}
		return true
	}
}

// kOrderLadderLogTerm runs the single-K-rational-place order ladder for one residue orbit, i.e.
// the l >= 2 rungs of Trager Ch.6: find the smallest multiple of the residue divisor that is
// principal and return the log term built from its generator (coefficient z/l).
//
// It is the ladder half of kResidueLogTermForFactor, split out so callers that have ALREADY run
// the order-1 divisor-sum construction do not pay for it twice. The scope conditions are the
// ladder's own: coefficients of P in Q(z), and a single K-rational residue place -- places over
// primes that stay nonlinear over K are invisible here, and their partial divisor would send the
// search after a divisor that cannot be principal.
func kOrderLadderLogTerm(
	P *polynomial.PolyOverField,
	A *AlgebraicFunction,
	DPrime *polynomial.PolyOverField,
	den *polynomial.PolyOverField,
	h *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	fields ...*polynomial.DifferentialField,
) (*LogTerm, bool) {
	if P == nil || P.Degree() < 2 || P.Var == "" || basis == nil || basis.Extension == nil || h == nil {
		return nil, false
	}
	if !polyOverFieldCoeffsInQOfVar(P, P.Var) {
		return nil, false
	}
	k := &kArith{P: P, zVar: P.Var}
	places, ok := kResiduePlaces(P, A, DPrime, den, basis, k)
	if !ok || len(places) != 1 {
		return nil, false
	}
	const kLadderBudget = 12
	work := newKWorkBudget(kStructuralWorkAllowance(basis))
	term, found, err := kLadderSearch(P, places[0].rho, places[0].r, h, basis, D, k,
		kLadderRungCapForAllowance(basis, kLadderBudget), work, true, fields...)
	if err != nil || !found {
		return nil, false
	}
	return term, true
}

// kLadderRungCapForAllowance caps how far the order ladder climbs, by charging each rung its
// ACTUAL cost against the structural allowance instead of one unit apiece.
//
// kWorkBudget's own contract is to count "only the operations whose cost actually grows with the
// problem", but the ladder charges a flat unit per rung while a rung's cost grows sharply with the
// order: rung l builds a candidate span of |basis|*(B + 2g + deg + 2) functions for B = l and
// l+1 and evaluates each along a branch series of depth l+2, so both the span and the depth grow
// with l. Measured on y^3 = 1-x^3 the rungs grow by roughly 1.8x apiece -- 0.3s at l=3 rising to
// 8s at l=8 -- so a flat charge lets a 512-unit allowance authorise minutes of work. That is the
// currency being blind to the cost, not the allowance being too large.
//
// This recomputes the rung cost from the ladder's own span and depth formulas and returns the last
// order whose cumulative cost the allowance actually covers. Exhausting it is an honest not-found,
// never a verdict, which is the same contract every other budget here carries; what it buys is
// that a declining integrand costs a fraction of a second rather than minutes. Orders beyond the
// cap are a coverage limit, and a deliberate one: before this path existed the ladder was not run
// here at all.
func kLadderRungCapForAllowance(basis *IntegralBasis, maxRung int) int {
	return kLadderRungCapForMode(basis, maxRung, false)
}

func kLadderRungCapForMode(basis *IntegralBasis, maxRung int, torsionOnly bool) int {
	if basis == nil || basis.Extension == nil || basis.Extension.MinimalPoly == nil {
		return maxRung
	}
	nBasis := len(basis.Elements)
	if nBasis <= 0 {
		nBasis = 1
	}
	g := Genus(basis)
	if g < 0 {
		g = 0
	}
	deg := basis.Extension.MinimalPoly.Degree()
	allowance := kStructuralWorkAllowance(basis)

	cumulative := 0
	cap := 1
	for l := 1; l <= maxRung; l++ {
		cost := 0
		for B := l; B <= l+1; B++ {
			if torsionOnly && B > l {
				continue
			}
			span := nBasis * (B + 2*g + deg + 2)
			cost += span * (l + 2)
		}
		if cumulative+cost > allowance {
			break
		}
		cumulative += cost
		cap = l
	}
	return cap
}
