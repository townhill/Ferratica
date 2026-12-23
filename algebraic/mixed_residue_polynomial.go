package algebraic

import (
	"errors"
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// The residue polynomial R(z) of Bronstein 1990 Prop 2.6 (p.136), for the resultant criterion
// (mixed_resultant_criterion.go) and the log part on a general curve (mixed_general_log_part.go).
// Ferratica-6nbz4 split it out of mixed_resultant_criterion.go and added the two exact
// shortcuts below.
//
// R(z) = res_θ(N, T) with N(z, θ) = res_y(F, A − z·T'), z a symbol throughout. Each resultant is
// evaluated through an identity that follows from the product formulas of Lang, Algebra, Ch. IV
// §8, p.203 (read off the rendered page: Prop 8.3 and formulas (2)-(3)), and by a remainder
// sequence when the identity does not apply:
//
//   - N from the traces of the powers of A and the Newton identities (residueNormByTraces);
//   - res_θ(N, T) from the remainders of N modulo coprime factors of T
//     (residuePolynomialFromReducedNorm).
//
// Both are identities of polynomials, not approximations, and nothing is sampled or
// interpolated. TestMixedResiduePolynomialFromReducedNorm compares each with the plain
// resultant, including the signs.

// residuePolynomial computes R(z) = res_θ(res_y(F, A − z·T'), T) as a polynomial in z over k.
func (in *mixedResultantInput) residuePolynomial() (*polynomial.PolyOverField, string) {
	normT, why := in.residueNorm()
	if normT == nil {
		return nil, why
	}
	return in.residuePolynomialFromNorm(normT)
}

// residueNorm computes res_y(F, A − z·T') as a polynomial in θ whose coefficients are polynomials
// in z over k. At z = c it is, up to sign, the norm of A − c·T' from K to k(θ).
func (in *mixedResultantInput) residueNorm() (*polynomial.PolyOverField, string) {
	tPrime, err := polyOverFieldToRationalFuncExact(in.TPrime)
	if err != nil || tPrime == nil {
		return nil, "T' could not be read as a rational function"
	}
	norm := in.residueNormByTraces(tPrime)
	if norm == nil {
		var why string
		if norm, why = in.residueNormByResultant(tPrime); norm == nil {
			return nil, "res_y: " + why
		}
	}
	norm = norm.Simplify()
	if rationalFuncHasVar(norm, in.y) || rationalFuncDenominatorHasVar(norm, in.t) || rationalFuncDenominatorHasVar(norm, mixedResultantZVar) {
		return nil, "res_y(F, A − z·T') is not a polynomial in θ and z over k"
	}
	normT, ok := rationalFuncAsPolyInVar(norm, in.t, in.y)
	if !ok {
		return nil, "res_y(F, A − z·T') could not be read as a polynomial in θ"
	}
	return normT, ""
}

// residueNormByResultant is res_y(F, A − z·T') by a remainder sequence in y over k(θ, z).
func (in *mixedResultantInput) residueNormByResultant(tPrime *polynomial.RationalFunc) (*polynomial.RationalFunc, string) {
	G := in.A.Add(polynomial.NewPolyOverFieldConst(mxVarRF(mixedResultantZVar).Mul(tPrime).Neg()))
	return mixedResultantStep(in.F, G)
}

// residueNormByTraces is the same resultant from the traces of the powers of A, or nil when F is
// not monic of degree n or a trace is not available.
//
// For monic F, res_y(F, G) = Π_j G(β_j) over the roots β_j of F (Lang, Algebra, Ch. IV §8,
// formula (2), p.203, with leading coefficient v_0 = 1). With a_j = A(β_j) this is
//
//	Π_j (a_j − z·T') = (−1)^n·χ(z·T'),   χ(λ) = Π_j (λ − a_j) = λ^n + Ẽ_1·λ^{n−1} + … + Ẽ_n.
//
// The power sums of the a_j are P_i = Σ_j a_j^i = Tr(A^i), the trace from K to k(θ), and the
// Newton identities i·Ẽ_i = −P_i − Σ_{k=1}^{i−1} P_k·Ẽ_{i−k} (van Hoeij 2002, eq. (2), p.171) give
// the Ẽ_i in characteristic 0.
//
// The remainder sequence works in the three variables of k(θ, z) and took 30 s on a sextic curve
// and 9 s on a quartic, against 0.8 s and 0.4 s this way: the powers of A stay in k[θ][y], and z
// enters only in the last line.
func (in *mixedResultantInput) residueNormByTraces(tPrime *polynomial.RationalFunc) *polynomial.RationalFunc {
	lc := in.F.LeadingCoeff()
	if in.n < 1 || in.F.Degree() != in.n || lc == nil || !lc.IsOne() || in.A == nil || in.A.Degree() >= in.n {
		return nil
	}
	ext := NewAlgebraicExtension(in.F, in.t, in.y)
	a := NewAlgebraicFunction(in.A, ext)
	power := a
	sums := make([]*polynomial.RationalFunc, in.n+1)
	for i := 1; i <= in.n; i++ {
		if i > 1 {
			power = power.Mul(a)
		}
		if power == nil || power.Rep == nil {
			return nil
		}
		tr, err := ext.Trace(power)
		if err != nil || tr == nil {
			return nil
		}
		sums[i] = tr
	}
	e := make([]*polynomial.RationalFunc, in.n+1)
	e[0] = polynomial.NewRationalOne()
	for i := 1; i <= in.n; i++ {
		acc := sums[i]
		for k := 1; k < i; k++ {
			acc = acc.Add(sums[k].Mul(e[i-k]))
		}
		e[i] = acc.Neg().Div(polynomial.NewRationalConst(big.NewRat(int64(i), 1)))
	}
	// χ(w) at w = z·T', by Horner's rule.
	w := mxVarRF(mixedResultantZVar).Mul(tPrime)
	norm := polynomial.NewRationalZero()
	for i := 0; i <= in.n; i++ {
		norm = norm.Mul(w).Add(e[i])
	}
	if in.n%2 != 0 {
		norm = norm.Neg()
	}
	return norm
}

// residuePolynomialFromNorm eliminates θ: R(z) = res_θ(normT, T).
func (in *mixedResultantInput) residuePolynomialFromNorm(normT *polynomial.PolyOverField) (*polynomial.PolyOverField, string) {
	byZ, _ := in.normModuloT(normT)
	return in.residuePolynomialFromReducedNorm(normT, byZ)
}

// normModuloT writes the norm N(z, θ) of residueNorm as Σ_j z^j·N_j(θ) and returns the N_j
// modulo T: all that R(z) and the places over T depend on. The reduction is done one coefficient
// of z at a time, over k, so that no arithmetic in k(z) is needed. ok = false when N is not of
// that shape.
func (in *mixedResultantInput) normModuloT(normT *polynomial.PolyOverField) ([]mxPoly, bool) {
	T, err := mxFromPolyOverField(in.T, in.t)
	if err != nil || normT == nil || normT.Degree() < 0 || mxDeg(T) < 1 {
		return nil, false
	}
	var byZ []mxPoly
	for i, coef := range coeffsFromPoly(normT, normT.Degree()+1) {
		if mxRFZero(coef) {
			continue
		}
		inZ, ok := rationalFuncAsPolyInVar(coef, mixedResultantZVar, in.t, in.y)
		if !ok {
			return nil, false
		}
		for j, c := range coeffsFromPoly(inZ, max(inZ.Degree(), 0)+1) {
			if mxRFZero(c) {
				continue
			}
			for len(byZ) <= j {
				byZ = append(byZ, nil)
			}
			byZ[j] = mxAdd(byZ[j], mxMonomial(c, i))
		}
	}
	for j := range byZ {
		if mxDeg(byZ[j]) >= mxDeg(T) {
			byZ[j] = mxMod(byZ[j], T)
		}
	}
	return byZ, true
}

// residuePolynomialFromReducedNorm returns R(z) = res_θ(N, T) from the norm reduced modulo T,
// N ≡ Σ_j z^j·byZ[j].
//
// By the product formula Res(f, g) = (−1)^{nm}·w_0^n·Π_j f(u_j) (Lang, Algebra, Ch. IV §8,
// formula (3), p.203: n = deg f, m = deg g, w_0 the leading coefficient of g and u_j its roots):
//
//   - the resultant is multiplicative in g: for T = lc(T)·Π_i T_i with the T_i monic,
//     res_θ(N, T) = lc(T)^{deg N}·Π_i res_θ(N, T_i);
//   - N(u_j) = r(u_j) at the roots of T_i for r = N mod T_i, so
//     res_θ(N, T_i) = (−1)^{(deg N − deg r)·deg T_i}·res_θ(r, T_i).
//
// N has θ-degree up to n times that of A, and a remainder sequence on (N, T) carries coefficients
// of that size through every step. Measured on quartic curves: 8 s against 0.5 s for deg T = 4
// over Q(x), and 37 s against 0.25 s for deg T = 3 over Q(x, exp x), where the split of T at the
// branch points of y (poleFactors) leaves a quadratic and a linear factor. With no reduced norm
// (byZ = nil) the resultant is taken of N and T as they stand.
func (in *mixedResultantInput) residuePolynomialFromReducedNorm(normT *polynomial.PolyOverField, byZ []mxPoly) (*polynomial.PolyOverField, string) {
	rPoly, why := in.resultantFromReducedNorm(normT, byZ)
	if rPoly == nil && why == "" {
		rPoly, why = mixedResultantStep(normT, in.T)
	}
	if rPoly == nil {
		return nil, "res_θ: " + why
	}
	r := rPoly.Simplify()
	if rationalFuncHasVar(r, in.t) || rationalFuncHasVar(r, in.y) || rationalFuncDenominatorHasVar(r, mixedResultantZVar) {
		return nil, "res_θ did not eliminate θ"
	}
	R, ok := rationalFuncAsPolyInVar(r, mixedResultantZVar, in.t)
	if !ok {
		return nil, "R could not be read as a polynomial in z"
	}
	// The leading z-coefficient is res_θ((−T')^n, T) up to a unit of k, nonzero because T is
	// normal: any other degree means the computation is not the one the theorem describes.
	if R.IsZero() || R.Degree() != in.n*in.T.Degree() {
		return nil, fmt.Sprintf("R has z-degree %d, expected n·deg T = %d", R.Degree(), in.n*in.T.Degree())
	}
	return R, ""
}

// resultantFromReducedNorm is the right-hand side of the two identities above. It returns
// (nil, "") when the reduced norm cannot be used, and the caller then takes the resultant directly.
func (in *mixedResultantInput) resultantFromReducedNorm(normT *polynomial.PolyOverField, byZ []mxPoly) (*polynomial.RationalFunc, string) {
	T, err := mxFromPolyOverField(in.T, in.t)
	if err != nil || len(byZ) == 0 || normT == nil || mxDeg(T) < 1 {
		return nil, ""
	}
	res := polynomial.NewRationalOne()
	for i := 0; i < normT.Degree(); i++ {
		res = res.Mul(mxLC(T))
	}
	z := mxVarRF(mixedResultantZVar)
	for _, factor := range in.poleFactors(T) {
		var r mxPoly
		zPower := polynomial.NewRationalOne()
		for _, nj := range byZ {
			r = mxAdd(r, mxScale(mxMod(nj, factor), zPower))
			zPower = zPower.Mul(z)
		}
		part, ok := in.resultantOfRemainder(r, factor, normT.Degree())
		if !ok {
			return nil, ""
		}
		res = res.Mul(part)
	}
	return res, ""
}

// resultantOfRemainder returns res_θ(N, P) for a monic P and an N of θ-degree normDegree with
// N ≡ r modulo P, r of degree below deg P: (−1)^{(deg N − deg r)·deg P}·res_θ(r, P).
func (in *mixedResultantInput) resultantOfRemainder(r, P mxPoly, normDegree int) (*polynomial.RationalFunc, bool) {
	d, rho := mxDeg(P), mxDeg(r)
	var res *polynomial.RationalFunc
	switch {
	case rho < 0:
		return polynomial.NewRationalZero(), true
	case rho == 0:
		// The resultant of a constant c and P is c^{deg P} (formula (3) with n = 0).
		res = polynomial.NewRationalOne()
		for i := 0; i < d; i++ {
			res = res.Mul(mxAt(r, 0))
		}
	default:
		rPoly, ok := rationalFuncAsPolyInVar(mxToRF(r, in.t), in.t, in.y)
		if !ok {
			return nil, false
		}
		pPoly, ok := rationalFuncAsPolyInVar(mxToRF(P, in.t), in.t, in.y)
		if !ok {
			return nil, false
		}
		if res, _ = mixedResultantStep(rPoly, pPoly); res == nil {
			return nil, false
		}
	}
	if (normDegree-rho)*d%2 != 0 {
		res = res.Neg()
	}
	return res, true
}

// poleFactors returns monic, pairwise coprime polynomials whose product is T/lc(T): the part of
// the squarefree T over the branch points of y, gcd(T, disc_y F), and the rest. A full
// factorization of T over k would split further; this one costs a gcd.
func (in *mixedResultantInput) poleFactors(T mxPoly) []mxPoly {
	monic := mxMonic(T)
	disc := in.discriminant()
	if mxIsZero(disc) {
		return []mxPoly{monic}
	}
	branch := mxGCD(monic, disc)
	if mxDeg(branch) < 1 || mxDeg(branch) >= mxDeg(monic) {
		return []mxPoly{monic}
	}
	rest, ok := mxExactDiv(monic, branch)
	if !ok || mxDeg(rest) < 1 {
		return []mxPoly{monic}
	}
	return []mxPoly{branch, mxMonic(rest)}
}

// discriminant returns res_y(F, ∂F/∂y) as a polynomial in θ, computed once; nil when it is not
// available.
func (in *mixedResultantInput) discriminant() mxPoly {
	if in.discSet {
		return in.disc
	}
	in.discSet = true
	dF, err := in.F.Differentiate()
	if err != nil || dF == nil {
		return nil
	}
	res, why := mixedResultantStep(in.F, dF)
	if res == nil || why != "" {
		return nil
	}
	if disc, err := mxPolyFromRF(res.Simplify(), in.t); err == nil {
		in.disc = disc
	}
	return in.disc
}

// mixedResultantStep returns the resultant of a and b in their common main variable as a
// rational function, continuing with exact unbounded PRS if the metered computation declines.
func mixedResultantStep(a, b *polynomial.PolyOverField) (*polynomial.RationalFunc, string) {
	res, err := polynomial.ResultantWithFieldBudgets(a, b, nil, maxParametricResidueResultantBits, maxParametricResidueResultantWork)
	if errors.Is(err, polynomial.ErrCoefficientWorkBudget) {
		res, err = polynomial.Resultant(a, b)
	}
	if err != nil {
		return nil, err.Error()
	}
	if res != nil && res.IsZero() {
		// A common factor: the resultant is 0 (R(z) at a residue, in resultantFromReducedNorm).
		return polynomial.NewRationalZero(), ""
	}
	if res == nil || res.Degree() != 0 {
		return nil, "the resultant did not eliminate the main variable"
	}
	if res.Const == nil {
		return polynomial.NewRationalZero(), ""
	}
	return res.Const, ""
}
