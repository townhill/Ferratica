package polynomial

// The monomial expansion of the sine chart weight (RUBI 4.1.2.2: cos(u)^5*sin(u)^n/(a+b*sin(u)), the
// secant mirror). In U = sin(u) the image is U^e (1+U)^i (1-U)^j (a+b*U)^k P(U) with i, j integers: besides
// U and a+b*U (the two bases of a Gauss 2F1) there is only a rational function of U with poles at -1 and 1
// at most, so it is expanded exactly,
//
//	W(U) = P(U) (1+U)^i (1-U)^j = sum_t w_t U^t + sum_r alpha_r (1+U)^(-r) + sum_r beta_r (1-U)^(-r),
//
// each term w_t U^(e+t) (a+b*U)^k a Gauss 2F1 of integrate_trig_linear_chart.go's termAnswer (two linear
// forms) and each term alpha_r (1+U)^(-r) U^e (a+b*U)^k an Appell F1 (three forms), summed. The partial
// fractions (RUBI batch 24: csc(u)^k (a+b*sec(u))^n in the cos chart, i = j = -(k+1)/2) are those of
// Q(t)/(t^p (1-t)^q) with t = (1+U)/2, 1-U = 2(1-t): after the polynomial division Q = D t^p (1-t)^q + R,
//
//	R/(t^p (1-t)^q) = sum_{r=1..p} A_r t^(-r) + sum_{r=1..q} B_r (1-t)^(-r),
//	A_{p-k} = [t^k] R(t) (1-t)^(-q),  B_{q-k} = [s^k] R(1-s) (1-s)^(-p),  k >= 0,
//
// (the Taylor coefficients of R/(1-t)^q at t = 0 give the principal part at t = 0, and likewise at t = 1),
// with (1-t)^(-q) = sum_m C(q+m-1, m) t^m.

import (
	"math/big"
)

// monomialTerms is the list of terms of the expanded weight, or nil when the exponents of 1+U and 1-U are
// not integers in the cost bounds (a further base would be needed).
func (in *trigChartIntegrand) monomialTerms() []trigChartTerm {
	plus, okP := trigChartSmallInt(in.plus)
	minus, okM := trigChartSmallInt(in.minus)
	if !okP || !okM {
		return nil
	}
	poly := in.cofactor
	for i := 0; i < plus; i++ {
		poly = sicfPolyMul(poly, []sicfCoef{sicfInt(1), sicfInt(1)})
	}
	for i := 0; i < minus; i++ {
		poly = sicfPolyMul(poly, []sicfCoef{sicfInt(1), sicfInt(-1)})
	}
	p, q := 0, 0
	if plus < 0 {
		p = -plus
	}
	if minus < 0 {
		q = -minus
	}
	monoTerm := func(c sicfCoef, plusExp, minusExp int64, shift int64) trigChartTerm {
		return trigChartTerm{coef: c, plus: newExpForm(big.NewRat(plusExp, 1)), minus: newExpForm(big.NewRat(minusExp, 1)),
			more: []trigChartLinear{{lambda: sicfInt(0), mu: sicfInt(1), exp: in.mono.exp.plusConst(big.NewRat(shift, 1))}}}
	}
	var out []trigChartTerm
	if p == 0 && q == 0 {
		for t, c := range poly {
			if sicfNonzero(c) {
				out = append(out, monoTerm(c, 0, 0, int64(t)))
			}
		}
		return out
	}
	polyPart, alpha, beta := trigChartPartialFractions(poly, p, q)
	for t, c := range polyPart {
		if sicfNonzero(c) {
			out = append(out, monoTerm(c, 0, 0, int64(t)))
		}
	}
	for r, c := range alpha {
		if sicfNonzero(c) {
			out = append(out, monoTerm(c, -int64(r+1), 0, 0))
		}
	}
	for r, c := range beta {
		if sicfNonzero(c) {
			out = append(out, monoTerm(c, 0, -int64(r+1), 0))
		}
	}
	return out
}

// trigChartSmallInt reads an exponent form as an integer within the cofactor degree bound.
func trigChartSmallInt(f expForm) (int, bool) {
	c, ok := f.constant()
	if !ok || !c.IsInt() || !c.Num().IsInt64() {
		return 0, false
	}
	n := c.Num().Int64()
	if n > trigChartMaxCofactorDegree || n < -trigChartMaxCofactorDegree {
		return 0, false
	}
	return int(n), true
}

// trigChartPartialFractions writes N(U)/((1+U)^p (1-U)^q) = sum_t poly_t U^t + sum_r alpha[r-1] (1+U)^(-r) +
// sum_r beta[r-1] (1-U)^(-r) (see the file header).
func trigChartPartialFractions(n []sicfCoef, p, q int) (poly, alpha, beta []sicfCoef) {
	half := sicfNum(big.NewRat(1, 2))
	// Q(t) = N(2t - 1)
	Q := sicfPolySubst(n, sicfInt(2), sicfInt(-1))
	// divisor t^p (1-t)^q
	div := []sicfCoef{sicfInt(1)}
	for i := 0; i < p; i++ {
		div = sicfPolyMul(div, []sicfCoef{sicfInt(0), sicfInt(1)})
	}
	for i := 0; i < q; i++ {
		div = sicfPolyMul(div, []sicfCoef{sicfInt(1), sicfInt(-1)})
	}
	D, R := sicfPolyDivRem(Q, div)
	// binom(q+m-1, m) is the coefficient of t^m in (1-t)^(-q); it is 1 at m = 0 for every q >= 0 (including
	// q = 0, where big.Int.Binomial(-1, 0) would return 0).
	binom := func(a, b int) *big.Rat {
		if b == 0 {
			return big.NewRat(1, 1)
		}
		return new(big.Rat).SetInt(new(big.Int).Binomial(int64(a), int64(b)))
	}
	coeff := func(poly []sicfCoef, k int) sicfCoef {
		if k < len(poly) {
			return poly[k]
		}
		return sicfInt(0)
	}
	// A_{p-k} = sum_{m<=k} R_{k-m} C(q+m-1, m)
	alphaT := make([]sicfCoef, p)
	for k := 0; k < p; k++ {
		acc := sicfInt(0)
		for m := 0; m <= k; m++ {
			acc = sicfAdd(acc, sicfMulRat(coeff(R, k-m), binom(q+m-1, m)))
		}
		alphaT[p-k-1] = acc
	}
	// B_{q-k} with R(1-s) and (1-s)^(-p)
	Rs := sicfPolySubst(R, sicfInt(-1), sicfInt(1))
	betaT := make([]sicfCoef, q)
	for k := 0; k < q; k++ {
		acc := sicfInt(0)
		for m := 0; m <= k; m++ {
			acc = sicfAdd(acc, sicfMulRat(coeff(Rs, k-m), binom(p+m-1, m)))
		}
		betaT[q-k-1] = acc
	}
	// back to U: t^(-r) = 2^r (1+U)^(-r), (1-t)^(-r) = 2^r (1-U)^(-r), D(t) = D((1+U)/2); all times 2^-(p+q)
	scale := new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Lsh(big.NewInt(1), uint(p+q)))
	poly = sicfPolySubst(D, half, half)
	for i := range poly {
		poly[i] = sicfMulRat(poly[i], scale)
	}
	alpha = make([]sicfCoef, p)
	for r := 1; r <= p; r++ {
		alpha[r-1] = sicfMulRat(alphaT[r-1], new(big.Rat).Mul(scale, new(big.Rat).SetInt(new(big.Int).Lsh(big.NewInt(1), uint(r)))))
	}
	beta = make([]sicfCoef, q)
	for r := 1; r <= q; r++ {
		beta[r-1] = sicfMulRat(betaT[r-1], new(big.Rat).Mul(scale, new(big.Rat).SetInt(new(big.Int).Lsh(big.NewInt(1), uint(r)))))
	}
	return poly, alpha, beta
}

// sicfPolyDivRem divides a by b (b with a nonzero rational-or-symbolic leading coefficient): a = quo*b + rem,
// deg rem < deg b.
func sicfPolyDivRem(a, b []sicfCoef) (quo, rem []sicfCoef) {
	b = sicfPolyTrim(b)
	rem = append([]sicfCoef(nil), sicfPolyTrim(a)...)
	db := len(b) - 1
	if len(rem)-1 < db {
		return []sicfCoef{sicfInt(0)}, rem
	}
	quo = make([]sicfCoef, len(rem)-db)
	for i := range quo {
		quo[i] = sicfInt(0)
	}
	lead := b[db]
	for len(rem)-1 >= db && len(rem) > 0 {
		dr := len(rem) - 1
		c := sicfDiv(rem[dr], lead)
		quo[dr-db] = c
		for i := 0; i <= db; i++ {
			rem[dr-db+i] = sicfSub(rem[dr-db+i], sicfMul(c, b[i]))
		}
		rem = sicfPolyTrim(rem[:dr])
		if len(rem) == 1 && !sicfNonzero(rem[0]) && db == 0 {
			break
		}
	}
	return quo, rem
}
