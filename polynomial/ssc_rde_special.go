package polynomial

import (
	"fmt"
	"math/big"
	"sort"
)

// Bronstein's special part of the denominator, hyperexponential case, for the parametric Risch
// differential equation -- together with the exact cancellation test it depends on.
//
// Source: Bronstein/Chapter 7/page_236.png and page_237.png, printed pp. 220-221 (Symbolic
// Integration I, Section 7.1), and page_245.png, printed p. 229, for the degree bound.
//
// WHY THIS EXISTS. ParamRdeNormalDenominator (p. 219) only clears the NORMAL part of the
// denominator; its contract is that the solution q lies in k<t>, and for hyperexponential t,
// k<t> = k[t, 1/t] (eq. 5.1). Solutions may therefore carry NEGATIVE powers of t even when every
// coefficient of the equation is a polynomial. Bounding that valuation is this step's job. Without
// it the parametric RDE searched only k[t], missed B = 1/t1 in
//
//	int (1+x)*exp(x + x*exp(x)) dx = exp(x*exp(x)),
//
// and -- because the candidate search there happened to be exhaustive -- reported that absence
// as a proof. That was a false negative (Ferratica-wflm.13).
//
// THE CANCELLATION TEST MUST BE EXACT. Both this step (p. 221) and the degree bound (p. 229) ask
// whether alpha = s*eta + Dz/z for some s in Z and z in k*, with eta = Dt/t. The repository's
// IsDerivativeOfLogPlusMultiple answers "no" whenever a bounded search over s in [-8, 8] fails,
// so it cannot distinguish "no such s" from "not found". A missed s under-bounds the valuation
// here and the degree there, and both lose solutions. sscLogDerivativeShift returns THREE values:
// found, proven absent, or undecided -- and undecided propagates as ErrParametricRischDEUnsupported,
// never as "no solution".

// sscLogDerivativeShift decides whether alpha = s*eta + Dz/z for some s in Z and z in k*.
//
// It returns (s, found, decided). decided=false means the question could not be settled, and the
// caller must not act as if no s exists. When found, s is the unique such integer (Bronstein
// Lemma 6.2.2).
//
// Exact over Q(x): a logarithmic derivative Dz/z of z in Qbar(x)* is sum n_i/(x - a_i), so it
// has ZERO polynomial part. Hence the polynomial parts must satisfy P_alpha = s * P_eta, which
// FORCES s whenever P_eta != 0; the proper remainder alpha - s*eta is then tested exactly by
// sscIsLogDerivativeOverQx. Beyond Q(x) only a verified positive is accepted.
func sscLogDerivativeShift(alpha, eta *RationalFunc, D *DiffOperator) (int, bool, bool) {
	if alpha == nil || eta == nil || D == nil {
		return 0, false, false
	}
	alpha = alpha.Simplify()
	eta = eta.Simplify()
	if eta.IsZero() {
		// t would not be hyperexponential; the question does not arise here.
		return 0, false, false
	}

	// A verified positive answer settles it, whatever the field: s is unique.
	if u, m, ok := IsDerivativeOfLogPlusMultiple(alpha, eta, D); ok && u != nil && !u.IsZero() {
		rem := alpha.Sub(eta.Mul(NewRationalConst(big.NewRat(int64(m), 1)))).Simplify()
		if D.DerivRationalFunc(u).Div(u).Sub(rem).Simplify().IsZero() {
			return m, true, true
		}
	}

	x, ok := sscSingleBaseVariable(D, alpha, eta)
	if !ok {
		return 0, false, false
	}

	if x == "" {
		// alpha and eta are both constants. Constants have zero polynomial part only when zero,
		// so alpha - s*eta must vanish identically: s = alpha/eta, which must be an integer.
		ratio, isRat := rationalFuncAsRat(alpha.Div(eta).Simplify())
		if !isRat {
			return 0, false, false
		}
		if !ratio.IsInt() || !ratio.Num().IsInt64() {
			return 0, false, true
		}
		return int(ratio.Num().Int64()), true, true
	}

	pAlpha, rAlpha, err := sscPolynomialAndProperParts(alpha, x)
	if err != nil {
		return 0, false, false
	}
	pEta, rEta, err := sscPolynomialAndProperParts(eta, x)
	if err != nil {
		return 0, false, false
	}

	if pEta.IsZero() {
		if !pAlpha.IsZero() {
			// alpha - s*eta has polynomial part pAlpha != 0 for every s: never a log derivative.
			return 0, false, true
		}
		// s is not fixed by the polynomial parts; settling it needs a residue analysis that is
		// not implemented. Undecided, not negative.
		return 0, false, false
	}

	ratio, isRat := rationalFuncAsRat(pAlpha.Div(pEta).Simplify())
	if !isRat {
		// The ratio of the polynomial parts is not even a constant: no integer s can work.
		if !rationalFuncDependsOnVar(pAlpha.Div(pEta).Simplify(), x) {
			return 0, false, false
		}
		return 0, false, true
	}
	if !ratio.IsInt() || !ratio.Num().IsInt64() {
		return 0, false, true
	}
	s := int(ratio.Num().Int64())

	proper := rAlpha.Sub(rEta.Mul(NewRationalConst(big.NewRat(int64(s), 1)))).Simplify()
	isLog, err := sscIsLogDerivativeOverQx(proper, x)
	if err != nil {
		return 0, false, false
	}
	return s, isLog, true
}

// sscSingleBaseVariable reports whether alpha and eta together mention at most one variable, and
// that variable has derivative 1 -- i.e. both lie in Q(x). It returns "" when they mention none.
func sscSingleBaseVariable(D *DiffOperator, rs ...*RationalFunc) (string, bool) {
	vars := map[string]bool{}
	for _, r := range rs {
		if r == nil {
			continue
		}
		collectPolyVariablesHelper(r.Num, vars)
		collectPolyVariablesHelper(r.Den, vars)
	}
	if len(vars) == 0 {
		return "", true
	}
	if len(vars) != 1 {
		return "", false
	}
	var x string
	for v := range vars {
		x = v
	}
	dx, ok := D.VarDeriv[x]
	if !ok || dx == nil || !dx.Simplify().IsOne() {
		return "", false
	}
	return x, true
}

// sscPolynomialAndProperParts splits r in Q(x) as P + R with P a polynomial and R proper.
func sscPolynomialAndProperParts(r *RationalFunc, x string) (*RationalFunc, *RationalFunc, error) {
	r = r.Simplify()
	if r.IsZero() {
		return rationalZero, rationalZero, nil
	}
	num, err := polyMVToPolyOverFieldByVar(r.Num, x)
	if err != nil {
		return nil, nil, err
	}
	den, err := polyMVToPolyOverFieldByVar(r.Den, x)
	if err != nil {
		return nil, nil, err
	}
	q, rem, err := PolyDivide(num, den)
	if err != nil {
		return nil, nil, err
	}
	qRF, err := polyOverFieldToRF(q)
	if err != nil {
		return nil, nil, err
	}
	remRF, err := polyOverFieldToRF(rem)
	if err != nil {
		return nil, nil, err
	}
	denRF, err := polyOverFieldToRF(den)
	if err != nil {
		return nil, nil, err
	}
	return qRF.Simplify(), remRF.Div(denRF).Simplify(), nil
}

// sscIsLogDerivativeOverQx decides exactly whether r in Q(x) equals Dz/z for some z in Qbar(x)*.
//
// Such an element is sum_j n_j/(x - a_j) with integer n_j: proper, with a squarefree denominator.
// Since r has rational coefficients, the residues at Galois-conjugate roots are conjugate, and
// integers are fixed by Galois, so they are EQUAL across each irreducible factor p_i over Q.
// Hence r must equal sum_i n_i p_i'/p_i over the irreducible factors of its denominator, with
// every n_i an integer. That membership is an exact linear question.
func sscIsLogDerivativeOverQx(r *RationalFunc, x string) (bool, error) {
	if r == nil {
		return false, fmt.Errorf("sscIsLogDerivativeOverQx: nil element")
	}
	r = r.Simplify()
	if r.IsZero() {
		return true, nil
	}
	num, err := polyMVToPolyOverFieldByVar(r.Num, x)
	if err != nil {
		return false, err
	}
	den, err := polyMVToPolyOverFieldByVar(r.Den, x)
	if err != nil {
		return false, err
	}
	if num.Degree() >= den.Degree() {
		// Not proper: a nonzero polynomial part. Never a log derivative.
		return false, nil
	}
	denPrime, err := den.Differentiate()
	if err != nil {
		return false, err
	}
	g, err := PolyGCD(den, denPrime)
	if err != nil {
		return false, err
	}
	if normalizePolyOverFieldInput(g).Degree() > 0 {
		// A repeated factor means a pole of order >= 2.
		return false, nil
	}

	factors, err := FactorUnivariateQ(den)
	if err != nil {
		return false, err
	}
	seen := map[string]bool{}
	var basis []*RationalFunc
	var keys []string
	for _, p := range factors {
		p = normalizePolyOverFieldInput(p)
		if p.Degree() <= 0 {
			continue
		}
		key := p.String()
		if seen[key] {
			continue
		}
		seen[key] = true
		keys = append(keys, key)
		pPrime, err := p.Differentiate()
		if err != nil {
			return false, err
		}
		pRF, err := polyOverFieldToRF(p)
		if err != nil {
			return false, err
		}
		pPrimeRF, err := polyOverFieldToRF(pPrime)
		if err != nil {
			return false, err
		}
		basis = append(basis, pPrimeRF.Div(pRF).Simplify())
	}
	sort.Strings(keys)
	if len(basis) == 0 {
		return false, nil
	}

	coeffs, ok, err := solveConstantLinearCombinationRFQ(r, basis)
	if err != nil || !ok {
		// Not in the span: not a log derivative with this denominator, which is the only one
		// possible. A solver error is surfaced rather than read as a negative.
		return false, err
	}
	for _, c := range coeffs {
		if c == nil || c.IsZero() {
			continue
		}
		q, isRat := rationalFuncAsRat(c)
		if !isRat || !q.IsInt() {
			return false, nil
		}
	}
	return true, nil
}

// sscValuation returns nu_t(r), the order of r at t = 0, and false for r = 0 (valuation +inf).
func sscValuation(r *RationalFunc, t string) (int, bool, error) {
	if r == nil {
		return 0, false, nil
	}
	r = r.Simplify()
	if r.IsZero() {
		return 0, false, nil
	}
	num, err := polyMVToPolyOverFieldByVar(r.Num, t)
	if err != nil {
		return 0, false, err
	}
	den, err := polyMVToPolyOverFieldByVar(r.Den, t)
	if err != nil {
		return 0, false, err
	}
	_, numOrd := polyOverFieldDegreeAndOrder(num)
	_, denOrd := polyOverFieldDegreeAndOrder(den)
	return numOrd - denOrd, true, nil
}

// sscParamRdeSpecialDenomExp is Bronstein's ParamRdeSpecialDenomExp (p. 221):
//
//	Given a in k[t], b in k<t>, g_1..g_m in k(t), Dt/t = eta in k, a != 0, gcd(a, t) = 1,
//	return (abar, bbar, gbar_1..gbar_m, h) with abar, bbar, h in k[t], gbar_i in k(t), such
//	that for any solution c_i and q in k<t> of aDq + bq = sum c_i g_i, r = qh in k[t] satisfies
//	abar Dr + bbar r = sum c_i gbar_i.
//
//	p <- t
//	n_b <- nu_p(b), n_c <- min_i nu_p(g_i)
//	n <- min(0, n_c - min(0, n_b))
//	if n_b = 0: alpha <- Remainder(-b/a, p); if alpha = s Dt/t + Dz/z then n <- min(n, s)
//	N <- max(0, -n_b)
//	return (a p^N, (b + n a Dp/p) p^N, g_i p^(N-n), p^(-n))
//
// Dp/p = Dt/t = eta. The cancellation test is sscLogDerivativeShift; an undecided answer is
// returned as ErrParametricRischDEUnsupported.
func sscParamRdeSpecialDenomExp(
	a *PolyOverField, b *RationalFunc, g []*RationalFunc, eta *RationalFunc, D *DiffOperator, t string,
) (*PolyOverField, *PolyOverField, []*RationalFunc, *PolyOverField, error) {
	a = normalizePolyOverFieldInput(a)
	if a.IsZero() {
		return nil, nil, nil, nil, fmt.Errorf("sscParamRdeSpecialDenomExp: a must be nonzero")
	}
	aRF, err := polyOverFieldToRF(a)
	if err != nil {
		return nil, nil, nil, nil, err
	}
	// gcd(a, t) = 1 means a does not vanish at t = 0.
	if substituteVarInRationalFunc(aRF, t, rationalZero).Simplify().IsZero() {
		return nil, nil, nil, nil, &ErrParametricRischDEUnsupported{
			Stage: "special denominator", Detail: "a is divisible by t, violating gcd(a, t) = 1"}
	}
	if b == nil {
		b = rationalZero
	}

	nb, bFinite, err := sscValuation(b, t)
	if err != nil {
		return nil, nil, nil, nil, err
	}
	ncSet := false
	nc := 0
	for _, gi := range g {
		v, finite, err := sscValuation(gi, t)
		if err != nil {
			return nil, nil, nil, nil, err
		}
		if !finite {
			continue
		}
		if !ncSet || v < nc {
			nc, ncSet = v, true
		}
	}

	minNb := 0
	if bFinite && nb < 0 {
		minNb = nb
	}
	n := 0
	if ncSet && nc-minNb < 0 {
		n = nc - minNb
	}

	if bFinite && nb == 0 {
		// alpha = -b(0)/a(0), in k.
		alpha := substituteVarInRationalFunc(rationalZero.Sub(b).Div(aRF).Simplify(), t, rationalZero).Simplify()
		s, found, decided := sscLogDerivativeShift(alpha, eta, D)
		if !decided {
			return nil, nil, nil, nil, &ErrParametricRischDEUnsupported{
				Stage: "special denominator",
				Detail: fmt.Sprintf("could not decide whether %s = s*(%s) + Dz/z; the valuation "+
					"bound on the solution is therefore unknown", alpha.String(), eta.String())}
		}
		if found && s < n {
			n = s
		}
	}

	N := 0
	if bFinite && nb < 0 {
		N = -nb
	}

	tRF := NewRationalFunc(NewPolyVar(t), polyOne).Simplify()
	tN := powRationalFuncIntFromInt(tRF, N)

	aBarRF := aRF.Mul(tN).Simplify()
	bBarRF := b.Add(aRF.Mul(eta).Mul(NewRationalConst(big.NewRat(int64(n), 1)))).Mul(tN).Simplify()

	aBar, err := rationalToPolyOverFieldExact(aBarRF, t)
	if err != nil {
		return nil, nil, nil, nil, fmt.Errorf("sscParamRdeSpecialDenomExp: a*t^N is not a polynomial: %w", err)
	}
	bBar, err := rationalToPolyOverFieldExact(bBarRF, t)
	if err != nil {
		// b was supposed to lie in k<t> = k[t, 1/t]; a non-special denominator means the normal
		// step's contract was violated upstream.
		return nil, nil, nil, nil, &ErrParametricRischDEUnsupported{
			Stage:  "special denominator",
			Detail: fmt.Sprintf("(b + n a eta) t^N = %s is not a polynomial in %s", bBarRF.String(), t)}
	}

	shift := powRationalFuncIntFromInt(tRF, N-n)
	gBar := make([]*RationalFunc, len(g))
	for i, gi := range g {
		if gi == nil {
			gi = rationalZero
		}
		gBar[i] = gi.Mul(shift).Simplify()
	}

	h, err := rationalToPolyOverFieldExact(powRationalFuncIntFromInt(tRF, -n), t)
	if err != nil {
		return nil, nil, nil, nil, fmt.Errorf("sscParamRdeSpecialDenomExp: t^(-n) is not a polynomial: %w", err)
	}
	return aBar, bBar, gBar, h, nil
}
