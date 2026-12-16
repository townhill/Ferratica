package polynomial

// A second certificate that h(v) = K * prod_j B_j(v)^(m_j) * G(v) has no elementary antiderivative in v, for a
// POLYNOMIAL cofactor G (Ferratica-fywtx). The certificate of power_image_nonelementary_certificate.go
// needs a simple pole of the cofactor (its hypothesis (d)); RUBI 1.1.1.4 rows 138-140, 143, 144,
// (a+b*x)^m*(c+d*x)^n*(e+f*x)^p*(g+h*x)^k and (a+b*x)^m*(A+B*x)*(c+d*x)^n*(e+f*x)^(-m-n), have none, and the exact
// core ran its Risch differential equation through a tower of three logarithms and three exponentials over a
// constant field with eleven parameters: over ten minutes for k = 2, 3.
//
// THE PROOF. Let C be the algebraic closure of Q(i)(params), k = C(v), D = d/dv, t = prod_j B_j^(m_j), so
// eta = Dt/t = sum_j m_j*DB_j/B_j is in k. Suppose
//
//	(a') no m_j is an integer, and some m_j is not a rational number;
//	(b)  every B_j is squarefree and the B_j are pairwise coprime (as in the first certificate);
//	(c)  K != 0;
//	(e)  G = prod_l F_l^(e_l) with every e_l >= 1, a polynomial of degree d.
//
// As in the first certificate, (a') and (b) make Dt/t no logarithmic derivative of a k-radical, so by Bronstein,
// Symbolic Integration I, Theorem 5.9.1 (pp.160-161, (5.15)-(5.16)), h = K*G*t has an elementary integral over k(t)
// only if D(y) + eta*y = G has a solution y in k. Let y be one (y != 0, since G != 0 by (c) and the rank test
// below).
//
//	1. At a root r of some B_j, eta has a simple pole with residue m_j (by (b)). If nu_r(y) = n, the coefficient
//	   of (v-r)^(n-1) in Dy + eta*y is (n + m_j) times the leading coefficient of y, which is nonzero because m_j
//	   is not an integer (a'). So nu_r(Dy + eta*y) = n - 1 exactly, and G being a polynomial forces n >= 1.
//	2. At any other r in C, eta is regular; a pole of y of order n would give Dy + eta*y a pole of order n + 1
//	   (Bronstein Lemma 6.1.1, p.182, case nu_r(eta) >= 0), and G has none. So y is a polynomial, and by step 1
//	   y = Pi*P with Pi = prod_j B_j, P in C[v].
//	3. At infinity eta = S/v + O(1/v^2) with S = sum_j m_j*deg(B_j). For delta = deg(y) the coefficient of
//	   v^(delta-1) in Dy + eta*y is (delta + S) times the leading coefficient of y. So delta = d + 1, or
//	   delta = -S (possible only when S is an integer).
//	4. Substituting y = Pi*P and multiplying out, Dy + eta*y = Pi*DP + W*P with the polynomial
//	   W = sum_j (1 + m_j)*DB_j*prod_(h != j) B_h. With s = deg(Pi) and N = max(d+1, -S) - s (the -S only when S
//	   is an integer), P has degree at most N, and comparing coefficients turns Pi*DP + W*P = G into a linear
//	   system M*p = g over Q(i)(params) with N+1 unknowns (none, when N < 0).
//
// The entries of [M | g] are polynomials in the m_j and in the coefficients of the B_j and F_l. If at ONE rational
// parameter point where all of them are defined the matrix [M | g] has rank N+2 (one more than the number of
// columns of M), some (N+2)-minor is nonzero there, hence nonzero in Q(i)(params); so rank [M | g] = N+2 >
// rank M over Q(i)(params), the system has no solution over that field, and none over C (solvability of a linear
// system does not change with the field). So no y exists and h has no elementary antiderivative, for generic
// parameter values. Taking N larger than necessary (formal degrees) only enlarges the solution space tested.
//
// HOW EACH HYPOTHESIS IS PROVED. (a'): a rational literal that is not an integer, or an exponent taking two
// different values at two parameter points (ttpProof.irrational). (b): as in the first certificate, by exact gcds
// at the parameter point (Collins 1975, Theorem 2, p.141). (c): ttpProof.konstNonzero. S is read exactly: the
// affine exponent arithmetic of expForm gives a rational S, or S is proved irrational by two values; anything else
// is a decline. A failed proof is no certificate.

import (
	"math/big"

	"ferratica/ast"
)

// pwcMaxCofactorUnknowns caps the unknown polynomial P of the linear system. A cost guard (CLAUDE.md §7): above it
// the certificate declines; the correct behaviour there is the same proof with no bound.
const pwcMaxCofactorUnknowns = 96

// provedPolynomialCofactor checks hypotheses (a'), (b), (c), (e) and the rank test of the file comment.
func (r *pwcImage) provedPolynomialCofactor() bool {
	if len(r.powers) == 0 {
		return false
	}
	pr := &ttpProof{names: r.names}
	irrational := false
	for _, p := range r.powers {
		if lit, isLit := evalNumericRationalConstant(p.exp); isLit {
			if lit.IsInt() {
				return false
			}
			continue
		}
		if !pr.irrational(p.exp) {
			return false
		}
		irrational = true
	}
	if !irrational || !pr.konstNonzero(r.konst) {
		return false
	}
	for _, f := range r.factors {
		if f.order < 1 {
			return false
		}
	}
	minusS, sIsInteger, ok := r.cofactorDegreeAtInfinity(pr)
	if !ok {
		return false
	}
	for index := 0; index < ttpEnvPoints; index++ {
		if r.polynomialCofactorInconsistentAt(ttpEnv(r.names, index), minusS, sIsInteger) {
			return true
		}
	}
	return false
}

// cofactorDegreeAtInfinity reads S = sum_j m_j*deg(B_j) exactly. sIsInteger reports a rational integer S, with
// minusS = -S; ok=false when S is neither a rational number by exact affine arithmetic nor provably irrational.
func (r *pwcImage) cofactorDegreeAtInfinity(pr *ttpProof) (minusS int, sIsInteger, ok bool) {
	total := newExpForm(nil)
	var sum ast.Expr
	for _, p := range r.powers {
		deg := big.NewRat(int64(len(p.coeffs)-1), 1)
		form, okF := parseExpForm(p.exp)
		if !okF {
			return 0, false, false
		}
		total = total.plus(form.scaled(deg))
		term := ast.Expr(ast.NewMul(ast.NewNumberLiteral(deg), cloneExprAST(p.exp)))
		if sum == nil {
			sum = term
		} else {
			sum = ast.NewAdd(sum, term)
		}
	}
	if c, isConst := total.constant(); isConst {
		if !c.IsInt() {
			return 0, false, true
		}
		if !c.Num().IsInt64() {
			return 0, false, false
		}
		return int(-c.Num().Int64()), true, true
	}
	if pr.irrational(sum) {
		return 0, false, true
	}
	return 0, false, false
}

// polynomialCofactorInconsistentAt checks (b) and the rank test at one parameter point.
func (r *pwcImage) polynomialCofactorInconsistentAt(env map[string]gaussRat, minusS int, sIsInteger bool) bool {
	rows, powers, ok := r.polynomialCofactorSystemWithBasesAt(env, minusS, sIsInteger)
	if !ok {
		return false
	}
	// (b): squarefree and pairwise coprime powers.
	for j, p := range powers {
		if gpolyDegree(gpolyGCD(p, gpolyDerivative(p))) != 0 {
			return false
		}
		for _, q := range powers[j+1:] {
			if gpolyDegree(gpolyGCD(p, q)) != 0 {
				return false
			}
		}
	}
	return len(rows) > 0 && gaussRatRank(rows) == len(rows[0])
}

// polynomialCofactorSystemAt is the matrix [M | g] of the file comment at one parameter point: column j of M is
// Pi*D(v^j) + W*v^j for j = 0..N, and the last column is G. ok=false when a coefficient is undefined there, a
// formal degree drops, or a cost guard is exceeded.
func (r *pwcImage) polynomialCofactorSystemAt(env map[string]gaussRat, minusS int, sIsInteger bool) ([][]gaussRat, bool) {
	rows, _, ok := r.polynomialCofactorSystemWithBasesAt(env, minusS, sIsInteger)
	return rows, ok
}

// polynomialCofactorSystemWithBasesAt is polynomialCofactorSystemAt with the power bases at the point.
func (r *pwcImage) polynomialCofactorSystemWithBasesAt(env map[string]gaussRat, minusS int, sIsInteger bool) (rows [][]gaussRat, powers []gpoly, ok bool) {
	eval := func(b *pwcBase) (gpoly, bool) {
		p := make(gpoly, len(b.coeffs))
		for j, c := range b.coeffs {
			v, ok := ttpEvalGauss(c, env)
			if !ok {
				return nil, false
			}
			p[j] = v
		}
		// The formal degree must survive the specialization.
		if gaussRatIsZero(p[len(p)-1]) {
			return nil, false
		}
		return p, true
	}
	one := gaussRat{big.NewRat(1, 1), new(big.Rat)}
	powers = make([]gpoly, len(r.powers))
	onePlusM := make([]gaussRat, len(r.powers))
	for j, b := range r.powers {
		p, ok := eval(b)
		if !ok {
			return nil, nil, false
		}
		m, ok := ttpEvalGauss(b.exp, env)
		if !ok {
			return nil, nil, false
		}
		powers[j], onePlusM[j] = p, gaussRatAdd(one, m)
	}
	// G, Pi and W at the point.
	g := gpoly{one}
	for _, f := range r.factors {
		p, ok := eval(f)
		if !ok {
			return nil, nil, false
		}
		for k := 0; k < f.order; k++ {
			if g = gpolyMul(g, p); len(g) > 4*pwcMaxCofactorUnknowns {
				return nil, nil, false
			}
		}
	}
	pi := gpoly{one}
	for _, p := range powers {
		pi = gpolyMul(pi, p)
	}
	var w gpoly
	for j, p := range powers {
		term := gpolyScale(gpolyDerivative(p), onePlusM[j])
		for h, q := range powers {
			if h != j {
				term = gpolyMul(term, q)
			}
		}
		w = gpolyAdd(w, term)
	}
	d, s := gpolyDegree(g), gpolyDegree(pi)
	n := d + 1 - s
	if sIsInteger && minusS-s > n {
		n = minusS - s
	}
	if n+1 > pwcMaxCofactorUnknowns {
		return nil, nil, false
	}
	// Column j of M is Pi*D(v^j) + W*v^j, and the last column is G.
	var columns []gpoly
	for j := 0; j <= n; j++ {
		col := gpolyShift(w, j)
		if j > 0 {
			col = gpolyAdd(col, gpolyShift(gpolyScale(pi, gaussRat{big.NewRat(int64(j), 1), new(big.Rat)}), j-1))
		}
		columns = append(columns, col)
	}
	columns = append(columns, g)
	height := 0
	for _, col := range columns {
		if len(col) > height {
			height = len(col)
		}
	}
	rows = make([][]gaussRat, height)
	for i := range rows {
		rows[i] = make([]gaussRat, len(columns))
		for j, col := range columns {
			if i < len(col) {
				rows[i][j] = col[i]
			} else {
				rows[i][j] = gaussRatZeroValue()
			}
		}
	}
	return rows, powers, true
}

// gpolyMul, gpolyAdd, gpolyScale and gpolyShift are the ring operations on gpoly (ascending coefficients);
// gpolyShift multiplies by v^k.
func gpolyMul(a, b gpoly) gpoly {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	out := make(gpoly, len(a)+len(b)-1)
	for i := range out {
		out[i] = gaussRatZeroValue()
	}
	for i, x := range a {
		for j, y := range b {
			out[i+j] = gaussRatAdd(out[i+j], gaussRatMul(x, y))
		}
	}
	return out
}

func gpolyAdd(a, b gpoly) gpoly {
	if len(a) < len(b) {
		a, b = b, a
	}
	out := make(gpoly, len(a))
	copy(out, a)
	for i, y := range b {
		out[i] = gaussRatAdd(out[i], y)
	}
	return out
}

func gpolyScale(a gpoly, c gaussRat) gpoly {
	out := make(gpoly, len(a))
	for i, x := range a {
		out[i] = gaussRatMul(x, c)
	}
	return out
}

func gpolyShift(a gpoly, k int) gpoly {
	out := make(gpoly, len(a)+k)
	for i := 0; i < k; i++ {
		out[i] = gaussRatZeroValue()
	}
	copy(out[k:], a)
	return out
}
