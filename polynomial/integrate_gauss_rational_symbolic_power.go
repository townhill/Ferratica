package polynomial

// Symbolic power of x times a rational function of x^n (Ferratica-ct78f):
//
//	C * X^m * prod_i (a_i + b_i x^n)^(e_i),   X = x or c*x,  m symbolic,  e_i integers,
//
// with at least one e_i < 0. RUBI 1.1.3.4 lines 126-129 are x^m*(A+B*x^3)/(a+b*x^3)^k, k = 1, 2, 3,
// and (e*x)^m/((a+b*x^3)*(c+d*x^3)). The binomial F1/2F1 builders need a non-integer binomial
// exponent (matchBinomialProductIntegrand) and the one-base 2F1 builder declines a symbolic exponent
// of x, so these integrands had no route.
//
// Mathematics.
//
//  1. Partial fractions in u = x^n over K = Q(parameters). Every factor is linear in u, so with
//     L_i = a_i + b_i u and D_ij = b_i a_j - a_i b_j the two identities
//
//     L_i = (b_i/b_j) L_j - D_ij/b_j                      (a numerator factor over a pole)
//     1/(L_i L_j) = (b_i/L_i - b_j/L_j)/D_ij              (two poles)
//
//     (both checked by multiplying out: (b_i/b_j)(a_j + b_j u) - (b_i a_j - a_i b_j)/b_j = a_i + b_i u,
//     and b_i L_j - b_j L_i = b_i a_j - b_j a_i) reduce the product to
//
//     sum_l c_l u^l + sum_(j,k) c_(j,k) / L_j^k,
//
//     each step lowering sum |e_i|. D_ij = 0 means proportional factors; the reader merges equal
//     ones, and proportional unequal ones are declined (a rational D_ij = 0 here, a symbolic one by
//     the certificate, whose evaluation divides by zero).
//
//  2. Termwise integration. With s = (m+1)/n and the binomial series
//     (1+t)^(-k) = sum_j (k)_j (-t)^j / j!,
//
//     d/dx [ x^(m+1)/(m+1) * 2F1(k, s; s+1; -(b/a) x^n) ] = x^m (1 + (b/a) x^n)^(-k),
//
//     because (s)_j/(s+1)_j = s/(s+j) = (m+1)/(m+1+n j) cancels the factor from differentiating
//     x^(m+1+n j) (DLMF 15.2.1 differentiated termwise; pdf/DLMF_Ch15_..., §15.2 p.3). This is Lemma A
//     of integrate_binomial_hypergeometric.go for one base and the integer exponent -k. Since k is an
//     integer, a^(-k) (1+(b/a) x^n)^(-k) = (a + b x^n)^(-k) exactly: no Lemma B unit is needed. The
//     polynomial pieces are d/dx x^(m+1+n l)/(m+1+n l) = x^(m+n l).
//
//  3. The scaled power. For X = c*x the answer keeps the factor as written: with q rational,
//     d/dx [ (c x)^E x^q H(x) ] = (c x)^E x^(q-1) [ (E+q) H + x H' ], the same bracket as for
//     x^(E+q) H. So replacing x^E by (c x)^E in integrand and answer alike is exact; no branch of
//     (c x)^E / x^E is chosen.
//
// The formulas are formal in m: m+1+n l must not vanish and s+1 must not be a nonpositive integer,
// which for a symbolic m is the generic assumption every answer dividing by (m+1) makes (RUBI's do).
// A rational exponent of x is declined: those integrands are elementary (a rational function of
// x^(1/d)) and belong to the elementary routes.
//
// The route is a post-failure fallback inside appellF1FallbackOutcome, and ships only on the
// branch-aware complex-AD certificate (verifyHypergeometricAnswerByComplexAD). ok=false is "not
// handled", never a verdict about elementarity.

import (
	"math/big"
	"sort"
	"strconv"
	"strings"

	"ferratica/ast"
)

// maxGaussRationalExponentWeight bounds sum |e_i| over the binomial factors. It is a cost guard, not
// mathematics (CLAUDE.md §7): the reduction visits every exponent vector below the input's, and the
// printed coefficients grow with the weight. Above it the route declines ("not handled"); the
// correct behaviour there is the same reduction, unbounded.
const maxGaussRationalExponentWeight = 12

// gaussRationalSymbolicPowerReason is the certificate reason of the route.
const gaussRationalSymbolicPowerReason = "Special-function antiderivative (NOT a proof that no elementary antiderivative exists) of C*X^m*R(x^n), " +
	"X = x or c*x, m symbolic, R a quotient of products of binomials L_i = a_i+b_i*x^n with integer exponents. " +
	"R is split by exact partial fractions in u = x^n over Q(parameters), using L_i = (b_i/b_j)*L_j - D_ij/b_j and " +
	"1/(L_i*L_j) = (b_i/L_i - b_j/L_j)/D_ij with D_ij = b_i*a_j - a_i*b_j. " +
	"Each pole piece is integrated by DLMF 15.2.1 differentiated termwise: with s = (m+1)/n, (s)_j/(s+1)_j = s/(s+j) and the binomial series, " +
	"d/dx[x^(m+1)/(m+1) Hypergeometric2F1(k, s, s+1, -(b/a)*x^n)] = x^m (1+(b/a)*x^n)^(-k), k a positive integer, so a^(-k) is an exact constant; " +
	"each polynomial piece by d/dx x^(m+1+n*l)/(m+1+n*l) = x^(m+n*l). " +
	"A scaled power (c*x)^E is kept as written, since d/dx[(c*x)^E x^q H] and d/dx[x^(E+q) H] have the same cofactor (E+q)*H + x*H'. " +
	"m+1+n*l is assumed nonzero and s+1 not a nonpositive integer for generic parameter values. " +
	"The result is certified by branch-aware complex-AD differentiation at two parameter sets."

// gaussTerm is a Laurent monomial coef * prod atoms[i]^exps[i] in the atoms of a
// gaussPartialFractions. Values are immutable: every operation returns a fresh one.
type gaussTerm struct {
	coef *big.Rat
	exps []int
}

// gaussPoly is a Laurent polynomial in the atoms, keyed by the exponent vector.
type gaussPoly map[string]*gaussTerm

// gaussBaseScalars are a_i and b_i of one factor a_i + b_i u.
type gaussBaseScalars struct{ a, b gaussTerm }

// gaussPoleKey names the piece 1/(a_base + b_base u)^order.
type gaussPoleKey struct{ base, order int }

// gaussPartialFractions holds the atoms: the symbolic coefficients a_i, b_i as the input wrote them
// and the cross determinants D_ij. Rational coefficients are folded into the monomial coefficients.
type gaussPartialFractions struct {
	atoms []ast.Expr
	index map[string]int
	cross map[string]gaussTerm
}

func newGaussPartialFractions() *gaussPartialFractions {
	return &gaussPartialFractions{index: map[string]int{}, cross: map[string]gaussTerm{}}
}

func gaussRatTerm(r *big.Rat) gaussTerm { return gaussTerm{coef: new(big.Rat).Set(r)} }

func gaussExpsKey(exps []int) string {
	n := len(exps)
	for n > 0 && exps[n-1] == 0 {
		n--
	}
	var sb strings.Builder
	for i := 0; i < n; i++ {
		sb.WriteString(strconv.Itoa(exps[i]))
		sb.WriteByte(',')
	}
	return sb.String()
}

func (t gaussTerm) mul(u gaussTerm) gaussTerm {
	n := len(t.exps)
	if len(u.exps) > n {
		n = len(u.exps)
	}
	exps := make([]int, n)
	copy(exps, t.exps)
	for i, e := range u.exps {
		exps[i] += e
	}
	return gaussTerm{coef: new(big.Rat).Mul(t.coef, u.coef), exps: exps}
}

// inv returns 1/t; the caller guarantees a nonzero coefficient.
func (t gaussTerm) inv() gaussTerm {
	exps := make([]int, len(t.exps))
	for i, e := range t.exps {
		exps[i] = -e
	}
	return gaussTerm{coef: new(big.Rat).Inv(t.coef), exps: exps}
}

func (t gaussTerm) neg() gaussTerm {
	return gaussTerm{coef: new(big.Rat).Neg(t.coef), exps: append([]int(nil), t.exps...)}
}

func (t gaussTerm) isRational() bool { return gaussExpsKey(t.exps) == "" }

// addScaled adds q*m into p.
func (p gaussPoly) addScaled(q gaussPoly, m gaussTerm) {
	for _, term := range q {
		prod := term.mul(m)
		if prod.coef.Sign() == 0 {
			continue
		}
		key := gaussExpsKey(prod.exps)
		if cur, ok := p[key]; ok {
			sum := new(big.Rat).Add(cur.coef, prod.coef)
			if sum.Sign() == 0 {
				delete(p, key)
			} else {
				p[key] = &gaussTerm{coef: sum, exps: cur.exps}
			}
			continue
		}
		p[key] = &prod
	}
}

func (p gaussPoly) sortedKeys() []string {
	keys := make([]string, 0, len(p))
	for k := range p {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	return keys
}

// atomScalar returns the monomial of an x-free coefficient: the rational itself when rat is non-nil,
// otherwise the atom spelled as e.
func (pf *gaussPartialFractions) atomScalar(e ast.Expr, rat *big.Rat) gaussTerm {
	if rat != nil {
		return gaussRatTerm(rat)
	}
	key := formatExpr(e)
	id, ok := pf.index[key]
	if !ok {
		id = len(pf.atoms)
		pf.atoms = append(pf.atoms, e)
		pf.index[key] = id
	}
	exps := make([]int, id+1)
	exps[id] = 1
	return gaussTerm{coef: big.NewRat(1, 1), exps: exps}
}

// crossDeterminant returns D_ij = b_i a_j - a_i b_j: the rational when all four are rational, an
// atom otherwise (D_ji = -D_ij shares it). ok=false for a rational zero: proportional factors.
func (pf *gaussPartialFractions) crossDeterminant(bases []gaussBaseScalars, i, j int) (gaussTerm, bool) {
	if i > j {
		d, ok := pf.crossDeterminant(bases, j, i)
		if !ok {
			return gaussTerm{}, false
		}
		return d.neg(), true
	}
	key := strconv.Itoa(i) + "|" + strconv.Itoa(j)
	if d, ok := pf.cross[key]; ok {
		return d, true
	}
	bi, aj, ai, bj := bases[i].b, bases[j].a, bases[i].a, bases[j].b
	var d gaussTerm
	if bi.isRational() && aj.isRational() && ai.isRational() && bj.isRational() {
		v := new(big.Rat).Mul(bi.coef, aj.coef)
		v.Sub(v, new(big.Rat).Mul(ai.coef, bj.coef))
		if v.Sign() == 0 {
			return gaussTerm{}, false
		}
		d = gaussRatTerm(v)
	} else {
		var parts []gaussSigned
		for _, t := range []gaussTerm{bi.mul(aj), ai.mul(bj).neg()} {
			tNeg, nums, dens := pf.termParts(t)
			parts = append(parts, gaussSigned{neg: tNeg, expr: gaussQuotient(nums, dens)})
		}
		d = pf.atomScalar(gaussSignedSum(parts), nil)
	}
	pf.cross[key] = d
	return d, true
}

// decompose writes prod_i (a_i + b_i u)^(exps[i]) as sum_l polyPart[l] u^l +
// sum fracPart[{j,k}] / (a_j + b_j u)^k by the two identities in the file comment. States are
// exponent vectors with a Laurent-polynomial coefficient, processed by decreasing weight sum |e_i|,
// so each vector is reduced once however many paths reach it.
func (pf *gaussPartialFractions) decompose(bases []gaussBaseScalars, exps []int) (map[int]gaussPoly, map[gaussPoleKey]gaussPoly, bool) {
	type state struct {
		e    []int
		coef gaussPoly
	}
	weight := func(e []int) int {
		w := 0
		for _, v := range e {
			if v < 0 {
				w -= v
			} else {
				w += v
			}
		}
		return w
	}
	one := gaussRatTerm(big.NewRat(1, 1))
	levels := map[int]map[string]*state{}
	push := func(e []int, src gaussPoly, m gaussTerm) {
		w := weight(e)
		if levels[w] == nil {
			levels[w] = map[string]*state{}
		}
		key := gaussExpsKey(e)
		st := levels[w][key]
		if st == nil {
			st = &state{e: e, coef: gaussPoly{}}
			levels[w][key] = st
		}
		st.coef.addScaled(src, m)
	}
	shifted := func(e []int, i, di, j, dj int) []int {
		out := append([]int(nil), e...)
		out[i] += di
		if j >= 0 {
			out[j] += dj
		}
		return out
	}
	polyPart := map[int]gaussPoly{}
	fracPart := map[gaussPoleKey]gaussPoly{}
	push(append([]int(nil), exps...), gaussPoly{"": &one}, one)
	for w := weight(exps); w >= 0; w-- {
		level := levels[w]
		keys := make([]string, 0, len(level))
		for k := range level {
			keys = append(keys, k)
		}
		sort.Strings(keys)
		for _, k := range keys {
			st := level[k]
			if len(st.coef) == 0 {
				continue
			}
			pos, neg1, neg2 := -1, -1, -1
			for i, v := range st.e {
				switch {
				case v > 0 && pos < 0:
					pos = i
				case v < 0 && neg1 < 0:
					neg1 = i
				case v < 0 && neg2 < 0:
					neg2 = i
				}
			}
			switch {
			case pos >= 0 && neg1 >= 0:
				// L_pos = (b_pos/b_neg) L_neg - D/b_neg.
				d, ok := pf.crossDeterminant(bases, pos, neg1)
				if !ok {
					return nil, nil, false
				}
				bInv := bases[neg1].b.inv()
				push(shifted(st.e, pos, -1, neg1, 1), st.coef, bases[pos].b.mul(bInv))
				push(shifted(st.e, pos, -1, -1, 0), st.coef, d.neg().mul(bInv))
			case neg2 >= 0:
				// 1/(L_i L_j) = (b_i/L_i - b_j/L_j)/D_ij.
				d, ok := pf.crossDeterminant(bases, neg1, neg2)
				if !ok {
					return nil, nil, false
				}
				dInv := d.inv()
				push(shifted(st.e, neg2, 1, -1, 0), st.coef, bases[neg1].b.mul(dInv))
				push(shifted(st.e, neg1, 1, -1, 0), st.coef, bases[neg2].b.neg().mul(dInv))
			case neg1 >= 0:
				key := gaussPoleKey{base: neg1, order: -st.e[neg1]}
				if fracPart[key] == nil {
					fracPart[key] = gaussPoly{}
				}
				fracPart[key].addScaled(st.coef, one)
			default:
				// A polynomial in u: multiply out the remaining numerator factors.
				expanded := map[int]gaussPoly{0: st.coef}
				for i, v := range st.e {
					for ; v > 0; v-- {
						next := map[int]gaussPoly{}
						for l, p := range expanded {
							if next[l] == nil {
								next[l] = gaussPoly{}
							}
							if next[l+1] == nil {
								next[l+1] = gaussPoly{}
							}
							next[l].addScaled(p, bases[i].a)
							next[l+1].addScaled(p, bases[i].b)
						}
						expanded = next
					}
				}
				for l, p := range expanded {
					if polyPart[l] == nil {
						polyPart[l] = gaussPoly{}
					}
					polyPart[l].addScaled(p, one)
				}
			}
		}
	}
	for l, p := range polyPart {
		if len(p) == 0 {
			delete(polyPart, l)
		}
	}
	for k, p := range fracPart {
		if len(p) == 0 {
			delete(fracPart, k)
		}
	}
	return polyPart, fracPart, true
}

// termParts splits a monomial into its sign and the numerator and denominator factors of its
// absolute value (rational literals first, omitted when 1).
func (pf *gaussPartialFractions) termParts(t gaussTerm) (neg bool, nums, dens []ast.Expr) {
	one := big.NewRat(1, 1)
	abs := new(big.Rat).Abs(t.coef)
	if u := new(big.Rat).SetInt(abs.Num()); u.Cmp(one) != 0 {
		nums = append(nums, ast.NewNumberLiteral(u))
	}
	if v := new(big.Rat).SetInt(abs.Denom()); v.Cmp(one) != 0 {
		dens = append(dens, ast.NewNumberLiteral(v))
	}
	for id, e := range t.exps {
		switch {
		case e > 0:
			nums = append(nums, rationalPowerExpr(cloneExprAST(pf.atoms[id]), big.NewRat(int64(e), 1)))
		case e < 0:
			dens = append(dens, rationalPowerExpr(cloneExprAST(pf.atoms[id]), big.NewRat(int64(-e), 1)))
		}
	}
	return t.coef.Sign() < 0, nums, dens
}

// polyParts is termParts for a Laurent polynomial: a single monomial keeps its factors, a sum
// becomes one numerator factor.
func (pf *gaussPartialFractions) polyParts(p gaussPoly) (neg bool, nums, dens []ast.Expr) {
	keys := p.sortedKeys()
	if len(keys) == 1 {
		return pf.termParts(*p[keys[0]])
	}
	var terms []gaussSigned
	for _, k := range keys {
		tNeg, tNums, tDens := pf.termParts(*p[k])
		terms = append(terms, gaussSigned{neg: tNeg, expr: gaussQuotient(tNums, tDens)})
	}
	return false, []ast.Expr{gaussSignedSum(terms)}, nil
}

type gaussSigned struct {
	neg  bool
	expr ast.Expr
}

func gaussQuotient(nums, dens []ast.Expr) ast.Expr {
	var out ast.Expr = ast.NewNumberLiteral(big.NewRat(1, 1))
	if len(nums) > 0 {
		out = buildMulFromFactors(nums)
	}
	if len(dens) > 0 {
		out = ast.NewDiv(out, buildMulFromFactors(dens))
	}
	return out
}

func gaussSignedSum(terms []gaussSigned) ast.Expr {
	var out ast.Expr
	for _, t := range terms {
		switch {
		case out == nil && t.neg:
			out = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: t.expr}
		case out == nil:
			out = t.expr
		case t.neg:
			out = ast.NewSub(out, t.expr)
		default:
			out = ast.NewAdd(out, t.expr)
		}
	}
	return out
}

// gaussReplaceScaledSymbolicPower finds the factor (c*x)^E, c free of x and E a symbolic x-free
// exponent, and returns the integrand with x^E in its place together with the factor as written and
// E. At most one such factor is accepted (ok=false for two: their exponents are not merged). With
// none the integrand is returned unchanged and node is nil.
func gaussReplaceScaledSymbolicPower(expr ast.Expr, variable string) (rewritten, node, exponent ast.Expr, ok bool) {
	factors := flattenMulFactors(expr)
	for i, f := range factors {
		base, _, expSym, okP := peelRadicalFactor(f, variable)
		if !okP || expSym == nil || isSymbolNamed(base, variable) {
			continue
		}
		c, okC := homogeneousLinearCoeff(base, variable)
		if !okC || c == nil || exprDependsOnVariable(c, variable) {
			continue
		}
		if node != nil {
			return nil, nil, nil, false
		}
		node, exponent = f, expSym
		factors[i] = ast.NewPower(ast.NewVariable(variable), cloneExprAST(expSym))
	}
	if node == nil {
		return expr, nil, nil, true
	}
	return buildMulFromFactors(factors), node, exponent, true
}

// gauss2F1RationalSymbolicPowerCandidate returns the certified antiderivative of
// C*X^m*prod (a_i+b_i*x^n)^(e_i) described in the file comment, or false.
func gauss2F1RationalSymbolicPowerCandidate(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	rewritten, scaledNode, scaledExp, ok := gaussReplaceScaledSymbolicPower(expr, variable)
	if !ok {
		return "", false
	}
	in, ok := matchBinomialProductFactors(rewritten, variable)
	if !ok || in.mSym == nil || in.nSym != nil || in.n == 0 || len(in.scaled) > 0 || len(in.units) > 0 {
		return "", false
	}
	pf := newGaussPartialFractions()
	var scalars []gaussBaseScalars
	var exps []int
	weight, hasPole := 0, false
	for _, bf := range in.bases {
		if !bf.isIntegerExponent() || !bf.p.Num().IsInt64() {
			return "", false
		}
		e := bf.p.Num().Int64()
		if e < -maxGaussRationalExponentWeight || e > maxGaussRationalExponentWeight {
			return "", false
		}
		if e < 0 {
			hasPole = true
			weight -= int(e)
		} else {
			weight += int(e)
		}
		if weight > maxGaussRationalExponentWeight {
			return "", false
		}
		if (bf.aRat != nil && bf.aRat.Sign() == 0) || (bf.bRat != nil && bf.bRat.Sign() == 0) {
			return "", false
		}
		scalars = append(scalars, gaussBaseScalars{a: pf.atomScalar(bf.a, bf.aRat), b: pf.atomScalar(bf.b, bf.bRat)})
		exps = append(exps, int(e))
	}
	if !hasPole {
		return "", false
	}
	polyPart, fracPart, ok := pf.decompose(scalars, exps)
	if !ok {
		return "", false
	}
	mp1, ok := in.mPlusOneAffine()
	if !ok {
		return "", false
	}
	if _, isConst := mp1.constant(); isConst {
		return "", false
	}
	// xPower returns the factors of X^(m+1+shift) and the form m+1+shift it is divided by.
	xPower := func(shift int64) ([]ast.Expr, ast.Expr, bool) {
		form := mp1.plusConst(big.NewRat(shift, 1))
		if scaledNode == nil {
			return []ast.Expr{ast.NewPower(ast.NewVariable(variable), form.expr())}, form.expr(), true
		}
		eForm, okE := parseExpForm(scaledExp)
		if !okE {
			return nil, nil, false
		}
		q, isConst := form.plus(eForm.neg()).constant()
		if !isConst {
			return nil, nil, false
		}
		nums := []ast.Expr{cloneExprAST(scaledNode)}
		if q.Sign() != 0 {
			nums = append(nums, rationalPowerExpr(ast.NewVariable(variable), q))
		}
		return nums, form.expr(), true
	}
	cTerm := gaussRatTerm(in.cRat)
	var terms []gaussSigned
	var degrees []int
	for l := range polyPart {
		degrees = append(degrees, l)
	}
	sort.Ints(degrees)
	for _, l := range degrees {
		coef := gaussPoly{}
		coef.addScaled(polyPart[l], cTerm)
		if len(coef) == 0 {
			continue
		}
		xNums, den, okX := xPower(in.n * int64(l))
		if !okX {
			return "", false
		}
		neg, nums, dens := pf.polyParts(coef)
		terms = append(terms, gaussSigned{neg: neg, expr: gaussQuotient(append(nums, xNums...), append(dens, den))})
	}
	var poles []gaussPoleKey
	for k := range fracPart {
		poles = append(poles, k)
	}
	sort.Slice(poles, func(i, j int) bool {
		if poles[i].base != poles[j].base {
			return poles[i].base < poles[j].base
		}
		return poles[i].order < poles[j].order
	})
	sForm := mp1.scaled(big.NewRat(1, in.n))
	for _, k := range poles {
		// c/(a+b u)^k = (c/a^k) (1+(b/a) u)^(-k), exact for the integer k.
		scale := cTerm
		aInv := scalars[k.base].a.inv()
		for i := 0; i < k.order; i++ {
			scale = scale.mul(aInv)
		}
		coef := gaussPoly{}
		coef.addScaled(fracPart[k], scale)
		if len(coef) == 0 {
			continue
		}
		xNums, den, okX := xPower(0)
		if !okX {
			return "", false
		}
		special := ast.NewCall(
			"Hypergeometric2F1",
			ast.NewNumberLiteral(big.NewRat(int64(k.order), 1)),
			sForm.expr(),
			sForm.plusConst(big.NewRat(1, 1)).expr(),
			cloneExprAST(in.ratioOf(in.bases[k.base], variable).argument()),
		)
		neg, nums, dens := pf.polyParts(coef)
		nums = append(append(nums, xNums...), special)
		terms = append(terms, gaussSigned{neg: neg, expr: gaussQuotient(nums, append(dens, den))})
	}
	if len(terms) == 0 {
		return "", false
	}
	out := gaussSignedSum(terms)
	if len(in.cAST) > 0 {
		factors := make([]ast.Expr, 0, len(in.cAST)+1)
		for _, c := range in.cAST {
			factors = append(factors, cloneExprAST(c))
		}
		out = buildMulFromFactors(append(factors, out))
	}
	answer := formatExpr(out)
	if !verifyHypergeometricAnswerByComplexAD(formatExpr(expr), answer, variable).Certifies() {
		return "", false
	}
	return answer, true
}
