package polynomial

// Appell F1 antiderivatives of  C * (a+b*x)^m * (c+d*x)^n * (e+f*x)^p  with three distinct linear
// bases (Ferratica-cetwy; RUBI 1.1.1.3 rows 3169-3178, e.g.
// (a+b*x)^(4/3)/((e+f*x)*sqrt(c+d*x)) and (a+b*x)^(1/2)*(c+d*x)^(1/3)*(e+f*x)^(1/4)).
//
// m, n and p are each a rational number OR a symbolic x-free exponent, as in the linear-times-
// quadratic route (integrate_appell_linear_quadratic.go), whose exponent forms this file reuses; at
// least one of them must not be a rational integer (otherwise the integrand is rational). The route
// is a post-failure fallback inside appellF1FallbackOutcome (integrate_binomial_hypergeometric.go):
// elementary members of the family, (a+b*x)^(1/3)/((c+d*x)^(1/3)*(e+f*x)) on a genus-0 curve, are
// found by the earlier routes, and a special-function answer never preempts them.
//
// THE MATH. Pick one base, u = a + b*x (x = (u-a)/b, dx = du/b, exact). Each other base is
//
//	c + d*x = ((b*c-a*d)/b) * (1 - u/A1),   A1 = -(b*c-a*d)/d,   so 1 - u/A1 = b*(c+d*x)/(b*c-a*d),
//
// and likewise e + f*x with A2 = -(b*e-a*f)/f: polynomial identities in x.
//
// LEMMA A (NIST Handbook of Mathematical Functions 2010, Ch.16, eq 16.13.1, p.413, read off the
// page: F1(al; be, be'; ga; X, Y) = sum_{j,k>=0} (al)_{j+k} (be)_j (be')_k / ((ga)_{j+k} j! k!) X^j Y^k
// for max(|X|,|Y|) < 1, ga not a nonpositive integer). With al = s, ga = s+1, (s)_N/(s+1)_N =
// s/(s+N), so t^s/s F1(s; -n, -p; s+1; t/A1, t/A2) = sum (-n)_j (-p)_k/(j! k!) A1^-j A2^-k
// t^(s+j+k)/(s+j+k), and termwise
//
//	d/dt [ t^s/s F1(s; -n, -p; s+1; t/A1, t/A2) ] = t^(s-1) (1-t/A1)^n (1-t/A2)^p
//
// by the binomial series (1-X)^n = sum (-n)_j X^j/j! (DLMF 15.4.6). It is the Lemma A of the
// binomial route (integrate_binomial_hypergeometric.go) at n = 1, with two different exponents; it
// is formal in s, n and p, and needs s not in {0,-1,-2,...} (s = 0 divides by zero, s+1 in
// {0,-1,...} is the excluded ga).
//
// LEMMA B (the locally constant prefactor; Corless & Jeffrey, The Unwinding Number, SIGSAM Bulletin
// 30(2) (1996), Thm 1 p.30). d/dx log(b*(c+d*x)/(b*c-a*d)) = d/(c+d*x) = d/dx log(c+d*x), so
// R1 = (c+d*x)^n / (b*(c+d*x)/(b*c-a*d))^n (principal powers) has zero derivative: it is locally
// constant, differing from ((b*c-a*d)/b)^n only by the unwinding unit, and the answer keeps it
// EXACTLY as written. For a rational integer n the ratio IS the constant ((b*c-a*d)/b)^n (no branch
// is involved), and it is printed as that constant. Likewise R2 for e + f*x.
//
// Then C u^m (c+d*x)^n (e+f*x)^p = C R1 R2 u^m (1-u/A1)^n (1-u/A2)^p and, with dx = du/b and Lemma A
// at t = u, s = m+1 (t^(s-1) = u^m exactly for principal powers),
//
//	int C u^m (c+d*x)^n (e+f*x)^p dx
//	   = C/(b*s) * u^s * R1 * R2 * F1(s; -n, -p; s+1; -d*u/(b*c-a*d), -f*u/(b*e-a*f)).
//
// Differentiating back: d/dx = C/(b*s) R1 R2 * s u^(s-1) (1-u/A1)^n (1-u/A2)^p * b, which is the
// integrand since R1 (1-u/A1)^n = (c+d*x)^n. For row 3169 (m = 4/3, n = -1/2, p = -1) this is
// RUBI's answer term for term: 3/7 (a+b*x)^(7/3) F1(7/3, 1/2, 1, 10/3, ...) sqrt(b(c+dx)/(bc-ad)) /
// ((b*e-a*f) sqrt(c+d*x)).
//
// THE CHOICE OF u. Any base whose s = (its exponent)+1 is not a nonpositive integer works; the
// route takes the first base in the order written whose exponent is not a rational integer (one
// exists, or the integrand is rational), whose s is then never a nonpositive integer.
//
// GENERIC ASSUMPTIONS, as for the other F1 routes: b, d, f, b*c-a*d and b*e-a*f nonzero (a zero
// difference means two bases are proportional and the integrand has fewer than three distinct
// factors); a symbolic s is never a nonpositive integer. A numeric guard declines when any of
// them vanishes at a binding of the complex-AD certificate. EVERY answer ships only if
// verifyHypergeometricAnswerByComplexAD certifies it against the integrand as written, at two
// parameter bindings: the Lemmas prove the identity, the certificate is what ships.

import (
	"math/big"
	"math/cmplx"

	"ferratica/ast"
)

// threeLinearIntegrand is C * prod_i lins[i]^exps[i] with three distinct linear bases.
type threeLinearIntegrand struct {
	cRat *big.Rat
	cAST []ast.Expr
	lins [3]*xPolynomial // coef[0] = a (a literal 0 for a bare power of x), coef[1] = b
	exps [3]expForm
}

// matchThreeLinearIntegrand recognizes C * (a+b*x)^m * (c+d*x)^n * (e+f*x)^p with exactly three
// distinct linear bases, exponents rational or symbolic and nonzero, repeated equal bases merged by
// adding exponents (exact for principal powers of one and the same value). It declines when every
// exponent is a rational integer (a rational integrand) and on anything else.
func matchThreeLinearIntegrand(expr ast.Expr, variable string) (*threeLinearIntegrand, bool) {
	if expr == nil {
		return nil, false
	}
	in := &threeLinearIntegrand{cRat: big.NewRat(1, 1)}
	count := 0
	for _, f := range flattenMulFactors(expr) {
		if !exprDependsOnVariable(f, variable) {
			if r, ok := evalNumericRationalConstant(f); ok {
				in.cRat.Mul(in.cRat, r)
			} else {
				in.cAST = append(in.cAST, f)
			}
			continue
		}
		base, exp, expSym, ok := peelRadicalFactor(f, variable)
		if !ok {
			return nil, false
		}
		ef, ok := peeledExpForm(exp, expSym)
		if !ok {
			return nil, false
		}
		poly, ok := parseXPolynomial(base, variable)
		if !ok || poly.deg != 1 {
			return nil, false
		}
		if poly.coef[0] == nil {
			poly.coef[0] = orLiteralZero(nil)
		}
		merged := false
		for i := 0; i < count; i++ {
			if in.lins[i].key == poly.key {
				in.exps[i] = in.exps[i].plus(ef)
				merged = true
				break
			}
		}
		if merged {
			continue
		}
		if count == 3 {
			return nil, false
		}
		in.lins[count], in.exps[count] = poly, ef
		count++
	}
	if count != 3 || in.cRat.Sign() == 0 {
		return nil, false
	}
	allIntegers := true
	for _, ef := range in.exps {
		if ef.isZero() {
			return nil, false
		}
		if c, ok := ef.constant(); ok && (!c.Num().IsInt64() || !c.Denom().IsInt64()) {
			return nil, false
		}
		if !ef.isRationalInteger() {
			allIntegers = false
		}
	}
	if allIntegers {
		return nil, false
	}
	return in, true
}

// chooseBase returns the index of the base taken as u (see THE CHOICE OF u in the header): the
// first whose exponent is not a rational integer, which the matcher guarantees exists. Its
// s = exponent+1 is then not an integer (or symbolic), so never a nonpositive integer.
func (in *threeLinearIntegrand) chooseBase() (int, bool) {
	for i, ef := range in.exps {
		if !ef.isRationalInteger() {
			return i, true
		}
	}
	return 0, false
}

// delta returns b*c - a*d for the chosen base u = a + b*x and another base c + d*x (the b*c term
// alone when a = 0, -a*d alone when c = 0).
func (in *threeLinearIntegrand) delta(i, j int) ast.Expr {
	a, b := in.lins[i].coef[0], in.lins[i].coef[1]
	c, d := in.lins[j].coef[0], in.lins[j].coef[1]
	bc := tcMul(cloneExprAST(b), cloneExprAST(c))
	if r, ok := evalNumericRationalConstant(a); ok && r.Sign() == 0 {
		return lqFold(bc)
	}
	if r, ok := evalNumericRationalConstant(c); ok && r.Sign() == 0 {
		return lqFold(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: tcMul(cloneExprAST(a), cloneExprAST(d))})
	}
	return lqFold(ast.NewSub(bc, tcMul(cloneExprAST(a), cloneExprAST(d))))
}

// nondegenerate is the numeric guard of the header, evaluated at the parameter bindings of
// verifyHypergeometricAnswerByComplexAD: b, the other two d's and both differences must each be
// nonzero at EVERY binding.
func (in *threeLinearIntegrand) nondegenerate(expr ast.Expr, variable string, i int) bool {
	_, sets, ok := hypergeometricFreeParams(variable, expr)
	if !ok {
		return false
	}
	const tiny = 1e-9
	checks := []ast.Expr{cloneExprAST(in.lins[i].coef[1])}
	for j := 0; j < 3; j++ {
		if j != i {
			checks = append(checks, cloneExprAST(in.lins[j].coef[1]), in.delta(i, j))
		}
	}
	for _, env := range sets {
		for _, ck := range checks {
			v, err := cdEval(ck, variable, env)
			if err != nil || cmplx.Abs(v.v) < tiny {
				return false
			}
		}
	}
	return true
}

// answer builds the antiderivative with u = lins[i] (see the header), or ok=false.
func (in *threeLinearIntegrand) answer(i int) (ast.Expr, bool) {
	one := big.NewRat(1, 1)
	s := in.exps[i].plusConst(one)
	if s.isNonpositiveInteger() {
		return nil, false
	}
	u := func() ast.Expr { return cloneExprAST(in.lins[i].base) }
	b := in.lins[i].coef[1]
	bRat, bIsRat := evalNumericRationalConstant(b)
	if bIsRat && bRat.Sign() == 0 {
		return nil, false
	}

	rat := new(big.Rat).Set(in.cRat)
	var nums, dens []ast.Expr
	for _, c := range in.cAST {
		nums = append(nums, cloneExprAST(c))
	}
	// 1/s, as in the linear-quadratic route.
	if sc, ok := s.constant(); ok {
		rat.Quo(rat, sc)
	} else if len(s.coef) == 1 && s.c.Sign() == 0 {
		for k, r := range s.coef {
			rat.Quo(rat, r)
			dens = append(dens, cloneExprAST(s.atoms[k]))
		}
	} else {
		sd := s
		if leadingTermSign(s) < 0 {
			sd = s.neg()
			rat.Neg(rat)
		}
		dens = append(dens, sd.expr())
	}
	// The power of b: -1 from dx = du/b, and -k from each integer-exponent prefactor
	// ((b*c-a*d)/b)^k below, emitted once at the end so that b/b cancels.
	bExp := int64(-1)
	if c, ok := s.constant(); ok && c.Cmp(one) == 0 {
		nums = append(nums, u())
	} else {
		nums = append(nums, ast.NewPower(u(), s.expr()))
	}
	// The other two bases: the F1 arguments -d*u/(b*c-a*d) and the prefactors R of Lemma B.
	var negExps, args []ast.Expr
	for j := 0; j < 3; j++ {
		if j == i {
			continue
		}
		dj := in.lins[j].coef[1]
		delta := in.delta(i, j)
		negExps = append(negExps, in.exps[j].neg().expr())
		// A difference with a leading minus (-a*d when the other base is a bare power, c = 0) is
		// written through its positive part: -d*u/(-D) = d*u/D and (-D)^k = (-1)^k D^k, both exact.
		deltaAbs, deltaNeg := splitLeadingMinus(cloneExprAST(delta))
		if deltaNeg {
			args = append(args, ast.NewDiv(tcMul(cloneExprAST(dj), u()), cloneExprAST(deltaAbs)))
		} else {
			args = append(args, ast.NewDiv(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: tcMul(cloneExprAST(dj), u())}, cloneExprAST(delta)))
		}
		if k, ok := in.exps[j].constant(); ok && k.IsInt() {
			// R = ((b*c-a*d)/b)^k exactly for an integer k: delta^k here, b^-k in bExp.
			k64 := k.Num().Int64()
			if deltaNeg && k64%2 != 0 {
				rat.Neg(rat)
			}
			if k64 > 0 {
				nums = append(nums, threeLinearPower(deltaAbs, k64))
			} else {
				dens = append(dens, threeLinearPower(deltaAbs, -k64))
			}
			bExp -= k64
			continue
		}
		baseJ := in.lins[j].base
		nums = append(nums, ast.NewPower(cloneExprAST(baseJ), in.exps[j].expr()))
		ratio := ast.NewDiv(tcMul(cloneExprAST(b), cloneExprAST(baseJ)), cloneExprAST(delta))
		dens = append(dens, ast.NewPower(ratio, in.exps[j].expr()))
	}
	nums = append(nums, ast.NewCall("AppellF1", s.expr(), negExps[0], negExps[1], s.plusConst(one).expr(), args[0], args[1]))
	switch {
	case bIsRat:
		bAbs := big.NewInt(bExp)
		bAbs.Abs(bAbs)
		bk := new(big.Rat).SetFrac(new(big.Int).Exp(bRat.Num(), bAbs, nil), new(big.Int).Exp(bRat.Denom(), bAbs, nil))
		if bExp > 0 {
			rat.Mul(rat, bk)
		} else {
			rat.Quo(rat, bk)
		}
	case bExp > 0:
		nums = append(nums, threeLinearPower(b, bExp))
	case bExp < 0:
		dens = append(dens, threeLinearPower(b, -bExp))
	}

	absRat := new(big.Rat).Abs(rat)
	if n := new(big.Rat).SetInt(absRat.Num()); n.Cmp(one) != 0 {
		nums = append([]ast.Expr{ast.NewNumberLiteral(n)}, nums...)
	}
	if d := new(big.Rat).SetInt(absRat.Denom()); d.Cmp(one) != 0 {
		dens = append([]ast.Expr{ast.NewNumberLiteral(d)}, dens...)
	}
	var out ast.Expr = buildMulFromFactors(nums)
	if len(dens) > 0 {
		out = ast.NewDiv(out, buildMulFromFactors(dens))
	}
	if rat.Sign() < 0 {
		out = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: out}
	}
	return out, true
}

// threeLinearPower returns e^k for a positive integer k (e itself for k = 1).
func threeLinearPower(e ast.Expr, k int64) ast.Expr {
	if k == 1 {
		return cloneExprAST(e)
	}
	return ast.NewPower(cloneExprAST(e), ast.NewNumberLiteral(big.NewRat(k, 1)))
}

// appellF1ThreeLinearCandidate is the F1 builder for C*(a+b*x)^m*(c+d*x)^n*(e+f*x)^p with its
// certificate: it returns the answer only when the branch-aware complex-AD helper certifies it
// against the integrand as written (Valid and not Skipped). ok=false is "not handled" and never a
// verdict about elementarity.
func appellF1ThreeLinearCandidate(expr ast.Expr, variable string) (string, bool) {
	in, ok := matchThreeLinearIntegrand(expr, variable)
	if !ok {
		return "", false
	}
	i, ok := in.chooseBase()
	if !ok || !in.nondegenerate(expr, variable, i) {
		return "", false
	}
	out, ok := in.answer(i)
	if !ok {
		return "", false
	}
	answer := formatExpr(out)
	if ver := verifyHypergeometricAnswerByComplexAD(formatExpr(expr), answer, variable); !ver.Certifies() {
		return "", false
	}
	return answer, true
}
