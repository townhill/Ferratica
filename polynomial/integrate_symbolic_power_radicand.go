package polynomial

// Radicands that are sums of monomials in x, for the symbolic-power substitution U = x^m
// (integrate_symbolic_power_substitution.go). Ferratica-jfumo, RUBI 1.1.4.2
// (c*x)^m*(a*x^j+b*x^n)^p:
//
//	(c*x)^(1/2)*sqrt(a/x^3+b*x^n) = (c*x)^(1/2) * x^(-3/2) * sqrt(a+b*x^(n+3)) * omega.
//
// CLASS. A factor S^p of the integrand (p a non-integer rational: sqrt(S), S^(p/q), sqrt(S)^k) with
//
//	S = mu * x^s * sum_k c_k x^(e_k),   mu, c_k free of x,   s, e_k affine forms over Q in x-free atoms,
//
// the exponents e_k not all equal.
//
// MATHEMATICS. For a term exponent e0 = s + e_k0, S = x^(e0) * S' with S' = mu * sum_k c_k x^(e_k - e_k0).
// This is an identity of principal powers: every x^e is exp(e*Log x) with the same Log x, so
// x^u * x^v = x^(u+v) exactly. S^p and x^(p*e0) * S'^p have the same logarithmic derivative
// p*(e0/x + DS'/S'), so their quotient
//
//	omega = S^p / (x^(p*e0) * S'^p)
//
// is a LOCALLY CONSTANT unit: Corless-Jeffrey, The Unwinding Number, SIGSAM Bulletin 30(2) (1996),
// Thm 5 p.31, (z1 z2)^w = z1^w z2^w exp(2 pi i w K(ln z1 + ln z2)), and (x^(e0))^p differs from x^(p*e0)
// in the same way. The substitution route needs exactly this of its prefactor P: that P/x^Q is a
// locally constant unit (its kappa). So the factor keeps its place in P as written, P is divided by
// S'^p, the exponent Q of P grows by p*e0, and S'^p joins the part F of the integrand. The answer then
// carries omega exactly: it is an antiderivative of the original integrand on every branch, not only
// where omega = 1. When the shifted exponents e_k - e_k0 take one nonzero value m, x enters S' only
// through x^m and U = x^m applies (with the existing ACCEPTANCE: a check against the original integrand).
//
// Which e0: the term exponents in order, rational ones first (RUBI factors out the rational power,
// a/x^3 + b*x^n = x^(-3)*(a + b*x^(n+3))). The plain decomposition is tried first, so an integrand the
// route already handled keeps its plan.

import (
	"math/big"

	"ferratica/ast"
)

// spsMaxRadicandChoices bounds the combinations of factored exponents tried over several radicals.
const spsMaxRadicandChoices = 16

// spsMono is one term c * x^e of a radicand.
type spsMono struct {
	coef ast.Expr
	e    expForm
}

// spsVariablePowerExp reads the bare variable x or x^e (e free of x) as the exponent e.
func spsVariablePowerExp(f ast.Expr, variable string) (expForm, bool) {
	if s, ok := f.(*ast.Symbol); ok && s.Name == variable {
		return newExpForm(big.NewRat(1, 1)), true
	}
	pow, ok := f.(*ast.BinaryExpr)
	if !ok || pow.Op != ast.BinaryPow || exprDependsOnVariable(pow.Right, variable) {
		return expForm{}, false
	}
	s, ok := pow.Left.(*ast.Symbol)
	if !ok || s.Name != variable {
		return expForm{}, false
	}
	return parseExpForm(pow.Right)
}

// spsSplitFactors separates x-free factors from powers of the bare variable; ok=false when some factor
// is neither. rest holds the factors depending on x that are not powers of it (at most maxRest, all in
// the numerator).
func spsSplitFactors(e ast.Expr, variable string, maxRest int) (coef ast.Expr, shift expForm, rest []ast.Expr, ok bool) {
	nums, dens, sign := collectMulFactors(e)
	shift = newExpForm(nil)
	var cn, cd []ast.Expr
	for side, factors := range [][]ast.Expr{nums, dens} {
		for _, f := range factors {
			if !exprDependsOnVariable(f, variable) {
				if side == 0 {
					cn = append(cn, f)
				} else {
					cd = append(cd, f)
				}
				continue
			}
			if fe, isPow := spsVariablePowerExp(f, variable); isPow {
				if side == 0 {
					shift = shift.plus(fe)
				} else {
					shift = shift.plus(fe.neg())
				}
				continue
			}
			if side != 0 || len(rest) >= maxRest {
				return nil, expForm{}, nil, false
			}
			rest = append(rest, f)
		}
	}
	coef = multiplyExprs(cn)
	if len(cd) > 0 {
		coef = ast.NewDiv(coef, multiplyExprs(cd))
	}
	if sign < 0 {
		coef = negateExprAST(coef)
	}
	return coef, shift, rest, true
}

// spsRadicandMonomials reads S = mu * x^s * sum_k c_k x^(e_k) as mu and the terms c_k * x^(s + e_k);
// ok=false unless S has that shape with at least two different exponents.
func spsRadicandMonomials(s ast.Expr, variable string) (ast.Expr, []spsMono, bool) {
	mu, shift, rest, ok := spsSplitFactors(s, variable, 1)
	if !ok || len(rest) != 1 {
		return nil, nil, false
	}
	terms := flattenSignedAddTerms(rest[0])
	if len(terms) < 2 {
		return nil, nil, false
	}
	monos := make([]spsMono, 0, len(terms))
	distinct := false
	for _, t := range terms {
		c, e, inner, ok := spsSplitFactors(t, variable, 0)
		if !ok || len(inner) != 0 {
			return nil, nil, false
		}
		e = e.plus(shift)
		if len(monos) > 0 && !e.plus(monos[0].e.neg()).isZero() {
			distinct = true
		}
		monos = append(monos, spsMono{coef: c, e: e})
	}
	if !distinct {
		return nil, nil, false
	}
	return mu, monos, true
}

// spsFactorExponents lists the distinct term exponents of the radicand, rational ones first.
func spsFactorExponents(monos []spsMono) []expForm {
	var out []expForm
	seen := func(e expForm) bool {
		for _, o := range out {
			if e.plus(o.neg()).isZero() {
				return true
			}
		}
		return false
	}
	for _, rational := range []bool{true, false} {
		for _, m := range monos {
			if _, isConst := m.e.constant(); isConst == rational && !seen(m.e) {
				out = append(out, m.e)
			}
		}
	}
	return out
}

// spsShiftedRadicand builds S' = mu * sum_k c_k x^(e_k - e0).
func spsShiftedRadicand(mu ast.Expr, monos []spsMono, e0 expForm, variable string) ast.Expr {
	terms := make([]ast.Expr, 0, len(monos))
	for _, m := range monos {
		d := m.e.plus(e0.neg())
		if d.isZero() {
			terms = append(terms, cloneExprAST(m.coef))
			continue
		}
		terms = append(terms, ast.NewMul(cloneExprAST(m.coef), ast.NewPower(ast.NewVar(variable), d.expr())))
	}
	return ast.NewMul(cloneExprAST(mu), sumTerms(terms))
}

// spsRadicalPower renders S'^p, as sqrt(S') for p = 1/2.
func spsRadicalPower(base ast.Expr, p *big.Rat) ast.Expr {
	if p.Cmp(big.NewRat(1, 2)) == 0 {
		return ast.NewCall("sqrt", base)
	}
	return ast.NewPower(base, ast.NewNumberLiteral(new(big.Rat).Set(p)))
}

// spsRadicalChoice is one way to rewrite a factor S^p of the integrand: S'^p replaces it in F, and
// the prefactor P gains S^p / S'^p (S'^p / S^p in a denominator) with exponent shift = p*e0.
type spsRadicalChoice struct {
	side, index int // 0 = numerator, 1 = denominator; position in that factor list
	original    ast.Expr
	replacement ast.Expr
	shift       expForm
}

// spsRadicandChoices lists, per normalizable radical factor, its rewrites.
func spsRadicandChoices(nums, dens []ast.Expr, variable string) [][]spsRadicalChoice {
	var out [][]spsRadicalChoice
	for side, factors := range [][]ast.Expr{nums, dens} {
		for i, f := range factors {
			base, p, ok := radicalPowerFactor(f, variable)
			if !ok {
				continue
			}
			mu, monos, ok := spsRadicandMonomials(base, variable)
			if !ok {
				continue
			}
			var choices []spsRadicalChoice
			for _, e0 := range spsFactorExponents(monos) {
				choices = append(choices, spsRadicalChoice{
					side: side, index: i, original: f,
					replacement: spsRadicalPower(spsShiftedRadicand(mu, monos, e0, variable), p),
					shift:       e0.scaled(p),
				})
			}
			if len(choices) > 0 {
				out = append(out, choices)
			}
		}
	}
	return out
}

// spsDecomposeRadicands retries the decomposition with radicands rewritten as x^(e0) * S'. Each
// normalizable radical is either left as written or rewritten by one of its choices; the all-left
// combination is the plain decomposition, which the caller already tried.
func spsDecomposeRadicands(nums, dens []ast.Expr, sign int, parsed ast.Expr, variable string) (*spsPlan, bool) {
	groups := spsRadicandChoices(nums, dens, variable)
	if len(groups) == 0 {
		return nil, false
	}
	pick := make([]int, len(groups)) // 0 = left as written, k = choice k-1
	for tried := 0; tried < spsMaxRadicandChoices; tried++ {
		// the next combination in odometer order; the all-zero start is never tried
		k := 0
		for ; k < len(groups); k++ {
			pick[k]++
			if pick[k] <= len(groups[k]) {
				break
			}
			pick[k] = 0
		}
		if k == len(groups) {
			return nil, false
		}
		n2 := append([]ast.Expr{}, nums...)
		d2 := append([]ast.Expr{}, dens...)
		extra := spsExtra{q: newExpForm(nil)}
		for g, choice := range pick {
			if choice == 0 {
				continue
			}
			c := groups[g][choice-1]
			if c.side == 0 {
				n2[c.index] = c.replacement
				extra.pre = append(extra.pre, cloneExprAST(c.original))
				extra.preDen = append(extra.preDen, cloneExprAST(c.replacement))
				extra.q = extra.q.plus(c.shift)
			} else {
				d2[c.index] = c.replacement
				extra.pre = append(extra.pre, cloneExprAST(c.replacement))
				extra.preDen = append(extra.preDen, cloneExprAST(c.original))
				extra.q = extra.q.plus(c.shift.neg())
			}
		}
		if plan, ok := spsDecomposeFactors(n2, d2, sign, parsed, variable, extra); ok {
			return plan, true
		}
	}
	return nil, false
}
