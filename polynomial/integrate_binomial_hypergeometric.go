package polynomial

// Symbolic-coefficient binomial-product antiderivatives in terms of Gauss 2F1 and Appell F1.
//
// Integrand shape:  C * x^m * Pi_i (A_i + B_i x^n)^(p_i)   with i = 1 or 2, where C, A_i, B_i are
// free of x (rational literals or symbolic parameters, e.g. (a+b*x^3)^(1/3)/(c+d*x^3)^2), m
// rational (or, for the two-base F1 builder only, a symbolic x-free exponent affine in the
// parameters, Ferratica-b15: x^(-2-2*p), x^(q-1)), n a NONZERO integer (negative for
// A + B/x^k; matchBinomialProductIntegrand reads integers only, but the two-base F1 builder also
// takes a symbolic x-free n (binomialProductIntegrand.nSym, e.g. 2*b, set by the hyperbolic-of-log
// matcher in integrate_hyperbolic_log_power.go): Lemma A below is formal in n), and each p_i either
// rational or a symbolic x-free exponent (a parameter p, for which
// the tower carries exp(p*log(A+Bx^n))). A
// factor (c x)^r with c free of x is admitted as x^r times the locally constant unit (c x)^r/x^r
// (Lemma B with the base c x). Ferratica-swnq (Appell F1), -5bsf (principal-branch
// prefactor of the 2F1 route), -cgs9b (symbolic exponents, negative n, scaled variable powers:
// Lemma A below is formal in p, q and in the sign of n, see its proof).
//
// LEMMA A (antiderivative). Let s = (m+1)/n, s not in {0,-1,-2,...}, and write
// (A_i + B_i x^n)^(p_i) = A_i^(p_i) (1 + (B_i/A_i) x^n)^(p_i). The series
// F1(al; be, bp; ga; X, Y) = sum_{j,k>=0} (al)_{j+k}(be)_j(bp)_k/((ga)_{j+k} j! k!) X^j Y^k (NIST
// Handbook of Mathematical Functions 2010, Ch.16, eq 16.13.1, p.413) with ga = al+1 has the
// coefficient (al)_N/(al+1)_N = al/(al+N), and the binomial series (1-X)^(-be) = sum (be)_j X^j/j!
// (DLMF 15.4.6) then give, termwise,
//
//	d/dx [ x^(m+1)/(m+1) F1(s; -p, -q; s+1; -(B1/A1) x^n, -(B2/A2) x^n) ]
//	    = x^m (1 + (B1/A1) x^n)^p (1 + (B2/A2) x^n)^q,
//
// and with q = 0 the Gauss case d/dx [ x^(m+1)/(m+1) 2F1(s, -p; s+1; -(B/A) x^n) ] =
// x^m (1 + (B/A) x^n)^p. Both hold on the principal branch (the cut plane, see
// cmplxAppellF1Gamma1), since 1 - X is then off (-inf,0] and the analytic continuation of the
// binomial series to that plane IS the principal power.
//
// LEMMA B (branch transport of the prefactor). The ratio (A+B x^n)^phi / (1+(B/A) x^n)^phi of
// principal powers has zero derivative wherever it is analytic -- both factors have logarithmic
// derivative phi n B x^(n-1)/(A+B x^n) -- so it is locally constant, and it differs from the
// constant A^phi by the unit exp(2 pi i phi K) of Corless & Jeffrey, "The Unwinding Number",
// SIGSAM Bulletin 30(2) (1996), Thm 1 (p.30): (z1 z2)^w = z1^w z2^w exp(2 pi i w K(ln z1 + ln z2)).
// Integer powers split exactly, (A+B x^n)^k = A^k (1+(B/A) x^n)^k. So for p = k + phi,
// k = floor(p), 0 < phi < 1,
//
//	(A+B x^n)^p = [ A^k (A+B x^n)^phi / (1+(B/A) x^n)^phi ] (1 + (B/A) x^n)^p    (exact),
//
// and the bracket may be written A^p only when K = 0, e.g. when A is a POSITIVE rational (Im ln A
// = 0). For a negative or symbolic A the plain A^p prefactor is WRONG on part of the plane: the
// old output cbrt(-1)*x*Hypergeometric2F1(-1/3, 1/3, 4/3, x^3) for int (-1+x^3)^(1/3) dx has a
// derivative off by exp(2 pi i/3) at x = 0.5-0.1i.

import (
	"fmt"
	"math/big"
	"math/cmplx"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// maxBinomialHypergeometricDegree caps n (and the integer exponents folded into rationals).
const maxBinomialHypergeometricDegree = 64

// binomialFactor is one base A + B x^n of the product together with its rational exponent.
type binomialFactor struct {
	base       ast.Expr // the input's own base, kept verbatim for the Lemma B prefactor
	a, b       ast.Expr // x-free constant term and x^n coefficient
	aRat, bRat *big.Rat // non-nil exactly when a (resp. b) is a rational literal
	p          *big.Rat // rational exponent; nil when the exponent is symbolic
	pSym       ast.Expr // symbolic x-free exponent; nil when the exponent is rational
}

// isIntegerExponent reports a rational integer exponent (a symbolic one is never integer).
func (bf *binomialFactor) isIntegerExponent() bool {
	return bf != nil && bf.pSym == nil && bf.p != nil && bf.p.IsInt()
}

// scaledVarPower is a factor (c x)^r with c free of x and r a non-integer rational. It
// contributes x^r to m, and the answer keeps the locally constant unit (c x)^r / x^r, whose
// logarithmic derivative r/x - r/x vanishes (Lemma B with the base c x).
type scaledVarPower struct {
	node ast.Expr // the factor as written
	r    *big.Rat
}

// binomialProductIntegrand is C * Pi_j (c_j x)^(r_j) * x^m * Pi (A_i + B_i x^n)^(p_i).
type binomialProductIntegrand struct {
	cRat   *big.Rat          // rational part of C
	cAST   []ast.Expr        // remaining x-free factors of C
	m      *big.Rat          // total exponent of x, the r_j included (its rational part, see mSym)
	mSym   ast.Expr          // nil, or the nonconstant parameter part of the exponent of x: m_total = m + mSym
	n      int64             // nonzero; negative for A + B/x^k; 0 exactly when nSym is set
	nSym   ast.Expr          // nil, or the x-free exponent n of x^n when it is symbolic (2*b), see binomialSymbolicNS
	xnNode ast.Expr          // nil, or with nSym the power as the integrand writes it ((c*x)^n), see xPower
	bases  []*binomialFactor // 1 or 2 distinct bases, merged, each with a nonzero exponent
	scaled []scaledVarPower  // the (c x)^(r_j) units, in input order
	units  []quotientUnit    // the (N/D)^e = unit * N^e D^(-e) units, in input order
}

// quotientUnit is a factor F = B^e whose base B is the quotient N/D of two binomials of the same
// degree, read as N^e D^(-e) (two binomial bases). The ratio F / (N^e D^(-e)) has zero logarithmic
// derivative, e (N/D)'/(N/D) - e N'/N + e D'/D = 0, so it is locally constant wherever analytic: the
// unwinding unit exp(2 pi i e K) of Corless-Jeffrey, The Unwinding Number, Thm 1 (p.30). The answer
// keeps it as written, node / (num * den) (Ferratica-3pgle).
type quotientUnit struct {
	node     ast.Expr // the factor as written
	num, den ast.Expr // N^e and D^(-e)
}

// matchBinomialProductIntegrand recognizes C * x^m * Pi (base_i)^(p_i). Denominator factors negate
// exponents; sqrt/cbrt count as exponents 1/2 and 1/3; a bare base has exponent 1; identical
// bases (same A and B) are merged by adding exponents, which is exact for one and the same base.
// A nested power (z^v)^w is peeled only for integer w, because (z^v)^w = z^(vw) exp(2 pi i w K)
// (Corless-Jeffrey Thm 5) is exact only then. It returns false, never an error, on anything else.
func matchBinomialProductIntegrand(expr ast.Expr, variable string) (*binomialProductIntegrand, bool) {
	in, ok := matchBinomialProductFactors(expr, variable)
	if !ok {
		return nil, false
	}
	nonInteger := false
	for _, bf := range in.bases {
		if !bf.isIntegerExponent() {
			nonInteger = true
		}
	}
	if !nonInteger || len(in.bases) == 0 || len(in.bases) > 2 {
		return nil, false
	}
	// A base with a non-integer exponent comes first (it carries the Lemma B prefactor; the integer
	// exponent of the other base is exact). Ties keep the input order.
	if len(in.bases) == 2 && in.bases[0].isIntegerExponent() && !in.bases[1].isIntegerExponent() {
		in.bases[0], in.bases[1] = in.bases[1], in.bases[0]
	}
	return in, true
}

// matchBinomialProductFactors is the factor reading of matchBinomialProductIntegrand without its
// conditions on the bases: any number of distinct bases (none included), in input order, with any
// exponents. The Appell F1 and 2F1 builders need one or two bases and a non-integer exponent
// (matchBinomialProductIntegrand); the symbolic-power rational route needs integer exponents only
// (gauss2F1RationalSymbolicPowerCandidate, Ferratica-ct78f).
func matchBinomialProductFactors(expr ast.Expr, variable string) (*binomialProductIntegrand, bool) {
	if expr == nil {
		return nil, false
	}
	in := &binomialProductIntegrand{cRat: big.NewRat(1, 1), m: new(big.Rat)}
	var order []string
	byKey := map[string]*binomialFactor{}
	factors := flattenMulFactors(expr)
	// The binomial bases under the radicals, for dividing them out of a polynomial cofactor below.
	var radicands []ast.Expr
	for _, f := range factors {
		if !exprDependsOnVariable(f, variable) {
			continue
		}
		if base, exp, expSym, ok := peelRadicalFactor(f, variable); ok && (expSym != nil || !exp.IsInt()) {
			if _, _, _, _, _, okB := parseBinomialBase(base, variable); okB {
				radicands = append(radicands, base)
			}
		}
	}
	for _, f := range factors {
		if !exprDependsOnVariable(f, variable) {
			if r, ok := evalNumericRationalConstant(f); ok {
				in.cRat.Mul(in.cRat, r)
				continue
			}
			in.cAST = append(in.cAST, f)
			continue
		}
		if e, ok := matchVarPowerFactor(f, variable); ok {
			in.m.Add(in.m, e)
			continue
		}
		if coef, coefRat, r, ok := matchScaledVarPowerFactor(f, variable); ok {
			in.m.Add(in.m, r)
			if r.IsInt() {
				// (c x)^k = c^k x^k exactly for an integer k (Corless-Jeffrey Thm 1: the unit
				// exp(2 pi i k K) is 1 for integer k).
				rat, num, den, ok := binomialIntegerPowerParts(coef, coefRat, r)
				if !ok {
					return nil, false
				}
				in.cRat.Mul(in.cRat, rat)
				in.cAST = append(in.cAST, num...)
				for _, d := range den {
					in.cAST = append(in.cAST, ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), d))
				}
			} else {
				in.scaled = append(in.scaled, scaledVarPower{node: f, r: r})
			}
			continue
		}
		base, exp, expSym, ok := peelRadicalFactor(f, variable)
		if !ok {
			return nil, false
		}
		if expSym != nil && isSymbolNamed(base, variable) {
			// x^E with E a symbolic x-free exponent (x^(-3-2*p), x^(q-1), also 1/x^(2*p)): E joins the
			// exponent of x as c + parameters (expForm, exact affine arithmetic over Q in the x-free
			// atoms), c into m and the parameter part into mSym. Lemma A is formal in s = (m+1)/n
			// (see below), so a symbolic m is as good as a symbolic p. Exactly one such factor: two
			// are not merged, in the spirit of addBinomialFactor (their sum could be a constant the
			// route cannot see). An exponent that is a constant in disguise (p-p+3) is folded into m.
			if !in.absorbSymbolicXExponent(expSym) {
				return nil, false
			}
			continue
		}
		if a, b, aRat, bRat, n, ok := parseBinomialBase(base, variable); ok {
			if !addBinomialFactor(in, byKey, &order, base, a, b, aRat, bRat, n, exp, expSym) {
				return nil, false
			}
			continue
		}
		// A base B = N/D, a quotient of two binomials of one degree n (or a binomial written
		// unexpanded, D constant): B^e = unit * N^e * D^(-e) with the unit locally constant
		// (quotientUnit); an integer e splits exactly and needs no unit.
		q, ok := splitBinomialQuotientBase(base, variable)
		if !ok {
			// A polynomial cofactor that is a product of a radicand's binomial with another binomial,
			// written out: (a+b*x^3)*(c^2*(a+b*x^3)-d^2) is how the radical normal form prints the
			// denominator of the radical piece of 1/(a*c+b*c*x^3+d*sqrt(a+b*x^3)) (RUBI 1.3.2, batch
			// 09). With an INTEGER exponent the factors split exactly; the radicand's binomial merges
			// with the radical's own factor by addBinomialFactor.
			if expSym == nil && exp.IsInt() {
				if pieces, okP := binomialDivideOutRadicands(base, variable, radicands); okP {
					if pieces.xPower > 0 {
						in.m.Add(in.m, new(big.Rat).Mul(exp, big.NewRat(pieces.xPower, 1)))
					}
					for _, pc := range pieces.pieces {
						e := new(big.Rat).Mul(exp, big.NewRat(pc.mult, 1))
						if !addBinomialFactor(in, byKey, &order, pc.base, pc.a, pc.b, pc.aRat, pc.bRat, pc.n, e, nil) {
							return nil, false
						}
					}
					if pieces.constant != nil {
						if r, okR := evalNumericRationalConstant(pieces.constant); okR {
							// an integer power of a rational constant
							num := new(big.Rat).Set(r)
							k := exp.Num().Int64()
							pow := big.NewRat(1, 1)
							for i := int64(0); i < k; i++ {
								pow.Mul(pow, num)
							}
							for i := int64(0); i > k; i-- {
								pow.Quo(pow, num)
							}
							in.cRat.Mul(in.cRat, pow)
						} else {
							in.cAST = append(in.cAST, ast.NewPower(pieces.constant, ast.NewNumberLiteral(new(big.Rat).Set(exp))))
						}
					}
					continue
				}
			}
			return nil, false
		}
		negExp, negSym := negateBinomialExponent(exp, expSym)
		if !addBinomialFactor(in, byKey, &order, q.num, q.na, q.nb, q.naRat, q.nbRat, q.n, exp, expSym) {
			return nil, false
		}
		if q.den == nil {
			continue // B is the binomial N itself, the same value
		}
		if !addBinomialFactor(in, byKey, &order, q.den, q.da, q.db, q.daRat, q.dbRat, q.n, negExp, negSym) {
			return nil, false
		}
		if expSym != nil || !exp.IsInt() {
			in.units = append(in.units, quotientUnit{
				node: f,
				num:  binomialPowerExpr(q.num, exp, expSym),
				den:  binomialPowerExpr(q.den, negExp, negSym),
			})
		}
	}
	if in.cRat.Sign() == 0 {
		return nil, false
	}
	for _, key := range order {
		bf := byKey[key]
		if bf.pSym == nil && bf.p.Sign() == 0 {
			continue // B^p * B^-p = 1 exactly
		}
		in.bases = append(in.bases, bf)
	}
	if !fitsInt64Rat(in.m) {
		return nil, false
	}
	for _, bf := range in.bases {
		if bf.p != nil && !fitsInt64Rat(bf.p) {
			return nil, false
		}
	}
	return in, true
}

// absorbSymbolicXExponent folds a factor x^E, E a symbolic x-free exponent, into the exponent of x as
// c + parameters (expForm: exact affine arithmetic over Q in the x-free atoms): c joins m and the
// parameter part becomes mSym. It returns false when the exponent is not such a form or when a
// symbolic exponent of x was already recorded (two are not merged: their sum could be a constant the
// route cannot see).
func (in *binomialProductIntegrand) absorbSymbolicXExponent(expSym ast.Expr) bool {
	form, ok := parseExpForm(expSym)
	if !ok || in.mSym != nil {
		return false
	}
	in.m.Add(in.m, form.c)
	if rest := form.plusConst(new(big.Rat).Neg(form.c)); len(rest.coef) > 0 {
		in.mSym = rest.expr()
	}
	return true
}

// matchScaledVarPowerFactor recognizes (c x)^r, sqrt(c x) and cbrt(c x) with c free of x and r
// rational; a bare x^r is matchVarPowerFactor's. coefRat is non-nil when c is a rational literal.
func matchScaledVarPowerFactor(f ast.Expr, variable string) (coef ast.Expr, coefRat *big.Rat, r *big.Rat, ok bool) {
	base, exp, expSym, ok := peelRadicalFactor(f, variable)
	if !ok || expSym != nil || exp == nil {
		return nil, nil, nil, false
	}
	c, ok := homogeneousLinearCoeff(base, variable)
	if !ok || c == nil || exprDependsOnVariable(c, variable) {
		return nil, nil, nil, false
	}
	if cr, isRat := evalNumericRationalConstant(c); isRat {
		if cr.Sign() == 0 {
			return nil, nil, nil, false
		}
		return c, cr, exp, true
	}
	return c, nil, exp, true
}

// addBinomialFactor records the factor (A + B x^n)^e, merging it with a recorded base of the same A
// and B by adding exponents: z^a z^b = exp(a Log z) exp(b Log z) = z^(a+b) for principal powers of one
// and the same z, symbolic exponents included. Two symbolic exponents are not merged (their sum could
// be an integer the route cannot see); a symbolic and a rational one are.
func addBinomialFactor(in *binomialProductIntegrand, byKey map[string]*binomialFactor, order *[]string,
	base, a, b ast.Expr, aRat, bRat *big.Rat, n int64, exp *big.Rat, expSym ast.Expr) bool {
	if in.n == 0 {
		in.n = n
	} else if in.n != n {
		return false
	}
	key := formatExpr(a) + "|" + formatExpr(b)
	if existing := byKey[key]; existing != nil {
		switch {
		case existing.pSym == nil && expSym == nil:
			existing.p.Add(existing.p, exp)
		case existing.pSym != nil && expSym != nil:
			return false
		case existing.pSym != nil:
			existing.pSym = addRationalToExponentAST(existing.pSym, exp)
		default:
			existing.pSym = addRationalToExponentAST(cloneExprAST(expSym), existing.p)
			existing.p = nil
		}
		return true
	}
	bf := &binomialFactor{base: base, a: a, b: b, aRat: aRat, bRat: bRat}
	if expSym != nil {
		bf.pSym = cloneExprAST(expSym)
	} else {
		bf.p = new(big.Rat).Set(exp)
	}
	byKey[key] = bf
	*order = append(*order, key)
	return true
}

// addRationalToExponentAST returns sym + r as an AST (sym itself when r = 0).
func addRationalToExponentAST(sym ast.Expr, r *big.Rat) ast.Expr {
	if r == nil || r.Sign() == 0 {
		return sym
	}
	if r.Sign() < 0 {
		return ast.NewSub(sym, ast.NewNumberLiteral(new(big.Rat).Neg(r)))
	}
	return ast.NewAdd(sym, ast.NewNumberLiteral(new(big.Rat).Set(r)))
}

// negateBinomialExponent returns -e for a rational or symbolic exponent.
func negateBinomialExponent(exp *big.Rat, expSym ast.Expr) (*big.Rat, ast.Expr) {
	if expSym != nil {
		if inner, ok := stripLeadingUnaryMinus(expSym); ok {
			return nil, cloneExprAST(inner)
		}
		return nil, &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(expSym)}
	}
	return new(big.Rat).Neg(exp), nil
}

// binomialPowerExpr is base^e for a rational or symbolic exponent.
func binomialPowerExpr(base ast.Expr, exp *big.Rat, expSym ast.Expr) ast.Expr {
	if expSym != nil {
		return ast.NewPower(cloneExprAST(base), cloneExprAST(expSym))
	}
	return rationalPowerExpr(cloneExprAST(base), exp)
}

// binomialQuotient is a base B = N/D with N = na + nb x^n and D = da + db x^n (den nil when D is a
// constant, folded into N).
type binomialQuotient struct {
	num, den                   ast.Expr
	na, nb, da, db             ast.Expr
	naRat, nbRat, daRat, dbRat *big.Rat
	n                          int64
}

// splitBinomialQuotientBase writes a base B, a rational function of the variable over Q(params), as
// N/D with N and D binomials A + B x^n of the same degree n (Ferratica-3pgle): the tangent and
// sine charts of a + b*sec(theta)^2 give the radicands a + b + b*u^2 written as (a/(1+u^2) + b)*(1+u^2),
// and a + b*(1-u^2)^(-1) = (a + b - a*u^2)/(1 - u^2). N and D are exactly the numerator and denominator
// of B, so N/D has the value of B. When the constant term of D is a negative rational both are
// negated. ok=false when B is not such a quotient, needs an algebraic extension, or when the printed
// coefficients would mention a symbol B does not have (the builder renames e and pi).
func splitBinomialQuotientBase(base ast.Expr, variable string) (binomialQuotient, bool) {
	var q binomialQuotient
	if base == nil || !exprDependsOnVariable(base, variable) {
		return q, false
	}
	params := collectFreeParams(base, variable)
	builder := NewFieldBuilderWithParams(variable, params)
	rf, err := builder.BuildNormalized(cloneExprAST(base))
	if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) > 0 {
		return q, false
	}
	rf = rf.Simplify()
	allowed := map[string]bool{variable: true}
	for _, name := range params {
		allowed[name] = true
	}
	// twoTerms returns the coefficients (c0, cn) of a binomial c0 + cn x^n as polynomials over the
	// parameters.
	twoTerms := func(p *PolyMV) (*PolyMV, *PolyMV, int64, bool) {
		coeffs, _, ok := polyMVCoeffsByVar(p, variable)
		if !ok || len(coeffs) < 2 || coeffs[0] == nil || coeffs[0].IsZero() {
			return nil, nil, 0, false
		}
		var cn *PolyMV
		var n int64
		for k := 1; k < len(coeffs); k++ {
			if coeffs[k] == nil || coeffs[k].IsZero() {
				continue
			}
			if cn != nil {
				return nil, nil, 0, false
			}
			cn, n = coeffs[k], int64(k)
		}
		if cn == nil || n > maxBinomialHypergeometricDegree {
			return nil, nil, 0, false
		}
		return coeffs[0], cn, n, true
	}
	n0, nn, n, ok := twoTerms(rf.Num)
	if !ok {
		return q, false
	}
	one := NewPolyConst(big.NewRat(1, 1))
	numDen, denDen := rf.Den, one
	var d0, dn *PolyMV
	if rf.Den != nil && polyHasVariable(rf.Den, variable) {
		var dk int64
		d0, dn, dk, ok = twoTerms(rf.Den)
		if !ok || dk != n {
			return q, false
		}
		numDen = one
	}
	if d0 != nil {
		if c, isConst := polyMVConstStrict(d0); isConst && c.Sign() < 0 {
			n0, nn, d0, dn = n0.Neg(), nn.Neg(), d0.Neg(), dn.Neg()
		}
	}
	coefAST := func(c *PolyMV, den *PolyMV) (ast.Expr, bool) {
		e, perr := parseStandaloneExpr(NewRationalFunc(c, den).Simplify().String())
		if perr != nil || e == nil {
			return nil, false
		}
		for _, name := range collectFreeParams(e, variable) {
			if !allowed[name] {
				return nil, false
			}
		}
		return e, true
	}
	binom := func(c0, cn, den *PolyMV) (ast.Expr, bool) {
		a, ok1 := coefAST(c0, den)
		b, ok2 := coefAST(cn, den)
		if !ok1 || !ok2 {
			return nil, false
		}
		xn := rationalPowerExpr(ast.NewVariable(variable), big.NewRat(n, 1))
		if lit, isLit := tcLiteral(b); isLit && lit.Sign() < 0 {
			return ast.NewSub(a, tcMul(ast.NewNumberLiteral(new(big.Rat).Neg(lit)), xn)), true
		}
		if inner, isNeg := stripLeadingUnaryMinus(b); isNeg {
			return ast.NewSub(a, tcMul(inner, xn)), true
		}
		return ast.NewAdd(a, tcMul(b, xn)), true
	}
	numAST, ok := binom(n0, nn, numDen)
	if !ok {
		return q, false
	}
	q.num, q.n = numAST, n
	if q.na, q.nb, q.naRat, q.nbRat, _, ok = parseBinomialBase(numAST, variable); !ok {
		return q, false
	}
	if d0 == nil {
		return q, true
	}
	denAST, ok := binom(d0, dn, denDen)
	if !ok {
		return q, false
	}
	q.den = denAST
	if q.da, q.db, q.daRat, q.dbRat, _, ok = parseBinomialBase(denAST, variable); !ok {
		return q, false
	}
	return q, true
}

func fitsInt64Rat(r *big.Rat) bool {
	return r != nil && r.Num().IsInt64() && r.Denom().IsInt64()
}

func isPowerOrRadicalNode(e ast.Expr) bool {
	switch x := e.(type) {
	case *ast.CallExpr:
		if x.Callee != nil && len(x.Args) == 1 {
			switch strings.ToLower(x.Callee.Name) {
			case "sqrt", "cbrt":
				return true
			}
		}
	case *ast.BinaryExpr:
		return x.Op == ast.BinaryPow
	}
	return false
}

// peelRadicalFactor splits a factor into (base, exponent): base^r, sqrt(base), cbrt(base) or a
// bare base. The exponent is returned as a rational (exp) or, for base^p with p a symbolic x-free
// expression, as an AST (expSym); exactly one of the two is non-nil on success.
func peelRadicalFactor(f ast.Expr, variable string) (base ast.Expr, exp *big.Rat, expSym ast.Expr, ok bool) {
	switch e := f.(type) {
	case *ast.CallExpr:
		if e.Callee != nil && len(e.Args) == 1 {
			switch strings.ToLower(e.Callee.Name) {
			case "sqrt":
				return peelWithOuterExponent(e.Args[0], big.NewRat(1, 2), variable)
			case "cbrt":
				return peelWithOuterExponent(e.Args[0], big.NewRat(1, 3), variable)
			}
		}
		return nil, nil, nil, false
	case *ast.BinaryExpr:
		if e.Op == ast.BinaryPow {
			if r, ok := evalNumericRationalConstant(e.Right); ok {
				return peelWithOuterExponent(e.Left, r, variable)
			}
			// A symbolic, x-free exponent: (A + B x^n)^p with p a parameter. Lemma A is formal in
			// p (the binomial series (1-X)^(-be) = sum (be)_j X^j/j! holds for every be), so the
			// antiderivative holds for it too; a nested power under a symbolic exponent is declined
			// because (z^v)^w = z^(vw) only up to the unwinding unit (Corless-Jeffrey Thm 5).
			if !exprDependsOnVariable(e.Right, variable) && !isPowerOrRadicalNode(e.Left) {
				return e.Left, nil, e.Right, true
			}
			return nil, nil, nil, false
		}
	}
	return f, big.NewRat(1, 1), nil, true
}

// peelWithOuterExponent handles inner^outer where inner may itself be a power or radical; that is
// exact (integer outer exponent, Corless-Jeffrey Thm 5 with w an integer) or declined.
func peelWithOuterExponent(inner ast.Expr, outer *big.Rat, variable string) (ast.Expr, *big.Rat, ast.Expr, bool) {
	if isPowerOrRadicalNode(inner) {
		if !outer.IsInt() {
			return nil, nil, nil, false
		}
		b, e, eSym, ok := peelRadicalFactor(inner, variable)
		if !ok {
			return nil, nil, nil, false
		}
		if eSym != nil {
			if outer.Cmp(big.NewRat(-1, 1)) == 0 {
				return b, nil, &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(eSym)}, true
			}
			return b, nil, ast.NewMul(ast.NewNumberLiteral(new(big.Rat).Set(outer)), cloneExprAST(eSym)), true
		}
		return b, new(big.Rat).Mul(e, outer), nil, true
	}
	return inner, new(big.Rat).Set(outer), nil, true
}

type binomialTerm struct {
	coef *big.Rat
	syms []ast.Expr
}

type binomialGroup struct {
	rat  *big.Rat
	syms []binomialTerm
}

// collectBinomialTerms flattens +, - and unary minus into signed terms coef * (x-free factors) * x^k.
func collectBinomialTerms(e ast.Expr, sign int, variable string, groups map[int64]*binomialGroup) bool {
	switch x := e.(type) {
	case *ast.BinaryExpr:
		switch x.Op {
		case ast.BinaryAdd:
			return collectBinomialTerms(x.Left, sign, variable, groups) && collectBinomialTerms(x.Right, sign, variable, groups)
		case ast.BinarySub:
			return collectBinomialTerms(x.Left, sign, variable, groups) && collectBinomialTerms(x.Right, -sign, variable, groups)
		}
	case *ast.UnaryExpr:
		switch x.Op {
		case ast.UnaryMinus:
			return collectBinomialTerms(x.Expr, -sign, variable, groups)
		case ast.UnaryPlus:
			return collectBinomialTerms(x.Expr, sign, variable, groups)
		}
	}
	coef := big.NewRat(int64(sign), 1)
	var syms []ast.Expr
	k := int64(0)
	for _, f := range flattenMulFactors(e) {
		if !exprDependsOnVariable(f, variable) {
			if r, ok := evalNumericRationalConstant(f); ok {
				coef.Mul(coef, r)
				continue
			}
			syms = append(syms, f)
			continue
		}
		exp, ok := matchVarPowerFactor(f, variable)
		if !ok || !exp.IsInt() || !exp.Num().IsInt64() {
			return false
		}
		k += exp.Num().Int64()
		if k > maxBinomialHypergeometricDegree || k < -maxBinomialHypergeometricDegree {
			return false
		}
	}
	if coef.Sign() == 0 {
		return true // an identically zero term contributes nothing
	}
	g := groups[k]
	if g == nil {
		g = &binomialGroup{rat: new(big.Rat)}
		groups[k] = g
	}
	if len(syms) == 0 {
		g.rat.Add(g.rat, coef)
	} else {
		g.syms = append(g.syms, binomialTerm{coef: coef, syms: syms})
	}
	return true
}

// binomialGroupExpr rebuilds the sum of a group as an AST (rational part first, then symbolic
// terms), returning the rational value too when the group has no symbolic term.
func binomialGroupExpr(g *binomialGroup) (ast.Expr, *big.Rat) {
	type piece struct {
		neg bool
		mag ast.Expr
	}
	var pieces []piece
	if g.rat.Sign() != 0 {
		pieces = append(pieces, piece{g.rat.Sign() < 0, ast.NewNumberLiteral(new(big.Rat).Abs(g.rat))})
	}
	for _, t := range g.syms {
		facs := make([]ast.Expr, len(t.syms))
		for i, s := range t.syms {
			facs[i] = cloneExprAST(s)
		}
		mag := buildMulFromFactors(facs)
		if abs := new(big.Rat).Abs(t.coef); abs.Cmp(big.NewRat(1, 1)) != 0 {
			mag = ast.NewMul(ast.NewNumberLiteral(abs), mag)
		}
		pieces = append(pieces, piece{t.coef.Sign() < 0, mag})
	}
	if len(pieces) == 0 {
		return nil, nil
	}
	out := pieces[0].mag
	if pieces[0].neg {
		out = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: out}
	}
	for _, pc := range pieces[1:] {
		if pc.neg {
			out = ast.NewSub(out, pc.mag)
		} else {
			out = ast.NewAdd(out, pc.mag)
		}
	}
	if len(g.syms) == 0 {
		return out, new(big.Rat).Set(g.rat)
	}
	return out, nil
}

// parseBinomialBase recognizes A + B x^n: exactly two exponent groups {0, n}, n a nonzero integer
// with |n| <= 64 (negative for A + B/x^k), each term being an x-free coefficient times x^k with k
// an integer.
func parseBinomialBase(base ast.Expr, variable string) (a, b ast.Expr, aRat, bRat *big.Rat, n int64, ok bool) {
	groups := map[int64]*binomialGroup{}
	if !collectBinomialTerms(base, 1, variable, groups) || len(groups) != 2 {
		// A product of sums is read after distributing it: (m+3)*(1+c^2*x^2), printed by a by-parts
		// remainder as (x^2*m + 3*x^2)*c^2 + m + 3, is the binomial (m+3) + (m+3)*c^2*x^2 (RUBI batch 25).
		// The terms are the same polynomial, so nothing is assumed.
		groups = map[int64]*binomialGroup{}
		for _, term := range sfbpDistribute(base) {
			if !collectBinomialTerms(term, 1, variable, groups) {
				return nil, nil, nil, nil, 0, false
			}
		}
		if len(groups) != 2 {
			return nil, nil, nil, nil, 0, false
		}
	}
	g0 := groups[0]
	if g0 == nil {
		return nil, nil, nil, nil, 0, false
	}
	var gn *binomialGroup
	for k, g := range groups {
		if k != 0 {
			n, gn = k, g
		}
	}
	if gn == nil || n == 0 || n > maxBinomialHypergeometricDegree || n < -maxBinomialHypergeometricDegree {
		return nil, nil, nil, nil, 0, false
	}
	a, aRat = binomialGroupExpr(g0)
	b, bRat = binomialGroupExpr(gn)
	if a == nil || b == nil {
		return nil, nil, nil, nil, 0, false // a group that cancels to 0
	}
	return a, b, aRat, bRat, n, true
}

// binomialFreeConstantsNondegenerate is the degeneracy guard, decided by numeric evaluation of the
// x-free ASTs at the two parameter sets of verifyHypergeometricAnswerByComplexAD: A_i and B_i must
// not vanish at every set, and for two bases B1/A1 - B2/A2 must not vanish at every set (proportional
// bases belong to the core and the 2F1 route, not to F1).
func binomialFreeConstantsNondegenerate(in *binomialProductIntegrand, variable string) bool {
	var exprs []ast.Expr
	for _, bf := range in.bases {
		exprs = append(exprs, bf.a, bf.b)
	}
	_, sets, ok := hypergeometricFreeParams(variable, exprs...)
	if !ok {
		return false
	}
	const tiny = 1e-12
	eval := func(e ast.Expr, env map[string]complex128) (complex128, bool) {
		v, err := cdEval(e, variable, env)
		if err != nil {
			return 0, false
		}
		return v.v, true
	}
	aZero := make([]bool, len(in.bases))
	bZero := make([]bool, len(in.bases))
	for i := range in.bases {
		aZero[i], bZero[i] = true, true
	}
	proportional := len(in.bases) == 2
	for _, env := range sets {
		var ratio [2]complex128
		for i, bf := range in.bases {
			av, ok := eval(bf.a, env)
			if !ok {
				return false
			}
			bv, ok := eval(bf.b, env)
			if !ok {
				return false
			}
			if cmplx.Abs(av) >= tiny {
				aZero[i] = false
				ratio[i] = bv / av
			} else {
				// A_i ~ 0 at this set: the ratio is meaningless, so it cannot witness proportionality.
				proportional = false
			}
			if cmplx.Abs(bv) >= tiny {
				bZero[i] = false
			}
		}
		if proportional {
			if cmplx.Abs(ratio[0]-ratio[1]) >= tiny*(1+cmplx.Abs(ratio[0])+cmplx.Abs(ratio[1])) {
				proportional = false
			}
		}
	}
	for i := range in.bases {
		if aZero[i] || bZero[i] {
			return false
		}
	}
	return !proportional
}

// binomialS returns s = (m+1)/n, or ok=false when s is 0 or a negative integer (Lemma A needs
// ga = s+1 outside {0,-1,-2,...}).
func binomialS(in *binomialProductIntegrand) (*big.Rat, bool) {
	if in.mSym != nil || in.nSym != nil {
		// s is not rational: binomialSymbolicS. Every caller that reads in.m alone (the 2F1 builders)
		// must decline rather than use the rational part of a symbolic exponent.
		return nil, false
	}
	s := new(big.Rat).Add(in.m, big.NewRat(1, 1))
	s.Quo(s, big.NewRat(in.n, 1))
	if s.IsInt() && s.Sign() <= 0 {
		return nil, false
	}
	return s, true
}

// mPlusOneAffine returns m+1 as an exact affine form (expForm) in the parameters: the rational part of m plus
// one plus the parameter part mSym (which is nil for a rational exponent).
func (in *binomialProductIntegrand) mPlusOneAffine() (expForm, bool) {
	out := newExpForm(new(big.Rat).Add(in.m, big.NewRat(1, 1)))
	if in.mSym == nil {
		return out, true
	}
	sym, ok := parseExpForm(in.mSym)
	if !ok {
		return expForm{}, false
	}
	return out.plus(sym), true
}

// binomialSymbolicS is binomialS for a symbolic exponent of x: it returns s = (m+1)/n and s+1 as
// canonical expressions in the parameters. Lemma A is formal in s, so it needs only that m+1 is not
// the zero form and that s+1 is not a nonpositive integer for the parameter values in force; for an
// exponent with a nonconstant parameter part neither can be decided symbolically, the same generic
// convention as dividing by (p+1) in the answer. ok=false for a rational exponent (binomialS's) and
// when m+1 vanishes identically.
func binomialSymbolicS(in *binomialProductIntegrand) (s, sPlusOne ast.Expr, ok bool) {
	if in.mSym == nil || in.nSym != nil {
		return nil, nil, false
	}
	mp1, ok := in.mPlusOneAffine()
	if !ok || mp1.isZero() {
		return nil, nil, false
	}
	sAff := mp1.scaled(big.NewRat(1, in.n))
	return sAff.expr(), sAff.plusConst(big.NewRat(1, 1)).expr(), true
}

// binomialSymbolicNS is binomialSymbolicS for a symbolic exponent n of x^n (in.nSym set): it returns
// s = (m+1)/n and s+1 = (m+1+n)/n. m+1 and n are read as exact affine forms (expForm) in the
// parameters; s is then a quotient of two of them, so it is kept as an expression (1/(2*b)) rather
// than as a form, and it is the rational literal when both are constants. Lemma A is formal in n (it
// is termwise differentiation of the double series, d/dx x^(m+1+nN) = (m+1+nN) x^(m+nN), which
// holds for every constant n), so only two things are needed: n is not the zero form, and s is not
// a nonpositive integer (ga = s+1 outside {0,-1,-2,...}). For a form with a parameter the second
// cannot be decided symbolically and is assumed for generic parameter values, the same convention
// as dividing by (m+1) in the answer (RUBI's answers make the same one). ok=false when n or m+1
// vanishes identically or when s is a constant nonpositive integer.
func binomialSymbolicNS(in *binomialProductIntegrand) (s, sPlusOne ast.Expr, ok bool) {
	if in.nSym == nil {
		return nil, nil, false
	}
	nForm, ok := parseExpForm(in.nSym)
	if !ok || nForm.isZero() {
		return nil, nil, false
	}
	mp1, ok := in.mPlusOneAffine()
	if !ok || mp1.isZero() {
		return nil, nil, false
	}
	if nc, nConst := nForm.constant(); nConst {
		if mc, mConst := mp1.constant(); mConst {
			sRat := new(big.Rat).Quo(mc, nc)
			if sRat.IsInt() && sRat.Sign() <= 0 {
				return nil, nil, false
			}
			return ast.NewNumberLiteral(sRat), ast.NewNumberLiteral(new(big.Rat).Add(sRat, big.NewRat(1, 1))), true
		}
		sForm := mp1.scaled(new(big.Rat).Inv(nc))
		return sForm.expr(), sForm.plusConst(big.NewRat(1, 1)).expr(), true
	}
	return ast.NewDiv(mp1.expr(), nForm.expr()), ast.NewDiv(mp1.plus(nForm).expr(), nForm.expr()), true
}

// binomialRatio is T = B x^n / A written as +-(coef * x^n) with coef free of a leading sign
// (nil coef means 1).
type binomialRatio struct {
	neg  bool
	coef ast.Expr
	xn   ast.Expr
}

// term returns coef * x^n.
func (t binomialRatio) term() ast.Expr {
	if t.coef == nil {
		return t.xn
	}
	return ast.NewMul(t.coef, t.xn)
}

// argument returns X = -T, the argument of the hypergeometric function.
func (t binomialRatio) argument() ast.Expr {
	if t.neg {
		return t.term()
	}
	if t.coef == nil {
		return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: t.xn}
	}
	// Push the sign into the numerator of b/a so it renders as (-b)/a*x^n.
	if q, ok := t.coef.(*ast.BinaryExpr); ok && q.Op == ast.BinaryDiv {
		return ast.NewMul(ast.NewDiv(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: q.Left}, q.Right), t.xn)
	}
	return ast.NewMul(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: t.coef}, t.xn)
}

// onePlus returns 1 + T.
func (t binomialRatio) onePlus() ast.Expr {
	one := ast.NewNumberLiteral(big.NewRat(1, 1))
	if t.neg {
		return ast.NewSub(one, t.term())
	}
	return ast.NewAdd(one, t.term())
}

// binomialRatioOf builds T = B x^n / A for a matched factor.
func binomialRatioOf(f *binomialFactor, variable string, n int64) binomialRatio {
	return binomialRatioOfPower(f, rationalPowerExpr(ast.NewVariable(variable), big.NewRat(n, 1)))
}

// xPower returns x^n for the product's exponent: the rational power for an integer n, and
// x^(nSym) for a symbolic one. Each call builds a fresh node.
func (in *binomialProductIntegrand) xPower(variable string) ast.Expr {
	if in.xnNode != nil {
		// A power-like node of degree nSym, (c*x)^n: Lemma A needs only x*D(X)/X = n for X = x^n.
		return cloneExprAST(in.xnNode)
	}
	if in.nSym != nil {
		return ast.NewPower(ast.NewVariable(variable), cloneExprAST(in.nSym))
	}
	return rationalPowerExpr(ast.NewVariable(variable), big.NewRat(in.n, 1))
}

// ratioOf is binomialRatioOf for the product's own exponent, integer or symbolic.
func (in *binomialProductIntegrand) ratioOf(f *binomialFactor, variable string) binomialRatio {
	return binomialRatioOfPower(f, in.xPower(variable))
}

// binomialRatioOfPower builds T = B xn / A, with xn the already-built power of x (a rational power
// or a symbolic one: Lemma A is formal in n, so nothing below looks at its exponent).
func binomialRatioOfPower(f *binomialFactor, xn ast.Expr) binomialRatio {
	if f.aRat != nil && f.bRat != nil {
		return binomialRatioFromRatsPower(f.bRat, f.aRat, xn)
	}
	t := binomialRatio{xn: xn}
	var coef ast.Expr
	if f.bRat != nil {
		t.neg = f.bRat.Sign() < 0
		if abs := new(big.Rat).Abs(f.bRat); abs.Cmp(big.NewRat(1, 1)) != 0 {
			coef = ast.NewNumberLiteral(abs)
		}
	} else {
		inner, neg := splitLeadingMinus(cloneExprAST(f.b))
		t.neg = neg
		coef = inner
	}
	if f.aRat != nil {
		if f.aRat.Sign() < 0 {
			t.neg = !t.neg
		}
		if abs := new(big.Rat).Abs(f.aRat); abs.Cmp(big.NewRat(1, 1)) != 0 {
			if coef == nil {
				coef = ast.NewNumberLiteral(new(big.Rat).Inv(abs))
			} else {
				coef = ast.NewDiv(coef, ast.NewNumberLiteral(abs))
			}
		}
	} else {
		if coef == nil {
			coef = ast.NewNumberLiteral(big.NewRat(1, 1))
		}
		inner, neg := splitLeadingMinus(cloneExprAST(f.a))
		if neg {
			t.neg = !t.neg
		}
		coef = ast.NewDiv(coef, inner)
	}
	t.coef = coef
	return t
}

// splitLeadingMinus returns (inner, true) for -inner and (e, false) otherwise.
func splitLeadingMinus(e ast.Expr) (ast.Expr, bool) {
	if inner, ok := stripLeadingUnaryMinus(e); ok {
		return inner, true
	}
	return e, false
}

// binomialRatioFromRats is binomialRatioOf for rational A, B: T = (B/A) x^n.
func binomialRatioFromRats(b, a *big.Rat, variable string, n *big.Rat) binomialRatio {
	return binomialRatioFromRatsPower(b, a, rationalPowerExpr(ast.NewVariable(variable), n))
}

// binomialRatioFromRatsPower is binomialRatioFromRats with the power of x already built.
func binomialRatioFromRatsPower(b, a *big.Rat, xn ast.Expr) binomialRatio {
	r := new(big.Rat).Quo(b, a)
	t := binomialRatio{neg: r.Sign() < 0, xn: xn}
	if abs := new(big.Rat).Abs(r); abs.Cmp(big.NewRat(1, 1)) != 0 {
		t.coef = ast.NewNumberLiteral(abs)
	}
	return t
}

// binomialIntegerPowerParts returns A^k as (rational multiplier, numerator factors, denominator factors).
func binomialIntegerPowerParts(a ast.Expr, aRat *big.Rat, k *big.Rat) (*big.Rat, []ast.Expr, []ast.Expr, bool) {
	one := big.NewRat(1, 1)
	if k.Sign() == 0 {
		return one, nil, nil, true
	}
	if !k.IsInt() || !k.Num().IsInt64() {
		return nil, nil, nil, false
	}
	e := k.Num().Int64()
	if e > maxBinomialHypergeometricDegree || e < -maxBinomialHypergeometricDegree {
		return nil, nil, nil, false
	}
	if aRat != nil {
		if aRat.Sign() == 0 {
			return nil, nil, nil, false
		}
		return ratPowIntSigned(aRat, int(e)), nil, nil, true
	}
	abs := e
	if abs < 0 {
		abs = -abs
	}
	pw := ast.Expr(cloneExprAST(a))
	if abs != 1 {
		pw = ast.NewPower(pw, ast.NewNumberLiteral(big.NewRat(abs, 1)))
	}
	if e > 0 {
		return one, []ast.Expr{pw}, nil, true
	}
	return one, nil, []ast.Expr{pw}, true
}

// binomialPrefactorParts returns the constant prefactor P of (A + B x^n)^p = P (1 + T)^p as
// (rational multiplier, numerator factors, denominator factors), by Lemma B:
//   - p an integer: P = A^p, exact;
//   - A a positive rational literal: P = A^p, exact because Im ln A = 0 (K = 0);
//   - otherwise P = A^floor(p) * base^phi / (1 + T)^phi with base the input's own base,
//     phi = p - floor(p) in (0,1).
func binomialPrefactorParts(a ast.Expr, aRat *big.Rat, base ast.Expr, t binomialRatio, p *big.Rat, pSym ast.Expr) (*big.Rat, []ast.Expr, []ast.Expr, bool) {
	one := big.NewRat(1, 1)
	if pSym != nil {
		// Lemma B with phi = p symbolic: (A+Bx^n)^p = [base^p / (1+T)^p] (1+T)^p, the bracket
		// locally constant for every constant p (its logarithmic derivative vanishes termwise).
		return one, []ast.Expr{ast.NewPower(cloneExprAST(base), cloneExprAST(pSym))},
			[]ast.Expr{ast.NewPower(t.onePlus(), cloneExprAST(pSym))}, true
	}
	if p.Sign() == 0 {
		return one, nil, nil, true
	}
	if p.IsInt() {
		return binomialIntegerPowerParts(a, aRat, p)
	}
	if aRat != nil && aRat.Sign() > 0 {
		if aRat.Cmp(one) == 0 {
			return one, nil, nil, true
		}
		return one, []ast.Expr{ast.NewPower(ast.NewNumberLiteral(new(big.Rat).Set(aRat)), ast.NewNumberLiteral(new(big.Rat).Set(p)))}, nil, true
	}
	fl := new(big.Int).Div(p.Num(), p.Denom()) // floor: Denom() > 0 and big.Int.Div is Euclidean
	phi := new(big.Rat).Sub(p, new(big.Rat).SetInt(fl))
	rat, num, den, ok := binomialIntegerPowerParts(a, aRat, new(big.Rat).SetInt(fl))
	if !ok {
		return nil, nil, nil, false
	}
	num = append(num, rationalPowerExpr(cloneExprAST(base), phi))
	den = append(den, rationalPowerExpr(t.onePlus(), phi))
	return rat, num, den, true
}

// assembleBinomialAntiderivative builds
//
//	C * prefactors * x^(m+1)/(m+1) * special
//
// with the rational constants folded into one coefficient, negative-exponent and Lemma B factors
// in the denominator. simplifyOutputAST is deliberately NOT applied: it must not merge
// base^phi/(1+T)^phi into one power or into A^phi, which would undo Lemma B.
func assembleBinomialAntiderivative(in *binomialProductIntegrand, variable string, special ast.Expr) (ast.Expr, bool) {
	one := big.NewRat(1, 1)
	mPlusOne := new(big.Rat).Add(in.m, one)
	var nums, dens []ast.Expr
	var rat *big.Rat
	if in.mSym != nil {
		// Symbolic exponent of x: x^(m+1)/(m+1) with m+1 an exact affine form (binomialSymbolicS
		// has checked that it is not the zero form). The scaled units are not combined with it.
		mp1, ok := in.mPlusOneAffine()
		if !ok || mp1.isZero() || len(in.scaled) > 0 {
			return nil, false
		}
		rat = new(big.Rat).Set(in.cRat)
		for _, c := range in.cAST {
			nums = append(nums, cloneExprAST(c))
		}
		nums = append(nums, ast.NewPower(ast.NewVariable(variable), mp1.expr()))
		dens = append(dens, mp1.expr())
	} else {
		if mPlusOne.Sign() == 0 {
			return nil, false
		}
		rat = new(big.Rat).Quo(in.cRat, mPlusOne)
		for _, c := range in.cAST {
			nums = append(nums, cloneExprAST(c))
		}
		// x^(m+1) = Pi_j [(c_j x)^(r_j) / x^(r_j)] * x^(m+1-sum r_j): the units are kept as written and
		// the remaining power of x is exact (x^a / x^b = x^(a-b) for principal powers of one base).
		xExp := new(big.Rat).Set(mPlusOne)
		for _, sp := range in.scaled {
			xExp.Sub(xExp, sp.r)
			nums = append(nums, cloneExprAST(sp.node))
		}
		if xExp.Sign() != 0 {
			nums = append(nums, rationalPowerExpr(ast.NewVariable(variable), xExp))
		}
	}
	for _, bf := range in.bases {
		r, num, den, ok := binomialPrefactorParts(bf.a, bf.aRat, bf.base, in.ratioOf(bf, variable), bf.p, bf.pSym)
		if !ok {
			return nil, false
		}
		rat.Mul(rat, r)
		nums = append(nums, num...)
		dens = append(dens, den...)
	}
	for _, u := range in.units {
		nums = append(nums, cloneExprAST(u.node))
		dens = append(dens, cloneExprAST(u.num), cloneExprAST(u.den))
	}
	nums, dens = cancelIdenticalFactors(nums, dens)
	nums = append(nums, special)
	neg := rat.Sign() < 0
	absRat := new(big.Rat).Abs(rat)
	if u := new(big.Rat).SetInt(absRat.Num()); u.Cmp(one) != 0 {
		nums = append([]ast.Expr{ast.NewNumberLiteral(u)}, nums...)
	}
	if v := new(big.Rat).SetInt(absRat.Denom()); v.Cmp(one) != 0 {
		dens = append([]ast.Expr{ast.NewNumberLiteral(v)}, dens...)
	}
	var out ast.Expr = buildMulFromFactors(nums)
	if len(dens) > 0 {
		out = ast.NewDiv(out, buildMulFromFactors(dens))
	}
	if neg {
		out = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: out}
	}
	return out, true
}

// cancelIdenticalFactors removes each factor spelled identically in nums and dens (X/X = 1 wherever X
// is defined and nonzero, which it is wherever the product it came from is).
func cancelIdenticalFactors(nums, dens []ast.Expr) ([]ast.Expr, []ast.Expr) {
	used := make([]bool, len(dens))
	var keptNums []ast.Expr
	for _, nf := range nums {
		key := formatExpr(nf)
		matched := false
		for j, df := range dens {
			if !used[j] && formatExpr(df) == key {
				used[j], matched = true, true
				break
			}
		}
		if !matched {
			keptNums = append(keptNums, nf)
		}
	}
	var keptDens []ast.Expr
	for j, df := range dens {
		if !used[j] {
			keptDens = append(keptDens, df)
		}
	}
	return keptNums, keptDens
}

// appellF1BinomialProductCandidate is the F1 builder with its certificate: it returns the answer
// only when the branch-aware complex-AD helper certifies it (Valid and not Skipped).
func appellF1BinomialProductCandidate(expr ast.Expr, variable string) (string, *VerificationResult, bool) {
	in, ok := matchBinomialProductIntegrand(expr, variable)
	if !ok {
		return "", nil, false
	}
	return appellF1CandidateFromIntegrand(in, expr, variable)
}

// appellF1CandidateFromIntegrand builds the two-base AppellF1 antiderivative of a matched product
// (Lemmas A and B) and certifies it against expr, the integrand as the user wrote it. expr may be a
// different spelling of the product in.bases describes (the hyperbolic-of-log rewrite,
// appellF1HyperbolicLogPowerCandidate, which equals tanh(theta)^p as values); the certificate is
// always taken against expr itself.
func appellF1CandidateFromIntegrand(in *binomialProductIntegrand, expr ast.Expr, variable string) (string, *VerificationResult, bool) {
	if in == nil || len(in.bases) != 2 || !binomialFreeConstantsNondegenerate(in, variable) {
		return "", nil, false
	}
	// s and s+1 as expressions: rational literals for a rational exponent of x (unchanged), exact
	// affine forms in the parameters for a symbolic one (x^(-2-2*p), x^(q-1)), and quotients by the
	// symbolic exponent n of x^n (binomialSymbolicNS).
	var sExpr, sPlusOneExpr ast.Expr
	var ok bool
	switch {
	case in.nSym != nil:
		if sExpr, sPlusOneExpr, ok = binomialSymbolicNS(in); !ok {
			return "", nil, false
		}
	case in.mSym != nil:
		if sExpr, sPlusOneExpr, ok = binomialSymbolicS(in); !ok {
			return "", nil, false
		}
	default:
		s, okS := binomialS(in)
		if !okS {
			return "", nil, false
		}
		sExpr = ast.NewNumberLiteral(new(big.Rat).Set(s))
		sPlusOneExpr = ast.NewNumberLiteral(new(big.Rat).Add(s, big.NewRat(1, 1)))
	}
	f1, f2 := in.bases[0], in.bases[1]
	special := ast.NewCall(
		"AppellF1",
		sExpr,
		negatedExponentExpr(f1),
		negatedExponentExpr(f2),
		sPlusOneExpr,
		in.ratioOf(f1, variable).argument(),
		in.ratioOf(f2, variable).argument(),
	)
	out, ok := assembleBinomialAntiderivative(in, variable, special)
	if !ok {
		return "", nil, false
	}
	answer := formatExpr(out)
	ver := verifyHypergeometricAnswerByComplexAD(formatExpr(expr), answer, variable)
	if !ver.Certifies() {
		return "", ver, false
	}
	return answer, ver, true
}

// buildAppellF1BinomialProductAntiderivative returns the AppellF1 antiderivative of
// C x^m (A1+B1 x^n)^p (A2+B2 x^n)^q (Lemma A, Lemma B), or false.
func buildAppellF1BinomialProductAntiderivative(expr ast.Expr, variable string) (string, bool) {
	answer, _, ok := appellF1BinomialProductCandidate(expr, variable)
	return answer, ok
}

// symbolicBinomial2F1Candidate is the one-base counterpart: Hypergeometric2F1(s, -p, s+1, -B x^n/A)
// with the Lemma B prefactor. It extends integrateChebyshevByHypergeometric to symbolic A, B. It
// applies Chebyshev's theorem, which holds for any nonzero A and B: the integral is non-elementary
// exactly when none of p, s, s+p is an integer, so it declines otherwise. It also declines fully
// rational A, B (that is the numeric route's, whose outputs are pinned) and the IncompleteBeta case.
func symbolicBinomial2F1Candidate(expr ast.Expr, variable string) (string, *VerificationResult, bool) {
	in, ok := matchBinomialProductIntegrand(expr, variable)
	if !ok || len(in.bases) != 1 || !binomialFreeConstantsNondegenerate(in, variable) {
		return "", nil, false
	}
	// A symbolic exponent of x is declined on purpose: Chebyshev's criterion (elementary iff one of
	// p, s, s+p is an integer) cannot be applied to a symbolic s, and the elementary members of the
	// family (the parameter values making s or s+p an integer) must stay with the elementary routes.
	// The two-binomial F1 builder has no such criterion and no elementary rival to preempt (see
	// appellF1FallbackOutcome), so it alone accepts a symbolic exponent of x.
	if in.mSym != nil {
		return "", nil, false
	}
	f := in.bases[0]
	if f.aRat != nil && f.bRat != nil {
		return "", nil, false
	}
	one := big.NewRat(1, 1)
	if in.n == 1 && f.aRat != nil && f.bRat != nil && f.aRat.Cmp(one) == 0 && f.bRat.Cmp(big.NewRat(-1, 1)) == 0 {
		return "", nil, false
	}
	s, ok := binomialS(in)
	if !ok || s.IsInt() {
		return "", nil, false
	}
	// Chebyshev: elementary iff one of p, s, s+p is an integer. A symbolic p is never an integer,
	// and neither is s+p, so only the integer-s case (declined above) is elementary for it.
	if f.pSym == nil && (f.p.IsInt() || new(big.Rat).Add(s, f.p).IsInt()) {
		return "", nil, false
	}
	lit := func(r *big.Rat) ast.Expr { return ast.NewNumberLiteral(new(big.Rat).Set(r)) }
	args := []ast.Expr{lit(s), negatedExponentExpr(f)}
	if ast.FormatS(args[0]) > ast.FormatS(args[1]) {
		args[0], args[1] = args[1], args[0] // 2F1 is symmetric in its first two parameters; canonical order
	}
	args = append(args, lit(new(big.Rat).Add(s, one)), binomialRatioOf(f, variable, in.n).argument())
	out, ok := assembleBinomialAntiderivative(in, variable, ast.NewCall("Hypergeometric2F1", args...))
	if !ok {
		return "", nil, false
	}
	answer := formatExpr(out)
	ver := verifyHypergeometricAnswerByComplexAD(formatExpr(expr), answer, variable)
	if !ver.Certifies() {
		return "", ver, false
	}
	return answer, ver, true
}

// buildSymbolicBinomialHypergeometric2F1 returns the symbolic-coefficient 2F1 antiderivative of
// C x^m (A+B x^n)^p, or false.
func buildSymbolicBinomialHypergeometric2F1(expr ast.Expr, variable string) (string, bool) {
	answer, _, ok := symbolicBinomial2F1Candidate(expr, variable)
	return answer, ok
}

// outcomeHasNoAntiderivative reports whether the pipeline produced no formula at all: no outcome,
// empty text, or a non-elementary / undecided sentinel. A formula whose Status is not Success is
// still an answer: an elementary result whose algebraic verification was skipped is reported with
// Status "unsupported" and must never be replaced by a special-function one.
func outcomeHasNoAntiderivative(outcome *IntegrationOutcome) bool {
	if outcome == nil {
		return true
	}
	s := strings.TrimSpace(outcome.Formatted)
	return s == "" || isNonElementaryOutputString(s)
}

// appellF1FallbackOutcome is the post-failure AppellF1 route of IntegrateExpr. failed is the
// outcome (if any) the earlier routes returned; its status is kept in the certificate reason.
//
// It is a FALLBACK on purpose. Unlike the single-binomial case there is no Chebyshev-type
// criterion for two binomials, and elementary members of the family exist and are found by the
// earlier routes, e.g. int 1/((a+b*x^3)^(1/3)*(c+d*x^3)) dx and int x*(a+b*x^3)^(1/3)/(c+d*x^3) dx
// (the substitution t = x/(a+b*x^n)^(1/n) rationalizes whenever (m+1)/n+p+q is an integer). A
// special-function answer must never preempt them, so this runs only once they have all failed.
//
// Candidates, in order: the two-binomial product (appellF1BinomialProductCandidate), the exact
// splits into such products (appellF1QuadraticSplitCandidate, appellF1LinearParitySplitCandidate),
// and C*(d+e*x)^m*(a+b*x+c*x^2)^p by the shift u = d+e*x, the root split of the quadratic and, for a
// nonpositive integer m, the inversion v = 1/u (appellF1LinearQuadraticCandidate,
// integrate_appell_linear_quadratic.go), and C*(a+b*x)^m*(c+d*x)^n*(e+f*x)^p by the shift u = a+b*x
// (appellF1ThreeLinearCandidate, integrate_appell_three_linear.go), and C*x^m*P(x)*(a+b*L^n+c*L^(2n))^p,
// L = x or d+e*x, by the root split of the trinomial in L^n (appellF1TrinomialCandidate,
// integrate_appell_trinomial.go). Each one ships only on its complex-AD certificate.
func appellF1FallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	return appellF1FallbackOutcomeFor(expr, variable, failed, opts, user, false)
}

// appellF1IntegerFactorFallbackOutcome is the integer-factor reduction alone
// (integrate_appell_integer_factor_reduction.go, Ferratica-fywtx), run as the LAST of the last-resort
// routes of integrateExprPipeline: its family overlaps the routes between appellF1FallbackOutcome and the end of
// the chain (the linear-radical elliptic route answers x^2/(sqrt(1-x)*sqrt(2-x)*sqrt(3-x)) in Legendre functions),
// and it must answer only what none of them does.
func appellF1IntegerFactorFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	return appellF1FallbackOutcomeFor(expr, variable, failed, opts, user, true)
}

// appellF1FallbackOutcomeFor runs the candidates of appellF1FallbackOutcome (integerFactorsOnly false) or the
// integer-factor reduction alone (true); both share the certification and the outcome record below.
func appellF1FallbackOutcomeFor(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer, integerFactorsOnly bool) (*IntegrationOutcome, bool) {
	// Recursive structural sub-integrations feed their result to a caller that treats any string
	// other than "Non-elementary" as an elementary primitive of a transformed integral.
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	var answer string
	var ver *VerificationResult
	ok := false
	if !integerFactorsOnly {
		answer, ver, ok = appellF1BinomialProductCandidate(parsed, variable)
	}
	// C*x^m*tanh(c0+b*log(x))^p and coth: the same product after the exact rewrite through
	// W = exp(2*theta) (integrate_hyperbolic_log_power.go), tried only when the plain product did not
	// match, so no existing answer changes.
	hyperbolicLog := false
	if !ok && !integerFactorsOnly {
		if hAnswer, hVer, hOK := appellF1HyperbolicLogPowerCandidate(parsed, variable); hOK {
			answer, ver, ok, hyperbolicLog = hAnswer, hVer, true, true
		}
	}
	split := false
	linQuadForm := "" // "u-form" or "v-form" when the linear-times-quadratic route answered
	threeLinear := false
	trinomial := false
	binomialPullback := false
	gaussRational := false
	symbolicDegree := false
	conjugateMerge := false
	quadraticPole := false
	integerFactors := false
	if integerFactorsOnly {
		if answer, ok = integerFactorReductionFallback(parsed, variable, failed, opts); !ok || strings.TrimSpace(answer) == "" {
			return nil, false
		}
		integerFactors = true
	} else if !ok || strings.TrimSpace(answer) == "" {
		if answer, ok = appellF1QuadraticSplitCandidate(parsed, variable); !ok || strings.TrimSpace(answer) == "" {
			if answer, ok = appellF1LinearParitySplitCandidate(parsed, variable); !ok || strings.TrimSpace(answer) == "" {
				// C*(d+e*x)^m*(a+b*x+c*x^2)^p (integrate_appell_linear_quadratic.go): the linear
				// shift, the root split of the quadratic over K(sqrt(b^2-4ac)) and, for a
				// nonpositive integer m, the inversion v = 1/(d+e*x).
				if answer, linQuadForm, ok = appellF1LinearQuadraticCandidate(parsed, variable); !ok || strings.TrimSpace(answer) == "" {
					// C*(a+b*x)^m*(c+d*x)^n*(e+f*x)^p (integrate_appell_three_linear.go): the shift
					// u = a+b*x makes it a binomial product with n = 1 (Ferratica-cetwy).
					// C*x^m*P(x)*(a+b*L^n+c*L^(2n))^p, L = x or d+e*x (integrate_appell_trinomial.go):
					// the root split of the trinomial over K(sqrt(b^2-4ac)) (Ferratica-sdga8).
					if answer, ok = appellF1ThreeLinearCandidate(parsed, variable); ok && strings.TrimSpace(answer) != "" {
						threeLinear = true
					} else if answer, ok = appellF1TrinomialCandidate(parsed, variable); ok && strings.TrimSpace(answer) != "" {
						trinomial = true
					} else if answer, ok = appellF1BinomialPullbackCandidate(parsed, variable); ok && strings.TrimSpace(answer) != "" {
						// The binomial product itself when s = (m+1)/n is a nonpositive integer
						// (integrate_appell_binomial_pullback.go): w = x^n makes it a three-linear
						// product in w, expanded around a binomial base (Ferratica-73gfl).
						binomialPullback = true
					} else if answer, ok = binomialSymbolicDegreeCandidate(parsed, variable); ok && strings.TrimSpace(answer) != "" {
						// C*x^m*(A+B*x^n)^p (and two bases) with a SYMBOLIC degree n, which the integer
						// reader above cannot read (integrate_binomial_symbolic_degree.go, RUBI batch 26).
						symbolicDegree = true
					} else if answer, ok = gauss2F1RationalSymbolicPowerCandidate(parsed, variable); ok && strings.TrimSpace(answer) != "" {
						// C*X^m*R(x^n), m symbolic, R a quotient of products of binomials with integer
						// exponents (integrate_gauss_rational_symbolic_power.go): partial fractions in
						// x^n, each piece a Gauss 2F1 (Ferratica-ct78f).
						gaussRational = true
					} else if answer, ok = appellF1ConjugateLinearMergeCandidate(parsed, variable); ok && strings.TrimSpace(answer) != "" {
						// (A1+B1*x)^E*(A2+B2*x)^E with A1*B2+A2*B1 = 0 merged into (A1*A2+B1*B2*x^2)^E
						// (integrate_appell_conjugate_linear.go, Ferratica-0kki6).
						conjugateMerge = true
					} else if answer, ok = appellF1QuadraticPoleSplitCandidate(parsed, variable); ok && strings.TrimSpace(answer) != "" {
						// One pole (A+C*x^2)^k among linear factors, split over its roots +-sqrt(-A/C)
						// (integrate_appell_conjugate_linear.go, Ferratica-0kki6).
						quadraticPole = true
					} else {
						return nil, false
					}
				}
			} else {
				split = true
			}
		} else {
			split = true
		}
	}
	// Re-check against the integrand exactly as the user wrote it.
	if ver = verifyHypergeometricAnswerByComplexAD(expr, answer, variable); !ver.Certifies() {
		return nil, false
	}
	reason := "Special-function antiderivative (NOT a proof that no elementary antiderivative exists): " +
		"Lemma A -- NIST Handbook of Mathematical Functions (2010) eq 16.13.1 (p.413) differentiated termwise, with " +
		"(al)_N/(al+1)_N = al/(al+N) and the binomial series, gives d/dx[x^(m+1)/(m+1) AppellF1(s; -p, -q; s+1; -(B1/A1)x^n, -(B2/A2)x^n)] = x^m (1+(B1/A1)x^n)^p (1+(B2/A2)x^n)^q; " +
		"Lemma B -- the prefactor (A+Bx^n)^phi/(1+(B/A)x^n)^phi of principal powers has zero derivative, hence is locally constant (Corless-Jeffrey, The Unwinding Number, Thm 1 p.30); " +
		"the result is certified by branch-aware complex-AD differentiation at two parameter sets."
	if linQuadForm != "" {
		reason = "Special-function antiderivative (NOT a proof that no elementary antiderivative exists) of C*(d+e*x)^m*(a+b*x+c*x^2)^p, " +
			"by the exact shift u = d+e*x (dx = du/e) and the root split a+b*x+c*x^2 = (c/e^2)(u-A1)(u-A2) over K(sqrt(b^2-4*a*c)), " +
			"2*c*A_i = 2*c*d - e*b +- e*sqrt(b^2-4*a*c). " +
			"Lemma A -- NIST Handbook of Mathematical Functions (2010) eq 16.13.1 (p.413) differentiated termwise, with " +
			"(s)_N/(s+1)_N = s/(s+N) and the binomial series, gives d/dt[t^s/s AppellF1(s; -p, -p; s+1; t/A1, t/A2)] = t^(s-1) (1-t/A1)^p (1-t/A2)^p, formal in s and p " +
			"(s must not be a nonpositive integer; a symbolic exponent is generic). " +
			"Lemma B -- the ratio of Q = a+b*x+c*x^2 to powers of the principal factors has zero logarithmic derivative, hence is locally constant " +
			"(Corless-Jeffrey, The Unwinding Number, Thm 1 p.30), and is kept as written. "
		if linQuadForm == "u-form" {
			reason += "U-form: t = u, s = m+1, answer C/(e*s) * Q^p * u^s * AppellF1(s; -p, -p; s+1; u/A1, u/A2) / ((1-u/A1)^p (1-u/A2)^p). "
		} else {
			reason += "V-form (m+1 is a nonpositive integer, so Lemma A has a pole there): the inversion v = 1/u, du = -dv/v^2, " +
				"with Q^p/(u^(2p) (1-A1/u)^p (1-A2/u)^p) locally constant, gives t = v, s = -m-2p-1 and the answer " +
				"-C/(e*s) * Q^p * u^(m+1) * AppellF1(s; -p, -p; s+1; A1/u, A2/u) / ((1-A1/u)^p (1-A2/u)^p). "
		}
		reason += "The result is certified by branch-aware complex-AD differentiation at two parameter sets."
	}
	if threeLinear {
		reason = "Special-function antiderivative (NOT a proof that no elementary antiderivative exists) of C*(a+b*x)^m*(c+d*x)^n*(e+f*x)^p, " +
			"by the exact shift u = a+b*x (dx = du/b), with c+d*x = ((b*c-a*d)/b)*(1-u/A1), A1 = -(b*c-a*d)/d, and likewise e+f*x. " +
			"Lemma A -- NIST Handbook of Mathematical Functions (2010) eq 16.13.1 (p.413) differentiated termwise, with " +
			"(s)_N/(s+1)_N = s/(s+N) and the binomial series, gives d/dt[t^s/s AppellF1(s; -n, -p; s+1; t/A1, t/A2)] = t^(s-1) (1-t/A1)^n (1-t/A2)^p, formal in s, n, p " +
			"(s = m+1 must not be a nonpositive integer). " +
			"Lemma B -- (c+d*x)^n/(b*(c+d*x)/(b*c-a*d))^n has zero logarithmic derivative, hence is locally constant " +
			"(Corless-Jeffrey, The Unwinding Number, Thm 1 p.30), and is kept as written (the constant ((b*c-a*d)/b)^n for an integer n). " +
			"Answer C/(b*s) * u^s * R1 * R2 * AppellF1(s; -n, -p; s+1; -d*u/(b*c-a*d), -f*u/(b*e-a*f)). " +
			"The result is certified by branch-aware complex-AD differentiation at two parameter sets."
	}
	if integerFactors {
		reason = "Special-function antiderivative (NOT a proof that no elementary antiderivative exists) of a product of powers whose surplus factors have integer exponents, " +
			"reduced by exact identities of rational functions to a sum of products with at most three singular points in W = x^n: " +
			"the split 4*c2*(c0+c1*W+c2*W^2) = (c1-s+2*c2*W)*(c1+s+2*c2*W), s = sqrt(c1^2-4*c0*c2); the conjugate (A+B*x^k)*sum_(i<r) A^(r-1-i)*(-B*x^k)^i = A^r-(-B)^r*x^(r*k); " +
			"the binomial expansion of a positive integer power in a base u (g+h*x = (g-a*h/b)+(h/b)*u for u = a+b*x); and the partial-fraction step B1*l2-B2*l1 = B1*A2-B2*A1 for l_i = A_i+B_i*W. " +
			"Each term is integrated by Lemma A -- NIST Handbook of Mathematical Functions (2010) eq 16.13.1 (p.413), or DLMF 15.2.1 for one base -- with the locally constant prefactor of Lemma B " +
			"(Corless-Jeffrey, The Unwinding Number, Thm 1 p.30) on the bases as written. The result is certified by branch-aware complex-AD differentiation at two parameter sets."
	}
	if trinomial {
		reason = "Special-function antiderivative (NOT a proof that no elementary antiderivative exists) of C*x^m*P(x)*(a+b*L^n+c*L^(2n))^p, L = x or d+e*x, " +
			"by the exact split a+b*L^n+c*L^(2n) = a*(1-X_+)*(1-X_-), X_(+-) = -2*c*L^n/(b -+ sqrt(b^2-4*a*c)), over K(sqrt(b^2-4*a*c)) " +
			"((b-sqrt(D))*(b+sqrt(D)) = 4*a*c), and, for L = d+e*x, the exact shift u = d+e*x (dx = du/e) re-expanding P in u. " +
			"Lemma A -- NIST Handbook of Mathematical Functions (2010) eq 16.13.1 (p.413) differentiated termwise, with " +
			"(s)_N/(s+1)_N = s/(s+N) and the binomial series, gives d/du[u^(nu+1)/(nu+1) AppellF1(s; -p, -p; s+1; alpha*u^n, beta*u^n)] = u^nu (1-alpha*u^n)^p (1-beta*u^n)^p, " +
			"s = (nu+1)/n not a nonpositive integer. " +
			"Lemma B -- T^p/((1-X_+)^p (1-X_-)^p) has zero logarithmic derivative, hence is locally constant " +
			"(Corless-Jeffrey, The Unwinding Number, Thm 1 p.30), kept as written (a^k T^phi/((1-X_+)^phi (1-X_-)^phi) for p = k+phi, k = trunc(p)). " +
			"A monomial piece with s an integer is pulled back exactly by w = L^n to int w^(s-1) (a+b*w+c*w^2)^p dw, integrated by the full pipeline. " +
			"The result is certified by branch-aware complex-AD differentiation at two parameter sets."
	}
	if binomialPullback {
		reason = "Special-function antiderivative (NOT a proof that no elementary antiderivative exists) of C*x^m*(A1+B1*x^n)^p*(A2+B2*x^n)^q " +
			"with s = (m+1)/n a nonpositive integer, where the expansion around x^n = 0 does not exist (ga = s+1 is excluded in NIST eq 16.13.1, and s = 0 divides by zero). " +
			"By the exact pullback w = x^n (n and m = n*s-1 integers, x^m = (x^n)^(s-1)*x^(n-1), dw = n*x^(n-1) dx) the integrand is " +
			"(C/n)*w^(s-1)*(A1+B1*w)^p*(A2+B2*w)^q dw, three distinct linear bases in w, expanded around u = A1+B1*w (or A2+B2*w), whose exponent is not a rational integer. " +
			"Lemma A -- NIST Handbook of Mathematical Functions (2010) eq 16.13.1 (p.413) differentiated termwise, with " +
			"(s)_N/(s+1)_N = s/(s+N) and the binomial series, gives d/dt[t^S/S AppellF1(S; -q, 1-s; S+1; t/T1, t/T2)] = t^(S-1) (1-t/T1)^q (1-t/T2)^(s-1), S = p+1 " +
			"not a nonpositive integer. " +
			"Lemma B -- the ratio of the other binomial base's power to the power of its normalized form has zero logarithmic derivative, hence is locally constant " +
			"(Corless-Jeffrey, The Unwinding Number, Thm 1 p.30), and is kept as written; for the integer power of w it is an exact constant. " +
			"The result is certified by branch-aware complex-AD differentiation at two parameter sets."
	}
	if gaussRational {
		reason = gaussRationalSymbolicPowerReason
	}
	if symbolicDegree {
		reason = binomialSymbolicDegreeReason
	}
	if conjugateMerge {
		reason += " The two linear factors (A1+B1*x)^E*(A2+B2*x)^E with A1*B2+A2*B1 = 0 were first merged into Q^E, Q = A1*A2+B1*B2*x^2: " +
			"their ratio to Q^E has zero logarithmic derivative, hence is locally constant (Corless-Jeffrey, The Unwinding Number, Thm 1 p.30), and is kept as written."
	}
	if quadraticPole {
		reason += " The integrand was first split exactly into such products: A+C*x^2 = A*(1-w*x)*(1+w*x) with w = sqrt(C)/sqrt(-A) (w^2 = -C/A), and " +
			"1/((1-w*x)*(1+w*x)) = (1/(1-w*x) + 1/(1+w*x))/2 applied repeatedly to 1/(A+C*x^2)^k (pieces with n = 1)."
	}
	if split {
		reason += " The integrand was first split exactly into two such products: a denominator factor k*(1+x^2) by " +
			"1/(k*(1+x^2)) = (1/(2k))*(1/(1+i*x) + 1/(1-i*x)) (pieces with n = 1), or a linear denominator factor A+B*x by " +
			"1/(A+B*x) = (A-B*x)/(A^2-B^2*x^2) (pieces even and odd in x, with n = 2)."
	}
	if hyperbolicLog {
		reason += " The integrand C*x^m*T(c0+b*log(x))^p, T = tanh or coth, was first rewritten exactly through " +
			"W = exp(2*(c0+b*log(x))) = exp(2*c0)*x^(2*b) (an identity of values): tanh = (W-1)/(W+1), coth = (-1-W)/(1-W), and " +
			"tanh^p = (W-1)^p*(W+1)^(-p), coth^p = (-1-W)^p*(1-W)^(-p) with the unwinding unit exp(2*pi*i*p*K) equal to 1 because the two bases " +
			"have the same imaginary part and the first is the smaller, so that K = 0 (Corless-Jeffrey, The Unwinding Number, Thm 1 p.30). Lemma A is formal in the exponent n = 2*b (d/dx x^(m+1+nN) = " +
			"(m+1+nN) x^(m+nN) for every constant n), with s = (m+1)/n assumed not a nonpositive integer for generic parameters."
	}
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
		if failed.Certificate != nil && strings.TrimSpace(failed.Certificate.Reason) != "" {
			reason += " Their reason: " + strings.TrimSpace(failed.Certificate.Reason)
		}
	}
	var structured *StructuredTracer
	if opts != nil && opts.CollectTrace {
		structured = NewStructuredTracer(variable)
	}
	assumptions := []IntegrationAssumption{{Kind: "base_field", Text: "K₀ = ℚ(" + variable + ") with D(" + variable + ") = 1"}}
	if params := extractSymbolicParams(parsed, variable); len(params) > 0 {
		assumptions = append(assumptions, IntegrationAssumption{Kind: "parameters", Text: "D(" + strings.Join(params, ", ") + ") = 0"})
	}
	tracePushBoth(structured, user, "Post-Failure Special Function")
	methodText, methodName := "Detected C*x^m*(A1+B1*x^n)^p*(A2+B2*x^n)^q with no elementary route and emitted its Appell F1 antiderivative.", "appell-f1-binomial-product"
	if hyperbolicLog {
		methodText = "Detected C*x^m*T(c0+b*log(x))^p, T = tanh or coth, with no elementary route; rewrote it through W = exp(2*theta) = exp(2*c0)*x^(2*b) as a product of powers of W-1 and W+1 (tanh) or -1-W and 1-W (coth), the unwinding unit being 1, and emitted its Appell F1 antiderivative."
		methodName = "appell-f1-hyperbolic-log-power"
	}
	if linQuadForm != "" {
		methodText = "Detected C*(d+e*x)^m*(a+b*x+c*x^2)^p with no elementary route; shifted u = d+e*x, split the quadratic over its roots and emitted its Appell F1 antiderivative (" + linQuadForm + ")."
		methodName = "appell-f1-linear-quadratic"
	}
	if threeLinear {
		methodText = "Detected C*(a+b*x)^m*(c+d*x)^n*(e+f*x)^p with no elementary route; shifted u = a+b*x and emitted its Appell F1 antiderivative."
		methodName = "appell-f1-three-linear"
	}
	if trinomial {
		methodText = "Detected C*x^m*P(x)*(a+b*L^n+c*L^(2n))^p with no elementary route; split the trinomial over its roots in L^n and emitted its Appell F1 antiderivative."
		methodName = "appell-f1-trinomial"
	}
	if binomialPullback {
		methodText = "Detected C*x^m*(A1+B1*x^n)^p*(A2+B2*x^n)^q with (m+1)/n a nonpositive integer and no elementary route; pulled back by w = x^n, expanded around a binomial base and emitted its Appell F1 antiderivative."
		methodName = "appell-f1-binomial-pullback"
	}
	if gaussRational {
		methodText = "Detected C*X^m*R(x^n) with a symbolic exponent m and R a quotient of products of binomials A+B*x^n with integer exponents, and no elementary route; split R by partial fractions in x^n and emitted the Gauss 2F1 antiderivative of each piece."
		methodName = "gauss-2f1-symbolic-power-rational"
	}
	if symbolicDegree {
		methodText = "Detected C*x^m*(A+B*x^n)^p with a symbolic degree n and no elementary route; emitted its Gauss 2F1 (two bases: Appell F1) antiderivative."
		methodName = "binomial-symbolic-degree"
	}
	if integerFactors {
		methodText = "Detected a product of powers with surplus integer-exponent factors and no elementary route; reduced it by exact rational identities to a sum of Appell F1 / Gauss 2F1 products."
		methodName = "appell-f1-integer-factor-reduction"
	}
	traceAddStepBoth(structured, user, "Method", methodText, "")
	traceAddStepBoth(structured, user, "Candidate", "Accepted after all elementary routes declined; certified by branch-aware complex AD.", answer)
	appendServiceVerificationTrace(structured, ver)
	if user != nil {
		appendServiceVerificationTrace(user, ver)
	}
	tracePopBoth(structured, user)
	outcome := &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		Status:         IntegrationStatusSuccess,
		Semantics:      IntegrationSemanticCertifiedSpecialFunction,
		Formatted:      answer,
		UsedHeuristics: true,
		Certificate: &IntegrationCertificate{
			Engine:       "service-postcore-special-function",
			Method:       methodName,
			Verified:     ver.Certifies(),
			Verification: ver,
			Reason:       reason,
		},
		Trace:       structuredTraceEntries(structured),
		Assumptions: assumptions,
	}
	outcome.Certificate.TraceEntries = len(outcome.Trace)
	return outcome, true
}

// appellF1QuadraticSplitCandidate handles C*x^m*(A+B*x)^p / (k*(1+x^2)) and its relatives, whose
// denominator factor k*(1+x^2) (k free of x) is not a binomial of the same degree as the others, by
// the exact partial fractions over Q(i)
//
//	1/(k*(1+x^2)) = (1/(2k)) * (1/(1+i*x) + 1/(1-i*x))
//
// (1/(1+i*x) + 1/(1-i*x) = 2/(1+x^2)). Each piece must be a product the binomial Appell F1 candidate
// recognizes (appellF1BinomialProductCandidate); the answer is the sum of the two antiderivatives, and
// the caller certifies the sum against the original integrand by complex AD. RUBI 4.3.2.1 writes its
// answers to tan(x)^(k/3)/sqrt(a+b*tan(x)) this way, with AppellF1(...,-i*tan(x),...) terms
// (Ferratica-klwpd). ok=false is "not handled".
func appellF1QuadraticSplitCandidate(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	nums, dens, sign := collectMulFactors(cloneExprAST(expr))
	params := collectFreeParams(expr, variable)
	x := NewRationalFunc(NewPolyVar(variable), polyOne)
	onePlusX2 := rationalOne.Add(x.Mul(x))
	idx := -1
	var k *RationalFunc
	for j, f := range dens {
		if !containsVariable(f, variable) {
			continue
		}
		builder := NewFieldBuilderWithParams(variable, params)
		rf, err := builder.BuildNormalized(cloneExprAST(f))
		if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) > 0 {
			continue
		}
		q := rf.Div(onePlusX2).Simplify()
		if q == nil || q.IsZero() || polyHasVariable(q.Num, variable) || polyHasVariable(q.Den, variable) {
			continue
		}
		if idx >= 0 {
			return "", false // two such factors: not this shape
		}
		idx, k = j, q
	}
	if idx < 0 || k == nil {
		return "", false
	}
	kExpr, err := parseStandaloneExpr(k.String())
	if err != nil || kExpr == nil {
		return "", false
	}
	var total ast.Expr
	for _, s := range []int64{1, -1} {
		// 1 + i*x or 1 - i*x, parsed so that i is the parser's own imaginary unit (a complex literal,
		// which the binomial reader and the complex evaluator understand; a bare symbol i is not).
		linText := "1+i*" + variable
		if s < 0 {
			linText = "1-i*" + variable
		}
		lin, lerr := parseStandaloneExpr(linText)
		if lerr != nil || lin == nil {
			return "", false
		}
		// A radical factor whose base is a constant multiple of this piece's 1 +- i*x (e.g.
		// sqrt(a+i*a*x) against 1+i*x) is written c^p * (1 +- i*x)^p, so that the binomial reader
		// merges it with the piece's own (1 +- i*x)^(-1) as one base. The answer of the piece is then
		// multiplied by kappa = B^p / (c^p * (1 +- i*x)^p) (by 1/kappa for a denominator factor), with
		// kappa^q = 1 for p = r/q: algebraic over the constants, hence locally constant (Bronstein,
		// Symbolic Integration I, Lemma 3.3.2). The caller certifies the sum against the integrand.
		var kappas []ast.Expr
		mergeProportional := func(f ast.Expr, inDen bool) ast.Expr {
			base, pw, ok := splitRadicalFactor(f)
			if !ok || !containsVariable(base, variable) {
				return cloneExprAST(f)
			}
			c, ok := constantRatioOverImaginaryUnit(base, lin, variable, params)
			if !ok {
				return cloneExprAST(f)
			}
			unit := ast.NewMul(ast.NewPower(cloneExprAST(c), ast.NewNumberLiteral(new(big.Rat).Set(pw))),
				ast.NewPower(cloneExprAST(lin), ast.NewNumberLiteral(new(big.Rat).Set(pw))))
			kappa := ast.Expr(ast.NewDiv(cloneExprAST(f), cloneExprAST(unit)))
			if inDen {
				kappa = ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), kappa)
			}
			kappas = append(kappas, kappa)
			return unit
		}
		var pieceDens []ast.Expr
		for j, f := range dens {
			if j != idx {
				pieceDens = append(pieceDens, mergeProportional(f, true))
			}
		}
		// The constant 2k, folded when k is a number.
		if c, isNum := extractNumericConstant(kExpr); isNum {
			pieceDens = append(pieceDens, ast.NewNumberLiteral(new(big.Rat).Mul(big.NewRat(2, 1), c)))
		} else {
			pieceDens = append(pieceDens, ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), cloneExprAST(kExpr)))
		}
		pieceDens = append(pieceDens, lin)
		pieceNums := make([]ast.Expr, 0, len(nums)+1)
		for _, f := range nums {
			pieceNums = append(pieceNums, mergeProportional(f, false))
		}
		if sign < 0 {
			pieceNums = append(pieceNums, ast.NewNumberLiteral(big.NewRat(-1, 1)))
		}
		piece := crsrAssembleQuotient(pieceNums, pieceDens)
		ans, _, ok := appellF1BinomialProductCandidate(piece, variable)
		if !ok || strings.TrimSpace(ans) == "" {
			// After a merge the piece can have a single binomial base (x^(1/3)*(1+i*x)^(-1/2)): the
			// one-base Gauss 2F1 counterpart.
			if ans, _, ok = symbolicBinomial2F1Candidate(piece, variable); !ok || strings.TrimSpace(ans) == "" {
				return "", false
			}
		}
		ansExpr, perr := parseStandaloneExpr(ans)
		if perr != nil || ansExpr == nil {
			return "", false
		}
		for _, kappa := range kappas {
			ansExpr = ast.NewMul(kappa, ansExpr)
		}
		if total == nil {
			total = ansExpr
		} else {
			total = ast.NewAdd(total, ansExpr)
		}
	}
	if total == nil {
		return "", false
	}
	return strings.TrimSpace(formatExpr(total)), true
}

// splitRadicalFactor reads a factor B^p (p a non-integer rational literal), sqrt(B) or cbrt(B).
func splitRadicalFactor(f ast.Expr) (ast.Expr, *big.Rat, bool) {
	switch n := f.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 {
			switch strings.ToLower(n.Callee.Name) {
			case "sqrt":
				return n.Args[0], big.NewRat(1, 2), true
			case "cbrt":
				return n.Args[0], big.NewRat(1, 3), true
			}
		}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if r, ok := extractSimpleRationalLiteral(n.Right); ok && r != nil && !r.IsInt() {
				return n.Left, r, true
			}
		}
	}
	return nil, nil, false
}

// constantRatioOverImaginaryUnit returns c with base = c * lin as functions (c free of the variable),
// building both with the FieldBuilder (i the algebraic constant with minimal polynomial i^2+1) and
// reducing the ratio modulo i^2+1. ok=false when the ratio depends on the variable or cannot be built,
// or when the printed c would mention a symbol the base does not have (the builder renames e and pi).
func constantRatioOverImaginaryUnit(base, lin ast.Expr, variable string, params []string) (ast.Expr, bool) {
	builder := NewFieldBuilderWithParams(variable, params)
	bRF, err1 := builder.BuildNormalized(cloneExprAST(base))
	lRF, err2 := builder.BuildNormalized(cloneExprAST(lin))
	if err1 != nil || err2 != nil || bRF == nil || lRF == nil || lRF.IsZero() || builder.Field == nil ||
		len(builder.Field.Extensions) > 0 {
		return nil, false
	}
	ratio := bRF.Div(lRF)
	if reduced, err := ReduceRationalFuncModuloField(ratio, builder.Field); err == nil && reduced != nil {
		ratio = reduced
	}
	ratio = ratio.Simplify()
	if ratio == nil || ratio.IsZero() || polyHasVariable(ratio.Num, variable) || polyHasVariable(ratio.Den, variable) {
		return nil, false
	}
	c, err := parseStandaloneExpr(ratio.String())
	if err != nil || c == nil {
		return nil, false
	}
	allowed := map[string]bool{"i": true}
	for _, n := range collectFreeParams(base, variable) {
		allowed[n] = true
	}
	for _, n := range collectFreeParams(c, variable) {
		if !allowed[n] {
			return nil, false
		}
	}
	return c, true
}

// appellF1LinearParitySplitCandidate handles C*x^m*(A2+B2*x^2)^q / (A+B*x)^n (one power of a linear
// denominator factor among factors in x^2, 1 <= n <= 4) by the exact identity
//
//	1/(A+B*x)^n = (A-B*x)^n/(A^2-B^2*x^2)^n = sum_k binomial(n,k) A^(n-k) (-B)^k x^k / (A^2-B^2*x^2)^n,
//
// which splits the integrand into n+1 products C*binomial(n,k)*A^(n-k)*(-B)^k*x^(m+k)*(A2+B2*x^2)^q/
// (A^2-B^2*x^2)^n, binomial products with n = 2. Each piece must be recognized by
// appellF1BinomialProductCandidate; the caller certifies the summed answer against the original
// integrand by complex AD. RUBI 4.3.1.2 rows (d*sec(e+f*x))^(k/3)/(a+b*tan(e+f*x))^n reach it through
// the tangent chart image (1+u^2)^(-5/6)/(a+b*u)^n and answer with AppellF1(1/2,1,5/6,3/2,
// b^2*tan^2/a^2,-tan^2) terms (Ferratica-klwpd). ok=false is "not handled".
func appellF1LinearParitySplitCandidate(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	nums, dens, sign := collectMulFactors(cloneExprAST(expr))
	params := collectFreeParams(expr, variable)
	x := NewRationalFunc(NewPolyVar(variable), polyOne)
	idx, power := -1, int64(0)
	var aRF, bRF *RationalFunc
	for j, f := range dens {
		if !containsVariable(f, variable) {
			continue
		}
		base, n := f, int64(1)
		if bin, ok := f.(*ast.BinaryExpr); ok && bin.Op == ast.BinaryPow {
			if r, ok := extractSimpleRationalLiteral(bin.Right); ok && r.IsInt() && r.Num().IsInt64() && r.Sign() > 0 {
				base, n = bin.Left, r.Num().Int64()
			}
		}
		builder := NewFieldBuilderWithParams(variable, params)
		rf, err := builder.BuildNormalized(cloneExprAST(base))
		if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) > 0 ||
			polyHasVariable(rf.Den, variable) {
			// A linear factor is a polynomial in x; a rational factor (the image of a hyperbolic
			// carrier) may have a pole at x = 0 or x = 1, where the substitution below divides by zero.
			continue
		}
		a0 := substituteVarInRationalFunc(rf, variable, rationalZero)
		a1 := substituteVarInRationalFunc(rf, variable, rationalOne)
		if a0 == nil || a1 == nil {
			continue
		}
		bb := a1.Sub(a0).Simplify()
		if bb == nil || bb.IsZero() || !rf.Sub(a0.Add(bb.Mul(x))).Simplify().IsZero() {
			continue // not linear in x
		}
		if idx >= 0 {
			return "", false // two linear factors: not this shape
		}
		idx, power, aRF, bRF = j, n, a0.Simplify(), bb
	}
	if idx < 0 || power < 1 || power > 4 {
		return "", false
	}
	aExpr, errA := parseStandaloneExpr(aRF.String())
	bExpr, errB := parseStandaloneExpr(bRF.String())
	if errA != nil || errB != nil || aExpr == nil || bExpr == nil {
		return "", false
	}
	xSq := ast.NewPower(ast.NewVariable(variable), ast.NewNumberLiteral(big.NewRat(2, 1)))
	// (A^2 - B^2*x^2)^n
	quad := ast.NewPower(ast.NewSub(ast.NewPower(cloneExprAST(aExpr), ast.NewNumberLiteral(big.NewRat(2, 1))),
		ast.NewMul(ast.NewPower(cloneExprAST(bExpr), ast.NewNumberLiteral(big.NewRat(2, 1))), xSq)),
		ast.NewNumberLiteral(big.NewRat(power, 1)))
	var total ast.Expr
	binom := big.NewInt(1) // binomial(power, k)
	for k := int64(0); k <= power; k++ {
		if k > 0 {
			binom.Mul(binom, big.NewInt(power-k+1))
			binom.Quo(binom, big.NewInt(k))
		}
		coef := new(big.Rat).SetInt(binom)
		if k%2 == 1 {
			coef.Neg(coef)
		}
		if sign < 0 {
			coef.Neg(coef)
		}
		pieceNums := make([]ast.Expr, 0, len(nums)+4)
		for _, f := range nums {
			pieceNums = append(pieceNums, cloneExprAST(f))
		}
		pieceNums = append(pieceNums, ast.NewNumberLiteral(coef))
		if power-k > 0 {
			pieceNums = append(pieceNums, ast.NewPower(cloneExprAST(aExpr), ast.NewNumberLiteral(big.NewRat(power-k, 1))))
		}
		if k > 0 {
			pieceNums = append(pieceNums,
				ast.NewPower(cloneExprAST(bExpr), ast.NewNumberLiteral(big.NewRat(k, 1))),
				ast.NewPower(ast.NewVariable(variable), ast.NewNumberLiteral(big.NewRat(k, 1))))
		}
		var pieceDens []ast.Expr
		for j, f := range dens {
			if j != idx {
				pieceDens = append(pieceDens, cloneExprAST(f))
			}
		}
		pieceDens = append(pieceDens, cloneExprAST(quad))
		piece := crsrAssembleQuotient(pieceNums, pieceDens)
		ans, _, ok := appellF1BinomialProductCandidate(piece, variable)
		if !ok || strings.TrimSpace(ans) == "" {
			return "", false
		}
		ansExpr, perr := parseStandaloneExpr(ans)
		if perr != nil || ansExpr == nil {
			return "", false
		}
		if total == nil {
			total = ansExpr
		} else {
			total = ast.NewAdd(total, ansExpr)
		}
	}
	if total == nil {
		return "", false
	}
	return strings.TrimSpace(formatExpr(total)), true
}

// negatedExponentExpr returns -p for the factor's exponent, rational or symbolic.
func negatedExponentExpr(bf *binomialFactor) ast.Expr {
	if bf.pSym != nil {
		if inner, ok := stripLeadingUnaryMinus(bf.pSym); ok {
			return cloneExprAST(inner)
		}
		// -(sym +- r) = (-sym) -+ r for the merged exponents of addBinomialFactor.
		if sum, ok := bf.pSym.(*ast.BinaryExpr); ok && (sum.Op == ast.BinaryAdd || sum.Op == ast.BinarySub) {
			if _, isLit := tcLiteral(sum.Right); isLit {
				left := negatedExponentExpr(&binomialFactor{pSym: sum.Left})
				if sum.Op == ast.BinaryAdd {
					return ast.NewSub(left, cloneExprAST(sum.Right))
				}
				return ast.NewAdd(left, cloneExprAST(sum.Right))
			}
		}
		return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(bf.pSym)}
	}
	return ast.NewNumberLiteral(new(big.Rat).Neg(bf.p))
}

// binomialPiece is one binomial factor a + b*x^n of a polynomial cofactor, with its multiplicity.
type binomialPiece struct {
	base, a, b ast.Expr
	aRat, bRat *big.Rat
	n          int64
	mult       int64
}

// binomialPieces is the factorization of a polynomial cofactor into binomial pieces and an x-free constant.
type binomialPieces struct {
	pieces   []binomialPiece
	constant ast.Expr
	xPower   int64 // the monomial content x^xPower divided out of the cofactor
}

// binomialDivideOutRadicands writes a radical-free polynomial P in x as a product of powers of the given
// binomials (the radicands of the integrand's radical factors) times one more binomial or an x-free
// constant, by exact division over Q(params): P = prod E_j^(k_j) * R. ok=false when a nontrivial
// remainder R is not a binomial in the same x^n, or when nothing divides. The division is exact field
// arithmetic (the builder's rational functions), so this is a factorization, not a guess.
func binomialDivideOutRadicands(P ast.Expr, variable string, radicands []ast.Expr) (out binomialPieces, ok bool) {
	if len(radicands) == 0 || nerIrrationalIn(P, variable) || lpbpHasTranscendental(P, variable) {
		return out, false
	}
	params := extractSymbolicParams(P, variable)
	for _, r := range radicands {
		params = append(params, extractSymbolicParams(r, variable)...)
	}
	seen := map[string]bool{}
	var uniq []string
	for _, p := range params {
		if !seen[p] {
			seen[p] = true
			uniq = append(uniq, p)
		}
	}
	b := NewFieldBuilderWithParams(variable, uniq)
	rem, err := b.Build(P)
	if err != nil || rem == nil || rem.IsZero() {
		return out, false
	}
	divided := false
	for _, rad := range radicands {
		e, err := b.Build(rad)
		if err != nil || e == nil || e.IsZero() {
			return out, false
		}
		a, bb, aRat, bRat, n, okB := parseBinomialBase(rad, variable)
		if !okB {
			return out, false
		}
		mult := int64(0)
		for mult < 8 {
			q := rem.Div(e).Simplify()
			if q == nil || q.Den == nil || !q.Den.IsConstant() {
				break
			}
			rem = q
			mult++
		}
		if mult > 0 {
			divided = true
			out.pieces = append(out.pieces, binomialPiece{base: rad, a: a, b: bb, aRat: aRat, bRat: bRat, n: n, mult: mult})
		}
	}
	if !divided {
		return out, false
	}
	// A monomial content x^j of the remainder (1/(x^2*(a*c+b*c*x^3+d*sqrt(a+b*x^3))) leaves x^2 times the
	// norm binomial) joins the exponent of x.
	xVar := NewRationalFunc(NewPolyVar(variable), polyOne)
	for out.xPower < 16 {
		q := rem.Div(xVar).Simplify()
		if q == nil || q.Den == nil || !q.Den.IsConstant() {
			break
		}
		rem = q
		out.xPower++
	}
	remExpr := mustParseOrNil(rem.Simplify().String())
	if remExpr == nil {
		return out, false
	}
	if !containsVariable(remExpr, variable) {
		out.constant = remExpr
		return out, true
	}
	a, bb, aRat, bRat, n, okB := parseBinomialBase(remExpr, variable)
	if !okB {
		return out, false
	}
	out.pieces = append(out.pieces, binomialPiece{base: remExpr, a: a, b: bb, aRat: aRat, bRat: bRat, n: n, mult: 1})
	return out, true
}
