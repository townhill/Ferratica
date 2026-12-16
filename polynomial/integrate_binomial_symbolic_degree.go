package polynomial

// Binomial products of a SYMBOLIC degree (RUBI batch 26, family B; needed by RUBI 8.10):
//
//	C * x^m * (A + B*X)^p            ->  Gauss 2F1
//	C * x^m * (A1 + B1*X)^p * (A2 + B2*X)^q  ->  Appell F1
//
// with X = x^n or (c*x)^n, n an x-free exponent that is not a rational constant (a parameter n, 2*k, n/3),
// m rational or symbolic, p and q rational (integers included) or symbolic. 1/(a + b*x^n) is the first
// member; the reader of integrate_binomial_hypergeometric.go (parseBinomialBase) reads integer degrees
// only, so these integrands had no route, although Lemma A there is formal in n.
//
// Mathematics: Lemma A and Lemma B of integrate_binomial_hypergeometric.go, unchanged. With s = (m+1)/n,
//
//	d/dx [ x^(m+1)/(m+1) * 2F1(-p, s; s+1; -(B/A)*X) ] = x^m * (1 + (B/A)*X)^p,
//
// by DLMF 15.2.1 differentiated termwise: x*D(x^(m+1)*X^j) = (m+1+n*j)*x^(m+1)*X^j for X = x^n and for
// X = (c*x)^n alike (X^j = (c*x)^(n*j) exactly for an integer j, and x*D(X)/X = n), and
// (s)_j/(s+1)_j = s/(s+j) = (m+1)/(m+1+n*j). So X is kept as the integrand writes it and no branch of
// (c*x)^n/(c^n*x^n) is chosen. The prefactor (A+B*X)^p/(1+(B/A)*X)^p is locally constant (Lemma B) and
// is A^p outright for an integer p.
//
// m = -1 with a symbolic p (RUBI batch 24, 4.5.3: (a+b*(c*u)^n)^p/u, a piece of the derivative-divides image of
// (a+b*(c*sec(e+f*x))^n)^p*tan(e+f*x)^3). Lemma A divides by m+1, so this case goes through the chain rule
// instead: for X = x^n or (c*x)^n, D(X) = n*X/x exactly (principal powers: (c*x)^(n-1)*c = (c*x)^n/x), so
// for G with G'(w) = h(w) = C*(A+B*w)^p/(n*w),
//
//	d/dx G(X) = G'(X)*n*X/x = C*(A+B*X)^p/x.
//
// G is the Appell F1 / Gauss primitive of the binomial power product route in the variable w
// (integrate_bppf_power_product.go, NIST Handbook 16.13.1, 15.2.1), and X is substituted for w.
//
// The formula is formal in n: m+1 must not vanish and s must not be a nonpositive integer, which for a
// symbolic n is the generic assumption every answer dividing by n makes. A rational degree is declined
// (it belongs to the integer reader and to the elementary routes). The route is a post-failure fallback
// inside appellF1FallbackOutcome and a primitive of the abstract-function route, and ships only on the
// complex-AD certificate; ok=false is "not handled", never a verdict.

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const binomialSymbolicDegreeReason = "Special-function antiderivative (NOT a proof that no elementary antiderivative exists) of C*x^m*(A+B*X)^p, X = x^n or (c*x)^n with a symbolic degree n. " +
	"Lemma A -- DLMF 15.2.1 differentiated termwise, with (s)_j/(s+1)_j = s/(s+j), s = (m+1)/n, and x*D(x^(m+1)*X^j) = (m+1+n*j)*x^(m+1)*X^j, gives " +
	"d/dx[x^(m+1)/(m+1) * 2F1(-p, s; s+1; -(B/A)*X)] = x^m*(1+(B/A)*X)^p, formal in n (m+1 nonzero, s not a nonpositive integer: generic for a symbolic n); " +
	"with two bases the same for NIST Handbook eq 16.13.1 (Appell F1). " +
	"Lemma B -- the prefactor (A+B*X)^p/(1+(B/A)*X)^p has zero logarithmic derivative, hence is locally constant (Corless-Jeffrey, The Unwinding Number, Thm 1 p.30), and is A^p for an integer p. " +
	"The result is certified by branch-aware complex-AD differentiation at two parameter sets."

// binomialSignedTerms flattens +, - and unary minus into signed terms.
func binomialSignedTerms(e ast.Expr, negative bool, out *[]binomialSignedTerm) {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd:
			binomialSignedTerms(n.Left, negative, out)
			binomialSignedTerms(n.Right, negative, out)
			return
		case ast.BinarySub:
			binomialSignedTerms(n.Left, negative, out)
			binomialSignedTerms(n.Right, !negative, out)
			return
		}
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			binomialSignedTerms(n.Expr, !negative, out)
			return
		}
	}
	*out = append(*out, binomialSignedTerm{e, negative})
}

type binomialSignedTerm struct {
	e        ast.Expr
	negative bool
}

func binomialSignedSum(terms []binomialSignedTerm) ast.Expr {
	var out ast.Expr
	for _, t := range terms {
		switch {
		case out == nil && t.negative:
			out = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(t.e)}
		case out == nil:
			out = cloneExprAST(t.e)
		case t.negative:
			out = ast.NewSub(out, cloneExprAST(t.e))
		default:
			out = ast.NewAdd(out, cloneExprAST(t.e))
		}
	}
	return out
}

// symbolicDegreePower reads f as X = x^E or (c*x)^E with E x-free and not a rational constant.
func symbolicDegreePower(f ast.Expr, variable string) (exponent ast.Expr, ok bool) {
	pow, isPow := f.(*ast.BinaryExpr)
	if !isPow || pow.Op != ast.BinaryPow || exprDependsOnVariable(pow.Right, variable) {
		return nil, false
	}
	if _, isRat := evalNumericRationalConstant(pow.Right); isRat {
		return nil, false
	}
	if form, okF := parseExpForm(pow.Right); !okF || form.isZero() {
		return nil, false
	} else if _, isConst := form.constant(); isConst {
		return nil, false
	}
	if !isSymbolNamed(pow.Left, variable) {
		c, okC := homogeneousLinearCoeff(pow.Left, variable)
		if !okC || c == nil || exprDependsOnVariable(c, variable) {
			return nil, false
		}
	}
	return pow.Right, true
}

// parseBinomialSymbolicDegreeBase recognizes A + B*X with X a power of symbolic degree
// (symbolicDegreePower): x-free terms make A, and every other term is an x-free coefficient times the
// same X.
func parseBinomialSymbolicDegreeBase(base ast.Expr, variable string) (a, b ast.Expr, aRat, bRat *big.Rat, xn, degree ast.Expr, ok bool) {
	var terms, constant, coefficient []binomialSignedTerm
	binomialSignedTerms(base, false, &terms)
	for _, t := range terms {
		if !exprDependsOnVariable(t.e, variable) {
			constant = append(constant, t)
			continue
		}
		var coefFactors []ast.Expr
		var power ast.Expr
		for _, f := range flattenMulFactors(t.e) {
			if !exprDependsOnVariable(f, variable) {
				coefFactors = append(coefFactors, f)
				continue
			}
			exponent, okP := symbolicDegreePower(f, variable)
			if !okP || power != nil {
				return nil, nil, nil, nil, nil, nil, false
			}
			power, degree = f, exponent
		}
		if power == nil || (xn != nil && formatExpr(xn) != formatExpr(power)) {
			return nil, nil, nil, nil, nil, nil, false
		}
		xn = power
		coef := ast.Expr(ast.NewNumberLiteral(big.NewRat(1, 1)))
		if len(coefFactors) > 0 {
			coef = buildMulFromFactors(coefFactors)
		}
		coefficient = append(coefficient, binomialSignedTerm{coef, t.negative})
	}
	if len(constant) == 0 || len(coefficient) == 0 {
		return nil, nil, nil, nil, nil, nil, false
	}
	a, b = binomialSignedSum(constant), binomialSignedSum(coefficient)
	if r, isRat := evalNumericRationalConstant(a); isRat {
		if r.Sign() == 0 {
			return nil, nil, nil, nil, nil, nil, false
		}
		a, aRat = ast.NewNumberLiteral(r), r
	}
	if r, isRat := evalNumericRationalConstant(b); isRat {
		if r.Sign() == 0 {
			return nil, nil, nil, nil, nil, nil, false
		}
		b, bRat = ast.NewNumberLiteral(r), r
	}
	return a, b, aRat, bRat, xn, degree, true
}

// matchBinomialSymbolicDegree reads C * x^m * prod (A_i + B_i*X)^(p_i) with one X of symbolic degree and
// one or two bases. The cofactor is read as matchBinomialProductFactors reads it.
func matchBinomialSymbolicDegree(expr ast.Expr, variable string) (*binomialProductIntegrand, bool) {
	if expr == nil {
		return nil, false
	}
	in := &binomialProductIntegrand{cRat: big.NewRat(1, 1), m: new(big.Rat)}
	var order []string
	byKey := map[string]*binomialFactor{}
	for _, f := range flattenMulFactors(expr) {
		if !exprDependsOnVariable(f, variable) {
			if r, ok := evalNumericRationalConstant(f); ok {
				in.cRat.Mul(in.cRat, r)
			} else {
				in.cAST = append(in.cAST, f)
			}
			continue
		}
		if e, ok := matchVarPowerFactor(f, variable); ok {
			in.m.Add(in.m, e)
			continue
		}
		if coef, coefRat, r, ok := matchScaledVarPowerFactor(f, variable); ok {
			in.m.Add(in.m, r)
			if !r.IsInt() {
				in.scaled = append(in.scaled, scaledVarPower{node: f, r: r})
				continue
			}
			rat, num, den, okP := binomialIntegerPowerParts(coef, coefRat, r)
			if !okP {
				return nil, false
			}
			in.cRat.Mul(in.cRat, rat)
			in.cAST = append(in.cAST, num...)
			for _, d := range den {
				in.cAST = append(in.cAST, ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), d))
			}
			continue
		}
		base, exp, expSym, ok := peelRadicalFactor(f, variable)
		if !ok {
			return nil, false
		}
		if expSym != nil && isSymbolNamed(base, variable) {
			if !in.absorbSymbolicXExponent(expSym) {
				return nil, false
			}
			continue
		}
		a, b, aRat, bRat, xn, degree, ok := parseBinomialSymbolicDegreeBase(base, variable)
		if !ok || (in.xnNode != nil && formatExpr(in.xnNode) != formatExpr(xn)) {
			return nil, false
		}
		in.xnNode, in.nSym = xn, degree
		if !addBinomialFactor(in, byKey, &order, base, a, b, aRat, bRat, 0, exp, expSym) {
			return nil, false
		}
	}
	if in.cRat.Sign() == 0 || in.nSym == nil || !fitsInt64Rat(in.m) {
		return nil, false
	}
	for _, key := range order {
		bf := byKey[key]
		if bf.pSym == nil && bf.p.Sign() == 0 {
			continue
		}
		if bf.p != nil && !fitsInt64Rat(bf.p) {
			return nil, false
		}
		in.bases = append(in.bases, bf)
	}
	if len(in.bases) == 0 || len(in.bases) > 2 {
		return nil, false
	}
	return in, true
}

// binomialSymbolicDegreeCandidate is the certified antiderivative of the file comment, or false.
func binomialSymbolicDegreeCandidate(expr ast.Expr, variable string) (string, bool) {
	in, ok := matchBinomialSymbolicDegree(expr, variable)
	if !ok || !binomialFreeConstantsNondegenerate(in, variable) {
		return "", false
	}
	if len(in.bases) == 2 {
		answer, _, okF := appellF1CandidateFromIntegrand(in, expr, variable)
		return answer, okF
	}
	if in.m.Cmp(big.NewRat(-1, 1)) == 0 && in.mSym == nil && len(in.scaled) == 0 && len(in.units) == 0 {
		// m = -1 with a rational p is elementary: in w = X the integral of (A+B*w)^p/w has (m+1)/n = 0, the
		// integral case of Chebyshev's theorem, and the elementary routes own it.
		if len(in.bases) != 1 || in.bases[0].pSym == nil {
			return "", false
		}
		return binomialSymbolicDegreeReciprocal(expr, in, variable)
	}
	s, sPlusOne, ok := binomialSymbolicNS(in)
	if !ok {
		return "", false
	}
	f := in.bases[0]
	special := ast.NewCall("Hypergeometric2F1", negatedExponentExpr(f), s, sPlusOne, in.ratioOf(f, variable).argument())
	out, ok := assembleBinomialAntiderivative(in, variable, special)
	if !ok {
		return "", false
	}
	answer := formatExpr(out)
	if !verifyHypergeometricAnswerByComplexAD(formatExpr(expr), answer, variable).Certifies() {
		return "", false
	}
	return answer, true
}

// binomialSymbolicDegreeReciprocal is the case m = -1 of the file comment: h(w) = (integrand with X -> w) *
// x/(n*w), integrated in w by the binomial power product route, then X substituted for w and certified
// against the original integrand.
func binomialSymbolicDegreeReciprocal(expr ast.Expr, in *binomialProductIntegrand, variable string) (string, bool) {
	if in.xnNode == nil || in.nSym == nil {
		return "", false
	}
	xKey := strings.TrimSpace(formatExpr(in.xnNode))
	w := freshVariableName("w", expr)
	wSym := ast.NewVar(w)
	var kept []ast.Expr
	dropped := false
	for _, f := range flattenMulFactors(expr) {
		if e, ok := matchVarPowerFactor(f, variable); ok && !dropped && e.Cmp(big.NewRat(-1, 1)) == 0 {
			dropped = true // x^(-1): replaced by the 1/(n*w) of h
			continue
		}
		g := ddReplace(f, xKey, wSym)
		if exprDependsOnVariable(g, variable) {
			return "", false
		}
		kept = append(kept, g)
	}
	if !dropped {
		return "", false
	}
	kept = append(kept, ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewMul(cloneExprAST(in.nSym), cloneExprAST(wSym))))
	g, ok := bppfRun(buildMulFromFactors(kept), w)
	if !ok {
		return "", false
	}
	parsedG, errs := parser.Parse(g)
	if len(errs) > 0 || parsedG == nil {
		return "", false
	}
	answer := strings.TrimSpace(formatExpr(substituteSymbolAST(parsedG, w, cloneExprAST(in.xnNode))))
	if !verifyHypergeometricAnswerByComplexAD(formatExpr(expr), answer, variable).Certifies() {
		return "", false
	}
	return answer, true
}
