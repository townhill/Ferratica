package polynomial

// Products of powers of a monomial and of binomials in ONE power t = x^N, with at most two distinct
// zeros, in Gauss 2F1 and Appell F1 (RUBI 7.4.2, 7.5.2, 7.6.2, batch 26 family D):
//
//	e^(n*acoth(a*x))*x^2,   e^(n*acoth(a*x))*(c-a^2*c*x^2)^p,   x^m*sqrt(c-a*c*x)/e^acoth(a*x),
//	e^asech(a*x^p)*x^m,     e^(2*acsch(a*x))*x^m,               e^asech(c*x)*(d*x)^m/(1-c^2*x^2).
//
// THE CLASS. After the value identities
//
//	exp(k*atanh u) = (1+u)^(k/2)*(1-u)^(-k/2),   exp(k*acoth u) = (1+1/u)^(k/2)*(1-1/u)^(-k/2)
//
// (NIST Handbook 4.37.24, 4.37.9 with the repo's principal branches; integrate_exp_inverse_hyperbolic_tangent.go)
// and exp(k*asech u), exp(k*acsch u) = A(1/u) + B(1/u)*radical for an integer k (NIST 4.37.19-4.37.20;
// integrate_exp_reciprocal_inverse_hyperbolic.go), every additive term f of the integrand is a product
// of powers B^e, e free of x, of bases that are monomials kappa*x^E or binomials c1*x^E1 + c2*x^E2. A
// binomial is c1*x^E1*(1 - lambda*x^D); all D must be +-N or +-2N (1 - L*t^2 = (1 - l*t)*(1 + l*t) with
// l^2 = L), and at most two distinct lambda may occur. Then, up to a LOCALLY CONSTANT factor
// (Corless-Jeffrey 1996, Thm 1-5: a principal power of a product is the product of the powers up to
// exp(2*pi*i*e*K)),
//
//	f ~ x^M * (1 - l1*t)^beta * (1 - l2*t)^gamma,    t = x^N.
//
// THE ANTIDERIVATIVES. With sigma = (M+1)/N, by NIST 16.13.1 termwise ((s)_k/(s+1)_k = s/(s+k)):
//
//	d/dt [ t^s/s * F1(s; b1, b2; s+1; l1*t, l2*t) ] = t^(s-1) * (1-l1*t)^(-b1) * (1-l2*t)^(-b2),
//
// and 15.2.1 for one binomial. Three base points are used:
//
//	t = 0:     G = t^sigma/sigma * F1(sigma; -beta, -gamma; sigma+1; l1*t, l2*t);
//	t = inf:   the same after x^N -> x^(-N) (1 - l*t = -l*t*(1 - 1/(l*t)));
//	t = 1/l1:  w = 1 - l1*t,  1 - l2*t = (1-rho)*(1 - mu*w),  rho = l2/l1,  mu = l2/(l2-l1),
//	           G = w^(beta+1)/(beta+1) * F1(beta+1; 1-sigma, -gamma; beta+2; w, mu*w).
//
// A base point is skipped when its third parameter is a nonpositive integer (16.13.1 needs gamma not in
// {0,-1,...}). THE ANSWER is written f*H with H = G/G' in closed form: (f*H)' = f*(1 + H*(f'/f - G''/G')),
// which is f exactly when f/G' is locally constant, on every branch and with no rewriting of f. So the
// user's own factors stay in the answer and carry the branch.
//
// F1 has no stated principal branch (NIST p.414); the evaluator continues along the ray from the origin
// (CLAUDE.md, NIST Ch.16 notes). Only the check of each candidate and of the assembled answer against the
// ORIGINAL integrand decides; a decline is "not handled", never a verdict.

import (
	"fmt"
	"math/big"
	"os"
	"reflect"
	"runtime"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const (
	// bppfMaxTerms bounds the additive terms after distribution, bppfMaxFactors the factors of one term.
	bppfMaxTerms   = 24
	bppfMaxFactors = 32
)

// bppfMono is c*x^e with c free of x.
type bppfMono struct{ c, e ast.Expr }

// bppfBinomial is (m1 + m2)^pow as read; the pivot is chosen with N.
type bppfBinomial struct {
	m1, m2 bppfMono
	pow    ast.Expr
}

// bppfModel is x^m * prod (1 - lam[i]*x^n)^pow[i].
type bppfModel struct {
	m, n     ast.Expr
	lam, pow []ast.Expr
}

// bppfSimp normalizes an exponent or a zero. The imaginary unit is a symbol to sfbpCanonicalOrder, so its
// powers are reduced (i^2 = -1) and the result normalized again: the zeros +-i*a of exp(n*arctan(a*x)) as a
// binomial product (bppfRewriteExp) must match l^2 = -a^2 of c + a^2*c*x^2, and the exponents i*(i*n)/2
// read as -n/2.
func bppfSimp(e ast.Expr) ast.Expr {
	out := sfbpCanonicalOrder(e)
	if astMentionsImaginaryUnit(out) {
		out = sfbpCanonicalOrder(reduceImaginaryUnitPowers(out))
	}
	return out
}

func bppfZero(e ast.Expr) bool {
	s := bppfSimp(e)
	if r, ok := evalNumericRationalConstant(s); ok {
		return r.Sign() == 0
	}
	return sfbpIsZero(s)
}

// bppfNonPositiveInteger reports a numeric integer <= 0.
func bppfNonPositiveInteger(e ast.Expr) bool {
	r, ok := evalNumericRationalConstant(bppfSimp(e))
	return ok && r.IsInt() && r.Sign() <= 0
}

func bppfP(e ast.Expr) string { return "(" + sfbpKey(e) + ")" }

// bppfReadMono reads a product of x-free factors and powers of x.
func bppfReadMono(term ast.Expr, variable string) (bppfMono, bool) {
	nums, dens, sign := collectMulFactors(term)
	var c ast.Expr = sfbpOne()
	if sign < 0 {
		c = sfbpNegate(c)
	}
	var e ast.Expr = sfbpZero()
	take := func(f ast.Expr, inverse bool) bool {
		var fc, fe ast.Expr
		switch {
		case !containsVariable(f, variable):
			fc, fe = f, sfbpZero()
		default:
			m, ok := bppfReadMonoFactor(f, variable)
			if !ok {
				return false
			}
			fc, fe = m.c, m.e
		}
		if inverse {
			c, e = ast.NewDiv(c, cloneExprAST(fc)), ast.NewSub(e, cloneExprAST(fe))
		} else {
			c, e = ast.NewMul(c, cloneExprAST(fc)), ast.NewAdd(e, cloneExprAST(fe))
		}
		return true
	}
	for _, f := range nums {
		if !take(f, false) {
			return bppfMono{}, false
		}
	}
	for _, f := range dens {
		if !take(f, true) {
			return bppfMono{}, false
		}
	}
	return bppfMono{c: c, e: bppfSimp(e)}, true
}

// bppfReadMonoFactor reads x, x^q, and an integer power of a monomial.
func bppfReadMonoFactor(f ast.Expr, variable string) (bppfMono, bool) {
	if s, ok := f.(*ast.Symbol); ok && s != nil && s.Name == variable {
		return bppfMono{c: sfbpOne(), e: sfbpOne()}, true
	}
	b, ok := f.(*ast.BinaryExpr)
	if !ok || b.Op != ast.BinaryPow || containsVariable(b.Right, variable) {
		return bppfMono{}, false
	}
	if s, isSym := b.Left.(*ast.Symbol); isSym && s != nil && s.Name == variable {
		return bppfMono{c: sfbpOne(), e: cloneExprAST(b.Right)}, true
	}
	if _, isInt := sfbpSmallInteger(b.Right); !isInt {
		return bppfMono{}, false
	}
	inner, okI := bppfReadMono(b.Left, variable)
	if !okI {
		return bppfMono{}, false
	}
	return bppfMono{c: ast.NewPower(inner.c, cloneExprAST(b.Right)), e: ast.NewMul(inner.e, cloneExprAST(b.Right))}, true
}

// bppfBaseAndPower splits one factor into base and x-free exponent.
func bppfBaseAndPower(f ast.Expr, variable string) (ast.Expr, ast.Expr) {
	switch n := f.(type) {
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow && !containsVariable(n.Right, variable) {
			return n.Left, n.Right
		}
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 {
			return n.Args[0], sfbpRat(big.NewRat(1, 2))
		}
	}
	return f, sfbpOne()
}

// bppfReadTerm reads one term: the exponent of x gathered from monomial bases, and its binomials.
func bppfReadTerm(term ast.Expr, variable string) (ast.Expr, []bppfBinomial, bool) {
	nums, dens, _ := collectMulFactors(term)
	if len(nums)+len(dens) > bppfMaxFactors {
		return nil, nil, false
	}
	var m ast.Expr = sfbpZero()
	var bins []bppfBinomial
	take := func(f ast.Expr, inverse bool) bool {
		if !containsVariable(f, variable) {
			return true
		}
		base, pow := bppfBaseAndPower(f, variable)
		pow = cloneExprAST(pow)
		if inverse {
			pow = sfbpNegate(pow)
		}
		parts := bppfMergeConstantParts(sfbpDistribute(base), variable)
		if len(parts) > 2 {
			return false
		}
		m1, ok := bppfReadMono(parts[0], variable)
		if !ok {
			return false
		}
		if len(parts) == 1 {
			m = ast.NewAdd(m, ast.NewMul(m1.e, pow))
			return true
		}
		m2, ok2 := bppfReadMono(parts[1], variable)
		if !ok2 || bppfZero(ast.NewSub(cloneExprAST(m1.e), cloneExprAST(m2.e))) {
			return false
		}
		bins = append(bins, bppfBinomial{m1: m1, m2: m2, pow: pow})
		return true
	}
	for _, f := range nums {
		if !take(f, false) {
			return nil, nil, false
		}
	}
	for _, f := range dens {
		if !take(f, true) {
			return nil, nil, false
		}
	}
	return bppfSimp(m), bins, true
}

// bppfMergeConstantParts adds the additive parts free of the variable into one: 1 - i*(a + b*x), from
// exp(n*arctan(a + b*x)) (bppfRewriteExp), distributes to 1, -i*a and -i*b*x, which is the binomial
// (1 - i*a) - i*b*x. The sum is the same expression, so nothing is assumed.
func bppfMergeConstantParts(parts []ast.Expr, variable string) []ast.Expr {
	var constant ast.Expr
	var out []ast.Expr
	free := 0
	for _, p := range parts {
		if containsVariable(p, variable) {
			out = append(out, p)
			continue
		}
		free++
		constant = sfbpAdd(constant, p)
	}
	if free < 2 {
		return parts
	}
	constant = bppfSimp(constant)
	if bppfZero(constant) {
		return out
	}
	return append([]ast.Expr{constant}, out...)
}

// addZero adds (1 - lam*t)^pow to the model; false when it would be a third distinct zero.
func (md *bppfModel) addZero(lam, pow ast.Expr) bool {
	for i := range md.lam {
		if bppfZero(ast.NewSub(cloneExprAST(md.lam[i]), cloneExprAST(lam))) {
			md.pow[i] = bppfSimp(ast.NewAdd(md.pow[i], cloneExprAST(pow)))
			return true
		}
	}
	if len(md.lam) == 2 {
		return false
	}
	md.lam, md.pow = append(md.lam, bppfSimp(lam)), append(md.pow, bppfSimp(pow))
	return true
}

// bppfBuildModel orients every binomial to t = x^n; ok=false when one does not fit.
func bppfBuildModel(m ast.Expr, bins []bppfBinomial, n ast.Expr) (*bppfModel, bool) {
	md := &bppfModel{m: cloneExprAST(m), n: bppfSimp(n)}
	two := ast.NewInteger(big.NewInt(2))
	type double struct{ bigLam, pow ast.Expr }
	var doubles []double
	for _, b := range bins {
		d := ast.NewSub(cloneExprAST(b.m2.e), cloneExprAST(b.m1.e))
		pivot, other := b.m1, b.m2
		var isDouble bool
		switch {
		case bppfZero(ast.NewSub(cloneExprAST(d), cloneExprAST(n))):
		case bppfZero(ast.NewAdd(cloneExprAST(d), cloneExprAST(n))):
			pivot, other = b.m2, b.m1
		case bppfZero(ast.NewSub(cloneExprAST(d), ast.NewMul(two, cloneExprAST(n)))):
			isDouble = true
		case bppfZero(ast.NewAdd(cloneExprAST(d), ast.NewMul(two, cloneExprAST(n)))):
			pivot, other, isDouble = b.m2, b.m1, true
		default:
			return nil, false
		}
		md.m = ast.NewAdd(md.m, ast.NewMul(cloneExprAST(pivot.e), cloneExprAST(b.pow)))
		lam := sfbpNegate(ast.NewDiv(cloneExprAST(other.c), cloneExprAST(pivot.c)))
		if isDouble {
			doubles = append(doubles, double{lam, b.pow})
		} else if !md.addZero(lam, b.pow) {
			return nil, false
		}
	}
	for _, d := range doubles {
		// 1 - L*t^2 = (1 - l*t)*(1 + l*t) needs l with l^2 = L among the zeros already read.
		if len(md.lam) == 0 || !bppfZero(ast.NewSub(cloneExprAST(d.bigLam), ast.NewPower(cloneExprAST(md.lam[0]), two))) {
			return nil, false
		}
		if !md.addZero(md.lam[0], d.pow) || !md.addZero(sfbpNegate(cloneExprAST(md.lam[0])), d.pow) {
			return nil, false
		}
	}
	md.m = bppfSimp(md.m)
	return md, true
}

// bppfHyper prints F1(a; b1, b2; c; x, y) restricted to the binomials present.
func bppfHyper(a ast.Expr, bs []ast.Expr, c ast.Expr, args []string) string {
	var keepB []ast.Expr
	var keepArg []string
	for i, b := range bs {
		if !bppfZero(b) {
			keepB, keepArg = append(keepB, bppfSimp(b)), append(keepArg, args[i])
		}
	}
	switch len(keepB) {
	case 0:
		return "1"
	case 1:
		return fmt.Sprintf("Hypergeometric2F1(%s,%s,%s,%s)", sfbpKey(a), sfbpKey(keepB[0]), sfbpKey(c), keepArg[0])
	}
	return fmt.Sprintf("AppellF1(%s,%s,%s,%s,%s,%s)", sfbpKey(a), sfbpKey(keepB[0]), sfbpKey(keepB[1]), sfbpKey(c), keepArg[0], keepArg[1])
}

// originCandidate is H = G/G' at the base point t = 0.
func (md *bppfModel) originCandidate(variable string) (string, bool) {
	m1 := bppfSimp(ast.NewAdd(cloneExprAST(md.m), sfbpOne()))
	if len(md.lam) == 0 {
		if bppfZero(m1) {
			return fmt.Sprintf("%s*log(%s)", variable, variable), true
		}
		return fmt.Sprintf("%s/%s", variable, bppfP(m1)), true
	}
	sigma := bppfSimp(ast.NewDiv(cloneExprAST(m1), cloneExprAST(md.n)))
	if bppfNonPositiveInteger(sigma) {
		return "", false
	}
	t := fmt.Sprintf("%s^%s", variable, bppfP(md.n))
	var bs []ast.Expr
	var args []string
	den := bppfP(m1)
	for i := range md.lam {
		arg := fmt.Sprintf("(%s*%s)", bppfP(md.lam[i]), t)
		bs, args = append(bs, sfbpNegate(cloneExprAST(md.pow[i]))), append(args, arg)
		den += fmt.Sprintf("*(1-%s)^%s", arg, bppfP(md.pow[i]))
	}
	f := bppfHyper(sigma, bs, bppfSimp(ast.NewAdd(cloneExprAST(sigma), sfbpOne())), args)
	return fmt.Sprintf("%s*%s/(%s)", variable, f, den), true
}

// zeroCandidate is H = G/G' at the base point t = 1/lam[i].
func (md *bppfModel) zeroCandidate(variable string, i int) (string, bool) {
	if i >= len(md.lam) {
		return "", false
	}
	b1 := bppfSimp(ast.NewAdd(cloneExprAST(md.pow[i]), sfbpOne()))
	if bppfNonPositiveInteger(b1) {
		return "", false
	}
	sigma := bppfSimp(ast.NewDiv(ast.NewAdd(cloneExprAST(md.m), sfbpOne()), cloneExprAST(md.n)))
	t := fmt.Sprintf("%s^%s", variable, bppfP(md.n))
	lt := fmt.Sprintf("(%s*%s)", bppfP(md.lam[i]), t)
	w := fmt.Sprintf("(1-%s)", lt)
	bs := []ast.Expr{bppfSimp(ast.NewSub(sfbpOne(), cloneExprAST(sigma)))}
	args := []string{w}
	den := fmt.Sprintf("%s*%s*%s^%s", bppfP(b1), bppfP(md.n), lt, bppfP(sigma))
	if len(md.lam) == 2 {
		j := 1 - i
		mu := bppfSimp(ast.NewDiv(cloneExprAST(md.lam[j]), ast.NewSub(cloneExprAST(md.lam[j]), cloneExprAST(md.lam[i]))))
		arg := fmt.Sprintf("(%s*%s)", bppfP(mu), w)
		bs, args = append(bs, sfbpNegate(cloneExprAST(md.pow[j]))), append(args, arg)
		den += fmt.Sprintf("*(1-%s)^%s", arg, bppfP(md.pow[j]))
	}
	f := bppfHyper(b1, bs, bppfSimp(ast.NewAdd(cloneExprAST(b1), sfbpOne())), args)
	return fmt.Sprintf("(-1)*%s*%s*%s/(%s)", variable, w, f, den), true
}

// bppfTermCandidates lists H for one term, base points 0 and infinity first.
func bppfTermCandidates(term ast.Expr, variable string) []string {
	m, bins, ok := bppfReadTerm(term, variable)
	if !ok {
		return nil
	}
	if len(bins) == 0 {
		md := &bppfModel{m: m, n: sfbpOne()}
		h, _ := md.originCandidate(variable)
		return []string{h}
	}
	var out, late []string
	seen := map[string]bool{}
	for _, b := range bins {
		d := bppfSimp(ast.NewSub(cloneExprAST(b.m2.e), cloneExprAST(b.m1.e)))
		for _, n := range []ast.Expr{d, bppfSimp(sfbpNegate(cloneExprAST(d)))} {
			if seen[sfbpKey(n)] {
				continue
			}
			seen[sfbpKey(n)] = true
			md, okM := bppfBuildModel(m, bins, n)
			if !okM {
				continue
			}
			if h, okH := md.originCandidate(variable); okH {
				out = append(out, h)
			}
			for i := range md.lam {
				if h, okH := md.zeroCandidate(variable, i); okH {
					late = append(late, h)
				}
			}
		}
	}
	return append(out, late...)
}

// bppfRewriteExp applies the value identities of the file comment.
func bppfRewriteExp(e ast.Expr, variable string) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: bppfRewriteExp(n.Left, variable), Right: bppfRewriteExp(n.Right, variable)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: bppfRewriteExp(n.Expr, variable)}
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "exp") && len(n.Args) == 1 {
			if base, power, ok := bppfExpOfLog(n.Args[0], variable); ok {
				return ast.NewPower(bppfRewriteExp(base, variable), power)
			}
			if k, u, arccot, ok := readExpArctanExponent(n.Args[0], variable); ok {
				// exp(k*arctan u) = (1 - i*u)^(i*k/2) * (1 + i*u)^(-i*k/2): arctan u = (i/2)*(log(1 - i*u) - log(1 + i*u))
				// on the principal branches (NIST Handbook 4.23.26 for real u, where 1 -+ i*u lie in the right half
				// plane), and arccot u = arctan(1/u) (NIST 4.23.9). The answer keeps the user's exp factor (f*G/G'),
				// so only the local constancy of f/G' matters, and the candidate is certified against the integrand.
				z := cloneExprAST(u)
				if arccot {
					z = ast.NewDiv(sfbpOne(), z)
				}
				iz := ast.NewMul(ast.NewVar("i"), z)
				half := bppfSimp(ast.NewDiv(ast.NewMul(ast.NewVar("i"), cloneExprAST(k)), ast.NewInteger(big.NewInt(2))))
				return ast.NewMul(ast.NewPower(ast.NewSub(sfbpOne(), cloneExprAST(iz)), half),
					ast.NewPower(ast.NewAdd(sfbpOne(), cloneExprAST(iz)), bppfSimp(sfbpNegate(cloneExprAST(half)))))
			}
			if k, u, acoth, ok := readExpAtanhExponent(n.Args[0], variable); ok {
				z := cloneExprAST(u)
				if acoth {
					z = ast.NewDiv(sfbpOne(), z)
				}
				half := bppfSimp(ast.NewDiv(cloneExprAST(k), ast.NewInteger(big.NewInt(2))))
				return ast.NewMul(ast.NewPower(ast.NewAdd(sfbpOne(), z), half),
					ast.NewPower(ast.NewSub(sfbpOne(), cloneExprAST(z)), bppfSimp(sfbpNegate(cloneExprAST(half)))))
			}
		}
	}
	return e
}

// readExpArctanExponent reads an exponent k*arctan(u) or k*arccot(u) with k free of the variable; arccot
// reports the second. The reader of readExpAtanhExponent with the circular names.
func readExpArctanExponent(exponent ast.Expr, variable string) (ast.Expr, ast.Expr, bool, bool) {
	nums, dens, sign := collectMulFactors(exponent)
	var call *ast.CallExpr
	var arccot bool
	var rest []ast.Expr
	for _, f := range nums {
		c, isCall := f.(*ast.CallExpr)
		if isCall && c.Callee != nil && len(c.Args) == 1 && containsVariable(c, variable) && call == nil {
			switch strings.ToLower(c.Callee.Name) {
			case "arctan", "atan":
				call = c
				continue
			case "arccot", "acot":
				call, arccot = c, true
				continue
			}
		}
		if containsVariable(f, variable) {
			return nil, nil, false, false
		}
		rest = append(rest, f)
	}
	if call == nil {
		return nil, nil, false, false
	}
	for _, f := range dens {
		if containsVariable(f, variable) {
			return nil, nil, false, false
		}
	}
	var k ast.Expr = sfbpOne()
	if len(rest) > 0 {
		k = multiplyExprs(rest)
	}
	if len(dens) > 0 {
		k = ast.NewDiv(k, multiplyExprs(dens))
	}
	if sign < 0 {
		k = sfbpNegate(k)
	}
	return sfbpCanonicalOrder(k), call.Args[0], arccot, true
}

// bppfAnswer integrates a sum of terms of the class; every term's candidate is checked on its own.
func bppfAnswer(parsed ast.Expr, variable string) (string, bool) {
	normal := bppfExpOutOfDenominators(sfbpNormalForm(cloneExprAST(parsed), variable))
	rewritten := bppfRewriteExp(rewriteExpOfReciprocalInverseHyperbolic(normal), variable)
	terms := sfbpDistribute(rewritten)
	if len(terms) == 0 || len(terms) > bppfMaxTerms {
		return "", false
	}
	candidates := make([][]string, len(terms))
	for i, term := range terms {
		if candidates[i] = bppfTermCandidates(term, variable); len(candidates[i]) == 0 {
			return "", false // decided on shape, before any numeric work
		}
	}
	terms, candidates = bppfGroupTermsByCandidates(terms, candidates)
	certify := func(text, piece string) bool {
		ver := verifyHypergeometricAnswerByComplexAD(text, piece, variable)
		if !ver.Certifies() && os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "bppf candidate not certified on %q: %s (%s)\n", text, piece, ver.Details)
		}
		return ver.Certifies()
	}
	certified, ok := bppfCertifyCandidates(terms, candidates, certify)
	if !ok {
		return "", false
	}
	return bppfChooseBasePoints(parsed, variable, certified), true
}

// bppfGroupTermsByCandidates adds up the terms that have the same candidate list, in the order of their first
// members. A candidate H of a term T claims D(T*H) = T; it is built from the exponents and the binomials of T
// alone (bppfTermCandidates), so terms that differ by a factor free of the variable have the same list. If
// D(T_j*H) = T_j for each j then D((T_1 + ... + T_r)*H) = T_1 + ... + T_r, by the linearity of D, and the
// claim for the sum is certified like any other (bppfCertifyCandidates), so nothing is assumed. A polynomial
// coefficient in a parameter, (m^3 + 15*m^2 + 71*m + 105)*x^(m+1)/(...), distributes to one term per monomial
// of the coefficient: four terms with one H, four certificates of the same numeric work, and four copies of
// the same F1 in the answer (Ferratica-zmfog).
func bppfGroupTermsByCandidates(terms []ast.Expr, candidates [][]string) ([]ast.Expr, [][]string) {
	index := map[string]int{}
	var groupedTerms []ast.Expr
	var groupedCandidates [][]string
	for i, term := range terms {
		key := strings.Join(candidates[i], "\x00")
		if g, seen := index[key]; seen {
			groupedTerms[g] = ast.NewAdd(groupedTerms[g], cloneExprAST(term))
			continue
		}
		index[key] = len(groupedTerms)
		groupedTerms = append(groupedTerms, cloneExprAST(term))
		groupedCandidates = append(groupedCandidates, candidates[i])
	}
	return groupedTerms, groupedCandidates
}

// bppfCertifyCandidates returns every term's certified candidates (one per base point of the expansion), in
// candidate order, or ok=false when a term has none.
//
// bppfChooseBasePoints searches jointly only while the product of the counts is at most
// bppfMaxBasePointChoices, and otherwise returns the FIRST certified candidate of every term. So once the
// running product exceeds the bound, no later certificate can change the answer, and certification stops at
// the first certified candidate of each remaining term. The product is accumulated exactly as
// bppfChooseBasePoints does, so its decision, and the answer, are the same as with every candidate certified.
// It is not a shortcut of the mathematics: every piece that is returned is certified as before. The late
// candidates are the expensive ones (their float64 residual needs the 256-bit recheck): x^(m+k) over
// sqrt(1/(c*x)-1)*sqrt(1/(c*x)+1), 16 terms of 6 candidates, spent 76 s certifying 70 candidates that
// were then discarded (Ferratica-zmfog).
func bppfCertifyCandidates(terms []ast.Expr, candidates [][]string, certify func(text, piece string) bool) ([][]string, bool) {
	certified := make([][]string, len(terms))
	total := 1 // the product bppfChooseBasePoints forms, over the terms before this one
	for i, term := range terms {
		text := sfbpKey(term)
		for _, h := range candidates[i] {
			piece := fmt.Sprintf("(%s)*(%s)", text, h)
			if len(candidates[i]) == 1 && len(terms) > 1 {
				certified[i] = append(certified[i], piece) // the whole answer is checked by the caller
				break
			}
			if !certify(text, piece) {
				continue
			}
			certified[i] = append(certified[i], piece)
			if total*len(certified[i]) > bppfMaxBasePointChoices {
				break // the joint search is already off: only the first candidate of a term is used
			}
		}
		if len(certified[i]) == 0 {
			return nil, false
		}
		if total <= bppfMaxBasePointChoices {
			total *= len(certified[i])
		}
	}
	return certified, true
}

// bppfMaxBasePointChoices bounds the joint search of bppfChooseBasePoints.
const bppfMaxBasePointChoices = 32

// bppfChooseBasePoints picks one certified candidate per term so that the SUM can be evaluated, and holds,
// on the real axis. Each base point's F1 has an argument on its cut [1, inf) on part of the real line
// (at t = 0 where |l*t| > 1, at infinity where |l*t| < 1), so terms expanded at different base points can
// have no common real region at all: e^(n*acoth(a*x))*(c-c/(a^2*x^2)) took t = 0 for one term and
// infinity for the other and could be evaluated at no real x. Without a jointly acceptable choice the
// first candidates are returned and the caller's real-axis gate decides.
func bppfChooseBasePoints(parsed ast.Expr, variable string, certified [][]string) string {
	first := make([]string, len(certified))
	total := 1
	for i, c := range certified {
		first[i] = c[0]
		if total <= bppfMaxBasePointChoices {
			total *= len(c)
		}
	}
	if total == 1 || total > bppfMaxBasePointChoices {
		return strings.Join(first, "+")
	}
	integrand := sfbpKey(parsed)
	params := extractSymbolicParams(parsed, variable)
	choice := make([]int, len(certified))
	for {
		pieces := make([]string, len(certified))
		for i, k := range choice {
			pieces[i] = certified[i][k]
		}
		answer := strings.Join(pieces, "+")
		if ok, _ := ihRealAxisAccept(integrand, answer, variable, params); ok {
			return answer
		}
		i := len(choice) - 1
		for ; i >= 0; i-- {
			if choice[i]++; choice[i] < len(certified[i]) {
				break
			}
			choice[i] = 0
		}
		if i < 0 {
			return strings.Join(first, "+")
		}
	}
}

func bppfRun(parsed ast.Expr, variable string) (answer string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "bppf panic: %v\n", r)
			}
			answer, ok = "", false
		}
	}()
	return bppfAnswer(parsed, variable)
}

// bppfPowerProductFallbackOutcome is the post-failure route of integrateExprPipeline: last in the chain and
// for the outermost request only, so that its F1 answer never displaces an answer of another route.
func bppfPowerProductFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork || !bppfOutermostRequest() {
		return nil, false
	}
	return bppfOutcome(expr, variable, failed, opts, user)
}

func bppfOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	return bppfOutcomeOf(expr, variable, parsed, false, failed, opts, user)
}

// bppfOutcomeOf integrates work, which is the request expr as parsed or, when expanded is set, with its integer
// powers of sums expanded (bppfExpandIntegerPowers, integrate_bppf_expanded_powers.go), and checks the answer
// against expr itself.
func bppfOutcomeOf(expr, variable string, work ast.Expr, expanded bool, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	answer, ok := bppfRun(work, variable)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "bppf not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	if bppfRefutedOnRealAxis("bppf", expr, answer, variable, opts, work) {
		return nil, false
	}
	reason := "A product of powers of a monomial and of binomials in one power t = x^N with at most two zeros: f*G/G' with G the " +
		"Euler-type primitive t^s/s*F1(s; b1, b2; s+1; l1*t, l2*t) (NIST Handbook 16.13.1, 15.2.1) at t = 0, infinity or a zero; " +
		"the answer was checked against the original integrand."
	method, title := "binomial-power-product-f1", "Binomial Power Product in Appell F1"
	if expanded {
		method, title = "binomial-power-product-f1-expanded", "Binomial Power Product in Appell F1, Integer Powers Expanded"
		reason += " The integer powers of sums in the numerator were first expanded by the multinomial theorem, an identity of polynomials," +
			" and the terms integrated one by one."
	}
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, method, title, reason), true
}

// bppfReciprocalExpOutcome is the hook of integrateByRewritingExpOfReciprocalInverseHyperbolic, whose inner
// request is not the outermost one: the rewritten exp(k*asech u), exp(k*acsch u) after its pipeline failed.
func bppfReciprocalExpOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || !opts.AllowHeuristics || opts.nestedWork || !bppfOutermostRequest() {
		return nil, false
	}
	var user Tracer
	if len(tracers) > 0 {
		user = tracers[0]
	}
	return bppfOutcome(expr, variable, failed, opts, user)
}

// bppfExpOfLog reads q*log(B) with q free of x: exp(q*log(B)) is the principal power B^q by definition
// (NIST Handbook 4.2.26).
func bppfExpOfLog(exponent ast.Expr, variable string) (base, power ast.Expr, ok bool) {
	nums, dens, sign := collectMulFactors(exponent)
	var rest []ast.Expr
	for _, f := range nums {
		c, isCall := f.(*ast.CallExpr)
		if isCall && c.Callee != nil && strings.EqualFold(c.Callee.Name, "log") && len(c.Args) == 1 && containsVariable(c, variable) && base == nil {
			base = c.Args[0]
			continue
		}
		if containsVariable(f, variable) {
			return nil, nil, false
		}
		rest = append(rest, f)
	}
	for _, f := range dens {
		if containsVariable(f, variable) {
			return nil, nil, false
		}
	}
	if base == nil {
		return nil, nil, false
	}
	power = multiplyExprs(rest)
	if len(dens) > 0 {
		power = ast.NewDiv(power, multiplyExprs(dens))
	}
	if sign < 0 {
		power = sfbpNegate(power)
	}
	return base, bppfSimp(power), true
}

// bppfExpOutOfDenominators writes A/(B*exp(w)) as A*exp(-w)/B (NIST Handbook 4.2.32), so that the
// rewrites of exp(k*F(u)) see the sign of k.
func bppfExpOutOfDenominators(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: bppfExpOutOfDenominators(n.Expr)}
	case *ast.CallExpr:
		return e
	case *ast.BinaryExpr:
		left, right := bppfExpOutOfDenominators(n.Left), bppfExpOutOfDenominators(n.Right)
		if n.Op != ast.BinaryDiv {
			return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}
		}
		nums, dens, sign := collectMulFactors(right)
		var keep, moved []ast.Expr
		for _, f := range nums {
			if c, ok := f.(*ast.CallExpr); ok && c.Callee != nil && strings.EqualFold(c.Callee.Name, "exp") && len(c.Args) == 1 {
				moved = append(moved, ast.NewCall("exp", sfbpNegate(cloneExprAST(c.Args[0]))))
				continue
			}
			keep = append(keep, f)
		}
		if len(moved) == 0 {
			return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}
		}
		out := ast.Expr(ast.NewMul(left, multiplyExprs(append(moved, dens...))))
		if len(keep) > 0 {
			out = ast.NewDiv(out, multiplyExprs(keep))
		}
		if sign < 0 {
			out = sfbpNegate(out)
		}
		return out
	}
	return e
}

// bppfRefutedOnRealAxis applies the real-axis acceptance gate of inverse_hyperbolic_realaxis_gate.go to
// an answer the complex-point certificate accepted: real x, real parameter sets of both signs, on-cut
// values by the repo's conventions. Complex samples cannot see an answer that is wrong only on a cut.
func bppfRefutedOnRealAxis(route, expr, answer, variable string, opts *IntegrateOptions, parsed ast.Expr) bool {
	accepted, why := ihRealAxisAccept(expr, answer, variable, ihRouteParams(opts, parsed, variable))
	if !accepted && os.Getenv("BL_PREEXACT_DECISIONS") != "" {
		fmt.Fprintf(os.Stderr, "%s declined on the real axis for %q: %s\n", route, expr, why)
	}
	return !accepted
}

// bppfLinearRadicalReparamFuncName is the stack-frame name of the linear-radical reparametrization route.
// Set in init: a package-level initializer would be an initialization cycle through the pipeline.
var bppfLinearRadicalReparamFuncName string

func init() {
	bppfLinearRadicalReparamFuncName = runtime.FuncForPC(reflect.ValueOf(integrateByLinearRadicalReparametrization).Pointer()).Name()
}

// bppfOutermostRequest reports the outermost request of the pipeline, and not the image request of the
// linear-radical reparametrization: that route asks for an ELEMENTARY image and must see a decline for a
// non-elementary one (its x-form then goes to the exact core and the Appell F1 fallback), whether it was
// entered from the pipeline or called directly.
//
// The image request of a change of variables, derivative-divides (u = g(x)) or the symbolic power
// substitution (U = x^n), counts as outermost (RUBI batch 24, (a+b*(c*sec(e+f*x))^n)^p*tan(e+f*x) ->
// (a+b*u)^p/u): that image is the whole problem in a new variable, not a piece of a decomposition whose F1
// answer could displace an elementary answer of another split.
func bppfOutermostRequest() bool {
	if routeFramesOnStack(bppfLinearRadicalReparamFuncName) != 0 {
		return false
	}
	frames := routeFramesOnStack(integrateExprPipelineFuncName)
	if frames <= 1 {
		return true
	}
	return changeOfVariablesImageRequest(frames)
}

// changeOfVariablesImageRequest reports that the current pipeline request (frames = pipeline frames on the
// stack) is the image request of derivative-divides (u = g(x)) or of the symbolic power substitution
// (U = x^n). It is shared by the routes that treat such an image as the whole problem in a new variable
// (bppfOutermostRequest, sympowBinomialFallbackOutcome), so the rule exists once.
func changeOfVariablesImageRequest(frames int) bool {
	return frames == 2 && (routeFramesOnStack(derivativeDividesFallbackFuncName) > 0 || routeFramesOnStack(symbolicPowerSubstitutionFuncName) > 0)
}
