package polynomial

// A power-monomial times exponentials of one power of the variable, in incomplete Gamma functions
// (Ferratica-496b9; RUBI 6.1.1 / 6.2.1 rows x^m*cosh(a+b*x^n)^k, (e*x)^m*sinh(a+b*x^n)^k,
// x^(-1-n)*cosh(a+b*x^n)^k, sinh(a+b*x^n)^k/x^2, cosh(a+b/x^2)/x^4, x^2*sinh(a+b/x^2) and their relatives).
//
// READING. The integrand is P * W. P is a power-monomial: a product of factors free of x and powers x^r or
// (c*x)^r with r and c free of x, so D P = mu*P/x with mu the sum of the r (inverse factors count -r). W is a sum
// of modes coef*exp(kappa*x^n + phi) with n != 0 free of x and kappa, phi free of x: every exp, sinh, cosh, sin,
// cos in W has an argument alpha + beta*x^n with the SAME n, and integer powers and products are expanded. Writing
// y = x^n and reading W as a polynomial-exponential sum in y by gtReader (integrate_gaussian_trig_image.go) uses
//
//	sinh(q) = (exp(q) - exp(-q))/2,  cosh(q) = (exp(q) + exp(-q))/2      (NIST Handbook 4.28.1, 4.28.2)
//	sin(q) = (exp(i*q) - exp(-i*q))/(2i),  cos(q) = (exp(i*q) + exp(-i*q))/2          (4.14.1, 4.14.2)
//	a^g = exp(g*log(a)) for a free of x                                   (NIST Handbook 4.2.26)
//
// each an identity of values for every complex q. sin and cos (Ferratica-tzqa3; RUBI 4.1.13, 4.2.x rows
// sin(a+b*x^n)^k, x^m*cos(a+b*x^n)^k, x^(-1-n)*sin(a+b*x^n)) give modes with kappa = +-i*k*beta: the reader's
// phase mode puts every frequency into the mode's exponent, so opposite frequencies of a product cancel exactly.
// The theorem below does not ask kappa to be real.
//
// THEOREM. Put s = (mu+1)/n. For a mode with kappa != 0,
//
//	G = -(1/n) * exp(phi) * P * x * (-kappa*x^n)^(-s) * Gamma(s, -kappa*x^n)      has      D G = P * exp(kappa*x^n + phi).
//
// Proof. The factor P*x*(-kappa*x^n)^(-s) has logarithmic derivative mu/x + 1/x - s*n/x = 0, so it is locally
// constant (Corless-Jeffrey, The Unwinding Number, SIGSAM Bull. 30(2) (1996), the factor exp(2*pi*i*w*K)). With
// d/dz Gamma(a,z) = -z^(a-1)*e^(-z) (NIST Handbook 8.8.13), valid for every a since Gamma(a,z) is entire in a for
// z != 0 (NIST 8.2(ii)), and dz/dx = -kappa*n*x^(n-1), D Gamma(s, z) = kappa*n*x^(n-1)*z^(s-1)*exp(kappa*x^n).
// Then z^(s-1) = z^s/z and x*x^(n-1)/x^n = 1 for principal powers (NIST 4.2.26) give D G = P*exp(kappa*x^n+phi).
// The factor P*x*(-kappa*x^n)^(-s) is KEPT in the answer, which makes the formula exact off the positive reals;
// it is RUBI's own form. For kappa = 0 a mode is exp(phi)*P*x/(mu+1), and exp(phi)*P*x*log(x) when mu+1 = 0
// (D(P*x) = (mu+1)*P).
//
// LOWER FORM (Ferratica-1pfgo). That factor takes different values for x < 0 and x > 0, and
// Gamma(s, 0) = Gamma(s), so G jumps at x = 0. When n and mu are numbers with n > 0 and s > 0 the integrand is
// analytic or integrable there (cosh(x^3), x*sinh(x^3)^2), so the jump is wrong on the real line (bead k0co7).
// Then, as in egLowerGammaTerm (integrate_exp_gamma_terms.go), NIST 8.2.3 and 8.2.6 split G into the locally
// constant -(1/n) exp(phi) P x z^(-s) Gamma(s), which is dropped, and (1/n) Gamma(s) exp(phi) P x gamma*(s, z),
// which by 8.5.2 and n*s = mu+1 is
//
//	exp(phi) * P * x * M(s, s+1, kappa*x^n) / (mu+1),
//
// directly: D(P*x) = (mu+1)*P and D M(s, s+1, w) = (s/w)(e^w - M) w' with w'/w = n/x (Kummer's rule,
// kummer_m_exact_verifier.go). It tends to 0 at x = 0 since mu+1 > 0. Symbolic n or mu (a branch point or a cut
// of the integrand itself at 0), n < 0 (an essential singularity, where the upper form is the continuous one)
// and s <= 0 (a non-integrable pole) keep the upper form.
//
// SCOPE. s may be any value (0, a negative integer, a half-integer). A coefficient that vanishes only for special
// parameter values is treated as nonzero. A decline is "not handled", never a verdict: the caller certifies the
// candidate against the ORIGINAL integrand (complex AD), so a wrong reading is a decline. An incomplete-Gamma
// answer is a special-function antiderivative, not a proof that no elementary one exists. n = 1 with an affine
// power belongs to integrate_symbolic_power_exponential.go, which runs first.
//
// RELATION TO OLDER ROUTES. integrate_exp_gamma.go uses the same theorem for one exponential exp(A + k*u^n) times
// a rational function, with n numeric. integrate_symbolic_power_substitution.go (U = x^n, batch 24) covers
// P*F(x^n) only when mu + 1 = j*n with j an integer >= 0. This route runs after both and takes the rest: symbolic
// n with s = (mu+1)/n symbolic, negative or fractional (x^m*cosh(a+b*x^n), x^(-1-n)*..., x^(-1+n/2)*...), sums of
// sinh/cosh modes, and numeric n with a symbolic power ((e*x)^m*sinh(a+b/x^2)).

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const mpeMethod = "monomial-power-exponential"

// mpeMonomialBase reports whether base is x or c*x with c free of x.
func mpeMonomialBase(base ast.Expr, variable string) bool {
	count := 0
	for _, f := range speFactors(base, false, nil) {
		switch {
		case !containsVariable(f.e, variable) && !f.inverse:
		case !f.inverse && isVariableSymbol(f.e, variable):
			count++
		default:
			return false
		}
	}
	return count == 1
}

func isVariableSymbol(e ast.Expr, variable string) bool {
	s, ok := e.(*ast.Symbol)
	return ok && s.Name == variable
}

// mpeSplit separates the integrand into the power-monomial P (as an expression), the exponent sum mu, and the
// remaining factors W. A denominator exp(g) or B^g (B free of x) enters W as exp(-g) or B^(-g)
// (speReciprocalExponential; RUBI 2.2 line 380, x^(-1+n/2)/F^(c*x^n)); any other denominator in x declines.
func mpeSplit(e ast.Expr, variable string) (p, mu, w ast.Expr, ok bool) {
	p, w = egNum(1), egNum(1)
	for _, f := range speFactors(e, false, nil) {
		if !containsVariable(f.e, variable) {
			if f.inverse {
				w = egDiv(w, cloneExprAST(f.e))
			} else {
				w = egMul(w, cloneExprAST(f.e))
			}
			continue
		}
		if base, exponent, isPow := spePowerOf(f, variable); isPow && mpeMonomialBase(base, variable) {
			factor := ast.Expr(ast.NewPower(cloneExprAST(base), cloneExprAST(exponent)))
			p = egMul(p, factor)
			mu = egAdd(mu, cloneExprAST(exponent))
			continue
		}
		if f.inverse {
			flipped, isExp := speReciprocalExponential(f.e, variable)
			if !isExp {
				return nil, nil, nil, false
			}
			w = egMul(w, flipped)
			continue
		}
		w = egMul(w, cloneExprAST(f.e))
	}
	if mu == nil {
		mu = egNum(0)
	}
	return p, mu, w, true
}

// mpeArgument reads arg as alpha + beta*x^r with alpha, beta, r free of x.
func mpeArgument(arg ast.Expr, variable string) (alpha, beta, r ast.Expr, ok bool) {
	type term struct {
		e    ast.Expr
		sign int64
	}
	var terms []term
	var flatten func(e ast.Expr, sign int64)
	flatten = func(e ast.Expr, sign int64) {
		switch n := e.(type) {
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryAdd:
				flatten(n.Left, sign)
				flatten(n.Right, sign)
				return
			case ast.BinarySub:
				flatten(n.Left, sign)
				flatten(n.Right, -sign)
				return
			}
		case *ast.UnaryExpr:
			if n.Op == ast.UnaryMinus {
				flatten(n.Expr, -sign)
				return
			}
			if n.Op == ast.UnaryPlus {
				flatten(n.Expr, sign)
				return
			}
		}
		terms = append(terms, term{e, sign})
	}
	flatten(arg, 1)
	alpha, beta = egNum(0), egNum(0)
	rKey := ""
	for _, t := range terms {
		if !containsVariable(t.e, variable) {
			alpha = egAdd(alpha, egMul(egNum(t.sign), cloneExprAST(t.e)))
			continue
		}
		coeff, exponent := ast.Expr(egNum(t.sign)), ast.Expr(nil)
		for _, f := range speFactors(t.e, false, nil) {
			if !containsVariable(f.e, variable) {
				if f.inverse {
					coeff = egDiv(coeff, cloneExprAST(f.e))
				} else {
					coeff = egMul(coeff, cloneExprAST(f.e))
				}
				continue
			}
			base, ex, isPow := spePowerOf(f, variable)
			if !isPow || !isVariableSymbol(base, variable) || exponent != nil {
				return nil, nil, nil, false
			}
			exponent = ex
		}
		if exponent == nil {
			return nil, nil, nil, false
		}
		key := strings.TrimSpace(formatExpr(exponent))
		if lit, numeric := evalNumericRationalConstant(exponent); numeric && lit != nil {
			key = lit.RatString()
		}
		if r != nil && key != rKey {
			return nil, nil, nil, false
		}
		r, rKey = exponent, key
		beta = egAdd(beta, coeff)
	}
	if r == nil || egIsNum(r, 0) {
		return nil, nil, nil, false
	}
	return alpha, beta, r, true
}

// mpeRewrite clones w with every exp/sinh/cosh/sin/cos/constant-base-power argument alpha + beta*x^r replaced by
// alpha + beta*y, and reports r. Anything else that depends on x is a decline.
func mpeRewrite(w ast.Expr, variable, y string, r *ast.Expr) (ast.Expr, bool) {
	if !containsVariable(w, variable) {
		return cloneExprAST(w), true
	}
	swap := func(arg ast.Expr) (ast.Expr, bool) {
		alpha, beta, exponent, ok := mpeArgument(arg, variable)
		if !ok {
			return nil, false
		}
		if *r != nil && strings.TrimSpace(formatExpr(*r)) != strings.TrimSpace(formatExpr(exponent)) {
			a, okA := evalNumericRationalConstant(*r)
			b, okB := evalNumericRationalConstant(exponent)
			if !okA || !okB || a.Cmp(b) != 0 {
				return nil, false
			}
		}
		*r = exponent
		return egAdd(alpha, egMul(beta, ast.NewVar(y))), true
	}
	switch n := w.(type) {
	case *ast.UnaryExpr:
		inner, ok := mpeRewrite(n.Expr, variable, y, r)
		if !ok {
			return nil, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, true
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			return nil, false
		}
		switch strings.ToLower(n.Callee.Name) {
		case "exp", "sinh", "cosh", "sin", "cos":
			arg, ok := swap(n.Args[0])
			if !ok {
				return nil, false
			}
			return egCall(strings.ToLower(n.Callee.Name), arg), true
		}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow && !containsVariable(n.Left, variable) {
			arg, ok := swap(n.Right)
			if !ok {
				return nil, false
			}
			return ast.NewPower(cloneExprAST(n.Left), arg), true
		}
		if n.Op == ast.BinaryPow && containsVariable(n.Right, variable) {
			return nil, false
		}
		if n.Op == ast.BinaryDiv && containsVariable(n.Right, variable) {
			return nil, false
		}
		l, okL := mpeRewrite(n.Left, variable, y, r)
		rt, okR := mpeRewrite(n.Right, variable, y, r)
		if !okL || !okR {
			return nil, false
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: rt}, true
	}
	return nil, false
}

// mpeSimplifyRatio is a/b, folded to a rational literal when both are numeric, or to a small multiple j when
// a - j*b is provably zero.
func mpeSimplifyRatio(a, b ast.Expr) ast.Expr {
	if x, okA := evalNumericRationalConstant(a); okA && x != nil {
		if y, okB := evalNumericRationalConstant(b); okB && y != nil && y.Sign() != 0 {
			return egRat(new(big.Rat).Quo(x, y))
		}
	}
	for _, j := range []*big.Rat{big.NewRat(1, 1), big.NewRat(-1, 1), big.NewRat(2, 1), big.NewRat(-2, 1),
		big.NewRat(1, 2), big.NewRat(-1, 2), big.NewRat(0, 1)} {
		diff := egSub(cloneExprAST(a), egMul(egRat(j), cloneExprAST(b)))
		if radicalStringIsZero(strings.TrimSpace(formatExpr(diff))) {
			return egRat(j)
		}
	}
	return egDiv(cloneExprAST(a), cloneExprAST(b))
}

// mpeLowerOrder reports the case of the LOWER FORM of the file comment: n and mu+1 rational numbers with n > 0 and
// s = (mu+1)/n > 0. It returns s and mu+1.
func mpeLowerOrder(muPlusOne, n ast.Expr) (s, mp *big.Rat, ok bool) {
	mp, okM := evalNumericRationalConstant(muPlusOne)
	nr, okN := evalNumericRationalConstant(n)
	if !okM || !okN || mp == nil || nr == nil || nr.Sign() <= 0 || mp.Sign() <= 0 {
		return nil, nil, false
	}
	return new(big.Rat).Quo(mp, nr), mp, true
}

// monomialPowerExponentialAnswer is the theorem of the file comment summed over the modes, or "" when e is not
// of the shape or has no mode with kappa != 0.
func monomialPowerExponentialAnswer(e ast.Expr, variable string) (string, bool) {
	p, mu, w, ok := mpeSplit(e, variable)
	if !ok || !containsVariable(w, variable) {
		return "", false
	}
	const y = "mpe_y"
	var n ast.Expr
	wy, ok := mpeRewrite(w, variable, y, &n)
	if !ok || n == nil {
		return "", false
	}
	sum, ok := gtReader{t: y, wide: true, phase: true}.modes(wy)
	if !ok {
		return "", false
	}
	muPlusOne := egAdd(cloneExprAST(mu), egNum(1))
	s := mpeSimplifyRatio(muPlusOne, n)
	x := ast.NewVar(variable)
	px := egMul(cloneExprAST(p), x)
	lowerS, lowerMuPlusOne, lower := mpeLowerOrder(muPlusOne, n)
	var answer ast.Expr
	gammaTerms := 0
	for _, m := range sum.list() {
		if !m.q[2].zero() || m.n != 0 || m.k.Sign() != 0 {
			return "", false
		}
		coefficient := egMul(m.c.ast(), m.K.ast())
		phi := speScalar(m.q[0])
		var term ast.Expr
		if m.q[1].zero() {
			if radicalStringIsZero(strings.TrimSpace(formatExpr(muPlusOne))) {
				term = egMul(cloneExprAST(px), egCall("log", cloneExprAST(x)))
			} else {
				term = egDiv(cloneExprAST(px), cloneExprAST(muPlusOne))
			}
			if !m.q[0].zero() {
				term = egMul(egCall("exp", phi), term)
			}
		} else if lower {
			gammaTerms++
			w := egMul(speScalar(m.q[1]), ast.NewPower(cloneExprAST(x), cloneExprAST(n)))
			term = egMul(egRat(new(big.Rat).Inv(lowerMuPlusOne)), cloneExprAST(px))
			term = egMul(term, egCall("Hypergeometric1F1", egRat(lowerS), egRat(new(big.Rat).Add(lowerS, big.NewRat(1, 1))), w))
			if phi = rewriteNeutralElements(phi); !egIsNum(phi, 0) {
				term = egMul(egCall("exp", phi), term)
			}
		} else {
			gammaTerms++
			z := egMul(speScalar(m.q[1].scale(big.NewRat(-1, 1))), ast.NewPower(cloneExprAST(x), cloneExprAST(n)))
			term = egDiv(egNum(-1), cloneExprAST(n))
			if phi = rewriteNeutralElements(phi); !egIsNum(phi, 0) {
				term = egMul(term, egCall("exp", phi))
			}
			term = egMul(term, cloneExprAST(px))
			term = egMul(term, ast.NewPower(cloneExprAST(z), egNeg(cloneExprAST(s))))
			term = egMul(term, egCall("GAMMA", cloneExprAST(s), cloneExprAST(z)))
		}
		term = egMul(coefficient, term)
		answer = egAdd(answer, term)
	}
	if gammaTerms == 0 || answer == nil {
		return "", false
	}
	text := strings.TrimSpace(formatExpr(answer))
	if parsed, errs := parser.Parse(text); len(errs) > 0 || parsed == nil {
		return "", false
	}
	return text, true
}

// monomialPowerExponentialFallbackOutcome is the post-failure route of integrateExprPipeline. It is a leaf.
func monomialPowerExponentialFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	lower := strings.ToLower(expr)
	if !strings.Contains(lower, "exp(") && !strings.Contains(lower, "sinh(") && !strings.Contains(lower, "cosh(") &&
		!strings.Contains(lower, "sin(") && !strings.Contains(lower, "cos(") && !strings.Contains(lower, "^") {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	answer, ok := monomialPowerExponentialAnswer(parsed, variable)
	if !ok {
		// A polynomial cofactor, term by term (integrate_monomial_power_exponential_polynomial.go).
		if answer, ok = monomialPowerExponentialPolynomialAnswer(parsed, variable); !ok {
			return nil, false
		}
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "%s not certified on %q: %s (%s)\n", mpeMethod, expr, answer, ver.Details)
		}
		return nil, false
	}
	reason := "A power-monomial P times a sum of exponentials of one power x^n (sinh, cosh, sin, cos written in exponentials, " +
		"NIST Handbook 4.28.1-4.28.2, 4.14.1-4.14.2): each mode by d/dz Gamma(a,z) = -z^(a-1)*e^(-z) (NIST Handbook 8.8.13) with the locally " +
		"constant factor P*x*(-kappa*x^n)^(-s) kept (Corless-Jeffrey 1996); the answer was checked against the original " +
		"integrand. It is a special-function antiderivative, not a proof that no elementary one exists."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, mpeMethod, "Monomial Power Exponential Route", reason), true
}
