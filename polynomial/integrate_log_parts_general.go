package polynomial

// Integration by parts onto a logarithm, WIDENED (RUBI batch 22, round 2, family F1). The narrow route
// integrate_log_linear_power_by_parts.go takes W*(A+B*log(arg)) with W one power of a linear form and arg
// = c*(d+e*x)^p, or c*(d+e*x^k)^p with an integer k. This route reads the same integrand, with more
// general parts, and is a post-failure fallback for the outermost request only:
//
//   - the weight W is a power of one linear form alpha+beta*x (symbolic or rational exponent m, in the
//     numerator or the denominator, or absent: W = 1), or, for the polynomial case below, an integer
//     power of a linear form;
//   - the argument arg = c * prod_j base_j^(e_j) is read through nested powers (c*(d*(e+f*x)^p)^q has the
//     single pole base e+f*x with exponent q*p), every base being a linear form, a quadratic, or a
//     binomial a+b*x^k with an integer k.
//
// With P = lin^(m+1)/(beta*(m+1)) (D P = W exactly, principal powers) and L = log(arg), kept AS WRITTEN
// (log(c*base^p) = log c + p*log base only up to a locally constant term, so L is an opaque u with
// D u = D(arg)/arg, the same value for every branch: Corless-Jeffrey, The Unwinding Number, SIGSAM
// Bulletin 30(2) (1996), Thm 1):
//
//	int W (A + B L) dx = A*P + B*( P*L - int P * (D arg/arg) dx ).
//
// THE REMAINDER, ROOTS FORM. D arg/arg = sum_i rho_i/(x - r_i), the r_i the roots of the bases (a quadratic
// has two, with sqrt(b^2-4ac); a+b*x^k has the k roots rho*exp(2*pi*I*j/k) of x^k = -a/b, and a+b/x^j the j
// roots of x^j = -b/a plus the pole 0 with residue -j) and rho_i the exponent of the base the root belongs
// to. With U = lin and w = alpha + beta*r (so x - r = (U - w)/beta),
//
//	int lin^s/(x - r) dx = int U^s/(U - w) dU = -U^(s+1)/(w*(s+1)) * 2F1(s+1, 1; s+2; U/w)   (w != 0),
//
// because d/dU of the right side is U^s/(1 - U/w) * (-1/w) = U^s/(U - w): the termwise identity
// d/dz [z^a/a * 2F1(a, b; a+1; z)] = z^(a-1) (1-z)^(-b) from NIST Handbook 15.2.1 and 15.4.6 (the same
// telescoping as integrate_binomial_hypergeometric.go) with b = 1; for w = 0 it is U^s/s. The remainder is
// rho_i/(beta*s) times that, summed over the roots.
//
// THE REMAINDER, BINOMIAL FORM. For arg = c*(d + e*W^k)^q with W = u0 + u1*x linear and k symbolic or
// rational, D arg/arg = q*e*k*u1*W^(k-1)/(d + e*W^k), and for a weight that is a polynomial P(x) = sum c_t W^t
// (x = (W - u0)/u1; a weight W^m of a monomial in x itself is kept as unit * x^s, see lpgMonomial):
//
//	int W^(t+k-1)/(d + e*W^k) dW = W^(t+k)/(d*(t+k)) * 2F1(sigma, 1; sigma+1; -(e/d) W^k),  sigma = (t+k)/k,
//
// (substitute v = W^k, NIST 15.2.1, 15.4.6). Every answer is certified against the original integrand by
// verifyHypergeometricAnswerByComplexAD before it is returned.

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// lpgMaxRootCount bounds the number of poles a base may contribute (a cost guard, not mathematics).
const lpgMaxRootCount = 6

// lpgPole is one simple pole of D arg/arg: residue/(x - root). A nil root is the pole x = 0.
type lpgPole struct {
	root, residue ast.Expr
}

// lpgWeight is the weight W = lin^m, lin = alpha + beta*x (alpha nil for lin = beta*x).
type lpgWeight struct {
	lin         ast.Expr
	alpha, beta ast.Expr
	m           expForm
	absent      bool
}

// lpgIntegrand is the parsed integrand K * W * (A + B*log(arg)).
type lpgIntegrand struct {
	A, B   ast.Expr
	logArg ast.Expr
	call   *ast.CallExpr
	weight lpgWeight
}

func lpgLit(n int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(n, 1)) }

// lpgRead splits the integrand into constants, one weight and one factor A + B*log(arg).
func lpgRead(expr ast.Expr, variable string) (*lpgIntegrand, bool) {
	nums, dens, _ := collectMulFactors(expr)
	in := &lpgIntegrand{weight: lpgWeight{m: newExpForm(nil), absent: true}}
	var consts []ast.Expr
	var logFactor ast.Expr
	for side, factors := range [][]ast.Expr{nums, dens} {
		for _, f := range factors {
			if !exprDependsOnVariable(f, variable) {
				if side == 1 {
					f = ast.NewDiv(lpgLit(1), f)
				}
				consts = append(consts, f)
				continue
			}
			if side == 0 && logFactor == nil && strings.Contains(strings.ToLower(formatExpr(f)), "log(") {
				logFactor = f
				continue
			}
			if !in.weight.add(f, side == 1, variable) {
				return nil, false
			}
		}
	}
	if logFactor == nil {
		return nil, false
	}
	a, b, call, ok := logPartsSplit(logFactor, variable)
	if !ok {
		return nil, false
	}
	k := lpgLit(1)
	if len(consts) > 0 {
		k = multiplyExprs(consts)
	}
	in.A, in.B = ast.NewMul(cloneExprAST(k), a), ast.NewMul(k, b)
	in.call, in.logArg = call, call.Args[0]
	return in, in.weight.finish(variable)
}

// add folds one factor (a power of a linear form) into the weight; the same base text is required.
func (w *lpgWeight) add(f ast.Expr, denominator bool, variable string) bool {
	base, rat, sym, ok := peelRadicalFactor(f, variable)
	if !ok {
		return false
	}
	e, ok := peeledExpForm(rat, sym)
	if !ok {
		return false
	}
	if denominator {
		e = e.neg()
	}
	if !w.absent && formatExpr(base) != formatExpr(w.lin) {
		return false
	}
	if w.absent {
		w.lin, w.absent = base, false
	}
	w.m = w.m.plus(e)
	return true
}

// finish reads lin as alpha + beta*x; an absent weight is W = 1 with lin = x.
func (w *lpgWeight) finish(variable string) bool {
	if w.absent {
		w.lin, w.alpha, w.beta, w.m = ast.NewVar(variable), nil, lpgLit(1), newExpForm(nil)
		return true
	}
	if isSymbolNamed(w.lin, variable) {
		w.alpha, w.beta = nil, lpgLit(1)
		return true
	}
	poly, ok := parseXPolynomial(w.lin, variable)
	if !ok || poly.deg != 1 {
		return false
	}
	w.beta = poly.coef[1]
	if !isZeroASTLit(orLiteralZero(poly.coef[0])) {
		w.alpha = poly.coef[0]
	}
	return true
}

// lpgPoles reads arg = c * prod base^exp as a sum of simple poles; binomial is set instead when a single
// base is d + e*W^k with k not an integer (or symbolic).
func lpgPoles(arg ast.Expr, variable string) (poles []lpgPole, binom *lpgBinomial, ok bool) {
	var collect func(e ast.Expr, exp ast.Expr) bool
	collect = func(e ast.Expr, exp ast.Expr) bool {
		for _, g := range flattenMulFactors(e) {
			if !exprDependsOnVariable(g, variable) {
				continue
			}
			switch n := g.(type) {
			case *ast.BinaryExpr:
				if n.Op == ast.BinaryPow && !exprDependsOnVariable(n.Right, variable) {
					if !collect(n.Left, ast.NewMul(cloneExprAST(exp), cloneExprAST(n.Right))) {
						return false
					}
					continue
				}
			case *ast.CallExpr:
				if n.Callee != nil && strings.ToLower(n.Callee.Name) == "sqrt" && len(n.Args) == 1 {
					half := ast.NewNumberLiteral(big.NewRat(1, 2))
					if !collect(n.Args[0], ast.NewMul(cloneExprAST(exp), half)) {
						return false
					}
					continue
				}
			}
			ps, b, okBase := lpgBasePoles(g, exp, variable)
			if !okBase {
				return false
			}
			if b != nil {
				if binom != nil {
					return false
				}
				binom = b
			}
			poles = append(poles, ps...)
		}
		return true
	}
	if !collect(arg, lpgLit(1)) {
		return nil, nil, false
	}
	if binom != nil && len(poles) > 0 {
		return nil, nil, false
	}
	return poles, binom, len(poles) > 0 || binom != nil
}

// lpgQuadraticPoles returns the poles of a linear or quadratic base a0 + a1*x + a2*x^2 (nil coefficients
// are absent, i.e. zero).
func lpgQuadraticPoles(poly *xPolynomial, exp ast.Expr) []lpgPole {
	a0, a1 := poly.coef[0], poly.coef[1]
	if poly.deg == 1 {
		if a0 == nil {
			return []lpgPole{{nil, exp}}
		}
		return []lpgPole{{ast.NewDiv(negateExprAST(cloneExprAST(a0)), cloneExprAST(a1)), exp}}
	}
	a2 := poly.coef[2]
	switch {
	case a0 == nil && a1 == nil: // a2*x^2: a double pole at 0
		return []lpgPole{{nil, ast.NewMul(lpgLit(2), cloneExprAST(exp))}}
	case a0 == nil: // x*(a1 + a2*x)
		return []lpgPole{{nil, cloneExprAST(exp)}, {ast.NewDiv(negateExprAST(cloneExprAST(a1)), cloneExprAST(a2)), cloneExprAST(exp)}}
	}
	disc := ast.Expr(ast.NewMul(lpgLit(-4), ast.NewMul(cloneExprAST(a0), cloneExprAST(a2))))
	var neg ast.Expr
	if a1 != nil {
		disc = ast.NewSub(ast.NewPower(cloneExprAST(a1), lpgLit(2)), ast.NewMul(lpgLit(4), ast.NewMul(cloneExprAST(a0), cloneExprAST(a2))))
		neg = negateExprAST(cloneExprAST(a1))
	}
	sq := ast.NewCall("sqrt", disc)
	var out []lpgPole
	for _, sign := range []int64{1, -1} {
		num := ast.Expr(ast.NewMul(lpgLit(sign), cloneExprAST(sq)))
		if neg != nil {
			num = ast.NewAdd(cloneExprAST(neg), num)
		}
		out = append(out, lpgPole{ast.NewDiv(num, ast.NewMul(lpgLit(2), cloneExprAST(a2))), cloneExprAST(exp)})
	}
	return out
}

// lpgBasePoles reads one base g (with its exponent) as poles, or as a symbolic binomial.
func lpgBasePoles(g, exp ast.Expr, variable string) ([]lpgPole, *lpgBinomial, bool) {
	if isSymbolNamed(g, variable) {
		return []lpgPole{{nil, exp}}, nil, true
	}
	if poly, ok := parseXPolynomial(g, variable); ok && poly.deg <= 2 {
		return lpgQuadraticPoles(poly, exp), nil, true
	}
	if b, ok := lpgParseBinomial(g, exp, variable); ok {
		if ps, okRoots := b.integerPoles(exp); okRoots {
			return ps, nil, true
		}
		return nil, b, true
	}
	return nil, nil, false
}

// lpgRemainderRoots is int P * sum_i rho_i/(x-r_i) dx for P = lin^s/(beta*s), as a sum of 2F1 terms.
func lpgRemainderRoots(w lpgWeight, s expForm, poles []lpgPole) (ast.Expr, bool) {
	s1 := s.plusConst(big.NewRat(1, 1))
	if s.isZero() || s1.isNonpositiveInteger() || len(poles) == 0 {
		return nil, false
	}
	U := cloneExprAST(w.lin)
	alpha := orLiteralZero(w.alpha)
	var sum ast.Expr
	for _, p := range poles {
		var term ast.Expr
		root := p.root
		wi := ast.Expr(cloneExprAST(alpha))
		if root != nil {
			wi = ast.NewAdd(cloneExprAST(alpha), ast.NewMul(cloneExprAST(w.beta), cloneExprAST(root)))
		}
		if root == nil && w.alpha == nil {
			term = ast.NewDiv(ast.NewPower(cloneExprAST(U), s.expr()), s.expr()) // int U^(s-1) dU
		} else {
			f2 := ast.NewCall("Hypergeometric2F1", s1.expr(), lpgLit(1), s1.plusConst(big.NewRat(1, 1)).expr(),
				ast.NewDiv(cloneExprAST(U), cloneExprAST(wi)))
			term = negateExprAST(ast.NewDiv(ast.NewMul(ast.NewPower(cloneExprAST(U), s1.expr()), f2), ast.NewMul(wi, s1.expr())))
		}
		term = ast.NewMul(cloneExprAST(p.residue), term)
		if sum == nil {
			sum = term
		} else {
			sum = ast.NewAdd(sum, term)
		}
	}
	return ast.NewDiv(sum, ast.NewMul(cloneExprAST(w.beta), s.expr())), true
}

// lpgAssemble is A*P + B*(P*L - Rem), P = lin^s/(beta*s).
func lpgAssemble(in *lpgIntegrand, s expForm, rem ast.Expr) ast.Expr {
	P := ast.NewDiv(ast.NewPower(cloneExprAST(in.weight.lin), s.expr()), ast.NewMul(cloneExprAST(in.weight.beta), s.expr()))
	boundary := ast.NewAdd(ast.NewMul(cloneExprAST(in.A), cloneExprAST(P)),
		ast.NewMul(cloneExprAST(in.B), ast.NewMul(cloneExprAST(P), cloneExprAST(in.call))))
	return ast.NewSub(boundary, ast.NewMul(cloneExprAST(in.B), rem))
}

// lpgAnswer builds the antiderivative text, or declines.
func lpgAnswer(expr ast.Expr, variable string) (string, bool) {
	in, ok := lpgRead(expr, variable)
	if !ok {
		return "", false
	}
	poles, binom, ok := lpgPoles(in.logArg, variable)
	if !ok {
		return "", false
	}
	s := in.weight.m.plusConst(big.NewRat(1, 1))
	var rem ast.Expr
	if binom == nil {
		rem, ok = lpgRemainderRoots(in.weight, s, poles)
		if !ok {
			return "", false
		}
		return formatExpr(rewriteNeutralElements(lpgAssemble(in, s, rem))), true
	}
	return lpgBinomialAnswer(in, binom, s, variable)
}

// lpgFallbackOutcome is the post-failure route: the outermost request only, after the rewrite routes.
func lpgFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
		return nil, false
	}
	if !strings.Contains(strings.ToLower(expr), "log(") {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	answer, ok := lpgRun(parsed, variable)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "log-parts-general not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	reason := "Integration by parts onto the user's logarithm, kept as written: int W (A+B*log(arg)) = A*P + B*(P*log(arg) - int P*(D arg/arg)), " +
		"P the antiderivative of the power W of a linear form. D arg/arg is a sum of simple poles (roots of the bases) or a binomial in a power of a linear form, " +
		"and each remainder is a Gauss 2F1 (NIST Handbook 15.2.1, 15.4.6, termwise telescoping). The answer was checked against the original integrand by " +
		"branch-aware complex-AD differentiation at two parameter sets."
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "log-parts-general", "Logarithm by Parts (general bases)", reason), true
}

func lpgRun(parsed ast.Expr, variable string) (answer string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			answer, ok = "", false
		}
	}()
	return lpgAnswer(parsed, variable)
}
