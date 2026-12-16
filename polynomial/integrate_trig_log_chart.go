package polynomial

// Products of powers of trigonometric functions of theta = alpha + beta*log(x) (theta' = beta/x, e.g.
// d*(a+b*log(c*x^n))) times powers (k*x)^q of the variable: post-failure route (RUBI batch 24, 4.7.4
// x^m*tan(d*(a+b*log(c*x^n)))^k, (e*x)^m*sin(d*(a+b*log(c*x^n)))^p, sec(a+b*log(c*x^n))^(3/2), ...).
//
// THE CHART. U = exp(2*i*theta) has U' = (2*i*beta/x) U, so U/x^(2*i*beta) is locally constant and, by
// Euler's formula (NIST Handbook 4.14.1-4.14.2), with X = exp(i*theta) = U^(1/2) as values up to a locally
// constant sign,
//
//	sin theta = (i/2) (1-U) U^(-1/2),  cos theta = (1/2) (1+U) U^(-1/2),  tan theta = i (1-U)/(1+U),
//	cot theta = -i (1+U)/(1-U),        sec theta = 2 U^(1/2)/(1+U),    csc theta = -2i U^(1/2)/(1-U),
//
// each power T^p of them equal to the matching product of powers of U, 1+U, 1-U times a locally constant unit
// (Corless-Jeffrey, The Unwinding Number, SIGSAM Bulletin 30(2) (1996), Thm 1-5, pp.30-31). The prefactor
// x^Q dx = x^(Q+1) dU/(2 i beta U), and x^(Q+1)/U^((Q+1)/(2 i beta)) is locally constant. So
//
//	f dx = kappa * U^mu (1+U)^(e+) (1-U)^(e-) dU,   mu = (Q+1)/(2 i beta) - 1 + (the U powers of the trig factors),
//
// a product of powers of the linear forms U, 1+U, 1-U: the image of integrate_trig_linear_chart.go, whose
// termAnswer gives the Gauss 2F1 (two forms) or Appell F1 (three forms) primitive, NIST 15.2.1 and 16.13.1;
// integer powers of 1+U, 1-U are expanded exactly (integrate_trig_chart_monomial_terms.go) so each term is a
// 2F1. The answer is unit * H(exp(2*i*theta)) with unit = f/(D U * image(U)), the ratio of the integrand to
// the derivative of the chart image, which has zero logarithmic derivative and is written explicitly.
//
// ACCEPTANCE. Only verifyHypergeometricAnswerByComplexAD against the ORIGINAL integrand decides. A decline is
// "not handled", never a verdict.

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// trigLogSlope returns beta = theta'*x when it is a nonzero constant over Q(params), decided exactly by the
// field builder; ok=false otherwise.
func trigLogSlope(theta ast.Expr, variable string, params []string) (ast.Expr, bool) {
	dText, err := DifferentiateString(strings.TrimSpace(formatExpr(theta)), variable)
	if err != nil {
		return nil, false
	}
	deriv, err := parseStandaloneExpr(dText)
	if err != nil || deriv == nil {
		return nil, false
	}
	bb := NewFieldBuilderWithParams(variable, params)
	betaRF, err := bb.BuildNormalized(ast.NewMul(deriv, ast.NewVariable(variable)))
	if err != nil || betaRF == nil || bb.Field == nil || len(bb.Field.Extensions) > 0 {
		return nil, false
	}
	betaRF = betaRF.Simplify()
	if betaRF.IsZero() || polyHasVariable(betaRF.Num, variable) || polyHasVariable(betaRF.Den, variable) {
		return nil, false
	}
	beta, err := parseStandaloneExpr(betaRF.String())
	if err != nil || beta == nil {
		return nil, false
	}
	known := map[string]bool{}
	for _, pn := range params {
		known[pn] = true
	}
	for _, name := range collectFreeParams(beta, variable) {
		if !known[name] {
			return nil, false
		}
	}
	return beta, true
}

// trigLogExponents are the exponents (per unit power) of U, 1+U, 1-U in each trig function of theta.
var trigLogExponents = map[string][3]*big.Rat{
	"sin": {big.NewRat(-1, 2), big.NewRat(0, 1), big.NewRat(1, 1)},
	"cos": {big.NewRat(-1, 2), big.NewRat(1, 1), big.NewRat(0, 1)},
	"tan": {big.NewRat(0, 1), big.NewRat(-1, 1), big.NewRat(1, 1)},
	"cot": {big.NewRat(0, 1), big.NewRat(1, 1), big.NewRat(-1, 1)},
	"sec": {big.NewRat(1, 2), big.NewRat(-1, 1), big.NewRat(0, 1)},
	"csc": {big.NewRat(1, 2), big.NewRat(0, 1), big.NewRat(-1, 1)},
}

// trigLogReader accumulates the exponent forms while the factors are read.
type trigLogReader struct {
	variable  string
	thetaKey  string
	theta     ast.Expr
	q         expForm // exponent of the variable in the prefactor
	mono      expForm // exponent of U from the trig factors
	plus      expForm
	minus     expForm
	hasTrig   bool
	hasPrefix bool
	// lambda is the logarithmic derivative of the exponential factors exp(L), K^L (L affine in x): the
	// second kind of the chart, theta affine, U = exp(2*i*theta) a constant multiple of exp(2*i*beta*x).
	lambda ast.Expr
	// euler records a factor p cos(theta) +- i p sin(theta) = p exp(+-i theta), a power of U^(1/2).
	euler bool
}

// readEulerSum reads p*cos(theta) + q*sin(theta) with q = +-i*p (decided by the exact zero test) as
// p*exp(+-i*theta) = p*U^(+-1/2) up to a constant (NIST Handbook 4.14.1, Euler's formula).
func (r *trigLogReader) readEulerSum(base ast.Expr, exponent expForm) bool {
	m, rest, ok := phaseShiftFlatSum(base, r.variable)
	if !ok || len(rest) > 0 {
		return false
	}
	key := sfbpKey(m.arg)
	if r.thetaKey != "" && key != r.thetaKey {
		return false
	}
	half := big.NewRat(1, 2)
	for _, sgn := range []int64{1, -1} {
		// q - sgn*i*p == 0
		diff := ast.NewSub(cloneExprAST(m.q), ast.NewMul(ast.NewMul(ast.NewInteger(big.NewInt(sgn)), ast.NewVar("i")), cloneExprAST(m.p)))
		if !radicalStringIsZero(strings.TrimSpace(formatExpr(diff))) {
			continue
		}
		prod, okP := trigChartFormProduct(newExpForm(new(big.Rat).Mul(half, big.NewRat(sgn, 1))), exponent)
		if !okP {
			return false
		}
		r.thetaKey, r.theta, r.hasTrig, r.euler = key, m.arg, true, true
		r.mono = r.mono.plus(prod)
		return true
	}
	return false
}

// readExponential reads exp(L)^e or (K^L)^e with K free of x and L' free of x, adding e*L'*log K to lambda.
func (r *trigLogReader) readExponential(base ast.Expr, exponent expForm) bool {
	var arg, logK ast.Expr
	switch b := base.(type) {
	case *ast.CallExpr:
		if b.Callee == nil || !strings.EqualFold(b.Callee.Name, "exp") || len(b.Args) != 1 {
			return false
		}
		arg = b.Args[0]
	case *ast.BinaryExpr:
		if b.Op != ast.BinaryPow || exprDependsOnVariable(b.Left, r.variable) || !exprDependsOnVariable(b.Right, r.variable) {
			return false
		}
		arg, logK = b.Right, ast.NewCall("log", cloneExprAST(b.Left))
	default:
		return false
	}
	dText, err := DifferentiateString(strings.TrimSpace(formatExpr(arg)), r.variable)
	if err != nil {
		return false
	}
	d, err := parseStandaloneExpr(dText)
	if err != nil || d == nil || exprDependsOnVariable(d, r.variable) {
		return false
	}
	term := ast.Expr(ast.NewMul(exponent.expr(), d))
	if logK != nil {
		term = ast.NewMul(term, logK)
	}
	if r.lambda == nil {
		r.lambda = term
	} else {
		r.lambda = ast.NewAdd(r.lambda, term)
	}
	return true
}

// readFactor reads base^exponent: a power of the (scaled) variable, a trig function of theta, or a product
// or quotient of such pieces with the same exponent (k*sin)^p = k^p sin^p up to a locally constant unit.
func (r *trigLogReader) readFactor(base ast.Expr, exponent expForm) bool {
	if !exprDependsOnVariable(base, r.variable) {
		return true
	}
	if trigChartIsScaledVariable(base, r.variable) {
		r.q, r.hasPrefix = r.q.plus(exponent), true
		return true
	}
	if r.readExponential(base, exponent) {
		return true
	}
	if r.readEulerSum(base, exponent) {
		return true
	}
	if call, ok := base.(*ast.CallExpr); ok && call.Callee != nil && len(call.Args) == 1 {
		name := strings.ToLower(call.Callee.Name)
		ex, isTrig := trigLogExponents[name]
		if !isTrig {
			return false
		}
		key := sfbpKey(call.Args[0])
		if r.thetaKey != "" && key != r.thetaKey {
			return false
		}
		r.thetaKey, r.theta, r.hasTrig = key, call.Args[0], true
		for i, acc := range []*expForm{&r.mono, &r.plus, &r.minus} {
			prod, ok := trigChartFormProduct(newExpForm(ex[i]), exponent)
			if !ok {
				return false
			}
			*acc = acc.plus(prod)
		}
		return true
	}
	if bin, ok := base.(*ast.BinaryExpr); ok {
		switch bin.Op {
		case ast.BinaryMul:
			return r.readFactor(bin.Left, exponent) && r.readFactor(bin.Right, exponent)
		case ast.BinaryDiv:
			return r.readFactor(bin.Left, exponent) && r.readFactor(bin.Right, exponent.neg())
		case ast.BinaryPow:
			if exprDependsOnVariable(bin.Right, r.variable) {
				return false
			}
			inner, ok := parseExpForm(bin.Right)
			if !ok {
				return false
			}
			prod, ok := trigChartFormProduct(inner, exponent)
			if !ok {
				return false
			}
			return r.readFactor(bin.Left, prod)
		}
	}
	return false
}

// trigLogChartAnswer returns the candidate antiderivative, or ok=false.
func trigLogChartAnswer(parsed ast.Expr, variable string, params []string) (string, bool) {
	r := &trigLogReader{variable: variable, q: newExpForm(nil), mono: newExpForm(nil), plus: newExpForm(nil), minus: newExpForm(nil)}
	nums, dens, _ := collectMulFactors(parsed)
	for side, factors := range [][]ast.Expr{nums, dens} {
		for _, f := range factors {
			if !exprDependsOnVariable(f, variable) {
				continue
			}
			base, exponent, ok := trigChartPeel(f, variable)
			if !ok {
				return "", false
			}
			if pow, isPow := f.(*ast.BinaryExpr); isPow && pow.Op == ast.BinaryPow && exprDependsOnVariable(pow.Right, variable) {
				base, exponent = f, newExpForm(big.NewRat(1, 1)) // K^L: an exponential factor
			}
			if side == 1 {
				exponent = exponent.neg()
			}
			if !r.readFactor(base, exponent) {
				return "", false
			}
		}
	}
	if !r.hasTrig {
		return "", false
	}
	i := trigEulerImaginaryUnit
	var beta, thetaPrime, rate ast.Expr
	if r.lambda == nil && r.euler && !r.hasPrefix {
		// theta affine with an Euler factor and no other prefactor: the exponential kind at rate 0
		r.lambda = ast.NewInteger(big.NewInt(0))
	}
	if r.lambda != nil {
		// exponential kind: theta' = beta constant, f dx = kappa U^(lambda/(2 i beta)) dU/(2 i beta U)
		if r.hasPrefix {
			return "", false
		}
		dText, err := DifferentiateString(strings.TrimSpace(formatExpr(r.theta)), variable)
		if err != nil {
			return "", false
		}
		b, err := parseStandaloneExpr(dText)
		if err != nil || b == nil || exprDependsOnVariable(b, variable) {
			return "", false
		}
		beta, thetaPrime, rate = b, cloneExprAST(b), r.lambda
	} else {
		// logarithmic kind: theta' = beta/x, f dx = kappa U^((Q+1)/(2 i beta)) dU/(2 i beta U)
		b, ok := trigLogSlope(r.theta, variable, params)
		if !ok {
			return "", false
		}
		beta, thetaPrime, rate = b, ast.NewDiv(cloneExprAST(b), ast.NewVariable(variable)), r.q.plusConst(big.NewRat(1, 1)).expr()
	}
	// mu = rate/(2 i beta) - 1 + mono = -i rate/(2 beta) - 1 + mono
	twoBeta := ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), cloneExprAST(beta))
	sigmaAST := ast.NewDiv(ast.NewMul(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: i()}, rate), twoBeta)
	sigma, ok := parseExpForm(sigmaAST)
	if !ok {
		return "", false
	}
	mu := sigma.plusConst(big.NewRat(-1, 1)).plus(r.mono)
	in := &trigChartIntegrand{plus: r.plus, minus: r.minus, monoExp: newExpForm(nil), cofactor: []sicfCoef{sicfInt(1)}}
	monoForm := &trigChartLinear{lambda: sicfInt(0), mu: sicfInt(1), exp: mu}
	_, plusInt := trigChartSmallInt(r.plus)
	_, minusInt := trigChartSmallInt(r.minus)
	if plusInt && minusInt {
		in.mono = monoForm // integer powers of 1+U, 1-U: expanded, each term a 2F1
	} else {
		in.extra = monoForm
	}
	uName := freshVariableName("U", parsed)
	uSym := ast.NewVar(uName)
	var total ast.Expr
	for _, t := range in.terms() {
		primitive, ok := in.termAnswer(t, uSym)
		if !ok {
			return "", false
		}
		coef, ok := trigChartParse(t.coef)
		if !ok {
			return "", false
		}
		piece := ast.Expr(primitive)
		if !t.coef.isOne() {
			piece = ast.NewMul(coef, primitive)
		}
		if total == nil {
			total = piece
		} else {
			total = ast.NewAdd(total, piece)
		}
	}
	if total == nil {
		return "", false
	}
	image, ok := in.image(uSym)
	if !ok {
		return "", false
	}
	uOfX := ast.NewCall("exp", ast.NewMul(ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), i()), cloneExprAST(r.theta)))
	// D U = 2 i theta' U
	derivative := ast.NewMul(ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), i()),
		ast.NewMul(thetaPrime, cloneExprAST(uOfX)))
	unit := ast.NewDiv(cloneExprAST(parsed), ast.NewMul(derivative, substituteSymbolAST(image, uName, cloneExprAST(uOfX))))
	primitive := ast.NewMul(unit, substituteSymbolAST(total, uName, cloneExprAST(uOfX)))
	return formatExpr(rewriteNeutralElements(primitive)), true
}

// trigLogChartTermAnswer answers one term of the linear split with the three charts of this route.
func trigLogChartTermAnswer(term, variable string, params []string) (string, bool) {
	parsed, errs := parser.Parse(term)
	if len(errs) > 0 || parsed == nil || !containsTrigCall(parsed) {
		return "", false
	}
	if a, ok := trigLogChartAnswer(parsed, variable, params); ok {
		return a, true
	}
	if a, ok := trigEulerSplitAnswer(parsed, variable, params); ok {
		return a, true
	}
	return trigHalfAngleShiftAnswer(parsed, variable, params)
}

// trigLogChartFallbackOutcome is the post-failure route of integrateExprPipeline.
func trigLogChartFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !containsTrigCall(parsed) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	answer, ok := func() (a string, ok bool) {
		defer func() {
			if rec := recover(); rec != nil {
				a, ok = "", false
			}
		}()
		if a, ok := trigLogChartAnswer(parsed, variable, params); ok {
			return a, true
		}
		// two affine arguments, one only in a polynomial in sin, cos: Euler expansion of that part
		// (integrate_trig_euler_split.go)
		if a, ok := trigEulerSplitAnswer(parsed, variable, params); ok {
			return a, true
		}
		// k*(1 +- sin t), k*(1 +- cos t) as 2k cos(psi)^2, 2k sin(psi)^2 (integrate_trig_euler_split.go)
		if a, ok := trigHalfAngleShiftAnswer(parsed, variable, params); ok {
			return a, true
		}
		// Linearity over a sum factor of the numerator (Ferratica-b20d5; RUBI Timofeev lines 556, 559:
		// e^x*(1+sin(x))/(1-cos(x))): each term is a product the charts above read, the sum is not. The
		// total is certified against the original integrand below like every other answer.
		return integrateByLinearTerms(parsed, variable, func(term string) (string, bool) {
			return trigLogChartTermAnswer(term, variable, params)
		})
	}()
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "trig-log-chart not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	reason := "Special-function antiderivative (NOT a proof that no elementary antiderivative exists): theta' = beta/x, so " +
		"U = exp(2*i*theta) is a constant multiple of x^(2*i*beta); by Euler's formula (NIST Handbook 4.14.1-4.14.2) every trig power " +
		"is a product of powers of U, 1+U, 1-U up to a locally constant unit (Corless-Jeffrey, The Unwinding Number, Thm 1 p.30), and " +
		"the image is integrated by NIST 15.2.1 / 16.13.1 differentiated termwise. The answer was checked against the original " +
		"integrand by branch-aware complex-AD differentiation."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "trig-log-chart", "Trigonometric Chart of a Logarithm", reason), true
}
