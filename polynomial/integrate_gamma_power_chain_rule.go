package polynomial

// Powers of the Gamma function by the chain rule (Ferratica-at9jm.3, RUBI batch 18, 8.6):
//
//	GAMMA(a+b*x)^n*Psi(0,a+b*x)  ->  GAMMA(a+b*x)^n/(b*n),
//	Factorial(a+b*x)^n*Psi(0,1+a+b*x)  ->  Factorial(a+b*x)^n/(b*n).
//
// THEOREM. psi = Gamma'/Gamma (NIST Handbook 5.2.2), so for a constant p
//
//	D Gamma(u)^p = p*Gamma(u)^p*psi(u)*D(u),
//
// with the principal power, whose derivative is p*z^(p-1)*D(z) off its cut, and z^(p-1)*z = z^p is an identity
// of values. Factorial(z) = Gamma(1+z): n! = Gamma(n+1) (NIST 5.4.1), which is Mathematica's (and RUBI's)
// definition of Factorial off the integers, so D Factorial(z)^p = p*Factorial(z)^p*psi(1+z)*D(z). Hence a term
// kappa*G^p*psi(v)*D(v), with G = Gamma(v) or G = Factorial(v-1), kappa free of x and p != 0, has the
// antiderivative kappa*G^p/p. The chain rule is the whole of the step (Bronstein, Symbolic Integration I,
// section 3.2); p may be symbolic, as RUBI's n is.
//
// READING. Each additive term is split into multiplicative factors. The factors G^e of ONE call G (e free of
// x, e = 1 for the bare call, negated in a denominator) give p = sum e; the rest must be kappa*psi(v)*D(v),
// tested exactly by itsTidy with the calls opaque. psi(v), digamma(v), PolyGamma(0, v) and Psi(0, v) are one
// function (NIST 5.2.2, 5.15) and every argument is compared after itsTidy. A term of any other shape, p = 0
// (that is psi(v)*D(v), whose primitive lnGamma the by-parts route writes) or two different calls decline.
//
// ACCEPTANCE. Only the branch-aware complex-AD certificate of the assembled answer against the ORIGINAL
// integrand decides (verifyHypergeometricAnswerByComplexAD; Gamma and Factorial in special_function_cdeval.go).
// A POST-FAILURE fallback, so it never replaces an answer: the core reads Gamma of the variable as an error
// ("Gamma argument must lie in Const(K)", "unsupported function Factorial"), which the chain then answers.

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const gpcrMaxTerms = 16 // additive terms of one integrand

// gpcrEngine carries one request.
type gpcrEngine struct {
	variable string
	params   []string
}

// canon prints an argument one way (itsTidy), so that 1+(a+b*x) and a+b*x+1 compare equal.
func (g *gpcrEngine) canon(e ast.Expr) ast.Expr {
	if !containsVariable(e, g.variable) {
		return e
	}
	text, ok := itsTidy(e, g.variable, g.params)
	if !ok {
		return e
	}
	parsed, okP := sfbpParse(text)
	if !okP {
		return e
	}
	return parsed
}

// normalize writes every digamma of the variable as Psi(0, v) with v canonical.
func (g *gpcrEngine) normalize(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: g.normalize(n.Left), Right: g.normalize(n.Right)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: g.normalize(n.Expr)}
	case *ast.CallExpr:
		if n.Callee == nil {
			return e
		}
		name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
		switch {
		case len(n.Args) == 1 && (name == "digamma" || name == "psi") && containsVariable(n.Args[0], g.variable):
			return ast.NewCall("Psi", sfbpZero(), g.canon(n.Args[0]))
		case len(n.Args) == 2 && (name == "psi" || name == "polygamma") && containsVariable(n.Args[1], g.variable):
			if r, ok := evalNumericRationalConstant(n.Args[0]); ok && r.Sign() == 0 {
				return ast.NewCall("Psi", sfbpZero(), g.canon(n.Args[1]))
			}
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = g.normalize(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// gpcrGammaCall reads G = Gamma(v) or Factorial(z) of the variable and returns the argument v of the
// digamma in D(G) = G*psi(v)*D(v): v = z+1 for Factorial (NIST 5.4.1).
func (g *gpcrEngine) gammaCall(e ast.Expr) (psiArg ast.Expr, ok bool) {
	c, isCall := e.(*ast.CallExpr)
	if !isCall || c.Callee == nil || len(c.Args) != 1 || !containsVariable(c.Args[0], g.variable) {
		return nil, false
	}
	switch strings.ToLower(strings.TrimSpace(c.Callee.Name)) {
	case "gamma":
		return g.canon(c.Args[0]), true
	case "factorial":
		return g.canon(ast.NewAdd(cloneExprAST(c.Args[0]), sfbpOne())), true
	}
	return nil, false
}

// gpcrFactors flattens a product into numerator and denominator factors.
func gpcrFactors(e ast.Expr, num, den *[]ast.Expr, inverted bool) {
	push := func(f ast.Expr, inv bool) {
		if inv {
			*den = append(*den, f)
		} else {
			*num = append(*num, f)
		}
	}
	switch n := e.(type) {
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			gpcrFactors(n.Left, num, den, inverted)
			gpcrFactors(n.Right, num, den, inverted)
			return
		case ast.BinaryDiv:
			gpcrFactors(n.Left, num, den, inverted)
			gpcrFactors(n.Right, num, den, !inverted)
			return
		}
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			push(ast.NewNumberLiteral(big.NewRat(-1, 1)), inverted)
			gpcrFactors(n.Expr, num, den, inverted)
			return
		}
	}
	push(e, inverted)
}

// gpcrAdditiveTerms lists the additive terms of e with their signs.
func gpcrAdditiveTerms(e ast.Expr) []ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd:
			return append(gpcrAdditiveTerms(n.Left), gpcrAdditiveTerms(n.Right)...)
		case ast.BinarySub:
			out := gpcrAdditiveTerms(n.Left)
			for _, t := range gpcrAdditiveTerms(n.Right) {
				out = append(out, sfbpNegate(t))
			}
			return out
		}
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			var out []ast.Expr
			for _, t := range gpcrAdditiveTerms(n.Expr) {
				out = append(out, sfbpNegate(t))
			}
			return out
		}
	}
	return []ast.Expr{e}
}

// term returns kappa*G^p/p for one term kappa*G^p*psi(v)*D(v), or ok=false.
func (g *gpcrEngine) term(t ast.Expr) (ast.Expr, bool) {
	var num, den []ast.Expr
	gpcrFactors(t, &num, &den, false)
	var call ast.Expr // the first factor's call, as written: the answer prints it
	var callKey string
	var psiArg ast.Expr
	var power ast.Expr
	rest := []ast.Expr{}
	restDen := []ast.Expr{}
	read := func(f ast.Expr, inverted bool) bool {
		base, exponent := f, ast.Expr(sfbpOne())
		if b, isPow := f.(*ast.BinaryExpr); isPow && b.Op == ast.BinaryPow {
			base, exponent = b.Left, b.Right
		}
		v, isGamma := g.gammaCall(base)
		if !isGamma || containsVariable(exponent, g.variable) {
			if inverted {
				restDen = append(restDen, f)
			} else {
				rest = append(rest, f)
			}
			return true
		}
		key := sfbpKey(base)
		if call == nil {
			call, callKey, psiArg = base, key, v
		} else if key != callKey {
			return false // two different calls
		}
		e := cloneExprAST(exponent)
		if inverted {
			e = sfbpNegate(e)
		}
		power = sfbpAdd(power, e)
		return true
	}
	for _, f := range num {
		if !read(f, false) {
			return nil, false
		}
	}
	for _, f := range den {
		if !read(f, true) {
			return nil, false
		}
	}
	if call == nil {
		return nil, false
	}
	p := sfbpCanonicalOrder(power)
	if sfbpIsZero(p) {
		return nil, false
	}
	dv, okD := sfbpParse(computeDerivative(psiArg, g.variable))
	if !okD {
		return nil, false
	}
	// kappa = rest/(psi(v)*D(v)) must be free of the variable.
	restExpr := ast.Expr(sfbpOne())
	for _, f := range rest {
		restExpr = ast.NewMul(restExpr, cloneExprAST(f))
	}
	for _, f := range restDen {
		restExpr = ast.NewDiv(restExpr, cloneExprAST(f))
	}
	ratio := ast.NewDiv(restExpr, ast.NewMul(ast.NewCall("Psi", sfbpZero(), cloneExprAST(psiArg)), dv))
	kappaText, okK := itsTidy(ratio, g.variable, g.params)
	if !okK {
		return nil, false
	}
	kappa, okP := sfbpParse(kappaText)
	if !okP || containsVariable(kappa, g.variable) {
		return nil, false
	}
	return ast.NewDiv(ast.NewMul(kappa, ast.NewPower(cloneExprAST(call), cloneExprAST(p))), cloneExprAST(p)), true
}

// answer integrates every term, or ok=false.
func (g *gpcrEngine) answer(e ast.Expr) (string, bool) {
	terms := gpcrAdditiveTerms(g.normalize(e))
	if len(terms) == 0 || len(terms) > gpcrMaxTerms {
		return "", false
	}
	var sum ast.Expr
	for _, t := range terms {
		piece, ok := g.term(t)
		if !ok {
			return "", false
		}
		sum = sfbpAdd(sum, piece)
	}
	raw := sfbpKey(sum)
	if text, ok := itsTidy(sum, g.variable, g.params); ok && len(text) <= len(raw) {
		return text, true
	}
	return raw, true
}

// gpcrHasGammaCall reports a call Gamma(v) or Factorial(z) of the variable: the shape test of the route.
func gpcrHasGammaCall(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		return gpcrHasGammaCall(n.Left, variable) || gpcrHasGammaCall(n.Right, variable)
	case *ast.UnaryExpr:
		return gpcrHasGammaCall(n.Expr, variable)
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 && containsVariable(n.Args[0], variable) {
			switch strings.ToLower(strings.TrimSpace(n.Callee.Name)) {
			case "gamma", "factorial":
				return true
			}
		}
		for _, a := range n.Args {
			if gpcrHasGammaCall(a, variable) {
				return true
			}
		}
	}
	return false
}

// gammaPowerChainRuleFallbackOutcome is the post-failure route of integrateExprPipeline. See the file comment.
func gammaPowerChainRuleFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	if !strings.Contains(strings.ToLower(expr), "gamma(") && !strings.Contains(strings.ToLower(expr), "factorial(") {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !gpcrHasGammaCall(parsed, variable) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	engine := &gpcrEngine{variable: variable, params: params}
	answer, ok := engine.answer(parsed)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "gamma-power-chain-rule not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	reason := "Chain rule for a power of the Gamma function: D Gamma(u)^p = p*Gamma(u)^p*psi(u)*D(u) (NIST Handbook 5.2.2), " +
		"with Factorial(z) = Gamma(1+z) (NIST 5.4.1); the answer was certified by branch-aware complex AD against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "gamma-power-chain-rule", "Chain Rule for a Power of the Gamma Function", reason), true
}
