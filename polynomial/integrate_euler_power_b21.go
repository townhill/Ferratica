package polynomial

// A symbolic power of an Euler binomial (RUBI 1.3 batch 21, lines 452-520):
//
//	(x+sqrt(a+x^2))^n/(a+x^2),  (d+e*x+f*sqrt(a+e^2*x^2/f^2))^n,
//	(d+e*x+f*sqrt(a+2*d*e*x/f^2+e^2*x^2/f^2))^n/(a+2*d*e*x/f^2+e^2*x^2/f^2)^(3/2).
//
// THE MATH (Euler's substitution). Let Q = q0 + q1*x + q2*x^2 and let the base be d + c*x + s*sqrt(Q) with c, s
// constants, s^2*q2 = c^2, c != 0, and the square root the principal one AS WRITTEN. Put t = c*x + s*sqrt(Q).
// Then s*sqrt(Q) = t - c*x EXACTLY, and squaring, s^2*(q0 + q1*x) = t^2 - 2*c*t*x, so with
//
//	M(t) = 2*c*t + s^2*q1,   N(t) = c*t^2 + s^2*q1*t + c*s^2*q0,
//
// x = (t^2 - s^2*q0)/M, s*sqrt(Q) = N/M and dx/dt = 2*N/M^2, all rational identities along the curve. A power
// Q^k with 2k an integer is sqrt(Q)^(2k) for the principal branch (both are exp(k*Log Q)), hence
// (N/(s*M))^(2k); a base proportional to Q, g*Q, has (g*Q)^k = rho*g^k*Q^k with rho of zero logarithmic
// derivative, kept as written (Corless-Jeffrey, The Unwinding Number, Thm 1). The binomial's own power is
// (d + t)^n with t as written, so no unit is introduced. The image
//
//	J(t) = (d + t)^n * R(x(t)) * 2*N(t)/M(t)^2
//
// is a symbolic linear power times a rational function of t, integrated by the Gauss engine (CASE G of
// integrate_quadratic_power_b21.go: DLMF 15.2.1 termwise over K(sqrt(D))) or the other direct cases; with
// G' = J, d/dx G(t(x)) = J(t)*dt/dx = f(x) because dt/dx is the reciprocal of dx/dt along the curve. The answer
// G(c*x + s*sqrt(Q)) is certified against the ORIGINAL integrand.
//
// Placement. The post-failure route uses every direct case. The exact core grinds for many minutes on the
// parametric members (a Risch DE over the algebraic tower in rischDEQuadraticCoupled), so the pre-exact hook
// eulerPowerPreExactOutcome answers the members whose image has a genuine pole (Gauss engine only) BEFORE the
// core; members without a pole (x+sqrt(a+x^2))^n, which are elementary, stay with the core.

import (
	"fmt"
	"math/big"
	"os"

	"ferratica/ast"
	"ferratica/parser"
)

// eulerBinomial is d + c*x + s*sqrt(Q) as read from the integrand.
type eulerBinomial struct {
	d, c, s    ast.Expr
	q0, q1, q2 ast.Expr
	radicand   ast.Expr // Q as written
	radKey     string   // tidied Q
}

// eulerPowerCandidates returns G(c*x + s*sqrt(Q)) for each candidate G of the image (uncertified).
func eulerPowerCandidates(parsed ast.Expr, variable string, params []string) []string {
	return eulerPowerCandidatesWith(parsed, variable, params, false)
}

// eulerPowerCandidatesWith is eulerPowerCandidates; gaussOnly restricts the image to the Gauss engine, which
// declines an image without a pole (the pre-exact use).
func eulerPowerCandidatesWith(parsed ast.Expr, variable string, params []string, gaussOnly bool) []string {
	normal := sfbpNormalForm(cloneExprAST(parsed), variable)
	factors := spFlatten(normal, false, nil)
	eng := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	ei := -1
	var eb *eulerBinomial
	for i, f := range factors {
		if !containsVariable(f.base, variable) || spIsIntegerExponent(f.exp) || isRationalLiteralExpr(f.exp) {
			continue
		}
		if b, ok := readEulerBinomial(f.base, variable, eng); ok {
			if ei >= 0 {
				return nil
			}
			ei, eb = i, b
		}
	}
	if ei < 0 {
		return nil
	}
	t := freshVariableName("t", ast.NewMul(cloneExprAST(normal), ast.NewVar(variable)))
	image, rho, ok := eulerImage(factors, ei, eb, t, variable, eng)
	if !ok {
		return nil
	}
	back := ast.NewAdd(ast.NewMul(cloneExprAST(eb.c), ast.NewVar(variable)), ast.NewMul(cloneExprAST(eb.s), ast.NewCall("sqrt", cloneExprAST(eb.radicand))))
	var texts []string
	if gaussOnly {
		texts = quadraticGaussSplitCandidates(image, t, params)
	} else {
		texts = quadraticPowerCoreCandidates(image, t, params)
	}
	var out []string
	for _, text := range texts {
		G, okP := sfbpParse(text)
		if !okP {
			continue
		}
		G = substituteSymbolAST(G, t, cloneExprAST(back))
		if rho != nil {
			G = ast.NewMul(cloneExprAST(rho), G)
		}
		out = append(out, formatExpr(G))
	}
	return out
}

// eulerImage builds J(t) = (d+t)^n * R(x(t)) * 2*N/M^2 as a product of factors the Gauss engine reads, and the
// locally constant unit rho (nil for none) that multiplies the answer: (g*Q)^k = rho * g^k * Q^k.
func eulerImage(factors []spFactor, ei int, eb *eulerBinomial, t, variable string, eng *sfbpEngine) (ast.Expr, ast.Expr, bool) {
	var rho ast.Expr
	tv := func() ast.Expr { return ast.NewVar(t) }
	s2 := eng.tidy(ast.NewPower(cloneExprAST(eb.s), ast.NewInteger(big.NewInt(2))))
	two := func() ast.Expr { return ast.NewInteger(big.NewInt(2)) }
	// M and N tidied once (a zero s^2*q1 term dropped: the binomial readers take 2*c*t, not 0 + 2*c*t).
	mExpr := eng.tidy(ast.NewAdd(ast.NewMul(cloneExprAST(s2), cloneExprAST(eb.q1)), ast.NewMul(ast.NewMul(two(), cloneExprAST(eb.c)), tv())))
	nExpr := eng.tidy(ast.NewAdd(ast.NewAdd(ast.NewMul(cloneExprAST(eb.c), ast.NewMul(cloneExprAST(s2), cloneExprAST(eb.q0))),
		ast.NewMul(ast.NewMul(cloneExprAST(s2), cloneExprAST(eb.q1)), tv())),
		ast.NewMul(cloneExprAST(eb.c), ast.NewPower(tv(), two()))))
	M := func() ast.Expr { return cloneExprAST(mExpr) }
	N := func() ast.Expr { return cloneExprAST(nExpr) }
	pow := func(b ast.Expr, k int64) ast.Expr { return ast.NewPower(b, ast.NewInteger(big.NewInt(k))) }
	xOfT := ast.NewDiv(ast.NewSub(ast.NewPower(tv(), two()), eng.tidy(ast.NewMul(cloneExprAST(s2), cloneExprAST(eb.q0)))), M())
	base := ast.Expr(tv())
	if !sfbpIsZero(eb.d) {
		base = ast.NewAdd(cloneExprAST(eb.d), tv())
	}
	parts := []ast.Expr{ast.NewPower(base, cloneExprAST(factors[ei].exp)), two(), N(), pow(M(), -2)}
	for i, f := range factors {
		if i == ei {
			continue
		}
		e := f.exponent()
		if !containsVariable(f.base, variable) {
			parts = append(parts, ast.NewPower(cloneExprAST(f.base), cloneExprAST(e)))
			continue
		}
		ratio := eng.tidy(ast.NewDiv(cloneExprAST(f.base), cloneExprAST(eb.radicand)))
		if !containsVariable(ratio, variable) && !sfbpIsZero(ratio) {
			// (g*Q)^k = rho * g^k * Q^k with rho = (g*Q)^k/(g^k*Q^k) locally constant (zero logarithmic derivative),
			// multiplied onto the answer; Q^k = (N/(s*M))^(2k), 2k an integer.
			twoK, ok := sfbpSmallInteger(eng.tidy(ast.NewMul(two(), cloneExprAST(e))))
			if !ok {
				return nil, nil, false
			}
			if !sfbpIsZero(eng.tidy(ast.NewSub(cloneExprAST(ratio), sfbpOne()))) {
				parts = append(parts, ast.NewPower(cloneExprAST(ratio), cloneExprAST(e)))
				unit := ast.NewDiv(ast.NewPower(cloneExprAST(f.base), cloneExprAST(e)),
					ast.NewMul(ast.NewPower(cloneExprAST(ratio), cloneExprAST(e)), ast.NewPower(cloneExprAST(eb.radicand), cloneExprAST(e))))
				if rho == nil {
					rho = unit
				} else {
					rho = ast.NewMul(rho, unit)
				}
			}
			parts = append(parts, pow(N(), twoK), pow(cloneExprAST(eb.s), -twoK), pow(M(), -twoK))
			continue
		}
		k, ok := sfbpSmallInteger(e)
		if !ok {
			return nil, nil, false
		}
		if _, _, okP := sharedFactorCoefficients(f.base, variable, eng); !okP {
			return nil, nil, false
		}
		parts = append(parts, pow(substituteSymbolAST(cloneExprAST(f.base), variable, cloneExprAST(xOfT)), k))
	}
	return buildMulFromFactors(parts), rho, true
}

// readEulerBinomial reads d + c*x + s*sqrt(Q), Q = q0 + q1*x + q2*x^2 with s^2*q2 = c^2 (c, s, q2 nonzero).
func readEulerBinomial(base ast.Expr, variable string, eng *sfbpEngine) (*eulerBinomial, bool) {
	var terms []ast.Expr
	eulerAdditiveTerms(base, false, &terms)
	var radTerm ast.Expr
	var s ast.Expr
	var rest []ast.Expr
	for _, term := range terms {
		call, coef, ok := eulerSqrtTerm(term, variable)
		if ok {
			if radTerm != nil {
				return nil, false
			}
			radTerm, s = call, coef
			continue
		}
		rest = append(rest, term)
	}
	if radTerm == nil || len(rest) == 0 {
		return nil, false
	}
	lin := buildSumAST(rest)
	d, c, okL := spLinearParts(lin, variable, eng)
	if !okL {
		return nil, false
	}
	radicand := radTerm.(*ast.CallExpr).Args[0]
	coeffs, deg, okQ := sharedFactorCoefficients(radicand, variable, eng)
	if !okQ || deg != 2 {
		return nil, false
	}
	s = eng.tidy(s)
	if !sfbpIsZero(eng.tidy(ast.NewSub(ast.NewMul(ast.NewPower(cloneExprAST(s), ast.NewInteger(big.NewInt(2))), cloneExprAST(coeffs[2])),
		ast.NewPower(cloneExprAST(c), ast.NewInteger(big.NewInt(2)))))) {
		return nil, false
	}
	return &eulerBinomial{d: d, c: c, s: s, q0: coeffs[0], q1: coeffs[1], q2: coeffs[2], radicand: radicand,
		radKey: sfbpKey(eng.tidy(cloneExprAST(radicand)))}, true
}

// eulerAdditiveTerms flattens a sum into its terms (a difference negates).
func eulerAdditiveTerms(e ast.Expr, negate bool, out *[]ast.Expr) {
	if b, ok := e.(*ast.BinaryExpr); ok && (b.Op == ast.BinaryAdd || b.Op == ast.BinarySub) {
		eulerAdditiveTerms(b.Left, negate, out)
		eulerAdditiveTerms(b.Right, negate != (b.Op == ast.BinarySub), out)
		return
	}
	if u, ok := e.(*ast.UnaryExpr); ok && u.Op == ast.UnaryMinus {
		eulerAdditiveTerms(u.Expr, !negate, out)
		return
	}
	if negate {
		*out = append(*out, &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(e)})
		return
	}
	*out = append(*out, cloneExprAST(e))
}

// eulerSqrtTerm reads s*sqrt(Q) (s free of x, possibly 1 or -1): the sqrt call and s.
func eulerSqrtTerm(term ast.Expr, variable string) (ast.Expr, ast.Expr, bool) {
	sign := int64(1)
	if u, ok := term.(*ast.UnaryExpr); ok && u.Op == ast.UnaryMinus {
		term, sign = u.Expr, -1
	}
	var call ast.Expr
	coef := []ast.Expr{ast.NewInteger(big.NewInt(sign))}
	for _, f := range flattenMulFactors(term) {
		if c, ok := f.(*ast.CallExpr); ok && c.Callee != nil && c.Callee.Name == "sqrt" && len(c.Args) == 1 && containsVariable(c.Args[0], variable) {
			if call != nil {
				return nil, nil, false
			}
			call = c
			continue
		}
		if containsVariable(f, variable) {
			return nil, nil, false
		}
		coef = append(coef, cloneExprAST(f))
	}
	if call == nil {
		return nil, nil, false
	}
	return call, buildMulFromFactors(coef), true
}

func buildSumAST(terms []ast.Expr) ast.Expr {
	var out ast.Expr
	for _, t := range terms {
		if out == nil {
			out = t
		} else {
			out = ast.NewAdd(out, t)
		}
	}
	return out
}

// eulerPowerPreExactOutcome answers, BEFORE the exact core, a symbolic power of an Euler binomial whose image has
// a genuine pole (Gauss engine only). Never for a nested request; only on a certificate against the integrand as
// written, plus the real-axis refuter.
func eulerPowerPreExactOutcome(expr, variable string, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || !opts.AllowHeuristics || opts.isNestedIntegrationRequest() || !b21Outermost(opts) {
		return nil, false
	}
	if !containsSqrtCall(expr) {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	params := append([]string(nil), opts.Params...)
	if len(params) == 0 {
		params = extractSymbolicParams(parsed, variable)
	}
	candidates := eulerPreExactRun(parsed, variable, params)
	for i, candidate := range candidates {
		if i >= maxSympowCandidatesChecked {
			break
		}
		ver := verifyHypergeometricAnswerByComplexAD(expr, candidate, variable)
		if !ver.Certifies() {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "euler-power not certified on %q: %s\n", expr, ver.Details)
			}
			continue
		}
		if _, bad := radicalRelationDefect(candidate, variable, params); bad {
			continue
		}
		if b21RealAxisRefutes("euler-power", expr, candidate, variable, params) || !certifiesWithEulerRestored(expr, candidate, variable, opts.eulerAlias) {
			continue
		}
		reason := "Euler's substitution t = c*x + s*sqrt(Q) (s^2*q2 = c^2; x, sqrt(Q) and dx/dt rational in t exactly), the symbolic power (d+t)^n kept as " +
			"written, the image integrated by Gauss partial fractions over K(sqrt(D)) (DLMF 15.2.1 termwise). Answered before the exact core, which " +
			"grinds on these integrands; the answer was checked against the original integrand. NOT a proof that no elementary antiderivative exists."
		return sfbpOutcome(expr, variable, opts, user, candidate, ver, "euler-power", "Euler Substitution of a Symbolic Power", reason), true
	}
	return nil, false
}

func eulerPreExactRun(parsed ast.Expr, variable string, params []string) (out []string) {
	defer func() {
		if r := recover(); r != nil {
			out = nil
		}
	}()
	return eulerPowerCandidatesWith(parsed, variable, params, true)
}

func containsSqrtCall(expr string) bool {
	for i := 0; i+5 <= len(expr); i++ {
		if expr[i:i+5] == "sqrt(" {
			return true
		}
	}
	return false
}
