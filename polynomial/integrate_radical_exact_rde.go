package polynomial

// The radical part of an integrand whose antiderivative is y*B^r, y in the base field
// (Ferratica-3pgle, RUBI 4.7.6):
//
//	sqrt(csc(x))*(x*cos(x) - 4*sec(x)*tan(x)),
//	x^4/(b*sqrt(x^3+3*sin(a+b*x))) + x^2*cos(a+b*x)/sqrt(x^3+3*sin(a+b*x)) + 4/3*x*sqrt(x^3+3*sin(a+b*x))/b.
//
// THEOREM. Let K be a differential field (here Q(params)(x) with the exp/log/tan monomials the field
// builder adjoins), B in K nonzero and theta = B^r the principal power, r a non-integer rational. Then
// D(theta)/theta = r*D(B)/B wherever theta is holomorphic, so for every y in K
//
//	D(y*theta) = (D(y) + r*(D(B)/B)*y) * theta.
//
// If the integrand is f = G*theta with G in K, every solution y in K of the Risch differential equation
//
//	D(y) + r*(D(B)/B)*y = G
//
// gives int f = y*theta. This is the coefficient equation (5.16) of Bronstein, Symbolic Integration I,
// Thm 5.9.1 (p.161), for the single power t^1 = theta. That theorem assumes Dt/t is NOT the logarithmic
// derivative of a K-radical, which fails here (theta^q is in K), so only its sufficient direction is
// used: a solution gives the antiderivative, and the RDE having no solution in K proves NOTHING (a log
// part may still exist). The RDE is solved by RischDEGeneral (Bronstein Ch.6, p.181).
//
// The split f = G*theta is exact for principal powers: B^e = B^(e-r)*B^r when e-r is an integer, since
// exp(e*Log B) = exp((e-r)*Log B)*exp(r*Log B) and exp(k*Log B) = B^k for an integer k. The rendered
// answer is accepted only after the branch-aware complex-AD certificate against the ORIGINAL integrand
// and a both-sign complex numeric check that does not refute it. A POST-FAILURE fallback.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// radicalPowerFactor reads a factor as B^e with B depending on the variable and e a non-integer
// rational: sqrt(B), B^(p/q), sqrt(B)^k.
func radicalPowerFactor(f ast.Expr, variable string) (ast.Expr, *big.Rat, bool) {
	switch n := f.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 && containsVariable(n.Args[0], variable) {
			return n.Args[0], big.NewRat(1, 2), true
		}
	case *ast.BinaryExpr:
		if n.Op != ast.BinaryPow || !containsVariable(n.Left, variable) || containsVariable(n.Right, variable) {
			return nil, nil, false
		}
		e, ok := evalNumericRationalConstant(n.Right)
		if !ok {
			return nil, nil, false
		}
		if inner, innerE, ok := radicalPowerFactor(n.Left, variable); ok {
			total := new(big.Rat).Mul(innerE, e)
			if total.IsInt() {
				return nil, nil, false
			}
			return inner, total, true
		}
		if e.IsInt() {
			return nil, nil, false
		}
		return n.Left, e, true
	}
	return nil, nil, false
}

// radicalTermSplit is one additive term read as rest * prod_j base_j^(exp_j).
type radicalTermSplit struct {
	rest  []ast.Expr
	bases []ast.Expr
	keys  []string
	exps  []*big.Rat
}

func splitRadicalTerm(term ast.Expr, variable string) radicalTermSplit {
	var out radicalTermSplit
	for _, f := range flattenMulFactors(term) {
		base, e, ok := radicalPowerFactor(f, variable)
		if !ok {
			out.rest = append(out.rest, f)
			continue
		}
		key := strings.TrimSpace(formatExpr(base))
		merged := false
		for j, k := range out.keys {
			if k == key {
				out.exps[j] = new(big.Rat).Add(out.exps[j], e)
				merged = true
			}
		}
		if !merged {
			out.bases = append(out.bases, base)
			out.keys = append(out.keys, key)
			out.exps = append(out.exps, e)
		}
	}
	// A base whose exponents summed to an integer is a plain power of B again.
	j := 0
	for i := range out.bases {
		if out.exps[i].IsInt() {
			if out.exps[i].Sign() != 0 {
				out.rest = append(out.rest, ast.NewPower(out.bases[i], ast.NewNumberLiteral(out.exps[i])))
			}
			continue
		}
		out.bases[j], out.keys[j], out.exps[j] = out.bases[i], out.keys[i], out.exps[i]
		j++
	}
	out.bases, out.keys, out.exps = out.bases[:j], out.keys[:j], out.exps[:j]
	return out
}

// radicalPowerAST prints B^r, as sqrt(B) for r = 1/2.
func radicalPowerAST(base ast.Expr, r *big.Rat) ast.Expr {
	if r.Cmp(big.NewRat(1, 2)) == 0 {
		return ast.NewCall("sqrt", cloneExprAST(base))
	}
	return ast.NewPower(cloneExprAST(base), ast.NewNumberLiteral(new(big.Rat).Set(r)))
}

// radicalExactPartByRDE returns y*B^r with D(y*B^r) = f, or ok=false.
func radicalExactPartByRDE(expr ast.Expr, variable string, params []string) (string, bool) {
	terms := flattenSignedAddTerms(expr)
	var base ast.Expr
	var key string
	var r *big.Rat
	gTerms := make([]ast.Expr, 0, len(terms))
	for _, term := range terms {
		sp := splitRadicalTerm(term, variable)
		if len(sp.bases) != 1 {
			return "", false
		}
		if base == nil {
			// r in (0, 1): sqrt(B) rather than B^(-1/2) multiplies y.
			base, key = sp.bases[0], sp.keys[0]
			floor := new(big.Int).Div(sp.exps[0].Num(), sp.exps[0].Denom())
			r = new(big.Rat).Sub(sp.exps[0], new(big.Rat).SetInt(floor))
		} else if sp.keys[0] != key {
			return "", false
		}
		shift := new(big.Rat).Sub(sp.exps[0], r)
		if !shift.IsInt() {
			return "", false
		}
		rest := append([]ast.Expr{}, sp.rest...)
		if shift.Sign() != 0 {
			rest = append(rest, ast.NewPower(cloneExprAST(base), ast.NewNumberLiteral(shift)))
		}
		gTerms = append(gTerms, productAST(rest))
	}
	if base == nil {
		return "", false
	}
	var gAST ast.Expr
	for _, t := range gTerms {
		if gAST == nil {
			gAST = t
			continue
		}
		gAST = ast.NewAdd(gAST, t)
	}
	if hasRadicalPowerOfVariable(gAST, variable) {
		return "", false
	}
	fb := NewFieldBuilderWithParams(variable, params)
	if _, err := fb.BuildNormalized(base); err != nil {
		return "", false
	}
	gRF, err := fb.BuildNormalized(gAST)
	if err != nil || gRF == nil || gRF.IsZero() {
		return "", false
	}
	// B again, in the final tower (building G may have re-based a tangent).
	bRF, err := fb.BuildNormalized(base)
	if err != nil || bRF == nil || bRF.IsZero() || fb.Field == nil || fb.Field.DerivOp == nil {
		return "", false
	}
	fieldVar := variable
	for _, ext := range fb.Field.Extensions {
		if ext.Type == ExtensionAlgebraic {
			return "", false
		}
		fieldVar = ext.Var
	}
	D := fb.Field.DerivOp
	dB := D.DerivRationalFunc(bRF)
	if dB == nil {
		return "", false
	}
	coef := NewRationalFuncFromBigRat(r).Mul(dB).Div(bRF).Simplify()
	res, err := RischDEGeneral(coef, gRF, D, fb.Field, fieldVar)
	if err != nil || res == nil || !res.HasSolution || res.Y == nil || res.Y.IsZero() {
		return "", false
	}
	yText := strings.TrimSpace(fb.FormatWithSubstitution(res.Y.Simplify().String()))
	yAST, err := parseStandaloneExpr(yText)
	if err != nil || yAST == nil {
		return "", false
	}
	return strings.TrimSpace(formatExpr(ast.NewMul(yAST, radicalPowerAST(base, r)))), true
}

// hasRadicalPowerOfVariable reports a non-integer power (or sqrt) of an expression in the variable.
func hasRadicalPowerOfVariable(e ast.Expr, variable string) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if found || n == nil {
			return
		}
		if _, _, ok := radicalPowerFactor(n, variable); ok {
			found = true
			return
		}
		switch v := n.(type) {
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			for _, a := range v.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return found
}

// radicalExactRDEFallbackOutcome is the post-failure route of integrateExprPipeline.
func radicalExactRDEFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !hasRadicalPowerOfVariable(parsed, variable) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	answer, ok := radicalExactPartByRDE(parsed, variable, params)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() || verifyRenderedAnswerNumeric(expr, answer, variable) == renderedMismatch {
		return nil, false
	}
	reason := "Radical exact part: the integrand is G*B^r with G in the base field, and y in that field solves the " +
		"Risch differential equation D(y) + r*(D(B)/B)*y = G (Bronstein Thm 5.9.1 eq. (5.16), p.161, used in its " +
		"sufficient direction; RDE by Bronstein Ch.6), so D(y*B^r) is the integrand; certified by complex AD."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	var structured *StructuredTracer
	if opts != nil && opts.CollectTrace {
		structured = NewStructuredTracer(variable)
	}
	tracePushBoth(structured, user, "Post-Failure Radical Exact Part")
	traceAddStepBoth(structured, user, "Candidate", "Certified by branch-aware complex AD.", answer)
	appendServiceVerificationTrace(structured, ver)
	tracePopBoth(structured, user)
	result := &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		Status:         IntegrationStatusSuccess,
		Formatted:      answer,
		UsedHeuristics: true,
		Certificate: &IntegrationCertificate{
			Engine:       "service-postcore-substitution",
			Method:       "radical-exact-part-rde",
			Verified:     ver.Certifies(),
			Verification: ver,
			Reason:       reason,
		},
		Trace: structuredTraceEntries(structured),
	}
	result.Semantics = classifyIntegrationOutcomeSemantics(result)
	result.Certificate.TraceEntries = len(result.Trace)
	return result, true
}
