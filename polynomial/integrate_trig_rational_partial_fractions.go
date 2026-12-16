package polynomial

// Partial fractions of a rational cofactor of a trig factor (Ferratica-3pgle, RUBI 4.7.7):
//
//	sin(a+b*x)/(c+d*x^2),   cos(a+b*x)/(c+d*x+e*x^2),   sin(u)/(u*(1+u))  (from sin(2^x)/(1+2^x)).
//
// THEOREM. If D(x) = d2*(x - r1)*(x - r2) has distinct roots (r1 != r2; the quadratic formula gives them
// exactly as r = (-d1 +- sqrt(d1^2 - 4*d0*d2))/(2*d2) over Q(params), NIST Handbook 1.11.1) and deg N < 2,
// then N/D = A1/(x - r1) + A2/(x - r2) with A_i = N(r_i)/D'(r_i) (the residue at a simple pole), an
// identity of rational functions. By linearity, int T(theta)*N/D dx = A1*int T/(x - r1) dx +
// A2*int T/(x - r2) dx, each integrated by the full pipeline (the Si/Ci route reads a radical root as an
// opaque shift). The sum is accepted only after the complex-AD certificate or a both-sign complex Match
// against the ORIGINAL integrand. A POST-FAILURE fallback; anything else is "not handled".
//
// The rational-affine-pole and principal-part routes (integrate_rational_affine_trig.go,
// integrate_rational_trig_poles.go) run first. They answer sin/cos cofactors with Si/Ci and, since
// RUBI batch 16, sinh/cosh cofactors (cosh(c+d*x)/(a+b*x^3), 6.2.2) with Shi/Chi, DLMF 6.2.15-6.2.16.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// trigRationalPartialFractions returns the integrand as a list of pieces trig*A_i/(x - r_i), or ok=false.
func trigRationalPartialFractions(expr ast.Expr, variable string, params []string) ([]ast.Expr, bool) {
	plan := &trigLinPlan{coef: big.NewRat(1, 1)}
	var trig []trigLinFactor
	if !trigLinCollect(expr, 1, variable, plan, &trig) || len(trig) == 0 || len(plan.cofactor) == 0 {
		return nil, false
	}
	// x-free factors (log(2) from a substitution) multiply the trig part; only the x-dependent ones form
	// the rational cofactor N/D.
	var cof ast.Expr
	var constPart []ast.Expr
	for _, c := range plan.cofactor {
		if trigLinHasTrigOfVariable(c, variable) {
			return nil, false
		}
		if !containsVariable(c, variable) {
			constPart = append(constPart, cloneExprAST(c))
			continue
		}
		if cof == nil {
			cof = cloneExprAST(c)
		} else {
			cof = ast.NewMul(cof, cloneExprAST(c))
		}
	}
	if cof == nil {
		return nil, false
	}
	// The field builder reads a parameter named e as Euler's number (and pi as the constant); build over
	// fresh names and restore them in every coefficient below.
	renames := map[string]string{}
	builderParams := make([]string, 0, len(params))
	for _, name := range params {
		if name == "e" || name == "pi" || name == "E" {
			fresh := freshVariableName(name+"qpf", expr)
			renames[fresh] = name
			cof = substituteSymbolAST(cof, name, &ast.Symbol{Name: fresh})
			builderParams = append(builderParams, fresh)
			continue
		}
		builderParams = append(builderParams, name)
	}
	builder := NewFieldBuilderWithParams(variable, builderParams)
	rf, err := builder.BuildNormalized(cloneExprAST(cof))
	if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) > 0 {
		return nil, false
	}
	rf = rf.Simplify()
	den := convertPolyMVToPolyOverField(rf.Den, variable)
	num := convertPolyMVToPolyOverField(rf.Num, variable)
	if den.Degree() != 2 || num.Degree() >= 2 {
		return nil, false
	}
	allowed := map[string]bool{variable: true}
	for _, name := range builderParams {
		allowed[name] = true
	}
	coefAST := func(c *RationalFunc) (ast.Expr, bool) {
		if c == nil {
			return ast.NewNumberLiteral(new(big.Rat)), true
		}
		out, perr := parseStandaloneExpr(c.Simplify().String())
		if perr != nil || out == nil {
			return nil, false
		}
		for _, name := range collectFreeParams(out, variable) {
			if !allowed[name] {
				return nil, false
			}
		}
		for fresh, orig := range renames {
			out = substituteSymbolAST(out, fresh, &ast.Symbol{Name: orig})
		}
		return out, true
	}
	d0, ok0 := coefAST(polyOverFieldCoeffRF(den, 0))
	d1, ok1 := coefAST(polyOverFieldCoeffRF(den, 1))
	d2, ok2 := coefAST(polyOverFieldCoeffRF(den, 2))
	n0, ok3 := coefAST(polyOverFieldCoeffRF(num, 0))
	n1, ok4 := coefAST(polyOverFieldCoeffRF(num, 1))
	if !ok0 || !ok1 || !ok2 || !ok3 || !ok4 {
		return nil, false
	}
	discText := "(" + formatExpr(d1) + ")^2-4*(" + formatExpr(d0) + ")*(" + formatExpr(d2) + ")"
	if radicalStringIsZero(discText) {
		return nil, false // a double root is not a pair of simple poles
	}
	disc, err := parseStandaloneExpr(discText)
	if err != nil {
		return nil, false
	}
	// A square discriminant gives rational roots; take its square root exactly when it is a perfect
	// square of a polynomial over Q(params) (the field builder decides), else keep sqrt(disc).
	sq := simplifyOutputAST(ast.NewCall("sqrt", disc), variable)
	if r, isRat := evalNumericRationalConstant(disc); isRat && r.Sign() > 0 {
		num, den := new(big.Int).Sqrt(r.Num()), new(big.Int).Sqrt(r.Denom())
		if new(big.Int).Mul(num, num).Cmp(r.Num()) == 0 && new(big.Int).Mul(den, den).Cmp(r.Denom()) == 0 {
			sq = ast.NewNumberLiteral(new(big.Rat).SetFrac(num, den))
		}
	}
	var trigPart ast.Expr = ast.NewNumberLiteral(new(big.Rat).Set(plan.coef))
	for _, c := range constPart {
		trigPart = ast.NewMul(trigPart, c)
	}
	for _, f := range trig {
		var call ast.Expr = ast.NewCall(f.name, cloneExprAST(f.arg))
		if f.n != 1 {
			call = ast.NewPower(call, ast.NewNumberLiteral(big.NewRat(int64(f.n), 1)))
		}
		trigPart = ast.NewMul(trigPart, call)
	}
	var pieces []ast.Expr
	for _, sign := range []int64{1, -1} {
		// r = (-d1 + sign*sqrt(disc))/(2*d2); D'(r) = 2*d2*r + d1 = sign*sqrt(disc).
		r := ast.NewDiv(ast.NewAdd(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(d1)},
			ast.NewMul(ast.NewNumberLiteral(big.NewRat(sign, 1)), cloneExprAST(sq))),
			ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), cloneExprAST(d2)))
		nAtR := ast.NewAdd(cloneExprAST(n0), ast.NewMul(cloneExprAST(n1), cloneExprAST(r)))
		residue := simplifyOutputAST(ast.NewDiv(nAtR, ast.NewMul(ast.NewNumberLiteral(big.NewRat(sign, 1)), cloneExprAST(sq))), variable)
		if rv, isRat := evalNumericRationalConstant(residue); isRat {
			residue = ast.NewNumberLiteral(rv)
		}
		rS := simplifyOutputAST(r, variable)
		if rv, isRat := evalNumericRationalConstant(rS); isRat {
			rS = ast.NewNumberLiteral(rv)
		}
		piece := ast.NewDiv(ast.NewMul(cloneExprAST(trigPart), residue),
			ast.NewSub(ast.NewVariable(variable), rS))
		pieces = append(pieces, piece)
	}
	return pieces, true
}

// trigRationalPartialFractionsFallbackOutcome is the post-failure route of integrateExprPipeline.
func trigRationalPartialFractionsFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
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
	answer, affine := rationalAffineTrigPrimitive(parsed, variable)
	if !affine {
		answer, affine = rationalAffinePowerTrigPrimitive(parsed, variable)
	}
	weierstrass := false
	symbolic := false
	if !affine {
		answer, symbolic = trigSymbolicPowerPrimitive(parsed, variable)
	}
	if !affine && !symbolic {
		// The early Weierstrass route preserves the canonical owners of
		// division-free trig products. After they have all declined, expose
		// reciprocal heads such as sec as rational sin/cos expressions and
		// retry the complete rational substitution.
		answer, weierstrass = tryIntegratePureTrigWeierstrassDirect(rewriteTrigToSinCos(parsed), variable)
	}
	if !affine && !weierstrass && !symbolic {
		pieces, ok := trigRationalPartialFractions(parsed, variable, params)
		if !ok {
			return nil, false
		}
		var answers []string
		for _, piece := range pieces {
			ans, err := trigLinInner(piece, variable, params)
			if err != nil {
				return nil, false
			}
			answers = append(answers, "("+ans+")")
		}
		answer = strings.Join(answers, " + ")
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() && verifyRenderedAnswerNumeric(expr, answer, variable) != renderedMatch {
		return nil, false
	}
	reason := "Partial fractions of the rational cofactor over its two simple roots (quadratic formula, residues " +
		"N(r)/D'(r)), each piece integrated by the full pipeline, the sum checked against the original integrand."
	if affine {
		reason = "Exactly reconstructed rational partial fractions, polynomial and repeated affine-pole integration-by-parts recurrences terminating at Si/Ci; checked against the original integrand."
		if rationalTrigIsHyperbolic(rationalAffineTrigKind(parsed, variable)) {
			reason = "Exactly reconstructed rational partial fractions of the cofactor of an affine sinh/cosh (explicit roots for non-affine poles), polynomial and repeated pole integration-by-parts recurrences terminating at Shi/Chi (DLMF 6.2.15-6.2.16); checked against the original integrand."
		}
	}
	if weierstrass {
		reason = "Reciprocal trig heads rewritten exactly in sine and cosine, followed by the rational Weierstrass substitution and exact rational integration; checked against the original integrand."
	}
	if symbolic {
		reason = "An affine sine/cosine coordinate maps the symbolic trig power to a two-binomial AppellF1 differential; its locally constant ratio to the original differential preserves principal powers. Checked against the original integrand."
	}
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	var structured *StructuredTracer
	if opts != nil && opts.CollectTrace {
		structured = NewStructuredTracer(variable)
	}
	tracePushBoth(structured, user, "Post-Failure Trig Partial Fractions")
	traceAddStepBoth(structured, user, "Candidate", "Checked against the original integrand.", answer)
	appendServiceVerificationTrace(structured, ver)
	tracePopBoth(structured, user)
	if ver == nil || !ver.Certifies() {
		// Reached only after a certificate or a both-sign complex Match against the original integrand.
		ver = newVerified("both-sign complex numeric Match against the original integrand (verifyRenderedAnswerNumeric)")
	}
	result := &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		Status:         IntegrationStatusSuccess,
		Formatted:      answer,
		UsedHeuristics: true,
		Certificate: &IntegrationCertificate{
			Engine:       "service-postcore-linearization",
			Method:       "trig-rational-partial-fractions",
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
