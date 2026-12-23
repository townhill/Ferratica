package polynomial

import (
	"ferratica/ast"
	"ferratica/parser"
	"errors"
	"fmt"
	"math/big"
	"sort"
	"strconv"
	"strings"
)

// XGCDStringResult is the textual output form for extended GCD.
type XGCDStringResult struct {
	GCD string
	S   string
	T   string
}

// DifferentiateString parses an expression and returns d/d(variable) in text form.
// An optional Tracer can be passed to capture the standalone differentiation phases.
func DifferentiateString(expr, variable string, tracers ...Tracer) (string, error) {
	return differentiateStringMode(expr, variable, false, tracers...)
}

// DifferentiateFunctionString is the derivative of expr as a function of variable on principal
// branches, for the commands that print it to the user (the REPL's diff).
//
// DifferentiateString derives in a differential field, where (x^2)^(3/2) and x^3 are one element
// and the derivative is 3*x^2; as functions they differ for x < 0, where the derivative of
// (x^2)^(3/2) = |x|^3 is -3*x^2 (Corless-Jeffrey 1996, Sec 5.2; Ferratica-jarcl). Here the
// derivation is taken with principal radicals only. When the field builder cannot keep a radical
// principal, the chain rule is applied to the expression as written (DiffExprString), which is
// exact on principal branches away from the cuts: d/dx sqrt(x^2) = x/sqrt(x^2). The same rule serves
// |u| with a u that need not be real, abs(log(x)) (abs_derivative.go; Ferratica-c0dff).
func DifferentiateFunctionString(expr, variable string, tracers ...Tracer) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	if _, ok := readCases(expr); ok {
		res, err := DiffPartialString(expr, []string{variable})
		return res.Text, err
	}
	reason := "The expression has a real or imaginary part, a conjugate, or the absolute value of an argument that need not be real, so the chain rule with D abs(u) = re(conjugate(u)*u')/abs(u) was applied to the expression as written."
	var out string
	if parsed, err := parseStandaloneExpr(expr); err != nil || !needsRealVariableRules(parsed, variable) {
		out, err = differentiateStringMode(expr, variable, true, tracers...)
		if err == nil || !errors.Is(err, errBranchUnsafeRadical) {
			return out, err
		}
		reason = "A radical of the expression is not a principal root in any differential field built from it, so the chain rule was applied to the expression as written."
	}
	raw, derr := DiffExprString(expr, variable)
	if derr != nil {
		return "", derr
	}
	out = TidyDisplayString(raw)
	if len(tracers) > 0 && tracers[0] != nil {
		tracers[0].PushSection("Differentiate on Principal Branches")
		tracers[0].AddStep("Chain rule", reason, out)
		tracers[0].PopSection()
		if rt, ok := tracers[0].(*RichConsoleTracer); ok {
			rt.PrintDifferentiationResult(expr, variable, out)
		}
	}
	return out, nil
}

// differentiateStringMode is DifferentiateString with the field builder's radical mode chosen by
// the caller. With branchSafe the derivation is taken only in a tower whose radicals are principal
// (builder_branch_safe_radicals.go): a refused build (errBranchUnsafeRadical) is returned as an
// error and is NOT retried in the algebraic mode or by the AST rules, so a caller that reads the
// derivative as a function of x (L'Hopital) declines instead of using d/dx sqrt(x^2) = 1
// (Ferratica-w8caq).
func differentiateStringMode(expr, variable string, branchSafe bool, tracers ...Tracer) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")

	var tracer Tracer = NoOpTracer{}
	var richTracer *RichConsoleTracer
	if len(tracers) > 0 && tracers[0] != nil {
		tracer = tracers[0]
		if rt, ok := tracers[0].(*RichConsoleTracer); ok {
			richTracer = rt
		}
	}

	if richTracer != nil {
		richTracer.PrintDifferentiationHeader(expr, variable)
	}

	tracer.PushSection("Parse and Normalize")
	tracer.AddStep("Expression", "", expr)
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		tracer.PopSection()
		return "", err
	}
	parsed = absOfRadicalsAsRadicalsOfAbs(normalizeStandaloneExprMode(parsed, variable, branchSafe))
	tracer.AddStep("Normalized form", "Converted the standalone input into the internal AST used for field construction.", formatExpr(parsed))
	tracer.PopSection()

	// A hyperbolic call of the variable goes to the AST rules as well. The builder's hyperbolic
	// generators are placeholders with derivative 0 until the integrator's later rewrite through exp,
	// and nothing here performs that rewrite, so the field derivation printed D(sinh(x)) = 0 and
	// D(x*sinh(x)) = sinh(x). By-parts routes read this derivative: arcsin(sinh(x))*sech(x)^4 lost its
	// remainder, and the wrong primitive was then correctly refuted (RUBI Timofeev).
	if containsAbsLikeCall(parsed) || containsSignLikeCall(parsed) || containsConfluentHypergeometricLikeCall(parsed) ||
		exprContainsHyperbolicCallOfVar(parsed, variable) {
		tracer.PushSection("Differentiate in Standalone AST")
		derivAST, err := differentiateStandaloneRealAST(parsed, variable)
		if err != nil {
			tracer.PopSection()
			return "", err
		}
		derivAST = normalizeStandaloneExprMode(rewriteNeutralElements(derivAST), variable, branchSafe)
		derivAST = normalizeStandaloneExprMode(simplifyKnownConstantCallsAST(derivAST), variable, branchSafe)
		tracer.AddStep("Raw derivative", "Applied the standalone real-expression derivative rules for abs/modulus without constructing a differential-field extension.", ast.Format(derivAST))
		tracer.PopSection()

		tracer.PushSection("Finalize Output")
		out := simplifyStandaloneFormattedExpr(derivAST, variable)
		out = FinalizeOutput(out, OutputFinalizeOptions{
			Variable:                      variable,
			ApplyLegacyTrigSimplification: true,
			PreserveAdditiveConstants:     true,
		})
		tracer.AddStep("Final derivative", "Rewritten back into user-facing CAS syntax.", out)
		tracer.PopSection()

		if richTracer != nil {
			richTracer.PrintDifferentiationResult(expr, variable, out)
		}
		return out, nil
	}

	tracer.PushSection("Choose Differential Field Representation")
	builder := NewFieldBuilder(variable)
	builder.SetBranchSafeRadicals(branchSafe)
	rf, err := builder.BuildNormalized(parsed)
	if err != nil {
		if branchSafe && errors.Is(err, errBranchUnsafeRadical) {
			tracer.PopSection()
			return "", fmt.Errorf("conversion error: %w", err)
		}
		tracer.AddStep("Field conversion fallback", "Fell back to standalone AST differentiation because the exact field builder rejected the normalized expression.", err.Error())
		tracer.PopSection()

		tracer.PushSection("Differentiate in Standalone AST")
		derivAST, derr := differentiateStandaloneRealAST(parsed, variable)
		if derr != nil {
			tracer.PopSection()
			return "", fmt.Errorf("conversion error: %w", err)
		}
		derivAST = normalizeStandaloneExprMode(rewriteNeutralElements(derivAST), variable, branchSafe)
		derivAST = normalizeStandaloneExprMode(simplifyKnownConstantCallsAST(derivAST), variable, branchSafe)
		tracer.AddStep("Raw derivative", "Applied standalone symbolic derivative rules without constructing a differential-field tower.", ast.Format(derivAST))
		tracer.PopSection()

		tracer.PushSection("Finalize Output")
		out := simplifyStandaloneFormattedExpr(derivAST, variable)
		out = FinalizeOutput(out, OutputFinalizeOptions{
			Variable:                      variable,
			ApplyLegacyTrigSimplification: true,
			PreserveAdditiveConstants:     true,
		})
		tracer.AddStep("Final derivative", "Rewritten back into user-facing CAS syntax.", out)
		tracer.PopSection()

		if richTracer != nil {
			richTracer.PrintDifferentiationResult(expr, variable, out)
		}
		return out, nil
	}
	builder.Field.SyncDerivationFromExtensions()
	if builder.Field.DerivOp == nil {
		tracer.PopSection()
		return "", fmt.Errorf("differentiation operator is unavailable")
	}
	tracer.AddStep("Working field", fmt.Sprintf("Base derivation uses D(%s) = 1 and extends through any transcendental/algebraic generators.", variable), "")
	for _, ext := range builder.Field.Extensions {
		tracer.AddStep("Extension", describeExtension(ext), "")
	}
	tracer.AddStep("Expression in field", "Exact rational-function representation used for differentiation.", rf.String())
	tracer.PopSection()

	tracer.PushSection("Differentiate in Working Field")
	deriv := builder.Field.DerivOp.DerivRationalFunc(rf).Simplify()
	tracer.AddStep("Raw derivative", "Applied the field derivation, including quotient and chain rules induced by the extension tower.", deriv.String())
	tracer.PopSection()

	tracer.PushSection("Finalize Output")
	out := FinalizeOutput(deriv.String(), OutputFinalizeOptions{
		Variable:                      variable,
		Builder:                       builder,
		ApplyLegacyTrigSimplification: true,
		PreserveAdditiveConstants:     true,
	})
	tracer.AddStep("Final derivative", "Rewritten back into user-facing CAS syntax.", out)
	tracer.PopSection()

	if richTracer != nil {
		richTracer.PrintDifferentiationResult(expr, variable, out)
	}
	return out, nil
}

// GCDString computes gcd(p, q) for polynomial expressions in variable.
func GCDString(pExpr, qExpr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	// Polynomials over Q get the normalised gcd of the gcd command (primitive, positive leading
	// term) instead of the Euclidean remainder's unit: gcd(x^2-1, x^2+2*x+1) was -2*x - 2
	// (Ferratica-3cyz1). Other coefficients take the field route below, normalised monic.
	if out, err := GCDExprString(pExpr, qExpr, variable); err == nil {
		return out, nil
	}
	p, err := parseStandalonePoly(pExpr, variable)
	if err != nil {
		return "", err
	}
	q, err := parseStandalonePoly(qExpr, variable)
	if err != nil {
		return "", err
	}
	g, err := PolyGCD(p, q)
	if err != nil {
		return "", err
	}
	return monicPolyOverField(g).String(), nil
}

// XGCDString computes the extended gcd and returns textual bezout coefficients.
func XGCDString(pExpr, qExpr, variable string) (*XGCDStringResult, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	p, err := parseStandalonePoly(pExpr, variable)
	if err != nil {
		return nil, err
	}
	q, err := parseStandalonePoly(qExpr, variable)
	if err != nil {
		return nil, err
	}
	g, s, t, err := PolyXGCD(p, q)
	if err != nil {
		return nil, err
	}
	return &XGCDStringResult{
		GCD: g.String(),
		S:   s.String(),
		T:   t.String(),
	}, nil
}

// LCMString computes lcm(p, q) for polynomial expressions in variable.
func LCMString(pExpr, qExpr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	// Polynomials over Q: the normalised lcm (lcm_normalized_3cyz1.go). Coefficients that are not
	// polynomials in symbols take the field route below, normalised monic.
	if out, err := LCMExprString(pExpr, qExpr, variable); err == nil {
		return out, nil
	}
	p, err := parseStandalonePoly(pExpr, variable)
	if err != nil {
		return "", err
	}
	q, err := parseStandalonePoly(qExpr, variable)
	if err != nil {
		return "", err
	}
	l, err := PolyLCM(p, q)
	if err != nil {
		return "", err
	}
	return monicPolyOverField(l).String(), nil
}

// SquarefreeString computes square-free factorization and formats it as a product.
func SquarefreeString(expr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	p, err := parseStandalonePoly(expr, variable)
	if err != nil {
		return "", err
	}
	factors, err := Squarefree(p)
	if err != nil {
		return "", err
	}
	return formatSquarefreeFactorizationStandalone(factors), nil
}

// FactorString factors a univariate polynomial over Q and formats the product.
func FactorString(expr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	p, err := parseStandalonePoly(expr, variable)
	if err != nil {
		return "", err
	}
	factors, err := FactorUnivariateQ(p)
	if err != nil {
		return "", err
	}
	return formatFactorListStandalone(factors), nil
}

// ResultantString computes Res(p, q) with respect to variable.
func ResultantString(pExpr, qExpr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	p, err := parseStandalonePoly(pExpr, variable)
	if err != nil {
		return "", err
	}
	q, err := parseStandalonePoly(qExpr, variable)
	if err != nil {
		return "", err
	}
	r, err := Resultant(p, q)
	if err != nil {
		return "", err
	}
	return r.String(), nil
}

// DiscriminantString computes Disc(p) with respect to variable.
func DiscriminantString(expr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	p, err := parseStandalonePoly(expr, variable)
	if err != nil {
		return "", err
	}
	disc, err := Discriminant(p)
	if err != nil {
		return "", err
	}
	return disc.String(), nil
}

// ApartString computes the complete partial-fraction decomposition in variable.
func ApartString(expr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	rf, builder, err := parseStandaloneRational(expr, variable)
	if err != nil {
		return "", err
	}
	if builder != nil && builder.Field != nil && len(builder.Field.Extensions) > 0 {
		return "", fmt.Errorf("apart currently supports rational functions in %s only", variable)
	}
	pf, err := FullPartialFraction(rf, variable)
	if err != nil {
		return "", err
	}
	out := formatPartialFractionStandalone(pf)
	if builder != nil {
		// Constants such as e may be represented by internal coefficient
		// symbols. The partial fraction identity is in that field; restore
		// its constant embedding before exposing or reintegrating the result.
		out = builder.FormatWithSubstitution(out)
	}
	return out, nil
}

// ExpandString distributes products over sums and expands nonnegative integer powers.
func ExpandString(expr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")

	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, variable)

	expanded, err := expandStandaloneExprAST(parsed)
	if err != nil {
		return "", err
	}
	expanded = normalizeStandaloneExpr(rewriteNeutralElements(expanded), variable)
	return simplifyStandaloneFormattedExpr(expanded, variable), nil
}

// NormalString rewrites an expression over a single reduced common denominator.
func NormalString(expr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	rf, builder, err := parseStandaloneRational(expr, variable)
	if err != nil {
		return "", err
	}
	out := rf.Simplify().String()
	if builder != nil {
		out = FinalizeOutput(out, OutputFinalizeOptions{
			Variable:                      variable,
			Builder:                       builder,
			ApplyLegacyTrigSimplification: true,
			PreserveAdditiveConstants:     true,
		})
	}
	return out, nil
}

// CollectString groups an expression by powers of variable, preserving exact
// rational-function coefficients in the remaining symbols.
func CollectString(expr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	rf, builder, err := parseStandaloneRational(expr, variable)
	if err != nil {
		return "", err
	}

	collected := normalizePolyOverFieldInput(RationalFuncToPolyOverField(rf, variable))
	if collectRequiresLaurentSupport(collected, rf, variable) {
		return "", fmt.Errorf("collect currently supports expressions polynomial in %s over exact rational-function coefficients", variable)
	}

	out := collected.String()
	if builder != nil {
		out = FinalizeOutput(out, OutputFinalizeOptions{
			Variable:                      variable,
			Builder:                       builder,
			ApplyLegacyTrigSimplification: true,
			PreserveAdditiveConstants:     true,
		})
	}
	return out, nil
}

// SubstituteString replaces a symbol or exact subexpression using AST-safe substitution.
func SubstituteString(expr, target, replacement, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")

	parsedExpr, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsedTarget, err := parseStandaloneExpr(target)
	if err != nil {
		return "", err
	}
	parsedReplacement, err := parseStandaloneExpr(replacement)
	if err != nil {
		return "", err
	}

	parsedExpr = normalizeStandaloneExpr(parsedExpr, variable)
	parsedTarget = normalizeStandaloneExpr(parsedTarget, variable)
	parsedReplacement = normalizeStandaloneExpr(parsedReplacement, variable)

	substituted, changed := substituteSubexpressionAST(parsedExpr, parsedTarget, parsedReplacement)
	if !changed {
		return simplifyStandaloneFormattedExpr(parsedExpr, variable), nil
	}
	substituted = normalizeStandaloneExpr(rewriteNeutralElements(substituted), variable)
	return simplifyStandaloneFormattedExpr(substituted, variable), nil
}

// GosperSummationString attempts rational Gosper summation for term(variable).
// Returns (sum, true, nil) when a rational antidifference is found.
func GosperSummationString(term, variable string) (string, bool, error) {
	variable = normalizeStandaloneVariable(variable, "n")
	rf, builder, err := parseStandaloneRational(term, variable)
	if err != nil {
		return "", false, err
	}
	if builder != nil && builder.Field != nil && len(builder.Field.Extensions) > 0 {
		return "", false, fmt.Errorf("gosper_sum currently supports rational terms in %s only", variable)
	}
	sum, elementary, err := GosperSummationForRationalTerm(rf, variable)
	if err != nil {
		return "", false, err
	}
	if !elementary {
		return "", false, nil
	}
	out := sum.String()
	if builder != nil {
		out = FinalizeOutput(out, OutputFinalizeOptions{
			Variable:                      variable,
			Builder:                       builder,
			ApplyLegacyTrigSimplification: true,
			PreserveAdditiveConstants:     true,
		})
	}
	return out, true, nil
}

// IsPrimeString checks primality for an exact integer expression.
//
// Returns "true (...)" or "false (...)" with a short method tag.
func IsPrimeString(indexExpr string) (string, error) {
	n, err := parseNonNegativeIntBigExpr(indexExpr, "isprime argument")
	if err != nil {
		return "", err
	}
	prime, deterministic, method := IsPrimeMCAWithMethod(n)
	if prime {
		if deterministic {
			return "true (deterministic; " + method + ")", nil
		}
		return "true (probabilistic; " + method + ")", nil
	}
	if deterministic {
		return "false (deterministic; " + method + ")", nil
	}
	return "false (probabilistic; " + method + ")", nil
}

// FactorIntString factors an exact integer expression and returns a prime-power
// decomposition string.
func FactorIntString(indexExpr string) (string, error) {
	n, err := parseIntBigExpr(indexExpr, "factorint argument")
	if err != nil {
		return "", err
	}
	factors, err := FactorIntMCA(n)
	if err != nil {
		return "", err
	}
	return formatIntFactorization(factors), nil
}

// BernoulliString computes the exact Bernoulli number B_n.
//
// The input may be an integer literal or an exact integer arithmetic expression.
// Example: bernoulli(2+8) -> 5/66.
func BernoulliString(indexExpr string) (string, error) {
	n, err := parseBernoulliIndexExpr(indexExpr)
	if err != nil {
		return "", err
	}
	bn, err := BernoulliNumber(n)
	if err != nil {
		return "", err
	}
	return bn.RatString(), nil
}

// BernoulliRangeString computes Bernoulli numbers B_start through B_end (inclusive),
// returning a compact list of exact rational values.
//
// Example: bernoulli(1,6) -> [-1/2, 1/6, 0, -1/30, 0, 1/42]
func BernoulliRangeString(startExpr, endExpr string) (string, error) {
	start, err := parseBernoulliIndexExpr(startExpr)
	if err != nil {
		return "", err
	}
	end, err := parseBernoulliIndexExpr(endExpr)
	if err != nil {
		return "", err
	}
	if start > end {
		return "", fmt.Errorf("bernoulli range requires start <= end")
	}
	if end-start+1 > 1000 {
		return "", fmt.Errorf("bernoulli range is too large (max 1000 values)")
	}

	values := make([]string, 0, end-start+1)
	for n := start; n <= end; n++ {
		bn, err := BernoulliNumber(n)
		if err != nil {
			return "", err
		}
		values = append(values, bn.RatString())
	}
	return "[" + strings.Join(values, ", ") + "]", nil
}

// CyclotomicString computes the cyclotomic polynomial Φ_n(variable) over Z.
//
// The index may be an integer literal or an exact integer arithmetic expression.
func CyclotomicString(indexExpr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	n, err := parsePositiveIntExpr(indexExpr, "cyclotomic index")
	if err != nil {
		return "", err
	}
	phi, err := CyclotomicPolynomial(n, variable)
	if err != nil {
		return "", err
	}
	return phi.String(), nil
}

// GroebnerString computes the reduced Groebner basis for a list of multivariate
// polynomials over Q, with an explicit variable order and monomial order.
//
// Expected syntax:
//
//	groebner([p1, p2, ...], [x, y, ...], lex|grlex|grevlex)
func GroebnerString(polysListExpr, varsListExpr, orderExpr string) (string, error) {
	polyExprs, err := parseBracketCSVList(polysListExpr)
	if err != nil {
		return "", fmt.Errorf("groebner: invalid polynomial list: %w", err)
	}
	if len(polyExprs) == 0 {
		return "[]", nil
	}
	vars, err := parseBracketCSVList(varsListExpr)
	if err != nil {
		return "", fmt.Errorf("groebner: invalid variable list: %w", err)
	}
	for i := range vars {
		vars[i] = strings.TrimSpace(vars[i])
		if vars[i] == "" {
			return "", fmt.Errorf("groebner: empty variable at index %d", i)
		}
		if !isStandaloneIdentifier(vars[i]) {
			return "", fmt.Errorf("groebner: invalid variable %q", vars[i])
		}
	}
	if len(vars) == 0 {
		return "", fmt.Errorf("groebner: variable list must be non-empty")
	}

	orderKind, err := parseMonomialOrderKindStandalone(orderExpr)
	if err != nil {
		return "", err
	}
	order := MonomialOrder{Kind: orderKind, Vars: vars}

	polys := make([]*PolyMV, 0, len(polyExprs))
	for _, expr := range polyExprs {
		expr = strings.TrimSpace(expr)
		if expr == "" {
			continue
		}
		p, err := parseStandalonePolyMV(expr, vars[0])
		if err != nil {
			return "", fmt.Errorf("groebner: %w", err)
		}
		if p.IsZero() {
			continue
		}
		polys = append(polys, p)
	}
	if len(polys) == 0 {
		return "[]", nil
	}

	basis, err := ReducedGroebnerBasis(polys, order)
	if err != nil {
		return "", err
	}
	if len(basis) == 0 {
		return "[]", nil
	}
	parts := make([]string, 0, len(basis))
	for _, g := range basis {
		if g == nil || g.IsZero() {
			continue
		}
		parts = append(parts, formatGroebnerBasisElementStandalone(g))
	}
	return "[" + strings.Join(parts, ", ") + "]", nil
}

// DecomposeString computes a normal functional decomposition f = g(h) with deg(g)=r.
//
// Expected syntax:
//
//	decompose(f, r[, var])
//
// Returns "no decomposition" when no normal decomposition exists for the requested r.
func DecomposeString(expr, rExpr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	r, err := parsePositiveIntExpr(rExpr, "decompose degree factor")
	if err != nil {
		return "", err
	}

	f, err := parseStandalonePoly(expr, variable)
	if err != nil {
		return "", err
	}

	decomp, ok, err := FunctionalDecomposePolyOverField(f, r, variable)
	if err != nil {
		return "", err
	}
	if !ok || decomp == nil || decomp.G == nil || decomp.H == nil {
		return "no decomposition", nil
	}
	return "{g = " + decomp.G.String() + ", h = " + decomp.H.String() + "}", nil
}

// SeriesString computes the truncated series expansion of expr about variable=point
// up to order n. This includes Laurent principal parts whenever a finite pole is
// certified at the expansion point.
func SeriesString(expr, variable, pointExpr, orderExpr string) (string, error) {
	out, err := seriesOnRealBranch(expr, variable, pointExpr, orderExpr)
	if err != nil {
		return "", err
	}
	// No coefficient may divide by an exact zero or sit on a pole (Ferratica-pidcf).
	if err := laurentGuardText(out); err != nil {
		return "", err
	}
	return out, nil
}

func seriesStringUnguarded(expr, variable, pointExpr, orderExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")

	parsedExpr, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsedExpr = normalizeStandaloneExpr(parsedExpr, variable)

	pointAST, err := parseStandaloneExpr(pointExpr)
	if err != nil {
		return "", err
	}
	pointAST = normalizeStandaloneExpr(pointAST, variable)
	if containsVariable(pointAST, variable) {
		return "", fmt.Errorf("series expansion point must be constant with respect to %s", variable)
	}

	order, err := parseSeriesOrderExpr(orderExpr)
	if err != nil {
		return "", err
	}

	// oo is not a number to substitute: expand in powers of 1/variable, or decline
	// (laurent_algebraic_point_pidcf.go, Ferratica-pidcf).
	if laurentPointIsInfinite(pointAST) {
		return seriesAtInfinityString(parsedExpr, variable, order)
	}

	// The builder's placeholder for a hyperbolic function of the variable is not a coefficient, and
	// gamma at a non-positive integer is a pole, not a value: expand the same meromorphic function
	// written through exp and through the Gamma recurrences (limit_hyperbolic_gamma.go,
	// Ferratica-tssux).
	if rewritten, changed := seriesRewriteHyperbolicAndGammaPoles(parsedExpr, variable, pointAST); changed {
		parsedExpr = normalizeStandaloneExpr(rewritten, variable)
		expr = ast.Format(parsedExpr)
	}

	// A radical that is not a principal root in the field the engine builds is expanded on its
	// principal branch, or not at all (series_principal_branch.go, Ferratica-1u0k4).
	if original, perr := parseStandaloneExpr(expr); perr == nil {
		if out, handled, err := seriesOnPrincipalBranch(expr, original, variable, pointExpr, pointAST, orderExpr); handled {
			return out, err
		}
	}

	if isRational, err := isSeriesRationalCandidate(parsedExpr, variable); err != nil {
		return "", err
	} else if isRational {
		return seriesRationalLaurentString(parsedExpr, variable, pointAST, order)
	}

	return seriesMeromorphicString(expr, parsedExpr, variable, pointAST, order)
}

func parseMonomialOrderKindStandalone(expr string) (MonomialOrderKind, error) {
	raw := strings.TrimSpace(strings.ToLower(expr))
	switch raw {
	case "lex":
		return MonomialOrderLex, nil
	case "grlex":
		return MonomialOrderGrLex, nil
	case "grevlex":
		return MonomialOrderGrevlex, nil
	default:
		return 0, fmt.Errorf("groebner: unknown monomial order %q (expected lex, grlex, grevlex)", expr)
	}
}

func isStandaloneIdentifier(s string) bool {
	if s == "" {
		return false
	}
	for i := 0; i < len(s); i++ {
		ch := s[i]
		if i == 0 {
			if !(ch == '_' || (ch >= 'A' && ch <= 'Z') || (ch >= 'a' && ch <= 'z')) {
				return false
			}
			continue
		}
		if !(ch == '_' || (ch >= 'A' && ch <= 'Z') || (ch >= 'a' && ch <= 'z') || (ch >= '0' && ch <= '9')) {
			return false
		}
	}
	return true
}

func parseBracketCSVList(expr string) ([]string, error) {
	s := strings.TrimSpace(expr)
	if len(s) < 2 {
		return nil, fmt.Errorf("expected [...] list, got %q", expr)
	}
	open := s[0]
	close := s[len(s)-1]
	if !((open == '[' && close == ']') || (open == '{' && close == '}')) {
		return nil, fmt.Errorf("expected [...] or {...} list, got %q", expr)
	}
	inner := strings.TrimSpace(s[1 : len(s)-1])
	if inner == "" {
		return []string{}, nil
	}
	return splitTopLevelCSVStandalone(inner)
}

func splitTopLevelCSVStandalone(s string) ([]string, error) {
	var parts []string
	depthParen := 0
	depthBrace := 0
	depthBracket := 0
	start := 0

	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '(':
			depthParen++
		case ')':
			depthParen--
			if depthParen < 0 {
				return nil, fmt.Errorf("unbalanced parentheses")
			}
		case '{':
			depthBrace++
		case '}':
			depthBrace--
			if depthBrace < 0 {
				return nil, fmt.Errorf("unbalanced braces")
			}
		case '[':
			depthBracket++
		case ']':
			depthBracket--
			if depthBracket < 0 {
				return nil, fmt.Errorf("unbalanced brackets")
			}
		case ',':
			if depthParen == 0 && depthBrace == 0 && depthBracket == 0 {
				part := strings.TrimSpace(s[start:i])
				parts = append(parts, part)
				start = i + 1
			}
		}
	}
	if depthParen != 0 || depthBrace != 0 || depthBracket != 0 {
		return nil, fmt.Errorf("unbalanced grouping")
	}
	parts = append(parts, strings.TrimSpace(s[start:]))
	return parts, nil
}

func parseStandalonePolyMV(expr, fieldVar string) (*PolyMV, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, err
	}
	pOF, err := BuildPolyOverField(parsed, fieldVar)
	if err != nil {
		return nil, fmt.Errorf("expression %q is not a polynomial in %s: %w", expr, fieldVar, err)
	}
	mv, err := polyOverFieldToPolyMV(pOF)
	if err != nil {
		return nil, err
	}
	return mv, nil
}

func isSeriesRationalCandidate(parsed ast.Expr, variable string) (bool, error) {
	return isSeriesRationalCandidateMode(parsed, variable, false)
}

// isSeriesRationalCandidateMode is isSeriesRationalCandidate with the builder's radical mode chosen
// by the caller (see parseStandaloneRationalMode). A refusal is "not a rational candidate".
func isSeriesRationalCandidateMode(parsed ast.Expr, variable string, branchSafe bool) (bool, error) {
	rf, builder, err := parseStandaloneRationalMode(ast.Format(parsed), variable, branchSafe)
	if err != nil {
		// Non-rational forms should fall back to derivative-based Taylor expansion.
		return false, nil
	}
	if rf == nil {
		return false, nil
	}
	return seriesBuilderHasConstantDerivation(builder), nil
}

// seriesBuilderHasConstantDerivation reports whether everything the builder made besides the base
// variable is a constant, so that the built element is a rational function of the base variable
// over a constant field. A hyperbolic call of the base variable that the builder left as a
// placeholder indeterminate (sinh(k*x), derivative 0 until the integrator's exp rewrite) is not a
// constant: reading it as one gave lim sinh(x)/x = 0 at infinity by degree comparison and
// series(sinh(x)) = "sinh(s)" (Ferratica-x6un5, tssux).
func seriesBuilderHasConstantDerivation(builder *FieldBuilder) bool {
	if builder != nil && builder.baseVarHyperbolicPlaceholders > 0 {
		return false
	}
	if builder == nil || builder.Field == nil {
		return true
	}
	for _, ext := range builder.Field.Extensions {
		if ext == nil || ext.Deriv == nil {
			continue
		}
		if !ext.Deriv.IsZero() {
			return false
		}
	}
	return true
}

func seriesRationalLaurentString(parsed ast.Expr, variable string, point ast.Expr, order int) (string, error) {
	// Coefficients canonical over the constant field, zero tests certified
	// (laurent_algebraic_point_pidcf.go, Ferratica-pidcf).
	expansion, err := laurentRationalExpansionAt(parsed, variable, point, order, "series")
	if err != nil {
		return "", err
	}
	base := formatSeriesBase(variable, point)
	return formatSeriesFromCoefficients(expansion.coeffs, base, expansion.builder, variable), nil
}

func seriesTaylorString(parsed ast.Expr, variable string, point ast.Expr, order int) (string, error) {
	current := ast.Format(parsed)
	base := formatSeriesBase(variable, point)
	factorial := big.NewInt(1)
	terms := make([]string, 0, order+1)

	for k := 0; k <= order; k++ {
		currentAST, err := parseStandaloneExpr(current)
		if err != nil {
			return "", err
		}
		evalAtPoint := substituteSymbolAST(currentAST, variable, point)
		// A division by zero anywhere in the substituted expression means the
		// point is a singularity of the expression, even when the undefined
		// subterm is multiplied by 0 and the product would otherwise collapse to
		// the value 0 (x*exp(1/x) at 0 is 0*exp(1/0)). Taylor coefficients by
		// substitution are valid only at a point where the expression is defined.
		if containsDirectZeroDenominator(evalAtPoint) {
			return "", fmt.Errorf("series coefficient at order %d is undefined: division by zero at the expansion point", k)
		}
		// The same holds for a pole of a named function: tan at a zero of cos, Gamma at a
		// non-positive integer, zeta at 1 (limitExprProvablyUndefinedAtPoint).
		if limitExprProvablyUndefinedAtPoint(currentAST, variable, point) {
			return "", fmt.Errorf("series coefficient at order %d is undefined: a pole at the expansion point", k)
		}
		evalExpr := ast.Format(evalAtPoint)

		coeff, coeffBuilder, err := parseStandaloneRational(evalExpr, variable)
		if err != nil {
			return "", fmt.Errorf("series coefficient at order %d is undefined: %w", k, err)
		}
		if coeff == nil {
			coeff = NewRationalZero()
		}
		if containsVarInRationalFunc(coeff, variable) {
			return "", fmt.Errorf("series coefficient at order %d still depends on %s", k, variable)
		}

		invFact := new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Set(factorial))
		scaled := coeff.Mul(NewRationalConst(invFact)).Simplify()
		if !scaled.IsZero() {
			coeffStr := FinalizeOutput(scaled.String(), OutputFinalizeOptions{
				Variable:                      variable,
				Builder:                       coeffBuilder,
				ApplyLegacyTrigSimplification: true,
				PreserveAdditiveConstants:     true,
			})
			terms = append(terms, formatSeriesTerm(coeffStr, base, k))
		}

		if k < order {
			deriv, err := DifferentiateString(current, variable)
			if err != nil {
				return "", fmt.Errorf("series differentiation failed at order %d: %w", k+1, err)
			}
			current = deriv
			factorial.Mul(factorial, big.NewInt(int64(k+1)))
		}
	}

	if len(terms) == 0 {
		return "0", nil
	}
	return normalizeSeriesSigns(strings.Join(terms, " + ")), nil
}

func seriesMeromorphicString(exprRaw string, parsed ast.Expr, variable string, point ast.Expr, order int) (string, error) {
	data, err := laurentSeriesDataForExpr(exprRaw, parsed, variable, point, defaultLaurentPoleSearchOrder, order)
	if err != nil {
		return "", err
	}
	return formatLaurentSeriesText(data.coeffs, formatSeriesBase(variable, point)), nil
}

func seriesLaurentCoefficients(num, den *PolyOverField, order int) (map[int]*RationalFunc, error) {
	numCoeffs, _ := seriesPolyCoeffMap(num)
	denCoeffs, denMax := seriesPolyCoeffMap(den)

	minDenExp := -1
	for exp, c := range denCoeffs {
		if c == nil || c.IsZero() {
			continue
		}
		if minDenExp < 0 || exp < minDenExp {
			minDenExp = exp
		}
	}
	if minDenExp < 0 {
		return nil, fmt.Errorf("series expansion has zero denominator")
	}

	b0 := seriesCoeffAt(denCoeffs, minDenExp)
	if b0 == nil || b0.IsZero() {
		return nil, fmt.Errorf("series denominator leading term at expansion point is zero")
	}

	maxK := order + minDenExp
	if maxK < 0 {
		maxK = 0
	}

	tailDegree := denMax - minDenExp
	s := make([]*RationalFunc, maxK+1)
	for k := 0; k <= maxK; k++ {
		rhs := seriesCoeffAt(numCoeffs, k)
		acc := NewRationalZero()
		upper := tailDegree
		if k < upper {
			upper = k
		}
		for j := 1; j <= upper; j++ {
			bj := seriesCoeffAt(denCoeffs, minDenExp+j)
			if bj == nil || bj.IsZero() {
				continue
			}
			prev := s[k-j]
			if prev == nil || prev.IsZero() {
				continue
			}
			acc = acc.Add(bj.Mul(prev)).Simplify()
		}
		s[k] = rhs.Sub(acc).Div(b0).Simplify()
	}

	out := make(map[int]*RationalFunc)
	for k := 0; k <= maxK; k++ {
		exp := k - minDenExp
		if exp > order {
			continue
		}
		coeff := s[k]
		if coeff == nil || coeff.IsZero() {
			continue
		}
		out[exp] = coeff.Simplify()
	}
	return out, nil
}

func seriesPolyCoeffMap(p *PolyOverField) (map[int]*RationalFunc, int) {
	p = normalizePolyOverFieldInput(p)
	coeffs := make(map[int]*RationalFunc)
	maxExp := 0
	if p.Const != nil && !p.Const.IsZero() {
		coeffs[0] = p.Const.Simplify()
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		coeffs[t.Exp] = t.Coeff.Simplify()
		if t.Exp > maxExp {
			maxExp = t.Exp
		}
	}
	return coeffs, maxExp
}

func seriesCoeffAt(coeffs map[int]*RationalFunc, exp int) *RationalFunc {
	if coeffs == nil {
		return NewRationalZero()
	}
	c, ok := coeffs[exp]
	if !ok || c == nil {
		return NewRationalZero()
	}
	return c
}

func formatSeriesBase(variable string, point ast.Expr) string {
	pointAST := normalizeStandaloneExpr(cloneExprAST(point), variable)
	pointStr := simplifyStandaloneFormattedExpr(pointAST, variable)
	if cc, err := evalStandaloneComplexConstExpr(pointAST); err == nil && cc != nil {
		pointStr = formatStandaloneComplexExpr(collapseStandaloneComplexConstExpr(cc))
	}
	if pointStr == "0" {
		return variable
	}
	if needsStandaloneSeriesShiftParens(pointStr) {
		return "(" + variable + "-(" + pointStr + "))"
	}
	return "(" + variable + "-" + pointStr + ")"
}

func formatSeriesFromCoefficients(coeffs map[int]*RationalFunc, base string, builder *FieldBuilder, variable string) string {
	if len(coeffs) == 0 {
		return "0"
	}
	exponents := make([]int, 0, len(coeffs))
	for exp := range coeffs {
		exponents = append(exponents, exp)
	}
	sort.Ints(exponents)

	terms := make([]string, 0, len(exponents))
	for _, exp := range exponents {
		coeff := coeffs[exp]
		if coeff == nil || coeff.IsZero() {
			continue
		}
		coeffStr := FinalizeOutput(coeff.String(), OutputFinalizeOptions{
			Variable:                      variable,
			Builder:                       builder,
			ApplyLegacyTrigSimplification: true,
			PreserveAdditiveConstants:     true,
		})
		terms = append(terms, formatSeriesTerm(coeffStr, base, exp))
	}
	if len(terms) == 0 {
		return "0"
	}
	return normalizeSeriesSigns(strings.Join(terms, " + "))
}

func formatSeriesTerm(coeff, base string, exp int) string {
	coeff = strings.TrimSpace(coeff)
	if coeff == "" {
		coeff = "0"
	}
	neg, absCoeff, isUnit := classifySeriesCoeffDisplay(coeff)
	if exp == 0 {
		return coeff
	}
	unitTerm := base
	if exp > 0 {
		if exp > 1 {
			unitTerm = addPowerStandalone(base, exp)
		}
		return formatSeriesScaledUnitTerm(neg, absCoeff, isUnit, unitTerm)
	}
	pow := -exp
	if pow > 1 {
		unitTerm = addPowerStandalone(base, pow)
	}
	return formatSeriesScaledReciprocalTerm(neg, absCoeff, isUnit, unitTerm)
}

func normalizeSeriesSigns(s string) string {
	s = strings.ReplaceAll(s, "+ -", "- ")
	s = strings.ReplaceAll(s, "- -", "+ ")
	return s
}

func needsStandaloneSeriesShiftParens(expr string) bool {
	expr = strings.TrimSpace(expr)
	if expr == "" {
		return false
	}
	return strings.Contains(expr, " ") ||
		strings.Contains(expr, "+") ||
		strings.Contains(expr, "-") ||
		strings.Contains(expr, "*") ||
		strings.Contains(expr, "/")
}

func classifySeriesCoeffDisplay(coeff string) (neg bool, absCoeff string, isUnit bool) {
	coeff = strings.TrimSpace(coeff)
	if coeff == "" {
		return false, "0", false
	}
	parsed, err := parseStandaloneExpr(coeff)
	if err == nil {
		parsed = normalizeStandaloneExpr(parsed, "x")
		if stripped, ok := stripStandaloneSyntacticMinus(parsed); ok {
			neg = true
			parsed = normalizeStandaloneExpr(stripped, "x")
		}
		absCoeff = simplifyStandaloneFormattedExpr(parsed, "x")
	} else {
		absCoeff = coeff
		if strings.HasPrefix(absCoeff, "-") {
			neg = true
			absCoeff = strings.TrimSpace(absCoeff[1:])
		}
	}
	if absCoeff == "" {
		absCoeff = "0"
	}
	isUnit = absCoeff == "1"
	return neg, absCoeff, isUnit
}

func formatSeriesScaledUnitTerm(neg bool, absCoeff string, isUnit bool, unitTerm string) string {
	unitTerm = strings.TrimSpace(unitTerm)
	if isUnit {
		if neg {
			return "-" + unitTerm
		}
		return unitTerm
	}
	factor := formatSeriesCoeffFactor(absCoeff)
	if neg {
		return "-" + factor + "*" + unitTerm
	}
	return factor + "*" + unitTerm
}

func formatSeriesScaledReciprocalTerm(neg bool, absCoeff string, isUnit bool, den string) string {
	den = strings.TrimSpace(den)
	if isUnit {
		if neg {
			return "-1/" + wrapStandaloneDenominatorFactor(den)
		}
		return "1/" + wrapStandaloneDenominatorFactor(den)
	}
	factor := formatSeriesCoeffFactor(absCoeff)
	num := factor
	if neg {
		num = "-" + factor
	}
	return formatStandaloneQuotient(num, den)
}

func formatSeriesCoeffFactor(coeff string) string {
	coeff = strings.TrimSpace(coeff)
	if coeff == "" {
		return "0"
	}
	if needsStandaloneSeriesCoeffParens(coeff) {
		return "(" + coeff + ")"
	}
	return coeff
}

func needsStandaloneSeriesCoeffParens(expr string) bool {
	expr = strings.TrimSpace(expr)
	if expr == "" {
		return false
	}
	if seriesCoeffIsOneParenthesizedGroup(expr) {
		return false
	}
	return strings.Contains(expr, " ") ||
		strings.Contains(expr, "+") ||
		strings.Contains(expr, "-") ||
		strings.Contains(expr, "*")
}

// seriesCoeffIsOneParenthesizedGroup reports whether the opening parenthesis of expr closes at its
// last character. "(a + b)" is one group; "(1/2)*a + (1/6)*f(2, 1)" starts and ends with a
// parenthesis and is not, and printing it unwrapped before "*x^3" attached the power to its last
// term only.
func seriesCoeffIsOneParenthesizedGroup(expr string) bool {
	if !strings.HasPrefix(expr, "(") || !strings.HasSuffix(expr, ")") {
		return false
	}
	depth := 0
	for i, r := range expr {
		switch r {
		case '(':
			depth++
		case ')':
			depth--
			if depth == 0 {
				return i == len(expr)-1
			}
		}
	}
	return false
}

func parsePositiveIntExpr(expr, what string) (int, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return 0, err
	}
	nRat, ok := evalNumericRat(parsed)
	if !ok || nRat == nil {
		return 0, fmt.Errorf("%s must be an exact integer expression", what)
	}
	if !nRat.IsInt() {
		return 0, fmt.Errorf("%s must be an integer", what)
	}
	nBig := new(big.Int).Set(nRat.Num())
	if nBig.Sign() <= 0 {
		return 0, fmt.Errorf("%s must be positive", what)
	}
	if !nBig.IsInt64() {
		return 0, fmt.Errorf("%s is too large", what)
	}
	return int(nBig.Int64()), nil
}

func parseBernoulliIndexExpr(indexExpr string) (int, error) {
	parsed, err := parseStandaloneExpr(indexExpr)
	if err != nil {
		return 0, err
	}
	nRat, ok := evalNumericRat(parsed)
	if !ok || nRat == nil {
		return 0, fmt.Errorf("bernoulli index must be an exact integer expression")
	}
	if !nRat.IsInt() {
		return 0, fmt.Errorf("bernoulli index must be an integer")
	}
	nBig := new(big.Int).Set(nRat.Num())
	if nBig.Sign() < 0 {
		return 0, fmt.Errorf("bernoulli index must be non-negative")
	}
	if !nBig.IsInt64() {
		return 0, fmt.Errorf("bernoulli index is too large")
	}
	return int(nBig.Int64()), nil
}

func parseNonNegativeIntBigExpr(expr, what string) (*big.Int, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, err
	}
	nRat, ok := evalNumericRat(parsed)
	if !ok || nRat == nil {
		return nil, fmt.Errorf("%s must be an exact integer expression", what)
	}
	if !nRat.IsInt() {
		return nil, fmt.Errorf("%s must be an integer", what)
	}
	nBig := new(big.Int).Set(nRat.Num())
	if nBig.Sign() < 0 {
		return nil, fmt.Errorf("%s must be non-negative", what)
	}
	return nBig, nil
}

func parseIntBigExpr(expr, what string) (*big.Int, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, err
	}
	nRat, ok := evalNumericRat(parsed)
	if !ok || nRat == nil {
		return nil, fmt.Errorf("%s must be an exact integer expression", what)
	}
	if !nRat.IsInt() {
		return nil, fmt.Errorf("%s must be an integer", what)
	}
	return new(big.Int).Set(nRat.Num()), nil
}

func parseSeriesOrderExpr(orderExpr string) (int, error) {
	parsed, err := parseStandaloneExpr(orderExpr)
	if err != nil {
		return 0, err
	}
	nRat, ok := evalNumericRat(parsed)
	if !ok || nRat == nil {
		return 0, fmt.Errorf("series order must be an exact integer expression")
	}
	if !nRat.IsInt() {
		return 0, fmt.Errorf("series order must be an integer")
	}
	nBig := new(big.Int).Set(nRat.Num())
	if nBig.Sign() < 0 {
		return 0, fmt.Errorf("series order must be non-negative")
	}
	if !nBig.IsInt64() {
		return 0, fmt.Errorf("series order is too large")
	}
	n := int(nBig.Int64())
	if n > 200 {
		return 0, fmt.Errorf("series order is too large (max 200)")
	}
	return n, nil
}

func normalizeStandaloneVariable(variable, fallback string) string {
	variable = strings.TrimSpace(variable)
	if variable == "" {
		return fallback
	}
	return variable
}

func parseStandaloneExpr(expr string) (ast.Expr, error) {
	parsed, errs := parser.Parse(expr)
	if len(errs) == 0 {
		return parsed, nil
	}
	msgs := make([]string, len(errs))
	for i, e := range errs {
		msgs[i] = fmt.Sprintf("%s at %d:%d", e.Message, e.Span.Start.Line, e.Span.Start.Column)
	}
	return nil, fmt.Errorf("parse error: %s", strings.Join(msgs, "; "))
}

func normalizeStandaloneExpr(parsed ast.Expr, variable string) ast.Expr {
	return normalizeStandaloneExprMode(parsed, variable, false)
}

// normalizeStandaloneExprMode is normalizeStandaloneExpr with the radical rewrites chosen by the
// caller. With branchSafe every rewrite that changes the expression's value on a branch is
// replaced by its branch-safe form or skipped, as the public simplifier does
// (simplifyStringInternalMode): sqrt(a)*sqrt(b) and sqrt(a)/sqrt(b) merge only where
// sqrtMergeIsBranchSafe proves it, (b^p)^q -> b^(p*q) only where it is exact on principal
// branches, and sqrt(1 - sin(u)^2) -> cos(u) (it is |cos u|) is not applied. The limit engine
// normalizes with branchSafe (Ferratica-w8caq): sqrt(x)*sqrt(x+1) at -2 is -sqrt(2), not
// the sqrt(2) of sqrt(x^2+x).
func normalizeStandaloneExprMode(parsed ast.Expr, variable string, branchSafe bool) ast.Expr {
	// The standalone commands (limit, series, derivative, ...) answer for the expression as typed,
	// so no sqrt rewrite that changes its value on a branch is applied here. sqrt(1/z) -> 1/sqrt(z)
	// and sqrt(cot u) -> 1/sqrt(tan u) are off by -1 where z (tan u) is a negative real
	// (Corless-Jeffrey p.32, Aslaksen test 3), and sqrt(p/q) -> sqrt(p)/sqrt(q) is wrong unless q
	// is a positive number: limit(sqrt(1/x), x, -1) came back 1/sqrt(-1) = -i for the true value
	// +i. Only the branch-safe split survives (Ferratica-jr29g).
	parsed = rewriteSqrtRationalArgumentBranchSafe(parsed)
	parsed = rewriteQuadraticSurdDenestingAST(parsed)
	if branchSafe {
		parsed = rewriteSqrtProductBranchSafe(parsed, variable)
	} else {
		parsed = rewriteSqrtProductForVar(parsed, variable)
	}
	parsed = rewriteNestedSqrtChainToPower(parsed, variable)
	if branchSafe {
		parsed = rewriteSqrtQuotientBranchSafe(parsed, variable)
	} else {
		parsed = rewriteSqrtQuotientForVar(parsed, variable)
	}
	parsed = rewriteCbrtCallsToPowers(parsed)
	if branchSafe {
		parsed = rewriteNestedRationalPowersBranchSafe(parsed)
	} else {
		parsed = rewriteNestedRationalPowers(parsed)
	}
	// (1/2)*log((1+u)/(1-u)) is NOT rewritten to arctanh(u) here (rewriteInverseHyperbolicLogForms):
	// the principal logarithm is the conjugate of 2*arctanh(u) for real u > 1, and the builder now
	// prints the two differently (builder_atanh_display_ry8rt.go, Ferratica-ry8rt).
	parsed = rewriteTrigInverseTrigCompositionsMode(parsed, branchSafe)
	if !branchSafe {
		parsed = simplifyPythagoreanIdentityAST(parsed, variable)
	}
	parsed = rewriteExpLogCompositions(parsed)
	parsed = rewriteNeutralElements(parsed)
	parsed = rewriteSameBaseRationalPowerProducts(parsed)
	parsed = rewriteHyperbolicLogComposition(parsed)
	parsed = rewriteHyperbolicParityAST(parsed)
	parsed = rewriteAssumptionSensitiveAST(parsed)
	parsed = rewriteAbsCallsAST(parsed)
	parsed = rewriteSignCallsAST(parsed)
	parsed = rewriteConfluentHypergeometricCallsAST(parsed)
	parsed = rewriteChebyshevHypergeometric2F1ToIncompleteBeta(parsed, variable)
	return parsed
}

func standaloneExprEqual(a, b ast.Expr) bool {
	switch x := a.(type) {
	case nil:
		return b == nil
	case *ast.NumberLiteral:
		y, ok := b.(*ast.NumberLiteral)
		return ok && x != nil && y != nil && x.Value != nil && y.Value != nil && x.Value.Cmp(y.Value) == 0
	case *ast.Symbol:
		y, ok := b.(*ast.Symbol)
		return ok && x != nil && y != nil && x.Name == y.Name
	case *ast.UnaryExpr:
		y, ok := b.(*ast.UnaryExpr)
		return ok && x != nil && y != nil && x.Op == y.Op && standaloneExprEqual(x.Expr, y.Expr)
	case *ast.BinaryExpr:
		y, ok := b.(*ast.BinaryExpr)
		return ok && x != nil && y != nil && x.Op == y.Op && standaloneExprEqual(x.Left, y.Left) && standaloneExprEqual(x.Right, y.Right)
	case *ast.CallExpr:
		y, ok := b.(*ast.CallExpr)
		if !ok || x == nil || y == nil || x.Callee == nil || y.Callee == nil || x.Callee.Name != y.Callee.Name || len(x.Args) != len(y.Args) {
			return false
		}
		for i := range x.Args {
			if !standaloneExprEqual(x.Args[i], y.Args[i]) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

func substituteSubexpressionAST(expr, target, replacement ast.Expr) (ast.Expr, bool) {
	if expr == nil || target == nil || replacement == nil {
		return expr, false
	}
	if standaloneExprEqual(expr, target) {
		return cloneExprAST(replacement), true
	}
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		inner, changed := substituteSubexpressionAST(e.Expr, target, replacement)
		if !changed {
			return expr, false
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: inner}, true
	case *ast.BinaryExpr:
		left, lChanged := substituteSubexpressionAST(e.Left, target, replacement)
		right, rChanged := substituteSubexpressionAST(e.Right, target, replacement)
		if !lChanged && !rChanged {
			return expr, false
		}
		return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}, true
	case *ast.CallExpr:
		if len(e.Args) == 0 {
			return expr, false
		}
		args := make([]ast.Expr, len(e.Args))
		changed := false
		for i, arg := range e.Args {
			args[i], _ = substituteSubexpressionAST(arg, target, replacement)
			changed = changed || !standaloneExprEqual(args[i], arg)
		}
		if !changed {
			return expr, false
		}
		return &ast.CallExpr{Callee: e.Callee, Args: args}, true
	default:
		return expr, false
	}
}

func rewriteHyperbolicParityAST(expr ast.Expr) ast.Expr {
	if expr == nil {
		return nil
	}
	switch e := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol:
		return expr
	case *ast.UnaryExpr:
		if e == nil {
			return expr
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: rewriteHyperbolicParityAST(e.Expr)}
	case *ast.BinaryExpr:
		if e == nil {
			return expr
		}
		return &ast.BinaryExpr{
			Op:    e.Op,
			Left:  rewriteHyperbolicParityAST(e.Left),
			Right: rewriteHyperbolicParityAST(e.Right),
		}
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, a := range e.Args {
			args[i] = rewriteHyperbolicParityAST(a)
		}
		if len(args) == 1 {
			if inner, neg := stripStandaloneSyntacticMinus(args[0]); neg {
				switch strings.ToLower(e.Callee.Name) {
				case "sinh", "tanh", "coth", "csch":
					return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewCall(e.Callee.Name, inner)}
				case "cosh", "sech":
					return ast.NewCall(e.Callee.Name, inner)
				}
			}
		}
		return ast.NewCall(e.Callee.Name, args...)
	default:
		return expr
	}
}

func stripStandaloneSyntacticMinus(expr ast.Expr) (ast.Expr, bool) {
	if expr == nil {
		return nil, false
	}
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e != nil && e.Op == ast.UnaryMinus {
			return cloneExprAST(e.Expr), true
		}
	case *ast.NumberLiteral:
		if e != nil && e.Value != nil && e.Value.Sign() < 0 {
			return ast.NewNumberLiteral(new(big.Rat).Neg(e.Value)), true
		}
	case *ast.BinaryExpr:
		if e == nil {
			return nil, false
		}
		switch e.Op {
		case ast.BinaryMul:
			if coeff, ok := standaloneNegativeNumericFactor(e.Left); ok {
				mag := ast.NewNumberLiteral(coeff)
				if coeff.Cmp(big.NewRat(1, 1)) == 0 {
					return cloneExprAST(e.Right), true
				}
				return ast.NewMul(mag, cloneExprAST(e.Right)), true
			}
			if coeff, ok := standaloneNegativeNumericFactor(e.Right); ok {
				mag := ast.NewNumberLiteral(coeff)
				if coeff.Cmp(big.NewRat(1, 1)) == 0 {
					return cloneExprAST(e.Left), true
				}
				return ast.NewMul(cloneExprAST(e.Left), mag), true
			}
		case ast.BinaryDiv:
			if coeff, ok := standaloneNegativeNumericFactor(e.Left); ok {
				return ast.NewDiv(ast.NewNumberLiteral(coeff), cloneExprAST(e.Right)), true
			}
			if coeff, ok := standaloneNegativeNumericFactor(e.Right); ok {
				return ast.NewDiv(cloneExprAST(e.Left), ast.NewNumberLiteral(coeff)), true
			}
		}
	}
	return nil, false
}

func standaloneNegativeNumericFactor(expr ast.Expr) (*big.Rat, bool) {
	rat, ok := evalNumericRat(expr)
	if !ok || rat == nil || rat.Sign() >= 0 {
		return nil, false
	}
	return new(big.Rat).Neg(rat), true
}

func parseStandalonePoly(expr, variable string) (*PolyOverField, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, err
	}
	p, err := BuildPolyOverField(parsed, variable)
	if err != nil {
		return nil, fmt.Errorf("expression %q is not a polynomial in %s: %w", expr, variable, err)
	}
	return normalizePolyOverFieldInput(p), nil
}

func parseStandaloneRational(expr, variable string) (*RationalFunc, *FieldBuilder, error) {
	return parseStandaloneRationalMode(expr, variable, false)
}

// parseStandaloneRationalMode is parseStandaloneRational with the builder's radical mode chosen by
// the caller. branchSafe refuses every radical identification that holds only up to a root of unity
// (sqrt(x^2) = x, sqrt(1/x) = 1/sqrt(x), sqrt(x)*sqrt(x+1) = sqrt(x^2+x); see
// builder_branch_safe_radicals.go): the error wraps errBranchUnsafeRadical and the caller must
// decline, not retry without the option. The limit engine reads values of the expression as typed
// on principal branches, so it always builds with branchSafe (Ferratica-w8caq).
func parseStandaloneRationalMode(expr, variable string, branchSafe bool) (*RationalFunc, *FieldBuilder, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, nil, err
	}
	parsed = normalizeStandaloneExprMode(parsed, variable, branchSafe)
	builder := NewFieldBuilder(variable)
	builder.SetBranchSafeRadicals(branchSafe)
	rf, err := builder.BuildNormalized(parsed)
	if err != nil {
		return nil, nil, fmt.Errorf("conversion error: %w", err)
	}
	return rf.Simplify(), builder, nil
}

func expandStandaloneExprAST(expr ast.Expr) (ast.Expr, error) {
	if expr == nil {
		return ast.NewNumberLiteral(big.NewRat(0, 1)), nil
	}
	switch e := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol:
		return cloneExprAST(expr), nil
	case *ast.UnaryExpr:
		inner, err := expandStandaloneExprAST(e.Expr)
		if err != nil {
			return nil, err
		}
		switch e.Op {
		case ast.UnaryPlus:
			return inner, nil
		case ast.UnaryMinus:
			return expandStandaloneMulAST(ast.NewNumberLiteral(big.NewRat(-1, 1)), inner), nil
		default:
			return &ast.UnaryExpr{Op: e.Op, Expr: inner}, nil
		}
	case *ast.BinaryExpr:
		left, err := expandStandaloneExprAST(e.Left)
		if err != nil {
			return nil, err
		}
		right, err := expandStandaloneExprAST(e.Right)
		if err != nil {
			return nil, err
		}
		switch e.Op {
		case ast.BinaryAdd:
			return ast.NewAdd(left, right), nil
		case ast.BinarySub:
			return ast.NewSub(left, right), nil
		case ast.BinaryMul:
			return expandStandaloneMulAST(left, right), nil
		case ast.BinaryDiv:
			return ast.NewDiv(left, right), nil
		case ast.BinaryPow:
			exponent, ok := evalNumericRationalConstant(right)
			if ok && exponent != nil && exponent.IsInt() && exponent.Sign() >= 0 {
				n := new(big.Int).Quo(exponent.Num(), exponent.Denom())
				if n.IsInt64() {
					return expandStandalonePowAST(left, int(n.Int64()))
				}
			}
			return ast.NewPower(left, right), nil
		default:
			return &ast.BinaryExpr{Op: e.Op, Left: left, Right: right}, nil
		}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			expandedArg, err := expandStandaloneExprAST(arg)
			if err != nil {
				return nil, err
			}
			args[i] = expandedArg
		}
		return &ast.CallExpr{Callee: &ast.Symbol{Name: e.Callee.Name}, Args: args}, nil
	default:
		return cloneExprAST(expr), nil
	}
}

func expandStandalonePowAST(base ast.Expr, exp int) (ast.Expr, error) {
	if exp < 0 {
		return nil, fmt.Errorf("expand only supports nonnegative integer powers")
	}
	if exp == 0 {
		return ast.NewNumberLiteral(big.NewRat(1, 1)), nil
	}
	if terms := splitStandaloneAdditiveTerms(base); len(terms) == 2 {
		return expandStandaloneBinomialPowAST(terms[0], terms[1], exp), nil
	} else if len(terms) > 2 {
		return expandStandaloneMultinomialPowAST(terms, exp), nil
	}
	var result ast.Expr = ast.NewNumberLiteral(big.NewRat(1, 1))
	var factor ast.Expr = cloneExprAST(base)
	for exp > 0 {
		if exp%2 == 1 {
			result = expandStandaloneMulAST(result, factor)
		}
		exp /= 2
		if exp > 0 {
			factor = expandStandaloneMulAST(factor, factor)
		}
	}
	return result, nil
}

func expandStandaloneBinomialPowAST(a, b ast.Expr, exp int) ast.Expr {
	if exp == 0 {
		return ast.NewNumberLiteral(big.NewRat(1, 1))
	}
	terms := make([]ast.Expr, 0, exp+1)
	for k := 0; k <= exp; k++ {
		coeff := binomialRat(exp, k)
		factors := []ast.Expr{ast.NewNumberLiteral(coeff)}
		if pow := powStandaloneFactorAST(a, exp-k); !isStandaloneOneLiteral(pow) {
			factors = append(factors, pow)
		}
		if pow := powStandaloneFactorAST(b, k); !isStandaloneOneLiteral(pow) {
			factors = append(factors, pow)
		}
		terms = append(terms, multiplyStandaloneFactorsAST(factors...))
	}
	return joinStandaloneAdditiveTerms(terms)
}

func expandStandaloneMultinomialPowAST(additiveTerms []ast.Expr, exp int) ast.Expr {
	if exp == 0 {
		return ast.NewNumberLiteral(big.NewRat(1, 1))
	}
	powers := make([]int, len(additiveTerms))
	terms := make([]ast.Expr, 0)

	var walk func(pos, remaining int)
	walk = func(pos, remaining int) {
		if pos == len(additiveTerms)-1 {
			powers[pos] = remaining
			coeff := multinomialRat(exp, powers)
			factors := []ast.Expr{ast.NewNumberLiteral(coeff)}
			for i, power := range powers {
				if pow := powStandaloneFactorAST(additiveTerms[i], power); !isStandaloneOneLiteral(pow) {
					factors = append(factors, pow)
				}
			}
			terms = append(terms, multiplyStandaloneFactorsAST(factors...))
			return
		}
		for k := remaining; k >= 0; k-- {
			powers[pos] = k
			walk(pos+1, remaining-k)
		}
	}

	walk(0, exp)
	return joinStandaloneAdditiveTerms(terms)
}

func multinomialRat(total int, powers []int) *big.Rat {
	coeff := big.NewRat(1, 1)
	remaining := total
	for _, power := range powers {
		if power == 0 {
			continue
		}
		coeff.Mul(coeff, binomialRat(remaining, power))
		remaining -= power
	}
	return coeff
}

func powStandaloneFactorAST(expr ast.Expr, exp int) ast.Expr {
	switch exp {
	case 0:
		return ast.NewNumberLiteral(big.NewRat(1, 1))
	case 1:
		return cloneExprAST(expr)
	}
	if rat, ok := evalNumericRationalConstant(expr); ok && rat != nil {
		out := big.NewRat(1, 1)
		for i := 0; i < exp; i++ {
			out.Mul(out, rat)
		}
		return ast.NewNumberLiteral(out)
	}
	if unary, ok := expr.(*ast.UnaryExpr); ok && unary != nil && unary.Op == ast.UnaryMinus {
		pow := powStandaloneFactorAST(unary.Expr, exp)
		if exp%2 == 0 {
			return pow
		}
		return negateStandaloneExpr(pow)
	}
	return ast.NewPower(cloneExprAST(expr), ast.NewNumberLiteral(big.NewRat(int64(exp), 1)))
}

func multiplyStandaloneFactorsAST(factors ...ast.Expr) ast.Expr {
	var out ast.Expr = ast.NewNumberLiteral(big.NewRat(1, 1))
	for _, factor := range factors {
		out = rewriteNeutralElements(ast.NewMul(out, factor))
	}
	return out
}

func isStandaloneOneLiteral(expr ast.Expr) bool {
	lit, ok := expr.(*ast.NumberLiteral)
	return ok && lit != nil && lit.Value != nil && lit.Value.Cmp(big.NewRat(1, 1)) == 0
}

func expandStandaloneMulAST(left, right ast.Expr) ast.Expr {
	leftTerms := splitStandaloneAdditiveTerms(left)
	rightTerms := splitStandaloneAdditiveTerms(right)
	if len(leftTerms) == 1 && len(rightTerms) == 1 {
		return ast.NewMul(leftTerms[0], rightTerms[0])
	}
	terms := make([]ast.Expr, 0, len(leftTerms)*len(rightTerms))
	for _, l := range leftTerms {
		for _, r := range rightTerms {
			terms = append(terms, ast.NewMul(cloneExprAST(l), cloneExprAST(r)))
		}
	}
	return joinStandaloneAdditiveTerms(terms)
}

func splitStandaloneAdditiveTerms(expr ast.Expr) []ast.Expr {
	if expr == nil {
		return nil
	}
	switch e := expr.(type) {
	case *ast.BinaryExpr:
		switch e.Op {
		case ast.BinaryAdd:
			left := splitStandaloneAdditiveTerms(e.Left)
			right := splitStandaloneAdditiveTerms(e.Right)
			return append(left, right...)
		case ast.BinarySub:
			left := splitStandaloneAdditiveTerms(e.Left)
			right := splitStandaloneAdditiveTerms(e.Right)
			for i := range right {
				right[i] = negateStandaloneExpr(right[i])
			}
			return append(left, right...)
		}
	case *ast.UnaryExpr:
		if e.Op == ast.UnaryMinus {
			terms := splitStandaloneAdditiveTerms(e.Expr)
			for i := range terms {
				terms[i] = negateStandaloneExpr(terms[i])
			}
			return terms
		}
	}
	return []ast.Expr{cloneExprAST(expr)}
}

func joinStandaloneAdditiveTerms(terms []ast.Expr) ast.Expr {
	if len(terms) == 0 {
		return ast.NewNumberLiteral(big.NewRat(0, 1))
	}
	out := cloneExprAST(terms[0])
	for i := 1; i < len(terms); i++ {
		out = ast.NewAdd(out, cloneExprAST(terms[i]))
	}
	return out
}

func negateStandaloneExpr(expr ast.Expr) ast.Expr {
	if expr == nil {
		return ast.NewNumberLiteral(big.NewRat(0, 1))
	}
	if stripped, ok := stripStandaloneSyntacticMinus(expr); ok {
		return stripped
	}
	return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(expr)}
}

func collectRequiresLaurentSupport(collected *PolyOverField, original *RationalFunc, variable string) bool {
	if collected == nil || original == nil || !rationalFuncDependsOnVar(original, variable) {
		return false
	}
	if collected.Head != nil {
		return false
	}
	if collected.Const == nil {
		return false
	}
	return rationalFuncDependsOnVar(collected.Const, variable)
}

// formatSquarefreeFactorizationStandalone prints Squarefree's [c, A_1, ..., A_m] as the product
// c * A_1 * A_2^2 * ... * A_m^m, built the way formatFactorListStandalone builds a factor list
// (Ferratica-xx7q): every rational scalar is collected into ONE leading constant and every
// factor that is not a bare symbol is parenthesized, so the string re-parses to the input. The
// old formatter printed the multiplicity-1 layer and the content with String() and no
// parentheses, so sqf(-(x-1)^2*(x-2)) came out as "x - 2 * (-x + 1)^2", which parses as
// x - 2*(-x+1)^2, and a content such as "a + 1" came out as "a + 1 * (...)".
//
// The overall constant is element 0 (when a rational number) times, for each non-constant layer
// of multiplicity i, scalar^i, where (key, scalar) = normalizeStandaloneFactorDisplay(layer) is
// the layer's primitive integer form and the rational scalar that was divided out of it (so
// 36x^2+30x+6 with multiplicity 2 prints as (6x^2+5x+1)^2 and contributes 36 to the constant),
// and for each rational constant layer value^i. A non-rational (parametric) element 0 or constant
// layer cannot be folded into a rational, so it is printed as its own parenthesized factor,
// raised to i for a layer. Since Squarefree's element 0 is the exact unit of the identity
// A = c * prod A_i^i (Ferratica-ol8n), the printed product equals A exactly.
func formatSquarefreeFactorizationStandalone(factors []*PolyOverField) string {
	if len(factors) == 0 {
		return "0"
	}
	content := normalizePolyOverFieldInput(factors[0])
	if content.IsZero() {
		return "0"
	}
	overallConst := big.NewRat(1, 1)
	// addConstant folds a constant (degree 0) polynomial c, taken to the power mult, into the
	// overall rational constant, or returns it as a printed factor when it is not rational.
	addConstant := func(c *PolyOverField, mult int) (string, bool) {
		if v, ok := standalonePolyConstantRat(c); ok {
			overallConst.Mul(overallConst, ratPowInt(v, mult))
			return "", false
		}
		return addPowerStandalone(formatStandaloneMultiplicativeFactor(c.String()), mult), true
	}

	parts := make([]string, 0, len(factors))
	loneKey := "" // the multiplicity-1 layer's key; used when it is the only thing printed
	if !content.IsOne() {
		if text, printed := addConstant(content, 1); printed {
			parts = append(parts, text)
		}
	}
	for i := 1; i < len(factors); i++ {
		f := normalizePolyOverFieldInput(factors[i])
		if f.IsZero() || f.IsOne() {
			continue
		}
		if f.Degree() <= 0 {
			if text, printed := addConstant(f, i); printed {
				parts = append(parts, text)
			}
			continue
		}
		key, scalar := normalizeStandaloneFactorDisplay(f)
		overallConst.Mul(overallConst, ratPowInt(scalar, i))
		if i == 1 {
			loneKey = key
			parts = append(parts, formatStandaloneMultiplicativeFactor(key))
		} else {
			parts = append(parts, addPowerStandalone(key, i))
		}
	}
	if len(parts) == 1 && loneKey != "" && overallConst.Cmp(big.NewRat(1, 1)) == 0 {
		// A squarefree polynomial alone (no constant, no other layer) prints bare, as it always
		// did: "6*x^2 + 5*x + 1", not "(6*x^2 + 5*x + 1)".
		return loneKey
	}
	if overallConst.Cmp(big.NewRat(1, 1)) != 0 || len(parts) == 0 {
		parts = append([]string{NewRationalConst(new(big.Rat).Set(overallConst)).String()}, parts...)
	}
	return strings.Join(parts, " * ")
}

func formatFactorListStandalone(factors []*PolyOverField) string {
	if len(factors) == 0 {
		return "1"
	}
	overallConst := big.NewRat(1, 1)
	order := make([]string, 0, len(factors))
	counts := make(map[string]int, len(factors))
	for _, f := range factors {
		f = normalizePolyOverFieldInput(f)
		if f.IsOne() {
			continue
		}
		if f.Degree() == 0 {
			if c, ok := standalonePolyConstantRat(f); ok {
				overallConst.Mul(overallConst, c)
				continue
			}
		}
		key, scalar := normalizeStandaloneFactorDisplay(f)
		overallConst.Mul(overallConst, scalar)
		if _, ok := counts[key]; !ok {
			order = append(order, key)
		}
		counts[key]++
	}
	if overallConst.Sign() == 0 {
		return "0"
	}
	parts := make([]string, 0, len(order))
	if overallConst.Cmp(big.NewRat(1, 1)) != 0 || len(order) == 0 {
		parts = append(parts, NewRationalConst(new(big.Rat).Set(overallConst)).String())
	}
	for _, key := range order {
		count := counts[key]
		if count <= 1 {
			parts = append(parts, formatStandaloneMultiplicativeFactor(key))
			continue
		}
		parts = append(parts, addPowerStandalone(key, count))
	}
	if len(parts) == 0 {
		return "1"
	}
	return strings.Join(parts, " * ")
}

func standalonePolyConstantRat(f *PolyOverField) (*big.Rat, bool) {
	if f == nil || f.IsZero() || f.Degree() != 0 {
		return nil, false
	}
	return rationalFuncAsRat(coeffAtPolyOverField(f, 0))
}

func normalizeStandaloneFactorDisplay(f *PolyOverField) (string, *big.Rat) {
	f = normalizePolyOverFieldInput(f)
	if f == nil || f.IsZero() {
		return "0", big.NewRat(1, 1)
	}
	if f.Degree() <= 0 {
		return f.String(), big.NewRat(1, 1)
	}

	intPoly, _, err := toIntPoly(f)
	if err != nil || intPoly == nil {
		return f.String(), big.NewRat(1, 1)
	}
	primInt := normalizePrimitivePolyInt(intPoly)
	if primInt == nil {
		return f.String(), big.NewRat(1, 1)
	}
	primPoly := normalizePolyOverFieldInput(intPolyToRational(primInt, f.Var))
	leadOrig, okOrig := rationalFuncAsRat(coeffAtPolyOverField(f, f.Degree()))
	leadPrim, okPrim := rationalFuncAsRat(coeffAtPolyOverField(primPoly, primPoly.Degree()))
	if !okOrig || !okPrim || leadPrim == nil || leadPrim.Sign() == 0 {
		return primPoly.String(), big.NewRat(1, 1)
	}
	scalar := new(big.Rat).Quo(leadOrig, leadPrim)
	return primPoly.String(), scalar
}

func formatGroebnerBasisElementStandalone(p *PolyMV) string {
	if p == nil || p.IsZero() {
		return "0"
	}
	dense := polyMVToDense(p)
	intDense, _, err := denseToIntegralPrimitive(dense)
	if err != nil || len(intDense) == 0 {
		return p.String()
	}
	mv := densePolyToPolyMV(intDense)
	if mv == nil || mv.IsZero() {
		return p.String()
	}
	if mv.Sign() < 0 {
		mv = mv.Neg()
	}
	return mv.String()
}

func formatStandaloneMultiplicativeFactor(expr string) string {
	expr = strings.TrimSpace(expr)
	if expr == "" {
		return expr
	}
	if needsParensForStandaloneMultiplicativeFactor(expr) {
		return "(" + expr + ")"
	}
	return expr
}

func needsParensForStandaloneMultiplicativeFactor(expr string) bool {
	expr = strings.TrimSpace(expr)
	if expr == "" {
		return false
	}
	if isStandaloneGroupedPower(expr) {
		return false
	}
	if strings.HasPrefix(expr, "(") && strings.HasSuffix(expr, ")") {
		return false
	}
	return strings.Contains(expr, " ") ||
		strings.Contains(expr, "+") ||
		strings.Contains(expr, "-") ||
		strings.Contains(expr, "*") ||
		strings.Contains(expr, "/")
}

func formatPartialFractionStandalone(pf *PartialFractionResult) string {
	if pf == nil {
		return "0"
	}
	parts := make([]string, 0, len(pf.Terms)+1)
	if pf.PolynomialPart != nil {
		polyPart := normalizePolyOverFieldInput(pf.PolynomialPart)
		if !polyPart.IsZero() {
			parts = append(parts, polyPart.String())
		}
	}
	for _, term := range pf.Terms {
		den := normalizePolyOverFieldInput(term.Denominator)
		if den.IsZero() {
			continue
		}
		for i, num := range term.Numerators {
			n := normalizePolyOverFieldInput(num)
			if n.IsZero() {
				continue
			}
			parts = append(parts, formatPartialFractionDisplayTerm(n, den, i+1))
		}
	}
	if len(parts) == 0 {
		return "0"
	}
	return strings.Join(parts, " + ")
}

func formatPartialFractionDisplayTerm(num, den *PolyOverField, power int) string {
	num, den = normalizePartialFractionDisplayTerm(num, den, power)

	denPart := den.String()
	if power > 1 {
		denPart = addPowerStandalone(denPart, power)
	}

	if scaledNum, lcm, ok := extractRationalDenominatorScaleForDisplay(num); ok {
		numPart := scaledNum.String()
		if lcm != nil && lcm.Cmp(big.NewInt(1)) != 0 {
			denPart = formatScaledDenominatorForDisplay(lcm, denPart)
		}
		return formatStandaloneQuotient(numPart, denPart)
	}

	return formatStandaloneQuotient(num.String(), denPart)
}

func normalizePartialFractionDisplayTerm(num, den *PolyOverField, power int) (*PolyOverField, *PolyOverField) {
	num = normalizePolyOverFieldInput(num)
	den = normalizePolyOverFieldInput(den)
	if den.IsZero() {
		return num, den
	}

	lc := den.LeadingCoeff()
	if lc == nil || lc.IsZero() || lc.IsOne() {
		return num, den
	}

	normalizedDen, err := den.DivByCoeff(lc)
	if err != nil {
		return num, den
	}
	scale := powRationalFunc(lc, power)
	normalizedNum, err := num.DivByCoeff(scale)
	if err != nil {
		return num, den
	}
	return normalizePolyOverFieldInput(normalizedNum), normalizePolyOverFieldInput(normalizedDen)
}

func extractRationalDenominatorScaleForDisplay(p *PolyOverField) (*PolyOverField, *big.Int, bool) {
	p = normalizePolyOverFieldInput(p)
	if p.IsZero() {
		return NewPolyOverFieldZero(), big.NewInt(1), true
	}

	lcm := big.NewInt(1)
	updateLCM := func(r *RationalFunc) bool {
		rat, ok := rationalFuncAsRat(r.Simplify())
		if !ok || rat == nil {
			return false
		}
		den := rat.Denom()
		prod := new(big.Int).Mul(lcm, den)
		gcd := new(big.Int).GCD(nil, nil, lcm, den)
		lcm = prod.Div(prod, gcd)
		return true
	}

	if p.Const != nil && !p.Const.IsZero() {
		if !updateLCM(p.Const) {
			return nil, nil, false
		}
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		if !updateLCM(t.Coeff) {
			return nil, nil, false
		}
	}

	if lcm.Cmp(big.NewInt(1)) == 0 {
		return p, big.NewInt(1), true
	}
	scaled := p.Mul(NewPolyOverFieldConst(NewRationalConst(new(big.Rat).SetInt(lcm))))
	return normalizePolyOverFieldInput(scaled), lcm, true
}

func formatScaledDenominatorForDisplay(scale *big.Int, den string) string {
	if scale == nil || scale.Sign() == 0 || scale.Cmp(big.NewInt(1)) == 0 {
		return den
	}
	return scale.String() + "*" + wrapStandaloneDenominatorFactor(den)
}

func formatStandaloneQuotient(num, den string) string {
	num = strings.TrimSpace(num)
	den = strings.TrimSpace(den)
	if num == "" {
		num = "0"
	}
	if den == "" {
		return num
	}
	if needsParensForStandaloneNumerator(num) {
		num = "(" + num + ")"
	}
	if needsParensForStandaloneDenominator(den) {
		den = "(" + den + ")"
	}
	return num + "/" + den
}

func wrapStandaloneDenominatorFactor(den string) string {
	den = strings.TrimSpace(den)
	if needsParensForStandaloneDenominator(den) {
		return "(" + den + ")"
	}
	return den
}

func needsParensForStandaloneNumerator(expr string) bool {
	expr = strings.TrimSpace(expr)
	if expr == "" {
		return false
	}
	if strings.HasPrefix(expr, "-") {
		rest := strings.TrimSpace(expr[1:])
		return rest == "" || strings.Contains(rest, " ") || strings.Contains(rest, "+") || strings.Contains(rest, "-")
	}
	return strings.Contains(expr, " ") || strings.Contains(expr, "+") || strings.Contains(expr, "-")
}

func needsParensForStandaloneDenominator(expr string) bool {
	expr = strings.TrimSpace(expr)
	if expr == "" {
		return false
	}
	if isStandaloneGroupedPower(expr) {
		return false
	}
	if strings.Contains(expr, " ") || strings.Contains(expr, "+") || strings.Contains(expr, "-") || strings.Contains(expr, "*") || strings.Contains(expr, "/") {
		return true
	}
	return false
}

func isStandaloneGroupedPower(expr string) bool {
	expr = strings.TrimSpace(expr)
	if !strings.HasPrefix(expr, "(") {
		return false
	}
	depth := 0
	for i, r := range expr {
		switch r {
		case '(':
			depth++
		case ')':
			depth--
			if depth == 0 {
				if i+1 >= len(expr) || expr[i+1] != '^' {
					return false
				}
				exp := expr[i+2:]
				if exp == "" {
					return false
				}
				for _, er := range exp {
					if er < '0' || er > '9' {
						return false
					}
				}
				return i == len(expr)-len(exp)-2
			}
		}
	}
	return false
}

func addPowerStandalone(base string, exp int) string {
	base = strings.TrimSpace(base)
	if exp <= 1 {
		return base
	}
	if needsParensForPowerStandalone(base) {
		base = "(" + base + ")"
	}
	return base + "^" + strconv.Itoa(exp)
}

func needsParensForPowerStandalone(expr string) bool {
	return strings.Contains(expr, " + ") ||
		strings.Contains(expr, " - ") ||
		strings.Contains(expr, "*") ||
		strings.Contains(expr, "/")
}
