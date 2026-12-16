package polynomial

// The post-failure route of the termwise hypergeometric integration (integrate_sfh_termwise.go has the
// mathematics), and the outcome of an integrand in a function the exact core has no generator for.
//
// AFFINE ARGUMENTS. For F(a + b*x) with a != 0 the integrand is rewritten in t = a + b*x (the chain rule,
// sfbpEngine.affineChange) and expanded, so that (c + d*x)^k*FresnelS(a + b*x)^2 is a polynomial in t times
// FresnelS(t)^2; the answer is written back with t = a + b*x.
//
// ACCEPTANCE. verifyHypergeometricAnswerByComplexAD of the answer against the ORIGINAL integrand; the
// HypergeometricPFQ evaluator is special_function_pfq.go. A decline is "not handled", never a verdict.

import (
	"fmt"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// sfhAtomKinds are the functions the route has blocks for (sfhBlocks).
var sfhAtomKinds = map[string]bool{
	"erf": true, "erfc": true, "erfi": true, "fresnels": true, "fresnelc": true, "si": true, "ci": true,
	"shi": true, "chi": true, "ei": true, "e1": true, "gammaupper": true,
}

// sfhShapeAccepts reports an integrand whose special functions are all of the route's kinds, at least one.
func sfhShapeAccepts(e ast.Expr, variable string) bool {
	atoms := sfbpAtomsOf(e, variable)
	if len(atoms) == 0 {
		return false
	}
	for _, a := range atoms {
		if !sfhAtomKinds[a.kind] {
			return false
		}
	}
	return true
}

func sfhNewEngine(e ast.Expr, variable string, params []string) *sfhEngine {
	return &sfhEngine{
		variable: variable,
		sf:       &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}},
		samples:  sfhSamples(collectFreeParams(e, variable)),
		work:     4 * sfhMaxTerms,
	}
}

// sfhAnswers returns the candidate texts of the antiderivative (tidied first, then as assembled).
func sfhAnswers(expr ast.Expr, variable string, params []string) ([]string, bool) {
	normal := sfbpNormalForm(cloneExprAST(expr), variable)
	if !sfhShapeAccepts(normal, variable) {
		return nil, false
	}
	engine := sfhNewEngine(normal, variable, params)
	back := func(e ast.Expr) ast.Expr { return e }
	work := normal
	first := sfbpAtomsOf(normal, variable)[0]
	if rho, _, ok := engine.shape(first.arg); ok && rho == 1 {
		if _, _, monomial := engine.monomialArgument(first.arg); !monomial {
			image, t, u, okC := engine.sf.affineChange(normal)
			if !okC {
				return nil, false
			}
			inT := &sfbpEngine{variable: t, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
			work = inT.tidy(inT.sfbpTidyArguments(image))
			engine = sfhNewEngine(work, t, params)
			back = func(e ast.Expr) ast.Expr { return substituteSymbolAST(e, t, u) }
		}
	}
	answer, ok := engine.sum(work, 0)
	if !ok {
		return nil, false
	}
	answer = back(sfhFold(answer))
	raw := sfbpKey(answer)
	out := []string{}
	display := &sfbpEngine{variable: variable, params: params}
	if shown := display.display(answer); shown != raw {
		out = append(out, shown)
	}
	return append(out, raw), true
}

func sfhRun(parsed ast.Expr, variable string, params []string) (answers []string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "special-function-hypergeometric panic: %v\n", r)
			}
			answers, ok = nil, false
		}
	}()
	return sfhAnswers(parsed, variable, params)
}

// specialFunctionHypergeometricFallbackOutcome is the post-failure route of integrateExprPipeline.
func specialFunctionHypergeometricFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !sfbpHasAtom(parsed, variable) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	answers, ok := sfhRun(parsed, variable, params)
	if !ok {
		return nil, false
	}
	for _, answer := range answers {
		ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
		if !ver.Certifies() {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "special-function-hypergeometric not certified on %q: %s (%s)\n", expr, answer, ver.Details)
			}
			continue
		}
		reason := "Termwise integration of the function's hypergeometric series (NIST Handbook 16.2.1 with 6.6, 7.6, 8.5.1), " +
			"Kummer's transformation for Gaussian products (13.2.39) and integration by parts; " +
			"the answer was checked against the original integrand."
		if failed != nil {
			reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
		}
		return sfbpOutcome(expr, variable, opts, user, answer, ver, "special-function-hypergeometric", "Termwise Hypergeometric Integration", reason), true
	}
	return nil, false
}

// sfhCoreCannotRead reports a conversion error of the exact core on an integrand that calls a function the
// core's towers have no generator for, while the system knows it (a derivative rule in
// string_support_derivative.go, an evaluator in cdEval and the by-parts routes): erfi, Shi, Chi and
// E_n(z) = Ei(n, z), and the unspecified functions of the abstract-function route. Such an integrand is
// "not handled" by the core, not an error of the request.
func sfhCoreCannotRead(expr string, err error) bool {
	if err == nil || !strings.Contains(err.Error(), "conversion error") {
		return false
	}
	// An unspecified function f(x) or Derivative(n)(f)(x) (integrate_abstract_function.go) likewise.
	if hasAbstractFunctionCall(expr) {
		return true
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return false
	}
	found := false
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.CallExpr:
			if n.Callee != nil {
				switch name := strings.ToLower(strings.TrimSpace(n.Callee.Name)); {
				case len(n.Args) == 1 && (name == "erfi" || name == "shi" || name == "chi"):
					found = true
				case len(n.Args) == 2 && name == "ei":
					found = true
				}
			}
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(parsed)
	return found
}

// sfhCoreUnreadOutcome is what the pipeline holds in place of that error: no antiderivative and no
// verdict, so the post-failure chain runs and a decline prints as one.
func sfhCoreUnreadOutcome(expr, variable string) *IntegrationOutcome {
	result := &IntegrationOutcome{
		Expr:      expr,
		Variable:  variable,
		Status:    IntegrationStatusUnsupported,
		Formatted: UndecidedIntegralText,
		Certificate: &IntegrationCertificate{
			Engine: "service-postcore-substitution",
			Method: "exact-core-cannot-read",
			Reason: "The exact core has no generator for erfi, Shi, Chi, E_n(z) or an unspecified function: these integrands go to the routes that read them.",
		},
	}
	result.Semantics = classifyIntegrationOutcomeSemantics(result)
	return result
}
