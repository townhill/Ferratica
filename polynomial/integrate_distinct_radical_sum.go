package polynomial

import (
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// Splitting a sum whose summands live in DIFFERENT algebraic extensions.
//
// ∫(f + g) dx = ∫f dx + ∫g dx is linearity — exact, not a heuristic. The reason it has to run
// BEFORE the exact core is that the core builds one field for the whole integrand, so a sum
// like
//
//	1/((1+x)^2*sqrt(x^2-i)) + 1/((1+x)^2*sqrt(x^2+i))
//
// forces the compositum of two distinct quadratic extensions and grinds without returning,
// even though each summand integrates on its own in ~0.3s. A post-failure fallback cannot help
// because the core never returns to fall back from; the existing additive fallback
// (tryIntegrateSumFallback) sits in the string route, downstream of the core.
//
// The gate is deliberately narrow: only a top-level sum that genuinely spans more than one
// radicand, where splitting strictly reduces the number of radicands each sub-problem must
// carry. Sums over a single shared radical are left alone, so the ordinary routes keep their
// existing behaviour and answer presentation.

// integrateBySplittingDistinctRadicalSum integrates a top-level sum term-by-term when its
// summands carry different radicands. It reports false whenever the gate does not apply or any
// summand fails to produce a usable elementary primitive, leaving the caller's normal path
// untouched.
func integrateBySplittingDistinctRadicalSum(expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || strings.TrimSpace(expr) == "" {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	terms := collectAddTerms(parsed)
	if len(terms) < 2 {
		return nil, false
	}
	// Only split when the constant field is EXTENDED (a symbolic parameter, or the imaginary
	// unit). Over plain rational radicands the dedicated radical-compositum route handles such
	// sums well and produces the canonical logarithmic form that its regression tests pin —
	// splitting there would bypass it and return an equivalent-but-different presentation
	// (arcsinh(x) + arcsinh(x/2) instead of the log form). The hang only appears once the
	// compositum sits over an enlarged constant field.
	if !mentionsSymbolicParameter(parsed, variable) {
		return nil, false
	}
	whole := distinctRadicandKeys(parsed, variable)
	if len(whole) < 2 {
		// A single shared radical builds one extension; the core handles that fine.
		return nil, false
	}
	// Splitting must strictly simplify: every summand has to carry fewer radicands than the
	// whole, otherwise the compositum is inside one term and the split gains nothing.
	for _, t := range terms {
		if len(distinctRadicandKeys(t, variable)) >= len(whole) {
			return nil, false
		}
	}

	pieces := make([]string, 0, len(terms))
	// anyPending: a summand shipped as pending review (Ferratica-6mvdk). The sum is then
	// pending review too: it is only as certain as its least certain summand. The summand's answer is
	// still accepted, exactly as when it was labelled verified, so nothing stops shipping; and the sum
	// carries no Verification record (it never did), so outer routes still do not take it as evidence.
	anyPending := false
	// Only claim verification if EVERY summand's own integration was verified. Linearity is
	// exact, so the split itself adds no doubt — but inheriting an unverified summand and
	// reporting the sum as verified is precisely the false-certification that made
	// Ferratica-f4yx a silent wrong answer.
	allVerified := true
	for _, t := range terms {
		termStr := strings.TrimSpace(formatExpr(t))
		if termStr == "" {
			return nil, false
		}
		sub, err := IntegrateExpr(termStr, variable, &IntegrateOptions{
			AllowSplit:      opts.AllowSplit,
			AllowHeuristics: opts.AllowHeuristics,
			Verify:          opts.Verify,
			DisplayMode:     opts.DisplayMode,
			Params:          opts.Params,
			TimeLimit:       opts.TimeLimit,
		}, tracers...)
		if err != nil || sub == nil {
			return nil, false
		}
		got := strings.TrimSpace(sub.Formatted)
		if got == "" || isNonElementaryOutputString(got) || containsExposedInternalVar(got, variable) {
			return nil, false
		}
		if sub.Certificate == nil || !sub.Certificate.Verified {
			// A pending-review summand has Verified=false, so it also stops the sum from being Verified.
			allVerified = false
		}
		if outcomeIsPendingReview(sub) {
			anyPending = true
		}
		pieces = append(pieces, "("+got+")")
	}

	return &IntegrationOutcome{
		Expr:      expr,
		Variable:  variable,
		Formatted: normalizeRedundantSymbolParens(strings.Join(pieces, " + ")),
		Certificate: &IntegrationCertificate{
			Engine:   "distinct-radical-sum-split",
			Method:   "linearity-over-distinct-algebraic-extensions",
			Verified: allVerified,
			Reason:   "∫(f+g)dx = ∫f dx + ∫g dx; the summands live in different algebraic extensions, so each was integrated in its own field rather than in their compositum (verified only when every summand's own integration was verified)",
		},
		Status:    IntegrationStatusSuccess,
		Semantics: pendingSemantics(anyPending),
	}, true
}

// distinctRadicandKeys returns the set of distinct radicands appearing under a fractional power
// or a sqrt/cbrt call in e, keyed by their printed form together with the root degree. Only
// radicands that involve the integration variable count — a radical of a constant (sqrt(2))
// enlarges the constant field, not the tower, and is handled elsewhere.
func distinctRadicandKeys(e ast.Expr, variable string) map[string]struct{} {
	keys := map[string]struct{}{}
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if n == nil {
			return
		}
		switch t := n.(type) {
		case *ast.CallExpr:
			if t.Callee != nil && len(t.Args) == 1 {
				switch strings.ToLower(t.Callee.Name) {
				case "sqrt":
					if exprContainsSymbol(t.Args[0], variable) {
						keys["2:"+formatExpr(t.Args[0])] = struct{}{}
					}
				case "cbrt":
					if exprContainsSymbol(t.Args[0], variable) {
						keys["3:"+formatExpr(t.Args[0])] = struct{}{}
					}
				}
			}
			for _, a := range t.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			if t.Op == ast.BinaryPow {
				if q, ok := evalNumericRationalConstant(t.Right); ok && q != nil && !q.IsInt() &&
					exprContainsSymbol(t.Left, variable) {
					keys[q.Denom().String()+":"+formatExpr(t.Left)] = struct{}{}
				}
			}
			walk(t.Left)
			walk(t.Right)
		case *ast.UnaryExpr:
			walk(t.Expr)
		}
	}
	walk(e)
	return keys
}
