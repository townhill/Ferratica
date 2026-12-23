package polynomial

import (
	"ferratica/ast"
	"ferratica/parser"
	"errors"
	"fmt"
	"strings"
)

// SimplifyString parses an expression and applies the CAS simplification pipeline.
func SimplifyString(expr string, variable string, tracers ...Tracer) (string, error) {
	return simplifyStringInternal(expr, variable, tracers...)
}

// SimplifyStringWithRenderMode simplifies an expression and renders it in the
// requested output syntax. PNG rendering is not currently supported.
func SimplifyStringWithRenderMode(expr string, variable string, syntax OutputSyntax, tracers ...Tracer) (string, error) {
	// Public output is read as an identity, so its radical rewrites must hold on every branch.
	out, err := "", error(nil)
	if _, ok := readCases(expr); ok {
		out, err = SimplifyExactString(expr)
	} else {
		out, err = simplifyStringInternalMode(expr, variable, true, tracers...)
	}
	if err != nil {
		return "", err
	}
	syntax = NormalizeOutputSyntax(syntax)
	if syntax == OutputSyntaxPNG {
		return "", fmt.Errorf("png output is not supported for simplify; use text or latex")
	}
	if syntax == OutputSyntaxText {
		out = complexLiteralPublicNotation(out) // (1+1i) -> (1 + i), Ferratica-3cyz1
	}
	return RenderIntegrationOutput(out, syntax), nil
}

func simplifyStringInternal(expr string, variable string, tracers ...Tracer) (string, error) {
	return simplifyStringInternalMode(expr, variable, false, tracers...)
}

// simplifyStringInternalMode simplifies expr. With branchSafe, square roots are merged or split
// only where the rewrite holds for every complex value on principal branches
// (sqrtMergeIsBranchSafe, rewriteSqrtRationalArgumentBranchSafe; Ferratica-d0i8):
// sqrt(x)*sqrt(x+1) is not sqrt(x^2+x) for x < -1.
func simplifyStringInternalMode(expr string, variable string, branchSafe bool, tracers ...Tracer) (string, error) {
	if branchSafe {
		// The public simplifier answers for the expression as a function: 0/0 is none
		// (undefined_input.go, Ferratica-ptw84).
		if err := CheckExpressionDefinedString(expr); err != nil {
			return "", err
		}
	}
	if strings.TrimSpace(variable) == "" {
		variable = "x"
	}

	var tracer Tracer = NoOpTracer{}
	if len(tracers) > 0 && tracers[0] != nil {
		tracer = tracers[0]
	}

	tracer.PushSection("Parse and Normalize")
	tracer.AddStep("Expression", "", expr)
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		msgs := make([]string, len(errs))
		for i, e := range errs {
			msgs[i] = fmt.Sprintf("%s at %d:%d", e.Message, e.Span.Start.Line, e.Span.Start.Column)
		}
		tracer.PopSection()
		return "", fmt.Errorf("parse error: %s", strings.Join(msgs, "; "))
	}

	// sin, cos and tan at a multiple of pi/2 have exact values (foldKnownZeroValues). Read them
	// before the field is built: its half-angle generator sin(c)/(1 + cos(c)) is 0/0 at c = pi, so
	// 1 + cos(pi) came out as 2/((sin(pi)/(1 + cos(pi)))^2 + 1), an expression with no value for
	// the number 0, and int(sin(x), x, 0, pi) likewise (Ferratica-jv44s).
	parsed = foldKnownZeroValues(parsed)
	// Rational values at the other multiples of pi/12: tan(pi/4) = 1, cos(pi/3) = 1/2
	// (Ferratica-3cyz1).
	parsed = foldRationalTrigValues(parsed)
	if branchSafe {
		parsed = foldGaussianConstants(parsed) // (1+i)^2 = 2*i, exactly (Ferratica-3cyz1)
	}

	if branchSafe {
		// sqrt(1/z) -> 1/sqrt(z) and sqrt(cot u) -> 1/sqrt(tan u) are wrong exactly when z (resp.
		// tan u) is a negative real: sqrt(1/(-1)) = i but 1/sqrt(-1) = -i (Corless-Jeffrey p.32,
		// Aslaksen test 3: sqrt(1/z) = exp(pi*i*K(-ln z))/sqrt(z); Ferratica-jr29g). A
		// positive rational radicand still evaluates, in rewriteSqrtRationalArgumentBranchSafe.
		parsed = rewriteSqrtRationalArgumentBranchSafe(parsed)
	} else {
		parsed = rewriteSqrtReciprocal(parsed)
		parsed = rewriteSqrtReciprocal(parsed)
		parsed = rewriteSqrtRationalArgument(parsed)
	}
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
	parsed = rewriteTrigInverseTrigCompositionsMode(parsed, branchSafe)
	if !branchSafe {
		// sqrt(1-sin(u)^2) -> cos(u) and sqrt(1 +- sin u) -> sin(u/2) +- cos(u/2) are |cos u| and
		// |sin(u/2) +- cos(u/2)| on the real line (Ferratica-64obz).
		parsed = simplifyPythagoreanIdentityAST(parsed, variable)
	}
	parsed = rewriteExpLogCompositions(parsed)
	parsed = rewriteNeutralElements(parsed)
	parsed = rewriteSameBaseRationalPowerProducts(parsed)
	parsed = rewriteHyperbolicLogComposition(parsed)
	parsed = rewriteHyperbolicParityAST(parsed)
	parsed = rewriteExactMulDivCancellation(parsed)
	parsed = rewriteAssumptionSensitiveAST(parsed)
	parsed = rewriteAbsCallsAST(parsed)
	parsed = rewriteSignCallsAST(parsed)
	parsed = rewriteConfluentHypergeometricCallsAST(parsed)
	parsed = simplifyKnownConstantCallsAST(parsed)
	parsed = rewriteNeutralElements(parsed)
	tracer.PopSection()

	tracer.PushSection("Choose Differential Field Representation")
	standalone := func() string {
		return FinalizeOutput(ast.Format(rewriteNeutralElements(parsed)), OutputFinalizeOptions{
			Variable:                      variable,
			ApplyLegacyTrigSimplification: true,
			PreserveAdditiveConstants:     true,
			BranchSafe:                    branchSafe,
		})
	}
	if containsAbsLikeCall(parsed) || containsSignLikeCall(parsed) || containsConfluentHypergeometricLikeCall(parsed) {
		tracer.AddStep("Bypass", "Expression retains standalone-only function calls after normalization, so simplification stays in the standalone AST layer instead of differential-field conversion.", "")
		tracer.PopSection()
		return standalone(), nil
	}
	builder := NewFieldBuilder(variable)
	// The differential-field builder identifies radicals that agree only up to a root of unity
	// (sqrt(x^2) = x, sqrt(x)*sqrt(x+1) = sqrt(x^2+x)); public output must hold on principal
	// branches, so it refuses those and the radicals stay as written (Ferratica-64obz).
	builder.SetBranchSafeRadicals(branchSafe)
	rf, err := builder.BuildNormalized(parsed)
	if err != nil {
		if branchSafe && errors.Is(err, errBranchUnsafeRadical) {
			tracer.AddStep("Bypass", "A radical rewrite of the differential-field conversion is valid only up to a root of unity, so simplification stays in the standalone AST layer: "+err.Error(), "")
			tracer.PopSection()
			return standalone(), nil
		}
		tracer.PopSection()
		return "", fmt.Errorf("conversion error: %w", err)
	}
	tracer.PopSection()

	simplified := SimplifyCASRationalWithTracer(rf, nil, tracer, "CAS Simplification Pipeline")
	if simplified == nil {
		return "", fmt.Errorf("simplification failed")
	}

	out := FinalizeOutput(simplified.String(), OutputFinalizeOptions{
		Variable:                      variable,
		Builder:                       builder,
		ApplyLegacyTrigSimplification: true,
		PreserveAdditiveConstants:     true,
		BranchSafe:                    branchSafe,
	})
	return out, nil
}
