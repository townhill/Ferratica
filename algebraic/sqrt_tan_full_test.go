package algebraic

import (
	"ferratica/parser"
	"ferratica/polynomial"
	"testing"
)

func TestSqrtTanFullIntegration(t *testing.T) {
	// Build sqrt(tan(x))
	builder := polynomial.NewFieldBuilder("x")

	parsed, errs := parser.Parse("sqrt(tan(x))")
	if len(errs) > 0 {
		t.Fatalf("Parse failed: %v", errs)
	}

	fPoly, err := builder.Build(parsed)
	if err != nil {
		t.Fatalf("Build failed: %v", err)
	}

	field := builder.Field
	t.Logf("Field: %s", field.String())
	t.Logf("fPoly: %v", fPoly.String())

	// Find the algebraic extension
	var algExt *polynomial.Extension
	for _, ext := range field.Extensions {
		if ext.Type == polynomial.ExtensionAlgebraic {
			algExt = ext
			break
		}
	}

	if algExt == nil {
		t.Fatal("No algebraic extension found")
	}

	// Find the tan extension (the parent of the algebraic extension)
	var tanExt *polynomial.Extension
	for _, ext := range field.Extensions {
		if ext.Type == polynomial.ExtensionTan {
			tanExt = ext
			break
		}
	}

	baseVar := "x"
	if tanExt != nil {
		baseVar = tanExt.Var // e.g., "u1"
	}

	// Build the AlgebraicExtension
	ext := NewAlgebraicExtension(algExt.MinimalPoly, baseVar, algExt.Var)

	t.Logf("AlgebraicExtension BaseVar: %s", ext.BaseVar)
	t.Logf("AlgebraicExtension ExtVar: %s", ext.ExtVar)
	t.Logf("AlgebraicExtension MinimalPoly: %v", ext.MinimalPoly.String())

	// Compute integral basis
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("IntegralBasis failed: %v", err)
	}
	t.Logf("Integral basis computed, genus = %d", Genus(basis))

	// Build the integrand f = y (just the algebraic variable)
	yPoly := polynomial.NewPolyOverFieldVar(algExt.Var)
	f := NewAlgebraicFunction(yPoly, ext)
	t.Logf("Integrand f = %v", f.Rep.String())

	// Try IntegrateLogPart directly
	D := field.DerivOp
	t.Logf("Calling IntegrateLogPart with D = %v", D)

	for varName, derivRat := range D.VarDeriv {
		t.Logf("D.VarDeriv[%s] = %v (Num.Degree=%d, Den.Degree=%d)",
			varName, derivRat.String(), derivRat.Num.Degree(), derivRat.Den.Degree())
	}

	logTerms, logErr := IntegrateLogPart(f, basis, D, nil, nil)
	if logErr != nil {
		t.Logf("IntegrateLogPart error: %v", logErr)
	} else {
		t.Logf("IntegrateLogPart returned %d log terms", len(logTerms))
		for i, term := range logTerms {
			if term.IsAlgebraic() {
				t.Logf("  Term %d: algebraic coeff poly = %v", i, term.CoeffPoly.String())
			} else {
				t.Logf("  Term %d: coeff = %v, arg = %v", i, term.Coeff.String(), term.Argument.Rep.String())
			}
		}
	}
}
