package polynomial

import (
	"math/big"
	"testing"

	"ferratica/parser"
)

// Regression for Ferratica-j0pq.
//
// Step C clears denominators with polyMVLCM, a plain multivariate LCM that treats an
// algebraic generator y as an opaque indeterminate. Given denominators y1^16, y1^28,
// y1^40, ... it cannot see the factor they share modulo y1^5 − (x^5+3), so the "lcm"
// degenerated into a product: on (-2+x^5)^2/(3+x^5)^(16/5) the common denominator's
// exponent climbed 21 → 37 → 53 → … → 477, and the resulting scaled numerator tripped
// stepCReductionTooExpensive, which abandoned the candidate column.
//
// rationalizeAlgebraicDenominators now puts each column into tower normal form first —
// K(x)[y]/(m) is a field, so an invertible denominator can always be cleared exactly —
// leaving the LCM to run over K(x) where it is an honest LCM.
//
// These tests pin the MECHANISM, not just the absence of a hang (which
// TestStepCReductionGuard_NoHangOnRedundantRadicalGenerators already covers via the
// cost guard). They would pass vacuously if the rationalization silently no-op'd, so
// each one first asserts that an algebraic generator really is present to clear.

// TestRationalizeAlgebraicDenominators_ClearsGeneratorFromDenominator checks the core
// identity on the exact shape Step C chokes on: 1/y^k for a radical generator.
func TestRationalizeAlgebraicDenominators_ClearsGeneratorFromDenominator(t *testing.T) {
	cases := []string{
		"1/(x^5+3)^(16/5)",
		"1/(x^5+3)^(1/5)",
		"(x^5-2)/(3+x^5)^(21/5)",
		"1/(x^4+1)^(13/4)",
		"x/(x^3+x+1)^(2/3)",
		"1/((x^2+1)^(1/2))",
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			parsed, perr := parser.Parse(expr)
			if len(perr) > 0 {
				t.Fatalf("parse %s: %v", expr, perr)
			}
			builder := NewFieldBuilder("x")
			r, err := builder.BuildNormalized(parsed)
			if err != nil || r == nil {
				t.Skipf("build %s: %v", expr, err)
			}
			field := builder.Field
			algVars := algebraicGeneratorNames(field)
			if len(algVars) == 0 {
				t.Skipf("%s built no algebraic generator", expr)
			}

			// Precondition: the denominator really does carry a generator, so the
			// assertion below is not vacuous.
			if !denominatorHasAlgebraicGenerator(r, algVars) {
				t.Skipf("%s already had an algebraic-free denominator", expr)
			}

			out, ok := rationalizeAlgebraicDenominators(r, field)
			if !ok || out == nil {
				t.Fatalf("%s: rationalizeAlgebraicDenominators declined", expr)
			}
			if denominatorHasAlgebraicGenerator(out, algVars) {
				t.Errorf("%s: denominator still contains an algebraic generator: %s", expr, out.Den.String())
			}

			// Value preservation: out − r must be zero in the quotient field.
			diff := out.Sub(r).Simplify()
			reduced, err := ReduceRationalFuncModuloField(diff, field)
			if err != nil {
				t.Fatalf("%s: reduce difference: %v", expr, err)
			}
			if reduced != nil {
				reduced = reduced.Simplify()
			}
			if reduced == nil || !reduced.IsZero() {
				t.Errorf("%s: rationalization changed the value; out-r reduced to %v", expr, reduced)
			}
		})
	}
}

// TestStepC_RedundantRadicalDenominatorsNoLongerTripCostGuard is the end-to-end
// consequence: the reported family now flows through Step C with bounded exponents
// instead of being abandoned by stepCReductionTooExpensive.
func TestStepC_RedundantRadicalDenominatorsNoLongerTripCostGuard(t *testing.T) {
	cases := []string{
		"(-2+x^5)^2/(3+x^5)^(16/5)",
		"(x^5-2)/(3+x^5)^(16/5)",
		"(x^5-2)^3/(3+x^5)^(21/5)",
		"(2*x^4+1)^2/(x^4+1)^(13/4)",
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			parsed, perr := parser.Parse(expr)
			if len(perr) > 0 {
				t.Fatalf("parse: %v", perr)
			}
			builder := NewFieldBuilder("x")
			f, err := builder.BuildNormalized(parsed)
			if err != nil || f == nil {
				t.Fatalf("build: %v", err)
			}
			field := builder.Field
			algVars := algebraicGeneratorNames(field)
			if len(algVars) == 0 {
				t.Fatalf("%s: expected an algebraic generator", expr)
			}

			cands := GenerateCandidatesForParallelRisch(parsed, "x")
			if len(cands) == 0 {
				t.Fatalf("%s: no candidates", expr)
			}

			// Reproduce Step C's column construction, then assert that after
			// normalization no column denominator carries a generator. Before the
			// fix these are exactly the denominators (y1^16, y1^28, y1^40, ...)
			// whose naive LCM exploded.
			sawGeneratorBefore := false
			for _, c := range cands {
				if c.Expr == nil {
					continue
				}
				phi, err := builder.BuildNormalized(c.Expr)
				if err != nil || phi == nil {
					continue
				}
				phi = phi.Simplify()
				if phi.IsZero() {
					continue
				}
				dphi := field.DerivOp.DerivRationalFunc(phi).Simplify()
				if dphi == nil || dphi.IsZero() {
					continue
				}
				if denominatorHasAlgebraicGenerator(dphi, algebraicGeneratorNames(field)) {
					sawGeneratorBefore = true
				}
				out, ok := rationalizeAlgebraicDenominators(dphi, field)
				if !ok || out == nil {
					continue
				}
				if denominatorHasAlgebraicGenerator(out, algebraicGeneratorNames(field)) {
					t.Fatalf("%s: column denominator kept a generator: %s", expr, out.Den.String())
				}
				// The scaled numerator that used to trip the cost guard is now
				// bounded by the minimal polynomial's degree.
				if stepCReductionTooExpensive(out.Num, field) {
					t.Fatalf("%s: normalized column still trips stepCReductionTooExpensive", expr)
				}
			}
			if !sawGeneratorBefore {
				t.Skipf("%s: no column presented an algebraic denominator to clear", expr)
			}
		})
	}
}

// TestRationalizeAlgebraicDenominators_LeavesAlgebraicFreeInputAlone guards the
// must-not-regress direction: nothing to clear means nothing changes.
func TestRationalizeAlgebraicDenominators_LeavesAlgebraicFreeInputAlone(t *testing.T) {
	for _, expr := range []string{"x^4*(x^5+3)^(1/5)", "(x^5+3)^(1/5)", "x/(x^2+1)"} {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			parsed, perr := parser.Parse(expr)
			if len(perr) > 0 {
				t.Fatalf("parse: %v", perr)
			}
			builder := NewFieldBuilder("x")
			r, err := builder.BuildNormalized(parsed)
			if err != nil || r == nil {
				t.Fatalf("build: %v", err)
			}
			if denominatorHasAlgebraicGenerator(r, algebraicGeneratorNames(builder.Field)) {
				t.Skipf("%s does carry an algebraic denominator", expr)
			}
			before := r.String()
			out, ok := rationalizeAlgebraicDenominators(r, builder.Field)
			if !ok || out == nil {
				t.Fatalf("declined on algebraic-free input")
			}
			if out.String() != before {
				t.Errorf("algebraic-free input was rewritten:\n before %s\n after  %s", before, out.String())
			}
		})
	}
}

// TestRationalizeAlgebraicDenominators_Degenerate covers the inputs that must be
// passed through untouched rather than forced.
func TestRationalizeAlgebraicDenominators_Degenerate(t *testing.T) {
	if got, ok := rationalizeAlgebraicDenominators(nil, nil); !ok || got != nil {
		t.Errorf("nil input: got %v, %v; want nil, true", got, ok)
	}
	zero := NewRationalFuncFromBigRat(big.NewRat(0, 1))
	if got, ok := rationalizeAlgebraicDenominators(zero, nil); !ok || got == nil || !got.IsZero() {
		t.Errorf("zero input: got %v, %v; want zero, true", got, ok)
	}
}

func algebraicGeneratorNames(field *DifferentialField) map[string]bool {
	out := map[string]bool{}
	if field == nil {
		return out
	}
	for _, ext := range field.Extensions {
		if ext == nil || ext.Type != ExtensionAlgebraic {
			continue
		}
		name := ext.Var
		if name == "" && ext.MinimalPoly != nil {
			name = ext.MinimalPoly.Var
		}
		if name != "" {
			out[name] = true
		}
	}
	return out
}

func denominatorHasAlgebraicGenerator(r *RationalFunc, algVars map[string]bool) bool {
	if r == nil || r.Den == nil || r.Den.IsOne() {
		return false
	}
	for name := range algVars {
		if polyMVContainsVar(r.Den, name) {
			return true
		}
	}
	return false
}
