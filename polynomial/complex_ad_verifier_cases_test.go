package polynomial

import (
	"math/cmplx"
	"testing"

	"ferratica/parser"
)

// TestComplexLiteralEvaluation covers the ComplexLiteral gap in evalComplexAST. The parser renders
// the repository's imaginary unit as *ast.ComplexLiteral rather than a Symbol, so before this was
// handled the evaluator failed on EVERY expression containing i -- which silently turned into
// "cannot evaluate", and callers read that as an abstention on exactly the complex integrands the
// evaluator exists for.
func TestComplexLiteralEvaluation(t *testing.T) {
	cases := []struct {
		expr string
		want complex128
	}{
		{"i", complex(0, 1)},
		{"i^2", complex(-1, 0)},
		{"i^3", complex(0, -1)},
		{"i^4", complex(1, 0)},
		{"1/i", complex(0, -1)},
		{"2+3*i", complex(2, 3)},
		{"(1+i)*(1-i)", complex(2, 0)},
		{"(1+i)/(1-i)", complex(0, 1)},
		{"i*i*i*i", complex(1, 0)},
		{"exp(i*pi)", complex(-1, 0)},
		{"i^2 + 1", complex(0, 0)},
		{"(3+4*i)/(1+2*i)", complex(11.0/5.0, -2.0/5.0)},
		{"sqrt(i)", complex(0.7071067811865476, 0.7071067811865475)},
	}
	// NOT asserted here: sqrt(-1). The literal -1 parses as a unary minus, so it evaluates to
	// complex(-1, -0) -- NEGATIVE zero imaginary part -- and Go's cmplx.Sqrt follows the C99
	// convention in which the sign of a zero imaginary part selects the branch, giving -i rather
	// than +i. That is IEEE-correct and has nothing to do with ComplexLiteral handling; pinning it
	// here would pin an unrelated convention. It is worth knowing, though: an expression written
	// with a leading unary minus can land on the opposite side of a cut from the same value
	// written as a literal.
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			e, errs := parser.Parse(tc.expr)
			if len(errs) > 0 || e == nil {
				t.Fatalf("parse %q: %v", tc.expr, errs)
			}
			got, ok := evalComplexAST(e, map[string]complex128{})
			if !ok {
				t.Fatalf("%q could not be evaluated", tc.expr)
			}
			if cmplx.Abs(got-tc.want) > 1e-12 {
				t.Errorf("%q = %v, want %v", tc.expr, got, tc.want)
			}
		})
	}
}

// TestComplexADPositiveAndNegativeControls establishes that the AD verifier accepts correct
// antiderivatives and rejects corrupted ones -- both a wrong coefficient and a wrong exponent.
// Without both controls a verifier that always returns "agrees" would look like a success.
func TestComplexADPositiveAndNegativeControls(t *testing.T) {
	xs := []float64{0.17, 0.43, 0.71, 1.09, 1.73, 2.31}
	noParams := map[string]complex128{}

	positives := []struct{ integrand, answer string }{
		{"1/(1+x^2)", "arctan(x)"},
		{"1/x", "log(x)"},
		{"x^(5/4)", "(4/9)*x^(9/4)"},
		{"1/sqrt(1+x^2)", "log(x + sqrt(1+x^2))"},
		// A genuinely complex integrand exercising a fractional power of a complex quantity.
		{"(1-i*x)^(5/4)", "(-4/9)*(1-i*x)^(9/4)/i"},
	}
	for _, tc := range positives {
		tc := tc
		t.Run("positive/"+tc.integrand, func(t *testing.T) {
			v, err := verifyByComplexAD(tc.answer, tc.integrand, "x", noParams, xs)
			if err != nil {
				t.Fatalf("verifier error: %v", err)
			}
			if v.checked == 0 {
				t.Fatalf("no sample point was checked; exclusions: %v", v.excluded)
			}
			if v.worst > 1e-9 {
				t.Fatalf("known-correct antiderivative rejected: worst=%.3e over %d points",
					v.worst, v.checked)
			}
			t.Logf("accepted: worst=%.3e over %d points (excluded %d)", v.worst, v.checked, len(v.excluded))
		})
	}

	negatives := []struct{ name, integrand, answer string }{
		{"coefficient", "1/(1+x^2)", "2*arctan(x)"},
		{"exponent", "x^(5/4)", "(4/9)*x^(7/4)"},
		{"complex-coefficient", "(1-i*x)^(5/4)", "(-4/7)*(1-i*x)^(9/4)/i"},
		{"complex-exponent", "(1-i*x)^(5/4)", "(-4/9)*(1-i*x)^(11/4)/i"},
	}
	for _, tc := range negatives {
		tc := tc
		t.Run("negative/"+tc.name, func(t *testing.T) {
			v, err := verifyByComplexAD(tc.answer, tc.integrand, "x", noParams, xs)
			if err != nil {
				t.Fatalf("verifier error: %v", err)
			}
			if v.checked == 0 {
				t.Fatalf("no sample point was checked; exclusions: %v", v.excluded)
			}
			if v.worst < 1e-3 {
				t.Fatalf("corrupted answer was NOT rejected: worst=%.3e over %d points",
					v.worst, v.checked)
			}
			t.Logf("rejected: worst=%.3e over %d points", v.worst, v.checked)
		})
	}
}

// TestTwoLinearRadicandQuotientComplexADVerdict decides the case that the symbolic instantiation
// verifier rejects. Finite differencing could not decide it: the rendered answer has principal-
// branch jumps, and which samples straddled one moved with both the parameter value and the step
// size. Forward-mode AD never perturbs x, so it never crosses a cut.
func TestTwoLinearRadicandQuotientComplexADVerdict(t *testing.T) {
	const integrand = "(a-i*a*x)^(5/4)/(a+i*a*x)^(9/4)"
	parsed, errs := parser.Parse(integrand)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse: %v", errs)
	}
	answer, ok := tryIntegrateTwoLinearRadicandQuotient(parsed, "x")
	if !ok {
		t.Skip("route declined; nothing to verify")
	}
	xs := []float64{0.17, 0.29, 0.43, 0.58, 0.71, 0.94, 1.09, 1.31, 1.73, 2.31, 3.7}
	// The prime instantiations the symbolic checker itself uses, plus two ordinary values.
	for _, a := range []complex128{3, 101, 1, 2.5} {
		v, err := verifyByComplexAD(answer, integrand, "x",
			map[string]complex128{"a": a}, xs)
		if err != nil {
			t.Fatalf("a=%v: verifier error: %v", a, err)
		}
		if v.checked == 0 {
			t.Fatalf("a=%v: no sample point checked; exclusions: %v", a, v.excluded)
		}
		t.Logf("a=%-5v worst=%.3e over %d points; excluded %d %v",
			a, v.worst, v.checked, len(v.excluded), v.excluded)
		if v.worst > 1e-9 {
			t.Errorf("a=%v: derivative of the rendered answer disagrees with the integrand "+
				"(worst=%.3e)", a, v.worst)
		}
	}
}
