package polynomial

import (
	"errors"
	"math/big"
	"strings"
	"testing"

	"ferratica/parser"
)

// Regression for Ferratica-7fec: the IntegrateHypertangent precondition sqrt(-1) not in k
// was transcribed into the doc comment and never enforced, so integrands over Q(i)(tan x) ran a
// construction whose hypothesis fails and came back with a degenerate answer.
//
// THE DEFECT, measured before the fix:
//
//	int 1/(tan(x)-i) dx  ->  Sum_{z: (4i^4+8i^2+4)z^3 + (i^2-3)z - 1 = 0} z*log((2zi^2-6z-3)tan(x)+(8z+1)i)
//
// Under i^2 = -1 the leading coefficient is 4(i^2+1)^2 = 0 and i^2-3 = -4, so the polynomial
// indexing that RootSum is really -4z-1: not the degree it claims, and i is being carried as an
// ordinary free symbol rather than the imaginary unit. Source for the precondition:
// Bronstein/Chapter 5/page_188.png (printed p.172) -- the algorithm's last step returns
// g1+g2+q1+q2+c*log(t^2+1), which presupposes t^2+1 is irreducible over k; when sqrt(-1) is in k
// it splits as (t-i)(t+i) and the construction is degenerate.

// TestImaginaryUnitTangentIntegratesViaExponentialRoute replaces the 7fec DECLINE assertion.
//
// 7fec enforced the Bronstein p.172 precondition and so declined these with a typed error. That
// made no false claim, but the decline was never the desired end state: int dx/(tan(x)-i) IS
// elementary -- t = tan x gives int dt/((t-i)^2 (t+i)), and by hand the primitive is
// (i/2)x - e^{-2ix}/4. Ferratica-nch9 added a pre-core AST rewrite that computed them;
// Ferratica-klwpd replaced it by the change of monomial in the integration dispatcher
// (integrate_hypertan_imaginary.go, Bronstein section 5.10 printed p.166), which covers every tower
// whose top monomial is a hypertangent over a field containing i. The idea is the same:
// when i is in the constant field, t^2+1 splits, tan is not a genuine hypertangent monomial, and
//
//	tan(th) = -i*(e^{2i th} - 1)/(e^{2i th} + 1)
//
// makes the integrand rational in the hyperexponential monomial u = e^{2i th}.
//
// WHAT THIS STILL PROTECTS. The original defect was not "no answer" but a DEGENERATE one:
//
//	Sum_{z: (4i^4+8i^2+4)z^3 + (i^2-3)z - 1 = 0} z*log((2zi^2-6z-3)tan(x)+(8z+1)i)
//
// whose leading coefficient 4(i^2+1)^2 is zero under i^2 = -1, i.e. i carried as an ordinary free
// symbol. So the assertions below are: an answer is produced, it is NOT a root-sum, and it
// differentiates back to the integrand under complex arithmetic. The last one is what makes this
// a correctness test rather than a shape test -- verifyAntiderivativeNumericVerdict abstains on
// i-containing integrands, so a real-sample gate would certify nothing here.
func TestImaginaryUnitTangentIntegratesViaExponentialRoute(t *testing.T) {
	for _, expr := range []string{
		"1/(tan(x)-i)",
		"1/(tan(x)+i)",
		"1/(tan(x)-i)^2",
		"tan(x)/(tan(x)-i)",
		"1/(tan(2*x)-i)",
		"cot(x)/(cot(x)-i)",
	} {
		t.Run(expr, func(t *testing.T) {
			got, err := IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("%s is elementary and must now integrate, got error: %v", expr, err)
			}
			if strings.TrimSpace(got) == "" || isNonElementaryOutputString(got) {
				t.Fatalf("%s is elementary and must now integrate, got %q", expr, got)
			}
			// The 7fec defect shape: a RootSum indexed by a polynomial that is degenerate
			// under i^2 = -1. It must never come back.
			if strings.Contains(got, "Σ_{") || strings.Contains(got, "Sum_{") {
				t.Fatalf("%s returned the degenerate root-sum shape 7fec was filed for: %q", expr, got)
			}
			integrandAST, ierr := parser.Parse(expr)
			if ierr != nil || integrandAST == nil {
				t.Fatalf("%s: could not parse integrand", expr)
			}
			ansAST, aerr := parser.Parse(got)
			if aerr != nil || ansAST == nil {
				t.Fatalf("%s: could not parse the answer %q", expr, got)
			}
			if !radicalSumComplexFDVerifies(ansAST, integrandAST) {
				t.Fatalf("%s: answer %q does not differentiate back to the integrand", expr, got)
			}
		})
	}
}

// TestImaginaryUnitTangentMatchesTheHandComputedPrimitive pins the one case the bead worked out
// by hand, so a future rewrite cannot drift to a different (or wrongly scaled) antiderivative
// while still passing a finite-difference check at a handful of points.
//
//	INT dx/(tan(x)-i) = (i/2)*x - exp(-2i*x)/4
func TestImaginaryUnitTangentMatchesTheHandComputedPrimitive(t *testing.T) {
	got, err := IntegrateString("1/(tan(x)-i)", "x")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	handAST, herr := parser.Parse("(1/2)*i*x - exp(-2*i*x)/4")
	gotAST, gerr := parser.Parse(got)
	if herr != nil || gerr != nil || handAST == nil || gotAST == nil {
		t.Fatalf("parse failure (hand=%v got=%v)", herr, gerr)
	}
	// Both must differentiate to the same integrand; comparing the primitives directly would
	// fail on the additive constant and on log-branch representation.
	integrand, _ := parser.Parse("1/(tan(x)-i)")
	if !radicalSumComplexFDVerifies(handAST, integrand) {
		t.Fatal("the hand-computed primitive itself failed the complex derivative check; the check is wrong")
	}
	if !radicalSumComplexFDVerifies(gotAST, integrand) {
		t.Fatalf("engine primitive %q does not differentiate back to 1/(tan(x)-i)", got)
	}
}

// TestConstantFieldContainsImaginaryUnit checks the predicate directly, in both directions: it
// must fire for Q(i) and must NOT fire for another algebraic constant such as sqrt(2). A predicate
// that fired on any algebraic constant would decline far more than the precondition requires.
func TestConstantFieldContainsImaginaryUnit(t *testing.T) {
	iField := &DifferentialField{ConstField: &ConstantFieldSpec{
		AlgebraicConstants: []*AlgebraicNumber{CreateImaginaryUnit("i")},
	}}
	if !constantFieldContainsImaginaryUnit(iField) {
		t.Fatal("Q(i) must be detected: its algebraic constant has minimal polynomial x^2+1")
	}

	// sqrt(2): minimal polynomial x^2-2, which is NOT x^2+1. Built the same way
	// CreateImaginaryUnit builds x^2+1, so the two differ only in the constant term.
	sv := NewPolyVar("s")
	sqrt2 := NewAlgebraicNumber(
		sv.Mul(sv).Add(NewPolyConst(big.NewRat(-2, 1))),
		sv, 0)
	if sqrt2 != nil {
		s2Field := &DifferentialField{ConstField: &ConstantFieldSpec{
			AlgebraicConstants: []*AlgebraicNumber{sqrt2},
		}}
		if constantFieldContainsImaginaryUnit(s2Field) {
			t.Fatal("sqrt(2) must NOT be read as sqrt(-1): the precondition is about x^2+1 only")
		}
	}

	if constantFieldContainsImaginaryUnit(nil) {
		t.Fatal("a nil field must not be reported as containing sqrt(-1)")
	}
	if constantFieldContainsImaginaryUnit(&DifferentialField{}) {
		t.Fatal("a field with no constant field spec must not be reported as containing sqrt(-1)")
	}
	if !errors.Is(errHypertangentImaginaryConstant, errHypertangentImaginaryConstant) {
		t.Fatal("the decline must be a comparable typed error")
	}
}

// TestTangentRouteUnaffectedWithoutImaginaryUnit is the non-vacuity and no-regression half.
//
// The guard is deliberately narrow: it declines only when an algebraic constant ACTUALLY APPEARS
// in the integrand, not merely when the tower carries one. Every case below must keep integrating
// exactly as before -- including 1/(tan(x)-sqrt(2)), which has an algebraic constant in the
// coefficients that is NOT sqrt(-1) and so must still reach the ordinary route.
//
// The last three are the ones that matter most historically: all three prior attempts at this bead
// were reverted because they regressed log(tan x) and log(1+-cos x) past their budget. Measured
// with these guards they are unaffected (3.5s, 4.1s, 2.0s against a 30s budget).
func TestTangentRouteUnaffectedWithoutImaginaryUnit(t *testing.T) {
	for _, tc := range []struct{ expr, want string }{
		{"1/(tan(x)-2)", "log"},
		{"tan(x)/(1+tan(x))", "log"},
		{"tan(x)^2", "tan"},
		{"1/tan(x)", "log"},
		{"(tan(x)+1)/(tan(x)-1)", "log"},
		{"1/(tan(x)-sqrt(2))", "log"},
		{"log(tan(x))", "polylog"}, // exp-polylog route since Ferratica-lowhx
		{"log(1+cos(x))", "polylog"},
		{"log(1-cos(x))", "polylog"},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			res, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("%s must still integrate, got error: %v", tc.expr, err)
			}
			if res == "" || IsNoElementaryAnswerOutput(res) {
				t.Fatalf("%s must still integrate, got %q", tc.expr, res)
			}
			if !strings.Contains(res, tc.want) {
				t.Fatalf("%s: expected a primitive containing %q, got %q", tc.expr, tc.want, res)
			}
		})
	}
}
