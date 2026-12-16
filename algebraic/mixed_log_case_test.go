package algebraic

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Tests for the logarithmic mixed-case driver (mixed_log_case.go; Bronstein 1990, Part 2, the
// logarithmic case). The pipeline tests go through polynomial.IntegrateExpr, so they also check
// that the driver is reached and that its proof survives to the public outcome.

// mlcIntegrate runs the public pipeline on expr and returns the outcome.
func mlcIntegrate(t *testing.T, expr string) *polynomial.IntegrationOutcome {
	t.Helper()
	o, err := polynomial.IntegrateExpr(expr, "x", nil)
	if err != nil {
		t.Fatalf("IntegrateExpr(%s): %v", expr, err)
	}
	if o == nil {
		t.Fatalf("IntegrateExpr(%s): nil outcome", expr)
	}
	return o
}

// TestMixedLogCaseInfiniteResidueProofs: f = 1/(c(x)·y) with y^n = θ^n + b(x) has y ~ ω·θ at the
// infinite places, so its θ^(-1)-coefficient is a = ω^(-1)/c(x); when no v' + c·(1/x) equals it,
// τ_p(f) is undefined there (Def 2.10) and ∫f is not elementary (Prop 2.11). Every finite residue
// is zero (f = y^(n−1)/(c·P) has R(z) = z^m over P = 0), so the resultant criterion is silent and
// the proof must come from infinity. Each family member changes one ingredient: the radicand, the
// radical's index, and the pole of a. The proof is about f itself: Hermite reduction leaves g = 0,
// so the public outcome is proved_non_elementary, not partial.
func TestMixedLogCaseInfiniteResidueProofs(t *testing.T) {
	cases := []struct {
		expr, coefficient string
	}{
		{"1/((x+1)*sqrt(log(x)^2+x))", "1 / (x + 1)"},
		{"1/((x+1)*sqrt(log(x)^2+1))", "1 / (x + 1)"},
		{"1/((x+1)*(log(x)^3+x)^(1/3))", "1 / (x + 1)"},
		{"1/((x^2+1)*sqrt(log(x)^2+x))", "1 / (x^2 + 1)"},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) {
			o := mlcIntegrate(t, tc.expr)
			if o.ExactResult == nil || o.ExactResult.IsElementary {
				t.Fatalf("outcome %v / %v, want a non-elementary exact result", o.Status, o.Semantics)
			}
			if o.Semantics != polynomial.IntegrationSemanticProvedNonElementary {
				t.Fatalf("semantics %v, want proved_non_elementary", o.Semantics)
			}
			reason := o.ExactResult.NonElementaryReason
			for _, want := range []string{"logarithmic mixed case", "infinite residue", tc.coefficient, "Prop 2.11"} {
				if !strings.Contains(reason, want) {
					t.Fatalf("reason %q lacks %q", reason, want)
				}
			}
		})
	}
}

// TestMixedLogCaseDefinedInfiniteResiduesDoNotProve is the control for the family above:
// sqrt(θ²+x)/(x·θ²) has a = ±1/x = ±θ', so τ_p = ∓1 is DEFINED at both infinite places and
// sums to 0. Nothing at infinity proves anything, so the infinite step must not claim a proof.
func TestMixedLogCaseDefinedInfiniteResiduesDoNotProve(t *testing.T) {
	o := mlcIntegrate(t, "sqrt(log(x)^2+x)/(x*log(x)^2)")
	if o.ExactResult != nil && strings.Contains(o.ExactResult.NonElementaryReason, "infinite residue") {
		t.Fatalf("reason %q: the infinite residues are defined, no infinite-residue proof exists", o.ExactResult.NonElementaryReason)
	}
}

// TestMixedLogCaseScope: the driver declines outside the logarithmic case and for non-radical
// curves, and needs a field.
func TestMixedLogCaseScope(t *testing.T) {
	x, th := sfVar("x"), sfVar("t1")
	ext := mirRadical(th.Mul(th).Add(x), 2)
	basis := mirBasis(ext)
	f := mirElem(ext, nil, sfConst(1, 1).Div(x.Add(sfConst(1, 1)).Mul(th).Mul(th)))

	if _, ok := mixedLogCaseOutcome(f, basis, logOverQx(), nil); ok {
		t.Fatalf("no field: the driver must decline")
	}

	expField := polynomial.NewDifferentialField("x")
	if err := expField.AddExpExtension(sfVar("x"), "t1"); err != nil {
		t.Fatalf("AddExpExtension: %v", err)
	}
	if why, ok := mixedLogCaseInScope(basis, expField.DerivOp, expField); ok {
		t.Fatalf("θ = exp(x): in scope, want a decline (%s)", why)
	}

	nonRadical := NewAlgebraicExtension(
		polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
			Add(polynomial.NewPolyOverFieldMonomial("y", x, 1)).
			Sub(polynomial.NewPolyOverFieldConst(th)), "t1", "y")
	logField := mirLogField(t)
	if _, ok := mixedLogCaseInScope(mirBasis(nonRadical), logField.DerivOp, logField); ok {
		t.Fatalf("y^2 + x·y − θ: in scope, want a decline (Prop 2.14's Puiseux route is not implemented)")
	}
	if _, ok := mixedLogCaseInScope(basis, logField.DerivOp, logField); !ok {
		t.Fatalf("y^2 = θ^2 + x over θ = log x: want in scope")
	}
}

// TestMixedLogCaseAlgebraicPartProofs: every τ_p of the Hermite remainder is zero, so ∫f is
// elementary iff (E₃) is solvable (Props 2.11 and 2.13), and (S_log2) has no solution (Prop 2.15).
// The first is the paper's §2 example. By hand for θ/y on y² = θ + x: a solution B ∈ k[θ] of
// B' + ((1+x)/(2x(θ+x)))·B = θ/(θ+x) has degree ≤ 1 (the θ^d coefficient forces
// b_(d−1)' = −b_d·(2d+1+x)/(2x) for d ≥ 2, which has no solution in k), and degree 1 forces the
// non-constant b_1 = 2x(3x²+6x+1)/(3(1+x)³).
func TestMixedLogCaseAlgebraicPartProofs(t *testing.T) {
	for _, expr := range []string{
		"log(x)/sqrt(x^2+log(x))",
		"log(x)/sqrt(x+log(x))",
		"1/sqrt(x^2+log(x))",
		"x/sqrt(x^2+log(x))",
	} {
		t.Run(expr, func(t *testing.T) {
			o := mlcIntegrate(t, expr)
			if o.Semantics != polynomial.IntegrationSemanticProvedNonElementary || o.ExactResult == nil {
				t.Fatalf("outcome %v / %v, want proved_non_elementary", o.Status, o.Semantics)
			}
			reason := o.ExactResult.NonElementaryReason
			for _, want := range []string{"logarithmic mixed case", "algebraic part", "every τ_p", "(S_log2)", "Prop 2.15"} {
				if !strings.Contains(reason, want) {
					t.Fatalf("reason %q lacks %q", reason, want)
				}
			}
		})
	}
}

// TestMixedLogCaseElementaryAlgebraicPart drives the success path directly: f = D(v) + c/(x+1)
// with v ∈ K has every τ_p zero and (E₃) solvable, so the driver must return an elementary result
// verified exactly against f. The cases vary the radical's index and add a logarithm over k.
func TestMixedLogCaseElementaryAlgebraicPart(t *testing.T) {
	x, th := sfVar("x"), sfVar("t1")
	one := sfConst(1, 1)
	field := mirLogField(t)
	D := field.DerivOp
	cases := []struct {
		name string
		A    *polynomial.RationalFunc
		n    int
		v    func(e *AlgebraicExtension) *AlgebraicFunction
		low  *polynomial.RationalFunc // added k-term c/(x+1), or nil
	}{
		{"D(x·y), y^2 = θ + x^2", th.Add(x.Mul(x)), 2, func(e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, nil, x) }, nil},
		{"D(θ·y) + 1/(x+1), y^2 = θ + x^2", th.Add(x.Mul(x)), 2, func(e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, nil, th) }, one.Div(x.Add(one))},
		{"D(θ·y), y^3 = θ + x", th.Add(x), 3, func(e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, nil, th) }, nil},
		{"D(x·y^2) + 3/(x+1), y^3 = θ + x", th.Add(x), 3, func(e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, nil, nil, x) }, sfConst(3, 1).Div(x.Add(one))},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			ext := mirRadical(tc.A, tc.n)
			f, err := tc.v(ext).Deriv(D)
			if err != nil {
				t.Fatalf("D(v): %v", err)
			}
			if tc.low != nil {
				f = f.Add(mirElem(ext, tc.low))
			}
			res, ok := mixedLogCaseOutcome(f, mirBasis(ext), D, field)
			if !ok || res == nil {
				t.Fatalf("driver declined on an elementary integrand")
			}
			if !res.IsElementary || !res.VerifiedExactly {
				t.Fatalf("result elementary=%v verified=%v, want an exactly verified elementary result", res.IsElementary, res.VerifiedExactly)
			}
			if !verifyIntegrationResultExactly(f, res, mirBasis(ext), D, field) {
				t.Fatalf("the returned result does not differentiate back to f")
			}
			if tc.low != nil && len(res.LogTerms)+len(res.ArctanTerms) == 0 {
				t.Fatalf("the k-term c/(x+1) needs a logarithm, none returned")
			}
		})
	}
}

func TestMixedLogCaseConjugateFibre(t *testing.T) {
	for _, expr := range []string{
		"(2/log(x)-3)/(x^3+log(x)^2)^(1/3)",
		"(2*log(x)/(1+log(x)^2)-3)/(x^3+1+log(x)^2)^(1/3)",
		"(2/(1+log(x))-3)/(x^3+(1+log(x))^2)^(1/3)",
		"(4/log(x)-3)/(x^3+log(x)^4)^(1/3)",
		"(2/log(x)-5)/(x^5+log(x)^2)^(1/5)",
	} {
		o := mlcIntegrate(t, expr)
		if o.Status != polynomial.IntegrationStatusSuccess || o.ExactResult == nil || !o.ExactResult.CertifiedInFunctionField || o.Semantics != polynomial.IntegrationSemanticProvedElementary {
			t.Errorf("%s: %s %s", expr, o.Semantics, o.Formatted)
		}
	}
}

func TestMixedLogCaseSeveralFibres(t *testing.T) {
	// y^n = x^n + 1 + log(x)^2. Take independent linear combinations
	// of the logarithmic traces for b=x, b=1 and b=2.
	for _, expr := range []string{
		"(2*log(x)/(1+log(x)^2)-3+(3*x^2+2*log(x)/x)/(x^3+log(x)^2))/(x^3+1+log(x)^2)^(1/3)",
		"(2*(2*log(x)/(1+log(x)^2)-3)-(3*x^2+2*log(x)/x)/(x^3+log(x)^2))/(x^3+1+log(x)^2)^(1/3)",
		"(2*log(x)/(1+log(x)^2)-2+(2*x+2*log(x)/x)*(1/(x^2+log(x)^2)+2/(x^2+log(x)^2-3)))/sqrt(x^2+1+log(x)^2)",
	} {
		o := mlcIntegrate(t, expr)
		if o.ExactResult == nil || !o.ExactResult.CertifiedInFunctionField || o.Semantics != polynomial.IntegrationSemanticProvedElementary {
			t.Errorf("%s: %s %s", expr, o.Semantics, o.Formatted)
		}
	}
}

func TestMixedLogFibreWithAlgebraicPart(t *testing.T) {
	// L_x + c*y on y³=x³+1+log² x. Both coordinates must
	// differentiate correctly together in the input field.
	for _, expr := range []string{
		"(2*log(x)/(1+log(x)^2)-3)/(x^3+1+log(x)^2)^(1/3)+(3*x^2+2*log(x)/x)/(3*(x^3+1+log(x)^2)^(2/3))",
		"(2*log(x)/(1+log(x)^2)-3)/(x^3+1+log(x)^2)^(1/3)-2*(3*x^2+2*log(x)/x)/(3*(x^3+1+log(x)^2)^(2/3))",
		// L_x+x*y² also puts the exact differential in the same
		// power coordinate as the logarithmic derivative.
		"(2*log(x)/(1+log(x)^2)-3+x^3+1+log(x)^2+2*x*(3*x^2+2*log(x)/x)/3)/(x^3+1+log(x)^2)^(1/3)",
	} {
		o := mlcIntegrate(t, expr)
		if o.Semantics != polynomial.IntegrationSemanticProvedElementary || o.ExactResult == nil || !o.ExactResult.CertifiedInFunctionField || o.Certificate == nil || !o.Certificate.Verified || !o.Certificate.Verification.Certifies() {
			t.Errorf("%s: %s %s", expr, o.Semantics, o.Formatted)
		}
		if v := polynomial.VerifyByDifferentiation(expr, o.Formatted, "x"); !v.Certifies() {
			t.Errorf("printed primitive %s: %v", o.Formatted, v)
		}
	}
}
