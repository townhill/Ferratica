package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

func mustParametricPOF(t *testing.T, expr, variable string) *PolyOverField {
	t.Helper()
	p, err := parseStandalonePoly(expr, variable)
	if err != nil {
		t.Fatalf("parseStandalonePoly(%q, %q) failed: %v", expr, variable, err)
	}
	return normalizePolyOverFieldInput(p)
}

func mustParseParametricArithmeticExpr(t *testing.T, expr string) ast.Expr {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parser.Parse(%q) failed: %v", expr, errs)
	}
	return parsed
}

func runWithArithmeticTimeout(t *testing.T, name string, timeout time.Duration, fn func()) {
	t.Helper()
	done := make(chan struct{})
	go func() {
		defer close(done)
		fn()
	}()
	select {
	case <-done:
	case <-time.After(parallelLoadTimeout(timeout)):
		t.Fatalf("%s timed out after %s", name, parallelLoadTimeout(timeout))
	}
}

func TestParametricPolyDivide_DegreeZeroSymbolicDivisors(t *testing.T) {
	cases := []struct {
		name     string
		dividend string
		divisor  string
		variable string
	}{
		{name: "linear over b", dividend: "a + b*x", divisor: "b", variable: "x"},
		{name: "quadratic over c squared", dividend: "x^2 + c^2", divisor: "c^2", variable: "x"},
		{name: "constant over symbolic constant", dividend: "a", divisor: "b", variable: "x"},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			A := mustParametricPOF(t, tc.dividend, tc.variable)
			B := mustParametricPOF(t, tc.divisor, tc.variable)
			runWithArithmeticTimeout(t, tc.name, 2*time.Second, func() {
				q, r, err := PolyDivide(A, B)
				if err != nil {
					t.Fatalf("PolyDivide(%s, %s) failed: %v", A, B, err)
				}
				if !r.IsZero() {
					t.Fatalf("PolyDivide(%s, %s) remainder = %s, want 0", A, B, r)
				}
				if got := B.Mul(q).Add(r).Sub(A); !got.IsZero() {
					t.Fatalf("division invariant failed: B*q+r-A = %s", got)
				}
			})
		})
	}
}

func TestRubiFullLogTriage_ConstantUnitDivisionRegressions(t *testing.T) {
	p := mustParametricPOF(t, "1+x+x^2", "x")
	unit := NewPolyOverFieldConst(rationalOne)

	q, r, err := PolyDivide(p, unit)
	if err != nil {
		t.Fatalf("PolyDivide(P, 1) failed: %v", err)
	}
	if !r.IsZero() {
		t.Fatalf("PolyDivide(P, 1) remainder = %s, want 0", r)
	}
	if !q.Sub(p).IsZero() {
		t.Fatalf("PolyDivide(P, 1) quotient = %s, want %s", q, p)
	}

	factors, err := Squarefree(unit)
	if err != nil {
		t.Fatalf("Squarefree(1) failed: %v", err)
	}
	if len(factors) == 0 {
		t.Fatalf("Squarefree(1) returned no factors")
	}
}

func TestRubiFullLogTriage_FalsePolynomialNonElementaryRegressions(t *testing.T) {
	for _, expr := range []string{
		"1+x+x^2",
		"x*(1+2*x+x^2)",
	} {
		t.Run(expr, func(t *testing.T) {
			got := integrateOrTimeout(t, expr, "x", 2*time.Second)
			if got == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) = %q, want elementary polynomial primitive", expr, got)
			}
			ver := VerifyByDifferentiation(expr, got, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q -> %q: %+v", expr, got, ver)
			}
		})
	}
}

func TestParametricPolyGCD_SymbolicConstantsAreUnits(t *testing.T) {
	cases := []struct {
		name     string
		left     string
		right    string
		variable string
	}{
		{name: "gcd linear and b", left: "a + b*x", right: "b", variable: "x"},
		{name: "gcd quadratic and derivative", left: "x^2 + c^2", right: "2*x", variable: "x"},
		{name: "gcd constants", left: "a", right: "b", variable: "x"},
		{name: "gcd zero and symbolic constant", left: "0", right: "b", variable: "x"},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			A := mustParametricPOF(t, tc.left, tc.variable)
			B := mustParametricPOF(t, tc.right, tc.variable)
			runWithArithmeticTimeout(t, tc.name, 2*time.Second, func() {
				g, err := PolyGCD(A, B)
				if err != nil {
					t.Fatalf("PolyGCD(%s, %s) failed: %v", A, B, err)
				}
				if g == nil || g.IsZero() || !g.IsOne() {
					t.Fatalf("PolyGCD(%s, %s) = %s, want unit 1", A, B, g)
				}
			})
		})
	}
}

func TestPolyOverFieldDivides_CanonicalUnitAcrossFieldVariables(t *testing.T) {
	dividend := mustParametricPOF(t, "4*u1^2*u2^2 + (-u1^2 - 1)*t1 + 3*u1^2 - 1", "u2")
	unit := NewPolyOverFieldConst(rationalOne)
	if !polyOverFieldDivides(dividend, unit) {
		t.Fatalf("canonical unit divisor should divide %s", dividend)
	}
	quotient, err := exactDividePolyOverField("unit divisor regression", dividend, unit)
	if err != nil {
		t.Fatalf("exact division by canonical unit failed: %v", err)
	}
	if quotient.Sub(dividend).IsZero() {
		return
	}
	t.Fatalf("exact division by unit returned %s, want %s", quotient, dividend)
}

func TestParametricSquarefree_SymbolicCoefficientField(t *testing.T) {
	cases := []struct {
		name       string
		expr       string
		variable   string
		wantFactor string
	}{
		{name: "linear parametric", expr: "a + b*x", variable: "x", wantFactor: "a + b*x"},
		{name: "quadratic parametric", expr: "x^2 + c^2", variable: "x", wantFactor: "x^2 + c^2"},
		{name: "repeated linear parametric", expr: "(a + b*x)^2", variable: "x", wantFactor: "a + b*x"},
		{name: "product of parametric quadratics", expr: "(a^2+x^2)*(b^2+x^2)", variable: "x", wantFactor: "(a^2+x^2)*(b^2+x^2)"},
		{name: "repeated product of parametric quadratics", expr: "((a^2+x^2)*(b^2+x^2))^2", variable: "x", wantFactor: "(a^2+x^2)*(b^2+x^2)"},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			A := mustParametricPOF(t, tc.expr, tc.variable)
			want := mustParametricPOF(t, tc.wantFactor, tc.variable)
			runWithArithmeticTimeout(t, tc.name, 2*time.Second, func() {
				factors, err := Squarefree(A)
				if err != nil {
					t.Fatalf("Squarefree(%s) failed: %v", A, err)
				}
				found := false
				for _, f := range factors {
					if f == nil || f.IsZero() || f.Degree() <= 0 {
						continue
					}
					normalizedF, err := f.DivByCoeff(f.LeadingCoeff())
					if err != nil {
						t.Fatalf("normalizing factor %s failed: %v", f, err)
					}
					normalizedWant, err := want.DivByCoeff(want.LeadingCoeff())
					if err != nil {
						t.Fatalf("normalizing expected factor %s failed: %v", want, err)
					}
					if normalizedF.Sub(normalizedWant).IsZero() {
						found = true
					}
				}
				if !found {
					t.Fatalf("Squarefree(%s) = %v, missing factor proportional to %s", A, factors, want)
				}
			})
		})
	}
}

func TestSquarefreeExactDivision_AlgebraicLookingInputs(t *testing.T) {
	cases := []struct {
		name     string
		expr     string
		variable string
	}{
		{name: "one minus x squared", expr: "1 - x^2", variable: "x"},
		{name: "one plus x squared", expr: "1 + x^2", variable: "x"},
		{name: "minus one plus x squared", expr: "-1 + x^2", variable: "x"},
		{name: "one plus x fourth", expr: "1 + x^4", variable: "x"},
		{name: "one plus x cubed", expr: "1 + x^3", variable: "x"},
		{name: "repeated one minus x squared", expr: "(1 - x^2)^2", variable: "x"},
		{name: "repeated one plus x squared", expr: "(1 + x^2)^2", variable: "x"},
		{name: "radical y over one minus x squared", expr: "y^2 - (1 - x^2)", variable: "y"},
		{name: "radical y over one plus x squared", expr: "y^2 - (1 + x^2)", variable: "y"},
		{name: "radical y over minus one plus x squared", expr: "y^2 - (-1 + x^2)", variable: "y"},
		{name: "radical y over one plus x fourth", expr: "y^2 - (1 + x^4)", variable: "y"},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			A := mustParametricPOF(t, tc.expr, tc.variable)
			runWithArithmeticTimeout(t, tc.name, 2*time.Second, func() {
				factors, err := Squarefree(A)
				if err != nil {
					t.Fatalf("Squarefree(%s) failed: %v", A, err)
				}
				recomposed := recomposeSquarefreeFactorsForTest(factors, A.Var)
				if recomposed.Sub(A).IsZero() {
					return
				}
				if normalized, err := recomposed.DivByCoeff(recomposed.LeadingCoeff()); err == nil {
					if want, err := A.DivByCoeff(A.LeadingCoeff()); err == nil && normalized.Sub(want).IsZero() {
						return
					}
				}
				t.Fatalf("Squarefree(%s) recomposed to %s from factors %v", A, recomposed, factors)
			})
		})
	}
}

func recomposeSquarefreeFactorsForTest(factors []*PolyOverField, variable string) *PolyOverField {
	if len(factors) == 0 {
		return NewPolyOverFieldConst(rationalOne)
	}
	result := factors[0]
	if result == nil {
		result = NewPolyOverFieldConst(rationalOne)
	}
	for i := 1; i < len(factors); i++ {
		f := factors[i]
		if f == nil {
			continue
		}
		for power := 0; power < i; power++ {
			result = result.Mul(f)
		}
	}
	if result.Var == "" {
		result.Var = variable
	}
	return normalizePolyOverFieldInput(result)
}

func TestIntegrateString_SquarefreeInvariantFailuresDoNotLeak(t *testing.T) {
	cases := []string{
		"sqrt(1+x^3)/x",
		"log(1+x*sqrt(1+x^2))",
		"x*log(x+sqrt(1+x^2))/sqrt(1+x^2)",
		"x*arctan(x)/sqrt(1+x^2)",
		"sin(x)/(1+sin(x)^2)",
	}
	badSignatures := []string{
		"squarefree: S/S_bar not exact",
		"squarefree: S'/S_bar not exact",
		"hermitereduce: initial divide D/D- not exact",
		"initial divide D/D- not exact",
	}

	for _, expr := range cases {
		t.Run(expr, func(t *testing.T) {
			type result struct {
				value string
				err   error
			}
			ch := make(chan result, 1)
			go func() {
				got, err := IntegrateString(expr, "x")
				ch <- result{value: got, err: err}
			}()
			select {
			case r := <-ch:
				combined := r.value
				if r.err != nil {
					combined += " " + r.err.Error()
				}
				for _, sig := range badSignatures {
					if strings.Contains(combined, sig) {
						t.Fatalf("IntegrateString(%q) leaked invariant failure %q: value=%q err=%v", expr, sig, r.value, r.err)
					}
				}
			case <-time.After(parallelLoadTimeout(30 * time.Second)):
				t.Fatalf("IntegrateString(%q) timed out while checking squarefree invariants", expr)
			}
		})
	}
}

func TestIntegrateString_ParametricRationalHermiteProductQuadratics(t *testing.T) {
	// Bronstein, Ch. 2 treats rational integration over K(x), where symbols
	// independent of x live in the coefficient field K.  Thus a,b are units
	// for squarefree/Hermite computations in K[x], not extra polynomial vars.
	cases := []string{
		"x/((a^2+x^2)*(b^2+x^2))",
		"x/((c^2+x^2)*(d^2+x^2))",
		"x/((a^2+4*x^2)*(b^2+4*x^2))",
	}
	badSignatures := []string{
		"Non-elementary integral",
		"squarefree:",
		"hermitereduce:",
		"GCD returned non-divisor",
		"S/S_bar",
		"D/D-",
	}

	for _, expr := range cases {
		t.Run(expr, func(t *testing.T) {
			got := integrateOrTimeout(t, expr, "x", 5*time.Second)
			for _, sig := range badSignatures {
				if strings.Contains(got, sig) {
					t.Fatalf("IntegrateString(%q) leaked %q: %s", expr, sig, got)
				}
			}
			if !strings.Contains(got, "log(") {
				t.Fatalf("IntegrateString(%q) = %q, want logarithmic rational primitive", expr, got)
			}
			ver := VerifyByDifferentiation(expr, got, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q -> %q: %+v", expr, got, ver)
			}
		})
	}
}

func TestIntegrateString_ParametricSymbolicLeadingSimpleRootRational(t *testing.T) {
	expr := "1/(-b+a*x^3)"
	got := integrateOrTimeout(t, expr, "x", 2*time.Second)
	if got == "" || IsNoElementaryAnswerOutput(got) {
		t.Fatalf("IntegrateString(%q) = %q, want simple-root residue sum", expr, got)
	}
	for _, want := range []string{"Σ_{z:", "a*z^3", "-b", "1/(a*3*z^2)", "log(x - z)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("IntegrateString(%q) = %q, missing %q", expr, got, want)
		}
	}
}

func TestParametricAffineTrigPowerAndReciprocalShortcuts(t *testing.T) {
	cases := []string{
		"1/cos(a+b*x)^2",
		"sin(a+b*x)^2",
		"sin(a-b*x)^2",
		"cos(a+b*x)^2",
		"sin(a+b*x)^3",
		"cos(a+b*x)^3",
		"1/sin(a+b*x)",
		"1/cos(a+b*x)",
		"1/tan(a+b*x)",
	}
	for _, expr := range cases {
		t.Run(expr, func(t *testing.T) {
			parsed := mustParseParametricArithmeticExpr(t, expr)
			params := extractSymbolicParams(parsed, "x")
			got, ok := tryIntegrateAffineTrigWithParams(parsed, "x", params)
			if !ok {
				t.Fatalf("tryIntegrateAffineTrigWithParams(%q) did not match", expr)
			}
			ver := VerifyByDifferentiation(expr, got, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q -> %q: %+v", expr, got, ver)
			}
		})
	}
}

func TestIntegrateString_ParametricAffineTrigPowerAndReciprocalFamilies(t *testing.T) {
	cases := []string{
		"1/cos(a+b*x)^2",
		"1/cos(a-b*x)^2",
		"sin(a+b*x)^2",
		"sin(a-b*x)^2",
		"cos(a+b*x)^2",
		"sin(a+b*x)^3",
		"cos(a+b*x)^3",
		"1/sin(a+b*x)",
		"1/cos(a+b*x)",
		"1/tan(a+b*x)",
	}
	for _, expr := range cases {
		t.Run(expr, func(t *testing.T) {
			got := integrateOrTimeout(t, expr, "x", 2*time.Second)
			if got == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) = %q, want affine trig primitive", expr, got)
			}
			ver := VerifyByDifferentiation(expr, got, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q -> %q: %+v", expr, got, ver)
			}
		})
	}
}
