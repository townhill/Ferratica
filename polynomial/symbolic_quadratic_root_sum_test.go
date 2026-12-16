package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-j8le: evaluate low-degree root-sum outputs to explicit closed forms.
//
// Every CONCRETE member of the quadratic family already rendered explicitly -- 1/(x^2+1) as
// arctan(x), 1/(x^2-4) as (1/4)log((x-2)/(x+2)), 1/(x^2+x-1) as a real log. Only the
// symbolic-coefficient case fell back to
//
//	Sigma_{z: a*z^2 + b*z + c = 0} (1/(2*a*z + b))*log(x - z)
//
// THE CLOSED FORM. With D = sqrt(b^2-4ac) the roots are z± = (-b ± D)/(2a), and the residue
// denominator 2*a*z+b evaluates to ±D there, so the sum telescopes to
//
//	(1/D) * log((2*a*x + b - D)/(2*a*x + b + D))
//
// Verified by differentiation: with u = 2*a*x+b, d/dx log((u-D)/(u+D)) = 4*a*D/(u^2-D^2) and
// u^2-D^2 = 4*a*(a*x^2+b*x+c), so the derivative is D/(a*x^2+b*x+c) and the 1/D factor cancels.

func TestSymbolicQuadraticDenominatorRendersExplicitLog(t *testing.T) {
	for _, expr := range []string{
		"1/(a*x^2+b*x+c)",
		"1/(p*x^2+q*x+r)",
	} {
		t.Run(expr, func(t *testing.T) {
			got, err := IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("%s: %v", expr, err)
			}
			if strings.Contains(got, "Σ") {
				t.Fatalf("%s: a quadratic denominator has closed-form roots and must not be left "+
					"as a root sum, got %q", expr, got)
			}
			if !strings.Contains(got, "log(") || !strings.Contains(got, "sqrt(") {
				t.Fatalf("%s: expected the (1/sqrt(disc))*log(...) closed form, got %q", expr, got)
			}
			// Symbolic parameters, so the real-sample verdict abstains; certify by exact
			// instantiation at independent parameter tuples instead.
			ver, ok := verifyByParameterInstantiation(expr, got, "x")
			if !ok || ver == nil {
				t.Fatalf("%s: exact parameter instantiation could not run, so %q is uncertified", expr, got)
			}
			if !ver.Valid {
				t.Fatalf("%s: closed form %q failed exact verification: %s", expr, got, ver.Details)
			}
		})
	}
}

// TestRootDependentNumeratorKeepsRootSum pins the guard on the telescoping identity.
//
// The single-logarithm form multiplies ONE numerator value through both terms, so it is valid
// only when the numerator is free of the root variable. With a z-dependent numerator the two
// terms carry different values N(z+) and N(z-) and do not combine. Writing one anyway leaked a
// free z into the answer -- x/(a*x^2+b*x+c) returned "z/sqrt(...)*log(...)", which exact
// parameter instantiation rejected. The root sum is the correct output here.
func TestRootDependentNumeratorKeepsRootSum(t *testing.T) {
	const expr = "x/(a*x^2+b*x+c)"
	got, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("%s: %v", expr, err)
	}
	if !strings.Contains(got, "Σ") {
		// If a future change DOES evaluate this correctly, it must not leak the root variable.
		if containsRootVariableToken(got, "z") {
			t.Fatalf("%s: answer leaks the free root variable z: %q", expr, got)
		}
		if ver, ok := verifyByParameterInstantiation(expr, got, "x"); ok && ver != nil && !ver.Valid {
			t.Fatalf("%s: non-root-sum answer %q failed exact verification: %s", expr, got, ver.Details)
		}
	}
}

// TestConcreteQuadraticFormsUnchanged is the no-regression half: the explicit renderings that
// already worked must not be displaced by the symbolic path.
func TestConcreteQuadraticFormsUnchanged(t *testing.T) {
	for _, tc := range []struct{ expr, want string }{
		{"1/(x^2+1)", "arctan(x)"},
		{"1/(x^2-4)", "(1/4)*log((x - 2)/(x + 2))"},
	} {
		got, err := IntegrateString(tc.expr, "x")
		if err != nil {
			t.Fatalf("%s: %v", tc.expr, err)
		}
		if got != tc.want {
			t.Fatalf("%s:\n got  %s\n want %s", tc.expr, got, tc.want)
		}
	}
}

// TestContainsRootVariableToken pins the token match: it must not fire on a longer identifier
// that merely contains the letter.
func TestContainsRootVariableToken(t *testing.T) {
	for _, tc := range []struct {
		s    string
		want bool
	}{
		{"z/(2*a*z + b)", true},
		{"1/(2*a*z + b)", true},
		{"1", false},
		{"zeta + 1", false},
		{"a*xz + 1", false},
		{"2*z", true},
	} {
		if got := containsRootVariableToken(tc.s, "z"); got != tc.want {
			t.Errorf("containsRootVariableToken(%q) = %v, want %v", tc.s, got, tc.want)
		}
	}
}
