package polynomial

// Reserved symbol names (Ferratica-nrent): a symbol of the request named like one of the
// integrator's own variables must stay the user's symbol. See reserved_symbol_names.go.

import (
	"strings"
	"testing"
)

func TestIsReservedSymbolName(t *testing.T) {
	for _, name := range []string{"z", "Z", "z1", "z27", "y1", "t3", "u2", "c1", "C1", "s4", "w1", "a1", "i2", "Y1"} {
		if !isReservedSymbolName(name) {
			t.Errorf("%q should be reserved", name)
		}
	}
	// The bare prefix letters (other than z) are ordinary names, and so is anything that is not
	// exactly one prefix letter followed by digits.
	for _, name := range []string{"", "x", "t", "y", "u", "c", "s", "w", "a", "i", "C", "b1", "x2", "zz", "zz1", "z1a", "y_1", "tt1", "theta1", "pi", "e"} {
		if isReservedSymbolName(name) {
			t.Errorf("%q should not be reserved", name)
		}
	}
}

func TestReservedSymbolAliasingRenamesSymbolsOnly(t *testing.T) {
	t.Run("nothing reserved: no aliasing", func(t *testing.T) {
		for _, expr := range []string{"x^2*sin(x)", "(a+b*x)^(1/3)/(c+d*x)", "t*y*u/(x+c)", "zz*x+zz1"} {
			if a, ok := newReservedSymbolAliasing(expr, "x", []string{"a", "b"}); ok {
				t.Errorf("%q was aliased: %+v", expr, a)
			}
		}
	})
	t.Run("parameters, variable and declared parameters", func(t *testing.T) {
		a, ok := newReservedSymbolAliasing("z*y1/(x^3 + z) + log(c1 + x)*zz", "x", []string{"z", "q"})
		if !ok {
			t.Fatal("not aliased")
		}
		// zz is already a symbol of the request, so z cannot take it.
		if got, want := a.expr, "zzz*yy1/(x^3 + zzz) + log(cc1 + x)*zz"; got != want {
			t.Errorf("expr = %q, want %q", got, want)
		}
		if a.variable != "x" || len(a.params) != 2 || a.params[0] != "zzz" || a.params[1] != "q" {
			t.Errorf("variable %q params %v", a.variable, a.params)
		}
		for name, alias := range a.toAlias {
			if a.toOriginal[alias] != name || isReservedSymbolName(alias) {
				t.Errorf("alias %q of %q is not a fresh unreserved name", alias, name)
			}
		}
	})
	t.Run("the integration variable", func(t *testing.T) {
		a, ok := newReservedSymbolAliasing("1/(z^3 + a)", "z", nil)
		if !ok || a.expr != "1/(zz^3 + a)" || a.variable != "zz" {
			t.Fatalf("got ok=%v %+v", ok, a)
		}
	})
	t.Run("a function name is not a symbol", func(t *testing.T) {
		// sin is a call; the symbol z inside it is renamed, the call is not.
		a, ok := newReservedSymbolAliasing("sin(z)*z", "x", nil)
		if !ok || a.expr != "sin(zz)*zz" {
			t.Fatalf("got ok=%v %+v", ok, a)
		}
	})
}

// On the way back, a bound variable of the answer that coincides with a user's name is renamed
// away BEFORE the aliases are restored; otherwise the restoration recreates the capture.
func TestReservedSymbolAliasingRestoresWithoutCapture(t *testing.T) {
	a, ok := newReservedSymbolAliasing("1/(x^3 + z)", "x", nil)
	if !ok {
		t.Fatal("not aliased")
	}
	out := a.restoreOutcome(&IntegrationOutcome{
		Expr:      a.expr,
		Variable:  a.variable,
		Formatted: "Σ_{z: 27*zz^2*z^3 - 1 = 0} z*log(x + 3*zz*z)",
		Certificate: &IntegrationCertificate{
			Reason:       "rational base case over Q(zz)",
			Verification: &VerificationResult{Valid: true, Details: "checked at zz=3.7"},
		},
		Trace: []IntegrationTraceEntry{{Formula: "1/(x^3 + zz)", Message: "residues z"}},
	}, "1/(x^3 + z)", "x")
	if got, want := out.Formatted, "Σ_{w: 27*z^2*w^3 - 1 = 0} w*log(x + 3*z*w)"; got != want {
		t.Errorf("Formatted = %q, want %q", got, want)
	}
	if out.Expr != "1/(x^3 + z)" || out.Variable != "x" {
		t.Errorf("Expr %q Variable %q were not restored", out.Expr, out.Variable)
	}
	if got := out.Certificate.Reason; got != "rational base case over Q(z)" {
		t.Errorf("Reason = %q", got)
	}
	if got := out.Certificate.Verification.Details; got != "checked at z=3.7" {
		t.Errorf("Details = %q", got)
	}
	if got := out.Trace[0].Formula; got != "1/(x^3 + z)" {
		t.Errorf("trace formula = %q", got)
	}
	// The same bound variable gets the same new name in every text.
	if got := out.Trace[0].Message; got != "residues w" {
		t.Errorf("trace message = %q", got)
	}

	t.Run("w is taken", func(t *testing.T) {
		a, ok := newReservedSymbolAliasing("w/(x^3 + z)", "x", nil)
		if !ok {
			t.Fatal("not aliased")
		}
		out := a.restoreOutcome(&IntegrationOutcome{Formatted: "w*(Σ_{z: 27*zz^2*z^3 - 1 = 0} z*log(x + 3*zz*z))"}, "w/(x^3 + z)", "x")
		if strings.Contains(out.Formatted, "Σ_{z:") || strings.Contains(out.Formatted, "Σ_{w:") {
			t.Errorf("the bound variable still collides with a symbol of the request: %q", out.Formatted)
		}
		if !strings.Contains(out.Formatted, "27*z^2*") {
			t.Errorf("the user's z was not restored: %q", out.Formatted)
		}
	})
	t.Run("a bound variable that collides with nothing is kept", func(t *testing.T) {
		a, ok := newReservedSymbolAliasing("1/(x^3 + z1)", "x", nil)
		if !ok {
			t.Fatal("not aliased")
		}
		out := a.restoreOutcome(&IntegrationOutcome{Formatted: "Σ_{z: 27*zz1^2*z^3 - 1 = 0} z*log(x + 3*zz1*z)"}, "1/(x^3 + z1)", "x")
		if got, want := out.Formatted, "Σ_{z: 27*z1^2*z^3 - 1 = 0} z*log(x + 3*z1*z)"; got != want {
			t.Errorf("Formatted = %q, want %q", got, want)
		}
	})
}

// End to end on the rational base case, which needs no algebraic core: a parameter or an
// integration variable named like the root-sum variable. On the base, 1/(x^3+z) returned no
// answer at all (the check of its own result read the parameter z as a root variable).
func TestIntegrateRationalWithReservedNames(t *testing.T) {
	for _, tc := range []struct {
		integrand, variable string
	}{
		{"1/(x^3+z)", "x"},
		{"1/(x^3+z1)", "x"},
		{"x/(x^3+z*x+1)", "x"},
		{"1/(z^3+a)", "z"},
		{"1/(z^3+z1)", "z"},
		{"1/(x^3+c1)", "x"},
		{"1/(x^3+y1*x+t1)", "x"},
	} {
		t.Run(tc.integrand+" d"+tc.variable, func(t *testing.T) {
			outcome, err := IntegrateExpr(tc.integrand, tc.variable, nil)
			if err != nil {
				t.Fatalf("integration failed: %v", err)
			}
			if outcome.Expr != tc.integrand || outcome.Variable != tc.variable {
				t.Errorf("outcome describes %q d%s, not the request", outcome.Expr, outcome.Variable)
			}
			answer := outcome.Formatted
			if strings.TrimSpace(answer) == "" || isNonElementaryOutputString(answer) {
				t.Fatalf("no answer: %q (status %v)", answer, outcome.Status)
			}
			for _, alias := range []string{"zz", "yy1", "tt1", "cc1", "zz1"} {
				if exprTextHasIdentifier(answer, alias) {
					t.Errorf("the alias %q leaked into the answer: %s", alias, answer)
				}
			}
			if !answerHasRootSum(answer) {
				t.Fatalf("expected a root-sum answer, got %s", answer)
			}
			if v := verifyRenderedRootSumNumeric(tc.integrand, answer, tc.variable); v != renderedMatch {
				t.Fatalf("the printed answer is not confirmed: verdict %v\n  %s", v, answer)
			}
		})
	}
}

// exprTextHasIdentifier reports whether name occurs in s as a whole identifier.
func exprTextHasIdentifier(s, name string) bool {
	found := false
	scanIdentifiers(s, func(ident string, _ bool) string {
		if ident == name {
			found = true
		}
		return ident
	})
	return found
}

// A request without a reserved-shaped name must not be touched: same outcome object path, same
// answer, and no second parse of the text.
func TestIntegrateWithoutReservedNamesIsUnchanged(t *testing.T) {
	if exprTextMayHoldReservedName("(a+b*x)^(4/3)/(x^4*(c+d*x^3)) + sin(t*x)*exp(-u) + 2e5 + x2") {
		t.Errorf("the pre-filter saw a reserved name where there is none")
	}
	if !exprTextMayHoldReservedName("1/(x^3 + z)") || !exprTextMayHoldReservedName("y1 + x") {
		t.Errorf("the pre-filter missed a reserved name")
	}
}
