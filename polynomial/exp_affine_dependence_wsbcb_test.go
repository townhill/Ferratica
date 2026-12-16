package polynomial

// Ferratica-wsbcb (review finding S2): dependent exponentials whose exponents differ by a
// rational factor AND an additive constant, e.g. exp(2*x+1) and exp(x), must be rewritten over one
// common generator instead of failing with "exp(x) is algebraically dependent on existing
// extension".
//
// SOURCE. Bronstein Thm 9.3.1 and Cor 9.3.1(ii), printed pp.283-285
// (Bronstein/Images/Chapter 9/page_299.png..page_301.png): exp(b) is algebraic over the tower iff
// Db = sum r_i Da_i with r_i in Q, and then t^e = c*u with c a constant. For exponents in C(x):
// exp(A) = exp(d) * exp(eta)^n with n in Z and d = A - n*eta a constant.

import (
	"errors"
	"math/big"
	"strings"
	"testing"
)

// TestDependentAffineExponentialsIntegrate covers the reported rows and their variations. Every
// answer must be Success with a certifying (unskipped, exact) verification record, and must also
// pass an independent VerifyByDifferentiation of the rendered string.
func TestDependentAffineExponentialsIntegrate(t *testing.T) {
	cases := []string{
		// The review's reproductions.
		"exp(2*x+1)+exp(x)",
		"exp(3*x-1)+exp(x)",
		"exp(x/2)+exp(x/3+1)",
		"exp(x+1)+exp(x)",
		"exp(3*x-1)*exp(x)",
		// Variations: products, lcm of denominators, negative and reordered coefficients.
		"exp(2*x+1)*exp(x)",
		"exp(x/2+3)+exp(x/3)",
		"exp(-2*x+1)+exp(x)",
		"exp(x)+exp(2*x+1)",
		"exp(1-x)+exp(2*x+3)",
		"exp(-x/2+1)+exp(-x/3)",
		"exp(2*x+1)+exp(x)+exp(x/2)",
		"x*exp(2*x+1)+exp(x)",
		"exp(2*x+1)/(1+exp(x))",
		// Non-rational constant terms: a free parameter and a numeric radical.
		"exp(2*x+a)+exp(x)",
		"exp(2*x+sqrt(2))+exp(x)",
		// e^A spelling.
		"e^(2*x+1)+e^x",
		// Controls that already worked.
		"exp(2*x)+exp(x)",
		"exp(x+1)+exp(2*x)",
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			outcome, err := IntegrateExpr(expr, "x", nil)
			if err != nil {
				t.Fatalf("IntegrateExpr(%q) error: %v", expr, err)
			}
			if outcome == nil || outcome.Status != IntegrationStatusSuccess {
				t.Fatalf("IntegrateExpr(%q) status=%v formatted=%q, want success", expr, statusOf(outcome), formattedOf(outcome))
			}
			if outcome.Certificate == nil || !outcome.Certificate.Verification.Certifies() {
				t.Fatalf("IntegrateExpr(%q) = %q is not certified by exact differentiation: %+v", expr, outcome.Formatted, outcome.Certificate)
			}
			if ver := VerifyByDifferentiation(expr, outcome.Formatted, "x"); !ver.Certifies() {
				t.Fatalf("VerifyByDifferentiation(%q, %q) does not certify: %s", expr, outcome.Formatted, ver.Details)
			}
		})
	}
}

// TestDependentAffineExponentialsNoFalseProof: integrands whose exponential part has no
// elementary antiderivative must not error out, and must never come back as an elementary
// success. The exp(x^2) family checks the rewrite on non-linear exponents (exp(2x^2+1) and
// exp(x^2) share the generator exp(x^2)).
func TestDependentAffineExponentialsNoFalseProof(t *testing.T) {
	for _, expr := range []string{
		"exp(x^2+1)+exp(x^2)",
		"exp(2*x^2+1)+exp(x^2)",
		"exp(x^2+1)+exp(x)/x",
	} {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			outcome, err := IntegrateExpr(expr, "x", nil)
			if err != nil {
				t.Fatalf("IntegrateExpr(%q) error: %v", expr, err)
			}
			if outcome == nil {
				t.Fatalf("IntegrateExpr(%q) returned no outcome", expr)
			}
			// The one success allowed is the certified erf/erfi answer of the Gaussian mode-sum route
			// (Ferratica-hoebr): a special-function antiderivative, not an elementary claim. The route
			// cannot read exp(x)/x, so the third row still has no answer.
			gaussian := outcome.Certificate != nil && outcome.Certificate.Method == "gaussian-mode-sum" &&
				outcome.Certificate.Verified && strings.Contains(outcome.Formatted, "erf") && !strings.Contains(expr, "/x")
			if outcome.Status == IntegrationStatusSuccess && !gaussian {
				t.Fatalf("IntegrateExpr(%q) = %q claims an elementary antiderivative", expr, outcome.Formatted)
			}
			t.Logf("%s: status=%s formatted=%q", expr, outcome.Status, outcome.Formatted)
		})
	}
}

// TestRewriteExpToPrimitiveGeneratorAdjoinsOneMonomial checks the builder directly: a dependent
// family is adjoined as exactly ONE exponential monomial, and the exp of the constant offset is a
// constant of the field.
func TestRewriteExpToPrimitiveGeneratorAdjoinsOneMonomial(t *testing.T) {
	cases := []struct {
		expr    string
		wantExp int
	}{
		{"exp(2*x+1)+exp(x)", 1},
		{"exp(x/2)+exp(x/3+1)", 1},
		{"exp(-2*x+1)+exp(x)", 1},
		{"exp(2*x+a)+exp(x)", 1},
		{"exp(2*x^2+1)+exp(x^2)", 1},
		{"exp(2*x+1)+exp(x)+exp(x^2)", 2},
		// Nested: the exponents 2*exp(x)+1 and exp(x) live in Q(x)(exp(x)).
		{"exp(2*exp(x)+1)+exp(exp(x))", 2},
	}
	for _, c := range cases {
		c := c
		t.Run(c.expr, func(t *testing.T) {
			parsed := parseBuilderCacheExpr(t, c.expr)
			fb := NewFieldBuilder("x")
			if _, err := fb.BuildNormalized(parsed); err != nil {
				t.Fatalf("BuildNormalized(%q): %v", c.expr, err)
			}
			if got := countExtensionsOf(fb.Field, ExtensionExp); got != c.wantExp {
				t.Fatalf("BuildNormalized(%q) adjoined %d exponential monomials, want %d", c.expr, got, c.wantExp)
			}
		})
	}
}

// TestRewriteExpToPrimitiveGeneratorLeavesIndependentExponentials: exponents with an irrational
// or parametric ratio are independent and must not be regrouped.
func TestRewriteExpToPrimitiveGeneratorLeavesIndependentExponentials(t *testing.T) {
	for _, expr := range []string{
		"exp(a*x)+exp(x)",
		"exp(x^2)+exp(x)",
		"exp(sqrt(2)*x)+exp(x)",
	} {
		parsed := parseBuilderCacheExpr(t, expr)
		fb := NewFieldBuilder("x")
		if got := fb.rewriteExpToPrimitiveGenerator(parsed); formatExprKey(got) != formatExprKey(parsed) {
			t.Fatalf("rewrite changed independent exponentials %q into %s", expr, formatExprKey(got))
		}
	}
}

// TestDependentExpExtensionIsTypedDecline: when a dependent exponential reaches
// ConstructElementaryExtension without having been rewritten, the error is a typed decline
// (errors.Is ErrDependentExtension), never an untyped hard error, and keeps its old message.
func TestDependentExpExtensionIsTypedDecline(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	twoXPlusOne := x.Mul(NewRationalConst(big.NewRat(2, 1))).Add(rationalOne)
	if err := field.AddExpExtension(twoXPlusOne, "t1"); err != nil {
		t.Fatalf("AddExpExtension(2x+1): %v", err)
	}
	err := field.AddExpExtension(x, "t2")
	if err == nil {
		t.Fatalf("AddExpExtension(x) over exp(2x+1) succeeded; exp(x) is algebraic over it")
	}
	if !errors.Is(err, ErrDependentExtension) {
		t.Fatalf("dependent exp error is not typed: %v", err)
	}
	var dep *DependentExtensionError
	if !errors.As(err, &dep) || dep.Type != ExtensionExp || len(dep.Existing) != 1 || dep.Existing[0] != "t1" {
		t.Fatalf("unexpected typed error payload: %#v", dep)
	}
	if !strings.Contains(err.Error(), "algebraically dependent on existing extension: t1") {
		t.Fatalf("message changed: %v", err)
	}
}

func statusOf(o *IntegrationOutcome) IntegrationStatus {
	if o == nil {
		return ""
	}
	return o.Status
}

func formattedOf(o *IntegrationOutcome) string {
	if o == nil {
		return ""
	}
	return o.Formatted
}
