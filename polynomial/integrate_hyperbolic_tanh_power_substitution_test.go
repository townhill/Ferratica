package polynomial

import (
	"strings"
	"testing"

	"ferratica/ast"
)

// hthTestSubst is the back-substitution of (b*tanh(u))^(n/2): theta = atanh(w^2/b) becomes u, w becomes sqrt(b*tanh(u)).
func hthTestSubst(t *testing.T, u string) func(ast.Expr) ast.Expr {
	t.Helper()
	arg, inner := mustParseOrNil("w^2/b"), mustParseOrNil(u)
	root := mustParseOrNil("sqrt(b*tanh(" + u + "))")
	if arg == nil || inner == nil || root == nil {
		t.Fatal("test input does not parse")
	}
	return func(e ast.Expr) ast.Expr {
		return substituteSymbolAST(hthReplaceTheta(e, arg, inner), "w", root)
	}
}

func TestHthReplaceThetaReadsEverySpelling(t *testing.T) {
	arg, u := mustParseOrNil("w^2/b"), mustParseOrNil("e+f*x")
	for _, name := range []string{"atanh", "arctanh", "artanh"} {
		got := formatExpr(hthReplaceTheta(mustParseOrNil("2*"+name+"(w^2/b)/w"), arg, u))
		if want := formatExpr(mustParseOrNil("2*(e+f*x)/w")); got != want {
			t.Errorf("%s: got %s, want %s", name, got, want)
		}
		// Another argument is not theta.
		if got := formatExpr(hthReplaceTheta(mustParseOrNil(name+"(w/b)"), arg, u)); !strings.Contains(got, "tanh(w/b)") {
			t.Errorf("%s(w/b) was replaced: %s", name, got)
		}
	}
}

func TestHthSubstituteAnswerRootSum(t *testing.T) {
	const sum = "2*arctanh(w^2/b)/w + Σ_{z: 16*b^2*z^4 - 1 = 0} z*log(w + 2*z*b)"
	integrandIn := func(v string) ast.Expr { return mustParseOrNil("(c+d*" + v + ")/(b*tanh(e+f*" + v + "))^(3/2)") }

	t.Run("substituted inside and outside the sum", func(t *testing.T) {
		out, ok := hthSubstituteAnswer(sum, "w", hthTestSubst(t, "e+f*x"), integrandIn("x"))
		if !ok {
			t.Fatal("declined")
		}
		_, blocks, err := extractNumericRootSums(out)
		if err != nil || len(blocks) != 1 {
			t.Fatalf("no root sum in %s (%v)", out, err)
		}
		if blocks[0].zVar != "z" || !strings.Contains(blocks[0].argSrc, "tanh(e + f*x)") || strings.Contains(out, "w") || strings.Contains(out, "arctanh") {
			t.Errorf("wrong substitution: %s", out)
		}
	})
	t.Run("bound variable is not captured", func(t *testing.T) {
		out, ok := hthSubstituteAnswer(sum, "w", hthTestSubst(t, "e+f*z"), integrandIn("z"))
		if !ok {
			t.Fatal("declined")
		}
		_, blocks, err := extractNumericRootSums(out)
		if err != nil || len(blocks) != 1 {
			t.Fatalf("no root sum in %s (%v)", out, err)
		}
		b := blocks[0]
		if b.zVar == "z" || exprMentionsSymbol(b.rootPoly, "z") || !exprMentionsSymbol(b.coeff, b.zVar) ||
			!exprMentionsSymbol(b.arg, b.zVar) || !exprMentionsSymbol(b.arg, "z") {
			t.Errorf("the sum captured the integration variable: %s", out)
		}
	})
	t.Run("roots that depend on w are declined", func(t *testing.T) {
		if out, ok := hthSubstituteAnswer("Σ_{z: z^2 - w = 0} z*log(w + z)", "w", hthTestSubst(t, "e+f*x"), integrandIn("x")); ok {
			t.Errorf("accepted %s", out)
		}
	})
	t.Run("no root sum", func(t *testing.T) {
		out, ok := hthSubstituteAnswer("arctanh(w^2/b) + w", "w", hthTestSubst(t, "e+f*x"), integrandIn("x"))
		if !ok || strings.Contains(out, "arctanh") || !strings.Contains(out, "sqrt(b*tanh(e + f*x))") {
			t.Errorf("got %q, %v", out, ok)
		}
	})
}

// RUBI 6.3 (c+d*x)*(b*tanh(e+f*x))^(n/2) and variations. The n = -3 row was lost when the nested answer began to carry a root
// sum and to print arctanh.
func TestHyperbolicTanhPowerSubstitutionAnswers(t *testing.T) {
	for _, tc := range []struct{ integrand, variable string }{
		{"(c+d*x)/(b*tanh(e+f*x))^(3/2)", "x"},
		{"(c+d*z)/(b*tanh(e+f*z))^(3/2)", "z"},
		{"x/(b*tanh(x))^(3/2)", "x"},
		{"(c+d*x)/(b*tanh(e+f*x))^(5/2)", "x"},
		{"(c+d*x)/(b*tanh(e+f*x))^(1/2)", "x"},
		{"(c+d*x)*(b*tanh(e+f*x))^(3/2)", "x"},
	} {
		t.Run(tc.integrand, func(t *testing.T) {
			t.Parallel()
			out, err := IntegrateExpr(tc.integrand, tc.variable, nil)
			if err != nil || out == nil {
				t.Fatalf("IntegrateExpr: %v", err)
			}
			if out.Formatted == "" || outcomeHasNoAntiderivative(out) {
				t.Fatalf("no antiderivative: %s %q", out.Status, out.Formatted)
			}
			// The returned text itself must certify against the original integrand.
			if ver := verifyHypergeometricAnswerByComplexAD(tc.integrand, out.Formatted, tc.variable); !ver.Certifies() {
				t.Fatalf("answer not certified: %s", out.Formatted)
			}
			t.Log(out.Formatted)
		})
	}
}
