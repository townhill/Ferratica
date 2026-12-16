package algebraic

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

// End-to-end: the residue obstruction (Ferratica-3x01z) turns the RUBI 5.3.2 rows whose
// reference answer carries b*Unintegrable(...) into PROVED non-elementary verdicts, and leaves
// every elementary neighbour an answer.

func x3x01zOutcome(t *testing.T, expr string, params []string) *polynomial.IntegrationOutcome {
	t.Helper()
	out, err := polynomial.IntegrateExpr(expr, "x", &polynomial.IntegrateOptions{
		Params:          append([]string(nil), params...),
		AllowSplit:      true,
		AllowHeuristics: true,
		Verify:          true,
		DisplayMode:     polynomial.AlgebraicLogDisplayExplicit,
	})
	if err != nil {
		t.Fatalf("IntegrateExpr(%q, %v): %v", expr, params, err)
	}
	if out == nil {
		t.Fatalf("IntegrateExpr(%q, %v): nil outcome", expr, params)
	}
	return out
}

var abcde3x01z = []string{"a", "b", "c", "d", "e"}

func TestArctanOverOddPowerAndRadicalIsProvedNonElementary3x01z(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params []string
	}{
		// RUBI 5.3.2 rows 1204, 1206, 1212, 1214, 1221, 1229: the reference answer is the a part plus
		// b*Unintegrable(arctan(c*x)/(x^(2k+1)*(d+e*x^2)^(p/2)), x).
		{"(a+b*arctan(c*x))/(x*sqrt(d+e*x^2))", abcde3x01z},
		{"(a+b*arctan(c*x))/(x^3*sqrt(d+e*x^2))", abcde3x01z},
		{"(a+b*arctan(c*x))/(x*(d+e*x^2)^(3/2))", abcde3x01z},
		{"(a+b*arctan(c*x))/(x^3*(d+e*x^2)^(3/2))", abcde3x01z},
		{"(a+b*arctan(c*x))/(x*(d+e*x^2)^(5/2))", abcde3x01z},
		{"(a+b*arctan(c*x))/(x^3*(d+e*x^2)^(5/2))", abcde3x01z},
		// the arctan part alone
		{"b*arctan(c*x)/(x^3*(d+e*x^2)^(3/2))", []string{"b", "c", "d", "e"}},
		// no parameters: the radicand 1+x^2 is the denominator of D(arctan x), so the coordinate
		// denominators share it; the places over x = 0 still decide it.
		{"arctan(x)/(x*sqrt(1+x^2))", nil},
	} {
		out := x3x01zOutcome(t, tc.expr, tc.params)
		answered := out.Semantics == polynomial.IntegrationSemanticCertifiedSpecialFunction
		if out.Semantics == polynomial.IntegrationSemanticCertifiedSpecialFunction {
			// A post-failure route answered the row in special functions (arctan(x)/(x*sqrt(1+x^2)) in
			// dilogarithms since RUBI batch 26). The answer must be a certified one, and the proof must
			// still be what the pipeline holds with the post-failure routes switched off.
			if out.Certificate == nil || !out.Certificate.Verified {
				t.Fatalf("%s: special-function answer without a verified certificate: %q", tc.expr, out.Formatted)
			}
			proved, err := polynomial.IntegrateExpr(tc.expr, "x", &polynomial.IntegrateOptions{
				Params:      append([]string(nil), tc.params...),
				AllowSplit:  true,
				Verify:      true,
				DisplayMode: polynomial.AlgebraicLogDisplayExplicit,
			})
			if err != nil || proved == nil {
				t.Fatalf("%s without heuristics: %v", tc.expr, err)
			}
			out = proved
		}
		if out.Status != polynomial.IntegrationStatusNonElementary || out.Semantics != polynomial.IntegrationSemanticProvedNonElementary {
			t.Fatalf("%s: status %q semantics %q formatted %q, want the proved verdict", tc.expr, out.Status, out.Semantics, out.Formatted)
		}
		if out.Certificate == nil {
			t.Fatalf("%s: no certificate", tc.expr)
		}
		for _, needle := range []string{"limited integration", "residue polynomial", "formula (7)", "Bronstein Thm 5.8.1"} {
			if !strings.Contains(out.Certificate.Reason, needle) {
				t.Fatalf("%s: certificate reason lacks %q: %q", tc.expr, needle, out.Certificate.Reason)
			}
		}
		got, gerr := polynomial.IntegrateStringWithParams(tc.expr, "x", tc.params)
		if answered {
			// the string API prints the certified special-function answer of the outcome above
			if gerr != nil || got == "Non-elementary integral" || !strings.Contains(got, "polylog(") {
				t.Fatalf("%s: string API printed %q (err %v), want the special-function answer", tc.expr, got, gerr)
			}
			continue
		}
		if gerr != nil || got != "Non-elementary integral" {
			t.Fatalf("%s: string API printed %q (err %v), want the proved verdict", tc.expr, got, gerr)
		}
	}
}

// Tamper controls: the same shapes with an elementary integral must get an answer, never a verdict.
func TestArctanRadicalElementaryNeighboursStillIntegrate3x01z(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params []string
	}{
		// RUBI rows 1213 and 1215 (even powers of x): elementary.
		{"(a+b*arctan(c*x))/(x^2*(d+e*x^2)^(3/2))", abcde3x01z},
		{"(a+b*arctan(c*x))/(x^4*(d+e*x^2)^(3/2))", abcde3x01z},
		// D(arctan(c*x)*sqrt(d+e*x^2)/x): the leading coefficient is an exact derivative.
		{"c*sqrt(d+e*x^2)/(x*(1+c^2*x^2))-d*arctan(c*x)/(x^2*sqrt(d+e*x^2))", []string{"c", "d", "e"}},
		// a = 1/(x^2*y) = D(-y/x): no residues.
		{"arctan(c*x)/(x^2*sqrt(1+x^2))", []string{"c"}},
		// a = 1/y^3 has poles only where D(arctan x) does (shared support): elementary,
		// arctan(x)*x/sqrt(1+x^2) + 1/sqrt(1+x^2).
		{"arctan(x)/(1+x^2)^(3/2)", nil},
	} {
		out := x3x01zOutcome(t, tc.expr, tc.params)
		// A root-sum display answer has its string verification skipped and is classified
		// unsupported although it is an answer (PR #235: only certified outcomes are Success), so
		// the check here is "an answer and never a verdict", not "verified".
		if out.Status == polynomial.IntegrationStatusNonElementary || out.Semantics == polynomial.IntegrationSemanticProvedNonElementary {
			t.Fatalf("%s: status %q semantics %q formatted %q: an elementary integrand got a verdict", tc.expr, out.Status, out.Semantics, out.Formatted)
		}
		if polynomial.IsNoElementaryAnswerOutput(out.Formatted) || strings.TrimSpace(out.Formatted) == "" {
			t.Fatalf("%s: status %q formatted %q is not an answer", tc.expr, out.Status, out.Formatted)
		}
	}
}
