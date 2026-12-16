package polynomial

import (
	"ferratica/parser"
	"testing"
)

// sqrt(x^4-2*x^2+1) = sqrt((x^2-1)^2) is x^2-1 only where Re(x^2-1) > 0 and 1-x^2 elsewhere
// (Corless-Jeffrey Thm 5). (1/2)*log((x-1)/(x+1)) differentiates to 1/(x^2-1), so it is wrong on
// |Re x| < 1: at x = -0.55 the integrand is 1/0.7 > 0 while the "answer" has derivative -1/0.7. This
// test used to require it to VERIFY (it did, in the abstract field where sqrt((x^2-1)^2) = x^2-1);
// since Ferratica-c3q0 the verifier refutes it with a witness, and the branch-correct form
// s*F with s = sqrt(x^4-2*x^2+1)/(x^2-1), a locally constant +-1 (Schultz §7 Lemma 7.4), verifies.
func TestVerifyByDifferentiation_PerfectSquareQuarticRadical(t *testing.T) {
	expr := "1/sqrt(x^4-2*x^2+1)"

	wrong := VerifyByDifferentiation(expr, "(1/2)*log((x - 1)/(x + 1))", "x")
	if wrong == nil || wrong.Valid || wrong.IsSkipped() {
		t.Fatalf("the region-wrong answer must be refuted, got %+v", wrong)
	}

	right := VerifyByDifferentiation(expr, "sqrt(x^4-2*x^2+1)/(x^2-1)*(1/2)*log((x - 1)/(x + 1))", "x")
	if right == nil || !right.Valid {
		t.Fatalf("the branch-correct answer must verify, got %+v", right)
	}

	got, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString(%q): %v", expr, err)
	}
	v, verr := verifyByComplexADAt(got, expr, "x", nil, []complex128{
		complex(-0.55, 0.1), complex(-0.55, -0.1), complex(0.3, 0.2), complex(2.3, 0.1), complex(-2.3, -0.1),
	})
	if verr != nil || v.checked < 4 || v.worst > 1e-8 {
		t.Fatalf("IntegrateString(%q) = %q is wrong somewhere (checked=%d worst=%v)", expr, got, v.checked, v.worst)
	}
}

func TestFieldBuilder_PerfectSquareSqrtUsesRadicandVariable(t *testing.T) {
	builder := NewFieldBuilder("x")

	logExpr, errs := parser.Parse("log((x - 1)/(x + 1))")
	if len(errs) > 0 {
		t.Fatalf("parse log expr: %v", errs[0].Message)
	}
	if _, err := builder.Build(logExpr); err != nil {
		t.Fatalf("build log expr: %v", err)
	}

	radicalExpr, errs := parser.Parse("1/sqrt(x^4-2*x^2+1)")
	if len(errs) > 0 {
		t.Fatalf("parse radical expr: %v", errs[0].Message)
	}
	rf, err := builder.Build(radicalExpr)
	if err != nil {
		t.Fatalf("build radical expr: %v", err)
	}
	if got := rf.String(); got != "1 / (x^2 - 1)" {
		t.Fatalf("expected simplified rational radical, got %q", got)
	}
}
