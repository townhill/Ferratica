package polynomial

import (
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

func eiFilterExpr(t *testing.T, src string) ast.Expr {
	t.Helper()
	e, errs := parser.Parse(src)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", src, errs)
	}
	return e
}

// Ferratica-zm7jq. exp(u) is a new monomial over the field of the integrand unless Du is a
// rational combination of the structure theorem's terms (Bronstein, Cor. 9.3.1(ii) and p.292).
func TestEiGuessFilterFollowsTheStructureTheorem(t *testing.T) {
	for _, c := range []struct {
		integrand, base string
		isNew           bool
	}{
		{"exp(x)/x", "x", false},
		{"exp(x)/x", "2*x", false},
		{"exp(x)/x", "x/3", false}, // exp(x/3) is a radical over the field, not a new monomial
		{"exp(x)/x", "x+1", false},
		{"exp(x)/x", "x^2", true},
		{"exp(x)/x", "1/x", true},
		{"exp(x)*log(x)", "log(x)", false}, // exp(log(x)) = x
		{"exp(x)*log(x)", "x+2*log(x)", false},
		{"exp(x)*log(x)", "x*log(x)", true},
		{"exp(exp(x))*log(x+1)", "log(x+1)+exp(x)", false},
		{"exp(exp(x))*log(x+1)", "exp(2*x)", true},
	} {
		filter := newEiGuessFilter(eiFilterExpr(t, c.integrand), "x")
		if filter == nil {
			t.Errorf("%s: no filter", c.integrand)
			continue
		}
		if got := filter.expIsNew(eiFilterExpr(t, c.base)); got != c.isNew {
			t.Errorf("%s: exp(%s) is new = %v", c.integrand, c.base, got)
		}
	}
}

// What the filter cannot decide it keeps: a base outside the field, a constant, and no filter at all.
func TestEiGuessFilterKeepsWhatItCannotDecide(t *testing.T) {
	fresh := func() *eiGuessFilter {
		filter := newEiGuessFilter(eiFilterExpr(t, "exp(x)/x"), "x")
		if filter == nil {
			t.Fatal("no filter")
		}
		return filter
	}
	for _, base := range []string{"log(x+7)", "sqrt(x+7)", "3"} {
		filter := fresh()
		for ask := 0; ask < 2; ask++ { // the first question may adjoin the base to the filter's field
			if filter.expIsNew(eiFilterExpr(t, base)) {
				t.Errorf("exp(%s) was reported as proved new, question %d", base, ask+1)
			}
			if filter.differenceVaries(eiFilterExpr(t, base), eiFilterExpr(t, base)) {
				t.Errorf("%s was reported to differ from itself", base)
			}
		}
	}
	var none *eiGuessFilter
	if none.expIsNew(eiFilterExpr(t, "x^2")) || none.differenceVaries(eiFilterExpr(t, "x"), eiFilterExpr(t, "x^2")) {
		t.Error("a missing filter dropped a guess")
	}
	for pair, varies := range map[[2]string]bool{{"x", "x+3"}: false, {"x", "2*x"}: true, {"x", "x"}: false, {"x", "log(x+7)"}: false} {
		if got := fresh().differenceVaries(eiFilterExpr(t, pair[0]), eiFilterExpr(t, pair[1])); got != varies {
			t.Errorf("(%s)-(%s) varies = %v", pair[0], pair[1], got)
		}
	}
}

// The integrals the route is for keep their answers.
func TestEiPhase3DirectStillAnswers(t *testing.T) {
	for _, integrand := range []string{"exp(x)/x", "exp(x)/(x+1)", "exp(1/x)", "1/log(x)", "exp(-2*x)/x", "exp(x)/log(x)*0+exp(3*x)/x"} {
		outcome, err := IntegrateExpr(integrand, "x", nil)
		if err != nil || outcome == nil || outcome.Semantics != IntegrationSemanticCertifiedSpecialFunction {
			t.Errorf("%s: %+v, %v", integrand, outcome, err)
		}
	}
}
