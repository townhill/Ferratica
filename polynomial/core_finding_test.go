package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// Ferratica-zm7jq: what the exact core found is handed to the string pipeline, for the integrand
// it was found for and for no other.

func TestKnownFindingIsAboutOneIntegrand(t *testing.T) {
	var none *knownFinding
	if none.about("exp(x^2)", "x") != coreOpen {
		t.Error("no finding was read as a finding")
	}
	known := &knownFinding{expr: "exp(x^2)", variable: "x", finding: coreObstructed}
	for _, c := range []struct {
		expr, variable string
		want           coreFinding
	}{
		{"exp(x^2)", "x", coreObstructed},
		{"exp(x^2)", "y", coreOpen},
		{"2*x*exp(x^2)", "x", coreOpen},
		{"exp(x^2)+x", "x", coreOpen},
	} {
		if got := known.about(c.expr, c.variable); got != c.want {
			t.Errorf("about(%s d%s) = %v, want %v", c.expr, c.variable, got, c.want)
		}
	}
}

func TestCarryObstructionCarriesOnlyAProof(t *testing.T) {
	for _, failed := range []*IntegrationOutcome{nil, {}, {finding: coreOpen}, {finding: coreAnswered}} {
		if carryObstruction(failed, "exp(y^2)", "y") != nil {
			t.Errorf("%+v was carried", failed)
		}
	}
	adjust := carryObstruction(&IntegrationOutcome{finding: coreObstructed}, "exp(y^2)", "y")
	if adjust == nil {
		t.Fatal("a proved obstruction was not carried")
	}
	opts := &IntegrateOptions{}
	adjust(opts)
	if opts.known.about("exp(y^2)", "y") != coreObstructed || opts.known.about("exp(x^2)", "x") != coreOpen {
		t.Errorf("the finding was attached to the wrong integrand: %+v", opts.known)
	}
}

func TestSameFunctionAsRestatesTheFinding(t *testing.T) {
	opts := &IntegrateOptions{known: &knownFinding{expr: "f", variable: "x", finding: coreObstructed}}
	image := opts.sameFunctionAs("f", "x", "g", "y")
	if image.known.about("g", "y") != coreObstructed || image.known.about("f", "x") != coreOpen {
		t.Errorf("image options: %+v", image.known)
	}
	if opts.known.about("f", "x") != coreObstructed {
		t.Error("the options of the original request were changed")
	}
	if other := opts.sameFunctionAs("h", "x", "g", "y"); other.known.about("g", "y") != coreOpen {
		t.Error("a finding about f was restated for the image of h")
	}
}

// Parallel integration never runs after a proof that there is nothing to find. After a certified answer it
// runs only on a small integrand, or on a function of one generator alone, where it may find a shorter form.
func TestParallelRischRunsOnlyForAnOpenQuestion(t *testing.T) {
	for _, c := range []struct {
		src      string
		answered bool
	}{
		{"x*exp(x)", true},
		{"exp(x)*exp(x^2)*(log(x)*(1+2*x)+1/x)", false}, // three generators
		{"exp(x)*(x+1)^12+12*exp(x)*(x+1)^11", false},   // too many terms
		{"cos(x)^5*(1+2*tan(x))", true},                 // more terms than that, but tan(x/2) alone
	} {
		parsed, errs := parser.Parse(c.src)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		for finding, runs := range map[coreFinding]bool{coreOpen: true, coreObstructed: false, coreAnswered: c.answered} {
			fb := NewFieldBuilder("x")
			rf, err := fb.Build(parsed)
			if err != nil {
				t.Fatal(err)
			}
			res, ok := tryParallelRischPipeline(parsed, "x", fb, rf, time.Time{}, finding)
			if (ok && res != nil) != runs {
				t.Errorf("%s, finding %v, %d generators: parallel integration answered %v", c.src, finding, len(fb.Field.Extensions), ok)
			}
		}
	}
}

// With heuristics off the answer is the core's own, in the symbols of the request.
func TestCoreAnswerWithoutHeuristicsNamesNoGenerator(t *testing.T) {
	for _, expr := range []string{"x*exp(x)", "1/(x*log(x))", "exp(x)/(exp(x)+1)", "1/(1+tan(x)^2)"} {
		outcome, err := IntegrateExpr(expr, "x", &IntegrateOptions{AllowSplit: true, Verify: true})
		if err != nil || outcome == nil || outcome.Semantics != IntegrationSemanticProvedElementary {
			t.Errorf("%s: %+v, %v", expr, outcome, err)
			continue
		}
		if containsExposedInternalVar(outcome.Formatted, "x") {
			t.Errorf("%s: the answer names a generator of the tower: %s", expr, outcome.Formatted)
		}
		if ver := VerifyByDifferentiation(expr, outcome.Formatted, "x"); !ver.Certifies() {
			t.Errorf("%s: the answer %s is not verified: %+v", expr, outcome.Formatted, ver)
		}
	}
}

// Once the core certifies an answer, the form printed is still the one in sin(x) and cos(x). On
// cos(c+d*x)^3*(a+i*a*tan(c+d*x)) the core's quotient of polynomials in tan((c+d*x)/2) was printed, and the
// check of the printed text then left it pending.
func TestTrigonometricAnswerKeepsItsShortForm(t *testing.T) {
	for _, integrand := range []string{
		"cos(x)^3*(1+i*tan(x))",
		"cos(c+d*x)^3*(a+i*a*tan(c+d*x))",
		"cos(x)^5*(a+i*a*tan(x))",
		"cos(2*x)^3*(a+b*tan(2*x))",
	} {
		outcome, err := IntegrateExpr(integrand, "x", nil)
		if err != nil || outcome == nil || outcome.Semantics != IntegrationSemanticProvedElementary {
			t.Errorf("%s: %+v, %v", integrand, outcome, err)
			continue
		}
		if !strings.Contains(outcome.Formatted, "cos(") || strings.Contains(outcome.Formatted, "tan(") || strings.Contains(outcome.Formatted, "/(1 + cos(") {
			t.Errorf("%s: printed as %s", integrand, outcome.Formatted)
		}
	}
}
