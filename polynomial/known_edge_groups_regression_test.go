package polynomial

import (
	"fmt"
	"strings"
	"testing"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

func TestKnownEdgeGroups_FBO3CandidateCoverage(t *testing.T) {
	tests := []struct {
		expr string
		want string
	}{
		{"(2*x+sin(2*x))/(cos(x)+x*sin(x))^2", "tan"},
		{"cos(3/2*x)/(3^(3*x))^(1/4)", "cos"},
		{"x*tanh(x)^2", "tanh"},
		{"x*coth(x)^2", "coth"},
		{"(x+cosh(x)+sinh(x))/(1+cosh(x))", "tanh"},
		{"log(x)^2/x^(5/2)", "log"},
	}
	for _, tc := range tests {
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString: %v", err)
			}
			if IsNoElementaryAnswerOutput(got) || !strings.Contains(got, tc.want) {
				t.Fatalf("IntegrateString(%q) = %s", tc.expr, got)
			}
			ver := VerifyByDifferentiation(tc.expr, got, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("candidate failed verification: %#v\n%s", ver, got)
			}
		})
	}
}

func TestKnownEdgeGroups_FBO3InternalRoutes(t *testing.T) {
	tests := []string{
		"(2*x+sin(2*x))/(cos(x)+x*sin(x))^2",
	}
	for _, raw := range tests {
		t.Run(raw, func(t *testing.T) {
			expr, errs := parser.Parse(raw)
			if len(errs) != 0 || expr == nil {
				t.Fatalf("parse: %v", errs)
			}
			if _, ok := tryParallelRischFromASTCandidates(expr, "x"); !ok {
				candidates := GenerateCandidatesForParallelRisch(expr, "x")
				keys := make([]string, 0, len(candidates))
				for _, candidate := range candidates {
					keys = append(keys, ast.Format(candidate.Expr))
				}
				t.Fatalf("parallel candidate solve declined %q\ncandidates=%s", raw, strings.Join(keys, " | "))
			}
		})
	}

	raw := "cos(3/2*x)/(3^(3*x))^(1/4)"
	expr, errs := parser.Parse(raw)
	if len(errs) != 0 || expr == nil {
		t.Fatalf("parse: %v", errs)
	}
	if got, ok := tryIntegrateExpPolyTrig(expr, "x"); !ok {
		rewritten, changed := rewritePositiveConstantNestedPowerCarriers(expr, "x")
		reciprocal, reciprocalChanged := rewriteReciprocalExpCarriers(rewritten)
		part, partOK := integrateExpPolyTrigProduct(reciprocal, "x")
		partText := "<nil>"
		if part != nil {
			partText = ast.Format(part)
		}
		t.Fatalf("hyperexponential route declined %q\npositive=%v: %s\nreciprocal=%v: %s\nproduct=%v: %s", raw, changed, ast.Format(rewritten), reciprocalChanged, ast.Format(reciprocal), partOK, partText)
	} else if ver := VerifyByDifferentiation(raw, got, "x"); ver == nil || !ver.Valid {
		t.Fatalf("hyperexponential candidate failed: %s (%#v)", got, ver)
	}
}

func TestKnownEdgeGroups_FBO3FamilyVariations(t *testing.T) {
	tests := []struct {
		expr     string
		variable string
	}{
		{"(2*t+sin(2*t))/(cos(t)+t*sin(t))^2", "t"},
		{"cos(5/2*x)/(7^(4*x))^(1/3)", "x"},
		{"(2+3*x)*tanh(2*x+1)^2", "x"},
		{"(2+3*x)*coth(2*x+1)^2", "x"},
		{"((2+3*x)+cosh(2*x+1)+sinh(2*x+1))/(1+cosh(2*x+1))", "x"},
		{"log(x)^3/x^(7/3)", "x"},
	}
	for _, tc := range tests {
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateString(tc.expr, tc.variable)
			if err != nil || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q): got=%s err=%v", tc.expr, got, err)
			}
			ver := VerifyByDifferentiation(tc.expr, got, tc.variable)
			if ver == nil || !ver.Valid {
				t.Fatalf("candidate failed verification: %#v\n%s", ver, got)
			}
		})
	}
}

// TestKnownEdgeGroups_LogPowerFractionalPowerNoStraySymbol3se7n is the family for
// log(x)^3/x^(7/3) (Ferratica-3se7n, found by the 23vv final-answer veto).
//
// The lcm-radical-basevar route substitutes x = u^n, builds log(u^n) as the primitive generator t1 and
// printed the u-space primitive with the bare generator: ((-96)*t1^3 - ...)/(128*x*cbrt(x)). The answer
// is the right polynomial in log(x), but t1 is a symbol the user never wrote, so the refuter (binding
// t1 = 2.3 like any free parameter) refuted it and the veto withheld it. The route now renders every tower
// generator through FieldBuilder.FormatWithSubstitution (restoreTowerGeneratorsInResult) and declines if a
// generator name survives. The family: log(x)^k / x^(p/q) for k = 1..3 and several exponents, with
// both q = 3 (the reported case), q = 6 and exponents on either side of 1. Every answer must be a
// primitive with no stray symbol that survives the independent refuter, complex AD at the
// radical-transport samples, and differentiation.
func TestKnownEdgeGroups_LogPowerFractionalPowerNoStraySymbol3se7n(t *testing.T) {
	exps := []string{"7/3", "4/3", "1/3", "2/3", "5/3", "10/3", "5/6", "7/6", "1/6", "5/4", "3/2"}
	for _, e := range exps {
		for k := 1; k <= 3; k++ {
			expr := fmt.Sprintf("log(x)^%d/x^(%s)", k, e)
			t.Run(expr, func(t *testing.T) {
				got, err := IntegrateString(expr, "x")
				if err != nil || IsNoElementaryAnswerOutput(got) || strings.TrimSpace(got) == "" {
					t.Fatalf("%s: got=%q err=%v", expr, got, err)
				}
				if containsExposedInternalVar(got, "x") {
					t.Fatalf("%s: stray internal symbol in %q", expr, got)
				}
				if refuted, d := preExactIndependentRefutation(expr, got, "x", nil); refuted {
					t.Fatalf("%s: shipped a refuted answer %q: %s", expr, got, d)
				}
				if good, why := pin23vvAnswerChecks(expr, got, "x"); !good {
					t.Fatalf("%s: complex AD rejects %q: %s", expr, got, why)
				}
				if ver := VerifyByDifferentiation(expr, got, "x"); ver == nil || !ver.Valid {
					t.Fatalf("%s: differentiation check failed for %q: %#v", expr, got, ver)
				}
			})
		}
	}
}

// restoreTowerGeneratorsInResult maps a generator back to what it denotes and refuses to return an
// answer in which a generator name survives.
func TestRestoreTowerGeneratorsInResult3se7n(t *testing.T) {
	parsed, errs := parser.Parse("3*u^2*log(u^3)^2/u^4")
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse: %v", errs)
	}
	b := NewFieldBuilder("u")
	if _, _, err := b.BuildFraction(parsed); err != nil {
		t.Fatalf("build: %v", err)
	}
	got, ok := restoreTowerGeneratorsInResult("(t1^2 + 1)/u", b)
	if !ok || strings.Contains(got, "t1") || !strings.Contains(got, "log(u^3)") {
		t.Errorf("t1 must render as log(u^3): ok=%v %q", ok, got)
	}
	// A generator the builder has no meaning for is not silently shipped.
	b.Field.Extensions = append(b.Field.Extensions, &Extension{Var: "t9", Type: ExtensionLog})
	if got, ok := restoreTowerGeneratorsInResult("t9 + 1", b); ok {
		t.Errorf("a generator without a recorded meaning must make the caller decline, got %q", got)
	}
	// Names that merely contain a generator's name are untouched (token-safe).
	if got, ok := restoreTowerGeneratorsInResult("at1 + t10b", b); !ok || got != "at1 + t10b" {
		t.Errorf("token safety: ok=%v %q", ok, got)
	}
}

func TestKnownEdgeGroups_44YWInverseTrigPowerIBP(t *testing.T) {
	tests := []string{
		"arccos(x)^2/x^5",
		"x^2*arcsin(x)^2",
		"x^3*acsc(x)^2",
		"asec(x)^4/x^5",
		"x*arccos(x)^2*sqrt(1-x^2)",
		"x^2*arcsin(x)^3/sqrt(1-x^2)",
		"(-1+x^2)^(5/2)*acsc(x)/x^3",
		"asec(x)*sqrt(-1+x^2)/x^4",
		"asec(x)/(-1+x^2)^(5/2)",
		"x^2*asec(x)/(-1+x^2)^(5/2)",
		"x^3*asec(x)/(-1+x^2)^(5/2)",
		"asec(x)/(x^2*sqrt(-1+x^2))",
		"acsc(x)/(x^2*(-1+x^2)^(5/2))",
		"acsc(x)^4/(x^2*sqrt(-1+x^2))",
		"(-1+x^2)^(3/2)*asec(x)^2/x^5",
		"asec(x)^3*sqrt(-1+x^2)/x^4",
		"arcsin(sqrt(1-x^2))/sqrt(1-x^2)",
		"(-1+x)^(5/2)*acsc(x)",
	}
	for _, expr := range tests {
		t.Run(expr, func(t *testing.T) {
			got, err := IntegrateString(expr, "x")
			if err != nil || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q): got=%s err=%v", expr, got, err)
			}
			ver := VerifyByDifferentiation(expr, got, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("candidate failed verification: %#v\n%s", ver, got)
			}
		})
	}
}

func TestKnownEdgeGroups_44YWInverseTrigPowerIBPFamilyVariations(t *testing.T) {
	tests := []string{
		"arcsin(x)^2/x^3",
		"x*arccos(x)^3",
		"arcsec(x)^2/x^3",
		"arccsc(x)^3/(x^2*sqrt(x^2-1))",
	}
	for _, expr := range tests {
		t.Run(expr, func(t *testing.T) {
			got, err := IntegrateString(expr, "x")
			if err != nil || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q): got=%s err=%v", expr, got, err)
			}
			ver := VerifyByDifferentiation(expr, got, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("candidate failed verification: %#v\n%s", ver, got)
			}
		})
	}
}

func TestKnownEdgeGroups_NUN0NestedRadicalPullback(t *testing.T) {
	tests := []string{
		"1/((1+x^4)*sqrt(-x^2+sqrt(1+x^4)))",
		"4/((4+x^4)*sqrt(-x^2+sqrt(4+x^4)))",
		"4/((4+x^4)*sqrt(x^2+sqrt(4+x^4)))",
		"3/((1+x^4)*sqrt(-x^2+sqrt(1+x^4)))",
	}
	for _, expr := range tests {
		t.Run(expr, func(t *testing.T) {
			parsed, errs := parser.Parse(expr)
			if len(errs) != 0 || parsed == nil {
				t.Fatalf("parse: %v", errs)
			}
			candidate, ok := tryIntegrateNestedRadicalInversePullback(parsed, "x")
			if !ok {
				t.Fatalf("exact nested-radical pullback declined %q", expr)
			}
			ver := VerifyByDifferentiation(expr, candidate, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("pullback candidate failed verification: %#v\n%s", ver, candidate)
			}

			got, err := IntegrateString(expr, "x")
			if err != nil || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q): got=%s err=%v", expr, got, err)
			}
			ver = VerifyByDifferentiation(expr, got, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("public candidate failed verification: %#v\n%s", ver, got)
			}
		})
	}
}

func TestKnownEdgeGroups_OQKGFormalNegativeDefiniteTrigCarrier(t *testing.T) {
	tests := []string{
		"(4-5*sec(x)^2)^(3/2)",
		"1/(4-5*sec(x)^2)^(3/2)",
		"(3-7*sec(x)^2)^(3/2)",
		"1/(4-5*sec(2*x)^2)^(3/2)",
	}
	for _, expr := range tests {
		t.Run(expr, func(t *testing.T) {
			parsed, errs := parser.Parse(expr)
			if len(errs) != 0 || parsed == nil {
				t.Fatalf("parse: %v", errs)
			}
			if !hasFormalNegativeDefiniteTrigCarrier(parsed, "x") {
				t.Fatalf("exact negative-definite carrier classifier declined %q", expr)
			}
			exactProof := false
			candidate, ok := tryIntegrateTrigOddCofactorSubstitutionWithProof(parsed, "x", &exactProof)
			if !ok || !exactProof || strings.TrimSpace(candidate) == "" {
				t.Fatalf("certified carrier integration declined %q: ok=%v proof=%v result=%q", expr, ok, exactProof, candidate)
			}

			start := time.Now()
			got, err := IntegrateString(expr, "x")
			if err != nil || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q): got=%s err=%v", expr, got, err)
			}
			if elapsed := time.Since(start); elapsed > parallelLoadTimeout(10*time.Second) {
				t.Fatalf("pre-core carrier route took %v for %q", elapsed, expr)
			}
		})
	}
}
