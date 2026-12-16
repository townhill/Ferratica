package polynomial

import (
	"regexp"
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-egohk. The linear-radical rationalization parsed rf.String(), which spells
// the builder's symbolic constants by their internal names (the user symbol e is the constant
// c1, likewise pi), while its substitution strings spelled them e and pi. The u-image then carried
// both c1 and e as independent parameters whenever the constant occurred outside the radical:
// RUBI 1.2.1.2 row 1/((d+e*x)^(7/2)*(b*x+c*x^2)^2) ran for more than ten minutes at 1 GB/s in
// the nested core, and 1/((d+e*x)^(3/2)*x) shipped c1 as a free symbol. With the spelling
// restored, the nested builder read e^k as exp(k) and sent the rational image through the
// exponential routes (a false Ei candidate, then a residue polynomial over Q(b,c,d,exp(2))
// printed as a degree-8 root sum after 81 s); the constants are now aliased to fresh parameters
// for the nested call.
var linearRadicalConstantNameCases = []struct {
	input  string
	params map[string]float64
	public bool // the public pipeline answers through linear-radical-rationalization
}{
	{"1/((d+e*x)^(3/2)*x)", map[string]float64{"d": 2, "e": 3}, true},
	{"1/((d+e*x)^(5/2)*x)", map[string]float64{"d": -3, "e": 2}, true},
	{"(d+e*x)^(3/2)/x", map[string]float64{"d": 2, "e": -3}, false},
	{"1/((d+e*x)^(5/2)*(b*x+c*x^2))", map[string]float64{"b": 3, "c": -2, "d": 5, "e": 7}, true},
	// The reported RUBI 1.2.1.2 row and its 1.2.1.3 sibling.
	{"1/((d+e*x)^(7/2)*(b*x+c*x^2)^2)", map[string]float64{"b": 3, "c": -2, "d": 5, "e": 7}, true},
	{"(p+q*x)/((d+e*x)^(7/2)*(b*x+c*x^2)^2)", map[string]float64{"p": 2, "q": -3, "b": 3, "c": -2, "d": 5, "e": 7}, true},
	// pi is registered the same way.
	{"1/((pi+x)^(3/2)*x)", map[string]float64{}, true},
	{"x/(pi+x)^(5/2)", map[string]float64{}, false},
}

// builderInternalConstantName matches the builder's constant registrations (c1, cexpb2, ...)
// and the nested-call aliases, none of which may reach a route answer.
var builderInternalConstantName = regexp.MustCompile(`(^|[^A-Za-z_0-9])(c|cexpb)[0-9]+([^A-Za-z_0-9]|$)|__const_`)

func TestLinearRadicalRationalizationRestoresConstantNames(t *testing.T) {
	for _, tc := range linearRadicalConstantNameCases {
		t.Run(tc.input, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.input)
			if len(errs) != 0 {
				t.Fatal(errs)
			}
			direct, ok := tryIntegrateRationalOfSqrtLinearSymbolic(parsed, "x")
			if !ok {
				t.Fatal("linear-radical rationalization declined")
			}
			if builderInternalConstantName.MatchString(direct) || strings.Contains(direct, "exp(") {
				t.Fatalf("route answer leaks an internal constant name or an exp rewrite of one: %s", direct)
			}
			assertRadicalPullbackDerivative(t, tc.input, direct, tc.params)
			if !tc.public {
				return
			}
			outcome, err := IntegrateExpr(tc.input, "x", nil)
			if err != nil || outcome == nil || outcome.Status != IntegrationStatusSuccess {
				t.Fatalf("public pipeline: %+v, %v", outcome, err)
			}
			if outcome.Certificate == nil || outcome.Certificate.Method != "linear-radical-rationalization" {
				t.Fatalf("expected linear-radical-rationalization, got %+v", outcome.Certificate)
			}
			if builderInternalConstantName.MatchString(outcome.Formatted) {
				t.Fatalf("public answer leaks an internal constant name: %s", outcome.Formatted)
			}
			assertRadicalPullbackDerivative(t, tc.input, outcome.Formatted, tc.params)
		})
	}
}

// The nested-asinh rationalization shares the helper and spelled its radicand constant from
// quadraticCoeffStrings, i.e. with the internal name.
func TestNestedAsinhRadicalRationalizationRestoresConstantNames(t *testing.T) {
	for _, input := range []string{"1/sqrt(x+sqrt(x^2+e))", "sqrt(x+sqrt(x^2+pi))"} {
		t.Run(input, func(t *testing.T) {
			parsed, errs := parser.Parse(input)
			if len(errs) != 0 {
				t.Fatal(errs)
			}
			direct, ok := tryIntegrateNestedAsinhRadicalSymbolic(parsed, "x")
			if !ok {
				t.Skip("nested-asinh rationalization declined this shape")
			}
			if builderInternalConstantName.MatchString(direct) || strings.Contains(direct, "exp(") {
				t.Fatalf("route answer leaks an internal constant name: %s", direct)
			}
			assertRadicalPullbackDerivative(t, input, direct, map[string]float64{"e": 2})
		})
	}
}

// exp of a variable-free argument is a constant factor, not a hyperexponential carrier, so the
// direct Ei candidate generator must not fire on it (it used to spend minutes verifying false
// candidates for rational images spelled with e^k).
func TestEiPhase3IgnoresConstantExpArguments(t *testing.T) {
	for _, input := range []string{"1/((x^2-d)^5*e^3*(c*x^2+b*e-c*d)^2)", "exp(3)/(x+1)", "e^2/(x^2+1)"} {
		parsed, errs := parser.Parse(input)
		if len(errs) != 0 {
			t.Fatal(errs)
		}
		expArgs, _ := collectEiPhase3DirectIngredients(normalizeForVerification(parsed, "x"), "x")
		if len(expArgs) != 0 {
			t.Fatalf("%s: constant exp arguments collected as carriers: %v", input, expArgs)
		}
		if _, ok := tryIntegrateEiPhase3Direct(parsed, "x"); ok {
			t.Fatalf("%s: Ei route claimed a rational integrand", input)
		}
	}
	for _, input := range []string{"exp(x)/x", "e^(2*x)/(x+1)", "exp(3)*exp(x)/x"} {
		parsed, errs := parser.Parse(input)
		if len(errs) != 0 {
			t.Fatal(errs)
		}
		expArgs, bases := collectEiPhase3DirectIngredients(normalizeForVerification(parsed, "x"), "x")
		if len(expArgs) == 0 || len(bases) == 0 {
			t.Fatalf("%s: variable-dependent carrier lost: args=%v bases=%v", input, expArgs, bases)
		}
	}
}
