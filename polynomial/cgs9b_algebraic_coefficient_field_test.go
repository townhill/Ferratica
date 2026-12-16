package polynomial

import (
	"errors"
	"fmt"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// Ferratica-cgs9b: (a+b/x^2)^p*(c+d/x^2)^q/(e*x)^(1/2) with symbolic p, q ran for seven
// hours because the §6.6 coefficient recursion solved its equation over the base variable with
// the radical sqrt(e*x) as a coefficient symbol. See rde_algebraic_coefficient_guard.go,
// integrate_linear_radical_reparametrization.go and integrate_binomial_hypergeometric.go.

var cgs9bParams = []string{"a", "b", "c", "d", "e", "p", "q"}

// cgs9bAppellRadicalRows are RUBI 1.1.3.4 rows 995-1000: the (e*x)^(k/2) rows of the family.
// Every one of them has s = (m+1)/n outside {0,-1,-2,...}, so Lemma A applies and the
// antiderivative is the same Appell F1 form RUBI prints.
var cgs9bAppellRadicalRows = []string{
	"(a+b/x^2)^p*(c+d/x^2)^q*(e*x)^(5/2)", // 995, s = -7/4
	"(a+b/x^2)^p*(c+d/x^2)^q*(e*x)^(3/2)", // 996, s = -5/4
	"(a+b/x^2)^p*(c+d/x^2)^q*(e*x)^(1/2)", // 997, s = -3/4
	"(a+b/x^2)^p*(c+d/x^2)^q/(e*x)^(1/2)", // 998, s = -1/4: the seven-hour row
	"(a+b/x^2)^p*(c+d/x^2)^q/(e*x)^(3/2)", // 999, s = 1/4
	"(a+b/x^2)^p*(c+d/x^2)^q/(e*x)^(5/2)", // 1000, s = 3/4
}

// cgs9bReparametrizationCases are mixed towers whose only algebraic generator is a radical of a
// linear radicand. elementary marks the ones with an elementary antiderivative; the others are
// erf/erfi-type and must come back as a non-elementary verdict or a certified special-function
// answer, never as an unverified elementary claim.
var cgs9bReparametrizationCases = []struct {
	expr       string
	params     []string
	elementary bool
}{
	{"exp(sqrt(x))", nil, true},
	{"sin(sqrt(x))", nil, true},
	{"cos(sqrt(x))/sqrt(x)", nil, true},
	{"exp(-sqrt(x))*x", nil, true},
	{"log(sqrt(x)+1)", nil, true},
	{"exp(sqrt(2*x+1))/sqrt(2*x+1)", nil, true},
	{"log(x)/sqrt(1-x)", nil, true},
	{"log(x)*sqrt(x)", nil, true},
	{"exp(x)/sqrt(x)", nil, false},
	{"sqrt(x)*exp(-x)", nil, false},
	{"exp(x)*sqrt(x+1)", nil, false},
}

func init() {
	for _, expr := range cgs9bAppellRadicalRows {
		expr := expr
		BLRegisterSubprocCase(blPolySubprocKey("cgs9b-appell-radical-row", expr), func(t *testing.T) {
			res, err := IntegrateStringWithParams(expr, "x", cgs9bParams)
			if err != nil {
				t.Fatalf("%s: %v", expr, err)
			}
			if !strings.Contains(res, "AppellF1(") {
				t.Fatalf("%s: expected the Appell F1 antiderivative, got %q", expr, res)
			}
			ver := verifyHypergeometricAnswerByComplexAD(expr, res, "x")
			if ver == nil || !ver.Valid || ver.IsSkipped() {
				t.Fatalf("%s: answer %q not certified by complex AD: %+v", expr, res, ver)
			}
		})
	}
	for _, tc := range cgs9bReparametrizationCases {
		tc := tc
		BLRegisterSubprocCase(blPolySubprocKey("cgs9b-linear-radical-reparametrization", tc.expr), func(t *testing.T) {
			res, err := IntegrateStringWithParams(tc.expr, "x", tc.params)
			if err != nil {
				t.Fatalf("%s: %v", tc.expr, err)
			}
			res = strings.TrimSpace(res)
			if res == "" {
				t.Fatalf("%s: empty result", tc.expr)
			}
			if containsExposedInternalVar(res, "x") {
				t.Fatalf("%s: result exposes an internal variable: %q", tc.expr, res)
			}
			if !tc.elementary {
				if isNonElementaryOutputString(res) || containsNamedSpecialFunction(res) {
					return
				}
				t.Fatalf("%s: expected a non-elementary verdict or a special-function answer, got elementary claim %q", tc.expr, res)
			}
			if isNonElementaryOutputString(res) {
				t.Fatalf("%s: elementary integrand reported non-elementary", tc.expr)
			}
			if ver := VerifyByDifferentiation(tc.expr, res, "x"); ver != nil && ver.Valid && !ver.IsSkipped() {
				return
			}
			if !verifyAntiderivativeNumeric(tc.expr, res, "x", tc.params) {
				t.Fatalf("%s: answer %q failed both exact and numeric differentiation checks", tc.expr, res)
			}
		})
	}
}

// TestCgs9bAppellRadicalRowsTerminateAndMatch bounds the rows that hung (998 ran for seven hours
// on main) and checks that each now yields the certified Appell F1 antiderivative.
func TestCgs9bAppellRadicalRowsTerminateAndMatch(t *testing.T) {
	for _, expr := range cgs9bAppellRadicalRows {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("cgs9b-appell-radical-row", expr), parallelLoadTimeout(180*time.Second))
		})
	}
}

// TestCgs9bLinearRadicalReparametrizationSweep runs the mixed sqrt(linear) family through the
// public entry point under a hang bound.
func TestCgs9bLinearRadicalReparametrizationSweep(t *testing.T) {
	for _, tc := range cgs9bReparametrizationCases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("cgs9b-linear-radical-reparametrization", tc.expr), parallelLoadTimeout(150*time.Second))
		})
	}
}

// TestCgs9bRDEGuardAlgebraicCoefficientField exercises the guard directly: y = sqrt(x), and the
// coefficient equation Dz + z = 1/y.
func TestCgs9bRDEGuardAlgebraicCoefficientField(t *testing.T) {
	parsed, errs := parser.Parse("1/sqrt(x)")
	if len(errs) > 0 {
		t.Fatalf("parse: %v", errs)
	}
	fb := NewFieldBuilder("x")
	c, err := fb.Build(parsed)
	if err != nil {
		t.Fatalf("build: %v", err)
	}
	field := fb.Field
	D := field.DerivOp
	var yVar string
	for _, ext := range field.Extensions {
		if ext.Type == ExtensionAlgebraic {
			yVar = ext.Var
		}
	}
	if yVar == "" || !isAlgebraicFunctionGenerator(yVar, D, field) || !isAlgebraicFunctionGenerator(yVar, D, nil) {
		t.Fatalf("expected %q to be recognized as an algebraic function generator (field %s)", yVar, field)
	}
	if isAlgebraicFunctionGenerator("x", D, field) {
		t.Fatalf("the base variable is not an algebraic generator")
	}
	one := NewRationalOne()
	if gen := algebraicFunctionGeneratorMentioned(one, c, D, field); gen != yVar {
		t.Fatalf("algebraicFunctionGeneratorMentioned = %q, want %q", gen, yVar)
	}
	// Legacy callers pass no field: the old code solved over x with y as a constant symbol.
	if _, _, err := RischDEInKRecursiveWithField(one, c, D, nil, 0); !errors.Is(err, errRischDEAlgebraicCoefficientField) {
		t.Fatalf("nil field: expected the algebraic-coefficient-field sentinel, got %v", err)
	}
	// b = 0 is in-field integration of 1/y in K(x,y): Trager's problem, not Chapter 2's.
	if _, _, err := RischDEInKRecursiveWithField(rationalZero, c, D, field, 0); !errors.Is(err, errRischDEAlgebraicCoefficientField) {
		t.Fatalf("b = 0: expected the algebraic-coefficient-field sentinel, got %v", err)
	}
	// With the tower the equation reaches the y = u + v*theta decomposition; whatever it decides,
	// it is not the sentinel.
	if _, _, err := RischDEInKRecursiveWithField(one, c, D, field, 0); errors.Is(err, errRischDEAlgebraicCoefficientField) {
		t.Fatalf("with the field the algebraic branch must run, got the sentinel: %v", err)
	}
	// The descent keeps a used algebraic top generator and drops an unused transcendental one.
	sub, v := descendRDECoefficientField(one, c, field)
	if sub == nil || v != yVar {
		t.Fatalf("descendRDECoefficientField = (%v, %q), want top %q", sub, v, yVar)
	}
}

// TestCgs9bRDEGuardDoesNotTripOnMonomialTowers: a purely transcendental tower has no algebraic
// function generator, so the guard never fires there.
func TestCgs9bRDEGuardDoesNotTripOnMonomialTowers(t *testing.T) {
	parsed, errs := parser.Parse("exp(x)*log(x)")
	if len(errs) > 0 {
		t.Fatalf("parse: %v", errs)
	}
	fb := NewFieldBuilder("x")
	c, err := fb.Build(parsed)
	if err != nil {
		t.Fatalf("build: %v", err)
	}
	if gen := algebraicFunctionGeneratorMentioned(NewRationalOne(), c, fb.Field.DerivOp, fb.Field); gen != "" {
		t.Fatalf("unexpected algebraic generator %q in %s", gen, fb.Field)
	}
	for _, ext := range fb.Field.Extensions {
		if isAlgebraicFunctionGenerator(ext.Var, fb.Field.DerivOp, nil) {
			t.Fatalf("monomial %s misclassified as algebraic", ext.Var)
		}
	}
}

// TestCgs9bAppellMatcherSymbolicExponentsNegativeN checks the matcher extension: symbolic
// exponents, n = -2, and the scaled power (e*x)^(-1/2).
func TestCgs9bAppellMatcherSymbolicExponentsNegativeN(t *testing.T) {
	parsed, errs := parser.Parse("(a+b/x^2)^p*(c+d/x^2)^q/(e*x)^(1/2)")
	if len(errs) > 0 {
		t.Fatalf("parse: %v", errs)
	}
	in, ok := matchBinomialProductIntegrand(parsed, "x")
	if !ok {
		t.Fatalf("matcher declined")
	}
	if in.n != -2 {
		t.Fatalf("n = %d, want -2", in.n)
	}
	if in.m.RatString() != "-1/2" {
		t.Fatalf("m = %s, want -1/2", in.m.RatString())
	}
	if len(in.scaled) != 1 || in.scaled[0].r.RatString() != "-1/2" {
		t.Fatalf("scaled powers = %+v, want one with r = -1/2", in.scaled)
	}
	if len(in.bases) != 2 || in.bases[0].pSym == nil || in.bases[1].pSym == nil {
		t.Fatalf("expected two bases with symbolic exponents, got %+v", in.bases)
	}
	if got := formatExpr(in.bases[0].pSym) + "," + formatExpr(in.bases[1].pSym); got != "p,q" {
		t.Fatalf("symbolic exponents = %s, want p,q", got)
	}
	s, ok := binomialS(in)
	if !ok || s.RatString() != "-1/4" {
		t.Fatalf("s = %v (%v), want -1/4", s, ok)
	}
	answer, ver, ok := appellF1BinomialProductCandidate(parsed, "x")
	if !ok {
		t.Fatalf("candidate declined: %+v", ver)
	}
	if !strings.Contains(answer, "AppellF1(-1/4, -p, -q, 3/4,") {
		t.Fatalf("unexpected F1 parameters in %q", answer)
	}
	if ver == nil || !ver.Valid || ver.IsSkipped() {
		t.Fatalf("candidate not certified: %+v", ver)
	}
}

// TestCgs9bAppellFamilyVariations covers the family around the reported row: rational exponents
// with negative n, symbolic exponents with positive n, a scaled power with a rational
// coefficient, and the Lemma A exclusions s = 0 and s = -1.
func TestCgs9bAppellFamilyVariations(t *testing.T) {
	cases := []struct {
		expr   string
		wantOK bool
		wantS  string
	}{
		{"(a+b/x^3)^(1/3)*(c+d/x^3)^(1/2)/x^2", true, "1/3"},
		{"(a+b*x^2)^p*(c+d*x^2)^q*x", true, "1"},
		{"(a+b*x^3)^p*(c+d*x^3)^q/x^2", true, "-1/3"},
		{"(a+b/x^2)^p*(c+d/x^2)^q*(2*x)^(1/2)", true, "-3/4"},
		{"(a+b/x^2)^p*(c+d/x^2)^q/x", false, ""},        // s = 0
		{"(a+b/x^2)^p*(c+d/x^2)^q*x", false, ""},        // s = -1
		{"(a+b/x^2)^p*(c+d/x^2)^(1/2)*x^3", true, "-2"}, // s = -2 ... excluded below
	}
	for _, tc := range cases {
		parsed, errs := parser.Parse(tc.expr)
		if len(errs) > 0 {
			t.Fatalf("%s: parse %v", tc.expr, errs)
		}
		in, ok := matchBinomialProductIntegrand(parsed, "x")
		if !ok {
			t.Fatalf("%s: matcher declined", tc.expr)
		}
		s, sOK := binomialS(in)
		if tc.wantS == "-2" {
			// s = -2 is a nonpositive integer: Lemma A does not apply and binomialS must decline.
			if sOK {
				t.Fatalf("%s: s = %v should have been declined", tc.expr, s)
			}
			continue
		}
		if sOK != tc.wantOK {
			t.Fatalf("%s: binomialS ok = %v, want %v (s = %v)", tc.expr, sOK, tc.wantOK, s)
		}
		if !tc.wantOK {
			if _, _, ok := appellF1BinomialProductCandidate(parsed, "x"); ok {
				t.Fatalf("%s: candidate must decline when s is a nonpositive integer", tc.expr)
			}
			continue
		}
		if s.RatString() != tc.wantS {
			t.Fatalf("%s: s = %s, want %s", tc.expr, s.RatString(), tc.wantS)
		}
		answer, ver, ok := appellF1BinomialProductCandidate(parsed, "x")
		if !ok {
			t.Fatalf("%s: candidate declined: %+v", tc.expr, ver)
		}
		if !strings.Contains(answer, fmt.Sprintf("AppellF1(%s,", tc.wantS)) {
			t.Fatalf("%s: unexpected F1 parameters in %q", tc.expr, answer)
		}
		if ver == nil || !ver.Valid || ver.IsSkipped() {
			t.Fatalf("%s: candidate not certified: %+v", tc.expr, ver)
		}
	}
}

// TestCgs9bLinearRadicalReparametrizationRoute exercises the route directly: its gate, its
// pushed-forward answer, and the transported verdict.
func TestCgs9bLinearRadicalReparametrizationRoute(t *testing.T) {
	opts := func(params []string) *IntegrateOptions {
		return &IntegrateOptions{Params: params, AllowSplit: true, AllowHeuristics: true, Verify: true, DisplayMode: AlgebraicLogDisplayExplicit}
	}
	// Declines: purely algebraic, two radicands, nonlinear radicand, no radical.
	for _, expr := range []string{"sqrt(x)/(1+x)", "sqrt(x)*exp(sqrt(x+1))", "exp(x)/sqrt(x^2+1)", "exp(x)*x"} {
		if out, ok := integrateByLinearRadicalReparametrization(expr, "x", opts(nil)); ok {
			t.Fatalf("%s: route must decline, got %+v", expr, out)
		}
	}
	for _, expr := range []string{"exp(sqrt(x))", "sin(sqrt(x))", "exp(sqrt(2*x+1))/sqrt(2*x+1)", "log(x)/sqrt(1-x)"} {
		out, ok := integrateByLinearRadicalReparametrization(expr, "x", opts(nil))
		if !ok || out == nil {
			t.Fatalf("%s: route declined", expr)
		}
		if out.Certificate == nil || out.Certificate.Method != "genus-zero-linear-radical-reparametrization" {
			t.Fatalf("%s: unexpected certificate %+v", expr, out.Certificate)
		}
		if out.Status != IntegrationStatusSuccess || isNonElementaryOutputString(out.Formatted) {
			t.Fatalf("%s: expected an elementary answer, got status %q %q", expr, out.Status, out.Formatted)
		}
		if containsExposedInternalVar(out.Formatted, "x") {
			t.Fatalf("%s: exposed internal variable in %q", expr, out.Formatted)
		}
		if ver := VerifyByDifferentiation(expr, out.Formatted, "x"); ver == nil || !ver.Valid || ver.IsSkipped() {
			if !verifyAntiderivativeNumeric(expr, out.Formatted, "x", nil) {
				t.Fatalf("%s: answer %q does not differentiate back", expr, out.Formatted)
			}
		}
	}
	// The reported row: the image is non-elementary for generic p, q, so the route declines and
	// leaves the x-form to the (now sound) exact core and the Appell F1 fallback, which is where
	// the certified F1 answer of TestCgs9bAppellRadicalRowsTerminateAndMatch comes from.
	if out, ok := integrateByLinearRadicalReparametrization("(a+b/x^2)^p*(c+d/x^2)^q/(e*x)^(1/2)", "x", opts(cgs9bParams)); ok {
		t.Fatalf("route must decline a non-elementary image, got %+v", out)
	}
}
