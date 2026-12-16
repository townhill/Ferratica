package polynomial

import (
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// Round 3, family J: the structural partial fractions, the Moebius chart, the imaginary-unit constant, the 256-bit
// polylogarithm recheck, and the polylogarithm tail of R*log(c*x^n) by parts. Every answer is certified against the
// ORIGINAL integrand by complex AD and accepted on the real axis.

func lpRoundThreeAnswer(t *testing.T, expr string, params []string) string {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", expr, errs)
	}
	answer, ok := integrateLogPolylogRun(parsed, "x", params)
	if !ok {
		t.Fatalf("%s: the route declined", expr)
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, "x")
	if !ver.Certifies() {
		t.Fatalf("%s: not certified: %s", expr, ver.Details)
	}
	if real, why := lpRealAxisAccept(expr, answer, "x"); !real {
		t.Fatalf("%s: real axis: %s", expr, why)
	}
	return answer
}

// A log power over a different linear pole, the poles of the by-parts remainder read structurally.
func TestLogPolylogStructuralPartialFractions(t *testing.T) {
	cases := []struct {
		expr   string
		params []string
	}{
		{"(a+b*log(c*(d+e*x)^n))^2/(f+g*x)^4", []string{"a", "b", "c", "d", "e", "f", "g", "n"}},
		{"(a+b*log(c*(d+e*x)^n))^3/(f+g*x)^3", []string{"a", "b", "c", "d", "e", "f", "g", "n"}},
		{"(A+B*log(e*((a+b*x)/(c+d*x))^n))^2/(f+g*x)^5", []string{"A", "B", "a", "b", "c", "d", "e", "f", "g", "n"}},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) { lpRoundThreeAnswer(t, tc.expr, tc.params) })
	}
}

// Two logs of different linear forms, with the imaginary unit as a constant (RUBI writes log(h*(i+j*x)^m)).
func TestLogPolylogImaginaryUnitConstant(t *testing.T) {
	params := []string{"a", "b", "c", "d", "e", "f", "g", "h", "j", "m", "n"}
	for _, expr := range []string{
		"(a+b*log(c*(d+e*x)^n))*(f+g*log(h*(i+j*x)^m))",
		"x*(a+b*log(c*(d+e*x)^n))*(f+g*log(h*(i+j*x)^m))",
		"(a+b*log(c*(d+e*x)^n))*(f+g*log(h*(i+j*x)^m))/x",
	} {
		t.Run(expr, func(t *testing.T) {
			answer := lpRoundThreeAnswer(t, expr, params)
			if !strings.Contains(answer, "polylog") {
				t.Errorf("expected a polylogarithm in %s", answer)
			}
		})
	}
}

// The Moebius chart t = (x-p)/(x-q): a pole that is a letter of a two-letter symbol only.
func TestLogPolylogMobiusChart(t *testing.T) {
	cases := []struct {
		expr   string
		params []string
	}{
		{"log((-b*c+a*d)/(d*(a+b*x)))*log(e*(c+d*x)/(a+b*x))/((a+b*x)*(c+d*x))", []string{"a", "b", "c", "d", "e"}},
		{"log(a/(a+b*x))*log(c*x/(a+b*x))^2/(x*(a+b*x))", []string{"a", "b", "c"}},
		{"log((b*c-a*d)/(b*(c+d*x)))*log(e*(a+b*x)/(c+d*x))^2/((c+d*x)*(a*g+b*g*x))", []string{"a", "b", "c", "d", "e", "g"}},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) { lpRoundThreeAnswer(t, tc.expr, tc.params) })
	}
}

// A tampered answer is refuted by the certificate.
func TestLogPolylogRoundThreeTamperRefuted(t *testing.T) {
	expr := "(a+b*log(c*(d+e*x)^n))*(f+g*log(h*(i+j*x)^m))/x"
	answer := lpRoundThreeAnswer(t, expr, []string{"a", "b", "c", "d", "e", "f", "g", "h", "j", "m", "n"})
	tampered := "(11/10)*(" + answer + ")"
	if verifyHypergeometricAnswerByComplexAD(expr, tampered, "x").Certifies() {
		t.Fatal("a tampered answer was certified")
	}
}

// Outside the class: a quadratic pole is not a product of linear factors, so the structural read declines.
func TestLogPolylogStructuralDeclinesQuadratic(t *testing.T) {
	eng := &lpEngine{variable: "x", params: []string{"a"}, memo: map[string]ast.Expr{}, failed: map[string]bool{}}
	eng.s = &sfbpEngine{variable: "x", params: []string{"a"}, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	parsed, _ := parser.Parse("1/(x^2+a)")
	if _, ok := eng.decomposeStructural(parsed); ok {
		t.Fatal("a quadratic denominator was read as linear factors")
	}
	// A term of total degree zero needs a polynomial part: declined as well.
	parsed, _ = parser.Parse("(x+1)/(x+2)")
	if _, ok := eng.decomposeStructural(parsed); ok {
		t.Fatal("a term of degree zero was read")
	}
}

// 1/((x-1)^2 (x-2)) = -1/(x-1)^2 - 1/(x-1) + 1/(x-2): the Laurent coefficients.
func TestLogPolylogStructuralLaurentCoefficients(t *testing.T) {
	eng := &lpEngine{variable: "x", params: nil, memo: map[string]ast.Expr{}, failed: map[string]bool{}}
	eng.s = &sfbpEngine{variable: "x", inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	parsed, _ := parser.Parse("1/((x-1)^2*(x-2))")
	dec, ok := eng.decomposeStructural(parsed)
	if !ok || len(dec.poles) != 2 {
		t.Fatalf("decomposition: %v %v", ok, dec)
	}
	want := map[string]map[int]string{"1": {2: "-1", 1: "-1"}, "2": {1: "1"}}
	for _, p := range dec.poles {
		beta := strings.TrimSpace(formatExpr(p.beta))
		for j, c := range p.coefs {
			got := strings.TrimSpace(formatExpr(eng.tidy(c)))
			if w, okW := want[beta][j]; !okW || w != got {
				t.Errorf("pole %s order %d: got %s", beta, j, got)
			}
		}
	}
}

// R*log(c*x^n) by parts, the remainder's polylogarithm tail: (d+e*x^2)*arctan(a*x)*log(c*x^n) and variations.
func TestLogPartsPolylogTail(t *testing.T) {
	params := []string{"a", "c", "d", "e", "n"}
	for _, expr := range []string{
		"(d+e*x^2)*arctan(a*x)*log(c*x^n)",
		"arctan(a*x)*log(c*x^n)",
		// An even power: the remainder is elementary plus log(1+a^2*x^2)/x. An odd power leaves arctan(a*x)/x, the
		// inverse tangent integral, which this route does not write (it declines there).
		"x^2*arctan(a*x)*log(c*x^n)",
		"(d+e*x^2)*acot(a*x)*log(c*x^n)",
	} {
		t.Run(expr, func(t *testing.T) {
			res, err := IntegrateStringWithParams(expr, "x", params)
			if err != nil {
				t.Fatal(err)
			}
			if !specialAnswerCertifies(expr, res) {
				t.Fatalf("not a certified special-function answer: %.300s", res)
			}
		})
	}
}

// At the certificate's second parameter set the poles of this answer sit 0.03 apart (g*d - f*ee = 0.03), the
// float64 derivative is off by 5e-6 although the answer is exact; the 256-bit polylogarithm resolves it.
func TestBigPolylogRecheckResolvesIllConditionedSet(t *testing.T) {
	expr := "(a+b*log(c*(d+ee*x)^n))^2/(f+g*x)^4"
	answer := lpRoundThreeAnswer(t, expr, []string{"a", "b", "c", "d", "ee", "f", "g", "n"})
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, "x")
	if !strings.Contains(ver.Details, "256-bit") {
		t.Logf("certified without the 256-bit recheck: %s", ver.Details)
	}
	tampered := "(11/10)*(" + answer + ")"
	if verifyHypergeometricAnswerByComplexAD(expr, tampered, "x").Certifies() {
		t.Fatal("a tampered answer was certified")
	}
}

// Squared logarithm of a power of a binomial whose roots are cube roots of a parameter: the structural read either
// declines (a polynomial part) or builds an answer that divides by an unrecognised zero over sqrt(-3). Both must end
// in the expanded route's answer (lpExpandedRetry). These rows passed before the structural read and were lost with
// it (RUBI 3.3, log(c*(d+e*x^3)^p)^2*x^m).
func TestLogPolylogExpandedRetryOverCubeRoots(t *testing.T) {
	params := []string{"c", "d", "e", "p"}
	for i, expr := range []string{
		"log(c*(d+e*x^3)^p)^2",
		"x*log(c*(d+e*x^3)^p)^2",
		"log(c*(d+e*x^3)^p)^2/x^2",
		"log(c*(d+e*x^3)^p)^2/x^3",
		"log(c*(d+e*x^3)^p)^2/x^5",
		"x^3*log(c*(d+e*x^3)^p)^2",
		"log(c*(d+e*x^2)^p)^2/x^2",
	} {
		t.Run(string(rune('a'+i)), func(t *testing.T) {
			parsed, errs := parser.Parse(expr)
			if len(errs) > 0 {
				t.Fatalf("parse %q: %v", expr, errs)
			}
			answer, ok := lpExpandedRetry(parsed, "x", params, func(answer string) bool {
				if !verifyHypergeometricAnswerByComplexAD(expr, answer, "x").Certifies() {
					return false
				}
				real, _ := lpRealAxisAccept(expr, answer, "x")
				return real
			})
			if !ok {
				t.Fatalf("%s: no accepted answer", expr)
			}
			if defect, bad := radicalRelationDefect(answer, "x", params); bad {
				t.Fatalf("%s: %s", expr, defect)
			}
		})
	}
}
