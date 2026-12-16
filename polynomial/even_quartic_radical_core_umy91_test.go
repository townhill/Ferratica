package polynomial

import (
	"regexp"
	"strings"
	"testing"
	"time"
)

// Ferratica-umy91. The exact core left sqrt(a+b*x^2+c*x^4)/x undecided over Q(a,b,c)(x)(y),
// y^2 = a+b*x^2+c*x^4, although u = x^2 makes it (1/2)*int sqrt(a+b*u+c*u^2)/u du, a genus-0
// integral. It is the descended term of RUBI 1.2.4.2 row 107. Three gaps stacked:
//
//  1. The Hermite remainder y/x has a triple pole at each place over x = infinity, and the
//     infinite-place reduction (Schultz (4.7)-(4.9), algebraic/infinite_place_reduction.go) ran only
//     on curves of degree >= 3. It now runs on degree 2: v = y/2 and h' = (2a+b*x^2)*y/(2x*q).
//  2. The finite orbit z^2 - a at the places over x = 0 has torsion order 2 over Q(params), which
//     the parametric torsion route left to the tangent-line constructions; those never run on a
//     parametric orbit of a genus-1 curve. Orders 1 and 2 are now searched for such orbits
//     (algebraic/quadratic_torsion_parametric.go): div((2a+b*x^2-2z*y)/x^2) = 2*(D_z - iota(D_z)).
//  3. The residues +-b/(2*sqrt(c)) at the two places over infinity need a log term of their own,
//     the logarithm of the Pell unit 2*sqrt(c)*y + 2*c*x^2 + b (divisor 2*(Q(-z) - Q(z)))
//     (algebraic/hyperelliptic_infinity_pell_block.go).
//
// Each case integrates the tower with the exact core alone (polynomial.Integrate), renders the answer
// with y written back as the principal square root, and checks it by the real numeric derivative, by
// complex derivatives with both signs of the parameters, and against a tampered copy, which must be
// refuted. The core verifies every elementary answer exactly in the function field before returning it;
// these string checks make sure the printed form is that answer.
type umy91CoreCase struct {
	expr     string
	radicand string
	params   []string
}

var umy91CoreCases = []umy91CoreCase{
	{"sqrt(a+b*x^2+c*x^4)/x", "a+b*x^2+c*x^4", []string{"a", "b", "c"}},
	{"sqrt(a+b*x^2+c*x^4)/x^3", "a+b*x^2+c*x^4", []string{"a", "b", "c"}},
	{"sqrt(a-b*x^2+c*x^4)/x", "a-b*x^2+c*x^4", []string{"a", "b", "c"}},
	{"x*sqrt(a+b*x^2+c*x^4)/(d+e*x^2)", "a+b*x^2+c*x^4", []string{"a", "b", "c", "d", "e"}},
	// Residues only at infinity: the point-at-infinity shift turns them into a finite order-2 orbit.
	{"x/sqrt(a+b*x^2+c*x^4)", "a+b*x^2+c*x^4", []string{"a", "b", "c"}},
	// Rational coefficients: the finite orbits are the torsion route's, sqrt(3) is not in Q, and in
	// the second the leading coefficient is a square, so the Pell term is a single logarithm.
	{"sqrt(1+2*x^2+3*x^4)/x", "1+2*x^2+3*x^4", []string{"a", "b", "c"}},
	{"sqrt(1+x^2+4*x^4)/x", "1+x^2+4*x^4", []string{"a", "b", "c"}},
}

// umy91EllipticControl is the classical elliptic integral of the first kind on the same family: no
// change here may make the core claim it elementary.
const umy91EllipticControl = "1/sqrt(a+b*x^2+c*x^4)"

var (
	umy91TowerVar = regexp.MustCompile(`\by1\b`)
	// The field builder reserves e for Euler's number and names a declared parameter e as c2.
	umy91AliasE = regexp.MustCompile(`\bc2\b`)
)

func umy91CoreKey(expr string) string {
	return blPolySubprocKey("even-quartic-radical-core-umy91", expr)
}

// umy91RenderCoreAnswer prints the core result with the tower generator written back as the
// principal square root of the radicand.
func umy91RenderCoreAnswer(res *IntegrationResult, c umy91CoreCase) string {
	out := FormatIntegrationResult(res, "x")
	out = umy91TowerVar.ReplaceAllString(out, "sqrt("+c.radicand+")")
	for _, p := range c.params {
		if p == "e" {
			out = umy91AliasE.ReplaceAllString(out, "e")
		}
	}
	return out
}

func init() {
	for _, c := range umy91CoreCases {
		c := c
		BLRegisterSubprocCase(umy91CoreKey(c.expr), func(t *testing.T) {
			fNum, fDen, field := buildIsotypicTestTower(t, c.expr, c.params)
			res, err := Integrate(fNum, fDen, field, NoOpTracer{})
			if err != nil {
				t.Fatalf("%s: core error: %v", c.expr, err)
			}
			if res == nil || !res.IsElementary {
				t.Fatalf("%s: the core did not decide this elementary integrand: %+v", c.expr, res)
			}
			got := umy91RenderCoreAnswer(res, c)
			if strings.Contains(got, "Σ") || strings.Contains(got, "y1") {
				t.Fatalf("%s: the answer is not in a parseable closed form: %s", c.expr, got)
			}
			if v := verifyAntiderivativeNumericVerdict(c.expr, got, "x", c.params); v != numericDerivativePass {
				t.Fatalf("%s: answer failed the real derivative check (verdict %d): %s", c.expr, v, got)
			}
			if !radicalTransportVerifies(got, c.expr, "x", radicalTransportBindings(c.params)) {
				t.Fatalf("%s: answer failed the complex derivative checks with both signs of the parameters: %s", c.expr, got)
			}
			if v := verifyAntiderivativeNumericVerdict(c.expr, "(101/100)*("+got+")", "x", c.params); v != numericDerivativeFail {
				t.Fatalf("%s: a tampered answer was not refuted (verdict %d)", c.expr, v)
			}
		})
	}
	BLRegisterSubprocCase(umy91CoreKey(umy91EllipticControl), func(t *testing.T) {
		fNum, fDen, field := buildIsotypicTestTower(t, umy91EllipticControl, []string{"a", "b", "c"})
		res, err := Integrate(fNum, fDen, field, NoOpTracer{})
		if err == nil && res != nil && res.IsElementary {
			t.Fatalf("%s: the elliptic integral of the first kind was claimed elementary: %s",
				umy91EllipticControl, FormatIntegrationResult(res, "x"))
		}
	})
}

// TestEvenQuarticRadicalCoreDecides runs every case in a child process. The bound is a hang guard,
// about ten times the slowest case run alone; the answer is checked in the child.
func TestEvenQuarticRadicalCoreDecides(t *testing.T) {
	cases := make([]string, 0, len(umy91CoreCases)+1)
	for _, c := range umy91CoreCases {
		cases = append(cases, c.expr)
	}
	cases = append(cases, umy91EllipticControl)
	for _, expr := range cases {
		t.Run(expr, func(t *testing.T) {
			BLRunBounded(t, umy91CoreKey(expr), parallelLoadTimeout(30*time.Second))
		})
	}
}
