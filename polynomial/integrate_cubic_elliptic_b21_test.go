package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/parser"
)

// The affine reduction of a cubic to Legendre form (integrate_cubic_elliptic_b21.go): w = (x-e0)/alpha, alpha =
// e1-e0, m = alpha/(e2-e0) give x-e0 = alpha w, x-e1 = -alpha(1-w), x-e2 = -(e2-e0)(1-m w) and
// w(1-w)(1-m w) = prod(x-e_i)/(alpha^2 (e2-e0)), independent of the route's own certificate.
func TestCubicEllipticAffineIdentities(t *testing.T) {
	roots := [][3]complex128{
		{-1, 0.5 + 0.8660254037844386i, 0.5 - 0.8660254037844386i},
		{0.3 + 0.2i, -1.7 + 0.5i, 2.1 - 0.9i},
		{0, 1, 3},
	}
	for _, r := range roots {
		e0, e1, e2 := r[0], r[1], r[2]
		alpha := e1 - e0
		m := alpha / (e2 - e0)
		for _, x := range []complex128{0.37, -2.2 + 1.1i, 5 - 3i} {
			w := (x - e0) / alpha
			checks := []struct {
				name      string
				got, want complex128
			}{
				{"x-e0", x - e0, alpha * w},
				{"x-e1", x - e1, -alpha * (1 - w)},
				{"x-e2", x - e2, -(e2 - e0) * (1 - m*w)},
				{"Yw^2", w * (1 - w) * (1 - m*w), (x - e0) * (x - e1) * (x - e2) / (alpha * alpha * (e2 - e0))},
			}
			for _, c := range checks {
				if cmplx.Abs(c.got-c.want) > 1e-12*(1+cmplx.Abs(c.want)) {
					t.Errorf("%s at x=%v: %v != %v", c.name, x, c.got, c.want)
				}
			}
		}
	}
}

// ceDerivMatches checks d/dx answer = integrand along the real axis and a hair off it (params fixed by env).
func ceDerivMatches(t *testing.T, integrand, answer string, env map[string]complex128, xs []float64) {
	t.Helper()
	ie, errs := parser.Parse(integrand)
	ae, errs2 := parser.Parse(answer)
	if len(errs) > 0 || len(errs2) > 0 {
		t.Fatalf("parse: %v %v", errs, errs2)
	}
	checked := 0
	for _, x := range xs {
		for _, im := range []float64{0, 1e-6, -1e-6} {
			e := map[string]complex128{"x": complex(x, im)}
			for k, v := range env {
				e[k] = v
			}
			if im == 0 {
				e[cdRealAxisKey] = 1
			}
			fv, err1 := cdEval(ie, "x", e)
			av, err2 := cdEval(ae, "x", e)
			if err1 != nil || err2 != nil {
				continue
			}
			checked++
			if cmplx.Abs(av.d-fv.v) > 1e-6*(1+cmplx.Abs(fv.v)) {
				t.Errorf("x=%v%+vi: d(answer)=%v, integrand=%v", x, im, av.d, fv.v)
			}
		}
	}
	if checked < len(xs) {
		t.Errorf("only %d evaluations checked", checked)
	}
}

type cubicEllipticCase struct {
	expr   string
	params []string
	env    map[string]complex128
	xs     []float64
}

func runCubicEllipticCases(t *testing.T, cases []cubicEllipticCase) {
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			res, err := IntegrateStringWithParams(tc.expr, "x", tc.params)
			if err != nil {
				t.Fatalf("%v", err)
			}
			if !specialAnswerCertifies(tc.expr, res) {
				t.Fatalf("not a certified special-function answer: %.200s", res)
			}
			ceDerivMatches(t, tc.expr, res, tc.env, tc.xs)
		})
	}
}

func TestCubicEllipticEndToEndNumeric(t *testing.T) {
	runCubicEllipticCases(t, []cubicEllipticCase{
		{"1/((3+x)*sqrt(1+x^3))", nil, nil, []float64{-0.9, -0.3, 0.8, 2.5}},
		{"1/((2^(2/3)-x)*sqrt(1-x^3))", nil, nil, []float64{-3, -0.5, 0.4, 0.9}},
		{"x/((2+x)*sqrt(-1+x^3))", nil, nil, []float64{1.2, 2.6, 5}},
		// not in the RUBI corpus: other poles, other cubics, a polynomial cofactor, an odd power of the radical
		{"1/((5+x)*sqrt(1+x^3))", nil, nil, []float64{-0.9, 0.3, 3}},
		{"x/sqrt(1+x^3)*(2+x)", nil, nil, []float64{-0.9, 0.3, 3}},
		{"sqrt(1+x^3)/(x-3)", nil, nil, []float64{-0.9, 0.3, 2, 4.5}},
		{"(1+2*x)/((x+2)*sqrt(x*(x-1)*(x-3)))", nil, nil, []float64{0.3, 0.8, 3.5, 6}},
		// answered by the older binomial 2F1 route: sample where its argument x^3/2 stays below 1
		{"1/sqrt(x^3-2)", nil, nil, []float64{-1.5, 0.5, 1.1}},
	})
}

func TestCubicEllipticEndToEndParametric(t *testing.T) {
	runCubicEllipticCases(t, []cubicEllipticCase{
		{"1/((c+d*x)*sqrt(c^3+4*d^3*x^3))", []string{"c", "d"}, map[string]complex128{"c": 1.3, "d": 0.7}, []float64{-0.5, 0.4, 2}},
		{"(e+f*x)/((c+d*x)*sqrt(1+x^3))", []string{"c", "d", "e", "f"}, map[string]complex128{"c": 2.3, "d": 0.7, "e": 1.1, "f": -0.6}, []float64{-0.8, 0.4, 2}},
		{"sqrt(c+d*x^3)/(a+b*x)", []string{"a", "b", "c", "d"}, map[string]complex128{"a": 1.5, "b": 0.8, "c": 1.2, "d": 0.9}, []float64{-0.8, 0.4, 2}},
		{"(b^(1/3)*x+a^(1/3)*(1+sqrt(3)))/sqrt(a+b*x^3)", []string{"a", "b"}, map[string]complex128{"a": 1.5, "b": 0.8}, []float64{-1, 0.4, 2}},
		{"1/((2^(2/3)*a^(1/3)+b^(1/3)*x)*sqrt(a+b*x^3))", []string{"a", "b"}, map[string]complex128{"a": 1.5, "b": 0.8}, []float64{-1, 0.4, 2}},
	})
}

// A tampered answer is refuted, and integrands just outside the class are declined.
func TestCubicEllipticNegative(t *testing.T) {
	expr := "1/((3+x)*sqrt(1+x^3))"
	res, err := IntegrateStringWithParams(expr, "x", nil)
	if err != nil || !specialAnswerCertifies(expr, res) {
		t.Fatalf("no certified answer: %v %s", err, res)
	}
	tampered := "(11/10)*(" + res + ")"
	if verifyHypergeometricAnswerByComplexAD(expr, tampered, "x").Certifies() {
		t.Errorf("a tampered answer was certified")
	}
	for _, out := range []string{"1/((3+x)*sqrt(1+x^5))", "1/((3+x)*sqrt(1+x^3)*sqrt(2+x))"} {
		r, err := IntegrateStringWithParams(out, "x", nil)
		if err == nil && strings.Contains(r, "elliptic_") && !specialAnswerCertifies(out, r) {
			t.Errorf("%q: uncertified elliptic answer %.120s", out, r)
		}
		if fb, ok := cubicEllipticFallbackOutcome(out, "x", nil, nil, nil); ok {
			t.Errorf("%q: cubic route claimed an integrand outside its class: %v", out, fb.Formatted)
		}
	}
}
