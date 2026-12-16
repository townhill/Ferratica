package polynomial

import (
	"math/cmplx"
	"testing"

	"ferratica/parser"
)

// RUBI batch 21 power-product routes: shared linear factor (integrate_power_product_shared_factor.go), symbolic
// powers of quadratics (integrate_quadratic_power_b21.go), binomial carriers with rational cofactors
// (integrate_binomial_rational_cofactor_b21.go), the x^N and symbolic pullbacks (integrate_power_pullback_b21.go)
// and Euler's substitution (integrate_euler_power_b21.go). Each case is a corpus row's family; the variations
// are not in the corpus. The answer must be certified AND agree with Simpson quadrature at fixed parameters.
var powerProductB21Cases = []sympowCase{
	// shared linear factor: Q = (d+e*x)*(a*e+c*d*x)
	{"(d+e*x)^m/((f+g*x)*(a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2)^m)", []string{"a", "c", "d", "e", "f", "g", "m"},
		map[string]complex128{"a": 1.5, "c": 0.7, "d": 1.2, "e": 0.4, "f": 2, "g": 0.3, "m": 0.35}},
	{"(d+e*x)^(3/2)*(f+g*x)^n/sqrt(a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2)", []string{"a", "c", "d", "e", "f", "g", "n"},
		map[string]complex128{"a": 1.5, "c": 0.7, "d": 1.2, "e": 0.4, "f": 2, "g": 0.3, "n": 0.45}},
	{"(2+x)^m*(3+x)^n/(2+3*x+x^2)^m", []string{"m", "n"}, map[string]complex128{"m": 0.35, "n": 0.6}}, // variation
	// perfect squares, in x and in x^2
	{"(a^2+2*a*b*x+b^2*x^2)^p/(d+e*x)^2", []string{"a", "b", "d", "e", "p"}, map[string]complex128{"a": 1.5, "b": 0.7, "d": 1.2, "e": 0.4, "p": 0.35}},
	{"1/(a^2+2*a*b*x^2+b^2*x^4)^(1/3)", []string{"a", "b"}, map[string]complex128{"a": 1.5, "b": 0.7}},
	// complete the square, symbolic and rational exponents, numeric coefficients
	{"(a+b*x+c*x^2)^p", []string{"a", "b", "c", "p"}, map[string]complex128{"a": 1.5, "b": 0.7, "c": 0.9, "p": 0.35}},
	{"(3+4*x+5*x^2)^p", []string{"p"}, map[string]complex128{"p": 0.35}},
	{"(1+x+2*x^2)^(5/4)", nil, nil}, // variation, rational exponent
	// integer power of a quadratic beside a symbolic linear power; Gauss over K(sqrt(D)) and over K(cbrt)
	{"(d+e*x)^m/(a+c*x^2)^2", []string{"a", "c", "d", "e", "m"}, map[string]complex128{"a": 1.5, "c": 0.7, "d": 1.2, "e": 0.4, "m": 0.35}},
	{"(A+B*x)*(d+e*x)^m/(a+b*x+c*x^2)", []string{"A", "B", "a", "b", "c", "d", "e", "m"},
		map[string]complex128{"A": 0.6, "B": 1.1, "a": 1.5, "b": 0.3, "c": 0.7, "d": 1.2, "e": 0.4, "m": 0.35}},
	{"(1+4*x)^m/(1-5*x+3*x^2)", []string{"m"}, map[string]complex128{"m": 0.35}},
	{"(d*x)^m/(a+b*x^2+c*x^4)", []string{"a", "b", "c", "d", "m"}, map[string]complex128{"a": 1.5, "b": 0.3, "c": 0.7, "d": 1.2, "m": 0.35}},
	{"x^2*(e+f*x)^n/(a+b*x^3)", []string{"a", "b", "e", "f", "n"}, map[string]complex128{"a": 1.5, "b": 0.7, "e": 0.2, "f": 3, "n": 0.35}},
	{"(2+x)^n/(3+x^4)", []string{"n"}, map[string]complex128{"n": 0.35}}, // variation, quartic binomial
	// binomial carrier with linear poles and polynomial cofactors
	{"(a+b*x^2)^p/(x*(d+e*x))", []string{"a", "b", "d", "e", "p"}, map[string]complex128{"a": 3, "b": 0.2, "d": 3, "e": 0.2, "p": 0.35}},
	{"(g*x)^m*(d+e*x)^n*(a+c*x^2)^2", []string{"a", "c", "d", "e", "g", "m", "n"},
		map[string]complex128{"a": 1.5, "c": 0.7, "d": 1.2, "e": 0.4, "g": 0.8, "m": 0.35, "n": 0.6}},
	{"(c+d*x)^2*(a+b*x^3)^(1/3)", []string{"a", "b", "c", "d"}, map[string]complex128{"a": 1.5, "b": 0.7, "c": 1.2, "d": 0.4}},
	// CASE R after the core's Hermite step-cap error: termwise 2F1 and Chebyshev-elementary terms
	{"(a+b*x^3)^(3/2)*(c+e*x^2)/x^12", []string{"a", "b", "c", "e"}, map[string]complex128{"a": 1.5, "b": 0.7, "c": 1.2, "e": 0.4}},
	// two quadratic radicands, the linear-radical elliptic route's end-of-chain pass
	{"1/((2+3*x+5*x^2)^(1/2)*sqrt(3-x+2*x^2))", nil, nil},
	{"1/(sqrt(1+x+x^2)*sqrt(2+x^2))", nil, nil}, // variation
	// by parts on the derivative of the radicand, remainder by the linear-radical elliptic route (variation)
	{"(3+4*x)*(1+x)^(5/2)/(2+3*x+2*x^2)^(5/2)", nil, nil},
	// pullbacks: integer and symbolic atoms
	{"x*(a+b*x^2+c*x^4)^p", []string{"a", "b", "c", "p"}, map[string]complex128{"a": 1.5, "b": 0.3, "c": 0.7, "p": 0.35}},
	{"1/(a+b*x^n+c*x^(2*n))", []string{"a", "b", "c", "n"}, map[string]complex128{"a": 1.5, "b": 0.3, "c": 0.7, "n": 1.7}},
	{"(d+e*x+f*x^2)/(a+b*x^n+c*x^(2*n))^2", []string{"a", "b", "c", "d", "e", "f", "n"},
		map[string]complex128{"a": 3, "b": 0.3, "c": 0.7, "d": 1.2, "e": 0.4, "f": 0.3, "n": 1.7}}, // termwise, then w = x^n
	{"(d+e*x+f*sqrt(a+2*d*e*x/f^2+e^2*x^2/f^2))^n/(a+2*d*e*x/f^2+e^2*x^2/f^2)^(3/2)", []string{"a", "d", "e", "f", "n"},
		map[string]complex128{"a": 1.5, "d": 1.2, "e": 0.4, "f": 0.9, "n": 0.35}}, // generalized Euler, pre-exact
	{"(d+e*x^n)^2*(a+c*x^(2*n))^p", []string{"a", "c", "d", "e", "n", "p"}, map[string]complex128{"a": 1.5, "c": 0.7, "d": 1.2, "e": 0.4, "n": 1.7, "p": 0.35}},
	// proportional bases merged; a numerator polynomial expanded in the Gauss case; the cofactor in powers of L
	{"(a+1/2*e*x+c*x^2)^p*(2*a+e*x+2*c*x^2)^q", []string{"a", "c", "e", "p", "q"}, map[string]complex128{"a": 1.5, "c": 0.7, "e": 0.4, "p": 0.35, "q": 0.45}},
	{"(d+e*x)^m*(2+x+3*x^2-5*x^3+4*x^4)/(3+2*x+5*x^2)", []string{"d", "e", "m"}, map[string]complex128{"d": 3, "e": 0.4, "m": 0.35}},
	{"(g+h*x)^(-3-2*p)*(a+c*x^2)^p*(d+e*x+f*x^2)", []string{"a", "c", "d", "e", "f", "g", "h", "p"},
		map[string]complex128{"a": 1.5, "c": 0.7, "d": 1.2, "e": 0.4, "f": 0.3, "g": 2, "h": 0.5, "p": 0.35}},
	// a binomial carrier over a quartic in x^2 (partial fractions in t = x^2); a mixed numerator over it
	{"x^4*(d+e*x^2)^q/(a+b*x^2+c*x^4)", []string{"a", "b", "c", "d", "e", "q"}, map[string]complex128{"a": 3, "b": 0.3, "c": 0.7, "d": 3, "e": 0.4, "q": 0.35}},
	{"(d*x)^m*(A+B*x+C*x^2)/(a+b*x^2+c*x^4)", []string{"A", "B", "C", "a", "b", "c", "d", "m"},
		map[string]complex128{"A": 0.6, "B": 1.1, "C": 0.3, "a": 3, "b": 0.3, "c": 0.7, "d": 1.2, "m": 0.35}},
	// Euler's substitution, nested powers
	{"(x+sqrt(a+x^2))^n/(a+x^2)^(3/2)", []string{"a", "n"}, map[string]complex128{"a": 1.5, "n": 0.35}},
	{"(x-sqrt(2+x^2))^n/(2+x^2)", []string{"n"}, map[string]complex128{"n": 0.35}}, // variation
	{"(c*(a+b*x^2)^(1/2))^(3/2)", []string{"a", "b", "c"}, map[string]complex128{"a": 1.5, "b": 0.7, "c": 1.2}},
}

// powerProductB21Intervals overrides the quadrature interval where the answer's 2F1 / F1 arguments leave the
// series evaluator's range on [0.3, 0.9] (the certificate itself samples complex points inside it).
// {0, 0} skips the quadrature where a 2F1 / F1 argument stays outside the series evaluator's range on the whole
// real interval ((a+b*x^2)/a >= 1 for the binomial-pole case; the generalized Euler answer): the complex-AD
// certificate (complex samples) and the tamper test cover those.
var powerProductB21Intervals = map[string][2]float64{
	"(1+4*x)^m/(1-5*x+3*x^2)":        {0.05, 0.2},
	"(a+b*x^3)^(3/2)*(c+e*x^2)/x^12": {0.7, 0.9}, // x^(-12) is about 1e6 near 0.3: Simpson's error, not the answer's
	"(a+b*x^2)^p/(x*(d+e*x))":        {0, 0},
	"(d+e*x+f*sqrt(a+2*d*e*x/f^2+e^2*x^2/f^2))^n/(a+2*d*e*x/f^2+e^2*x^2/f^2)^(3/2)": {0, 0},
}

func TestPowerProductB21AnswersCertifiedAndMatchQuadrature(t *testing.T) {
	for _, tc := range powerProductB21Cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			res, err := IntegrateStringWithParams(tc.integrand, "x", tc.params)
			if err != nil {
				t.Fatalf("error: %v", err)
			}
			if !specialAnswerCertifies(tc.integrand, res) {
				t.Fatalf("not a certified special-function answer: %s", res)
			}
			env := tc.env
			if env == nil {
				env = map[string]complex128{}
			}
			x1, x2 := 0.3, 0.9
			if iv, ok := powerProductB21Intervals[tc.integrand]; ok {
				x1, x2 = iv[0], iv[1] // the special-function arguments stay inside the evaluator's range there
			}
			if x1 == x2 {
				return
			}
			if d := sympowQuadratureDefect(t, tc.integrand, res, env, x1, x2); d > 1e-6 {
				t.Fatalf("quadrature defect %g for %s", d, res)
			}
		})
	}
}

// A tampered answer (the whole answer times 11/10) must be refuted by the certificate.
func TestPowerProductB21TamperedAnswerRefuted(t *testing.T) {
	for i, tc := range powerProductB21Cases {
		if i%4 != 0 {
			continue
		}
		res, err := IntegrateStringWithParams(tc.integrand, "x", tc.params)
		if err != nil || !specialAnswerCertifies(tc.integrand, res) {
			t.Fatalf("%s: no certified answer (%v): %s", tc.integrand, err, res)
		}
		if verifyHypergeometricAnswerByComplexAD(tc.integrand, "(11/10)*("+res+")", "x").Certifies() {
			t.Fatalf("%s: tampered answer certified", tc.integrand)
		}
	}
}

// The exact identities the routes rely on, checked numerically at a complex point (independent of the routes).
func TestPowerProductB21Identities(t *testing.T) {
	env := map[string]complex128{"a": 1.3 + 0.2i, "b": 0.7, "c": 0.9 - 0.1i, "d": 1.1, "e": 0.4 + 0.3i, "x": 0.37 + 0.21i, "t": 0.8 + 0.4i}
	for _, pair := range [][2]string{
		// synthetic division: Q = (d+e*x)*(a*e+c*d*x)
		{"a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2", "(d+e*x)*(a*e+c*d*x)"},
		// completing the square
		{"a+b*x+c*x^2", "((2*c*x+b)^2-(b^2-4*a*c))/(4*c)"},
		// binomial divisor of a linear form, n = 2 and n = 3
		{"(d+e*x)*(d-e*x)", "d^2-e^2*x^2"},
		{"(d+e*x)*(d^2-d*e*x+e^2*x^2)", "d^3+e^3*x^3"},
		// Euler: with t = x + sqrt(a+x^2): x = (t^2-a)/(2t), sqrt(a+x^2) = (t^2+a)/(2t)
		{"x", "((x+sqrt(a+x^2))^2-a)/(2*(x+sqrt(a+x^2)))"},
		{"sqrt(a+x^2)", "((x+sqrt(a+x^2))^2+a)/(2*(x+sqrt(a+x^2)))"},
		// roots of unity: prod (t - R*zeta^j) = t^3 - R^3, t^4 - R^4
		{"(t-a)*(t-a*(-1+sqrt(-3))/2)*(t-a*(-1-sqrt(-3))/2)", "t^3-a^3"},
		{"(t-a)*(t-a*sqrt(-1))*(t+a)*(t+a*sqrt(-1))", "t^4-a^4"},
	} {
		l, errL := parser.Parse(pair[0])
		r, errR := parser.Parse(pair[1])
		if len(errL) > 0 || len(errR) > 0 {
			t.Fatalf("parse %v", pair)
		}
		vl, err1 := cdEval(l, "x", env)
		vr, err2 := cdEval(r, "x", env)
		if err1 != nil || err2 != nil || cmplx.Abs(vl.v-vr.v) > 1e-12*(1+cmplx.Abs(vl.v)) {
			t.Fatalf("identity %s = %s fails: %v vs %v (%v %v)", pair[0], pair[1], vl.v, vr.v, err1, err2)
		}
	}
	// The pullback unit, the regrouping unit and the nested-power unit have zero derivative.
	for _, unit := range []string{"x^(m+1)/(x^n)^((m+1)/n)", "(a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2)^m/((d+e*x)^m*(a*e+c*d*x)^m)",
		"(c*sqrt(a+b*x^2))^(3/2)/(c^(3/2)*(a+b*x^2)^(3/4))"} {
		u, errs := parser.Parse(unit)
		if len(errs) > 0 {
			t.Fatalf("parse %s", unit)
		}
		e := map[string]complex128{"a": 1.3, "b": 0.7, "c": 0.9, "d": 1.1, "e": 0.4, "m": 0.35, "n": 1.7}
		for _, x := range []complex128{0.37 + 0.21i, 1.4 - 0.3i, 2.2} {
			e["x"] = x
			v, err := cdEval(u, "x", e)
			if err != nil || cmplx.Abs(v.d) > 1e-12*(1+cmplx.Abs(v.v)) {
				t.Fatalf("unit %s has derivative %v at x=%v (%v)", unit, v.d, x, err)
			}
		}
	}
}

// Integrands just outside the classes: the candidate generators return nothing.
func TestPowerProductB21DeclinesOutsideClass(t *testing.T) {
	for _, e := range []string{
		"(a+b*x+c*x^2)^p*sin(x)",            // a transcendental factor
		"(d+e*x)^m*(f+g*x)^n/(a+b*x+c*x^2)", // two symbolic linear powers over a quadratic (not CASE G)
		"(a+b*x+c*x^2+x^3)^p",               // a cubic under the symbolic power
	} {
		parsed, _ := parser.Parse(e)
		params := []string{"a", "b", "c", "d", "e", "f", "g", "m", "n", "p"}
		if got := append(quadraticGaussSplitCandidates(parsed, "x", params), quadraticCompleteSquareCandidates(parsed, "x", params)...); len(got) != 0 {
			t.Fatalf("%s: unexpected candidates %v", e, got)
		}
	}
}

// DLMF 15.2: F(a, b; c; z) does not exist for c = 0, -1, -2, ...; a c within rounding of such a value is the same
// degenerate point and must be declined, not evaluated to a meaningless number (the verifier then re-samples).
func TestCmplxHyp2F1DeclinesNearNonpositiveIntegerC(t *testing.T) {
	for _, c := range []float64{0, -4, 2 + 2.4/(-0.4), -3 + 1e-14} {
		if _, _, ok := cmplxHyp2F1(1, 0.3, c, 0.2+0.1i); ok {
			t.Errorf("c = %v: evaluated, want a decline", c)
		}
	}
	for _, c := range []float64{-3.5, 0.5, 1e-3, -4 + 1e-6} {
		if _, _, ok := cmplxHyp2F1(1, 0.3, c, 0.2+0.1i); !ok {
			t.Errorf("c = %v: declined, want a value", c)
		}
	}
}
