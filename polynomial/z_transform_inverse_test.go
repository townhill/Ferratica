package polynomial

import (
	"math"
	"math/cmplx"
	"regexp"
	"strconv"
	"strings"
	"testing"
)

// Tests of the inverse Z-transform (Ferratica-8v97t). Every answer is checked against an
// independent numeric reference: the inversion integral (12.3.4) of Debnath and Bhatta,
// f(n) = (1/(2 pi i)) closed integral of F(z) z^(n-1) dz over a circle enclosing every pole,
// evaluated by the trapezoidal rule, and, where the source prints one, its closed form. These
// checks are numeric, so they test the code; the proof of each answer is the exact series check
// in InverseZTransformString itself.

// ztiTestBindings are the values of the parameters in the numeric checks.
var ztiTestBindings = map[string]complex128{
	"a": complex(0.7, 0.4), "b": complex(1.3, -0.2), "c": complex(-0.9, 0.5), "m": complex(2.5, 0.3),
}

func ztiBind(extra map[string]complex128) map[string]complex128 {
	out := map[string]complex128{}
	for k, v := range ztiTestBindings {
		out[k] = v
	}
	for k, v := range extra {
		out[k] = v
	}
	return out
}

// ztiContourSequence returns f(0), ..., f(count-1) for the transform by the inversion integral
// over |z| = radius: with z = radius e^(i theta), dz = i z d theta, so
// f(n) = (1/(2 pi)) integral F(z) z^n d theta, which the trapezoidal rule gets to rounding.
func ztiContourSequence(t *testing.T, transform string, radius float64, count int) []complex128 {
	t.Helper()
	parsed, err := parseStandaloneExpr(transform)
	if err != nil {
		t.Fatalf("parse %q: %v", transform, err)
	}
	const points = 2048
	out := make([]complex128, count)
	for k := 0; k < points; k++ {
		zk := cmplx.Rect(radius, 2*math.Pi*float64(k)/points)
		v, ok := constantNumericValue(parsed, ztiBind(map[string]complex128{"z": zk}))
		if !ok {
			t.Fatalf("cannot evaluate %q at z = %v", transform, zk)
		}
		power := complex(1, 0)
		for n := 0; n < count; n++ {
			out[n] += v * power
			power *= zk
		}
	}
	for n := range out {
		out[n] /= points
	}
	return out
}

var ztiDeltaPattern = regexp.MustCompile(`kroneckerdelta\(\s*n\s*(-\s*(\d+))?\s*\)`)

// ztiEvalSequence evaluates a printed sequence at the integer n: its Kronecker deltas, then the
// rest by the complex evaluator, then each root sum over the roots of its polynomial.
func ztiEvalSequence(t *testing.T, answer string, n int) complex128 {
	t.Helper()
	text := ztiDeltaPattern.ReplaceAllStringFunc(answer, func(match string) string {
		sub := ztiDeltaPattern.FindStringSubmatch(match)
		j := 0
		if sub[2] != "" {
			j, _ = strconv.Atoi(sub[2])
		}
		if j == n {
			return "1"
		}
		return "0"
	})
	main, sums := text, ""
	if i := strings.Index(text, "Σ_{"); i >= 0 {
		main = strings.TrimSuffix(strings.TrimSpace(text[:i]), "+")
		sums = text[i:]
	}
	bind := ztiBind(map[string]complex128{"n": complex(float64(n), 0)})
	var total complex128
	if strings.TrimSpace(main) != "" {
		parsed, err := parseStandaloneExpr(main)
		if err != nil {
			t.Fatalf("parse %q: %v", main, err)
		}
		v, ok := constantNumericValue(parsed, bind)
		if !ok {
			t.Fatalf("cannot evaluate %q at n = %d", main, n)
		}
		total += v
	}
	for _, block := range strings.Split(sums, " + Σ_{") {
		if block == "" {
			continue
		}
		total += ztiEvalRootSum(t, strings.TrimPrefix(block, "Σ_{"), bind)
	}
	return total
}

// ztiEvalRootSum evaluates "r: q = 0} body" as the sum of body over the roots r of q.
func ztiEvalRootSum(t *testing.T, block string, bind map[string]complex128) complex128 {
	t.Helper()
	colon := strings.Index(block, ":")
	cond := strings.Index(block, " = 0} ")
	if colon < 0 || cond < 0 {
		t.Fatalf("not a root sum: %q", block)
	}
	r := strings.TrimSpace(block[:colon])
	qText, body := strings.TrimSpace(block[colon+1:cond]), block[cond+len(" = 0} "):]
	rf, _, err := parseStandaloneRational(qText, r)
	if err != nil {
		t.Fatalf("read %q: %v", qText, err)
	}
	q, err := ztiPolyFromMV(rf.Num, r)
	if err != nil {
		t.Fatal(err)
	}
	coeffs := make([]complex128, len(q))
	for i, c := range q {
		parsed, err := parseStandaloneExpr(c.String())
		if err != nil {
			t.Fatal(err)
		}
		v, ok := constantNumericValue(parsed, bind)
		if !ok {
			t.Fatalf("cannot evaluate the coefficient %s", c.String())
		}
		coeffs[i] = v
	}
	parsedBody, err := parseStandaloneExpr(body)
	if err != nil {
		t.Fatalf("parse %q: %v", body, err)
	}
	var total complex128
	for _, root := range ztiTestRoots(coeffs) {
		local := map[string]complex128{r: root}
		for k, v := range bind {
			local[k] = v
		}
		v, ok := constantNumericValue(parsedBody, local)
		if !ok {
			t.Fatalf("cannot evaluate %q at %s = %v", body, r, root)
		}
		total += v
	}
	return total
}

// ztiTestRoots returns the roots of sum coeffs[i] x^i by the Durand-Kerner iteration.
func ztiTestRoots(coeffs []complex128) []complex128 {
	deg := len(coeffs) - 1
	lead := coeffs[deg]
	roots := make([]complex128, deg)
	for i := range roots {
		roots[i] = cmplx.Pow(complex(0.4, 0.9), complex(float64(i), 0))
	}
	eval := func(x complex128) complex128 {
		var v complex128
		for i := deg; i >= 0; i-- {
			v = v*x + coeffs[i]/lead
		}
		return v
	}
	for iter := 0; iter < 2000; iter++ {
		for i := range roots {
			den := complex(1, 0)
			for j := range roots {
				if j != i {
					den *= roots[i] - roots[j]
				}
			}
			roots[i] -= eval(roots[i]) / den
		}
	}
	return roots
}

func ztiClose(got, want complex128) bool {
	return cmplx.Abs(got-want) <= 1e-7*math.Max(1, cmplx.Abs(want))
}

// ztiCheckSequence compares the printed answer with the inversion integral of the transform and,
// when given, a closed form.
func ztiCheckSequence(t *testing.T, transform, answer string, radius float64, ref func(n int) complex128) {
	t.Helper()
	const count = 12
	contour := ztiContourSequence(t, transform, radius, count)
	for n := 0; n < count; n++ {
		got := ztiEvalSequence(t, answer, n)
		if !ztiClose(got, contour[n]) {
			t.Errorf("iztrans %q = %s: f(%d) = %v, but the inversion integral gives %v", transform, answer, n, got, contour[n])
		}
		if ref != nil && !ztiClose(got, ref(n)) {
			t.Errorf("iztrans %q = %s: f(%d) = %v, but the source gives %v", transform, answer, n, got, ref(n))
		}
	}
}

func ztiTestPow(x complex128, n int) complex128 { return cmplx.Pow(x, complex(float64(n), 0)) }

func ztiStep(n, from int) complex128 { // H(n - from)
	if n >= from {
		return 1
	}
	return 0
}

func ztiDelta(n, j int) complex128 {
	if n == j {
		return 1
	}
	return 0
}

type ztiCase struct {
	name   string
	f      string
	want   string                 // the printed answer, "" when not pinned
	radius float64                // a circle enclosing every pole at ztiTestBindings
	ref    func(n int) complex128 // the source's closed form, nil if none
}

func ztiRunCases(t *testing.T, cases []ztiCase) {
	t.Helper()
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got, err := InverseZTransformString(tc.f, "z", "n")
			if err != nil {
				t.Fatalf("InverseZTransformString(%q): %v", tc.f, err)
			}
			if tc.want != "" && got != tc.want {
				t.Errorf("InverseZTransformString(%q) = %q, want %q", tc.f, got, tc.want)
			}
			ztiCheckSequence(t, tc.f, got, tc.radius, tc.ref)
		})
	}
}

// Debnath and Bhatta, Integral Transforms and Their Applications, 3rd ed., Section 12.5
// (pp.487-490) and Table B-12 (pp.671-672), with x -> b.
func TestInverseZTransformDebnath(t *testing.T) {
	a, b := ztiTestBindings["a"], ztiTestBindings["b"]
	nb := func(n int) complex128 { return b * complex(float64(n), 0) }
	na := func(n int) complex128 { return a * complex(float64(n), 0) }
	ztiRunCases(t, []ztiCase{
		{"example 12.5.1", "z/(z-a)", "a^n", 3, func(n int) complex128 { return ztiTestPow(a, n) }},
		{"example 12.5.3", "z/(z^2-6*z+8)", "-1/2*2^n+1/2*4^n", 6, func(n int) complex128 {
			return (ztiTestPow(4, n) - ztiTestPow(2, n)) / 2
		}},
		{"example 12.5.5", "(3*z^2-z)/((z-1)*(z-2)^2)", "2+(5/2*n-2)*2^n", 4, func(n int) complex128 {
			return 2 - ztiTestPow(2, n+1) + 5*complex(float64(n), 0)*ztiTestPow(2, n-1)
		}},
		{"example 12.5.6", "z*(z+1)/(z-1)^3", "n^2", 3, func(n int) complex128 { return complex(float64(n*n), 0) }},
		{"B-12 entry 1", "1", "kroneckerdelta(n)", 2, func(n int) complex128 { return ztiDelta(n, 0) }},
		{"B-12 entry 2", "z/(z-1)", "1", 3, func(n int) complex128 { return 1 }},
		{"B-12 entry 4", "z/(z-1)^2", "n", 3, func(n int) complex128 { return complex(float64(n), 0) }},
		{"B-12 entry 7", "z*(z-cos(b))/(z^2-2*z*cos(b)+1)", "cos(b*n)", 3, func(n int) complex128 { return cmplx.Cos(nb(n)) }},
		{"B-12 entry 8", "z*sin(b)/(z^2-2*z*cos(b)+1)", "sin(b*n)", 3, func(n int) complex128 { return cmplx.Sin(nb(n)) }},
		{"B-12 entry 9", "z/(z-exp(b))", "exp(b)^n", 6, func(n int) complex128 { return cmplx.Exp(nb(n)) }},
		{"B-12 entry 11", "z*exp(-b)/(z-exp(-b))^2", "n*exp(-b)^n", 3, func(n int) complex128 {
			return complex(float64(n), 0) * cmplx.Exp(-nb(n))
		}},
		{"B-12 entry 12", "z*(z+exp(-b))*exp(-b)/(z-exp(-b))^3", "n^2*exp(-b)^n", 3, func(n int) complex128 {
			return complex(float64(n*n), 0) * cmplx.Exp(-nb(n))
		}},
		// e^(-2x) is written exp(-b)^2: exp(-2*b) is another constant to the abstraction, and the
		// answer then comes in the two roots (the variation below).
		{"B-12 entry 13", "z*exp(-b)*sin(a)/(z^2-2*z*exp(-b)*cos(a)+exp(-b)^2)", "exp(-b)^n*sin(a*n)", 3, func(n int) complex128 {
			return cmplx.Exp(-nb(n)) * cmplx.Sin(na(n))
		}},
		{"B-12 entry 13, exp(-2*b)", "z*exp(-b)*sin(a)/(z^2-2*z*exp(-b)*cos(a)+exp(-2*b))", "", 3, func(n int) complex128 {
			return cmplx.Exp(-nb(n)) * cmplx.Sin(na(n))
		}},
		{"B-12 entry 14", "z*(z-exp(-b)*cos(a))/(z^2-2*z*exp(-b)*cos(a)+exp(-b)^2)", "exp(-b)^n*cos(a*n)", 3, func(n int) complex128 {
			return cmplx.Exp(-nb(n)) * cmplx.Cos(na(n))
		}},
		{"B-12 entry 15", "z*sinh(b)/(z^2-2*z*cosh(b)+1)", "sinh(b*n)", 6, func(n int) complex128 { return cmplx.Sinh(nb(n)) }},
		{"B-12 entry 16", "z*(z-cosh(b))/(z^2-2*z*cosh(b)+1)", "cosh(b*n)", 6, func(n int) complex128 { return cmplx.Cosh(nb(n)) }},
		{"B-12 entry 17", "1/(z-1)", "1-kroneckerdelta(n)", 3, func(n int) complex128 { return ztiStep(n, 1) }},
		{"B-12 entry 19, m = 3", "1/(z^2*(z-1))", "1-kroneckerdelta(n)-kroneckerdelta(n-1)-kroneckerdelta(n-2)", 3,
			func(n int) complex128 { return ztiStep(n, 3) }},
		{"B-12 entry 20", "1/z", "kroneckerdelta(n-1)", 2, func(n int) complex128 { return ztiDelta(n, 1) }},
		{"B-12 entry 21, m = 4", "1/z^4", "kroneckerdelta(n-4)", 2, func(n int) complex128 { return ztiDelta(n, 4) }},
		{"B-12 entry 27", "z*a*sinh(b)/(z^2-2*z*a*cosh(b)+a^2)", "a^n*sinh(b*n)", 6, func(n int) complex128 {
			return ztiTestPow(a, n) * cmplx.Sinh(nb(n))
		}},
		{"B-12 entry 28", "z*(z-a*cosh(b))/(z^2-2*z*a*cosh(b)+a^2)", "a^n*cosh(b*n)", 6, func(n int) complex128 {
			return ztiTestPow(a, n) * cmplx.Cosh(nb(n))
		}},
	})
}

// Poularikas, Transforms and Applications Handbook, Section 6.1.1.3 (used as an index; the
// closed forms are its own, checked here against the inversion integral).
func TestInverseZTransformPoularikas(t *testing.T) {
	ztiRunCases(t, []ztiCase{
		// Its ROC reads |z| > sqrt(6); the poles of z^2 + 2z + 3 have modulus sqrt(3).
		{"power series", "(z^2+z)/(z^2+2*z+3)", "sqrt(3)^n*cos(acos(-1/3*sqrt(3))*n)", 3, func(n int) complex128 {
			series := []complex128{1, -1, -1, 5}
			if n < len(series) {
				return series[n]
			}
			// The recurrence of the denominator: f(n) = -2 f(n-1) - 3 f(n-2).
			prev2, prev1 := series[2], series[3]
			for k := 4; k <= n; k++ {
				prev2, prev1 = prev1, -2*prev1-3*prev2
			}
			return prev1
		}},
		{"partial fractions", "(z^2+2*z+1)/(z^2-3/2*z+1/2)", "-9*(1/2)^n+8+2*kroneckerdelta(n)", 2, func(n int) complex128 {
			return ztiDelta(n, 0) + 8*ztiStep(n, 1) - 4.5*ztiTestPow(0.5, n-1)*ztiStep(n, 1)
		}},
		{"example (a)", "(z^2+1)/((z-1)*(z-2))", "-2+5/2*2^n+1/2*kroneckerdelta(n)", 3, func(n int) complex128 {
			return 0.5*ztiDelta(n, 0) - 2 + 2.5*ztiTestPow(2, n)
		}},
		{"example (b)", "(z+1)/((z-1)*(z-2))", "-2+3/2*2^n+1/2*kroneckerdelta(n)", 3, func(n int) complex128 {
			return -2*ztiStep(n, 1) + 3*ztiTestPow(2, n-1)*ztiStep(n, 1)
		}},
		{"double pole", "(z^2+1)/((z+1)*(z-1)^2)", "-1/2*(-1)^n+n-1/2+kroneckerdelta(n)", 3, func(n int) complex128 {
			return 0.5*ztiTestPow(-1, n-1)*ztiStep(n, 1) + 0.5*ztiStep(n, 1) + complex(float64(n-1), 0)*ztiStep(n, 1)
		}},
	})
}

func TestInverseZTransformFamilies(t *testing.T) {
	a, b := ztiTestBindings["a"], ztiTestBindings["b"]
	ztiRunCases(t, []ztiCase{
		// Symbolic parameters.
		{"parameter, simple pole off the origin", "1/(z-a)", "1/a*a^n-1/a*kroneckerdelta(n)", 3, func(n int) complex128 {
			return ztiTestPow(a, n-1) * ztiStep(n, 1)
		}},
		{"two parametric poles", "z/((z-a)*(z-b))", "1/(a-b)*a^n-1/(a-b)*b^n", 3, func(n int) complex128 {
			return (ztiTestPow(a, n) - ztiTestPow(b, n)) / (a - b)
		}},
		{"parametric triple pole", "z/(z-a)^3", "(n^2-n)/(2*a^2)*a^n", 3, func(n int) complex128 {
			return complex(float64(n*(n-1)/2), 0) * ztiTestPow(a, n-2)
		}},
		{"parametric quadratic", "z/(z^2-a)", "", 3, nil},
		{"parametric quadratic with a shift", "z/(z^2-a*z-1)", "", 4, nil},
		{"conjugate pair with a parametric modulus", "z/(z^2+a^2)", "a^n*1/a*sin(pi/2*n)", 3, nil},
		{"constant angle and parametric modulus", "z/(z^2-2*a*z*cos(b)+a^2)", "a^n*1/(sin(b)*a)*sin(b*n)", 3, nil},
		// Repeated poles.
		{"repeated rational pole", "z^2/(z-a)^2", "(n+1)*a^n", 3, func(n int) complex128 {
			return complex(float64(n+1), 0) * ztiTestPow(a, n)
		}},
		{"repeated conjugate pair", "1/(z^2+1)^2", "(1/2*n-1)*cos(pi/2*n)+kroneckerdelta(n)", 3, nil},
		{"repeated pair with a numerator", "(z^2+2)/(z^2-z+1)^2", "", 3, nil},
		{"repeated irreducible cubic", "z/(z^3-z-1)^2", "", 3, nil},
		// Two repeated parametric poles: the squarefree decomposition must come before the
		// multivariate factorizer, which exceeds its recombination bound on (z-a)^2 (z-b)^2.
		{"two repeated parametric poles", "z/((z-a)^2*(z-b)^2)", "", 3, nil},
		{"parametric triple pole and a parametric pair", "z/((z-a)^3*(z^2+b))", "", 3, nil},
		{"repeated parametric pole and a double pole at the origin", "1/(z^2*(z-a)^2)",
			"(n-3)/a^4*a^n+3/a^4*kroneckerdelta(n)+2/a^3*kroneckerdelta(n-1)+1/a^2*kroneckerdelta(n-2)", 3, func(n int) complex128 {
				return complex(float64(n-3), 0) * ztiTestPow(a, n-4) * ztiStep(n, 4)
			}},
		// Poles at the origin.
		{"pole at the origin only", "(z^2+3*z+1)/z^2", "kroneckerdelta(n)+3*kroneckerdelta(n-1)+kroneckerdelta(n-2)", 2, nil},
		{"pole at the origin and elsewhere", "1/(z^2*(z-2))", "1/8*2^n-1/8*kroneckerdelta(n)-1/4*kroneckerdelta(n-1)-1/2*kroneckerdelta(n-2)", 3,
			func(n int) complex128 { return ztiTestPow(2, n-3) * ztiStep(n, 3) }},
		// Conjugate pairs: special angles, acos, and the hyperbolic and radical forms.
		{"i and -i", "z/(z^2+1)", "sin(pi/2*n)", 2, nil},
		{"sixth roots of unity", "z/(z^2-z+1)", "2/3*sqrt(3)*sin(pi/3*n)", 2, nil},
		{"third roots of unity", "z/(z^2+z+1)", "2/3*sqrt(3)*sin(2*pi/3*n)", 2, nil},
		{"rational cosine", "z/(z^2-6*z/5+1)", "5/4*sin(acos(3/5)*n)", 2, nil},
		{"irrational modulus", "z/(z^2-z+2)", "sqrt(2)^n*2/7*sqrt(7)*sin(acos(1/4*sqrt(2))*n)", 3, nil},
		{"Fibonacci", "z/(z^2-z-1)", "1/5*sqrt(5)*(((1+sqrt(5))/2)^n-((1-sqrt(5))/2)^n)", 3, func(n int) complex128 {
			x, y := 0, 1
			for k := 0; k < n; k++ {
				x, y = y, x+y
			}
			return complex(float64(x), 0)
		}},
		{"real quadratic surd", "z/(z^2-2)", "1/4*sqrt(2)*(sqrt(2)^n-(-sqrt(2))^n)", 3, nil},
		{"hyperbolic angle", "z/(z^2-2*z*cosh(b)+1)", "1/sinh(b)*sinh(b*n)", 6, func(n int) complex128 {
			return cmplx.Sinh(b*complex(float64(n), 0)) / cmplx.Sinh(b)
		}},
		// Irreducible cubic and quartic denominators.
		{"irreducible cubic", "(z+1)/(z^3-z-1)", "-kroneckerdelta(n) + Σ_{r: r^3-r-1 = 0} (-2/23*r^2+3/23*r+9/23)*r^n", 3, nil},
		{"irreducible cubic, plain", "z/(z^3-z-1)", "Σ_{r: r^3-r-1 = 0} (-6/23*r^2+9/23*r+4/23)*r^n", 3, nil},
		{"cyclotomic quartic", "z/(z^4+1)", "Σ_{r: r^4+1 = 0} (-1/4*r)*r^n", 2, nil},
		// Constants of the transform.
		{"pi", "z/(z-pi)", "pi^n", 5, nil},
		{"pi, double pole", "z/(z-pi)^2", "n/pi*pi^n", 5, nil},
		{"exp(1) in a quadratic", "z/(z^2-z*exp(1)+1)", "", 4, nil},
		{"sqrt(2) in a quadratic", "z/(z^2-2*sqrt(2)*z+4)", "", 4, nil},
		{"special angle of the forward transform", "z*sin(1/2*pi)/(z^2-2*z*cos(1/2*pi)+1)", "sin(1/2*pi*n)", 2, nil},
		{"cos(pi) collapses the pair", "(z^2-z*cos(pi))/(z^2-2*z*cos(pi)+1)", "cos(pi*n)", 2, nil},
	})
}

// The forward transform of an answer that lies in its class is the input again: the inverse
// checks this itself. Here a sequence of that class goes forward and back, and is compared term
// by term with the original.
func TestInverseZTransformRoundTrip(t *testing.T) {
	for _, tc := range []struct {
		f      string
		radius float64
	}{
		{"1", 2}, {"n", 2}, {"n^2", 2}, {"n^3", 2}, {"3^n", 4}, {"n*2^n", 3}, {"(-1)^n", 2},
		{"a^n", 2}, {"n^2*a^n", 2}, {"5 - 2*kroneckerdelta(n) + n*(1/2)^n", 2},
		{"kroneckerdelta(n - 3)", 2}, {"3*kroneckerdelta(n) - kroneckerdelta(n - 1)", 2},
		{"cos(b*n)", 2}, {"sin(b*n)", 2}, {"2^n*cos(3*n)", 3}, {"n*sin(n)", 2}, {"a^n*cos(b*n)", 2},
		{"sin(pi*n/2)", 2}, {"cosh(b*n)", 5}, {"sinh(n)", 4}, {"n*cosh(n)", 4},
		{"(1/2)^n*sin(n) + 3*cos(2*n) - n^2", 2},
	} {
		t.Run(tc.f, func(t *testing.T) {
			transform, err := ZTransformString(tc.f, "n", "z")
			if err != nil {
				t.Fatalf("ZTransformString(%q): %v", tc.f, err)
			}
			back, err := InverseZTransformString(transform, "z", "n")
			if err != nil {
				t.Fatalf("InverseZTransformString(%q) (the transform of %q): %v", transform, tc.f, err)
			}
			for n := 0; n < 12; n++ {
				want, got := ztiEvalSequence(t, tc.f, n), ztiEvalSequence(t, back, n)
				if !ztiClose(got, want) {
					t.Errorf("%q -> %q -> %q: f(%d) = %v, want %v", tc.f, transform, back, n, got, want)
				}
			}
			ztiCheckSequence(t, transform, back, tc.radius, nil)
		})
	}
}

func TestInverseZTransformDeclines(t *testing.T) {
	for _, tc := range []struct{ f, z, n, why string }{
		{"z^2/(z-1)", "z", "n", "analytic at infinity"},
		{"z^3/(z-1)^2", "z", "n", "analytic at infinity"}, // Poularikas's delta(n+1)
		{"z", "z", "n", "analytic at infinity"},
		{"exp(1/z)", "z", "n", "only rational functions"},        // Table B-12 entry 6
		{"(1+1/z)^m", "z", "n", "only rational functions"},       // entry 22
		{"cosh(1/sqrt(z))", "z", "n", "only rational functions"}, // entry 24
		{"sqrt(z)/(z-1)", "z", "n", "only rational functions"},
		{"z/(z-n)", "z", "n", "index variable"},
		{"z/(z-1)", "z", "z", "both"},
		// A constant that vanishes: the answer over independent symbols would divide by it.
		{"z/(z-sin(pi))^2", "z", "n", "may vanish"},
		{"z/(sin(pi)*z^2+z-1)", "z", "n", "may vanish"},
		{"z/((z-sqrt(2))*(z-2/sqrt(2)))", "z", "n", "may vanish"},
		{"z/(z^2-2*z*cos(pi)+1)", "z", "n", "may vanish"},
	} {
		got, err := InverseZTransformString(tc.f, tc.z, tc.n)
		if err == nil {
			t.Errorf("InverseZTransformString(%q, %s, %s) = %q, want an error", tc.f, tc.z, tc.n, got)
			continue
		}
		if !strings.Contains(err.Error(), tc.why) {
			t.Errorf("InverseZTransformString(%q, %s, %s): error %q does not mention %q", tc.f, tc.z, tc.n, err, tc.why)
		}
	}
}

func TestInverseZTransformOtherNames(t *testing.T) {
	got, err := InverseZTransformString("w/(w-3)^2", "w", "k")
	if err != nil {
		t.Fatal(err)
	}
	if want := "1/3*k*3^k"; got != want {
		t.Errorf("InverseZTransformString(w/(w-3)^2, w, k) = %q, want %q", got, want)
	}
}

func TestZTransformKroneckerDelta(t *testing.T) {
	for _, tc := range []struct{ f, want string }{
		{"kroneckerdelta(n)", "1"},
		{"kroneckerdelta(n - 2)", "1/z^2"},
		{"3*kroneckerdelta(n - 1)*a", "3*a/z"},
		{"kroneckerdelta(2*n - 4)", "1/z^2"},
		{"kroneckerdelta(2*n - 1)", "0"}, // never 0 at an integer n
		{"kroneckerdelta(n + 3)", "0"},   // fires at n = -3 only
		{"1 - kroneckerdelta(n)", "z/(z-1)-1"},
	} {
		got, err := ZTransformString(tc.f, "n", "z")
		if err != nil || got != tc.want {
			t.Errorf("ZTransformString(%q) = %q, %v; want %q", tc.f, got, err, tc.want)
		}
	}
	for _, bad := range []string{
		"n*kroneckerdelta(n - 1)", "2^n*kroneckerdelta(n)", "kroneckerdelta(n)*kroneckerdelta(n)",
		"kroneckerdelta(n^2)", "kroneckerdelta(a*n)", "1/kroneckerdelta(n)", "sin(n)*kroneckerdelta(n - 2)",
	} {
		if got, err := ZTransformString(bad, "n", "z"); err == nil {
			t.Errorf("ZTransformString(%q) = %q, want an error", bad, got)
		}
	}
}
