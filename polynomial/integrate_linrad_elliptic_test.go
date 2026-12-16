package polynomial

import (
	"math"
	"math/cmplx"
	"os"
	"strings"
	"testing"

	"ferratica/parser"
)

// ---- identity tests (independent numerics) ----

// lrQuad integrates f on [lo, hi] by composite Gauss-Legendre (5 nodes, 400 panels).
func lrQuad(f func(float64) float64, lo, hi float64) float64 {
	nodes := []float64{-0.9061798459386640, -0.5384693101056831, 0, 0.5384693101056831, 0.9061798459386640}
	wts := []float64{0.2369268850561891, 0.4786286704993665, 0.5688888888888889, 0.4786286704993665, 0.2369268850561891}
	const panels = 400
	h := (hi - lo) / panels
	s := 0.0
	for p := 0; p < panels; p++ {
		mid := lo + (float64(p)+0.5)*h
		for i, nd := range nodes {
			s += wts[i] * f(mid+nd*h/2) * h / 2
		}
	}
	return s
}

// The chart w = (x-ra)(rb-rd)/((x-rd)(rb-ra)): dx/sqrt(Q) = const * 2 dtheta/Delta, checked by quadrature of
// the integrand between two points of (ra, rb) against F(theta|m) (NIST 19.2.4).
func TestLinearRadicalChartAgainstQuadrature(t *testing.T) {
	// branch points -1 < 0 < 1 < 2, all four radicals real on (-1, 0)
	expr := "1/(sqrt(1+x)*sqrt(-x)*sqrt(1-x)*sqrt(2-x))"
	ans, ok := integrateLinRadForTest(expr)
	if !ok {
		t.Fatal("route declined")
	}
	if !strings.Contains(ans, "elliptic_f") {
		t.Fatalf("no F in %s", ans)
	}
	// numeric: integral over [-0.9, -0.1], between the two smallest branch points, where w is in (0,1)
	f := func(x float64) float64 { return 1 / math.Sqrt((1+x)*(-x)*(1-x)*(2-x)) }
	want := lrQuad(f, -0.9, -0.1)
	got := lrEvalDifference(t, ans, -0.9, -0.1)
	if cmplx.Abs(got-complex(want, 0)) > 1e-7*math.Max(1, math.Abs(want)) {
		t.Fatalf("definite integral %v vs quadrature %v", got, want)
	}
}

// ---- end-to-end ----

func lrEndToEnd(t *testing.T, integrand string, params []string) string {
	t.Helper()
	res, err := IntegrateStringWithParams(integrand, "x", params)
	if err != nil {
		t.Fatalf("%s: %v", integrand, err)
	}
	if !strings.Contains(res, "elliptic_") {
		t.Fatalf("%s: no elliptic function in %s", integrand, res)
	}
	if ver := verifyHypergeometricAnswerByComplexAD(integrand, res, "x"); !ver.Certifies() {
		t.Fatalf("%s: not certified: %s (%s)", integrand, res, ver.Details)
	}
	return res
}

func TestLinearRadicalEllipticNumeric(t *testing.T) {
	for _, in := range []string{
		"(7+5*x)*sqrt(2-3*x)*sqrt(-5+2*x)*sqrt(1+4*x)",
		"sqrt(2-3*x)*sqrt(-5+2*x)*sqrt(1+4*x)/(7+5*x)",
		"1/((7+5*x)^2*sqrt(2-3*x)*sqrt(-5+2*x)*sqrt(1+4*x))",
		"(7+5*x)^(1/2)/(sqrt(2-3*x)*sqrt(-5+2*x)*sqrt(1+4*x))",
		"1/((7+5*x)^(3/2)*sqrt(2-3*x)*sqrt(-5+2*x)*sqrt(1+4*x))",
		// variations outside the corpus
		"x^2/(sqrt(1-x)*sqrt(2-x)*sqrt(3-x))",
		"1/((x+4)*sqrt(1-x)*sqrt(2-x)*sqrt(3-x)*sqrt(5-x))",
	} {
		t.Run(in, func(t *testing.T) { lrEndToEnd(t, in, nil) })
	}
}

// lrRouteCertifies runs the route alone (the upstream exact core spends tens of seconds on parametric
// genus-1 integrands before any post-failure route) and checks the certificate against the integrand.
func lrRouteCertifies(t *testing.T, in string) string {
	t.Helper()
	ans, ok := integrateLinRadForTest(in)
	if !ok {
		t.Fatalf("%s: route declined", in)
	}
	if !strings.Contains(ans, "elliptic_") {
		t.Fatalf("%s: no elliptic function in %s", in, ans)
	}
	if ver := verifyHypergeometricAnswerByComplexAD(in, ans, "x"); !ver.Certifies() {
		t.Fatalf("%s: not certified: %s (%s)", in, ans, ver.Details)
	}
	return ans
}

func TestLinearRadicalEllipticParametric(t *testing.T) {
	for _, in := range []string{
		"(A+B*x)/(sqrt(c+d*x)*sqrt(e+f*x)*sqrt(g+h*x))",
		"sqrt(c+d*x)*sqrt(e+f*x)*sqrt(g+h*x)/(a+b*x)",
		"1/(sqrt(a+b*x)*sqrt(c+d*x)*sqrt(e+f*x)*sqrt(g+h*x))",
		"(A+B*x+C*x^2)/((a+b*x)^(7/2)*sqrt(c+d*x)*sqrt(e+f*x))",
		"(A+C*x^2)/((a+b*x)^2*sqrt(c+d*x)*sqrt(e+f*x)*sqrt(g+h*x))",
		"(A+B*x)/(sqrt(a+b*x)*sqrt(c+b*(-1+c)*x/a)*sqrt(e+b*(-1+e)*x/a))",
		// radicals written over a quadratic or a quotient
		"1/((a+b*x)*sqrt(c+d*x)*sqrt(1-f^2*x^2))",
		"1/(sqrt(3-x)*sqrt(x^2-5))",
		"1/(sqrt(4-x)*sqrt((5-x)*(-3+x)))",
		"sqrt(-1+1/x)*sqrt(1/x)*sqrt(x)/sqrt(1+x)",
		// variations outside the corpus
		"x^2*(p+q*x)/(sqrt(a+x)*sqrt(b+x)*sqrt(c+x))",
	} {
		t.Run(in, func(t *testing.T) { lrRouteCertifies(t, in) })
	}
}

// One end-to-end run with the aliased parameter name e through the whole pipeline (slow upstream).
func TestLinearRadicalEllipticEndToEndParametric(t *testing.T) {
	if os.Getenv("BL_SLOW_TESTS") == "" {
		t.Skip("BL_SLOW_TESTS not set")
	}
	lrEndToEnd(t, "sqrt(c+d*x)*sqrt(e+f*x)*sqrt(g+h*x)/(a+b*x)", []string{"a", "b", "c", "d", "e", "f", "g", "h"})
}

// ---- negative tests ----

func TestLinearRadicalEllipticTamperedAnswerRefuted(t *testing.T) {
	in := "sqrt(2-3*x)*sqrt(-5+2*x)*sqrt(1+4*x)/(7+5*x)"
	ans, ok := integrateLinRadForTest(in)
	if !ok {
		t.Fatal("route declined")
	}
	if !verifyHypergeometricAnswerByComplexAD(in, ans, "x").Certifies() {
		t.Fatalf("honest answer not certified: %s", ans)
	}
	tampered := "(11/10)*(" + ans + ")"
	if verifyHypergeometricAnswerByComplexAD(in, tampered, "x").Certifies() {
		t.Fatal("tampered answer certified")
	}
}

func TestLinearRadicalEllipticDeclinesOutsideClass(t *testing.T) {
	for _, in := range []string{
		"sqrt(1+x)*sqrt(2+x)", // genus 0
		"1/(sqrt(1+x)*sqrt(2+x)*sqrt(3+x)*sqrt(4+x)*sqrt(5+x))", // genus 2
		"sqrt(1+x)*sqrt(2+x)*sqrt(3+x)*sin(x)",
		"(1+x^2)^(-1)/(sqrt(1+x)*sqrt(2+x)*sqrt(3+x))", // irreducible quadratic pole
	} {
		if _, ok := integrateLinRadForTest(in); ok {
			t.Errorf("%s: should decline", in)
		}
	}
}

// ---- helpers ----

func integrateLinRadForTest(in string) (string, bool) {
	parsed, errs := parser.Parse(in)
	if len(errs) > 0 || parsed == nil {
		return "", false
	}
	return linearRadicalEllipticAnswer(parsed, "x", nil, 0)
}

// lrEvalDifference is F(hi) - F(lo) of an answer string, evaluated with cdEval.
func lrEvalDifference(t *testing.T, ans string, lo, hi float64) complex128 {
	t.Helper()
	parsed, errs := parser.Parse(ans)
	if len(errs) > 0 {
		t.Fatalf("answer does not parse: %v", errs)
	}
	at := func(x float64) complex128 {
		v, err := cdEval(parsed, "x", map[string]complex128{"x": complex(x, 0)})
		if err != nil {
			t.Fatalf("eval at %v: %v", x, err)
		}
		return v.v
	}
	return at(hi) - at(lo)
}

// The derivative must match on every real interval where the integrand is defined (the four linear
// factors change sign at their roots): the real-axis check samples both sides of every critical point.
func TestLinearRadicalEllipticRealAxis(t *testing.T) {
	for _, in := range []string{
		"sqrt(2-3*x)*sqrt(-5+2*x)*sqrt(1+4*x)/(7+5*x)",
		"(7+5*x)^(3/2)/(sqrt(2-3*x)*sqrt(-5+2*x)*sqrt(1+4*x))",
		"1/(sqrt(4-x)*sqrt((5-x)*(-3+x)))",
		"x^2/(sqrt(1-x)*sqrt(2-x)*sqrt(3-x))",
	} {
		ans := lrRouteCertifies(t, in)
		if ok, why := lpRealAxisAccept(in, ans, "x"); !ok && why != lpNoRealSample {
			t.Errorf("%s: real-axis check refuted: %s", in, why)
		}
	}
}

// ---- pre-core entry (integrate_linrad_elliptic_precore.go) ----

func lrPreCoreShape(in string) bool {
	parsed, errs := parser.Parse(in)
	if len(errs) > 0 || parsed == nil {
		return false
	}
	return linearRadicalEllipticPreCoreShape(parsed, "x")
}

// The nine RUBI rows that timed out in the exact core (1.1.1.2 Parametric 32, 57, 69, 71; 1.1.1.5 Parametric
// 3, 17, 18, 19, 28) are entered before the core and answered with a certified elliptic answer.
func TestLinearRadicalEllipticPreCoreRows(t *testing.T) {
	for _, in := range []string{
		"(A+B*x)/(sqrt(a+b*x)*sqrt(c+b*(-1+c)*x/a)*sqrt(e+b*(-1+e)*x/a))",
		"sqrt(c+d*x)/((a+b*x)*sqrt(e+f*x)*sqrt(g+h*x))",
		"1/((a+b*x)*sqrt(c+d*x)*sqrt(e+f*x)*sqrt(g+h*x))",
		"1/((a+b*x)*(c+d*x)^(5/2)*sqrt(e+f*x)*sqrt(g+h*x))",
		"(A+B*x)/((a+b*x)*sqrt(c+d*x)*sqrt(e+f*x)*sqrt(g+h*x))",
		"(a*b*B-a^2*C+b^2*B*x+b^2*C*x^2)/((a+b*x)*sqrt(c+d*x)*sqrt(e+f*x)*sqrt(g+h*x))",
		"(a*b*B-a^2*C+b^2*B*x+b^2*C*x^2)/((a+b*x)^2*sqrt(c+d*x)*sqrt(e+f*x)*sqrt(g+h*x))",
		"(a*b*B-a^2*C+b^2*B*x+b^2*C*x^2)/((a+b*x)^3*sqrt(c+d*x)*sqrt(e+f*x)*sqrt(g+h*x))",
		"(A+C*x^2)/((a+b*x)*sqrt(c+d*x)*sqrt(e+f*x)*sqrt(g+h*x))",
	} {
		t.Run(in, func(t *testing.T) {
			if !lrPreCoreShape(in) {
				t.Fatal("pre-core shape check declined")
			}
			lrRouteCertifies(t, in)
			parsed, _ := parser.Parse(in)
			res, err := IntegrateStringWithParams(in, "x", extractSymbolicParams(parsed, "x"))
			if err != nil || !strings.Contains(res, "elliptic_") {
				t.Fatalf("pipeline: %v %s", err, res)
			}
			if ver := verifyHypergeometricAnswerByComplexAD(in, res, "x"); !ver.Certifies() {
				t.Fatalf("pipeline answer not certified: %s", ver.Details)
			}
		})
	}
}

// Shapes the entry must NOT take: numeric rows (today's order), four radicals, a pole whose coefficients are also
// in a radical (a possible torsion point), two pole factors, and an elementary integrand whose reduction has no
// F, E or Pi term (the derivative of sqrt(Q)).
func TestLinearRadicalEllipticPreCoreDeclines(t *testing.T) {
	for _, in := range []string{
		"sqrt(2-3*x)*sqrt(-5+2*x)*sqrt(1+4*x)/(7+5*x)",
		"1/(sqrt(a+b*x)*sqrt(c+d*x)*sqrt(e+f*x)*sqrt(g+h*x))",
		"1/((a+b*x)*sqrt(a+c*x)*sqrt(d+e*x)*sqrt(f+g*x))",
		"1/((a+b*x)*(c+d*x)*sqrt(e+f*x)*sqrt(g+h*x)*sqrt(k+m*x))",
		"1/((a+b*x)*sqrt(c+b*x)*sqrt(e+f*x)*sqrt(g+h*x))",
		"(d*(e+f*x)*(g+h*x)+f*(c+d*x)*(g+h*x)+h*(c+d*x)*(e+f*x))/(2*sqrt(c+d*x)*sqrt(e+f*x)*sqrt(g+h*x))",
	} {
		if lrPreCoreShape(in) {
			t.Errorf("%s: pre-core entry must decline", in)
		}
	}
}
