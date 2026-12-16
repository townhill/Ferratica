package polynomial

import (
	"math"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/parser"
)

// Tests of the two-radical trigonometric elliptic route (integrate_trig_elliptic_tworad.go).

func tworadExpr(family, phase string) string { return strings.ReplaceAll(family, "%s", phase) }

// tworadRun runs the route as the fallback does (both assignments of the branch points) and returns the
// first answer the complex-AD certificate confirms.
func tworadRun(t *testing.T, expr string, params []string) (string, bool) {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse %s: %v", expr, errs)
	}
	parsed = tworadRewriteEven(parsed)
	var fallback string
	for assignment := 0; assignment < tworadAssignments; assignment++ {
		ans, ok := tworadAnswer(parsed, "x", params, nil, assignment)
		if !ok || !verifyHypergeometricAnswerByComplexAD(expr, ans, "x").Certifies() {
			continue
		}
		if okReal, why := lpRealAxisAccept(expr, ans, "x"); okReal {
			return ans, true
		} else if why == lpNoRealSample && fallback == "" {
			fallback = ans
		}
	}
	return fallback, fallback != ""
}

type tworadSet struct {
	name       string
	a, b, c, d float64
}

var tworadSets = []tworadSet{
	{"both radicands positive", 3, 1, 2, 0.5},
	{"a+b sin changes sign", 1, 2, 3, 1},
	{"negative d", 3, 1, 2, -0.5},
	{"both radicands positive, other ratio", 2, 1, 5, 2},
	{"negative b and d", 4, -1, 2, -0.5},
}

func (s tworadSet) env(phase string) map[string]complex128 {
	env := map[string]complex128{"a": complex(s.a, 0), "b": complex(s.b, 0), "c": complex(s.c, 0), "d": complex(s.d, 0), "f": 1, "h": 0.7, "g": 1.5, "A": 0.8, "B": 0.6}
	if phase == "e" {
		env["e"] = complex(math.E, 0)
	}
	return env
}

// tworadRealAxisWorst is the worst residual of d/dx answer - integrand over real samples covering two
// periods of u (both sides of every turning point), and the number of evaluable samples.
func tworadRealAxisWorst(t *testing.T, expr, answer string, env map[string]complex128) (float64, int) {
	t.Helper()
	worst, n := 0.0, 0
	for i := 0; i <= 300; i++ {
		x := -0.37 + 4*math.Pi*float64(i)/300
		v, err := verifyByComplexADAtRealAxis(answer, expr, "x", env, []complex128{complex(x, 0)})
		if err != nil {
			t.Fatalf("real-axis check: %v", err)
		}
		if v.checked == 0 {
			continue
		}
		n += v.checked
		if v.worst > worst {
			worst = v.worst
		}
	}
	return worst, n
}

func tworadCheckFamily(t *testing.T, fam, phase string, params []string) {
	t.Helper()
	expr := tworadExpr(fam, phase)
	ans, ok := tworadRun(t, expr, params)
	if !ok {
		t.Fatalf("%s: not answered", expr)
	}
	if !containsNamedSpecialFunction(ans) {
		t.Fatalf("%s: answer names no special function: %.120s", expr, ans)
	}
	// Where w = Mobius(sin u) > 1 on the real axis the amplitude arcsin(sqrt(w)) has real part pi/2, a line the
	// elliptic_f evaluator declines (special_function_dilog_elliptic.go: c^2 on Carlson's cut), so such a
	// parameter set has no evaluable real sample; at least one set per family must be evaluable.
	evaluable := 0
	for _, ps := range tworadSets {
		worst, n := tworadRealAxisWorst(t, expr, ans, ps.env(phase))
		if n == 0 {
			t.Logf("%s [%s]: no evaluable real sample (evaluator gap at Re phi = pi/2)", expr, ps.name)
			continue
		}
		evaluable++
		if worst > 1e-6 {
			t.Errorf("%s [%s, phase %s]: real-axis residual %.3g over %d samples", expr, ps.name, phase, worst, n)
		}
	}
	if evaluable == 0 {
		t.Fatalf("%s: no parameter set had an evaluable real sample", expr)
	}
}

var tworadPlain = []string{"a", "b", "c", "d", "f"}

func TestTworadBasicRealAxisPhaseH(t *testing.T) {
	tworadCheckFamily(t, "(a+b*sin(%s+f*x))^(1/2)*(c+d*sin(%s+f*x))^(1/2)", "h", append([]string{"h"}, tworadPlain...))
	tworadCheckFamily(t, "1/((a+b*sin(%s+f*x))^(1/2)*(c+d*sin(%s+f*x))^(1/2))", "h", append([]string{"h"}, tworadPlain...))
}

func TestTworadBasicRealAxisPhaseE(t *testing.T) {
	tworadCheckFamily(t, "(a+b*sin(%s+f*x))^(1/2)*(c+d*sin(%s+f*x))^(1/2)", "e", append([]string{"e"}, tworadPlain...))
	tworadCheckFamily(t, "1/((a+b*sin(%s+f*x))^(1/2)*(c+d*sin(%s+f*x))^(1/2))", "e", append([]string{"e"}, tworadPlain...))
}

func TestTworadHigherPowersAndPoles(t *testing.T) {
	tworadCheckFamily(t, "(a+b*sin(%s+f*x))^(3/2)/(c+d*sin(%s+f*x))^(1/2)", "h", append([]string{"h"}, tworadPlain...))
	tworadCheckFamily(t, "(c+d*sin(%s+f*x))^(1/2)/(a+b*sin(%s+f*x))^(3/2)", "e", append([]string{"e"}, tworadPlain...))
}

func TestTworadDegenerateSecondRadicalAndCscAndNumerator(t *testing.T) {
	tworadCheckFamily(t, "sqrt(a+b*sin(%s+f*x))*sqrt(c+d*sin(%s+f*x))/sin(%s+f*x)", "h", append([]string{"h"}, tworadPlain...))
	tworadCheckFamily(t, "sec(%s+f*x)^2*(a+b*sin(%s+f*x))^(1/2)/sqrt(d*sin(%s+f*x))", "e", []string{"e", "a", "b", "d", "f"})
	tworadCheckFamily(t, "(A+B*sin(%s+f*x))/((a+b*sin(%s+f*x))^(3/2)*(c+d*sin(%s+f*x))^(1/2))", "h", append([]string{"h", "A", "B"}, tworadPlain...))
}

// The antiderivative is a true antiderivative on a stretch without turning point: its increase over
// t in (0.1, 0.9) (u in (0.1, 1.1)) equals the quadrature of the integrand.
func TestTworadValueAgainstQuadrature(t *testing.T) {
	expr := "(a+b*sin(h+f*x))^(1/2)*(c+d*sin(h+f*x))^(1/2)"
	params := []string{"h", "a", "b", "c", "d", "f"}
	ans, ok := tworadRun(t, expr, params)
	if !ok {
		t.Fatal("not answered")
	}
	env := tworadSets[0].env("h")
	env["h"] = 0
	val := func(src string, x float64) complex128 {
		ast, _ := parser.Parse(src)
		e := map[string]complex128{cdTinyConstantsKey: 0, cdRealAxisKey: 0}
		for k, v := range env {
			e[k] = v
		}
		e["x"] = cdSnapRealAxis(complex(x, 0))
		v, err := cdEval(ast, "x", e)
		if err != nil {
			t.Fatalf("eval %s at %v: %v", src, x, err)
		}
		return v.v
	}
	lo, hi, n := 0.1, 1.1, 2000
	h := (hi - lo) / float64(n)
	sum := val(expr, lo) + val(expr, hi)
	for i := 1; i < n; i++ {
		w := 2.0
		if i%2 == 1 {
			w = 4
		}
		sum += complex(w, 0) * val(expr, lo+h*float64(i))
	}
	quad := sum * complex(h/3, 0)
	got := val(ans, hi) - val(ans, lo)
	if cmplx.Abs(got-quad) > 1e-6*(1+cmplx.Abs(quad)) {
		t.Fatalf("increase of the answer %v, quadrature %v", got, quad)
	}
}

// The Mobius identities of the file comment: m, and E^2 = Yw^2 rho^2 / Q constant in t.
func TestTworadMobiusIdentities(t *testing.T) {
	for _, c := range [][2]float64{{-3, -4}, {2.5, -0.4}, {0.3, 7}} {
		e0, einf := c[0], c[1]
		alpha, beta := 1-e0, 1-einf
		m := (1 + einf) * (1 - e0) / ((1 + e0) * (1 - einf))
		w := func(x float64) float64 { return beta * (x - e0) / (alpha * (x - einf)) }
		if math.Abs(w(e0)) > 1e-12 || math.Abs(w(1)-1) > 1e-12 || math.Abs(m*w(-1)-1) > 1e-12 {
			t.Fatalf("Mobius images wrong for %v: w(e0)=%v w(1)=%v m w(-1)=%v", c, w(e0), w(1), m*w(-1))
		}
		var first float64
		for i, x := range []float64{0.2, -0.5, 0.9, 3.3, -7.1} {
			wx := w(x)
			yw2 := wx * (1 - wx) * (1 - m*wx)
			q := (1 - x*x) * (x - e0) * (x - einf)
			rho := (x - einf) * (x - einf)
			e2 := yw2 * rho * rho / q
			if i == 0 {
				first = e2
			} else if math.Abs(e2-first) > 1e-9*math.Abs(first) {
				t.Fatalf("E^2 not constant: %v vs %v at x=%v for %v", e2, first, x, c)
			}
		}
	}
}

func TestTworadTamperedAnswerIsRefuted(t *testing.T) {
	expr := "(a+b*sin(h+f*x))^(1/2)*(c+d*sin(h+f*x))^(1/2)"
	ans, ok := tworadRun(t, expr, []string{"h", "a", "b", "c", "d", "f"})
	if !ok {
		t.Fatal("not answered")
	}
	tampered := "11/10*(" + ans + ")"
	if verifyHypergeometricAnswerByComplexAD(expr, tampered, "x").Certifies() {
		t.Fatal("a tampered answer (times 11/10) was certified")
	}
}

func TestTworadDeclinesOutsideTheClass(t *testing.T) {
	for _, expr := range []string{
		"sqrt(a+b*sin(h+f*x))*sqrt(c+d*sin(h+f*x))*sqrt(g+A*sin(h+f*x))", // three radicals
		"sqrt(a+b*sin(h+f*x))*sqrt(c+d*cos(h+f*x))",                      // mixed sine and cosine radicals
		"cos(h+f*x)*sqrt(a+b*sin(h+f*x))*sqrt(c+d*sin(h+f*x))",           // odd cos: not a differential on the quartic
		"sqrt(a+b*sin(h+f*x))*sqrt(a+b*sin(h+f*x))*sin(h+f*x)",           // one root twice
		"sqrt(a+b*sin(h+f*x))*sqrt(1+sin(h+f*x))",                        // root at -1: genus 0
	} {
		parsed, errs := parser.Parse(expr)
		if len(errs) > 0 {
			t.Fatalf("parse %s: %v", expr, errs)
		}
		parsed = tworadRewriteEven(parsed)
		if tworadShape(parsed, "x") {
			for assignment := 0; assignment < tworadAssignments; assignment++ {
				if ans, ok := tworadAnswer(parsed, "x", []string{"h", "a", "b", "c", "d", "f", "g", "A"}, nil, assignment); ok {
					t.Errorf("%s: answered outside the class: %.100s", expr, ans)
				}
			}
		}
	}
}

func TestTworadEndToEndThroughThePipeline(t *testing.T) {
	for _, phase := range []string{"h", "e"} {
		expr := tworadExpr("1/((a+b*sin(%s+f*x))^(1/2)*(c+d*sin(%s+f*x))^(1/2))", phase)
		res, err := IntegrateStringWithParams(expr, "x", append([]string{phase}, tworadPlain...))
		if err != nil {
			t.Fatal(err)
		}
		if !specialAnswerCertifies(expr, res) {
			t.Fatalf("phase %s: not certified: %.200s", phase, res)
		}
	}
}
