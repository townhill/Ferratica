package polynomial

import (
	"fmt"
	"os"
	"strings"
	"sync"
	"testing"

	"ferratica/parser"
)

func ellipticTestParams(expr string) []string {
	parsed, _ := parser.Parse(expr)
	return extractSymbolicParams(parsed, "x")
}

// ellipticRoute runs only the route (not the whole pipeline) and checks the answer against the integrand.
func ellipticRoute(t *testing.T, expr string) string {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", expr, errs)
	}
	answer, ok := ellipticRun(parsed, "x", ellipticTestParams(expr), nil)
	if !ok {
		t.Fatalf("route declined %q", expr)
	}
	if _, perr := parser.Parse(answer); len(perr) > 0 {
		t.Fatalf("answer of %q does not parse: %s", expr, answer)
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, "x")
	if !ver.Certifies() {
		t.Fatalf("answer of %q not certified: %s (%s)", expr, answer, ver.Details)
	}
	return answer
}

func TestTrigEllipticAlgebraIdentities(t *testing.T) {
	for _, mode := range []ellipticMode{ellipticModeCos, ellipticModeSin, ellipticModeSq} {
		cx := newEkCtx()
		ev := &ellipticEval{cx: cx, variable: "x", mode: mode}
		s, _ := ev.trigElement("sin")
		c, _ := ev.trigElement("cos")
		ss, _ := algMul(cx, s, s)
		cc, _ := algMul(cx, c, c)
		sum, _ := algAdd(cx, ss, cc)
		for i := range sum {
			want := ekwZero()
			if i == 0 {
				want = ekwOne()
			}
			if !ekwEq(cx, sum[i], want) {
				t.Fatalf("mode %d: sin^2+cos^2 != 1 in component %d", mode, i)
			}
		}
		tan, _ := ev.trigElement("tan")
		cot, _ := ev.trigElement("cot")
		prod, _ := algMul(cx, tan, cot)
		if !ekwEq(cx, prod[0], ekwOne()) || !prod[1].isZero() || !prod[2].isZero() || !prod[3].isZero() {
			t.Fatalf("mode %d: tan*cot != 1", mode)
		}
	}
}

func TestTrigEllipticRouteFamilies(t *testing.T) {
	cases := []string{
		"sqrt(sin(x))",
		"sin(b*x)^(5/2)",
		"1/sin(b*x)^(3/2)",
		"1/sqrt(cos(x))",
		"(e*cos(c+d*x))^(5/2)*(a+a*sin(c+d*x))^0",
		"sqrt(a+b*sin(x))",
		"1/sqrt(a+b*cos(x))",
		"(a+b*sin(x))^(3/2)",
		"cos(x)^2*sqrt(a+b*sin(x))",
		"sec(x)^2*sqrt(a+b*cos(x))",
		"csc(e+f*x)^2*sqrt(a+b*sin(e+f*x))",
		"csc(e+f*x)^2*sqrt(d*csc(e+f*x))",
		"sqrt(a+b*sin(x)^2)",
		"1/sqrt(a+b*sin(x)^2)",
		"sin(x)^4*sqrt(a+b*sin(x)^2)",
		"tan(x)^2/sqrt(a+b*sin(x)^2)",
		// two radicals whose product is linear in sin(2u): the shifted mode, phi = u - pi/4
		"sqrt(sin(x)*cos(x))",
		"(g*cos(x))^(5/2)*sqrt(d*sin(x))",
		"(c*sin(x))^(5/2)/(d*cos(x))^(3/2)",
		"1/(sqrt(d*cos(a+b*x))*sqrt(c*sin(a+b*x)))",
		// not in the RUBI corpus
		"(sin(3*x+1)*cos(3*x+1))^(3/2)",
		"sin(2*x+1)^(7/2)",
		"cos(3*x)^2*(2+5*cos(3*x))^(1/2)",
		"cot(x)^2/sqrt(a+b*cos(x))",
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			ellipticRoute(t, expr)
		})
	}
}

func TestTrigEllipticEndToEnd(t *testing.T) {
	for _, expr := range []string{"sqrt(sin(x))", "sin(b*x)^(5/2)"} {
		res, err := IntegrateStringWithParams(expr, "x", ellipticTestParams(expr))
		if err != nil {
			t.Fatalf("%q: %v", expr, err)
		}
		if !strings.Contains(res, "elliptic_") {
			t.Fatalf("%q: want an elliptic answer, got %q", expr, res)
		}
	}
}

func TestTrigEllipticTamperedAnswerRefuted(t *testing.T) {
	for _, expr := range []string{"1/sqrt(a+b*cos(x))", "sqrt(a+b*sin(x)^2)"} {
		answer := ellipticRoute(t, expr)
		tampered := "(11/10)*(" + answer + ")"
		if verifyHypergeometricAnswerByComplexAD(expr, tampered, "x").Certifies() {
			t.Fatalf("tampered answer of %q was certified", expr)
		}
	}
}

func TestTrigEllipticDeclinesOutsideTheClass(t *testing.T) {
	for _, expr := range []string{
		"sqrt(a+b*sin(x))*sqrt(c+d*sin(x))", // two radicals of genus one
		"sqrt(1+sin(x)^2)/(2+sin(x)^6)",     // an irreducible factor of degree 3 in w: not handled
		"sqrt(a+b*sin(x))*sin(2*x)^2*cos(x/2)",
		"sin(x)^2+cos(x)",
		"sqrt(x)*sin(x)",
		"(g*cos(x))^(3/2)*sqrt(d*sin(x))", // only odd components: elementary, never this route
	} {
		parsed, errs := parser.Parse(expr)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		if ans, ok := ellipticRun(parsed, "x", ellipticTestParams(expr), nil); ok {
			t.Fatalf("%q should be declined, got %s", expr, ans)
		}
	}
}

// Poles of the even part off {0, 1, 1/m}: K-rational ones (Pi(nu) with nu = 1/w0 in Q(parameters)) and
// unsplit quadratic factors (two Pi terms at conjugate nu over K(sqrt(disc)), possibly complex).
func TestTrigEllipticPiFamilies(t *testing.T) {
	for _, expr := range []string{
		"sqrt(a+b*sin(x))/(c+d*sin(x))",
		"1/((a+b*sin(x))*sqrt(c+d*sin(x)))",
		"sqrt(a+b*cos(x))/(c+d*cos(x))",
		"sqrt(cos(x))/(3+cos(x))",
		"1/((3+cos(x))*sqrt(2+cos(x)))",
		"(a+b*sin(x))^(3/2)/(c+d*sin(x))^2",
		// unsplit quadratic factors in w = sin(u)^2: real nu, complex conjugate nu, parametric nu
		"sqrt(1+sin(x)^2)/(sin(x)^4-2)",
		"sqrt(1+sin(x)^2)/(2+sin(x)^4)",
		"1/((a+b*sin(x)^4)*sqrt(c+d*sin(x)^2))",
		"sqrt(1+sin(x)^2)/(sin(x)^2-3)^2",
	} {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			answer := ellipticRoute(t, expr)
			if !strings.Contains(answer, "elliptic_pi") {
				t.Fatalf("want a Pi term in %s", answer)
			}
		})
	}
}

func TestTrigEllipticPiTamperedAnswerRefuted(t *testing.T) {
	for _, expr := range []string{"sqrt(a+b*sin(x))/(c+d*sin(x))", "sqrt(1+sin(x)^2)/(2+sin(x)^4)"} {
		answer := ellipticRoute(t, expr)
		if verifyHypergeometricAnswerByComplexAD(expr, "(11/10)*("+answer+")", "x").Certifies() {
			t.Fatalf("tampered answer of %q was certified", expr)
		}
	}
}

// A quadratic pole next to the component odd in S C: the elementary part is integrated over z = sqrt(1 - m w)
// by quadOddElementary (integrate_trig_elliptic_cosroot.go). This shape was a decline before batch 22 round
// 2; the answer must certify, and a tampered one must not.
func TestTrigEllipticAnswersQuadraticPoleWithOddPart(t *testing.T) {
	expr := "sqrt(e*cos(c+d*x))/(a+b*sin(c+d*x))"
	answer := ellipticRoute(t, expr) // certified
	if verifyHypergeometricAnswerByComplexAD(expr, "(11/10)*("+answer+")", "x").Certifies() {
		t.Fatalf("tampered answer of %q was certified", expr)
	}
}

// The route keeps no process-global state: the same integrands from many goroutines at once must give
// exactly the answer of a serial call, which is certified. Run with -race.
func TestTrigEllipticConcurrentCallsAgreeWithSerial(t *testing.T) {
	exprs := []string{
		"sqrt(sin(x))",
		"1/sqrt(a+b*cos(x))",
		"cos(x)^2*sqrt(a+b*sin(x))",
		"sqrt(a+b*sin(x))/(c+d*sin(x))",
		"sqrt(1+sin(x)^2)/(2+sin(x)^4)",
		"(c*sin(x))^(5/2)/(d*cos(x))^(3/2)",
	}
	want := make([]string, len(exprs))
	for i, expr := range exprs {
		want[i] = ellipticRoute(t, expr) // certified, serial
	}
	const goroutines = 8
	results := make([][]string, goroutines)
	var wg sync.WaitGroup
	for g := 0; g < goroutines; g++ {
		g := g
		results[g] = make([]string, len(exprs))
		wg.Add(1)
		go func() {
			defer wg.Done()
			for k := range exprs {
				i := (k + g) % len(exprs) // each goroutine starts elsewhere
				parsed, _ := parser.Parse(exprs[i])
				ans, ok := ellipticRun(parsed, "x", ellipticTestParams(exprs[i]), nil)
				if !ok {
					ans = "DECLINED"
				}
				results[g][i] = ans
			}
		}()
	}
	wg.Wait()
	for g := range results {
		for i := range exprs {
			if results[g][i] != want[i] {
				t.Errorf("goroutine %d, %q: %q, serial %q", g, exprs[i], results[g][i], want[i])
			}
		}
	}
}

// The work meter is deterministic and these sample families stay at least 4x below the limit. That is not
// true of every answered row: see the measurements at ellipticWorkLimit.
func TestTrigEllipticWorkIsDeterministicWithHeadroom(t *testing.T) {
	for _, expr := range []string{
		"sqrt(a+b*sin(x))/(c+d*sin(x))", "(a+b*sin(x))^(3/2)/(c+d*sin(x))^2", "sqrt(1+sin(x)^2)/(sin(x)^4-2)",
		"1/((a+b*sin(x)^4)*sqrt(c+d*sin(x)^2))",
	} {
		parsed, _ := parser.Parse(expr)
		_, ok, w1 := ellipticAnswerStats(parsed, "x", ellipticTestParams(expr), nil)
		_, _, w2 := ellipticAnswerStats(parsed, "x", ellipticTestParams(expr), nil)
		if !ok || w1 != w2 {
			t.Errorf("%q: ok=%v work %d then %d", expr, ok, w1, w2)
		}
		if w1*4 > ellipticWorkLimit {
			t.Errorf("%q: work %d leaves less than 4x headroom under %d", expr, w1, ellipticWorkLimit)
		}
	}
}

// RUBI 4.1.2.2 :1425-:1428 (BL_SLOW_TESTS=1, minutes): (g cos)^(5/2)/((d sin)^(n/2) (a+b sin)) for n = 5, 7, 9, 11.
// The shifted mode needs 2196198 units for n = 9 and 2230378 for n = 11, which exhausted the former limit of
// 2000000; every member of the family is now answered in elliptic form, with a verified certificate.
func TestTrigEllipticAnswersRubiSine4122UnderTheWorkLimit(t *testing.T) {
	if os.Getenv("BL_SLOW_TESTS") != "1" {
		t.Skip("set BL_SLOW_TESTS=1")
	}
	for _, n := range []int{5, 7, 9, 11} {
		expr := fmt.Sprintf("(g*cos(e+f*x))^(5/2)/((d*sin(e+f*x))^(%d/2)*(a+b*sin(e+f*x)))", n)
		opts := &IntegrateOptions{Params: []string{"a", "b", "d", "e", "f", "g"}, AllowSplit: true, AllowHeuristics: true, Verify: true}
		out, err := IntegrateExpr(expr, "x", opts)
		if err != nil || out == nil || out.Status != IntegrationStatusSuccess {
			t.Fatalf("%q: %v %+v", expr, err, out)
		}
		if !strings.Contains(out.Formatted, "elliptic_") {
			t.Errorf("%q: not an elliptic answer: %s", expr, out.Formatted)
		}
		if out.Certificate == nil || !out.Certificate.Verified {
			t.Errorf("%q: answer not certified", expr)
		}
	}
}
