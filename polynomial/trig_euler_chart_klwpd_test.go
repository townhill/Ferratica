package polynomial

import (
	"math/big"
	"math/cmplx"
	"strings"
	"testing"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

// Ferratica-klwpd: the EULER chart w = exp(i*theta) (integrate_trig_euler_chart.go).
//
// RUBI 4.3.1.2 / 4.3.2.1 / 4.3.3 integrands such as sec(c+d*x)*sqrt(a+i*a*tan(c+d*x)) carry the imaginary
// unit and a radical of a trig function of one argument. Over Q(i) the field builder's tower for them is a
// compositum / elliptic-looking curve and the exact core declined ("Non-elementary integral"). With
// w = exp(i*theta) they are radicals of rational functions of w (Bronstein, Symbolic Integration I,
// section 3.2 Lemma 3.2.2 and section 5.10). Three kinds of check:
//   - the image identity F(x) = h(w) * i * beta * w at complex points (independent of any integrator);
//   - the public API on every RUBI row: elementary, equivalent to RUBI's answer (RubiResultEquivalent),
//     a both-sign complex numeric Match, and a tampered copy that is not accepted;
//   - the route itself: it accepts what it should and DECLINES (never a verdict) what it should not.

type eulerChartRow struct {
	expr   string
	params []string
	// rubi is RUBI's own answer when one is recorded (the answer is then compared with RubiResultEquivalent);
	// rows without one are checked by the numeric verifier the route itself uses.
	rubi string
}

var eulerChartRows = []eulerChartRow{
	{expr: "sec(c+d*x)*sqrt(a+i*a*tan(c+d*x))", params: []string{"a", "c", "d"},
		rubi: "2*i*a*sec(c+d*x)/(d*sqrt(a+i*a*tan(c+d*x)))"},
	{expr: "sec(c+d*x)^3*sqrt(a+i*a*tan(c+d*x))", params: []string{"a", "c", "d"},
		rubi: "2/5*i*a*sec(c+d*x)^3/(d*sqrt(a+i*a*tan(c+d*x)))+8/15*i*a^2*sec(c+d*x)^3/(d*(a+i*a*tan(c+d*x))^(3/2))"},
	{expr: "cos(c+d*x)*sqrt(a+i*a*tan(c+d*x))", params: []string{"a", "c", "d"},
		rubi: "i*atanh(sec(c+d*x)*sqrt(a)/(sqrt(2)*sqrt(a+i*a*tan(c+d*x))))*sqrt(a)/(d*sqrt(2))-i*cos(c+d*x)*sqrt(a+i*a*tan(c+d*x))/d"},
	{expr: "sec(c+d*x)/sqrt(a+i*a*tan(c+d*x))", params: []string{"a", "c", "d"},
		rubi: "i*atanh(sec(c+d*x)*sqrt(a)/(sqrt(2)*sqrt(a+i*a*tan(c+d*x))))*sqrt(2)/(d*sqrt(a))"},
	{expr: "sec(c+d*x)*(a+i*a*tan(c+d*x))^(3/2)", params: []string{"a", "c", "d"},
		rubi: "8/3*i*a^2*sec(c+d*x)/(d*sqrt(a+i*a*tan(c+d*x)))+2/3*i*a*sec(c+d*x)*sqrt(a+i*a*tan(c+d*x))/d"},
	{expr: "cos(c+d*x)^2*sqrt(a+i*a*tan(c+d*x))", params: []string{"a", "c", "d"},
		rubi: "-3/4*i*atanh(sqrt(a+i*a*tan(c+d*x))/(sqrt(2)*sqrt(a)))*sqrt(a)/(d*sqrt(2))+3/4*i*a/(d*sqrt(a+i*a*tan(c+d*x)))-1/2*i*a^2/(d*sqrt(a+i*a*tan(c+d*x))*(a-i*a*tan(c+d*x)))"},
	{expr: "cos(c+d*x)^4*(a+i*a*tan(c+d*x))^(3/2)", params: []string{"a", "c", "d"},
		rubi: "-15/32*i*a^(3/2)*atanh(sqrt(a+i*a*tan(c+d*x))/(sqrt(2)*sqrt(a)))/(d*sqrt(2))+15/32*i*a^2/(d*sqrt(a+i*a*tan(c+d*x)))-1/4*i*a^4/(d*sqrt(a+i*a*tan(c+d*x))*(a-i*a*tan(c+d*x))^2)-5/16*i*a^3/(d*sqrt(a+i*a*tan(c+d*x))*(a-i*a*tan(c+d*x)))"},
	{expr: "cos(c+d*x)^2/sqrt(a+i*a*tan(c+d*x))", params: []string{"a", "c", "d"},
		rubi: "-5/8*i*atanh(sqrt(a+i*a*tan(c+d*x))/(sqrt(2)*sqrt(a)))/(d*sqrt(2)*sqrt(a))+5/8*i/(d*sqrt(a+i*a*tan(c+d*x)))+5/12*i*a/(d*(a+i*a*tan(c+d*x))^(3/2))-1/2*i*a^2/(d*(a-i*a*tan(c+d*x))*(a+i*a*tan(c+d*x))^(3/2))"},
	{expr: "cos(c+d*x)^3/(a+i*a*tan(c+d*x))^(3/2)", params: []string{"a", "c", "d"},
		rubi: "105/256*i*atanh(sec(c+d*x)*sqrt(a)/(sqrt(2)*sqrt(a+i*a*tan(c+d*x))))/(a^(3/2)*d*sqrt(2))+35/128*i*cos(c+d*x)/(a*d*sqrt(a+i*a*tan(c+d*x)))+3/16*i*cos(c+d*x)^3/(a*d*sqrt(a+i*a*tan(c+d*x)))-105/256*i*cos(c+d*x)*sqrt(a+i*a*tan(c+d*x))/(a^2*d)-7/32*i*cos(c+d*x)^3*sqrt(a+i*a*tan(c+d*x))/(a^2*d)+1/6*i*cos(c+d*x)^3/(d*(a+i*a*tan(c+d*x))^(3/2))"},
	{expr: "sec(c+d*x)^5/sqrt(a+i*a*tan(c+d*x))", params: []string{"a", "c", "d"},
		rubi: "8/35*i*a^2*sec(c+d*x)^5/(d*(a+i*a*tan(c+d*x))^(5/2))+2/7*i*a*sec(c+d*x)^5/(d*(a+i*a*tan(c+d*x))^(3/2))"},
	{expr: "cos(c+d*x)^3*sqrt(a+i*a*tan(c+d*x))", params: []string{"a", "c", "d"},
		rubi: "5/8*i*atanh(sec(c+d*x)*sqrt(a)/(sqrt(2)*sqrt(a+i*a*tan(c+d*x))))*sqrt(a)/(d*sqrt(2))+5/12*i*a*cos(c+d*x)/(d*sqrt(a+i*a*tan(c+d*x)))-5/8*i*cos(c+d*x)*sqrt(a+i*a*tan(c+d*x))/d-1/3*i*cos(c+d*x)^3*sqrt(a+i*a*tan(c+d*x))/d"},
	{expr: "cos(c+d*x)^4*sqrt(a+i*a*tan(c+d*x))", params: []string{"a", "c", "d"},
		rubi: "-35/64*i*atanh(sqrt(a+i*a*tan(c+d*x))/(sqrt(2)*sqrt(a)))*sqrt(a)/(d*sqrt(2))+35/64*i*a/(d*sqrt(a+i*a*tan(c+d*x)))+35/96*i*a^2/(d*(a+i*a*tan(c+d*x))^(3/2))-1/4*i*a^4/(d*(a-i*a*tan(c+d*x))^2*(a+i*a*tan(c+d*x))^(3/2))-7/16*i*a^3/(d*(a-i*a*tan(c+d*x))*(a+i*a*tan(c+d*x))^(3/2))"},
	{expr: "sec(c+d*x)^5*sqrt(a+i*a*tan(c+d*x))", params: []string{"a", "c", "d"},
		rubi: "2/9*i*a*sec(c+d*x)^5/(d*sqrt(a+i*a*tan(c+d*x)))+64/315*i*a^3*sec(c+d*x)^5/(d*(a+i*a*tan(c+d*x))^(5/2))+16/63*i*a^2*sec(c+d*x)^5/(d*(a+i*a*tan(c+d*x))^(3/2))"},
	{expr: "cos(c+d*x)^2*(a+i*a*tan(c+d*x))^(3/2)", params: []string{"a", "c", "d"},
		rubi: "-1/2*i*a^(3/2)*atanh(sqrt(a+i*a*tan(c+d*x))/(sqrt(2)*sqrt(a)))/(d*sqrt(2))-1/2*i*a^2*sqrt(a+i*a*tan(c+d*x))/(d*(a-i*a*tan(c+d*x)))"},
	{expr: "cos(c+d*x)^6*(a+i*a*tan(c+d*x))^(3/2)", params: []string{"a", "c", "d"},
		rubi: "-105/256*i*a^(3/2)*atanh(sqrt(a+i*a*tan(c+d*x))/(sqrt(2)*sqrt(a)))/(d*sqrt(2))+105/256*i*a^2/(d*sqrt(a+i*a*tan(c+d*x)))+35/128*i*a^3/(d*(a+i*a*tan(c+d*x))^(3/2))-1/6*i*a^6/(d*(a-i*a*tan(c+d*x))^3*(a+i*a*tan(c+d*x))^(3/2))-3/16*i*a^5/(d*(a-i*a*tan(c+d*x))^2*(a+i*a*tan(c+d*x))^(3/2))-21/64*i*a^4/(d*(a-i*a*tan(c+d*x))*(a+i*a*tan(c+d*x))^(3/2))"},
	{expr: "sec(c+d*x)^7*sqrt(a+i*a*tan(c+d*x))", params: []string{"a", "c", "d"},
		rubi: "2/13*i*a*sec(c+d*x)^7/(d*sqrt(a+i*a*tan(c+d*x)))+256/3003*i*a^4*sec(c+d*x)^7/(d*(a+i*a*tan(c+d*x))^(7/2))+64/429*i*a^3*sec(c+d*x)^7/(d*(a+i*a*tan(c+d*x))^(5/2))+24/143*i*a^2*sec(c+d*x)^7/(d*(a+i*a*tan(c+d*x))^(3/2))"},
	{expr: "sqrt(a+i*a*tan(c+d*x))*tan(c+d*x)^4", params: []string{"a", "c", "d"},
		rubi: "-i*atanh(sqrt(a+i*a*tan(c+d*x))/(sqrt(2)*sqrt(a)))*sqrt(2)*sqrt(a)/d+8/35*i*sqrt(a+i*a*tan(c+d*x))/d-2/35*i*sqrt(a+i*a*tan(c+d*x))*tan(c+d*x)^2/d+2/7*sqrt(a+i*a*tan(c+d*x))*tan(c+d*x)^3/d+62/105*i*(a+i*a*tan(c+d*x))^(3/2)/(a*d)"},
	{expr: "tan(c+d*x)^3*(a+i*a*tan(c+d*x))^(3/2)", params: []string{"a", "c", "d"},
		rubi: "2*a^(3/2)*atanh(sqrt(a+i*a*tan(c+d*x))/(sqrt(2)*sqrt(a)))*sqrt(2)/d-64/35*a*sqrt(a+i*a*tan(c+d*x))/d+16/35*a*sqrt(a+i*a*tan(c+d*x))*tan(c+d*x)^2/d+2/7*i*a^2*tan(c+d*x)^3/(d*sqrt(a+i*a*tan(c+d*x)))-2/7*a^2*tan(c+d*x)^4/(d*sqrt(a+i*a*tan(c+d*x)))-76/105*(a+i*a*tan(c+d*x))^(3/2)/d"},
	// variations (no RUBI answer recorded): numeric slope and offset, a conjugate radicand (1 - i tan), an
	// imaginary constant factor, a quotient power, a cube root, cot/csc and a sine radicand
	{expr: "sec(2*x+1)*sqrt(3+3*i*tan(2*x+1))"},
	{expr: "cos(x)^2*sqrt(1+i*tan(x))"},
	{expr: "sec(c+d*x)/sqrt(a-i*a*tan(c+d*x))", params: []string{"a", "c", "d"}},
	{expr: "i*cos(c+d*x)*sqrt(a+i*a*tan(c+d*x))", params: []string{"a", "c", "d"}},
	{expr: "sec(c+d*x)^2/(1+i*tan(c+d*x))^(3/2)", params: []string{"c", "d"}},
	{expr: "csc(c+d*x)*sqrt(a+i*a*cot(c+d*x))", params: []string{"a", "c", "d"}},
	{expr: "sqrt(a+i*a*sin(c+d*x))*cos(c+d*x)", params: []string{"a", "c", "d"}},
	{expr: "(a+i*a*tan(c+d*x))^(1/3)*sec(c+d*x)^2", params: []string{"a", "c", "d"}},
	// a parameter named like the chart variable up to case (the chart variable must be renamed)
	{expr: "sec(c+d*x)*sqrt(W+i*W*tan(c+d*x))", params: []string{"W", "c", "d"}},
}

// TestTrigEulerChartRowsKlwpd integrates every row through the public string API. The answer must be
// elementary (not the Non-elementary verdict the compositum model gave), equal to RUBI's where one is
// recorded, and under the both-sign complex numeric verifier (i evaluated as sqrt(-1)) a Match against the
// integrand; a tampered copy must not be accepted (negative control).
func TestTrigEulerChartRowsKlwpd(t *testing.T) {
	for _, row := range eulerChartRows {
		row := row
		t.Run(row.expr, func(t *testing.T) {
			start := time.Now()
			got, err := IntegrateStringWithParams(row.expr, "x", row.params)
			elapsed := time.Since(start)
			t.Logf("%v answer=%.400s", elapsed.Round(time.Millisecond), got)
			if elapsed > 10*time.Second {
				t.Logf("SLOW: %v", elapsed)
			}
			if err != nil {
				t.Fatalf("IntegrateStringWithParams(%q): %v", row.expr, err)
			}
			if isNonElementaryOutputString(got) || strings.TrimSpace(got) == "" {
				t.Fatalf("%q printed %q, want an elementary antiderivative", row.expr, got)
			}
			if row.rubi != "" && !RubiResultEquivalent(row.expr, "x", got, row.rubi) {
				t.Fatalf("%q: answer is not equivalent to RUBI's\nanswer: %s\nrubi:   %s", row.expr, got, row.rubi)
			}
			if v := verifyRenderedAnswerNumeric(row.expr, got, "x"); v != renderedMatch {
				t.Fatalf("%q: numeric verdict %v, want Match\nanswer: %s", row.expr, v, got)
			}
			oddParityRenderedNegativeControl(t, row.expr, got)
		})
	}
}

// TestTrigEulerChartRouteDirectKlwpd calls the route itself on every row: it must accept (the pipeline
// result above could come from another route), the answer must be a Match, and a 2x copy must not be.
func TestTrigEulerChartRouteDirectKlwpd(t *testing.T) {
	for _, row := range eulerChartRows {
		row := row
		t.Run(row.expr, func(t *testing.T) {
			parsed, errs := parser.Parse(row.expr)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("integrand %q did not parse: %v", row.expr, errs)
			}
			proof := false
			start := time.Now()
			answer, ok := tryIntegrateTrigEulerChart(parsed, "x", &proof, nil)
			elapsed := time.Since(start)
			if !ok {
				t.Fatalf("route declined %q after %v", row.expr, elapsed)
			}
			t.Logf("%v exactProof=%v", elapsed.Round(time.Millisecond), proof)
			if elapsed > 10*time.Second {
				t.Logf("SLOW: %v", elapsed)
			}
			if got := verifyRenderedAnswerNumeric(row.expr, answer, "x"); got != renderedMatch {
				t.Fatalf("answer for %q: numeric verdict %v, want Match\nanswer: %s", row.expr, got, answer)
			}
			if got := verifyRenderedAnswerNumeric(row.expr, "2*("+answer+")", "x"); got == renderedMatch {
				t.Fatalf("answer for %q: the 2x copy is a Match", row.expr)
			}
		})
	}
}

// eulerChartIdentityResidual checks, independently of any integrator, the identity the route rests on:
// at points of the complex plane (principal branches everywhere) the integrand F satisfies
// F(x) = h(w) * i * beta * w with w = exp(i*theta(x)) and h the image. Parameters take distinct real
// values of both signs and complex ones. It returns the largest relative residual over the samples where
// the integrand is defined, and how many samples were used.
func eulerChartIdentityResidual(t *testing.T, integrand string, tamper func(image ast.Expr, wVar string) ast.Expr) (worst float64, compared int) {
	t.Helper()
	parsed, errs := parser.Parse(integrand)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("integrand %q did not parse: %v", integrand, errs)
	}
	working, theta, thetaStr, beta, ok := oddParityPrepare(parsed, "x")
	if !ok {
		t.Fatalf("oddParityPrepare declined %q", integrand)
	}
	wVar := trigEulerFreshVar(parsed)
	image, ok := trigEulerImage(working, thetaStr, wVar, "x", beta)
	if !ok {
		t.Fatalf("no Euler image for %q", integrand)
	}
	if tamper != nil {
		image = tamper(image, wVar)
	}
	params := collectFreeParams(parsed, "x")
	paramSets := []map[string]complex128{{}, {}, {}}
	values := []complex128{1.3, -0.8, 2.1 + 0.4i, 0.55, -1.7, 0.9 - 0.3i, 3.2, 0.65 + 0.2i}
	for si := range paramSets {
		for pi, name := range params {
			paramSets[si][name] = values[(pi*3+si*2)%len(values)]
		}
	}
	points := []complex128{0.37 + 0.21i, -0.8 + 0.33i, 1.9 - 0.27i, 0.15 + 0.6i, -1.3 - 0.45i}
	for _, ps := range paramSets {
		for _, x0 := range points {
			env := map[string]complex128{"x": x0}
			for k, v := range ps {
				env[k] = v
			}
			f, err := cdEval(parsed, "x", env)
			if err != nil {
				continue // outside the domain of the integrand at this sample
			}
			th, err := cdEval(theta, "x", env)
			if err != nil {
				t.Fatalf("theta did not evaluate: %v", err)
			}
			bv, err := cdEval(beta, "x", env)
			if err != nil {
				t.Fatalf("beta did not evaluate: %v", err)
			}
			w := cmplx.Exp(1i * th.v)
			imgEnv := map[string]complex128{wVar: w}
			for k, v := range ps {
				imgEnv[k] = v
			}
			h, err := cdEval(image, "\x00none", imgEnv)
			if err != nil {
				t.Fatalf("image of %q did not evaluate at %v: %v", integrand, x0, err)
			}
			want := h.v * 1i * bv.v * w
			if r := cmplx.Abs(f.v-want) / (1 + cmplx.Abs(f.v)); r > worst {
				worst = r
			}
			compared++
		}
	}
	return worst, compared
}

func TestTrigEulerChartImageIsValueIdentityKlwpd(t *testing.T) {
	for _, row := range eulerChartRows {
		row := row
		t.Run(row.expr, func(t *testing.T) {
			worst, compared := eulerChartIdentityResidual(t, row.expr, nil)
			if compared < 6 {
				t.Fatalf("%q: only %d samples compared", row.expr, compared)
			}
			if worst > 1e-8 {
				t.Fatalf("%q: F differs from h(w) i beta w by %g over %d samples", row.expr, worst, compared)
			}
		})
	}
}

// Negative control: the identity check must see a tampered image. A copy scaled by 11/10, and a copy with
// the Jacobian factor 1/w dropped, are both refuted on every row.
func TestTrigEulerChartIdentityNegativeControlKlwpd(t *testing.T) {
	for _, row := range eulerChartRows {
		scaled := func(e ast.Expr, _ string) ast.Expr { return ast.NewMul(ast.NewNumberLiteral(big.NewRat(11, 10)), e) }
		noJacobian := func(e ast.Expr, wVar string) ast.Expr { return ast.NewMul(e, &ast.Symbol{Name: wVar}) }
		for name, tamper := range map[string]func(ast.Expr, string) ast.Expr{"scaled": scaled, "no-jacobian": noJacobian} {
			worst, compared := eulerChartIdentityResidual(t, row.expr, tamper)
			if compared == 0 {
				t.Fatalf("%q %s: nothing compared", row.expr, name)
			}
			if worst < 1e-3 {
				t.Errorf("%q: the %s copy of the image passed the identity check (residual %g)", row.expr, name, worst)
			}
		}
	}
}

// The route declines (never a verdict) outside its hypotheses: no imaginary unit, no radical, two trig
// arguments, a bare x, another function of x, no x in the argument, and an integrand whose image is
// elliptic (the inner integration cannot answer it).
func TestTrigEulerChartDeclinesKlwpd(t *testing.T) {
	for _, integrand := range []string{
		"sec(x)*sqrt(1+tan(x))",               // no imaginary unit
		"sec(c+d*x)*sqrt(a+b*tan(c+d*x))",     // no imaginary unit, parameters
		"sec(x)*(1+i*tan(x))",                 // no radical
		"sec(x)^2*(1+i*tan(x))^3",             // no radical, integer power
		"sqrt(a+i*a*tan(x))*tan(2*x)",         // two trig arguments
		"x*sqrt(a+i*a*tan(x))",                // bare x
		"sqrt(a+i*a*tan(x))*exp(x)",           // another function of x
		"sqrt(a+i*a*tan(x))*sinh(x)",          // another function of x
		"sqrt(a+i*a*tan(x))*log(x)",           // another function of x
		"sqrt(a+i*a*tan(c))*x",                // the trig argument does not involve x
		"sqrt(a+i*a*tanh(x))",                 // no circular trig call
		"sqrt(1+i*sin(x))",                    // elliptic image: the inner integration declines
		"sqrt(a+i*a*tan(x*x))*sec(x*x)",       // slope depends on x
		"sqrt(a+i*a*tan(c+d*x))*sin(c+2*d*x)", // two arguments, same slope family
		"1/sqrt(a+i*a*tan(c+d*x))+tan(d*x)^2", // second argument
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(integrand)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("integrand %q did not parse: %v", integrand, errs)
			}
			proof := false
			if answer, ok := tryIntegrateTrigEulerChart(parsed, "x", &proof, nil); ok {
				t.Fatalf("route must decline %q, answered %q", integrand, answer)
			}
			if proof {
				t.Errorf("a declined route left exactProof = true for %q", integrand)
			}
		})
	}
}

// A real integrand never gets a complex-exponential answer: the public pipeline's answer to the i-free
// twin of a target row does not mention exp(i*...).
func TestTrigEulerChartRealIntegrandKeepsRealFormKlwpd(t *testing.T) {
	disabled := disabledSubstitutionRoutes
	disabledSubstitutionRoutes = map[string]bool{}
	t.Cleanup(func() { disabledSubstitutionRoutes = disabled })
	got, err := IntegrateStringWithParams("sec(c+d*x)^2*sqrt(a+b*tan(c+d*x))", "x", []string{"a", "b", "c", "d"})
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(got, "exp(i") || strings.Contains(got, "exp((i") {
		t.Fatalf("a real integrand got a complex-exponential answer: %s", got)
	}
}

// The final check can only veto when the inner answer is certified, and must confirm when it is not.
// innerIntegrateExprFn is replaced by (a) the true image antiderivative carrying a certified record (the
// route accepts and reports exactProof), (b) twice that antiderivative carrying the same certified record
// (the independent final check REFUTES the transported answer: the route must decline), and (c) twice the
// antiderivative without a certificate (the final check does not confirm: the route must decline).
func TestTrigEulerChartFinalCheckKlwpd(t *testing.T) {
	const integrand = "sec(x)*sqrt(1+i*tan(x))"
	parsed, errs := parser.Parse(integrand)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("integrand %q did not parse: %v", integrand, errs)
	}
	real := innerIntegrateExprFn
	t.Cleanup(func() { innerIntegrateExprFn = real })
	install := func(mutate func(*IntegrationOutcome)) {
		innerIntegrateExprFn = func(expr, v string, opts *IntegrateOptions, tr ...Tracer) (*IntegrationOutcome, error) {
			o, err := real(expr, v, opts, tr...)
			if o == nil || err != nil {
				return o, err
			}
			clone := *o
			cert := IntegrationCertificate{}
			if o.Certificate != nil {
				cert = *o.Certificate
			}
			clone.Certificate = &cert
			mutate(&clone)
			return &clone, nil
		}
	}
	certified := func(o *IntegrationOutcome) {
		o.Status = IntegrationStatusSuccess
		o.Certificate.Verification = newVerified("test: certified inner record")
		o.Certificate.Verified = true
	}
	uncertified := func(o *IntegrationOutcome) {
		o.Status = IntegrationStatusUnsupported
		o.Certificate.Verification = nil
		o.Certificate.Verified = false
	}
	doubled := func(o *IntegrationOutcome) { o.Formatted = "2*(" + o.Formatted + ")" }

	install(certified)
	proof := false
	answer, ok := tryIntegrateTrigEulerChart(parsed, "x", &proof, nil)
	if !ok || !proof {
		t.Fatalf("control: a certified correct inner answer must be accepted with exactProof, got ok=%v proof=%v", ok, proof)
	}
	if v := verifyRenderedAnswerNumeric(integrand, answer, "x"); v != renderedMatch {
		t.Fatalf("control answer is not a Match: %v (%s)", v, answer)
	}

	install(func(o *IntegrationOutcome) { certified(o); doubled(o) })
	proof = false
	if got, ok := tryIntegrateTrigEulerChart(parsed, "x", &proof, nil); ok {
		t.Fatalf("a certified inner answer whose transport the final check refutes must be declined, got %q", got)
	}
	if proof {
		t.Errorf("declined route left exactProof = true")
	}

	install(func(o *IntegrationOutcome) { uncertified(o); doubled(o) })
	if got, ok := tryIntegrateTrigEulerChart(parsed, "x", &proof, nil); ok {
		t.Fatalf("an uncertified inner answer that the final check does not confirm must be declined, got %q", got)
	}

	install(uncertified)
	proof = true
	answer, ok = tryIntegrateTrigEulerChart(parsed, "x", &proof, nil)
	if !ok {
		t.Fatalf("an uncertified but correct inner answer must be accepted on the final Match")
	}
	if proof {
		t.Errorf("an answer accepted only on the final numeric Match must not claim exactProof")
	}
	if v := verifyRenderedAnswerNumeric(integrand, answer, "x"); v != renderedMatch {
		t.Fatalf("accepted answer is not a Match: %v (%s)", v, answer)
	}
}

// The canonical form of a radicand reduces i^2 = -1, cancels common factors in w and keeps the value.
func TestTrigEulerCanonicalRadicandKlwpd(t *testing.T) {
	for _, tc := range []struct{ in, want string }{
		{"a + i*a*((-i)*(w^2 - 1))/(2*w)*((w^2 + 1)/(2*w))^(-1)", "2*w^2*a / (w^2 + 1)"},
		{"1 + i*(-i*(w^2-1)/(2*w))/((w^2+1)/(2*w))", "2*w^2 / (w^2 + 1)"},
	} {
		in, err := parseStandaloneExpr(tc.in)
		if err != nil {
			t.Fatal(err)
		}
		got := trigEulerCanonicalRational(in, "w")
		gotText := strings.Join(strings.Fields(formatExpr(got)), "")
		if strings.Contains(gotText, "i^2") {
			t.Errorf("%s: i^2 survived in %s", tc.in, gotText)
		}
		want, _ := parseStandaloneExpr(tc.want)
		if gotText != strings.Join(strings.Fields(formatExpr(want)), "") {
			t.Errorf("%s: canonical form %s, want %s", tc.in, gotText, tc.want)
		}
		if !oddParitySameValues(in, got, "w") {
			t.Errorf("%s: canonical form %s changed the value", tc.in, gotText)
		}
	}
	// not a rational tree / no w / e or pi: returned unchanged
	for _, src := range []string{"sqrt(w)+1", "a+i*a", "w+e", "w+pi*i"} {
		in, _ := parseStandaloneExpr(src)
		if got := trigEulerCanonicalRational(in, "w"); got != in {
			t.Errorf("%s: expected the expression back unchanged, got %s", src, formatExpr(got))
		}
	}
}
