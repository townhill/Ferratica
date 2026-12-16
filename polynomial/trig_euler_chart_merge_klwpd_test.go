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

// Ferratica-klwpd: MERGED radicals of the Euler chart (integrate_trig_euler_chart_merge.go).
//
// RUBI 4.3.1.2 / 4.3.2.1 integrands that are products of several radicals of trig functions of one
// argument (sqrt(e cos)*sqrt(a + i a tan), (d sec)^(2/3)*(a + i a tan)^(5/3), sqrt(a + i a tan)/sqrt(tan)) or
// carry a perfect square inside one radicand (cot*sqrt(a + i a tan)) collapse under w = exp(i*theta): the
// product of the radicands is c * P^q * T with T small, and the integrand is a locally constant kappa times
// rest * P * T^(1/q) (Bronstein, Symbolic Integration I, Lemma 3.3.2 for the constancy of kappa). Checks:
//   - trigEulerPowerSplit: M = c P^q T at complex points, c free of w, nothing left to extract from T;
//   - the merged image identity F(x) = kappa(x) h(w) i beta w at complex points, and kappa^q free of x;
//   - the public API on RUBI rows of the five families (elementary, equivalent to RUBI's answer, never
//     refuted by the both-sign complex numeric verifier) and on variations without symbolic parameters;
//   - tamper controls on every layer, and the declines (nothing to merge, radical not top-level).

type eulerMergeRow struct {
	family string
	line   int // the line of the RUBI .mac file the row comes from
	expr   string
	params []string
	rubi   string
}

// eulerMergeRows: rows of the five families (RUBI 4.3.1.2 lines 672-686 (e cos)^(p/2)*(a+i a tan)^(q/2),
// 393-435 (e sec)^(p/2)*(a+i a tan)^(q/2), 442-448 (d sec)^(2/3)*(a+i a tan)^(k/3); 4.3.2.1 lines 185-231
// tan^(k/2)*(a+i a tan)^(q/2), 88-132 cot^k*(a+i a tan)^(p/2)).
var eulerMergeRows = []eulerMergeRow{
	{family: "F1cos", line: 673, expr: "(e*cos(c+d*x))^(5/2)*sqrt(a+i*a*tan(c+d*x))", params: []string{"a", "c", "d", "e"},
		rubi: "8/15*i*a*(e*cos(c+d*x))^(5/2)*sec(c+d*x)^2/(d*sqrt(a+i*a*tan(c+d*x)))-2/5*i*(e*cos(c+d*x))^(5/2)*sqrt(a+i*a*tan(c+d*x))/d-16/15*i*(e*cos(c+d*x))^(5/2)*sec(c+d*x)^2*sqrt(a+i*a*tan(c+d*x))/d"},
	{family: "F1cos", line: 674, expr: "(e*cos(c+d*x))^(3/2)*sqrt(a+i*a*tan(c+d*x))", params: []string{"a", "c", "d", "e"},
		rubi: "4/3*i*a*e*sec(c+d*x)*sqrt(e*cos(c+d*x))/(d*sqrt(a+i*a*tan(c+d*x)))-2/3*i*(e*cos(c+d*x))^(3/2)*sqrt(a+i*a*tan(c+d*x))/d"},
	{family: "F1cos", line: 675, expr: "sqrt(e*cos(c+d*x))*sqrt(a+i*a*tan(c+d*x))", params: []string{"a", "c", "d", "e"},
		rubi: "-2*i*sqrt(e*cos(c+d*x))*sqrt(a+i*a*tan(c+d*x))/d"},
	{family: "F1cos", line: 682, expr: "sqrt(e*cos(c+d*x))/sqrt(a+i*a*tan(c+d*x))", params: []string{"a", "c", "d", "e"},
		rubi: "2/3*i*sqrt(e*cos(c+d*x))/(d*sqrt(a+i*a*tan(c+d*x)))-4/3*i*sqrt(e*cos(c+d*x))*sqrt(a+i*a*tan(c+d*x))/(a*d)"},
	{family: "F1cos", line: 683, expr: "1/(sqrt(e*cos(c+d*x))*sqrt(a+i*a*tan(c+d*x)))", params: []string{"a", "c", "d", "e"},
		rubi: "2*i/(d*sqrt(e*cos(c+d*x))*sqrt(a+i*a*tan(c+d*x)))"},
	{family: "F2sec", line: 393, expr: "(e*sec(c+d*x))^(3/2)*sqrt(a+i*a*tan(c+d*x))", params: []string{"a", "c", "d", "e"},
		rubi: "i*a*(e*sec(c+d*x))^(3/2)/(d*sqrt(a+i*a*tan(c+d*x)))-i*a^(3/2)*e^(3/2)*arctan(1-sqrt(2)*sqrt(e)*sqrt(a-i*a*tan(c+d*x))/(sqrt(a)*sqrt(e*sec(c+d*x))))*sec(c+d*x)/(d*sqrt(2)*sqrt(a-i*a*tan(c+d*x))*sqrt(a+i*a*tan(c+d*x)))+i*a^(3/2)*e^(3/2)*arctan(1+sqrt(2)*sqrt(e)*sqrt(a-i*a*tan(c+d*x))/(sqrt(a)*sqrt(e*sec(c+d*x))))*sec(c+d*x)/(d*sqrt(2)*sqrt(a-i*a*tan(c+d*x))*sqrt(a+i*a*tan(c+d*x)))+1/2*i*a^(3/2)*e^(3/2)*log(a-sqrt(2)*sqrt(a)*sqrt(e)*sqrt(a-i*a*tan(c+d*x))/sqrt(e*sec(c+d*x))+cos(c+d*x)*(a-i*a*tan(c+d*x)))*sec(c+d*x)/(d*sqrt(2)*sqrt(a-i*a*tan(c+d*x))*sqrt(a+i*a*tan(c+d*x)))-1/2*i*a^(3/2)*e^(3/2)*log(a+sqrt(2)*sqrt(a)*sqrt(e)*sqrt(a-i*a*tan(c+d*x))/sqrt(e*sec(c+d*x))+cos(c+d*x)*(a-i*a*tan(c+d*x)))*sec(c+d*x)/(d*sqrt(2)*sqrt(a-i*a*tan(c+d*x))*sqrt(a+i*a*tan(c+d*x)))"},
	{family: "F2sec", line: 394, expr: "sqrt(e*sec(c+d*x))*sqrt(a+i*a*tan(c+d*x))", params: []string{"a", "c", "d", "e"},
		rubi: "-i*log(a-sqrt(2)*sqrt(a)*sqrt(e)*sqrt(a+i*a*tan(c+d*x))/sqrt(e*sec(c+d*x))+cos(c+d*x)*(a+i*a*tan(c+d*x)))*sqrt(a)*sqrt(e)/(d*sqrt(2))+i*log(a+sqrt(2)*sqrt(a)*sqrt(e)*sqrt(a+i*a*tan(c+d*x))/sqrt(e*sec(c+d*x))+cos(c+d*x)*(a+i*a*tan(c+d*x)))*sqrt(a)*sqrt(e)/(d*sqrt(2))+i*arctan(1-sqrt(2)*sqrt(e)*sqrt(a+i*a*tan(c+d*x))/(sqrt(a)*sqrt(e*sec(c+d*x))))*sqrt(2)*sqrt(a)*sqrt(e)/d-i*arctan(1+sqrt(2)*sqrt(e)*sqrt(a+i*a*tan(c+d*x))/(sqrt(a)*sqrt(e*sec(c+d*x))))*sqrt(2)*sqrt(a)*sqrt(e)/d"},
	{family: "F2sec", line: 395, expr: "sqrt(a+i*a*tan(c+d*x))/sqrt(e*sec(c+d*x))", params: []string{"a", "c", "d", "e"},
		rubi: "-2*i*sqrt(a+i*a*tan(c+d*x))/(d*sqrt(e*sec(c+d*x)))"},
	{family: "F2sec", line: 417, expr: "sqrt(e*sec(c+d*x))/sqrt(a+i*a*tan(c+d*x))", params: []string{"a", "c", "d", "e"},
		rubi: "2*i*sqrt(e*sec(c+d*x))/(d*sqrt(a+i*a*tan(c+d*x)))"},
	{family: "F2sec", line: 418, expr: "1/(sqrt(e*sec(c+d*x))*sqrt(a+i*a*tan(c+d*x)))", params: []string{"a", "c", "d", "e"},
		rubi: "2/3*i/(d*sqrt(e*sec(c+d*x))*sqrt(a+i*a*tan(c+d*x)))-4/3*i*sqrt(a+i*a*tan(c+d*x))/(a*d*sqrt(e*sec(c+d*x)))"},
	{family: "F3sec23", line: 445, expr: "(d*sec(e+f*x))^(2/3)*(a+i*a*tan(e+f*x))^(2/3)", params: []string{"a", "d", "e", "f"},
		rubi: "3*i*a*(d*sec(e+f*x))^(2/3)/(f*(a+i*a*tan(e+f*x))^(1/3))"},
	{family: "F3sec23", line: 446, expr: "(d*sec(e+f*x))^(2/3)*(a+i*a*tan(e+f*x))^(5/3)", params: []string{"a", "d", "e", "f"},
		rubi: "9/2*i*a^2*(d*sec(e+f*x))^(2/3)/(f*(a+i*a*tan(e+f*x))^(1/3))+3/4*i*a*(d*sec(e+f*x))^(2/3)*(a+i*a*tan(e+f*x))^(2/3)/f"},
	{family: "F3sec23", line: 447, expr: "(d*sec(e+f*x))^(2/3)*(a+i*a*tan(e+f*x))^(8/3)", params: []string{"a", "d", "e", "f"},
		rubi: "54/7*i*a^3*(d*sec(e+f*x))^(2/3)/(f*(a+i*a*tan(e+f*x))^(1/3))+9/7*i*a^2*(d*sec(e+f*x))^(2/3)*(a+i*a*tan(e+f*x))^(2/3)/f+3/7*i*a*(d*sec(e+f*x))^(2/3)*(a+i*a*tan(e+f*x))^(5/3)/f"},
	{family: "F3sec23", line: 448, expr: "(d*sec(e+f*x))^(2/3)*(a+i*a*tan(e+f*x))^(11/3)", params: []string{"a", "d", "e", "f"},
		rubi: "486/35*i*a^4*(d*sec(e+f*x))^(2/3)/(f*(a+i*a*tan(e+f*x))^(1/3))+81/35*i*a^3*(d*sec(e+f*x))^(2/3)*(a+i*a*tan(e+f*x))^(2/3)/f+27/35*i*a^2*(d*sec(e+f*x))^(2/3)*(a+i*a*tan(e+f*x))^(5/3)/f+3/10*i*a*(d*sec(e+f*x))^(2/3)*(a+i*a*tan(e+f*x))^(8/3)/f"},
	{family: "F4tan", line: 188, expr: "sqrt(a+i*a*tan(c+d*x))/sqrt(tan(c+d*x))", params: []string{"a", "c", "d"},
		rubi: "(1-i)*atanh((1+i)*sqrt(a)*sqrt(tan(c+d*x))/sqrt(a+i*a*tan(c+d*x)))*sqrt(a)/d"},
	{family: "F4tan", line: 189, expr: "sqrt(a+i*a*tan(c+d*x))/tan(c+d*x)^(3/2)", params: []string{"a", "c", "d"},
		rubi: "(1+i)*atanh((1+i)*sqrt(a)*sqrt(tan(c+d*x))/sqrt(a+i*a*tan(c+d*x)))*sqrt(a)/d-2*sqrt(a+i*a*tan(c+d*x))/(d*sqrt(tan(c+d*x)))"},
	{family: "F4tan", line: 190, expr: "sqrt(a+i*a*tan(c+d*x))/tan(c+d*x)^(5/2)", params: []string{"a", "c", "d"},
		rubi: "(-1+i)*atanh((1+i)*sqrt(a)*sqrt(tan(c+d*x))/sqrt(a+i*a*tan(c+d*x)))*sqrt(a)/d-2/3*i*sqrt(a+i*a*tan(c+d*x))/(d*sqrt(tan(c+d*x)))-2/3*sqrt(a+i*a*tan(c+d*x))/(d*tan(c+d*x)^(3/2))"},
	{family: "F4tan", line: 196, expr: "(a+i*a*tan(c+d*x))^(3/2)/tan(c+d*x)^(3/2)", params: []string{"a", "c", "d"},
		rubi: "(2+2*i)*a^(3/2)*atanh((1+i)*sqrt(a)*sqrt(tan(c+d*x))/sqrt(a+i*a*tan(c+d*x)))/d-2*a*sqrt(a+i*a*tan(c+d*x))/(d*sqrt(tan(c+d*x)))"},
	{family: "F4tan", line: 212, expr: "tan(c+d*x)^(1/2)/sqrt(a+i*a*tan(c+d*x))", params: []string{"a", "c", "d"},
		rubi: "(-1/2-1/2*i)*atanh((1+i)*sqrt(a)*sqrt(tan(c+d*x))/sqrt(a+i*a*tan(c+d*x)))/(d*sqrt(a))+i*sqrt(tan(c+d*x))/(d*sqrt(a+i*a*tan(c+d*x)))"},
	{family: "F5cot", line: 88, expr: "cot(c+d*x)*sqrt(a+i*a*tan(c+d*x))", params: []string{"a", "c", "d"},
		rubi: "-2*atanh(sqrt(a+i*a*tan(c+d*x))/sqrt(a))*sqrt(a)/d+atanh(sqrt(a+i*a*tan(c+d*x))/(sqrt(2)*sqrt(a)))*sqrt(2)*sqrt(a)/d"},
	{family: "F5cot", line: 89, expr: "cot(c+d*x)^2*sqrt(a+i*a*tan(c+d*x))", params: []string{"a", "c", "d"},
		rubi: "-i*atanh(sqrt(a+i*a*tan(c+d*x))/sqrt(a))*sqrt(a)/d+i*atanh(sqrt(a+i*a*tan(c+d*x))/(sqrt(2)*sqrt(a)))*sqrt(2)*sqrt(a)/d-cot(c+d*x)*sqrt(a+i*a*tan(c+d*x))/d"},
	{family: "F5cot", line: 95, expr: "cot(c+d*x)*(a+i*a*tan(c+d*x))^(3/2)", params: []string{"a", "c", "d"},
		rubi: "-2*a^(3/2)*atanh(sqrt(a+i*a*tan(c+d*x))/sqrt(a))/d+2*a^(3/2)*atanh(sqrt(a+i*a*tan(c+d*x))/(sqrt(2)*sqrt(a)))*sqrt(2)/d"},
	{family: "F5cot", line: 113, expr: "cot(c+d*x)/sqrt(a+i*a*tan(c+d*x))", params: []string{"a", "c", "d"},
		rubi: "-2*atanh(sqrt(a+i*a*tan(c+d*x))/sqrt(a))/(d*sqrt(a))+atanh(sqrt(a+i*a*tan(c+d*x))/(sqrt(2)*sqrt(a)))/(d*sqrt(2)*sqrt(a))+1/(d*sqrt(a+i*a*tan(c+d*x)))"},
	{family: "F5cot", line: 114, expr: "cot(c+d*x)^2/sqrt(a+i*a*tan(c+d*x))", params: []string{"a", "c", "d"},
		rubi: "i*atanh(sqrt(a+i*a*tan(c+d*x))/sqrt(a))/(d*sqrt(a))+i*atanh(sqrt(a+i*a*tan(c+d*x))/(sqrt(2)*sqrt(a)))/(d*sqrt(2)*sqrt(a))+cot(c+d*x)/(d*sqrt(a+i*a*tan(c+d*x)))-2*cot(c+d*x)*sqrt(a+i*a*tan(c+d*x))/(a*d)"},
	{family: "F5cot", line: 122, expr: "cot(c+d*x)/(a+i*a*tan(c+d*x))^(3/2)", params: []string{"a", "c", "d"},
		rubi: "-2*atanh(sqrt(a+i*a*tan(c+d*x))/sqrt(a))/(a^(3/2)*d)+1/2*atanh(sqrt(a+i*a*tan(c+d*x))/(sqrt(2)*sqrt(a)))/(a^(3/2)*d*sqrt(2))+3/2/(a*d*sqrt(a+i*a*tan(c+d*x)))+1/3/(d*(a+i*a*tan(c+d*x))^(3/2))"},
}

// variations without symbolic parameters (no RUBI answer recorded): the numeric verifier decides.
var eulerMergeVariations = []string{
	"sqrt(cos(x))*sqrt(1+i*tan(x))",
	"sqrt(sec(2*x))*sqrt(3+3*i*tan(2*x))",
	"cot(x)*sqrt(1+i*tan(x))",
	"sqrt(tan(3*x+1))*sqrt(2+2*i*tan(3*x+1))",
	"sec(2*x)^(2/3)*(1+i*tan(2*x))^(5/3)",
}

// eulerMergePlainVariations: one radical with nothing to extract (1 - i tan = 2/(w^2+1)): the plain image
// answers them, the merge does not apply, and the public API still answers.
var eulerMergePlainVariations = []string{
	"sec(x)/sqrt(1-i*tan(x))",
}

// eulerMergePlanFor returns the merged plan of the integrand and the data needed to evaluate it.
func eulerMergePlanFor(t *testing.T, integrand string) (parsed, theta, beta ast.Expr, wVar string, plan *trigEulerMergePlan) {
	t.Helper()
	parsed, errs := parser.Parse(integrand)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("integrand %q did not parse: %v", integrand, errs)
	}
	working, theta, thetaStr, beta, ok := oddParityPrepare(parsed, "x")
	if !ok {
		t.Fatalf("oddParityPrepare declined %q", integrand)
	}
	wVar = trigEulerFreshVar(parsed)
	plan, ok = trigEulerMergedImage(working, theta, thetaStr, wVar, "x", beta)
	if !ok || plan == nil {
		t.Fatalf("no merged image for %q", integrand)
	}
	return parsed, theta, beta, wVar, plan
}

// eulerMergeIdentityResidual checks, independently of any integrator, the identity the merged route
// rests on: at points of the complex plane (principal branches everywhere) the integrand satisfies
// F(x) = kappa(x) * h(w) * i * beta * w with w = exp(i*theta(x)), h the merged image and kappa the product
// of its extra factors; and kappa^q does not depend on x (kappa is algebraic over the constants). It
// returns the largest relative residual of the identity, the largest spread of kappa^q over x at a fixed
// parameter set, and how many samples were compared. tamper may replace the image and the extras.
func eulerMergeIdentityResidual(t *testing.T, integrand string, tamper func(image ast.Expr, extras []ast.Expr, wVar string) (ast.Expr, []ast.Expr)) (worst, spread float64, compared int) {
	t.Helper()
	parsed, theta, beta, wVar, plan := eulerMergePlanFor(t, integrand)
	image, extras := plan.image, plan.extras
	if tamper != nil {
		image, extras = tamper(image, extras, wVar)
	}
	params := collectFreeParams(parsed, "x")
	values := []complex128{1.3, -0.8, 2.1 + 0.4i, 0.55, -1.7, 0.9 - 0.3i, 3.2, 0.65 + 0.2i}
	points := []complex128{0.37 + 0.21i, -0.8 + 0.33i, 1.9 - 0.27i, 0.15 + 0.6i, -1.3 - 0.45i, 0.7 - 0.12i}
	for si := 0; si < 3; si++ {
		ps := map[string]complex128{}
		for pi, name := range params {
			ps[name] = values[(pi*3+si*2)%len(values)]
		}
		var firstPow complex128
		havePow := false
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
			kappa := complex(1, 0)
			for _, ex := range extras {
				kv, err := cdEval(ex, "x", env)
				if err != nil {
					t.Fatalf("kappa of %q did not evaluate at %v: %v", integrand, x0, err)
				}
				kappa *= kv.v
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
			want := kappa * h.v * 1i * bv.v * w
			if r := cmplx.Abs(f.v-want) / (1 + cmplx.Abs(f.v)); r > worst {
				worst = r
			}
			kq := cmplx.Pow(kappa, complex(float64(plan.index), 0))
			if !havePow {
				firstPow, havePow = kq, true
			} else if r := cmplx.Abs(kq-firstPow) / (1 + cmplx.Abs(firstPow)); r > spread {
				spread = r
			}
			compared++
		}
	}
	return worst, spread, compared
}

func eulerMergeAllIntegrands() []string {
	var out []string
	for _, row := range eulerMergeRows {
		out = append(out, row.expr)
	}
	return append(out, eulerMergeVariations...)
}

// The merged image reproduces the integrand at complex points on every row, and kappa^q is free of x.
func TestTrigEulerMergeImageIdentityKlwpd(t *testing.T) {
	for _, integrand := range eulerMergeAllIntegrands() {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			worst, spread, compared := eulerMergeIdentityResidual(t, integrand, nil)
			if compared < 6 {
				t.Fatalf("%q: only %d samples compared", integrand, compared)
			}
			if worst > 1e-8 {
				t.Fatalf("%q: F differs from kappa h(w) i beta w by %g over %d samples", integrand, worst, compared)
			}
			if spread > 1e-8 {
				t.Fatalf("%q: kappa^q varies with x by %g, so kappa is not a constant", integrand, spread)
			}
		})
	}
}

// Negative controls: the identity check sees a kappa scaled by 11/10 (not a q-th root of unity times the
// constant), a missing kappa, a missing P factor and a dropped Jacobian factor 1/w.
func TestTrigEulerMergeIdentityNegativeControlKlwpd(t *testing.T) {
	scaledKappa := func(image ast.Expr, extras []ast.Expr, _ string) (ast.Expr, []ast.Expr) {
		return image, append([]ast.Expr{ast.NewMul(ast.NewNumberLiteral(big.NewRat(11, 10)), extras[0])}, extras[1:]...)
	}
	noJacobianConstant := func(image ast.Expr, extras []ast.Expr, _ string) (ast.Expr, []ast.Expr) {
		return image, extras[:1]
	}
	noKappa := func(image ast.Expr, _ []ast.Expr, _ string) (ast.Expr, []ast.Expr) { return image, nil }
	noJacobian := func(image ast.Expr, extras []ast.Expr, wVar string) (ast.Expr, []ast.Expr) {
		return ast.NewMul(image, &ast.Symbol{Name: wVar}), extras
	}
	// kappa multiplied by exp(i*x): not a constant at all (kappa^q depends on x)
	kappaTimesExp := func(image ast.Expr, extras []ast.Expr, _ string) (ast.Expr, []ast.Expr) {
		w := ast.NewCall("exp", ast.NewMul(trigEulerImaginaryUnit(), ast.NewVariable("x")))
		return image, append([]ast.Expr{ast.NewMul(w, extras[0])}, extras[1:]...)
	}
	for _, integrand := range []string{
		eulerMergeRows[2].expr, eulerMergeRows[10].expr, eulerMergeRows[14].expr, eulerMergeVariations[1], eulerMergeVariations[2],
	} {
		for name, tamper := range map[string]func(ast.Expr, []ast.Expr, string) (ast.Expr, []ast.Expr){
			"scaled-kappa": scaledKappa, "no-kappa": noKappa, "no-jacobian": noJacobian, "no-jacobian-constant": noJacobianConstant,
		} {
			worst, _, compared := eulerMergeIdentityResidual(t, integrand, tamper)
			if compared == 0 {
				t.Fatalf("%q %s: nothing compared", integrand, name)
			}
			if worst < 1e-3 {
				t.Errorf("%q: the %s copy passed the identity check (residual %g)", integrand, name, worst)
			}
		}
		if _, spread, _ := eulerMergeIdentityResidual(t, integrand, kappaTimesExp); spread < 1e-3 {
			t.Errorf("%q: kappa*exp(i*x) passed the constancy check (spread %g)", integrand, spread)
		}
	}
}

// eulerMergeNegativeControl: an 11/10 copy of the answer is not accepted as RUBI's, and (rendered verifier)
// is never a Match.
func eulerMergeNegativeControl(t *testing.T, row eulerMergeRow, got string) {
	t.Helper()
	if RubiResultEquivalent(row.expr, "x", "(11/10)*("+got+")", row.rubi) {
		t.Fatalf("%q: an 11/10 copy of the answer is equivalent to RUBI's", row.expr)
	}
	if v := verifyRenderedAnswerNumeric(row.expr, "(11/10)*("+got+")", "x"); v == renderedMatch {
		t.Fatalf("%q: an 11/10 copy of the answer is a rendered Match", row.expr)
	}
}

// TestTrigEulerMergeRowsKlwpd integrates the rows through the public string API: the answer is
// elementary (not the Non-elementary verdict of the compositum model), equivalent to RUBI's, and never
// refuted by the both-sign complex numeric verifier; a tampered copy is not accepted.
func TestTrigEulerMergeRowsKlwpd(t *testing.T) {
	for _, row := range eulerMergeRows {
		row := row
		t.Run(row.expr, func(t *testing.T) {
			start := time.Now()
			got, err := IntegrateStringWithParams(row.expr, "x", row.params)
			elapsed := time.Since(start)
			t.Logf("%s line %d: %v answer=%.300s", row.family, row.line, elapsed.Round(time.Millisecond), got)
			if elapsed > 10*time.Second {
				t.Logf("SLOW: %v", elapsed)
			}
			if err != nil {
				t.Fatalf("IntegrateStringWithParams(%q): %v", row.expr, err)
			}
			if isNonElementaryOutputString(got) || strings.TrimSpace(got) == "" {
				t.Fatalf("%q printed %q, want an elementary antiderivative", row.expr, got)
			}
			if !RubiResultEquivalent(row.expr, "x", got, row.rubi) {
				t.Fatalf("%q: answer is not equivalent to RUBI's\nanswer: %s\nrubi:   %s", row.expr, got, row.rubi)
			}
			if v := verifyRenderedAnswerNumeric(row.expr, got, "x"); v == renderedMismatch {
				t.Fatalf("%q: the numeric verifier REFUTES the answer\nanswer: %s", row.expr, got)
			}
			eulerMergeNegativeControl(t, row, got)
		})
	}
}

// Variations without symbolic parameters: elementary and a both-sign complex numeric Match, and the tamper
// control of the odd-parity chain tests (the 11/10 copy is a Mismatch).
func TestTrigEulerMergeVariationsKlwpd(t *testing.T) {
	for _, integrand := range append(append([]string(nil), eulerMergeVariations...), eulerMergePlainVariations...) {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			start := time.Now()
			got, err := IntegrateStringWithParams(integrand, "x", nil)
			elapsed := time.Since(start)
			t.Logf("%v answer=%.300s", elapsed.Round(time.Millisecond), got)
			if elapsed > 10*time.Second {
				t.Logf("SLOW: %v", elapsed)
			}
			if err != nil {
				t.Fatalf("IntegrateStringWithParams(%q): %v", integrand, err)
			}
			if isNonElementaryOutputString(got) || strings.TrimSpace(got) == "" {
				t.Fatalf("%q printed %q, want an elementary antiderivative", integrand, got)
			}
			if v := verifyRenderedAnswerNumeric(integrand, got, "x"); v != renderedMatch {
				t.Fatalf("%q: numeric verdict %v, want Match\nanswer: %s", integrand, v, got)
			}
			oddParityRenderedNegativeControl(t, integrand, got)
		})
	}
}

// The route itself, called directly, answers the rows and the variations (the pipeline result above could
// come from another route); the answer is never refuted and a 2x copy is not a Match.
func TestTrigEulerMergeRouteDirectKlwpd(t *testing.T) {
	var integrands []string
	for _, row := range eulerMergeRows {
		integrands = append(integrands, row.expr)
	}
	integrands = append(integrands, eulerMergeVariations...)
	integrands = append(integrands, eulerMergePlainVariations...)
	for _, integrand := range integrands {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(integrand)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("integrand %q did not parse: %v", integrand, errs)
			}
			proof := false
			start := time.Now()
			answer, ok := tryIntegrateTrigEulerChart(parsed, "x", &proof, nil)
			elapsed := time.Since(start)
			if !ok {
				t.Fatalf("route declined %q after %v", integrand, elapsed)
			}
			t.Logf("%v exactProof=%v", elapsed.Round(time.Millisecond), proof)
			if elapsed > 10*time.Second {
				t.Logf("SLOW: %v", elapsed)
			}
			if got := verifyRenderedAnswerNumeric(integrand, answer, "x"); got == renderedMismatch {
				t.Fatalf("answer for %q is refuted\nanswer: %s", integrand, answer)
			}
			if got := verifyRenderedAnswerNumeric(integrand, "2*("+answer+")", "x"); got == renderedMatch {
				t.Fatalf("answer for %q: the 2x copy is a Match", integrand)
			}
		})
	}
}

// With two or more radicals the merged image goes first and is what the route answers with: the target
// products are answered by the merged image alone (the plain image is a compositum the inner pipeline
// declines), and the answer has the single closed form RUBI gives for sqrt(e cos)*sqrt(a + i a tan).
func TestTrigEulerMergeClosedFormKlwpd(t *testing.T) {
	const integrand = "sqrt(e*cos(c+d*x))*sqrt(a+i*a*tan(c+d*x))"
	const rubi = "-2*i*sqrt(e*cos(c+d*x))*sqrt(a+i*a*tan(c+d*x))/d"
	parsed, _ := parser.Parse(integrand)
	proof := false
	answer, ok := tryIntegrateTrigEulerChart(parsed, "x", &proof, nil)
	if !ok {
		t.Fatalf("route declined %q", integrand)
	}
	if !proof {
		t.Errorf("a certified inner answer with a clean final check must carry exactProof")
	}
	if strings.Contains(answer, "exp(") {
		t.Errorf("the roots of kappa and of the inner answer must cancel, got %s", answer)
	}
	if !RubiResultEquivalent(integrand, "x", answer, rubi) {
		t.Fatalf("answer %s is not equivalent to RUBI's %s", answer, rubi)
	}
}

func eulerMergeMustParse(t *testing.T, src string) ast.Expr {
	t.Helper()
	e, err := parseStandaloneExpr(src)
	if err != nil || e == nil {
		t.Fatalf("%q did not parse: %v", src, err)
	}
	return e
}

// trigEulerPowerSplit: M = c * P^q * T at complex points with c free of w, nothing left to extract from T
// (splitting T again extracts nothing), and the expected P / T / c.
func TestTrigEulerPowerSplitKlwpd(t *testing.T) {
	type tc struct {
		m         string
		q         int
		wantP     string // "" when nothing is extracted
		wantT     string // "1" when no radical remains
		cMentions []string
		noPower   bool // no real q-th power is extracted (only the rationalization of the denominator)
	}
	for _, c := range []tc{
		{m: "e*a*w", q: 2, wantP: "", wantT: "w", cMentions: []string{"e", "a"}, noPower: true},
		{m: "4*e*a*w^3/(w^2+1)^2", q: 2, wantP: "w/(w^2+1)", wantT: "w", cMentions: []string{"e", "a"}},
		{m: "-2*i*a*w^2*(w^2-1)/(w^2+1)^2", q: 2, wantP: "w/(w^2+1)", wantT: "w^2-1", cMentions: []string{"a"}},
		// a denominator factor of multiplicity 7 = 3*3 - 2: three copies move into the denominator of P and
		// (w^2+1)^2 joins the polynomial radicand T
		{m: "128*d^2*a^5*w^12/(w^2+1)^7", q: 3, wantP: "w^4/(w^2+1)^3", wantT: "(w^2+1)^2", cMentions: []string{"d", "a"}},
		// rationalized radicands: (1/(w^2+1))^(1/3) -> (w^2+1)^(2/3)/(w^2+1), sqrt(1/w) -> sqrt(w)/w
		{m: "2*a/(w^2+1)", q: 3, wantP: "1/(w^2+1)", wantT: "(w^2+1)^2", cMentions: []string{"a"}, noPower: true},
		{m: "a/w", q: 2, wantP: "1/w", wantT: "w", cMentions: []string{"a"}, noPower: true},
		{m: "(w^2+1)^4/w^2", q: 2, wantP: "(w^2+1)^2/w", wantT: "1"},
		{m: "e*w^2*(w+1)^3", q: 2, wantP: "w*(w+1)", wantT: "w+1", cMentions: []string{"e"}},
		{m: "a^2*(w^2+a)^2", q: 2, wantP: "w^2+a", wantT: "1", cMentions: []string{"a"}},
		{m: "w^6*(w+3)^5/(w-1)^3", q: 3, wantP: "w^2*(w+3)/(w-1)", wantT: "(w+3)^2", cMentions: nil},
	} {
		c := c
		t.Run(c.m, func(t *testing.T) {
			m := eulerMergeMustParse(t, c.m)
			p, tt, cc, genuine, ok := trigEulerPowerSplit(m, c.q, "w")
			if !ok {
				t.Fatalf("split of %s declined", c.m)
			}
			if genuine == c.noPower {
				t.Errorf("genuine = %v for %s, want %v", genuine, c.m, !c.noPower)
			}
			if c.wantP == "" && p != nil {
				t.Errorf("nothing should be extracted from %s, got P = %s", c.m, formatExpr(p))
			}
			if c.wantP != "" {
				if p == nil {
					t.Fatalf("expected P = %s from %s", c.wantP, c.m)
				}
				if !eulerMergeSameUpToConstant(p, eulerMergeMustParse(t, c.wantP)) {
					t.Errorf("P = %s, want %s (up to a constant)", formatExpr(p), c.wantP)
				}
			}
			if !eulerMergeSameUpToConstant(tt, eulerMergeMustParse(t, c.wantT)) {
				t.Errorf("T = %s, want %s (up to a constant)", formatExpr(tt), c.wantT)
			}
			if exprMentionsSymbol(cc, "w") {
				t.Errorf("c = %s must be free of w", formatExpr(cc))
			}
			for _, name := range c.cMentions {
				if !exprMentionsSymbol(cc, name) {
					t.Errorf("c = %s should mention %s", formatExpr(cc), name)
				}
			}
			// M = c * P^q * T
			rebuilt := ast.Expr(ast.NewMul(cloneExprAST(cc), cloneExprAST(tt)))
			if p != nil {
				rebuilt = ast.NewMul(crsrIntPower(p, int64(c.q)), rebuilt)
			}
			if !oddParitySameValues(m, rebuilt, "w") {
				t.Errorf("c*P^q*T = %s does not reproduce %s", formatExpr(rebuilt), c.m)
			}
			// idempotence: T has no q-th power left
			if exprMentionsSymbol(tt, "w") {
				if p2, _, _, _, ok2 := trigEulerPowerSplit(tt, c.q, "w"); ok2 && p2 != nil {
					t.Errorf("T = %s still has a %d-th power factor %s", formatExpr(tt), c.q, formatExpr(p2))
				}
			}
		})
	}
}

// eulerMergeSameUpToConstant: a and b have the same values up to a constant factor (their ratio takes the
// same value at three different points w, for fixed parameters).
func eulerMergeSameUpToConstant(a, b ast.Expr) bool {
	names := map[string]bool{}
	for _, n := range collectFreeParams(a, "w") {
		names[n] = true
	}
	for _, n := range collectFreeParams(b, "w") {
		names[n] = true
	}
	var ratios []complex128
	for trial := 0; trial < 3; trial++ {
		env := map[string]complex128{"w": complex(0.37+0.21*float64(trial), -0.18+0.11*float64(trial))}
		k := 0
		for name := range names {
			env[strings.ToLower(name)] = complex(1.3+0.61*float64(k), 0.23*float64(k+1)) // same for every trial
			k++
		}
		va, errA := cdEval(a, "\x00none", env)
		vb, errB := cdEval(b, "\x00none", env)
		if errA != nil || errB != nil || cmplx.Abs(vb.v) < 1e-12 {
			return false
		}
		ratios = append(ratios, va.v/vb.v)
	}
	return cmplx.Abs(ratios[0]-ratios[1]) < 1e-9*(1+cmplx.Abs(ratios[0])) &&
		cmplx.Abs(ratios[0]-ratios[2]) < 1e-9*(1+cmplx.Abs(ratios[0]))
}

// A numerator with a mixed real and imaginary part ((w+i)^2 = w^2 + 2iw - 1) is never decomposed with i as
// a polynomial variable: nothing is extracted from it, and the values are still reproduced.
func TestTrigEulerPowerSplitMixedImaginaryKlwpd(t *testing.T) {
	m := eulerMergeMustParse(t, "(w^2+2*i*w-1)^2*w")
	p, tt, cc, _, ok := trigEulerPowerSplit(m, 2, "w")
	if !ok {
		t.Fatalf("split declined")
	}
	if p != nil {
		t.Errorf("a mixed real/imaginary numerator must not be decomposed, got P = %s", formatExpr(p))
	}
	if !oddParitySameValues(m, ast.NewMul(cc, tt), "w") {
		t.Errorf("c*T = %s does not reproduce M", formatExpr(ast.NewMul(cc, tt)))
	}
}

// Declines of the merge: nothing to merge or extract, radical not a top-level factor, x-free radical.
func TestTrigEulerMergeDeclinesKlwpd(t *testing.T) {
	for _, integrand := range []string{
		"sec(x)/sqrt(1-i*tan(x))",          // 1 - i tan = 2/(w^2+1): nothing to extract
		"sqrt(1+i*sin(x))",                 // one radical, squarefree numerator and denominator: nothing to extract
		"sec(x)^2*(1+sqrt(1+i*tan(x)))",    // the radical sits inside a sum
		"sqrt(a)*sec(x)*(1+i*tan(x))",      // the only radical is x-free
		"cos(x)^2*sqrt(1+i*sin(x))",        // one radical, nothing to extract
		"sec(x)*(1+i*tan(x))^2/(2+sin(x))", // no radical at all
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(integrand)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("integrand %q did not parse: %v", integrand, errs)
			}
			working, theta, thetaStr, beta, ok := oddParityPrepare(parsed, "x")
			if !ok {
				t.Fatalf("oddParityPrepare declined %q", integrand)
			}
			wVar := trigEulerFreshVar(parsed)
			if plan, merged := trigEulerMergedImage(working, theta, thetaStr, wVar, "x", beta); merged {
				t.Fatalf("the merge must not apply to %q, got image %s", integrand, formatExpr(plan.image))
			}
		})
	}
	// and a single radical WITH a perfect square merges
	_, _, _, _, plan := eulerMergePlanFor(t, "sec(c+d*x)*sqrt(a+i*a*tan(c+d*x))")
	if plan.radicals != 1 || plan.index != 2 {
		t.Errorf("one radical, index 2 expected, got %d radicals of index %d", plan.radicals, plan.index)
	}
	_, _, _, _, plan = eulerMergePlanFor(t, "sqrt(e*cos(c+d*x))*sqrt(a+i*a*tan(c+d*x))")
	if plan.radicals != 2 || plan.index != 2 {
		t.Errorf("two radicals, index 2 expected, got %d radicals of index %d", plan.radicals, plan.index)
	}
	_, _, _, _, plan = eulerMergePlanFor(t, "(d*sec(e+f*x))^(2/3)*(a+i*a*tan(e+f*x))^(5/3)")
	if plan.radicals != 2 || plan.index != 3 {
		t.Errorf("two radicals, index 3 expected, got %d radicals of index %d", plan.radicals, plan.index)
	}
}

// The final check vetoes a merged answer whose inner antiderivative is wrong. The acceptance of the merged
// image (trigEulerAcceptImage, the step the route applies to it, without the plain-image fallback) is run
// with innerIntegrateExprFn replaced by (a) the true image antiderivative carrying a certified record (the
// answer is accepted with exactProof), (b) twice that antiderivative with the same certified record (the
// independent final check REFUTES the transported answer: declined), (c) twice the antiderivative without a
// certificate (not confirmed: declined) and (d) the true antiderivative without a verification record
// (accepted: the final check confirms it).
func TestTrigEulerMergeFinalCheckKlwpd(t *testing.T) {
	const integrand = "sqrt(cos(x))*sqrt(1+i*tan(x))"
	parsed, theta, _, wVar, plan := eulerMergePlanFor(t, integrand)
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
	accept := func(proof *bool) (string, bool) {
		return trigEulerAcceptImage(parsed, theta, plan.image, plan.extras, wVar, "x", proof, nil)
	}

	install(certified)
	proof := false
	answer, ok := accept(&proof)
	if !ok || !proof {
		t.Fatalf("control: a certified correct inner answer must be accepted with exactProof, got ok=%v proof=%v", ok, proof)
	}
	if v := verifyRenderedAnswerNumeric(integrand, answer, "x"); v != renderedMatch {
		t.Fatalf("control answer is not a Match: %v (%s)", v, answer)
	}

	install(func(o *IntegrationOutcome) { certified(o); doubled(o) })
	proof = false
	if got, ok := accept(&proof); ok {
		t.Fatalf("a certified inner answer whose transport the final check refutes must be declined, got %q", got)
	}
	if proof {
		t.Errorf("declined acceptance left exactProof = true")
	}

	install(func(o *IntegrationOutcome) { uncertified(o); doubled(o) })
	if got, ok := accept(&proof); ok {
		t.Fatalf("an uncertified wrong inner answer must be declined, got %q", got)
	}

	install(uncertified)
	proof = true
	answer, ok = accept(&proof)
	if !ok {
		t.Fatalf("an uncertified but correct inner answer must be accepted on the final Match")
	}
	// (innerOutcomeEvidenceFor can still certify a simple image/antiderivative pair through the field
	// certificates, independently of the removed verification record, so exactProof is not asserted.)
	t.Logf("uncertified-record control: exactProof=%v", proof)
	if v := verifyRenderedAnswerNumeric(integrand, answer, "x"); v != renderedMatch {
		t.Fatalf("accepted answer is not a Match: %v (%s)", v, answer)
	}
}

// trigEulerCancelCommonFactors cancels identical factors across the numerator and denominator and leaves
// everything else (and the value) alone.
func TestTrigEulerCancelCommonFactorsKlwpd(t *testing.T) {
	for _, tc := range []struct{ in, want string }{
		{"(r1*r2/sqrt(g))/d*2*sqrt(g)/i", "(r1*r2*2)/(d*i)"},
		{"r1/(sqrt(g)*s)*sqrt(g)", "r1/s"},
		{"-(r1*sqrt(g))/sqrt(g)", "-r1"},
		{"r1*sqrt(g)/sqrt(h)", "r1*sqrt(g)/sqrt(h)"}, // nothing identical: unchanged
		{"r1*r2", "r1*r2"},
	} {
		in := eulerMergeMustParse(t, tc.in)
		got := trigEulerCancelCommonFactors(in)
		want := eulerMergeMustParse(t, tc.want)
		gotText := strings.Join(strings.Fields(formatExpr(got)), "")
		wantText := strings.Join(strings.Fields(formatExpr(want)), "")
		if gotText != wantText && !oddParitySameValues(got, want, "zz") {
			t.Errorf("cancel(%s) = %s, want %s", tc.in, gotText, wantText)
		}
		if !oddParitySameValues(in, got, "zz") {
			t.Errorf("cancel(%s) = %s changed the value", tc.in, gotText)
		}
	}
}
