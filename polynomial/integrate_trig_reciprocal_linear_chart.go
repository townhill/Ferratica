package polynomial

// The reciprocal charts V = csc(theta), V = sec(theta) of the trig linear-form chart (RUBI 4.5.1 / 4.6.1:
// csc(e+f*x)^k*(a+b*csc(e+f*x))^m, sec(e+f*x)^k*(a+b*sec(e+f*x))^m), by a Moebius step on the chart image.
//
// THE STEP. Let the sine chart (U = sin(theta), integrate_trig_linear_chart.go) read F as
//
//	F dx = K * U^e0 (1+U)^p (1-U)^q (1+c*U)^e1 P(U) dU / beta,   deg P = d,   K locally constant.
//
// With V = 1/U = csc(theta), dU = -dV/V^2 (the chain rule, as for the odd-parity reciprocal charts of
// integrate_trig_reciprocal_chart.go). As values, up to factors whose logarithmic derivative is zero, i.e.
// locally constant units (Corless-Jeffrey, The Unwinding Number, SIGSAM Bulletin 30(2) (1996), Thm 1-5,
// pp.30-31),
//
//	(1 + 1/V)^p = V^(-p) (1+V)^p,   (1 - 1/V)^q = V^(-q) (V-1)^q = (-1)^q V^(-q) (1-V)^q,
//	(1 + c/V)^e1 = V^(-e1) (V+c)^e1 = c^e1 V^(-e1) (1 + V/c)^e1,   P(1/V) = V^(-d) P*(V),
//
// where P*(V) = V^d P(1/V) is P with its coefficients reversed (an identity of polynomials). Hence
//
//	F dx = K' * V^E (1+V)^p (1-V)^q (1+V/c)^e1 P*(V) dV,   E = -(e0 + p + q + e1 + d) - 2:
//
// the V image has the shape of a chart image again, and the power of V is minus the sum of all the
// U-exponents (deg P counted) minus 2. The monomial U^e0 of the sine chart is gone whenever E is an integer:
// E = 0 leaves no form, and E >= 1 is a polynomial cofactor (the Bernstein basis of trigChartBernstein, no new
// base). So csc(theta)^k (a+b*csc(theta))^m, which the sine chart reads as U^(-k-m) (b+a*U)^m (1-U^2)^(-1/2) --
// four forms with non-integer exponents, beyond Appell F1 -- has the V image
// V^(k-1) (a+b*V)^m (1-V)^(-1/2) (1+V)^(-1/2): three forms for k = 1 (Appell F1, NIST Handbook 16.13.1 as in
// the header of integrate_trig_linear_chart.go), and the cofactor V^(k-1) for k >= 2. The cosine chart and
// V = sec(theta) are the mirror image. A non-integer E leaves four forms in V too, and the step declines.
//
// It is the chart with csc (sec) KEPT and cot (tan) the companion: D csc = -beta*csc*cot and cot^2 = csc^2 - 1
// give csc^a cot^b G(csc) dx = -V^(a-1) (V^2-1)^((b-1)/2) G(V) dV / beta, the exact mirror of the sine chart.
// The Moebius step derives that image from the sine-chart reading, so every reading of the sine chart
// (Laurent factors, mixed sums, polynomial cofactors) carries over.
//
// THE ANSWER. With H a primitive of the V image g, the answer is unit * H(V(theta)), unit = F/(D V * g(V)),
// D csc(theta) = -beta*csc(theta)*cot(theta), D sec(theta) = beta*sec(theta)*tan(theta): F dx = K' g(V) dV
// means the unit is K', locally constant, and it is printed as written (build). The route's certificate
// (verifyHypergeometricAnswerByComplexAD against the integrand) is what ships.

import (
	"math/big"

	"ferratica/ast"
)

// keptDerivative is D kept(theta): beta*cos, -beta*sin, -beta*csc*cot, beta*sec*tan.
func (in *trigChartIntegrand) keptDerivative() ast.Expr {
	call := func(fn string) ast.Expr { return ast.NewCall(fn, cloneExprAST(in.theta)) }
	beta := cloneExprAST(in.beta)
	switch in.kept {
	case "cos":
		return negateExprAST(ast.NewMul(beta, call("sin")))
	case "csc":
		return negateExprAST(ast.NewMul(beta, ast.NewMul(call("csc"), call("cot"))))
	case "sec":
		return ast.NewMul(beta, ast.NewMul(call("sec"), call("tan")))
	}
	return ast.NewMul(beta, call("cos"))
}

// reciprocal is the V image of the header (V = csc for the sine chart, sec for the cosine chart). ok=false for
// an image with a generic factor (no product of linear forms after the step) or a cofactor past the degree bound.
func (in *trigChartIntegrand) reciprocal() (*trigChartIntegrand, bool) {
	kept, companion := "csc", "cot"
	switch in.kept {
	case "sin":
	case "cos":
		kept, companion = "sec", "tan"
	default:
		return nil, false
	}
	if len(in.generic) > 0 {
		return nil, false
	}
	out := &trigChartIntegrand{kept: kept, companion: companion, theta: in.theta, beta: in.beta, thetaStr: in.thetaStr,
		plus: in.plus.clone(), minus: in.minus.clone(), monoExp: newExpForm(nil), laurent: in.laurent, legacyBase: in.legacyBase}
	d := len(in.cofactor) - 1
	e := newExpForm(big.NewRat(-2-int64(d), 1)).plus(in.plus.neg()).plus(in.minus.neg())
	if in.hasMono {
		e = e.plus(in.monoExp.neg()) // U^e0, filed as in.mono or as in.extra (lambda = 0) by settleMonomial
	}
	if in.extra != nil && sicfNonzero(in.extra.lambda) {
		// lambda + mu/V = V^-1 mu (1 + (lambda/mu) V)
		e = e.plus(in.extra.exp.neg())
		out.extra = &trigChartLinear{lambda: sicfInt(1), mu: sicfDiv(in.extra.lambda, in.extra.mu), exp: in.extra.exp.clone()}
	}
	rev := make([]sicfCoef, d+1)
	for k, c := range in.cofactor {
		rev[d-k] = c
	}
	out.cofactor = sicfPolyTrim(rev)
	if !e.isZero() {
		out.monoExp, out.hasMono = e, true
	}
	out.settleMonomial()
	return out, len(out.cofactor)-1 <= trigChartMaxCofactorDegree
}

// trigChartReciprocalAnswer reads expr in the sine and cosine charts (without, then with, the Laurent readings)
// and builds the primitive in the reciprocal chart of each reading; ok=false when none builds.
func trigChartReciprocalAnswer(expr, working, theta ast.Expr, thetaStr string, beta ast.Expr, variable string, params []string, legacy bool) (string, bool) {
	for _, laurent := range []bool{false, true} {
		for _, kept := range []string{"sin", "cos"} {
			in, ok := trigChartRead(working, theta, thetaStr, beta, kept, variable, params, laurent)
			if !ok {
				continue
			}
			in.legacyBase = legacy
			rec, ok := in.reciprocal()
			if !ok {
				continue
			}
			if answer, ok := rec.build(expr, working, variable); ok {
				return answer, true
			}
		}
	}
	return "", false
}
