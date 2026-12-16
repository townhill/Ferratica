package polynomial

// A tangent-chart certificate of non-elementarity, and the two places that use it (Ferratica-mjw0q).
//
// THE CERTIFICATE is the one the gated pre-core run already ships on (integrate_trig_tangent_two_powers_precore.go,
// ttpReadImage + nonElementary): the tangent-chart image is h(u) = K * L_1^m * L_2^n * N(u) / prod P_k^(n_k) with m
// not rational and a simple pole P_k where t'/t is regular, so by Bronstein, Symbolic Integration I,
// Theorem 5.9.1 (pp.160-161) and Lemma 6.1.1 (p.182) h has no elementary antiderivative over C(u); the chart only
// rescales the derivation, so the integrand has none over C(x) either. Every inequality is proved by exact
// evaluation at a rational parameter point; a failed proof is no certificate.
//
// USE 1, the parallel-Risch pipeline (tangentCertificateProvesNonElementary): both searches of
// tryParallelRischPipeline build only elementary candidates, so a proof that none exists excludes them all and no
// answer can change. The certificate is read off a trig integrand, or directly off an integrand that already is a
// chart image (the nested requests of the chart and derivative-divides routes send such images).
//
// USE 2, the pre-exact Euler chart (tryIntegrateTrigEulerChart, w = exp(i*theta)) declines a certified integrand.
// On the RUBI 4.3.2.1 rows (a+i*a*tan(e+f*x))^m*(c+d*tan(e+f*x))^(3/2) and ^m/(c+d*tan(e+f*x))^(3/2) its nested
// request on the w-image (a radical of a degree-6 or degree-12 polynomial in w over Q(i)(a, c, d, f, m)) ran SPDE,
// normal denominators and Risch DEs over the radical tower past the 10-minute RUBI limit, and returned nothing;
// the answer came from the post-failure tangent special-image route in 0.04 s. This IS a behaviour change: under
// the certificate no route can return an elementary antiderivative, but the chart's nested request can still end
// in a special-function answer. On the A/B screen of the 196 RUBI 4.3 rows with i and a symbolic exponent (300 s
// per row) no PASS was lost; rows 319-322 ((d*tan)^n*(a+i*a*tan)^(k/2)) lost their exp(i*theta)-form answers and
// got tan-form Appell F1 answers from later routes. The odd-parity tangent chain is NOT skipped: on main it
// answers tan(x)^m (2F1) and (1+tan(x))^m (AppellF1) through its nested requests, and skipping it changed the
// answers of rows such as (a+i*a*tan)*(c+d*tan)^n (row 1175: -i*tan printed as sqrt(1)/sqrt(-1)*tan). A skip is
// "not handled", never a verdict.

import (
	"ferratica/ast"
)

// ttpCertifiedNonElementary reports a PROOF that expr has no elementary antiderivative in variable: some tangent
// or cotangent chart image passes the certificate of the gated pre-core run (ttpReadImage, nonElementary).
// false decides nothing.
func ttpCertifiedNonElementary(expr ast.Expr, variable string, params []string) (certified bool) {
	defer func() {
		if recover() != nil {
			certified = false
		}
	}()
	if expr == nil || variable == "" || !ttpPreCoreShape(expr, variable) {
		return false
	}
	parsed := cloneExprAST(expr)
	working, theta, thetaStr, beta, ok := oddParityPrepare(parsed, variable)
	if !ok || theta == nil {
		return false
	}
	if len(params) == 0 {
		params = extractSymbolicParams(parsed, variable)
	}
	uVar := freshVariableName("u", parsed)
	for _, cot := range []bool{false, true} {
		b := &tangentChartBuilder{thetaStr: thetaStr, variable: variable, uVar: uVar, cot: cot, rationalRadicands: true}
		image, _, okI := b.ttsiImage(cloneExprAST(working), theta, beta)
		if !okI || image == nil || containsVariable(image, variable) {
			continue
		}
		if r, okR := ttpReadImage(image, uVar, params); okR && r.nonElementary() {
			return true
		}
	}
	return false
}

// tangentCertificateProvesNonElementary is the obstruction the parallel-Risch pipeline honours
// (tryParallelRischPipeline): its two searches build only elementary candidates, so a proof that none exists
// excludes them all and changes no answer. The proof is the tangent-chart certificate of a trig integrand, or the
// same certificate read directly off an integrand that already is a chart image h(u) = K * L_1^m * L_2^n * N(u) /
// prod P_k^(n_k) (the nested requests of derivative-divides send exactly such images; on RUBI 4.3.2.1 row 1189,
// (a+i*a*tan(e+f*x))^m/(c+d*tan(e+f*x))^(5/2), Phase 4 took about 150 s per call on them), or the generalized
// certificate with polynomial bases (powerImageCertifiedNonElementary) read off such an image after a further
// algebraic change of variable.
func tangentCertificateProvesNonElementary(parsed ast.Expr, variable string, builder *FieldBuilder) (certified bool) {
	defer func() {
		if recover() != nil {
			certified = false
		}
	}()
	var params []string
	if builder != nil {
		for p := range builder.Parameters {
			params = append(params, p)
		}
	}
	if len(params) == 0 {
		params = extractSymbolicParams(parsed, variable)
	}
	if containsTrigCall(parsed) {
		return ttpCertifiedNonElementary(parsed, variable, params)
	}
	if !ttpImageShape(parsed, variable) {
		return false
	}
	if r, ok := ttpReadImage(cloneExprAST(parsed), variable, params); ok && r.nonElementary() {
		return true
	}
	// The same proof with polynomial power bases and pole factors (power_image_nonelementary_certificate.go,
	// Ferratica-deui2): the v-images v^2 = c + d*u of those nested requests.
	return powerImageCertifiedNonElementary(parsed, variable, params)
}

// ttpImageShape is the cheap shape test of an image in the variable: no function call at all, and a power of an
// expression in the variable whose exponent is free of it and not a numeric literal.
func ttpImageShape(e ast.Expr, variable string) bool {
	symbolic, okAll := false, true
	var walk func(n ast.Expr)
	walk = func(n ast.Expr) {
		if !okAll {
			return
		}
		switch t := n.(type) {
		case *ast.CallExpr:
			okAll = false
		case *ast.BinaryExpr:
			if t.Op == ast.BinaryPow && containsVariable(t.Left, variable) && !containsVariable(t.Right, variable) {
				if _, lit := evalNumericRationalConstant(t.Right); !lit {
					symbolic = true
				}
			}
			walk(t.Left)
			walk(t.Right)
		case *ast.UnaryExpr:
			walk(t.Expr)
		}
	}
	walk(e)
	return okAll && symbolic
}

// trigChartsSkipProvedNonElementary is USE 2 of the file comment, for the pre-exact Euler chart.
func trigChartsSkipProvedNonElementary(expr ast.Expr, variable string, parent *IntegrateOptions) bool {
	var params []string
	if parent != nil {
		params = parent.Params
	}
	return ttpCertifiedNonElementary(expr, variable, params)
}
