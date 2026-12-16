package polynomial

// The theta-image of the inverse-trig substitution integrated by the polylogarithm ladder (RUBI batch 24,
// 5.1/5.2 "Special" tables):
//
//	(a+b*arcsin(c*x))^j/((f+g*x)*sqrt(d-c^2*d*x^2)),   (a+b*arcsin(c*x))/(d+e*x^2),
//	(a+b*arcsin(c*x))^2/((d+c*d*x)^(3/2)*sqrt(e-c*e*x)),   (f+g*x+h*x^2)*(a+b*arcsin(c*x))/(d+e*x)^3, ...
//
// With theta = arcsin(c*x), x = sin(theta)/c, the substitution of integrate_inverse_trig_substitution.go
// (NIST Handbook Table 4.16.3, 4.24.7-4.24.12; the radicals become cos(theta) up to a locally constant unit,
// Corless-Jeffrey 1996, Thm 5) turns the integrand into
//
//	theta^j * R(sin theta, cos theta)   (R rational, c, d, e, f, g free parameters, units kappa_i),
//
// a polynomial in theta times a rational function of E = exp(i*theta) (NIST 4.14.1, 4.14.2). That is the class
// of integrate_exp_polylog.go, whose partial fractions in E and polylogarithm ladder (NIST 25.12.1, 25.12.2)
// integrate it in theta. The trigonometric linearization of integrateImage reads only polynomials in sin and
// cos; this is the fallback of that image for trigonometric DENOMINATORS. The substitution leaves factors such
// as cos(theta)/cos(theta) that the exp-polylog reader would turn into a denominator of degree above 2 in E,
// so the image is first reduced as a power product (itsFactors): the net power of cos(theta) is formed and the
// denominator factors stay FACTORED, as the ladder reads powers of a linear form in E (the field builder's
// expanded normal form of (d+e*sin(theta))^3 is not a cube to it). A denominator d + e*sin(theta)^2 (RUBI
// (a+b*arcsin(c*x))/(d+e*x^2)) is split as -e*(r - sin(theta))*(r + sin(theta)), r^2 = -d/e, an identity of
// polynomials for either root; the two factors are quadratics in E of ONE discriminant, which the ladder's
// field holds (the device of integrate_bppf_theta_substitution.go). The answer is written back by backSubstitute and accepted only by
// the complex-AD certificate and the real-axis check of the caller against the ORIGINAL integrand; a decline
// is "not handled", never a verdict.

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// integrateImagePolylog integrates the theta-image by the exp-polylog ladder; the circular families only.
func (s *invTrigSubstitution) integrateImagePolylog(_ ast.Expr, params []string) (string, bool) {
	if s.family.hyperbolic || s.rawImg == nil {
		return "", false
	}
	return s.polylogOfProduct(s.rawImg, params)
}

// polylogOfProduct integrates a power-product image (see the file comment) by the ladder.
func (s *invTrigSubstitution) polylogOfProduct(raw ast.Expr, params []string) (string, bool) {
	coef, facs, order, ok := itsFactors(raw)
	if !ok {
		return "", false
	}
	all := append(append([]string(nil), params...), s.kappas...)
	rho := freshVariableName("rho", raw)
	var root ast.Expr
	var rootKey string
	sinCall := ast.NewCall("sin", ast.NewVar(s.theta))
	sigma := freshVariableName("sigma", raw)
	eng := &sfbpEngine{variable: sigma, params: append(append([]string(nil), all...), s.theta, rho), inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	out := ast.Expr(ast.NewNumberLiteral(coef))
	for _, key := range order {
		f := facs[key]
		if f.exp.Sign() == 0 {
			continue
		}
		base := f.base
		// d + e*sin(theta)^2 (arcsin) or d + e*cos(theta)^2 (arccos, the mirror) as -e (r - T)(r + T)
		for _, trig := range []string{"sin", "cos"} {
			if !f.exp.IsInt() || f.exp.Sign() >= 0 || !sfbpKeyHasCall(base, trig) || sfbpKeyHasCall(base, map[string]string{"sin": "cos", "cos": "sin"}[trig]) {
				continue
			}
			call := sinCall
			if trig == "cos" {
				call = ast.NewCall("cos", ast.NewVar(s.theta))
			}
			asSigma := substituteCallAST(cloneExprAST(base), trig, ast.NewVar(sigma))
			if d, e, isQ := bppfEvenQuadratic(asSigma, eng); isQ {
				ratio := eng.tidy(sfbpNegate(ast.NewDiv(cloneExprAST(d), cloneExprAST(e))))
				if rootKey == "" {
					rootKey, root = sfbpKey(ratio), ast.NewCall("sqrt", ratio)
				}
				if sfbpKey(ratio) != rootKey {
					return "", false // two discriminants: outside the field of the ladder
				}
				r := ast.NewVar(rho)
				base = ast.NewMul(sfbpNegate(cloneExprAST(e)), ast.NewMul(ast.NewSub(r, cloneExprAST(call)), ast.NewAdd(cloneExprAST(r), cloneExprAST(call))))
			}
			break
		}
		out = ast.NewMul(out, ast.NewPower(base, ast.NewNumberLiteral(new(big.Rat).Set(f.exp))))
	}
	text, okA := expPolylogAnswer(out, s.theta)
	if !okA {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			os.Stderr.WriteString("inverse-trig polylog image declined: " + sfbpKey(out) + "\n")
		}
		return "", false
	}
	if root == nil {
		return text, true
	}
	parsed, errs := parser.Parse(text)
	if errs != nil && len(errs) > 0 || parsed == nil {
		return "", false
	}
	return strings.TrimSpace(formatExpr(substituteSymbolAST(parsed, rho, root))), true
}

// sfbpKeyHasCall reports a call named name anywhere in e.
func sfbpKeyHasCall(e ast.Expr, name string) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			if v.Callee != nil && strings.EqualFold(v.Callee.Name, name) {
				found = true
			}
			for _, a := range v.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return found
}

// substituteCallAST replaces every call named name (one argument) by repl.
func substituteCallAST(e ast.Expr, name string, repl ast.Expr) ast.Expr {
	switch v := e.(type) {
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: v.Op, Left: substituteCallAST(v.Left, name, repl), Right: substituteCallAST(v.Right, name, repl)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: v.Op, Expr: substituteCallAST(v.Expr, name, repl)}
	case *ast.CallExpr:
		if v.Callee != nil && strings.EqualFold(v.Callee.Name, name) && len(v.Args) == 1 {
			return cloneExprAST(repl)
		}
		args := make([]ast.Expr, len(v.Args))
		for i, a := range v.Args {
			args[i] = substituteCallAST(a, name, repl)
		}
		return &ast.CallExpr{Callee: v.Callee, Args: args}
	}
	return cloneExprAST(e)
}

// imageMaxTrigPower is the largest |n| over the factors f(theta)^n of the image with f a circular
// function of theta and n an integer literal (1 for a bare call, 0 when there is none).
func imageMaxTrigPower(e ast.Expr, theta string) int {
	switch n := e.(type) {
	case *ast.CallExpr:
		best := 0
		if trigLinIsTrigCall(n, theta) {
			best = 1
		}
		for _, a := range n.Args {
			best = maxInt(best, imageMaxTrigPower(a, theta))
		}
		return best
	case *ast.BinaryExpr:
		best := maxInt(imageMaxTrigPower(n.Left, theta), imageMaxTrigPower(n.Right, theta))
		call, isCall := n.Left.(*ast.CallExpr)
		if n.Op != ast.BinaryPow || !isCall || !trigLinIsTrigCall(call, theta) {
			return best
		}
		lit, isLit := extractSimpleRationalLiteral(n.Right)
		if !isLit || lit == nil || !lit.IsInt() || !lit.Num().IsInt64() {
			return best
		}
		p := lit.Num().Int64()
		if p < 0 {
			p = -p
		}
		if p > 1<<20 {
			p = 1 << 20
		}
		return maxInt(best, int(p))
	case *ast.UnaryExpr:
		return imageMaxTrigPower(n.Expr, theta)
	}
	return 0
}

// integrateImagePipeline hands an image that carries exp(theta) or a constant raised to a power of theta
// (e^arcsin(a*x)/x -> e^theta*cos(theta)/sin(theta)) to the pipeline as an unnested request in theta: its
// exponential-trigonometric chart gives the Gauss 2F1 in exp(2*i*theta) (RUBI 5.1: hypergeometric answers).
// Only that class is sent, so that no other image pays for a full pipeline run.
func (s *invTrigSubstitution) integrateImagePipeline(img ast.Expr, params []string) (string, bool) {
	if s.family.hyperbolic || !imageHasThetaExponential(img, s.theta) {
		return "", false
	}
	// Scope by shape (Ferratica-mrc5h): this request carries no deadline and no work meter, and its
	// cost grows without bound in the powers of sin(theta) and cos(theta): the core's map to the tangent
	// monomial has degree about twice the total power, and successive stages repeat it. Measured on
	// e^(5*i*arctan(a*x))*x^2/(c+a^2*c*x^2)^(k/2), whose image here carries cos(theta)^(-k): k = 15 took 45 s,
	// k = 17 68 s, k = 19 77 s, and k = 27 (RUBI 5.3.4 rows 379 and 384) over 30 minutes. The bound is the
	// linearizer's own (trigLinMaxPower): a power it refuses is not sent here either. Of the 373 corpus rows
	// with an exponential of an inverse circular function, 163 images reach this point with powers 1 to 6,
	// and only those two rows with more (27). A decline is "not handled by this route"; the caller goes on
	// to the next route.
	if power := imageMaxTrigPower(img, s.theta); power > trigLinMaxPower {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "inverse-trig image pipeline declined: trigonometric power %d above the bound %d\n", power, trigLinMaxPower)
		}
		return "", false
	}
	all := append(append([]string(nil), params...), s.kappas...)
	inner := &IntegrateOptions{
		Params:          all,
		AllowSplit:      true,
		AllowHeuristics: true,
		Verify:          false,
		DisplayMode:     AlgebraicLogDisplayExplicit,
	}
	out, err := IntegrateExpr(strings.TrimSpace(formatExpr(img)), s.theta, inner)
	if err != nil || out == nil || outcomeHasNoAntiderivative(out) {
		return "", false
	}
	v := normalizeRedundantSymbolParens(normalizeKeptPatternResult(out.Formatted))
	if strings.TrimSpace(v) == "" || isNonElementaryOutputString(v) || strings.Contains(v, UndecidedIntegralText) || answerHasRootSum(v) {
		return "", false
	}
	return v, true
}

// imageHasThetaExponential reports exp(f(theta)) or k^f(theta) with f depending on theta.
func imageHasThetaExponential(e ast.Expr, theta string) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "exp") && len(n.Args) == 1 && containsVariable(n.Args[0], theta) {
			return true
		}
		for _, a := range n.Args {
			if imageHasThetaExponential(a, theta) {
				return true
			}
		}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow && !containsVariable(n.Left, theta) && containsVariable(n.Right, theta) {
			return true
		}
		return imageHasThetaExponential(n.Left, theta) || imageHasThetaExponential(n.Right, theta)
	case *ast.UnaryExpr:
		return imageHasThetaExponential(n.Expr, theta)
	}
	return false
}
