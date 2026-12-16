package polynomial

// R(tan A, sqrt(polynomial in tan A)) with A = p*x + q: the tangent pullback to the quartic elliptic routes
// (RUBI 4.3.9, trig^m (a + b tan^n + c tan^(2n))^p; HANG_INVESTIGATION_20261126.md, Ferratica-zwgwm).
// Post-failure route, outermost request only.
//
// WHY THE EXISTING ROUTES DECLINE. The image of the integrand under u = tan A is a rational function of u times a
// half-integer power of a quartic in u, which the quartic elliptic routes answer in Legendre F, E, Pi. But the image
// was only ever integrated as a NESTED request (odd-parity chain, derivative-divides), and every elliptic route
// declines there by design (ceOutermostRequest: a last-resort route must not run inside other routes'
// sub-integrations). The trig-elliptic route reads one radical LINEAR in sin, cos or sin^2 and declines a radicand
// quadratic in tan^2.
//
// MATHEMATICS. With u = tan(p x + q), dx = du / (p (1 + u^2)), so int f(tan A) dx = H(tan A) for any H with
// H'(u) = f(u) / (p (1 + u^2)) (chain rule; tan is analytic, and the substitution replaces the call tan A by the
// symbol u without merging, splitting or extracting any radical, so there is no unit to track: Corless-Jeffrey,
// The Unwinding Number, Sect. 3). cot A is 1/u.
//
// NO RE-ENTRY, ONE LEVEL. The image has no trigonometric call, so this route cannot fire on it. The quartic routes
// are called DIRECTLY on the image (not through a nested pipeline), so their own outermost-request guards hold
// exactly when this route's does.
//
// POLICY. A proved verdict stays the outcome (user decision 2026-11-25, Ferratica-d3ix8), as in the quartic
// routes themselves: every answer of this route names a Legendre integral.
//
// ACCEPTANCE. Only verifyHypergeometricAnswerByComplexAD against the ORIGINAL integrand decides; an image answer
// that does not certify after the back-substitution is discarded. Answers are generic in the parameters, like
// every parametric answer of the engine.

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tanPullbackImage returns the image f(u) / (p (1 + u^2)) of expr under u = tan(A), the argument A and ok. It
// requires every occurrence of the variable to lie inside tan(A) or cot(A) for ONE affine A, and a fractional power
// (or sqrt) whose base depends on the variable: without a radical the integrand is rational in tan A and elementary.
func tanPullbackImage(parsed ast.Expr, variable, uVar string) (image, arg ast.Expr, ok bool) {
	argKey := ""
	hasRadical := false
	bad := false
	var rewrite func(ast.Expr) ast.Expr
	rewrite = func(n ast.Expr) ast.Expr {
		if bad || n == nil || !containsVariable(n, variable) {
			return n
		}
		switch v := n.(type) {
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow {
				if containsVariable(v.Right, variable) {
					bad = true
					return n
				}
				// cot(A)^n is u^(-n), written as one power: the quartic routes read (1/u)^n as an opaque factor.
				if c, isCall := v.Left.(*ast.CallExpr); isCall && c.Callee != nil && strings.EqualFold(c.Callee.Name, "cot") && len(c.Args) == 1 {
					if r, isRat := ratOfExpr(v.Right); isRat && r.IsInt() {
						if inner := rewrite(v.Left); !bad {
							_ = inner // registers the argument A
							return ast.NewPower(ast.NewVar(uVar), ast.NewInteger(new(big.Int).Neg(r.Num())))
						}
						return n
					}
				}
				if r, isRat := ratOfExpr(v.Right); !isRat || !r.IsInt() {
					hasRadical = true
				}
			}
			return &ast.BinaryExpr{Op: v.Op, Left: rewrite(v.Left), Right: rewrite(v.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: v.Op, Expr: rewrite(v.Expr)}
		case *ast.CallExpr:
			if v.Callee == nil || len(v.Args) != 1 {
				bad = true
				return n
			}
			name := strings.ToLower(v.Callee.Name)
			switch name {
			case "sqrt":
				hasRadical = true
				return ast.NewCall(v.Callee.Name, rewrite(v.Args[0]))
			case "tan", "cot":
				key := strings.TrimSpace(formatExpr(v.Args[0]))
				if argKey == "" {
					argKey, arg = key, v.Args[0]
				} else if key != argKey {
					bad = true
					return n
				}
				if name == "tan" {
					return ast.NewVar(uVar)
				}
				return ast.NewPower(ast.NewVar(uVar), ast.NewInteger(big.NewInt(-1)))
			}
		}
		bad = true // the bare variable, or a call this route does not read
		return n
	}
	fu := rewrite(cloneExprAST(parsed))
	if bad || arg == nil || !hasRadical || containsVariable(fu, variable) {
		return nil, nil, false
	}
	slope, _, okA := invTrigAffine(arg, variable)
	if !okA {
		return nil, nil, false
	}
	u := ast.NewVar(uVar)
	jac := ast.NewMul(cloneExprAST(slope), ast.NewAdd(sfbpOne(), ast.NewMul(u, ast.NewVar(uVar))))
	return ast.NewDiv(fu, jac), arg, true
}

// tangentQuarticPullbackFallbackOutcome is the post-failure route of integrateExprPipeline.
func tangentQuarticPullbackFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (out *IntegrationOutcome, ok bool) {
	if !ceOutermostRequest(opts) || outcomeProvesNonElementary(failed) {
		return nil, false
	}
	defer func() {
		if r := recover(); r != nil {
			out, ok = nil, false
		}
	}()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	uVar := freshVariableName("u", parsed)
	image, arg, okI := tanPullbackImage(parsed, variable, uVar)
	if !okI {
		return nil, false
	}
	debug := os.Getenv("BL_PREEXACT_DECISIONS") != ""
	hText := strings.TrimSpace(formatExpr(image))
	if debug {
		fmt.Fprintf(os.Stderr, "tangent-quartic-pullback: image %q in %s\n", hText, uVar)
	}
	// The quartic routes in the order the pipeline runs them on an outermost request. failed is not passed on: it
	// is the outcome of the ORIGINAL request (the proof check is made above).
	//
	// NOT CALLED: quarticEllipticParamFallbackOutcome, the route for a general quartic with parameters in its
	// coefficients. Its exact arithmetic over Q(parameters, roots) is not bounded by the work meter in practice: on
	// the image of cot(d+e*x)^2*sqrt(a+b*tan(d+e*x)^2+c*tan(d+e*x)^4) it ran past 7 minutes inside the multivariate
	// gcd, where the row had been an Undecided in 25 s. So a parametric quartic in tan A that is not even is left
	// undecided here (a scope limit, not a verdict); a numeric one goes to quarticEllipticFallbackOutcome.
	for _, route := range []func(string, string, *IntegrationOutcome, *IntegrateOptions, Tracer) (*IntegrationOutcome, bool){
		quarticEllipticFallbackOutcome, quarticEvenReparamFallbackOutcome,
	} {
		inner, okR := route(hText, uVar, nil, opts, nil)
		if !okR || inner == nil || strings.TrimSpace(inner.Formatted) == "" {
			continue
		}
		parsedH, perrs := parser.Parse(inner.Formatted)
		if len(perrs) > 0 || parsedH == nil {
			continue
		}
		tanA := ast.NewCall("tan", cloneExprAST(arg))
		answer := strings.TrimSpace(formatExpr(substituteSymbolAST(parsedH, uVar, tanA)))
		ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
		if !ver.Certifies() {
			if debug {
				fmt.Fprintf(os.Stderr, "tangent-quartic-pullback: not certified on %q (%s)\n", expr, ver.Details)
			}
			continue
		}
		reason := "Substitution u = tan(A), A affine in the variable: the image f(u)/(A'(1+u^2)) is a rational function of u times a " +
			"half-integer power of a quartic, integrated by the quartic elliptic routes in Legendre F, E, Pi (NIST Handbook 19.2.4, " +
			"19.2.5, 19.2.7, 19.29) and substituted back; the answer was checked against the original integrand."
		if failed != nil {
			reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
		}
		return sfbpOutcome(expr, variable, opts, user, answer, ver, "tangent-quartic-pullback", "Tangent Pullback to Quartic Elliptic Reduction", reason), true
	}
	return nil, false
}
