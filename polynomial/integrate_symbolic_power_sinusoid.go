package polynomial

// A symbolic power of an affine function times one sinusoid (RUBI 5.1.2, 5.1.4, 5.1.5, batch 15):
//
//	theta^n*cos(theta),  (a+b*theta)^n*sin(3*theta),  which are the images of  arcsin(a*x)^n,
//	x*(d-c^2*d*x^2)^(3/2)*(a+b*arcsin(c*x))^n  under theta = arcsin(u)
//
// (integrate_inverse_trig_substitution.go), after the trig product is linearized.
//
// THEOREM. Let u = alpha + beta*t with beta != 0, let the sinusoid's argument be k*t + phi with k != 0, and let
// p be free of t. Put lambda = k/beta and delta = phi - lambda*alpha, so that k*t + phi = lambda*u + delta. For
// sigma = +-1 define
//
//	G_sigma = (-sigma*i/k) * exp(sigma*i*delta) * u^p * (-sigma*i*lambda*u)^(-p) * Gamma(p+1, -sigma*i*lambda*u).
//
// Then D_t G_sigma = u^p * exp(sigma*i*(k*t + phi)). Proof: this is the theorem of integrate_exp_gamma.go with
// m = p, exponent 1 and constant sigma*i*lambda (NIST Handbook 8.8.13, d/dz Gamma(a,z) = -z^(a-1)*e^(-z), and
// the chain rule), after u^(p+1)*z^(-(p+1)) = u^p*z^(-p)*(u/z) with z = -sigma*i*lambda*u, which holds for
// principal powers because both sides split off an integer power of the same base. The factor u^p*z^(-p) is
// locally constant (Corless-Jeffrey 1996) and is kept in the answer, so the formula holds on every branch.
// Hence, by Euler's formula (NIST 4.14.1-4.14.2),
//
//	int u^p*cos(k*t + phi) dt = (G_+ + G_-)/2,     int u^p*sin(k*t + phi) dt = -i*(G_+ - G_-)/2.
//
// SCOPE. p must not be a rational number: a rational exponent has its own routes (parts for a natural number,
// Si/Ci and Fresnel for -1 and half-integers), whose answers this must not replace. The theorem itself needs no
// condition on p. The answer writes the imaginary unit as i, which is what the parser reads i
// as (ast.ComplexLiteral), in the integrand too. Anything outside the shape is "not handled", never a verdict; the caller checks the
// assembled answer against its original integrand.

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// spsShape is C * base^p * trig(arg) read off a product.
type spsShape struct {
	constant ast.Expr // product of the factors free of the variable; nil is 1
	base     ast.Expr
	exponent ast.Expr
	sine     bool
	arg      ast.Expr
}

// spsCollect reads the factors of e into shape. inverse marks a denominator.
func spsCollect(e ast.Expr, inverse bool, variable string, shape *spsShape) bool {
	constant := func(c ast.Expr) {
		if shape.constant == nil {
			shape.constant = egNum(1)
		}
		if inverse {
			shape.constant = egDiv(shape.constant, c)
		} else {
			shape.constant = egMul(shape.constant, c)
		}
	}
	if !containsVariable(e, variable) {
		constant(cloneExprAST(e))
		return true
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		if n.Op != ast.UnaryMinus {
			return false
		}
		constant(egNum(-1)) // 1/(-1) = -1 in a denominator
		return spsCollect(n.Expr, inverse, variable, shape)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			return spsCollect(n.Left, inverse, variable, shape) && spsCollect(n.Right, inverse, variable, shape)
		case ast.BinaryDiv:
			return spsCollect(n.Left, inverse, variable, shape) && spsCollect(n.Right, !inverse, variable, shape)
		case ast.BinaryPow:
			if shape.base != nil || containsVariable(n.Right, variable) {
				return false
			}
			shape.base = n.Left
			shape.exponent = cloneExprAST(n.Right)
			if inverse {
				shape.exponent = egNeg(shape.exponent)
			}
			return true
		}
	case *ast.CallExpr:
		if inverse || shape.arg != nil || n.Callee == nil || len(n.Args) != 1 {
			return false
		}
		switch strings.ToLower(strings.TrimSpace(n.Callee.Name)) {
		case "sin":
			shape.sine = true
		case "cos":
		default:
			return false
		}
		shape.arg = n.Args[0]
		return true
	}
	return false
}

// spsOrZero is the intercept x of an affine function, with nil as zero.
func spsOrZero(x ast.Expr) ast.Expr {
	if x == nil {
		return egNum(0)
	}
	// invTrigAffine returns the intercept as the expression at 0 (a + b*0): drop the neutral elements.
	return rewriteNeutralElements(cloneExprAST(x))
}

// symbolicPowerSinusoidAnswer is the theorem of the file comment for e = C*u^p*sin|cos(k*t + phi), or
// ok=false when e is not of that shape.
func symbolicPowerSinusoidAnswer(e ast.Expr, variable string) (string, bool) {
	shape := &spsShape{}
	if !spsCollect(e, false, variable, shape) || shape.base == nil || shape.arg == nil {
		return "", false
	}
	// A numeric exponent belongs to the other routes.
	if _, numeric := evalNumericRationalConstant(shape.exponent); numeric {
		return "", false
	}
	beta, alpha, ok := invTrigAffine(shape.base, variable)
	if !ok {
		return "", false
	}
	k, phi, ok := invTrigAffine(shape.arg, variable)
	if !ok {
		return "", false
	}
	unit := func() ast.Expr { return ast.NewVar("i") }
	u, p := shape.base, shape.exponent
	lambda := egDiv(cloneExprAST(k), cloneExprAST(beta))
	delta := egSub(spsOrZero(phi), egMul(cloneExprAST(lambda), spsOrZero(alpha)))
	// g is G_sigma.
	g := func(sigma int64) ast.Expr {
		z := egMul(egMul(egNum(-sigma), egMul(unit(), cloneExprAST(lambda))), cloneExprAST(u))
		out := egDiv(egMul(egNum(-sigma), unit()), cloneExprAST(k))
		if !egIsNum(delta, 0) {
			out = egMul(out, egCall("exp", egMul(egMul(egNum(sigma), unit()), cloneExprAST(delta))))
		}
		out = egMul(out, ast.NewPower(cloneExprAST(u), cloneExprAST(p)))
		out = egMul(out, ast.NewPower(cloneExprAST(z), egNeg(cloneExprAST(p))))
		return egMul(out, egCall("GAMMA", egAdd(cloneExprAST(p), egNum(1)), z))
	}
	half := egRat(big.NewRat(1, 2))
	answer := egMul(half, egAdd(g(1), g(-1)))
	if shape.sine {
		answer = egMul(egMul(egNeg(unit()), half), egSub(g(1), g(-1)))
	}
	if shape.constant != nil {
		answer = egMul(shape.constant, answer)
	}
	text := strings.TrimSpace(formatExpr(answer))
	if parsed, errs := parser.Parse(text); len(errs) > 0 || parsed == nil {
		return "", false
	}
	return text, true
}
