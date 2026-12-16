package polynomial

// Rational cofactors of an affine sine, cosine, hyperbolic sine or hyperbolic
// cosine (Ferratica-p7n1z for sin/cos; RUBI batch 16, section 6.2.2,
// for sinh/cosh). The decomposition is certified by the shared hyperexponential
// partial-fraction engine. The polynomial and pole recurrences below are
// product-rule identities; the pole recurrence terminates at Si/Ci (circular)
// or Shi/Chi (hyperbolic), with the original phase retained.
//
// With theta = offset + slope*x, w = alpha + beta*x (or w = x - root, beta = 1),
// phase = offset - slope*alpha/beta (resp. offset + slope*root) and
// u = slope*w/beta, so that theta = phase + u and u' = slope:
//
//	circular   int x^n sin   = -x^n cos/slope + (n/slope) int x^(n-1) cos
//	           int x^n cos   =  x^n sin/slope - (n/slope) int x^(n-1) sin
//	hyperbolic int x^n sinh  =  x^n cosh/slope - (n/slope) int x^(n-1) cosh
//	           int x^n cosh  =  x^n sinh/slope - (n/slope) int x^(n-1) sinh
//
// (both hyperbolic recurrences subtract: d/dx cosh = +sinh, unlike d/dx cos =
// -sin). For a pole of order m >= 2, integrating by parts against
// D(w^(1-m)) = -(m-1)*beta*w^(-m):
//
//	int cos/w^m  = -cos/((m-1)*beta*w^(m-1))  - (slope/((m-1)*beta)) int sin/w^(m-1)
//	int sin/w^m  = -sin/((m-1)*beta*w^(m-1))  + (slope/((m-1)*beta)) int cos/w^(m-1)
//	int cosh/w^m = -cosh/((m-1)*beta*w^(m-1)) + (slope/((m-1)*beta)) int sinh/w^(m-1)
//	int sinh/w^m = -sinh/((m-1)*beta*w^(m-1)) + (slope/((m-1)*beta)) int cosh/w^(m-1)
//
// and the simple pole is dx/w = du/(beta*u), expanded with the addition
// formulas at theta = phase + u:
//
//	int sin/w   = (cos(phase) Si(u)  + sin(phase) Ci(u))/beta
//	int cos/w   = (cos(phase) Ci(u)  - sin(phase) Si(u))/beta
//	int sinh/w  = (sinh(phase) Chi(u) + cosh(phase) Shi(u))/beta
//	int cosh/w  = (cosh(phase) Chi(u) + sinh(phase) Shi(u))/beta
//
// using Si' = sin(u)/u, Ci' = cos(u)/u, Shi' = sinh(u)/u, Chi' = cosh(u)/u
// (NIST Digital Library of Mathematical Functions, section 6.2: Si is 6.2.9,
// Ci is 6.2.11, Shi is 6.2.15, Chi is 6.2.16, checked against dlmf.nist.gov/6.2
// on 2026-11-01; Chapter 6 is not among the repo's DLMF PDFs).
//
// Source: Bronstein, Symbolic Integration I, section 1.3, printed pp.14-17
// (Bronstein/PDFs/1 Algebraic Preliminaries.pdf, visually checked). The local
// series below compute the principal parts over K[z]/D(z) before evaluating at
// every root; no choice of a radical branch changes the complete root set.
// Expanded multiplicities use the existing Yun squarefree factorization,
// section 1.7, printed p.32 (same chapter PDF, visually checked).
import (
	"math/big"
	"strings"

	"ferratica/ast"
)

func rationalAffineTrigPrimitive(expr ast.Expr, variable string) (string, bool) {
	nums, dens, sign := collectMulFactors(expr)
	var trig *ast.CallExpr
	var kind string
	var rest []ast.Expr
	for _, factor := range nums {
		if call, name, ok := asAffineTrigOrHyperbolicCall(factor); ok && exprDependsOnVariable(call, variable) {
			if trig != nil {
				return "", false
			}
			trig, kind = call, name
		} else {
			rest = append(rest, factor)
		}
	}
	if trig == nil {
		return "", false
	}
	arg, err := BuildPolyOverField(trig.Args[0], variable)
	if err != nil || arg == nil || arg.Degree() != 1 {
		return "", false
	}
	slope, ok := rationalFuncDisplayAST(coeffAtPolyOverField(arg, 1))
	if !ok {
		return "", false
	}
	offset, ok := rationalFuncDisplayAST(coeffAtPolyOverField(arg, 0))
	if !ok {
		return "", false
	}
	num := buildMulFromFactors(rest)
	if sign < 0 {
		num = negateExprAST(num)
	}
	den := buildMulFromFactors(dens)
	if !rationalTrigCofactorIsRational(num, variable) || !rationalTrigCofactorIsRational(den, variable) {
		return "", false
	}
	if !numeratorIsPolynomialInVar(num, variable) || !numeratorIsPolynomialInVar(den, variable) {
		return "", false
	}
	residual := ast.NewDiv(num, den)
	data, ok := buildHyperexpAffinePartialFractions(residual, num, den, variable)
	if !ok {
		return rationalTrigAlgebraicPoles(num, den, trig.Args[0], slope, offset, kind, variable)
	}
	if data == nil || !data.certified {
		return "", false
	}
	var terms []ast.Expr
	if poly := data.pf.PolynomialPart; poly != nil {
		for degree := 0; degree <= poly.Degree(); degree++ {
			coeff := coeffAtPolyOverField(poly, degree)
			if coeff.IsZero() {
				continue
			}
			c, ok := rationalFuncDisplayAST(coeff)
			if !ok {
				return "", false
			}
			terms = append(terms, ast.NewMul(c, rationalTrigPolynomialPrimitive(kind, trig.Args[0], slope, degree, variable)))
		}
	}
	for i, term := range data.pf.Terms {
		factor := data.factors[i]
		alpha, okA := rationalFuncDisplayAST(factor.alpha)
		beta, okB := rationalFuncDisplayAST(factor.beta)
		if !okA || !okB {
			return "", false
		}
		w := ast.NewAdd(alpha, ast.NewMul(cloneExprAST(beta), ast.NewVariable(variable)))
		phase := ast.NewSub(cloneExprAST(offset), ast.NewDiv(ast.NewMul(cloneExprAST(slope), cloneExprAST(alpha)), cloneExprAST(beta)))
		for j, numerator := range term.Numerators {
			if numerator == nil || numerator.IsZero() {
				continue
			}
			if numerator.Degree() > 0 {
				return "", false
			}
			c, ok := rationalFuncDisplayAST(coeffAtPolyOverField(numerator, 0))
			if !ok {
				return "", false
			}
			terms = append(terms, ast.NewMul(c, rationalTrigPolePrimitive(kind, trig.Args[0], slope, beta, phase, w, j+1)))
		}
	}
	if len(terms) == 0 {
		return "", false
	}
	out := formatExpr(rewriteNeutralElements(joinAdditiveExprs(terms)))
	out = data.builder.FormatWithSubstitution(out)
	return strings.TrimSpace(out), true
}

// asAffineTrigOrHyperbolicCall recognizes the four kinds this route integrates
// against a rational cofactor: sin, cos, sinh and cosh of one argument. It is a
// sibling of asSinOrCosCall, which other routes call and which stays circular.
func asAffineTrigOrHyperbolicCall(expr ast.Expr) (*ast.CallExpr, string, bool) {
	if call, name, ok := asSinOrCosCall(expr); ok {
		return call, name, true
	}
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, "", false
	}
	name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
	if name != "sinh" && name != "cosh" {
		return nil, "", false
	}
	return call, name, true
}

// rationalTrigCofactorIsRational reports whether expr is built from numbers, symbols and
// + - * / ^ (and function calls free of the variable, which are constants) only. The field
// builder reads sinh(x), cosh(x), tanh(2*x), sech(x), ... as OPAQUE symbols, with no
// extension, so numeratorIsPolynomialInVar alone accepts cosh(x)^2+1 as a polynomial in x
// with a "constant" coefficient and this route would return a candidate that differentiates
// to the wrong thing (sinh(x)/(1-cosh(x))^2 became cosh(x)/(cosh(x)^2-2*cosh(x)+1)). The
// circular functions never reach that case (the builder adjoins an extension for them).
// A variable-dependent exponent likewise makes the cofactor non-rational.
func rationalTrigCofactorIsRational(expr ast.Expr, variable string) bool {
	switch e := expr.(type) {
	case *ast.CallExpr:
		for _, arg := range e.Args {
			if exprDependsOnVariable(arg, variable) {
				return false
			}
		}
	case *ast.BinaryExpr:
		if e.Op == ast.BinaryPow && exprDependsOnVariable(e.Right, variable) {
			return false
		}
		return rationalTrigCofactorIsRational(e.Left, variable) && rationalTrigCofactorIsRational(e.Right, variable)
	case *ast.UnaryExpr:
		return rationalTrigCofactorIsRational(e.Expr, variable)
	}
	return true
}

// rationalAffineTrigKind returns the kind (sin, cos, sinh or cosh) of the
// x-dependent trig factor of expr, or "" when there is none.
func rationalAffineTrigKind(expr ast.Expr, variable string) string {
	nums, _, _ := collectMulFactors(expr)
	for _, factor := range nums {
		if call, name, ok := asAffineTrigOrHyperbolicCall(factor); ok && exprDependsOnVariable(call, variable) {
			return name
		}
	}
	return ""
}

func rationalTrigIsHyperbolic(kind string) bool {
	return kind == "sinh" || kind == "cosh"
}

// rationalTrigPartner is the function that differentiation exchanges with kind
// (up to sign): sin<->cos, sinh<->cosh.
func rationalTrigPartner(kind string) string {
	switch kind {
	case "sin":
		return "cos"
	case "cos":
		return "sin"
	case "sinh":
		return "cosh"
	default:
		return "sinh"
	}
}

func rationalTrigPolynomialPrimitive(kind string, theta, slope ast.Expr, degree int, variable string) ast.Expr {
	other := rationalTrigPartner(kind)
	boundary := ast.Expr(ast.NewDiv(ast.NewMul(positiveIntegerPowerAST(ast.NewVariable(variable), degree), ast.NewCall(other, cloneExprAST(theta))), cloneExprAST(slope)))
	// Only int x^n sin(theta) has a negative boundary term (d/dx cos = -sin).
	if kind == "sin" {
		boundary = negateExprAST(boundary)
	}
	if degree == 0 {
		return boundary
	}
	rest := ast.NewMul(ast.NewDiv(ast.NewNumberLiteral(big.NewRat(int64(degree), 1)), cloneExprAST(slope)), rationalTrigPolynomialPrimitive(other, theta, slope, degree-1, variable))
	// sin adds the recursive term; cos, sinh and cosh subtract it.
	if kind == "sin" {
		return ast.NewAdd(boundary, rest)
	}
	return ast.NewSub(boundary, rest)
}

func rationalTrigPolePrimitive(kind string, theta, slope, beta, phase, w ast.Expr, order int) ast.Expr {
	if order == 1 {
		u := ast.NewDiv(ast.NewMul(cloneExprAST(slope), cloneExprAST(w)), cloneExprAST(beta))
		var base ast.Expr
		switch kind {
		case "sin":
			base = ast.NewAdd(ast.NewMul(ast.NewCall("cos", cloneExprAST(phase)), ast.NewCall("Si", cloneExprAST(u))), ast.NewMul(ast.NewCall("sin", cloneExprAST(phase)), ast.NewCall("Ci", u)))
		case "sinh":
			// sinh(phase+u) = sinh(phase)cosh(u) + cosh(phase)sinh(u).
			base = ast.NewAdd(ast.NewMul(ast.NewCall("sinh", cloneExprAST(phase)), ast.NewCall("Chi", cloneExprAST(u))), ast.NewMul(ast.NewCall("cosh", cloneExprAST(phase)), ast.NewCall("Shi", u)))
		case "cosh":
			// cosh(phase+u) = cosh(phase)cosh(u) + sinh(phase)sinh(u).
			base = ast.NewAdd(ast.NewMul(ast.NewCall("cosh", cloneExprAST(phase)), ast.NewCall("Chi", cloneExprAST(u))), ast.NewMul(ast.NewCall("sinh", cloneExprAST(phase)), ast.NewCall("Shi", u)))
		default:
			base = ast.NewSub(ast.NewMul(ast.NewCall("cos", cloneExprAST(phase)), ast.NewCall("Ci", cloneExprAST(u))), ast.NewMul(ast.NewCall("sin", cloneExprAST(phase)), ast.NewCall("Si", u)))
		}
		return ast.NewDiv(base, cloneExprAST(beta))
	}
	divisor := ast.NewMul(ast.NewNumberLiteral(big.NewRat(int64(order-1), 1)), cloneExprAST(beta))
	boundary := negateExprAST(ast.NewDiv(ast.NewCall(kind, cloneExprAST(theta)), ast.NewMul(cloneExprAST(divisor), positiveIntegerPowerAST(w, order-1))))
	other := rationalTrigPartner(kind)
	rest := ast.NewMul(ast.NewDiv(cloneExprAST(slope), divisor), rationalTrigPolePrimitive(other, theta, slope, beta, phase, w, order-1))
	// Only cos subtracts the recursive term (d/dx cos = -sin); sin, sinh and cosh add it.
	if kind == "cos" {
		return ast.NewSub(boundary, rest)
	}
	return ast.NewAdd(boundary, rest)
}
