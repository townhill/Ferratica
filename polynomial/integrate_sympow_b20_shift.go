package polynomial

// Linear shift onto the Gauss partial-fraction engine (RUBI batch 20, 1.1.1.2):
//
//	x^k*(e+f*x)^n/((a+b*x)*(c+d*x)),  (a+b*x)^m*(c+d*x)/((e+f*x)*(g+h*x)),  (a+b*x)^m/((c+d*x)*(e+f*x)*(g+h*x)).
//
// Exactly one linear base L = alpha+beta*x carries a non-integer exponent; every other factor is a power
// with a rational integer exponent of a linear form A+D*x. The substitution u = L is EXACT (x = (u-alpha)/beta,
// dx = du/beta, a polynomial change of variable, no branch involved: d/dx F(L(x)) = beta*F'(L(x))), and
// A+D*x = (A - D*alpha/beta) + (D/beta)*u. The image is u^n times a rational function of u with linear
// poles, which gauss2F1RationalSymbolicPowerCandidate (integrate_gauss_rational_symbolic_power.go: exact
// partial fractions in u, each pole piece a Gauss 2F1 by DLMF 15.2.1 differentiated termwise, NIST 15.5.1)
// integrates; the answer is F(L(x))/beta. The final check is against the ORIGINAL integrand.

import (
	"ferratica/ast"
)

// spLinearParts reads a linear form A + D*x: the constant term and the slope.
func spLinearParts(e ast.Expr, variable string, eng *sfbpEngine) (a, d ast.Expr, ok bool) {
	if !containsVariable(e, variable) {
		return nil, nil, false
	}
	slope, okS := sfbpParse(computeDerivative(e, variable))
	if !okS {
		return nil, nil, false
	}
	slope = eng.tidy(slope)
	if containsVariable(slope, variable) || sfbpIsZero(slope) {
		return nil, nil, false
	}
	a = eng.tidy(substituteSymbolAST(cloneExprAST(e), variable, sfbpZero()))
	if containsVariable(a, variable) {
		return nil, nil, false
	}
	return a, slope, true
}

func spIsIntegerExponent(ex ast.Expr) bool {
	if ex == nil {
		return true
	}
	_, ok := sfbpSmallInteger(ex)
	return ok
}

// sympowShiftImage builds the image integrand in u for the linear form L, or false.
func sympowShiftImage(factors []spFactor, li int, variable, u string, eng *sfbpEngine) (ast.Expr, ast.Expr, ast.Expr, bool) {
	alpha, beta, ok := spLinearParts(factors[li].base, variable, eng)
	if !ok {
		return nil, nil, nil, false
	}
	image := ast.Expr(ast.NewPower(ast.NewVar(u), cloneExprAST(factors[li].exponent())))
	for i, f := range factors {
		if i == li {
			continue
		}
		var term ast.Expr
		if !containsVariable(f.base, variable) {
			term = cloneExprAST(f.base)
		} else {
			if !spIsIntegerExponent(f.exp) {
				return nil, nil, nil, false
			}
			a, d, okL := spLinearParts(f.base, variable, eng)
			if !okL {
				return nil, nil, nil, false
			}
			shift := eng.tidy(ast.NewSub(a, ast.NewDiv(ast.NewMul(cloneExprAST(d), cloneExprAST(alpha)), cloneExprAST(beta))))
			slope := eng.tidy(ast.NewDiv(d, cloneExprAST(beta)))
			term = ast.NewAdd(shift, ast.NewMul(slope, ast.NewVar(u)))
		}
		if f.exp != nil {
			term = ast.NewPower(term, cloneExprAST(f.exp))
		}
		image = ast.NewMul(image, term)
	}
	return image, alpha, beta, true
}

// sympowShiftCandidates returns candidate answers for one non-integer linear base.
func sympowShiftCandidates(factors []spFactor, variable string, params []string) []string {
	eng := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	var out []string
	for li, f := range factors {
		if spIsIntegerExponent(f.exp) {
			continue
		}
		if _, _, ok := spLinearParts(f.base, variable, eng); !ok {
			continue
		}
		u := freshVariableName("u", ast.NewMul(f.base, ast.NewVar(variable)))
		image, _, beta, ok := sympowShiftImage(factors, li, variable, u, eng)
		if !ok {
			continue
		}
		answer, okG := gauss2F1RationalSymbolicPowerCandidate(image, u)
		if !okG {
			continue
		}
		parsed, okP := sfbpParse(answer)
		if !okP {
			continue
		}
		back := substituteSymbolAST(parsed, u, cloneExprAST(f.base))
		out = append(out, formatExpr(ast.NewDiv(back, ast.NewMul(sfbpOne(), cloneExprAST(beta)))))
	}
	return out
}
