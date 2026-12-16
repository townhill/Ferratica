package polynomial

// Coefficients of special-function terms that share one argument (Ferratica-h3ae8).
//
// A repeated pole reaches the same Ei, erfi, Gamma or Ci term once for every order of the pole:
//
//	K_m(W) = lambda*K_(m-1)(W)/((m-1)*beta) - exp(lambda*x)/((m-1)*beta*W^(m-1)),   W = alpha + beta*x,
//
// so int exp(lambda*x)*sum_m c_m/W^m dx contains beta*R*K_1(W) with R = sum_m c_m*lambda^(m-1)/((m-1)!*beta^m). What is
// left after these reductions is exp(lambda*x) times a sum of beta*R/W over the distinct poles. By Bronstein, Symbolic
// Integration I, Theorem 5.9.1 (eq. 5.16 with M = 1, p.161) it has an elementary integral only if v' + lambda*v equals
// that sum for a rational v. A pole of v of order n is a pole of v' + lambda*v of order n+1 >= 2, so v has no pole at
// the zero of W, and the integral is elementary exactly when every R is 0. A route that prints the summands one by one
// therefore presents an elementary integral as a special function. The routes add them here.

import (
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// constantProvedZero reports whether the constant e, with its symbols generic, is proved to be 0. False is "not proved",
// never "nonzero": a caller that keeps the term keeps a correct answer.
//
// The proof is the zero test of a BRANCH-SAFE field builder (builder_branch_safe_radicals.go), after the numeric
// logarithms and square roots are related to one another (log(6) = log(2) + log(3), dependent_numeric_constants.go). The
// algebraic builder would merge sqrt(a)*sqrt(b) into sqrt(a*b) and sqrt(1/a) into 1/sqrt(a), which hold only up to a root
// of unity and are false for some real a, b (Corless-Jeffrey 1996, Thm 5, pp.30-31). The branch-safe builder refuses
// those merges, and a refusal is "not proved". It still names pi c1, so that a symbol c1 would equal it, so the 256-bit
// principal-value samples of constantZeroVerdict must agree as well.
//
// The parser reads i as sqrt(-1), and a route cannot tell it from a declared parameter i
// (integrate_perfect_power_numeric_constants.go declines the same way). The imaginary unit is therefore an indeterminate
// here: a zero that holds for every value of it holds for both readings, and one that needs i^2 = -1 is not proved.
func constantProvedZero(e ast.Expr) bool {
	if e == nil {
		return false
	}
	e = imaginaryUnitAsIndeterminate(e)
	if r, ok := evalNumericRationalConstant(e); ok && r != nil {
		return r.Sign() == 0
	}
	if constantZeroVerdict(e, nil) != afZero {
		return false
	}
	related, _ := relateDependentNumericConstants(e, false)
	return branchSafeZeroInField(prepareComparedConstant(related))
}

// branchSafeZeroInField is the exact zero test of e in a field built with branch-safe radicals. A build error, a refused
// radical merge among them, is false.
func branchSafeZeroInField(e ast.Expr) (zero bool) {
	defer func() {
		if r := recover(); r != nil {
			zero = false
		}
	}()
	builder := NewFieldBuilder(chooseFreshAuxVar(e, "x"))
	builder.SetBranchSafeRadicals(true)
	rf, err := builder.BuildNormalized(e)
	if err != nil || rf == nil || builder.Field == nil {
		return false
	}
	return CertifyZeroInField(rf, builder.Field).Status == ZeroInFieldZero
}

// imaginaryUnitAsIndeterminate returns e (a new tree when it changes) with every complex literal re + im*i written
// re + im*u for a symbol u that e does not contain.
func imaginaryUnitAsIndeterminate(e ast.Expr) ast.Expr {
	if !exprContainsComplexLiteral(e) {
		return e
	}
	unit := chooseFreshAuxVar(e, "zImaginaryUnit")
	var walk func(ast.Expr) ast.Expr
	walk = func(node ast.Expr) ast.Expr {
		switch n := node.(type) {
		case *ast.ComplexLiteral:
			re, _ := n.Real.Rat(nil)
			im, _ := n.Imag.Rat(nil)
			if re == nil || im == nil {
				return n
			}
			out := ast.Expr(ast.NewMul(ast.NewNumberLiteral(im), ast.NewVar(unit)))
			if re.Sign() != 0 {
				out = ast.NewAdd(ast.NewNumberLiteral(re), out)
			}
			return out
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: walk(n.Expr)}
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: n.Op, Left: walk(n.Left), Right: walk(n.Right)}
		case *ast.CallExpr:
			args := make([]ast.Expr, len(n.Args))
			for i, arg := range n.Args {
				args[i] = walk(arg)
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}
		}
		return node
	}
	return walk(e)
}

// sumOfCoefficients adds the coefficients of one special-function term. A single coefficient is returned as it is
// written; vanishes is constantProvedZero of the sum of several.
//
// The sum is normalized over Q(params, atoms), an identity of rational functions, only when the normal form has a
// numeric denominator. A denominator in the parameters stays as the terms wrote it: it is the spelling the elementary
// terms of the answer use too, and a float64 check of the answer relies on the two rounding alike. RUBI 2.2 line 399,
// F^(a+b/(c+d*x))/(e+f*x)^4, has the terms' (f*c-e*d)^k expanded beside a normalized 6*(f*c-e*d)^6 expanded another
// way; where f*c is close to e*d the complex-AD verifier then refuted the correct answer (relative error 138).
func sumOfCoefficients(coefficients []ast.Expr, variable string) (sum ast.Expr, vanishes bool) {
	if len(coefficients) == 1 {
		return coefficients[0], false
	}
	sum = joinAdditiveExprs(coefficients)
	if constantProvedZero(sum) {
		return nil, true
	}
	if normal, ok := newEgCtx(variable, sum).simp(sum); ok && hasNumericDenominator(normal) {
		return normal, false
	}
	return rewriteNeutralElements(sum), false
}

// hasNumericDenominator reports that e is not a quotient, or a quotient by a number.
func hasNumericDenominator(e ast.Expr) bool {
	quotient, ok := e.(*ast.BinaryExpr)
	if !ok || quotient.Op != ast.BinaryDiv {
		return true
	}
	_, numeric := extractNumericConstant(quotient.Right)
	return numeric
}

func containsEiTerm(terms []expLogLaurentIntegralTerm) bool {
	for _, term := range terms {
		if term.isEi {
			return true
		}
	}
	return false
}

// mergeEiTerms adds the Ei terms of one rate into the first of them (special_term_coefficients.go), and drops them when
// their coefficients are proved to cancel. keepsEi reports whether an Ei term is left.
func mergeEiTerms(terms []expLogLaurentIntegralTerm, variable string) (merged []expLogLaurentIntegralTerm, keepsEi bool) {
	var coefficients []ast.Expr
	for _, term := range terms {
		if !term.isEi {
			continue
		}
		coefficient, errs := parser.Parse(term.coeff)
		if len(errs) > 0 || coefficient == nil {
			return terms, true
		}
		coefficients = append(coefficients, coefficient)
	}
	switch len(coefficients) {
	case 0:
		return terms, false
	case 1:
		return terms, true
	}
	sum, vanishes := sumOfCoefficients(coefficients, variable)
	for _, term := range terms {
		if !term.isEi {
			merged = append(merged, term)
			continue
		}
		if vanishes || keepsEi {
			continue
		}
		keepsEi = true
		term.coeff = strings.TrimSpace(formatExpr(sum))
		merged = append(merged, term)
	}
	return merged, keepsEi
}
