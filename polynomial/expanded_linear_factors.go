package polynomial

import (
	"math/big"

	"ferratica/ast"
	"ferratica/parser"
)

// linearPowersByParameterContent writes a polynomial that is multiplied out in the source as unit*prod (alpha+beta*x)^n,
// unit in K = Q(params), when splitByParameterContent separates its linear factors: a*c + (a*d+b*c)*x + b*d*x^2 is
// (a+b*x)*(c+d*x). ok is false when a part is not a power of one linear polynomial (two linear factors with the same set
// of parameters, a^2-x^2; a factor of higher degree): such a part needs a factorization over K, which is not tried.
//
// The factors are coprime as polynomials in x and the constant symbols. The caller checks that they stay coprime at the
// values of those symbols (factorSymbolsAreIndependent).
func linearPowersByParameterContent(base ast.Expr, variable string, fb *FieldBuilder) (factors []multiLinearPowerFactor, unit *RationalFunc, ok bool) {
	rf, err := fb.BuildNormalized(base)
	if err != nil || rf == nil || fb.Field == nil || len(fb.Field.Extensions) != 0 {
		return nil, nil, false
	}
	whole, den := convertPolyMVToPolyOverField(rf.Num, variable), convertPolyMVToPolyOverField(rf.Den, variable)
	if whole == nil || den == nil || den.IsZero() || den.Degree() != 0 || whole.Degree() > maxMultiLinearPowerOrder {
		return nil, nil, false
	}
	parts, ok := splitByParameterContent(whole, variable)
	if !ok {
		return nil, nil, false
	}
	product := NewPolyOverFieldConst(rationalOne)
	for _, part := range parts {
		factor, ok := linearPowerOf(part, variable)
		if !ok {
			return nil, nil, false
		}
		linear := NewPolyOverFieldMonomial(variable, factor.beta, 1).Add(NewPolyOverFieldConst(factor.alpha))
		for k := 0; k < factor.n; k++ {
			product = product.Mul(linear)
		}
		factors = append(factors, factor)
	}
	// The proof of the factorization: whole = quotient*product with a constant quotient.
	quotient, rem, err := PolyDivide(whole, product)
	if err != nil || !rem.IsZero() || quotient.Degree() != 0 || quotient.Const == nil || quotient.Const.IsZero() {
		return nil, nil, false
	}
	return factors, quotient.Const.Div(den.LeadingCoeff()).Simplify(), true
}

// factorSymbolsAreIndependent reports that the constant symbols in the coefficients of the factors of den are
// algebraically independent over Q: symbols typed in den, which stand for free parameters, and besides them at most one
// of e and pi, which are transcendental. Nothing is known about those two together, nor about the other constants that
// the builder names (log(4) = 2*log(2)), and i is algebraic. The builder never gives a typed symbol its own name for a
// constant on purpose, so a name that is both is declined.
func factorSymbolsAreIndependent(factors []multiLinearPowerFactor, den ast.Expr, variable string, fb *FieldBuilder) bool {
	typed := map[string]bool{}
	for _, name := range extractSymbolicParams(den, variable) {
		typed[name] = true
	}
	names := map[string]bool{}
	for _, factor := range factors {
		addRationalFuncVariables(factor.alpha, names)
		addRationalFuncVariables(factor.beta, names)
	}
	transcendental := 0
	for name := range names {
		info, named := fb.VarToExpr[name]
		switch {
		case !named && typed[name]:
		case named && !typed[name] && info.FuncName == "const" && (info.ArgStr == "e" || info.ArgStr == "pi"):
			transcendental++
		default:
			return false
		}
	}
	return transcendental <= 1
}

// linearPowerOf returns alpha+beta*x and n such that part can only be a constant times (alpha+beta*x)^n: n is the degree,
// and the leading coefficients p_n = c*beta^n and p_(n-1) = c*n*alpha*beta^(n-1) give alpha/beta = p_(n-1)/(n*p_n). The
// caller proves that it is. alpha and beta are coprime, and alpha (beta when alpha = 0) has a positive leading
// coefficient: the same factor then gets the same logarithm in every image of an integrand.
func linearPowerOf(part *PolyOverField, variable string) (multiLinearPowerFactor, bool) {
	n := part.Degree()
	if n < 1 {
		return multiLinearPowerFactor{}, false
	}
	next, lead := coeffAtPolyOverField(part, n-1), coeffAtPolyOverField(part, n)
	if next == nil || lead == nil || lead.IsZero() || !next.Den.IsOne() || !lead.Den.IsOne() {
		return multiLinearPowerFactor{}, false
	}
	scaledLead := lead.Num.Mul(NewPolyConst(big.NewRat(int64(n), 1)))
	common := PolyMVGCD(next.Num, scaledLead)
	alphaNum, errAlpha := PolyMVExactDiv(next.Num, common)
	betaNum, errBeta := PolyMVExactDiv(scaledLead, common)
	if errAlpha != nil || errBeta != nil {
		return multiLinearPowerFactor{}, false
	}
	if sign := polyMVLeadingSign(alphaNum); sign < 0 || sign == 0 && polyMVLeadingSign(betaNum) < 0 {
		alphaNum, betaNum = alphaNum.Neg(), betaNum.Neg()
	}
	alpha, beta := NewRationalFunc(alphaNum, polyOne), NewRationalFunc(betaNum, polyOne)
	linear := NewPolyOverFieldMonomial(variable, beta, 1).Add(NewPolyOverFieldConst(alpha))
	baseAST, errs := parser.Parse(linear.String())
	if len(errs) != 0 || baseAST == nil {
		return multiLinearPowerFactor{}, false
	}
	return multiLinearPowerFactor{alpha: alpha, beta: beta, n: n, baseAST: baseAST}, true
}

// isDerivativeOverPower reports that num is a constant times B', where a power of B is the only factor of den that contains
// the variable. The integral is then one power or one logarithm of B; the partial fraction over the linear factors of B
// states the same function in more terms (sixteen for (b+2*c*x)/(b*x+c*x^2)^8).
func isDerivativeOverPower(num, den ast.Expr, variable string, fb *FieldBuilder) bool {
	var base ast.Expr
	for _, factor := range flattenMulASTFactors(den) {
		if !containsVariable(factor, variable) {
			continue
		}
		if base != nil {
			return false
		}
		base = factor
		if power, ok := factor.(*ast.BinaryExpr); ok && power.Op == ast.BinaryPow {
			base = power.Left
		}
	}
	if base == nil {
		return false
	}
	numRF, errNum := fb.BuildNormalized(num)
	baseRF, errBase := fb.BuildNormalized(base)
	if errNum != nil || errBase != nil || numRF == nil || baseRF == nil {
		return false
	}
	// The denominators of both are free of the variable: they are polynomials in it.
	n, b := convertPolyMVToPolyOverField(numRF.Num, variable), convertPolyMVToPolyOverField(baseRF.Num, variable)
	if n == nil || n.IsZero() || b == nil {
		return false
	}
	derivative := derivativeInMainVar(b, variable)
	if n.Degree() != derivative.Degree() {
		return false
	}
	return scalePolyOverField(n, derivative.LeadingCoeff()).Sub(scalePolyOverField(derivative, n.LeadingCoeff())).IsZero()
}
