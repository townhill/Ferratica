package polynomial

// Quotient functions as factors of their sine/cosine pair, for the derivative-divides route
// (integrate_derivative_divides.go, Ferratica-69lb9, RUBI batch 17):
//
//	exp(n*cosh(a+b*x))*tanh(a+b*x),   exp(n*sinh(a+b*x))*coth(a+b*x),   exp(n*cos(x))*tan(x).
//
// With u = cosh(a+b*x), D(u) = b*sinh(a+b*x) does not cancel against the single factor tanh(a+b*x), so the
// image keeps x. Written as factors, tanh = sinh/cosh, the sinh cancels and cosh is u: the image is
// exp(n*u)/(b*u), whose antiderivative is Ei(n*u)/b.
//
// IDENTITIES (of values, wherever both sides are defined; NIST Handbook of Mathematical Functions 4.14.4-4.14.7
// for the circular functions and 4.28.4-4.28.7 for the hyperbolic ones, which DEFINE the quotient functions):
//
//	tan = sin/cos,     cot = cos/sin,     sec = 1/cos,     csc = 1/sin,
//	tanh = sinh/cosh,  coth = cosh/sinh,  sech = 1/cosh,   csch = 1/sinh.
//
// On the same retry D(g) is read in factor form for g = sin, cos, sinh or cosh of an argument theta with
// D(theta) = beta free of x, by the chain rule and D sin = cos, D cos = -sin, D sinh = cosh, D cosh = sinh
// (NIST Handbook 4.20.1, 4.20.2, 4.34.1, 4.34.2): DifferentiateString prints D(cosh(a+b*x)) as
// b*(exp(2*(a+b*x))/2 - 1/2)/exp(a+b*x), whose factors cancel against the sinh(a+b*x) of the split tanh only
// through a locally constant unit, and the unit test depends on the order of those factors.
//
// The split is made only on the RETRY of a candidate whose unsplit image still carries x, so every image the
// unsplit bookkeeping gives is unchanged. A factor whose text is g itself is never split: u = tanh(theta) reads its
// derivative as a polynomial in u (ddTangentDerivative) against the unsplit tanh of the integrand.

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// ddFactorSet collects factors base^exp keyed by the text of their bases, merging equal texts.
type ddFactorSet struct {
	byKey map[string]*ddFactor
	order []string
}

func newDDFactorSet() *ddFactorSet { return &ddFactorSet{byKey: map[string]*ddFactor{}} }

func (s *ddFactorSet) add(base ast.Expr, exp int64) {
	key := strings.TrimSpace(formatExpr(base))
	if f := s.byKey[key]; f != nil {
		f.exp += exp
		return
	}
	s.byKey[key] = &ddFactor{base: cloneExprAST(base), exp: exp}
	s.order = append(s.order, key)
}

// ddQuotientPair names the numerator and denominator functions of each quotient function ("" is the constant 1).
var ddQuotientPair = map[string][2]string{
	"tan": {"sin", "cos"}, "cot": {"cos", "sin"}, "sec": {"", "cos"}, "csc": {"", "sin"},
	"tanh": {"sinh", "cosh"}, "coth": {"cosh", "sinh"}, "sech": {"", "cosh"}, "csch": {"", "sinh"},
}

// ddQuotientParts returns num(theta) (nil for 1) and den(theta) for base = q(theta) with q a quotient function of
// an argument that depends on the variable, or ok=false.
func ddQuotientParts(base ast.Expr, variable string) (num, den ast.Expr, ok bool) {
	call, isCall := base.(*ast.CallExpr)
	if !isCall || call.Callee == nil || len(call.Args) != 1 || !containsVariable(call.Args[0], variable) {
		return nil, nil, false
	}
	pair, known := ddQuotientPair[strings.ToLower(call.Callee.Name)]
	if !known {
		return nil, nil, false
	}
	if pair[0] != "" {
		num = ast.NewCall(pair[0], cloneExprAST(call.Args[0]))
	}
	return num, ast.NewCall(pair[1], cloneExprAST(call.Args[0])), true
}

// ddSineCosineDerivative returns D(g) = beta*partner(theta) (negated for cos) for g = sin, cos, sinh or cosh of
// theta with D(theta) = beta a nonzero expression free of the variable, or ok=false.
func ddSineCosineDerivative(g ast.Expr, variable string) (ast.Expr, bool) {
	call, ok := g.(*ast.CallExpr)
	if !ok || call.Callee == nil || len(call.Args) != 1 || !containsVariable(call.Args[0], variable) {
		return nil, false
	}
	partner, negate := "", false
	switch strings.ToLower(call.Callee.Name) {
	case "sin":
		partner = "cos"
	case "cos":
		partner, negate = "sin", true
	case "sinh":
		partner = "cosh"
	case "cosh":
		partner = "sinh"
	default:
		return nil, false
	}
	betaText, err := DifferentiateString(strings.TrimSpace(formatExpr(call.Args[0])), variable)
	if err != nil {
		return nil, false
	}
	beta, err := parseStandaloneExpr(betaText)
	if err != nil || beta == nil || containsVariable(beta, variable) {
		return nil, false
	}
	if c, isConst := extractNumericConstant(beta); isConst && c.Sign() == 0 {
		return nil, false
	}
	var out ast.Expr = ast.NewCall(partner, cloneExprAST(call.Args[0]))
	if c, isConst := extractNumericConstant(beta); !isConst || c.Cmp(big.NewRat(1, 1)) != 0 {
		out = ast.NewMul(beta, out)
	}
	if negate {
		out = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: out}
	}
	return out, true
}

// ddSplitQuotientFactors rewrites every factor q(theta)^k (q a quotient function, its text not gKey) as
// num(theta)^k * den(theta)^(-k), merged with the other factors by text. changed reports a split.
func ddSplitQuotientFactors(byKey map[string]*ddFactor, order []string, gKey, variable string) (map[string]*ddFactor, []string, bool) {
	out := newDDFactorSet()
	changed := false
	for _, key := range order {
		fac := byKey[key]
		if key != gKey {
			if num, den, ok := ddQuotientParts(fac.base, variable); ok {
				changed = true
				if num != nil {
					out.add(num, fac.exp)
				}
				out.add(den, -fac.exp)
				continue
			}
		}
		out.add(fac.base, fac.exp)
	}
	return out.byKey, out.order, changed
}
