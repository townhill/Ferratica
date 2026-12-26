package polynomial

// Integration by parts over named special functions (RUBI 8.2-8.7, batch 18):
//
//	x^3*Si(a+b*x),  Ci(b*x)^2,  e^(a+b*x)*Ei(c+d*x),  Ei(2,a+b*x)/(c+d*x)^3,  x^100*GAMMA(1/2,a*x),
//	FresnelS(b*x)^2/x^5,  (c+d*x)^3*lnGAMMA(a+b*x),  x*Zeta(s,a+b*x).
//
// NORMAL FORM. E_n and the incomplete gamma function of an integer order are not new functions: they
// are polynomials in u, 1/u and exp(-u) over the single function E_1(u), by NIST Handbook 8.19.12
// (n*E_(n+1)(z) = exp(-z) - z*E_n(z)), 8.19.5 (E_0(z) = exp(-z)/z), 8.8.2 (Gamma(s+1, z) =
// s*Gamma(s, z) + z^s*exp(-z)) and 8.19.1 (Gamma(0, z) = E_1(z)); these are identities of values, on
// every branch. zeta(m+1, z) = (-1)^(m+1)/m! * psi^(m)(z) (25.11.12) for an integer m >= 1.
//
// CHANGE OF VARIABLE. For an atom F(u) with u affine, t = u turns the integrand into one in t, where the
// atom has the bare argument and the parameters of u stay in rational coefficients. It is the chain
// rule, and the answer is written back with t = u.
//
// BY PARTS. For a term c*A^j with A an atom, int c*A^j = V*A^j - j*int V*D(A)*A^(j-1) with V = int c. If
// c is a constant multiple of D(A) the term is A^(j+1)/(j+1) outright. Terms are recombined after every
// step, so a remainder that cancels against another term of the integrand goes away
// (Psi(1,u)/x^2 - b*Psi(2,u)/x). For Psi, lnGamma and zeta, whose primitive is known and whose derivative
// is not simpler, a polynomial coefficient goes the other way: int P*A = P*B - int D(P)*B with D(B) = A
// (NIST 5.15.1, 25.11.17), which ends when D(P) = 0.
//
// ACCEPTANCE. Only the check of the assembled answer against the ORIGINAL integrand decides
// (inverseTrigSubstitutionCheck: branch-aware complex AD, with defining derivatives from
// special_function_cdeval.go); a decline is "not handled", never a verdict.

import (
	"fmt"
	"math/big"
	"os"
	"regexp"
	"sort"
	"strconv"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const (
	sfbpLargeExpPower = 16 // powers from which x^k*exp(beta*x) is written with Gamma(k+1, -beta*x)

	sfbpMaxSteps    = 14 // by-parts steps of one integrand
	sfbpMaxDepth    = 3  // nesting of V = int c through coefficients that carry atoms
	sfbpMaxInner    = 48 // pipeline calls of one request
	sfbpMaxTerms    = 64 // additive terms of an atom-free remainder
	sfbpMaxExpanded = 256
)

// sfbpEngine carries one request. variable changes when the integrand is rewritten in t.
type sfbpEngine struct {
	variable string
	params   []string
	inner    int
	// binomialSpecial lets innerIntegral answer a remainder with symbolic exponents by the binomial 2F1 /
	// Appell F1 builders directly when the nested pipeline declines; set only by the inverse-function by-parts
	// route (integrate_inverse_circular_by_parts.go), so the other users of this engine are unchanged.
	binomialSpecial bool
	memo            map[string]ast.Expr
	// innerMemo keeps the pipeline's answers: monomials repeat from step to step.
	innerMemo map[string]ast.Expr
	// unitSymbols names the locally constant unit of an atom (atomDerivative), unitValues is its value.
	unitSymbols map[string]string
	unitValues  map[string]ast.Expr
	// rootSums holds the text of a root sum by the symbol that stands for it. rootSumForbidden counts the
	// integrations whose answer will be differentiated (V of a by-parts step), which cannot hold one.
	rootSums         map[string]string
	rootSumForbidden int
}

// sfbpAtom is one special-function call of the integration variable.
type sfbpAtom struct {
	expr  ast.Expr
	key   string
	kind  string
	order ast.Expr
	arg   ast.Expr
}

func sfbpOne() ast.Expr  { return ast.NewNumberLiteral(big.NewRat(1, 1)) }
func sfbpZero() ast.Expr { return ast.NewNumberLiteral(new(big.Rat)) }

func sfbpKey(e ast.Expr) string { return strings.TrimSpace(formatExpr(e)) }

func sfbpRat(r *big.Rat) ast.Expr { return ast.NewNumberLiteral(new(big.Rat).Set(r)) }

func sfbpIsZero(e ast.Expr) bool {
	if e == nil {
		return true
	}
	r, ok := evalNumericRationalConstant(e)
	return ok && r.Sign() == 0
}

// sfbpAdd is a + b with nil as zero.
func sfbpAdd(a, b ast.Expr) ast.Expr {
	switch {
	case a == nil || sfbpIsZero(a):
		return b
	case b == nil || sfbpIsZero(b):
		return a
	}
	return ast.NewAdd(a, b)
}

func sfbpNegate(a ast.Expr) ast.Expr {
	return ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), a)
}

// sfbpAtomOf reads e as an atom in the variable.
func sfbpAtomOf(e ast.Expr, variable string) (sfbpAtom, bool) {
	c, ok := e.(*ast.CallExpr)
	if !ok || c == nil || c.Callee == nil {
		return sfbpAtom{}, false
	}
	name := strings.ToLower(strings.TrimSpace(c.Callee.Name))
	out := sfbpAtom{expr: e, key: sfbpKey(e)}
	switch len(c.Args) {
	case 1:
		out.arg = c.Args[0]
		switch name {
		case "si", "ci", "shi", "chi", "ei", "li", "fresnels", "fresnelc", "erf", "erfc", "erfi":
			out.kind = name
		case "lngamma", "loggamma":
			out.kind = "lngamma"
		case "asech", "arcsech", "arsech":
			out.kind = "asech"
		case "acsch", "arccsch", "arcsch":
			out.kind = "acsch"
		case icbpArctanName:
			// arctan/arccot under the internal spellings of integrate_inverse_circular_by_parts.go only: the
			// user's arctan and arccot are not atoms of this route, whose place at the head of the post-failure
			// chain would preempt the theta substitution.
			out.kind = "arctan"
		case icbpArccotName:
			out.kind = "arccot"
		case icbpAsinhName:
			out.kind = "icbpasinh"
		case icbpAcoshName:
			out.kind = "icbpacosh"
		case icbpAtanhName, icbpAcothName:
			out.kind = "icbpatanh" // D atanh(u) = D acoth(u) = D u/(1-u^2) (NIST 4.37.3, 4.37.6)
		case "acoth", "arccoth", "arcoth":
			out.kind = "acoth"
			// acoth of a circular, hyperbolic or exponential function of the variable: by parts leaves a
			// polynomial times a rational function of exponentials, which is no elementary image (the nested
			// requests ran for minutes on acoth(tan(a+b*x))). inverse_hyperbolic_exp_polylog.go reads these.
			if ihepExponentialArgument(c.Args[0], variable) {
				return sfbpAtom{}, false
			}
		case "log", "ln":
			inner, isCall := c.Args[0].(*ast.CallExpr)
			if !isCall || inner.Callee == nil || len(inner.Args) != 1 || !strings.EqualFold(inner.Callee.Name, "gamma") {
				return sfbpAtom{}, false
			}
			out.kind = "loggammaof"
			out.arg = inner.Args[0]
		default:
			return sfbpAtom{}, false
		}
	case 2:
		out.order, out.arg = c.Args[0], c.Args[1]
		if containsVariable(out.order, variable) {
			return sfbpAtom{}, false
		}
		switch {
		case name == "ei":
			out.kind = "e1"
		case isUpperGammaSpelling(c.Callee.Name) || name == "gammainc":
			out.kind = "gammaupper"
		case name == "psi" || name == "polygamma":
			out.kind = "psi"
		case name == "zeta":
			out.kind = "zeta"
		default:
			return sfbpAtom{}, false
		}
	default:
		return sfbpAtom{}, false
	}
	if !containsVariable(out.arg, variable) {
		return sfbpAtom{}, false
	}
	return out, true
}

// sfbpAtomsOf lists the distinct atoms of e, outermost only, in order of first appearance.
func sfbpAtomsOf(e ast.Expr, variable string) []sfbpAtom {
	seen := map[string]bool{}
	var out []sfbpAtom
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			if a, ok := sfbpAtomOf(v, variable); ok {
				if !seen[a.key] {
					seen[a.key] = true
					out = append(out, a)
				}
				return
			}
			for _, arg := range v.Args {
				walk(arg)
			}
		}
	}
	walk(e)
	return out
}

func sfbpHasAtom(e ast.Expr, variable string) bool {
	return len(sfbpAtomsOf(e, variable)) > 0
}

func sfbpParse(text string) (ast.Expr, bool) {
	parsed, errs := parser.Parse(text)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	return parsed, true
}

// sfbpAtomDerivative is D(A) = F'(u)*D(u), each F' the defining derivative.
func sfbpAtomDerivative(a sfbpAtom, variable string) (ast.Expr, bool) {
	du := computeDerivative(a.arg, variable)
	if strings.TrimSpace(du) == "" {
		return nil, false
	}
	u := "(" + sfbpKey(a.arg) + ")"
	var text string
	switch a.kind {
	case "si":
		text = "sin(" + u + ")/" + u
	case "ci":
		text = "cos(" + u + ")/" + u
	case "shi":
		text = "sinh(" + u + ")/" + u
	case "chi":
		text = "cosh(" + u + ")/" + u
	case "ei":
		text = "exp(" + u + ")/" + u
	case "e1":
		text = "-exp(-" + u + ")/" + u
	case "li":
		text = "1/log(" + u + ")"
	case "fresnels":
		text = "sin(pi/2*" + u + "^2)"
	case "fresnelc":
		text = "cos(pi/2*" + u + "^2)"
	case "erf":
		text = "2/sqrt(pi)*exp(-" + u + "^2)"
	case "erfc":
		text = "-2/sqrt(pi)*exp(-" + u + "^2)"
	case "erfi":
		text = "2/sqrt(pi)*exp(" + u + "^2)"
	case "gammaupper":
		o := "(" + sfbpKey(a.order) + ")"
		text = "-" + u + "^(" + o + "-1)*exp(-" + u + ")"
	case "lngamma", "loggammaof":
		text = "Psi(0," + u + ")"
	case "asech":
		// D acosh(1/u), in the radicals of the principal branch (NIST 4.37.7).
		text = "-1/(" + u + "^2*sqrt(1/" + u + "-1)*sqrt(1/" + u + "+1))"
	case "acsch":
		text = "-1/(" + u + "^2*sqrt(1+1/" + u + "^2))" // D asinh(1/u) (NIST 4.37.8)
	case "acoth":
		text = "1/(1-" + u + "^2)" // D atanh(1/u) (NIST 4.37.9)
	case "arctan":
		text = "1/(1+" + u + "^2)" // NIST 4.24.7
	case "arccot":
		text = "-1/(1+" + u + "^2)" // NIST 4.24.9
	case "icbpasinh":
		text = "1/sqrt(1+" + u + "^2)" // NIST 4.37.1 (asinh under its internal spelling)
	case "icbpacosh":
		text = "1/(sqrt(" + u + "-1)*sqrt(" + u + "+1))" // NIST 4.37.2 (acosh under its internal spelling)
	case "icbpatanh":
		text = "1/(1-" + u + "^2)" // atanh and acoth under their internal spellings
	case "psi":
		next, ok := sfbpPsiShiftedOrder(a.order, 1)
		if !ok {
			return nil, false
		}
		text = "Psi(" + sfbpKey(next) + "," + u + ")"
	case "zeta":
		o := sfbpCanonicalOrder(ast.NewAdd(cloneExprAST(a.order), sfbpOne()))
		text = "-(" + sfbpKey(a.order) + ")*Zeta(" + sfbpKey(o) + "," + u + ")"
	default:
		return nil, false
	}
	parsed, ok := sfbpParse("(" + du + ")*(" + text + ")")
	if !ok {
		return nil, false
	}
	return parsed, true
}

// atomDerivative is sfbpAtomDerivative with the radical of asech and acsch written over one square root:
//
//	D acosh(1/u) = -kappa*D(u)/(u*sqrt(1-u^2)),  kappa = sqrt(1-u^2)/(u*sqrt(1/u-1)*sqrt(1/u+1)),
//	D asinh(1/u) = -kappa*D(u)/(u*sqrt(1+u^2)),  kappa = sqrt(1+u^2)/(u*sqrt(1+1/u^2)).
//
// kappa^2 = 1, so kappa is locally constant (Corless-Jeffrey 1996, Thm 5), and by parts holds with it as a
// constant. The remainder is then an integrand over sqrt(1-u^2), which the pipeline reads directly: over two
// radicals of a rational function of u, an affine u with a parameter runs for a minute and declines.
func (s *sfbpEngine) atomDerivative(a sfbpAtom) (ast.Expr, bool) {
	if a.kind != "asech" && a.kind != "acsch" {
		return sfbpAtomDerivative(a, s.variable)
	}
	du := computeDerivative(a.arg, s.variable)
	if strings.TrimSpace(du) == "" {
		return nil, false
	}
	u := "(" + sfbpKey(a.arg) + ")"
	radicand := "1-" + u + "^2"
	branch := "(" + u + "*sqrt(1/" + u + "-1)*sqrt(1/" + u + "+1))"
	if a.kind == "acsch" {
		radicand = "1+" + u + "^2"
		branch = "(" + u + "*sqrt(1+1/" + u + "^2))"
	}
	unit, ok := sfbpParse("sqrt(" + radicand + ")/" + branch)
	if !ok {
		return nil, false
	}
	key := a.key
	if s.unitSymbols == nil {
		s.unitSymbols = map[string]string{}
		s.unitValues = map[string]ast.Expr{}
	}
	symbol, seen := s.unitSymbols[key]
	if !seen {
		symbol = "Zku" + strconv.Itoa(len(s.unitSymbols)+1)
		s.unitSymbols[key] = symbol
		s.unitValues[symbol] = unit
		s.params = append(append([]string(nil), s.params...), symbol)
	}
	return sfbpParse("(" + du + ")*(-" + symbol + "/(" + u + "*sqrt(" + radicand + ")))")
}

// restoreUnits writes the locally constant units of atomDerivative back.
func (s *sfbpEngine) restoreUnits(answer ast.Expr) ast.Expr {
	for symbol, value := range s.unitValues {
		answer = substituteSymbolAST(answer, symbol, value)
	}
	return answer
}

// sfbpCanonicalOrder prints a symbolic order one way, so that Zeta(1+s, u) and Zeta(s+1, u) are one atom.
func sfbpCanonicalOrder(order ast.Expr) ast.Expr {
	if r, ok := evalNumericRationalConstant(order); ok {
		return sfbpRat(r)
	}
	if text, ok := itsTidy(order, "\x00", nil); ok {
		if parsed, okP := sfbpParse(text); okP {
			return parsed
		}
	}
	return order
}

// sfbpPsiShiftedOrder is the order n+k of psi^(n+k), k = +1 for D psi^(n) = psi^(n+1) and k = -1 for its
// primitive (NIST 5.15: psi^(n) is the n-th derivative of psi = Gamma'/Gamma, 5.2.2; psi^(-1) = lnGamma
// and the lower orders are its iterated primitives, the convention of cmplxPolyGammaNegative). A numeric
// order must be an integer. A symbolic order n is an integer parameter by that definition, and n+k is
// formal in it: RUBI's Psi(-1+n, a+b*x). The check binds such a parameter to integers
// (polygamma_order_binding.go).
func sfbpPsiShiftedOrder(order ast.Expr, k int64) (ast.Expr, bool) {
	if n, numeric := evalNumericRationalConstant(order); numeric {
		if !n.IsInt() {
			return nil, false
		}
		return ast.NewInteger(new(big.Int).Add(n.Num(), big.NewInt(k))), true
	}
	return sfbpCanonicalOrder(ast.NewAdd(cloneExprAST(order), ast.NewInteger(big.NewInt(k)))), true
}

func sfbpExpMinus(u ast.Expr) ast.Expr {
	return ast.NewCall("exp", sfbpNegate(cloneExprAST(u)))
}

// sfbpExpIntClosed writes E_n(u) over E_1(u) (NIST 8.19.5, 8.19.12).
func sfbpExpIntClosed(n int64, u ast.Expr) ast.Expr {
	switch {
	case n == 1:
		return ast.NewCall("Ei", ast.NewInteger(big.NewInt(1)), cloneExprAST(u))
	case n == 0:
		return ast.NewDiv(sfbpExpMinus(u), cloneExprAST(u))
	case n < 0:
		rest := ast.NewMul(ast.NewInteger(big.NewInt(-n)), sfbpExpIntClosed(n+1, u))
		return ast.NewDiv(ast.NewAdd(sfbpExpMinus(u), rest), cloneExprAST(u))
	}
	rest := ast.NewMul(cloneExprAST(u), sfbpExpIntClosed(n-1, u))
	return ast.NewDiv(ast.NewSub(sfbpExpMinus(u), rest), ast.NewInteger(big.NewInt(n-1)))
}

// sfbpGammaIntegerClosed writes Gamma(s, u) for an integer s over E_1(u) (NIST 8.8.2, 8.19.1).
func sfbpGammaIntegerClosed(s int64, u ast.Expr) ast.Expr {
	switch {
	case s == 0:
		return sfbpExpIntClosed(1, u)
	case s == 1:
		return sfbpExpMinus(u)
	case s > 1:
		lower := ast.NewMul(ast.NewInteger(big.NewInt(s-1)), sfbpGammaIntegerClosed(s-1, u))
		power := ast.NewMul(ast.NewPower(cloneExprAST(u), ast.NewInteger(big.NewInt(s-1))), sfbpExpMinus(u))
		return ast.NewAdd(lower, power)
	}
	power := ast.NewMul(ast.NewPower(cloneExprAST(u), ast.NewInteger(big.NewInt(s))), sfbpExpMinus(u))
	return ast.NewDiv(ast.NewSub(sfbpGammaIntegerClosed(s+1, u), power), ast.NewInteger(big.NewInt(s)))
}

func sfbpSmallInteger(e ast.Expr) (int64, bool) {
	r, ok := evalNumericRationalConstant(e)
	if !ok || !r.IsInt() || !r.Num().IsInt64() {
		return 0, false
	}
	n := r.Num().Int64()
	if n < -32 || n > 32 {
		return 0, false
	}
	return n, true
}

// sfbpRewriteCall applies the normal form to one call whose arguments are already normal.
func sfbpRewriteCall(c *ast.CallExpr, variable string) ast.Expr {
	if c.Callee == nil {
		return c
	}
	name := strings.ToLower(strings.TrimSpace(c.Callee.Name))
	switch len(c.Args) {
	case 1:
		switch name {
		case "digamma", "psi":
			return ast.NewCall("Psi", sfbpZero(), c.Args[0])
		case "trigamma":
			return ast.NewCall("Psi", sfbpOne(), c.Args[0])
		case "loggamma":
			return ast.NewCall("lnGAMMA", c.Args[0])
		}
	case 2:
		u := c.Args[1]
		if !containsVariable(u, variable) {
			return c
		}
		switch {
		case name == "ei":
			if n, ok := sfbpSmallInteger(c.Args[0]); ok {
				return sfbpExpIntClosed(n, u)
			}
		case isUpperGammaSpelling(c.Callee.Name) || name == "gammainc":
			if s, ok := sfbpSmallInteger(c.Args[0]); ok {
				return sfbpGammaIntegerClosed(s, u)
			}
			return ast.NewCall("GAMMA", sfbpCanonicalOrder(c.Args[0]), u)
		case name == "psi" || name == "polygamma":
			if n, ok := sfbpSmallInteger(c.Args[0]); ok && n == -1 {
				return ast.NewCall("lnGAMMA", u)
			}
			// A symbolic order prints one way, so that Psi(1+n, u) and Psi(n+1, u) are one atom.
			if _, numeric := evalNumericRationalConstant(c.Args[0]); !numeric {
				return ast.NewCall("Psi", sfbpCanonicalOrder(c.Args[0]), u)
			}
			return ast.NewCall("Psi", c.Args[0], u)
		case name == "zeta":
			if s, ok := sfbpSmallInteger(c.Args[0]); ok && s >= 2 {
				m := s - 1
				fact := big.NewInt(1)
				for k := int64(2); k <= m; k++ {
					fact.Mul(fact, big.NewInt(k))
				}
				coef := new(big.Rat).SetFrac(big.NewInt(1), fact)
				if m%2 == 0 {
					coef.Neg(coef)
				}
				return ast.NewMul(sfbpRat(coef), ast.NewCall("Psi", ast.NewInteger(big.NewInt(m)), u))
			}
			return ast.NewCall("Zeta", sfbpCanonicalOrder(c.Args[0]), u)
		}
	}
	return c
}

// sfbpNormalForm rewrites every atom to its normal form and reads e^w, w in the variable, as exp(w).
// The service aliases a declared parameter spelled e away (reserved_symbol_names.go), so a base e that
// is still here with a variable exponent is Euler's number.
func sfbpNormalForm(e ast.Expr, variable string) ast.Expr {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n == nil {
			return e
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = sfbpNormalForm(a, variable)
		}
		return sfbpRewriteCall(&ast.CallExpr{Callee: n.Callee, Args: args}, variable)
	case *ast.BinaryExpr:
		left := sfbpNormalForm(n.Left, variable)
		right := sfbpNormalForm(n.Right, variable)
		if n.Op == ast.BinaryPow && isEulerSymbolExpr(left) && containsVariable(right, variable) {
			return ast.NewCall("exp", right)
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: sfbpNormalForm(n.Expr, variable)}
	}
	return e
}

// tidy combines like terms over x and the opaque calls and parameters (itsTidy); on any failure the
// expression stays as it is, which is the same value.
func (s *sfbpEngine) tidy(e ast.Expr) ast.Expr {
	text, ok := itsTidy(e, s.variable, s.params)
	if !ok {
		return e
	}
	parsed, okP := sfbpParse(text)
	if !okP {
		return e
	}
	// itsTidy reads the imaginary unit as an indeterminate: reduce its powers (i^2 = -1) and normalize once
	// more, so that equal values compare equal. The roots of 1 + (a+b*x^2)^2 = (1 - i*(a+b*x^2))*(1 + i*(a+b*x^2))
	// were never matched to the product of the remembered quadratics, whose coefficients multiply to
	// i^2*b^2 (D arctan(a+b*x^2), RUBI batch 25); inverseTrigSubstitutionAnswer does the same.
	if astMentionsImaginaryUnit(parsed) {
		if again, okA := itsTidy(reduceImaginaryUnitPowers(parsed), s.variable, s.params); okA {
			if reparsed, okR := sfbpParse(again); okR {
				return reparsed
			}
		}
	}
	return parsed
}

// sfbpCollect reads e as a polynomial in the atom with the given key: the coefficient of each power,
// free of the atom. ok=false when the atom occurs in any other way.
func sfbpCollect(e ast.Expr, key string) (map[int]ast.Expr, bool) {
	if sfbpKey(e) == key {
		return map[int]ast.Expr{1: sfbpOne()}, true
	}
	if !sfbpContainsKey(e, key) {
		return map[int]ast.Expr{0: e}, true
	}
	merge := func(l, r map[int]ast.Expr, sign int) map[int]ast.Expr {
		out := map[int]ast.Expr{}
		for k, v := range l {
			out[k] = v
		}
		for k, v := range r {
			if sign < 0 {
				v = sfbpNegate(v)
			}
			if prev, ok := out[k]; ok {
				out[k] = ast.NewAdd(prev, v)
			} else {
				out[k] = v
			}
		}
		return out
	}
	mul := func(l, r map[int]ast.Expr) map[int]ast.Expr {
		out := map[int]ast.Expr{}
		for i, a := range l {
			for j, b := range r {
				term := ast.Expr(ast.NewMul(a, b))
				if prev, ok := out[i+j]; ok {
					out[i+j] = ast.NewAdd(prev, term)
				} else {
					out[i+j] = term
				}
			}
		}
		return out
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		if n.Op != ast.UnaryMinus {
			return sfbpCollect(n.Expr, key)
		}
		inner, ok := sfbpCollect(n.Expr, key)
		if !ok {
			return nil, false
		}
		return merge(nil, inner, -1), true
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			l, ok1 := sfbpCollect(n.Left, key)
			r, ok2 := sfbpCollect(n.Right, key)
			if !ok1 || !ok2 {
				return nil, false
			}
			sign := 1
			if n.Op == ast.BinarySub {
				sign = -1
			}
			return merge(l, r, sign), true
		case ast.BinaryMul:
			l, ok1 := sfbpCollect(n.Left, key)
			r, ok2 := sfbpCollect(n.Right, key)
			if !ok1 || !ok2 {
				return nil, false
			}
			return mul(l, r), true
		case ast.BinaryDiv:
			if sfbpContainsKey(n.Right, key) {
				return nil, false
			}
			l, ok := sfbpCollect(n.Left, key)
			if !ok {
				return nil, false
			}
			out := map[int]ast.Expr{}
			for k, v := range l {
				out[k] = ast.NewDiv(v, n.Right)
			}
			return out, true
		case ast.BinaryPow:
			power, ok := sfbpSmallInteger(n.Right)
			if !ok || power < 1 || power > 8 {
				return nil, false
			}
			base, ok := sfbpCollect(n.Left, key)
			if !ok {
				return nil, false
			}
			out := map[int]ast.Expr{0: sfbpOne()}
			for i := int64(0); i < power; i++ {
				out = mul(out, base)
			}
			return out, true
		}
	}
	return nil, false
}

func sfbpContainsKey(e ast.Expr, key string) bool {
	if sfbpKey(e) == key {
		return true
	}
	switch n := e.(type) {
	case *ast.BinaryExpr:
		return sfbpContainsKey(n.Left, key) || sfbpContainsKey(n.Right, key)
	case *ast.UnaryExpr:
		return sfbpContainsKey(n.Expr, key)
	case *ast.CallExpr:
		for _, a := range n.Args {
			if sfbpContainsKey(a, key) {
				return true
			}
		}
	}
	return false
}

// sfbpIsPolynomial reports a polynomial in the variable with variable-free coefficients.
func sfbpIsPolynomial(e ast.Expr, variable string) bool {
	if !containsVariable(e, variable) {
		return true
	}
	switch n := e.(type) {
	case *ast.Symbol:
		return true
	case *ast.UnaryExpr:
		return sfbpIsPolynomial(n.Expr, variable)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul:
			return sfbpIsPolynomial(n.Left, variable) && sfbpIsPolynomial(n.Right, variable)
		case ast.BinaryDiv:
			return !containsVariable(n.Right, variable) && sfbpIsPolynomial(n.Left, variable)
		case ast.BinaryPow:
			power, ok := sfbpSmallInteger(n.Right)
			return ok && power >= 0 && sfbpIsPolynomial(n.Left, variable)
		}
	}
	return false
}

// sfbpHasLogOfVariable reports a logarithm or inverse function of the variable: by parts against it is no
// reduction, because the remainder log(x)*D(A) is harder than the integral it came from. Every such row of
// RUBI 7.5 and 7.6 is one RUBI leaves unintegrated, and the remainder runs for minutes in the pipeline.
func sfbpHasLogOfVariable(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		return sfbpHasLogOfVariable(n.Left, variable) || sfbpHasLogOfVariable(n.Right, variable)
	case *ast.UnaryExpr:
		return sfbpHasLogOfVariable(n.Expr, variable)
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 && containsVariable(n.Args[0], variable) {
			switch strings.ToLower(n.Callee.Name) {
			case "log", "ln", "arctan", "atan", "arcsin", "asin", "arccos", "acos", "arctanh", "atanh", "arcsinh", "asinh", "arccosh", "acosh":
				return true
			}
		}
		for _, a := range n.Args {
			if sfbpHasLogOfVariable(a, variable) {
				return true
			}
		}
	}
	return false
}

// sfbpTabularPrimitive is B with D(B) = A for an atom of the bare variable, for the kinds whose
// derivative is no simpler: psi^(n-1) (NIST 5.15.1), the iterated primitives of lnGamma, and
// zeta(s-1, t)/(1-s) (25.11.17).
func sfbpTabularPrimitive(a sfbpAtom, variable string) (ast.Expr, bool) {
	if sfbpKey(a.arg) != variable {
		return nil, false
	}
	switch a.kind {
	case "lngamma":
		return ast.NewCall("Psi", ast.NewInteger(big.NewInt(-2)), cloneExprAST(a.arg)), true
	case "psi":
		if _, numeric := evalNumericRationalConstant(a.order); !numeric {
			below, _ := sfbpPsiShiftedOrder(a.order, -1)
			return ast.NewCall("Psi", below, cloneExprAST(a.arg)), true
		}
		n, ok := sfbpSmallInteger(a.order)
		if !ok {
			return nil, false
		}
		if n == 0 {
			return ast.NewCall("lnGAMMA", cloneExprAST(a.arg)), true
		}
		return ast.NewCall("Psi", ast.NewInteger(big.NewInt(n-1)), cloneExprAST(a.arg)), true
	case "zeta":
		order := sfbpCanonicalOrder(ast.NewSub(cloneExprAST(a.order), sfbpOne()))
		den := ast.NewSub(sfbpOne(), cloneExprAST(a.order))
		return ast.NewDiv(ast.NewCall("Zeta", order, cloneExprAST(a.arg)), den), true
	}
	return nil, false
}

// sfbpTabularKind reports the functions whose derivative is no simpler than they are.
func sfbpTabularKind(kind string) bool {
	return kind == "psi" || kind == "zeta" || kind == "lngamma"
}

// fewerAtomTerms reports that after has fewer atoms than before, or none.
func (s *sfbpEngine) fewerAtomTerms(after, before ast.Expr) bool {
	return len(sfbpAtomsOf(after, s.variable)) < len(sfbpAtomsOf(before, s.variable))
}

// sfbpPower is A^j with the common powers printed plainly.
func sfbpPower(a ast.Expr, j int) ast.Expr {
	switch j {
	case 0:
		return sfbpOne()
	case 1:
		return cloneExprAST(a)
	}
	return ast.NewPower(cloneExprAST(a), ast.NewInteger(big.NewInt(int64(j))))
}

// step performs one reduction of e and returns the part of the answer it found and what is left.
func (s *sfbpEngine) step(e ast.Expr, depth int) (piece, rest ast.Expr, ok bool) {
	atoms := sfbpAtomsOf(e, s.variable)
	type candidate struct {
		atom   sfbpAtom
		top    int
		coef   ast.Expr
		others ast.Expr
	}
	var cands []candidate
	for _, a := range atoms {
		coeffs, okC := sfbpCollect(e, a.key)
		if !okC {
			continue
		}
		top := 0
		for k := range coeffs {
			if k > top {
				top = k
			}
		}
		if top == 0 {
			continue
		}
		var others ast.Expr
		for k, v := range coeffs {
			if k != top {
				others = sfbpAdd(others, ast.NewMul(v, sfbpPower(a.expr, k)))
			}
		}
		cands = append(cands, candidate{atom: a, top: top, coef: s.tidy(coeffs[top]), others: others})
	}
	// The highest power first, and within it the coefficient with the fewest atoms of its own.
	sort.SliceStable(cands, func(i, j int) bool {
		if cands[i].top != cands[j].top {
			return cands[i].top > cands[j].top
		}
		return len(sfbpAtomsOf(cands[i].coef, s.variable)) < len(sfbpAtomsOf(cands[j].coef, s.variable))
	})
	for _, c := range cands {
		dA, okD := s.atomDerivative(c.atom)
		if !okD {
			continue
		}
		// c = kappa*D(A): the term is kappa*A^(j+1)/(j+1).
		ratio := s.tidy(ast.NewDiv(cloneExprAST(c.coef), cloneExprAST(dA)))
		if !containsVariable(ratio, s.variable) {
			k := big.NewRat(1, int64(c.top+1))
			return ast.NewMul(ast.NewMul(sfbpRat(k), ratio), sfbpPower(c.atom.expr, c.top+1)), c.others, true
		}
		// A polynomial times a function whose primitive is known.
		if c.top == 1 && sfbpIsPolynomial(c.coef, s.variable) {
			if prim, okT := sfbpTabularPrimitive(c.atom, s.variable); okT {
				dc, okP := sfbpParse(computeDerivative(c.coef, s.variable))
				if !okP {
					continue
				}
				left := sfbpNegate(ast.NewMul(dc, cloneExprAST(prim)))
				return ast.NewMul(cloneExprAST(c.coef), prim), sfbpAdd(c.others, left), true
			}
		}
		s.rootSumForbidden++
		v, okV := s.integrate(c.coef, depth+1)
		s.rootSumForbidden--
		if okV {
			// exp(c*log(u)) is the principal power u^c: the pipeline's exp/log spelling of a power is no log.
			v = sfbpExpLogsToPowers(v, s.variable)
		}
		// A V with a logarithm or an Appell F1 of the variable makes no reduction (sfbpHasAppellOfVariable).
		if !okV || sfbpHasLogOfVariable(v, s.variable) || sfbpHasAppellOfVariable(v, s.variable) {
			continue
		}
		// D(A) of psi, lnGamma and zeta is no simpler than A. By parts is a reduction only if the remainder
		// cancels against the rest of the integrand: Psi(1,u)/x^2 - b*Psi(2,u)/x.
		if sfbpTabularKind(c.atom.kind) {
			remainderTerm := ast.NewMul(ast.NewMul(ast.NewInteger(big.NewInt(int64(-c.top))), cloneExprAST(v)),
				ast.NewMul(cloneExprAST(dA), sfbpPower(c.atom.expr, c.top-1)))
			after := s.tidy(sfbpAdd(c.others, remainderTerm))
			if !s.fewerAtomTerms(after, e) {
				continue
			}
		}
		remainder := ast.Expr(ast.NewMul(ast.NewMul(ast.NewInteger(big.NewInt(int64(-c.top))), cloneExprAST(v)),
			ast.NewMul(cloneExprAST(dA), sfbpPower(c.atom.expr, c.top-1))))
		// (a + b*A)*G: the part a*G of a lower power integrates to the V already in hand. Left in the sum, its
		// denominator comes back expanded, and the pipeline answers an expanded square with a root sum.
		piece := ast.Expr(ast.NewMul(cloneExprAST(v), sfbpPower(c.atom.expr, c.top)))
		others := c.others
		if others != nil && !sfbpHasAtom(others, s.variable) {
			if ratio := s.tidy(ast.NewDiv(cloneExprAST(others), cloneExprAST(c.coef))); !containsVariable(ratio, s.variable) {
				piece = ast.NewAdd(piece, ast.NewMul(ratio, cloneExprAST(v)))
				others = nil
			}
		}
		return piece, sfbpAdd(others, remainder), true
	}
	return nil, nil, false
}

// integrate returns an antiderivative of e in s.variable, or ok=false.
func (s *sfbpEngine) integrate(e ast.Expr, depth int) (ast.Expr, bool) {
	if depth > sfbpMaxDepth {
		return nil, false
	}
	if !containsVariable(e, s.variable) {
		return ast.NewMul(cloneExprAST(e), ast.NewVar(s.variable)), true
	}
	key := sfbpKey(e)
	if cached, hit := s.memo[key]; hit {
		return cached, cached != nil
	}
	s.memo[key] = nil // a request that reaches itself is not a reduction
	out, ok := s.integrateUncached(e, depth)
	if !ok {
		return nil, false
	}
	s.memo[key] = out
	return out, true
}

func (s *sfbpEngine) integrateUncached(e ast.Expr, depth int) (ast.Expr, bool) {
	var answer ast.Expr
	current := s.tidy(e)
	for i := 0; i < sfbpMaxSteps; i++ {
		if sfbpIsZero(current) {
			return sfbpAnswerOrZero(answer), true
		}
		if !containsVariable(current, s.variable) {
			return sfbpAdd(answer, ast.NewMul(current, ast.NewVar(s.variable))), true
		}
		if !sfbpHasAtom(current, s.variable) {
			piece, ok := s.elementary(current)
			if !ok {
				return nil, false
			}
			return sfbpAdd(answer, piece), true
		}
		piece, rest, ok := s.step(current, depth)
		if !ok {
			return nil, false
		}
		answer = sfbpAdd(answer, piece)
		if rest == nil {
			return sfbpAnswerOrZero(answer), true
		}
		current = s.tidy(rest)
	}
	return nil, false
}

func sfbpAnswerOrZero(a ast.Expr) ast.Expr {
	if a == nil {
		return sfbpZero()
	}
	return a
}

// sfbpDistribute lists the additive terms of e with products and quotients distributed over sums.
func sfbpDistribute(e ast.Expr) []ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			inner := sfbpDistribute(n.Expr)
			out := make([]ast.Expr, len(inner))
			for i, t := range inner {
				out[i] = sfbpNegate(t)
			}
			return out
		}
		return sfbpDistribute(n.Expr)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd:
			return append(sfbpDistribute(n.Left), sfbpDistribute(n.Right)...)
		case ast.BinarySub:
			out := sfbpDistribute(n.Left)
			for _, t := range sfbpDistribute(n.Right) {
				out = append(out, sfbpNegate(t))
			}
			return out
		case ast.BinaryMul:
			left, right := sfbpDistribute(n.Left), sfbpDistribute(n.Right)
			if len(left)*len(right) > sfbpMaxExpanded {
				return []ast.Expr{e}
			}
			var out []ast.Expr
			for _, l := range left {
				for _, r := range right {
					out = append(out, ast.NewMul(cloneExprAST(l), cloneExprAST(r)))
				}
			}
			return out
		case ast.BinaryDiv:
			var out []ast.Expr
			den := sfbpFactorCommonCalls(n.Right)
			for _, l := range sfbpDistribute(n.Left) {
				out = append(out, ast.NewDiv(l, cloneExprAST(den)))
			}
			return out
		}
	}
	return []ast.Expr{e}
}

// sfbpFactorCommonCalls pulls the calls common to every term of a sum out of it:
// t*a*sqrt(1-t^2) - t^2*sqrt(1-t^2) is (t*a - t^2)*sqrt(1-t^2). The tidy form expands a denominator
// with its radical inside, where no route reads the radical.
func sfbpFactorCommonCalls(e ast.Expr) ast.Expr {
	terms := sfbpDistribute(e)
	if len(terms) < 2 {
		return e
	}
	type factored struct {
		calls map[string]ast.Expr
		rest  []ast.Expr
		den   []ast.Expr
		sign  int
	}
	parts := make([]factored, len(terms))
	var common map[string]ast.Expr
	for i, term := range terms {
		nums, dens, sign := collectMulFactors(term)
		part := factored{calls: map[string]ast.Expr{}, den: dens, sign: sign}
		for _, f := range nums {
			if c, ok := f.(*ast.CallExpr); ok && c.Callee != nil {
				part.calls[sfbpKey(f)] = f
				continue
			}
			part.rest = append(part.rest, f)
		}
		parts[i] = part
		if i == 0 {
			common = map[string]ast.Expr{}
			for k, v := range part.calls {
				common[k] = v
			}
			continue
		}
		for k := range common {
			if _, ok := part.calls[k]; !ok {
				delete(common, k)
			}
		}
	}
	if len(common) == 0 {
		return e
	}
	var sum ast.Expr
	for _, part := range parts {
		factors := append([]ast.Expr(nil), part.rest...)
		for k, v := range part.calls {
			if _, isCommon := common[k]; !isCommon {
				factors = append(factors, v)
			}
		}
		var term ast.Expr = sfbpOne()
		if len(factors) > 0 {
			term = multiplyExprs(factors)
		}
		if len(part.den) > 0 {
			term = ast.NewDiv(term, multiplyExprs(part.den))
		}
		if part.sign < 0 {
			term = sfbpNegate(term)
		}
		sum = sfbpAdd(sum, term)
	}
	keys := make([]string, 0, len(common))
	for k := range common {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	out := sum
	for _, k := range keys {
		out = ast.NewMul(out, common[k])
	}
	return out
}

// sfbpSplitCarrier separates a term into the factors rational in the variable and the rest, the
// carrier: calls and non-integer powers of the variable, keyed so that terms with one carrier combine.
func (s *sfbpEngine) sfbpSplitCarrier(term ast.Expr) (rational ast.Expr, carrier ast.Expr, key string) {
	variable := s.variable
	nums, dens, sign := collectMulFactors(term)
	var ratNum, ratDen, carNum, carDen []ast.Expr
	// exp(u)*exp(v)/exp(w) = exp(u + v - w) on every branch: exp is a homomorphism.
	var exponent ast.Expr
	isExp := func(f ast.Expr) (ast.Expr, bool) {
		power := ast.Expr(nil)
		if b, ok := f.(*ast.BinaryExpr); ok && b.Op == ast.BinaryPow {
			if _, isConst := evalNumericRationalConstant(b.Right); isConst {
				f, power = b.Left, b.Right
			}
		}
		c, ok := f.(*ast.CallExpr)
		if !ok || c.Callee == nil || !strings.EqualFold(c.Callee.Name, "exp") || len(c.Args) != 1 || !containsVariable(c, variable) {
			return nil, false
		}
		if power != nil {
			return ast.NewMul(power, c.Args[0]), true
		}
		return c.Args[0], true
	}
	keptNums := nums[:0:0]
	for _, f := range nums {
		if arg, ok := isExp(f); ok {
			exponent = sfbpAdd(exponent, arg)
			continue
		}
		keptNums = append(keptNums, f)
	}
	keptDens := dens[:0:0]
	for _, f := range dens {
		if arg, ok := isExp(f); ok {
			exponent = sfbpAdd(exponent, sfbpNegate(arg))
			continue
		}
		keptDens = append(keptDens, f)
	}
	nums, dens = keptNums, keptDens
	if exponent != nil {
		nums = append(nums, ast.NewCall("exp", s.tidy(exponent)))
	}
	isCarrier := func(f ast.Expr) bool {
		switch n := f.(type) {
		case *ast.CallExpr:
			return containsVariable(n, variable)
		case *ast.BinaryExpr:
			if n.Op != ast.BinaryPow || !containsVariable(n, variable) {
				return false
			}
			power, ok := evalNumericRationalConstant(n.Right)
			if !ok || !power.IsInt() {
				return true
			}
			_, isCall := n.Left.(*ast.CallExpr)
			return isCall
		}
		return false
	}
	for _, f := range nums {
		if isCarrier(f) {
			carNum = append(carNum, f)
		} else {
			ratNum = append(ratNum, f)
		}
	}
	for _, f := range dens {
		if isCarrier(f) {
			carDen = append(carDen, f)
		} else {
			ratDen = append(ratDen, f)
		}
	}
	build := func(top, bottom []ast.Expr) ast.Expr {
		var out ast.Expr = sfbpOne()
		if len(top) > 0 {
			out = multiplyExprs(top)
		}
		if len(bottom) > 0 {
			out = ast.NewDiv(out, multiplyExprs(bottom))
		}
		return out
	}
	rational = build(ratNum, ratDen)
	if sign < 0 {
		rational = sfbpNegate(rational)
	}
	carrier = build(carNum, carDen)
	keys := make([]string, 0, len(carNum)+len(carDen))
	for _, f := range carNum {
		keys = append(keys, "*"+sfbpKey(f))
	}
	for _, f := range carDen {
		keys = append(keys, "/"+sfbpKey(f))
	}
	sort.Strings(keys)
	return rational, carrier, strings.Join(keys, "")
}

// sfbpGroups writes an atom-free integrand as a sum of carrier*rational pieces, one per carrier.
func (s *sfbpEngine) sfbpGroups(e ast.Expr) ([]ast.Expr, bool) {
	var terms []ast.Expr
	for _, term := range sfbpDistribute(e) {
		terms = append(terms, s.sfbpLinearizeTerm(term, 0)...)
		if len(terms) > sfbpMaxExpanded {
			return nil, false
		}
	}
	sums := map[string]ast.Expr{}
	carriers := map[string]ast.Expr{}
	var order []string
	for _, term := range terms {
		rational, carrier, key := s.sfbpSplitCarrier(term)
		if prev, ok := sums[key]; ok {
			sums[key] = ast.NewAdd(prev, rational)
			continue
		}
		sums[key] = rational
		carriers[key] = carrier
		order = append(order, key)
	}
	if len(order) > sfbpMaxTerms {
		return nil, false
	}
	var out []ast.Expr
	for _, key := range order {
		coef := s.tidy(sums[key])
		if sfbpIsZero(coef) {
			continue
		}
		out = append(out, ast.NewMul(coef, carriers[key]))
	}
	return out, true
}

// elementary integrates an atom-free expression piece by piece, then as a whole.
func (s *sfbpEngine) elementary(e ast.Expr) (ast.Expr, bool) {
	if groups, ok := s.sfbpGroups(e); ok {
		var answer ast.Expr
		complete := true
		for _, g := range groups {
			piece, okP := s.elementaryPiece(g)
			if !okP {
				complete = false
				break
			}
			answer = sfbpAdd(answer, piece)
		}
		if complete {
			return sfbpAnswerOrZero(answer), true
		}
	}
	if sfbpHasFractionalPowerOfVariable(e, s.variable) && sfbpHasExpOfVariable(e, s.variable) {
		return nil, false // see elementaryPiece
	}
	if answer, ok := s.gaussianPiece(e); ok {
		return answer, true
	}
	return s.innerIntegral(e)
}

// gaussianPiece integrates a sum of modes x^n*exp(A*x^2 + B*x + C) with a Gaussian among them directly
// (gaussianModeSumAnswer, a leaf), in erf and erfi of the normal form of
// integrate_error_function_normal_form.go. The pipeline answers a Gaussian with NUMERIC coefficients, which is
// what the change of variable t = a + b*x leaves, in Kummer M, Whittaker M or Gamma(-1/2, t^2): correct
// functions, but not the atom erf(t) of the integrand, so the remainder of the next by-parts step did not
// recombine (erf(b*x)*exp(-b^2*x^2)/x^2, erf(a+b*x)^2; Ferratica-rz05c). The assembled answer is
// checked against the original integrand like every other.
func (s *sfbpEngine) gaussianPiece(e ast.Expr) (ast.Expr, bool) {
	if !sfbpHasExpOfVariable(e, s.variable) {
		return nil, false
	}
	text, ok := gaussianModeSumAnswer(e, s.variable)
	if !ok {
		return nil, false
	}
	parsed, okP := sfbpParse(text)
	if !okP {
		return nil, false
	}
	return sfbpErrorAtomNormalForm(parsed), true
}

func (s *sfbpEngine) elementaryPiece(e ast.Expr) (ast.Expr, bool) {
	if !containsVariable(e, s.variable) {
		return ast.NewMul(e, ast.NewVar(s.variable)), true
	}
	if answer, ok := s.evenRationalPiece(e); ok {
		return answer, true
	}
	if coef, carrier, _ := s.sfbpSplitCarrier(e); carrier != nil {
		// Two radicals: the pipeline's closed forms come first, and its root sum over a quartic with them
		// is beyond any check, so it is a last resort below.
		if s.hasTwoRadicals(carrier) {
			s.rootSumForbidden++
			answer, ok := s.innerIntegral(e)
			s.rootSumForbidden--
			if ok {
				return answer, true
			}
			delete(s.innerMemo, sfbpKey(e))
		}
		if answer, ok := s.oddCofactorPiece(coef, carrier); ok {
			return answer, true
		}
		if answer, ok := s.evenCofactorPiece(coef, carrier); ok {
			return answer, true
		}
		if answer, ok := s.sqrtPolePiece(coef, carrier); ok {
			return answer, true
		}
	}
	if answer, ok := s.gaussianPiece(e); ok {
		return answer, true
	}
	if answer, ok := s.monomialRule(e); ok {
		return answer, true
	}
	// exp(beta*x)*x^r over another pole: the monomial rule has declined, and such a product of a fractional
	// power and a pole has no closed form in Gamma. The pipeline would run for minutes to say so.
	if sfbpHasFractionalPowerOfVariable(e, s.variable) && sfbpHasExpOfVariable(e, s.variable) {
		return nil, false
	}
	return s.innerIntegral(e)
}

func sfbpHasExpOfVariable(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		return sfbpHasExpOfVariable(n.Left, variable) || sfbpHasExpOfVariable(n.Right, variable)
	case *ast.UnaryExpr:
		return sfbpHasExpOfVariable(n.Expr, variable)
	case *ast.CallExpr:
		return n.Callee != nil && strings.EqualFold(n.Callee.Name, "exp") && containsVariable(n, variable)
	}
	return false
}

// hasTwoRadicals reports a carrier with radicals of two radicands.
func (s *sfbpEngine) hasTwoRadicals(carrier ast.Expr) bool {
	nums, dens, _ := collectMulFactors(carrier)
	seen := map[string]bool{}
	for _, f := range append(append([]ast.Expr(nil), nums...), dens...) {
		if q, _, ok := sfbpRadicalFactor(f); ok {
			seen[sfbpKey(q)] = true
		}
	}
	return len(seen) >= 2
}

// monomialRule applies a closed rule to every monomial of a piece, or to none of them.
func (s *sfbpEngine) monomialRule(e ast.Expr) (ast.Expr, bool) {
	var answer ast.Expr
	terms := sfbpDistribute(e)
	if len(terms) > sfbpMaxTerms {
		return nil, false
	}
	for _, term := range terms {
		piece, ok := s.monomialPiece(term)
		if !ok {
			return nil, false
		}
		answer = sfbpAdd(answer, piece)
	}
	return answer, answer != nil
}

// innerIntegral asks the full pipeline, with the piece's x-free factor kept out and the coefficients of its
// radicands renamed: a parametric coefficient field is what makes the pipeline slow (shift-linear-factor-and-compress
// in its memory of 30 minutes against 80 ms), and the coefficients of a primitive are rational in those of
// the integrand whatever their values, so renaming them is an identity. A root sum has no AST; it is
// carried as a symbol, in a part of the answer that nothing differentiates.
func (s *sfbpEngine) innerIntegral(e ast.Expr) (ast.Expr, bool) {
	text := sfbpKey(e)
	if cached, hit := s.innerMemo[text]; hit {
		return cached, cached != nil
	}
	if s.inner <= 0 {
		return nil, false
	}
	s.inner--
	if s.innerMemo == nil {
		s.innerMemo = map[string]ast.Expr{}
	}
	s.innerMemo[text] = nil
	constant, rest := s.splitConstantFactor(e)
	compressed, names, values := s.compressCoefficients(rest)
	params := append(append([]string(nil), s.params...), names...)
	answer, ok := postFailureFormula(integrateInnerOutcome(sfbpKey(compressed), s.variable, params))
	if !ok && s.binomialSpecial {
		// The binomial special-function builders directly, only after the pipeline declined: its answers (2F1
		// where it has one) are kept as they were (integrate_inverse_circular_by_parts.go).
		answer, ok = sfbpSymbolicBinomialSpecial(compressed, s.variable)
	}
	if !ok || (answerHasRootSum(answer) && s.rootSumForbidden > 0) {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "special-function-by-parts inner decline in %s on %q\n", s.variable, sfbpKey(compressed))
		}
		return nil, false
	}
	var parsed ast.Expr
	if answerHasRootSum(answer) {
		for _, name := range names {
			answer = regexp.MustCompile(`\b`+name+`\b`).ReplaceAllString(answer, "("+sfbpKey(values[name])+")")
		}
		if s.rootSums == nil {
			s.rootSums = map[string]string{}
		}
		symbol := "Zrs" + strconv.Itoa(len(s.rootSums)+1)
		s.rootSums[symbol] = answer
		s.params = append(append([]string(nil), s.params...), symbol)
		parsed = ast.NewVar(symbol)
	} else {
		var okP bool
		parsed, okP = sfbpParse(answer)
		if !okP {
			return nil, false
		}
		for _, name := range names {
			parsed = substituteSymbolAST(parsed, name, values[name])
		}
		// erfi(sqrt(-(b^2))*x)/sqrt(-(b^2)) is erf(b*x)/b: one atom with the integrand's, so that the
		// remainder of the next step recombines (integrate_error_function_normal_form.go).
		parsed = sfbpErrorAtomNormalForm(parsed)
	}
	out := ast.Expr(ast.NewMul(constant, parsed))
	s.innerMemo[text] = out
	return out, true
}

// splitConstantFactor returns C and h with e = C*h, C free of the variable.
func (s *sfbpEngine) splitConstantFactor(e ast.Expr) (ast.Expr, ast.Expr) {
	nums, dens, sign := collectMulFactors(e)
	var cn, cd, rn, rd []ast.Expr
	for _, f := range nums {
		if containsVariable(f, s.variable) {
			rn = append(rn, f)
		} else {
			cn = append(cn, f)
		}
	}
	for _, f := range dens {
		if containsVariable(f, s.variable) {
			rd = append(rd, f)
		} else {
			cd = append(cd, f)
		}
	}
	build := func(top, bottom []ast.Expr) ast.Expr {
		var out ast.Expr = sfbpOne()
		if len(top) > 0 {
			out = multiplyExprs(top)
		}
		if len(bottom) > 0 {
			out = ast.NewDiv(out, multiplyExprs(bottom))
		}
		return out
	}
	constant := build(cn, cd)
	if sign < 0 {
		constant = sfbpNegate(constant)
	}
	return constant, build(rn, rd)
}

// compressCoefficients renames the non-numeric coefficients of every radicand that is a polynomial in the
// variable.
func (s *sfbpEngine) compressCoefficients(e ast.Expr) (ast.Expr, []string, map[string]ast.Expr) {
	values := map[string]ast.Expr{}
	keyToName := map[string]string{}
	var names []string
	name := func(c ast.Expr) ast.Expr {
		if _, numeric := evalNumericRationalConstant(c); numeric {
			return c
		}
		key := sfbpKey(c)
		if n, ok := keyToName[key]; ok {
			return ast.NewVar(n)
		}
		n := "Zcf" + strconv.Itoa(len(names)+1)
		keyToName[key] = n
		names = append(names, n)
		values[n] = c
		return ast.NewVar(n)
	}
	var walk func(ast.Expr) ast.Expr
	walk = func(n ast.Expr) ast.Expr {
		switch v := n.(type) {
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: v.Op, Expr: walk(v.Expr)}
		case *ast.CallExpr:
			if !containsVariable(v, s.variable) {
				return n
			}
			args := make([]ast.Expr, len(v.Args))
			for i, a := range v.Args {
				args[i] = walk(a)
				if v.Callee != nil && strings.EqualFold(v.Callee.Name, "sqrt") {
					if out, ok := s.compressPolynomial(a, name); ok {
						args[i] = out
					}
				}
			}
			return &ast.CallExpr{Callee: v.Callee, Args: args}
		case *ast.BinaryExpr:
			if !containsVariable(v, s.variable) {
				return n
			}
			// Only a radicand: a rational part keeps its coefficients, because the core factors a
			// denominator over Q(params) and a square renamed term by term is an irreducible quadratic.
			if v.Op == ast.BinaryPow {
				if r, isConst := evalNumericRationalConstant(v.Right); isConst && !r.IsInt() {
					if out, ok := s.compressPolynomial(v.Left, name); ok {
						return &ast.BinaryExpr{Op: v.Op, Left: out, Right: v.Right}
					}
				}
			}
			return &ast.BinaryExpr{Op: v.Op, Left: walk(v.Left), Right: walk(v.Right)}
		}
		return n
	}
	return walk(e), names, values
}

// compressPolynomial rewrites a polynomial sum as sum_k name(c_k)*x^k; ok=false if it is not one.
func (s *sfbpEngine) compressPolynomial(e ast.Expr, name func(ast.Expr) ast.Expr) (ast.Expr, bool) {
	if !sfbpIsPolynomial(e, s.variable) {
		return nil, false
	}
	terms := sfbpDistribute(e)
	if len(terms) < 2 || len(terms) > sfbpMaxExpanded {
		return nil, false
	}
	coef := map[int64]ast.Expr{}
	for _, term := range terms {
		m, ok := sfbpReadMonomial(term, s.variable)
		if !ok || m.gamma != nil || m.expArg != nil || m.logDen != nil || m.trigArg != nil {
			return nil, false
		}
		k, isInt := sfbpSmallInteger(sfbpCanonicalOrder(m.power))
		if !isInt || k < 0 {
			return nil, false
		}
		coef[k] = sfbpAdd(coef[k], m.constant)
	}
	keys := make([]int64, 0, len(coef))
	for k := range coef {
		keys = append(keys, k)
	}
	sort.Slice(keys, func(i, j int) bool { return keys[i] < keys[j] })
	var out ast.Expr
	for _, k := range keys {
		c := sfbpCanonicalOrder(coef[k])
		if sfbpIsZero(c) {
			continue
		}
		term := name(c)
		switch {
		case k == 1:
			term = ast.NewMul(term, ast.NewVar(s.variable))
		case k > 1:
			term = ast.NewMul(term, ast.NewPower(ast.NewVar(s.variable), ast.NewInteger(big.NewInt(k))))
		}
		out = sfbpAdd(out, term)
	}
	return out, out != nil
}

// sfbpMonomial is a product C * x^power * (gamma*x)^q * exp(expArg) / log(logDen), power and q possibly
// symbolic; scaled, expArg and logDen may be absent.
type sfbpMonomial struct {
	constant ast.Expr
	power    ast.Expr
	gamma    ast.Expr
	q        ast.Expr
	expArg   ast.Expr
	logDen   ast.Expr
	trigName string
	trigArg  ast.Expr
}

// sfbpReadMonomial reads a product of that shape; ok=false when a factor is anything else.
func sfbpReadMonomial(term ast.Expr, variable string) (sfbpMonomial, bool) {
	nums, dens, sign := collectMulFactors(term)
	out := sfbpMonomial{power: sfbpZero()}
	var consts, constDens []ast.Expr
	addPower := func(p ast.Expr, scale int64) {
		out.power = ast.NewAdd(out.power, ast.NewMul(ast.NewInteger(big.NewInt(scale)), p))
	}
	// scaled reads gamma*x as gamma, which is free of x.
	scaled := func(base ast.Expr) (ast.Expr, bool) {
		bn, bd, bs := collectMulFactors(base)
		if len(bd) > 0 {
			return nil, false
		}
		var rest []ast.Expr
		found := 0
		for _, f := range bn {
			if sym, isSym := f.(*ast.Symbol); isSym && sym.Name == variable {
				found++
				continue
			}
			if containsVariable(f, variable) {
				return nil, false
			}
			rest = append(rest, f)
		}
		if found != 1 {
			return nil, false
		}
		var g ast.Expr = sfbpOne()
		if len(rest) > 0 {
			g = multiplyExprs(rest)
		}
		if bs < 0 {
			g = sfbpNegate(g)
		}
		return g, true
	}
	read := func(f ast.Expr, scale int64) bool {
		switch n := f.(type) {
		case *ast.Symbol:
			if n.Name == variable {
				addPower(sfbpOne(), scale)
				return true
			}
		case *ast.BinaryExpr:
			if n.Op != ast.BinaryPow || containsVariable(n.Right, variable) {
				return false
			}
			if base, isSym := n.Left.(*ast.Symbol); isSym && base.Name == variable {
				addPower(n.Right, scale)
				return true
			}
			if g, ok := scaled(n.Left); ok && out.gamma == nil {
				out.gamma = g
				out.q = ast.NewMul(ast.NewInteger(big.NewInt(scale)), n.Right)
				return true
			}
		case *ast.CallExpr:
			if n.Callee == nil || len(n.Args) != 1 {
				return false
			}
			name := strings.ToLower(n.Callee.Name)
			if name != "sqrt" && name != "cbrt" {
				return false
			}
			root := big.NewRat(scale, 2)
			if name == "cbrt" {
				root = big.NewRat(scale, 3)
			}
			if base, isSym := n.Args[0].(*ast.Symbol); isSym && base.Name == variable {
				addPower(sfbpRat(root), 1)
				return true
			}
			if g, ok := scaled(n.Args[0]); ok && out.gamma == nil {
				out.gamma = g
				out.q = sfbpRat(root)
				return true
			}
		}
		return false
	}
	for _, f := range nums {
		if !containsVariable(f, variable) {
			consts = append(consts, f)
			continue
		}
		if read(f, 1) {
			continue
		}
		if c, isCall := f.(*ast.CallExpr); isCall && c.Callee != nil && strings.EqualFold(c.Callee.Name, "exp") && len(c.Args) == 1 && out.expArg == nil {
			out.expArg = c.Args[0]
			continue
		}
		if name, arg, isTrig := sfbpTrigFactor(f); isTrig && out.trigArg == nil {
			out.trigName, out.trigArg = name, arg
			continue
		}
		return sfbpMonomial{}, false
	}
	for _, f := range dens {
		if !containsVariable(f, variable) {
			constDens = append(constDens, f)
			continue
		}
		if read(f, -1) {
			continue
		}
		if c, isCall := f.(*ast.CallExpr); isCall && c.Callee != nil && strings.EqualFold(c.Callee.Name, "log") && len(c.Args) == 1 && out.logDen == nil {
			out.logDen = c.Args[0]
			continue
		}
		return sfbpMonomial{}, false
	}
	out.constant = sfbpOne()
	if len(consts) > 0 {
		out.constant = multiplyExprs(consts)
	}
	if len(constDens) > 0 {
		out.constant = ast.NewDiv(out.constant, multiplyExprs(constDens))
	}
	if sign < 0 {
		out.constant = sfbpNegate(out.constant)
	}
	return out, true
}

// monomialPiece integrates one monomial by a closed rule; ok=false leaves it to the pipeline.
//
// A factor (gamma*x)^q is x^q times the locally constant unit (gamma*x)^q*x^(-q) (Corless-Jeffrey 1996,
// Thm 5), so with R the total power of x, int C*x^r*(gamma*x)^q*exp(alpha+beta*x) dx is the unit times
// int C*x^R*exp(alpha+beta*x) dx. For beta != 0 and a non-integer R, with s = R + 1 and w = -beta*x,
//
//	int x^R*exp(beta*x) dx = -x^s * w^(-s) * Gamma(s, w),
//
// by NIST 8.8.13 and the local constancy of x^s*w^(-s): the derivative is
// x^s*w^(-s)*w^(s-1)*(-beta)*exp(beta*x) = x^(s-1)*exp(beta*x), on every branch. Without the
// exponential it is the power rule. int x^k/log(x) dx = Ei((k+1)*log(x)) for an integer k, on every branch
// (exp((k+1)*log x) = x^(k+1)), where li(x^(k+1)) is off on the left half plane because log(x^(k+1)) is
// not (k+1)*log(x) there; k = -1 is log(log(x)).
func (s *sfbpEngine) monomialPiece(term ast.Expr) (ast.Expr, bool) {
	m, ok := sfbpReadMonomial(term, s.variable)
	if !ok {
		// exp/(t*m + t): a factor c*t^j that tidy expanded (integrate_log_argument_special.go).
		return s.expTermPiece(term)
	}
	x := ast.NewVar(s.variable)
	total := ast.Expr(m.power)
	if m.gamma != nil {
		total = ast.NewAdd(total, m.q)
	}
	total = sfbpCanonicalOrder(total)
	if m.trigArg != nil && m.expArg != nil {
		// exp times sin, cos, sinh or cosh: Euler's formula and Ei or erf (integrate_log_argument_special.go).
		return s.expTrigMonomialPiece(m, total)
	}
	if m.trigArg != nil {
		k, isInt := sfbpSmallInteger(total)
		if !isInt || m.gamma != nil || m.expArg != nil || m.logDen != nil {
			return nil, false
		}
		prim, okT := s.trigPrimitive(m.trigName, m.trigArg, k)
		if !okT {
			return nil, false
		}
		return ast.NewMul(cloneExprAST(m.constant), prim), true
	}
	if m.logDen != nil {
		k, isInt := sfbpSmallInteger(total)
		if m.expArg != nil || m.gamma != nil || !isInt || sfbpKey(m.logDen) != s.variable {
			return nil, false
		}
		logX := ast.NewCall("log", x)
		if k == -1 {
			return ast.NewMul(cloneExprAST(m.constant), ast.NewCall("log", logX)), true
		}
		return ast.NewMul(cloneExprAST(m.constant), ast.NewCall("Ei", ast.NewMul(ast.NewInteger(big.NewInt(k+1)), logX))), true
	}
	withUnit := func(e ast.Expr) ast.Expr {
		if m.gamma == nil {
			return e
		}
		unit := ast.NewMul(ast.NewPower(ast.NewMul(cloneExprAST(m.gamma), x), cloneExprAST(m.q)),
			ast.NewPower(x, sfbpNegate(cloneExprAST(m.q))))
		return ast.NewMul(unit, e)
	}
	integerTotal := false
	if r, isConst := evalNumericRationalConstant(total); isConst && r.IsInt() {
		integerTotal = true
	}
	if m.expArg == nil {
		if integerTotal && m.gamma == nil {
			return nil, false // a rational function: the pipeline's
		}
		if r, isConst := evalNumericRationalConstant(total); isConst && r.Cmp(big.NewRat(-1, 1)) == 0 {
			return withUnit(ast.NewMul(cloneExprAST(m.constant), ast.NewCall("log", x))), true
		}
		next := sfbpCanonicalOrder(ast.NewAdd(cloneExprAST(total), sfbpOne()))
		return withUnit(ast.NewDiv(ast.NewMul(cloneExprAST(m.constant), ast.NewPower(x, next)), cloneExprAST(next))), true
	}
	beta, okD := sfbpParse(computeDerivative(m.expArg, s.variable))
	if !okD || containsVariable(beta, s.variable) {
		return nil, false
	}
	alpha := s.tidy(substituteSymbolAST(cloneExprAST(m.expArg), s.variable, sfbpZero()))
	large := false
	if k, isInt := sfbpSmallInteger(total); integerTotal && (!isInt || k >= sfbpLargeExpPower) {
		large = true
	}
	if integerTotal && !large {
		// x^k*exp(beta*x) alone goes to the pipeline: the constant C*exp(alpha) stays out of its
		// coefficient field, where parametric constants are what makes it slow. Above sfbpLargeExpPower
		// the formula below answers: the expanded polynomial has terms near k!/k^j that no numeric check
		// can cancel, and Gamma(k+1, w) is one term.
		rest := ast.Expr(ast.NewMul(ast.NewPower(x, cloneExprAST(total)), ast.NewCall("exp", ast.NewMul(s.tidy(cloneExprAST(beta)), x))))
		inner, okI := s.innerIntegral(s.tidy(rest))
		if !okI {
			return nil, false
		}
		return withUnit(ast.NewMul(sfbpWithExp(m.constant, alpha), inner)), true
	}
	order := sfbpCanonicalOrder(ast.NewAdd(cloneExprAST(total), sfbpOne()))
	w := sfbpCanonicalOrder(sfbpNegate(cloneExprAST(beta)))
	var gamma ast.Expr
	if r, isConst := evalNumericRationalConstant(w); isConst && r.Cmp(big.NewRat(1, 1)) == 0 {
		// w = x, and the unit x^s*w^(-s) is exactly 1. Left in, it is a product of 1e+100 and 1e-100
		// whose rounding swamps a Gamma(203/2, x) of size 1e+160.
		gamma = ast.NewCall("GammaInc", order, x)
	} else {
		wx := ast.NewMul(w, x)
		unit := ast.NewMul(ast.NewPower(x, cloneExprAST(order)), ast.NewPower(cloneExprAST(wx), sfbpNegate(cloneExprAST(order))))
		gamma = ast.NewMul(unit, ast.NewCall("GammaInc", cloneExprAST(order), cloneExprAST(wx)))
	}
	out := ast.Expr(ast.NewMul(sfbpWithExp(m.constant, alpha), gamma))
	return withUnit(sfbpNegate(out)), true
}

// sfbpTrigFactor reads sin, cos, sinh or cosh of anything.
func sfbpTrigFactor(f ast.Expr) (string, ast.Expr, bool) {
	c, ok := f.(*ast.CallExpr)
	if !ok || c.Callee == nil || len(c.Args) != 1 {
		return "", nil, false
	}
	switch name := strings.ToLower(c.Callee.Name); name {
	case "sin", "cos", "sinh", "cosh":
		return name, c.Args[0], true
	}
	return "", nil, false
}

// trigPrimitive is int x^k*F(alpha + beta*x) dx for F in sin, cos, sinh, cosh and an integer k:
//
//	k > 0:   x^k*G/beta - (k/beta)*int x^(k-1)*G, where G' = F
//	k = 0:   G/beta
//	k = -1:  F(alpha + beta*x) by the addition theorem over F(beta*x), then Si, Ci, Shi, Chi of beta*x
//	k < -1:  x^(k+1)*F/(k+1) - beta/(k+1)*int x^(k+1)*F'
//
// which is integration by parts (NIST 6.2.9, 6.2.11, 6.2.15, 6.2.16 for k = -1). It keeps the form the
// atoms need: the pipeline can answer with half-angle tangents or in exp, where nothing cancels against D(A).
func (s *sfbpEngine) trigPrimitive(name string, arg ast.Expr, k int64) (ast.Expr, bool) {
	du, ok := sfbpParse(computeDerivative(arg, s.variable))
	if !ok {
		return nil, false
	}
	beta := s.tidy(du)
	if containsVariable(beta, s.variable) || sfbpIsZero(beta) || k > sfbpLargeExpPower || k < -sfbpLargeExpPower {
		return nil, false
	}
	x := ast.NewVar(s.variable)
	call := func(n string) ast.Expr { return ast.NewCall(n, cloneExprAST(arg)) }
	var primitive, derivative string
	sign := int64(1)
	dSign := int64(1)
	switch name {
	case "sin":
		primitive, sign, derivative = "cos", -1, "cos"
	case "cos":
		primitive, derivative, dSign = "sin", "sin", -1
	case "sinh":
		primitive, derivative = "cosh", "cosh"
	case "cosh":
		primitive, derivative = "sinh", "sinh"
	default:
		return nil, false
	}
	num := func(n int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(n, 1)) }
	switch {
	case k == 0:
		return ast.NewDiv(ast.NewMul(num(sign), call(primitive)), cloneExprAST(beta)), true
	case k > 0:
		lower, okL := s.trigPrimitive(primitive, arg, k-1)
		if !okL {
			return nil, false
		}
		head := ast.NewDiv(ast.NewMul(ast.NewMul(num(sign), ast.NewPower(x, num(k))), call(primitive)), cloneExprAST(beta))
		tail := ast.NewDiv(ast.NewMul(ast.NewMul(num(sign*k), lower), sfbpOne()), cloneExprAST(beta))
		return ast.NewSub(head, tail), true
	case k == -1:
		alpha := s.tidy(substituteSymbolAST(cloneExprAST(arg), s.variable, sfbpZero()))
		bx := s.tidy(ast.NewMul(cloneExprAST(beta), x))
		integral := map[string]string{"sin": "Si", "cos": "Ci", "sinh": "Shi", "cosh": "Chi"}
		if sfbpIsZero(alpha) {
			return ast.NewCall(integral[name], bx), true
		}
		f := func(n string) ast.Expr { return ast.NewCall(n, cloneExprAST(alpha)) }
		sinT, cosT := ast.NewCall(integral["sin"], cloneExprAST(bx)), ast.NewCall(integral["cos"], cloneExprAST(bx))
		sinhT, coshT := ast.NewCall(integral["sinh"], cloneExprAST(bx)), ast.NewCall(integral["cosh"], cloneExprAST(bx))
		switch name {
		case "sin":
			return ast.NewAdd(ast.NewMul(f("sin"), cosT), ast.NewMul(f("cos"), sinT)), true
		case "cos":
			return ast.NewSub(ast.NewMul(f("cos"), cosT), ast.NewMul(f("sin"), sinT)), true
		case "sinh":
			return ast.NewAdd(ast.NewMul(f("sinh"), coshT), ast.NewMul(f("cosh"), sinhT)), true
		}
		return ast.NewAdd(ast.NewMul(f("cosh"), coshT), ast.NewMul(f("sinh"), sinhT)), true
	}
	// k < -1.
	upper, okU := s.trigPrimitive(derivative, arg, k+1)
	if !okU {
		return nil, false
	}
	head := ast.NewDiv(ast.NewMul(ast.NewPower(x, num(k+1)), call(name)), num(k+1))
	tail := ast.NewDiv(ast.NewMul(ast.NewMul(num(dSign), cloneExprAST(beta)), upper), num(k+1))
	return ast.NewSub(head, tail), true
}

// sfbpLinearizeTerm applies the product-to-sum identities (NIST 4.21.17-4.21.19, 4.35.27 ff.) to a term
// with two or more factors of one trigonometric family, and writes sinh and cosh through exp next to an
// exp. The pieces are single trigonometric factors, which trigPrimitive reads.
func (s *sfbpEngine) sfbpLinearizeTerm(term ast.Expr, depth int) []ast.Expr {
	if depth > 6 {
		return []ast.Expr{term}
	}
	nums, dens, sign := collectMulFactors(term)
	var trig []int
	hasExp := false
	expanded := make([]ast.Expr, 0, len(nums))
	for _, f := range nums {
		if b, ok := f.(*ast.BinaryExpr); ok && b.Op == ast.BinaryPow {
			if _, _, isTrig := sfbpTrigFactor(b.Left); isTrig {
				if n, isInt := sfbpSmallInteger(b.Right); isInt && n >= 2 && n <= 8 {
					for i := int64(0); i < n; i++ {
						expanded = append(expanded, cloneExprAST(b.Left))
					}
					continue
				}
			}
		}
		expanded = append(expanded, f)
	}
	for i, f := range expanded {
		if _, _, isTrig := sfbpTrigFactor(f); isTrig && containsVariable(f, s.variable) {
			trig = append(trig, i)
		}
		if c, ok := f.(*ast.CallExpr); ok && c.Callee != nil && strings.EqualFold(c.Callee.Name, "exp") && containsVariable(c, s.variable) {
			hasExp = true
		}
	}
	rest := func(skip ...int) []ast.Expr {
		var out []ast.Expr
	next:
		for i, f := range expanded {
			for _, k := range skip {
				if i == k {
					continue next
				}
			}
			out = append(out, f)
		}
		return out
	}
	build := func(factors []ast.Expr, extra ast.Expr) ast.Expr {
		all := append(append([]ast.Expr(nil), factors...), extra)
		out := ast.Expr(multiplyExprs(all))
		if len(dens) > 0 {
			out = ast.NewDiv(out, multiplyExprs(dens))
		}
		if sign < 0 {
			out = sfbpNegate(out)
		}
		return out
	}
	half := ast.NewNumberLiteral(big.NewRat(1, 2))
	if hasExp {
		for _, i := range trig {
			name, arg, _ := sfbpTrigFactor(expanded[i])
			if name != "sinh" && name != "cosh" {
				continue
			}
			plus := ast.Expr(ast.NewMul(half, ast.NewCall("exp", cloneExprAST(arg))))
			minus := ast.Expr(ast.NewMul(half, ast.NewCall("exp", sfbpNegate(cloneExprAST(arg)))))
			if name == "sinh" {
				minus = sfbpNegate(minus)
			}
			var out []ast.Expr
			out = append(out, s.sfbpLinearizeTerm(build(rest(i), plus), depth+1)...)
			out = append(out, s.sfbpLinearizeTerm(build(rest(i), minus), depth+1)...)
			return out
		}
	}
	if len(trig) < 2 {
		return []ast.Expr{term}
	}
	for x := 0; x < len(trig); x++ {
		for y := x + 1; y < len(trig); y++ {
			n1, a1, _ := sfbpTrigFactor(expanded[trig[x]])
			n2, a2, _ := sfbpTrigFactor(expanded[trig[y]])
			if strings.HasSuffix(n1, "h") != strings.HasSuffix(n2, "h") {
				continue
			}
			pieces, ok := s.sfbpProductToSum(n1, a1, n2, a2)
			if !ok {
				continue
			}
			var out []ast.Expr
			for _, p := range pieces {
				out = append(out, s.sfbpLinearizeTerm(build(rest(trig[x], trig[y]), p), depth+1)...)
			}
			return out
		}
	}
	return []ast.Expr{term}
}

// sfbpProductToSum writes F(a1)*G(a2) as two single calls with coefficient 1/2 and tidied arguments.
func (s *sfbpEngine) sfbpProductToSum(n1 string, a1 ast.Expr, n2 string, a2 ast.Expr) ([]ast.Expr, bool) {
	sum := s.tidy(ast.NewAdd(cloneExprAST(a1), cloneExprAST(a2)))
	diff := s.tidy(ast.NewSub(cloneExprAST(a1), cloneExprAST(a2)))
	half := func(name string, arg ast.Expr, sign int64) ast.Expr {
		// A vanishing argument: sin(0) = sinh(0) = 0 and cos(0) = cosh(0) = 1.
		coef := big.NewRat(sign, 2)
		if sfbpIsZero(arg) {
			if name == "sin" || name == "sinh" {
				return sfbpZero()
			}
			return sfbpRat(coef)
		}
		return ast.NewMul(sfbpRat(coef), ast.NewCall(name, arg))
	}
	pair := func(p, q ast.Expr) []ast.Expr { return []ast.Expr{p, q} }
	switch {
	case n1 == "sin" && n2 == "sin":
		return pair(half("cos", diff, 1), half("cos", sum, -1)), true
	case n1 == "cos" && n2 == "cos":
		return pair(half("cos", diff, 1), half("cos", sum, 1)), true
	case n1 == "sin" && n2 == "cos":
		return pair(half("sin", sum, 1), half("sin", diff, 1)), true
	case n1 == "cos" && n2 == "sin":
		return pair(half("sin", sum, 1), half("sin", diff, -1)), true
	case n1 == "sinh" && n2 == "sinh":
		return pair(half("cosh", sum, 1), half("cosh", diff, -1)), true
	case n1 == "cosh" && n2 == "cosh":
		return pair(half("cosh", sum, 1), half("cosh", diff, 1)), true
	case n1 == "sinh" && n2 == "cosh":
		return pair(half("sinh", sum, 1), half("sinh", diff, 1)), true
	case n1 == "cosh" && n2 == "sinh":
		return pair(half("sinh", sum, 1), half("sinh", diff, -1)), true
	}
	return nil, false
}

// sfbpWithExp is c*exp(alpha), without the factor when alpha = 0.
func sfbpWithExp(c, alpha ast.Expr) ast.Expr {
	if sfbpIsZero(alpha) {
		return cloneExprAST(c)
	}
	return ast.NewMul(cloneExprAST(c), ast.NewCall("exp", alpha))
}

// sfbpReplaceSubexpr replaces every subexpression printed as key.
func sfbpReplaceSubexpr(e ast.Expr, key string, to ast.Expr) ast.Expr {
	if sfbpKey(e) == key {
		return cloneExprAST(to)
	}
	switch n := e.(type) {
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: sfbpReplaceSubexpr(n.Left, key, to), Right: sfbpReplaceSubexpr(n.Right, key, to)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: sfbpReplaceSubexpr(n.Expr, key, to)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = sfbpReplaceSubexpr(a, key, to)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// sfbpTidyArguments normalizes the argument of every call and the base of every fractional power in the
// variable, so that sin(a+b*((t-a)/b)) reads sin(t).
func (s *sfbpEngine) sfbpTidyArguments(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		left := s.sfbpTidyArguments(n.Left)
		right := s.sfbpTidyArguments(n.Right)
		if n.Op == ast.BinaryPow && containsVariable(left, s.variable) {
			if p, ok := evalNumericRationalConstant(right); !ok || !p.IsInt() {
				left = s.tidy(left)
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: s.sfbpTidyArguments(n.Expr)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = a
			if containsVariable(a, s.variable) {
				args[i] = s.tidy(s.sfbpTidyArguments(a))
			}
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// affineChange returns the integrand in t = u for the first atom with an affine argument other than the
// variable itself, and the back-substitution. ok=false leaves the variable as it is.
func (s *sfbpEngine) affineChange(e ast.Expr) (ast.Expr, string, ast.Expr, bool) {
	for _, a := range sfbpAtomsOf(e, s.variable) {
		if sfbpKey(a.arg) == s.variable {
			return nil, "", nil, false
		}
		du, ok := sfbpParse(computeDerivative(a.arg, s.variable))
		if !ok {
			continue
		}
		slope := s.tidy(du)
		if containsVariable(slope, s.variable) || sfbpIsZero(slope) {
			if image, t, okD := s.derivativeDividesChange(e, a); okD {
				return image, t, cloneExprAST(a.arg), true
			}
			continue
		}
		t := freshVariableName("t", e)
		offset := s.tidy(substituteSymbolAST(cloneExprAST(a.arg), s.variable, sfbpZero()))
		xOfT := ast.NewDiv(ast.NewSub(ast.NewVar(t), offset), slope)
		image := sfbpReplaceSubexpr(e, a.key, sfbpReplaceAtomArgument(a, ast.NewVar(t)))
		image = sfbpReplaceSubexpr(image, sfbpKey(a.arg), ast.NewVar(t))
		image = substituteSymbolAST(image, s.variable, xOfT)
		return ast.NewDiv(image, cloneExprAST(slope)), t, cloneExprAST(a.arg), true
	}
	return nil, "", nil, false
}

// sfbpReplaceAtomArgument is the atom with its argument replaced.
func sfbpReplaceAtomArgument(a sfbpAtom, arg ast.Expr) ast.Expr {
	c, ok := a.expr.(*ast.CallExpr)
	if !ok {
		return a.expr
	}
	if a.kind == "loggammaof" {
		return &ast.CallExpr{Callee: c.Callee, Args: []ast.Expr{ast.NewCall(c.Args[0].(*ast.CallExpr).Callee.Name, arg)}}
	}
	args := append([]ast.Expr(nil), c.Args...)
	args[len(args)-1] = arg
	return &ast.CallExpr{Callee: c.Callee, Args: args}
}

// specialFunctionByPartsAnswer is the route. See the file comment.
func specialFunctionByPartsAnswer(expr ast.Expr, variable string, params []string) (string, bool) {
	return specialFunctionByPartsAnswerWith(expr, variable, params, false)
}

func specialFunctionByPartsAnswerWith(expr ast.Expr, variable string, params []string, binomialSpecial bool) (string, bool) {
	engine := &sfbpEngine{variable: variable, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}, binomialSpecial: binomialSpecial}
	// A fractional power of x stays a power of x in x, where sfbpReadMonomial reads it; in t it would be a
	// power of the shift t - a.
	if !sfbpHasFractionalPowerOfVariable(expr, variable) {
		if image, t, u, ok := engine.affineChange(expr); ok {
			inT := &sfbpEngine{variable: t, params: params, inner: sfbpMaxInner, memo: map[string]ast.Expr{}, binomialSpecial: binomialSpecial}
			answer, okA := inT.solve(inT.sfbpTidyArguments(image))
			if !okA {
				return "", false
			}
			text := engine.display(substituteSymbolAST(inT.restoreUnits(answer), t, u))
			return inT.restoreRootSums(text, t, sfbpKey(u)), true
		}
	}
	answer, ok := engine.solve(expr)
	if !ok {
		return "", false
	}
	return engine.restoreRootSums(engine.display(engine.restoreUnits(answer)), "", ""), true
}

// restoreRootSums writes the root sums into the finished text, reading the variable t of their text as u.
func (s *sfbpEngine) restoreRootSums(text, t, u string) string {
	for symbol, sum := range s.rootSums {
		for unitSymbol, value := range s.unitValues {
			sum = regexp.MustCompile(`\b`+unitSymbol+`\b`).ReplaceAllString(sum, "("+sfbpKey(value)+")")
		}
		if t != "" {
			sum = regexp.MustCompile(`\b`+t+`\b`).ReplaceAllString(sum, "("+u+")")
		}
		text = regexp.MustCompile(`\b`+symbol+`\b`).ReplaceAllString(text, "("+sum+")")
	}
	return text
}

// solve applies the normal form and integrates.
func (s *sfbpEngine) solve(e ast.Expr) (ast.Expr, bool) {
	normal := sfbpNormalForm(cloneExprAST(e), s.variable)
	if !sfbpHasAtom(normal, s.variable) {
		// The integrand had integer-order functions only: it is elementary now.
		return s.elementary(s.tidy(normal))
	}
	return s.integrate(normal, 0)
}

// sfbpHasFractionalPowerOfVariable reports x^r with r not an integer, sqrt(x) or cbrt(x).
func sfbpHasFractionalPowerOfVariable(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if base, ok := n.Left.(*ast.Symbol); ok && base.Name == variable {
				if r, isConst := evalNumericRationalConstant(n.Right); !isConst || !r.IsInt() {
					return true
				}
			}
		}
		return sfbpHasFractionalPowerOfVariable(n.Left, variable) || sfbpHasFractionalPowerOfVariable(n.Right, variable)
	case *ast.UnaryExpr:
		return sfbpHasFractionalPowerOfVariable(n.Expr, variable)
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 && (strings.EqualFold(n.Callee.Name, "sqrt") || strings.EqualFold(n.Callee.Name, "cbrt")) {
			if base, ok := n.Args[0].(*ast.Symbol); ok && base.Name == variable {
				return true
			}
		}
		for _, a := range n.Args {
			if sfbpHasFractionalPowerOfVariable(a, variable) {
				return true
			}
		}
	}
	return false
}

// sfbpDropExpZero writes exp(0) as 1, which the pipeline's Ei answers carry at a pole at the origin.
func sfbpDropExpZero(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: sfbpDropExpZero(n.Left), Right: sfbpDropExpZero(n.Right)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: sfbpDropExpZero(n.Expr)}
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "exp") && len(n.Args) == 1 && sfbpIsZero(n.Args[0]) {
			return sfbpOne()
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = sfbpDropExpZero(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// display normalizes the arguments, then combines like terms when that prints shorter. Both are
// identities; the check of the route reads whichever comes out.
func (s *sfbpEngine) display(answer ast.Expr) string {
	raw := sfbpKey(s.sfbpTidyArguments(sfbpDropExpZero(answer)))
	if parsed, ok := sfbpParse(raw); ok {
		if tidied := sfbpKey(s.tidy(parsed)); len(tidied) < len(raw) {
			return tidied
		}
	}
	return raw
}

// sfbpRunsBeforeCore reports an integrand in Gamma(s, u), which runs this route BEFORE the core. The
// tower reads Gamma(s, u) and answers with x^k*GammaInc(s, u) that the output pass turns into -Ei(-u) at
// s = 0, which is off by a locally constant unit times x^k, and a polynomial of degree 100 over a
// factorial, which is correct and beyond any numeric check.
func sfbpRunsBeforeCore(expr, variable string) bool {
	// acoth, asech and acsch of the variable are one call for this route, and a tower of a log over two
	// radicals for the core, which can grind for minutes on what by parts does in a second
	// (acoth(a*x)/(c+d*x^2)^(7/2)).
	if parsed, errs := parser.Parse(expr); len(errs) == 0 && parsed != nil {
		for _, a := range sfbpAtomsOf(parsed, variable) {
			if a.kind == "acoth" || a.kind == "asech" || a.kind == "acsch" {
				return true
			}
		}
	}
	if !strings.Contains(expr, "GAMMA(") && !strings.Contains(expr, "Gamma(") {
		return false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return false
	}
	found := false
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.CallExpr:
			if n.Callee != nil && len(n.Args) == 2 && isUpperGammaSpelling(n.Callee.Name) {
				found = true
			}
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(parsed)
	return found
}

// sfbpSkipsCore reports an integrand in asech or acsch of the variable, which the core reads as a log
// over radicals of a rational function of x, or in Gamma(s, u). When by parts declines there, the core grinds for
// minutes on what is in every row of RUBI 7.5, 7.6 and 8.6 either a theta-substitution row or left
// unintegrated by RUBI.
func sfbpSkipsCore(expr, variable string) bool {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return false
	}
	for _, a := range sfbpAtomsOf(parsed, variable) {
		if a.kind == "asech" || a.kind == "acsch" {
			return true
		}
		// GammaInc is the core's own spelling; it keeps the core.
		if c, ok := a.expr.(*ast.CallExpr); ok && a.kind == "gammaupper" && isUpperGammaSpelling(c.Callee.Name) {
			return true
		}
	}
	return false
}

// sfbpCoreSkippedOutcome is what the pipeline holds in place of the core's outcome: no antiderivative and no
// verdict, so the post-failure chain runs and a decline prints as one.
func sfbpCoreSkippedOutcome(expr, variable string) *IntegrationOutcome {
	result := &IntegrationOutcome{
		Expr:      expr,
		Variable:  variable,
		Status:    IntegrationStatusUnsupported,
		Formatted: UndecidedIntegralText,
		Certificate: &IntegrationCertificate{
			Engine: "service-postcore-substitution",
			Method: "exact-core-not-run",
			Reason: "The exact core is not run on asech, acsch or capital Gamma(s, u): these integrands go to the routes that read them.",
		},
	}
	result.Semantics = classifyIntegrationOutcomeSemantics(result)
	return result
}

// specialFunctionByPartsFallbackOutcome is the post-failure route of integrateExprPipeline.
func specialFunctionByPartsFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	// digamma(u), psi(u) and trigamma(u) are atoms only in the normal form, as Psi(0, u) and Psi(1, u);
	// the core declines them (Ferratica-ghs4w), so they must reach this route.
	// The integrand is then read in that spelling throughout, the check included: digamma = psi = Psi(0, .)
	// and trigamma = Psi(1, .) are two names of one function (NIST 5.2.2, 5.15), not an identity to test.
	checked := expr
	if !sfbpHasAtom(parsed, variable) {
		normal := sfbpNormalForm(cloneExprAST(parsed), variable)
		if !sfbpHasAtom(normal, variable) {
			return nil, false
		}
		parsed, checked = normal, sfbpKey(normal)
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	answer, ok := sfbpRun(parsed, variable, params)
	if !ok {
		return nil, false
	}
	ver, accepted := inverseTrigSubstitutionCheck(checked, answer, variable)
	if !accepted {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "special-function-by-parts refuted on %q: %s\n", expr, answer)
		}
		return nil, false
	}
	if ver == nil || !ver.Certifies() {
		ver = newVerified("both-sign complex numeric Match against the original integrand (verifyRenderedAnswerNumeric)")
	}
	reason := "By parts over the named special functions, after writing E_n and Gamma of an integer order over E_1 " +
		"(NIST Handbook 8.8.2, 8.19.1, 8.19.5, 8.19.12) and changing variable to the function's affine argument; " +
		"the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "special-function-by-parts", "Special-Function Integration by Parts", reason), true
}

// specialAnswerInWrittenCalls returns the by-parts answer to an integrand with a named function of a hyperbolic call
// when outcome is a special-function answer of the core and the other one is certified and shorter: the core works over exp(x) and prints
// sinh(x)*erf(cosh(x)) in exponentials, by parts gives cosh(x)*erf(cosh(x)) + 1/sqrt(pi)*exp(-(cosh(x)^2))
// (Ferratica-ouwe9). It runs after the core, so an elementary answer, (erf(cosh(x))+erfc(cosh(x)))*sinh(x), is
// never replaced.
func specialAnswerInWrittenCalls(expr, variable string, outcome *IntegrationOutcome, opts *IntegrateOptions, tracers []Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || !opts.AllowHeuristics || opts.nestedWork || opts.integrationDeadlineExpired() || outcomeHasNoAntiderivative(outcome) ||
		!containsNamedSpecialFunction(outcome.Formatted) {
		return nil, false
	}
	parsed, ok := sfbpParse(expr)
	if !ok {
		return nil, false
	}
	hyperbolic := false
	for _, a := range sfbpAtomsOf(parsed, variable) {
		visitHyperbolicCalls(a.arg, variable, func(ast.Expr) { hyperbolic = true })
	}
	if !hyperbolic {
		return nil, false
	}
	var user Tracer
	if len(tracers) > 0 {
		user = tracers[0]
	}
	byParts, ok := specialFunctionByPartsFallbackOutcome(expr, variable, nil, opts, user)
	return byParts, ok && byParts.Certificate.Verified && len(byParts.Formatted) < len(outcome.Formatted)
}

// sfbpOutcome assembles the outcome of a checked answer of this file and integrate_lambert_w_substitution.go.
func sfbpOutcome(expr, variable string, opts *IntegrateOptions, user Tracer, answer string, ver *VerificationResult, method, title, reason string) *IntegrationOutcome {
	var structured *StructuredTracer
	if opts != nil && opts.CollectTrace {
		structured = NewStructuredTracer(variable)
	}
	tracePushBoth(structured, user, title)
	traceAddStepBoth(structured, user, "Candidate", "Checked against the original integrand.", answer)
	tracePopBoth(structured, user)
	result := &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		Status:         IntegrationStatusSuccess,
		Formatted:      answer,
		UsedHeuristics: true,
		Certificate: &IntegrationCertificate{
			Engine:       "service-postcore-substitution",
			Method:       method,
			Verified:     ver.Certifies(),
			Verification: ver,
			Reason:       reason,
		},
		Trace: structuredTraceEntries(structured),
	}
	result.Semantics = classifyIntegrationOutcomeSemantics(result)
	result.Certificate.TraceEntries = len(result.Trace)
	return result
}

// sfbpRun turns a panic in the exact arithmetic into a decline: the integrand has failed every other
// route, and this must not turn that into a crash.
func sfbpRun(parsed ast.Expr, variable string, params []string) (answer string, ok bool) {
	return sfbpRunWith(parsed, variable, params, false)
}

// sfbpRunWith is sfbpRun with the engine's binomialSpecial option.
func sfbpRunWith(parsed ast.Expr, variable string, params []string, binomialSpecial bool) (answer string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "special-function-by-parts panic: %v\n", r)
			}
			answer, ok = "", false
		}
	}()
	return specialFunctionByPartsAnswerWith(parsed, variable, params, binomialSpecial)
}
