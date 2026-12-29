package polynomial

// Answers computed with arctan(u) + arccot(u) as a constant symbol (Ferratica-hei75).
//
// The field builder names that sum by a constant C (resolveCofunctionDependency), because it is pi/2 where u > 0 and
// -pi/2 where u < 0 (arccot(u) = arctan(1/u), NIST Handbook 4.23.9). The answer F(x, C) satisfies DF = f as an identity
// in C. It may be used at a value of C only where "no division by 0 occurs" (Bronstein, Symbolic Integration I, §2.8
// p.68): partial fractions of 1/((x+C)*(x+pi/2)) divide by C - pi/2. Sampling does not decide this. Rounding leaves
// about 1e-16 in place of the 0, a radical can hide it (x + pi/2 - sqrt((x+pi/2)^2)), and u can have one of its signs
// on a short or distant interval only.
//
// So the burden is on the answer. When the integrand or the answer has both arctan(u) and arccot(u), arccot(u) is
// replaced by pi/2 - arctan(u) and by -pi/2 - arctan(u), without the sign that u provably never has (realLineSign), and each
// divisor, logarithm argument and base of a symbolic power with an inverse tangent in it must be proved nonzero there
// (provedNonzero). An answer that fails is withheld. That is a decline, not a statement about the integral, and it can
// lose a right answer whose divisor is outside the class that provedNonzero reads (CLAUDE.md §7: incomplete on
// purpose; the full version would decide zero in the tower with C at its value).

import (
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
)

// cofunctionSumMaxArguments bounds the different u of one answer, whose sign patterns number up to 2^u. An answer with
// more is withheld when an inverse tangent occurs in one of its divisors.
const cofunctionSumMaxArguments = 4

// inverseTangentArgument returns u and whether the call is the cotangent, for e = arctan(u) or arccot(u).
func inverseTangentArgument(e ast.Expr) (u ast.Expr, cotangent, ok bool) {
	call, isCall := e.(*ast.CallExpr)
	if !isCall || call.Callee == nil || len(call.Args) != 1 {
		return nil, false, false
	}
	switch strings.ToLower(call.Callee.Name) {
	case "atan", "arctan":
		return call.Args[0], false, true
	case "acot", "arccot":
		return call.Args[0], true, true
	}
	return nil, false, false
}

// cofunctionSumArguments lists, by their text, the u for which e contains both arctan(u) and arccot(u), and adds them
// to arguments.
func cofunctionSumArguments(e ast.Expr, arguments map[string]ast.Expr) {
	tangent, cotangent := map[string]bool{}, map[string]ast.Expr{}
	mapExprAST(e, func(e ast.Expr) ast.Expr {
		if u, cot, ok := inverseTangentArgument(e); ok && cot {
			cotangent[formatExpr(u)] = u
		} else if ok {
			tangent[formatExpr(u)] = true
		}
		return e
	})
	for text, u := range cotangent {
		if tangent[text] {
			arguments[text] = u
		}
	}
}

// withCofunctionSumValues replaces arccot(u) by pi/2 - arctan(u) where positive[u], and by -pi/2 - arctan(u) where not,
// for every u in positive.
func withCofunctionSumValues(e ast.Expr, positive map[string]bool) ast.Expr {
	return mapExprAST(e, func(e ast.Expr) ast.Expr {
		u, cotangent, ok := inverseTangentArgument(e)
		if !ok || !cotangent {
			return e
		}
		sign, known := positive[formatExpr(u)]
		if !known {
			return e
		}
		var value ast.Expr = &ast.BinaryExpr{Op: ast.BinaryDiv, Left: &ast.Symbol{Name: "pi"}, Right: ast.NewNumberLiteral(big.NewRat(2, 1))}
		if !sign {
			value = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: value}
		}
		return &ast.BinaryExpr{Op: ast.BinarySub, Left: value,
			Right: &ast.CallExpr{Callee: &ast.Symbol{Name: "arctan"}, Args: []ast.Expr{u}}}
	})
}

// cofunctionSignPatterns lists the combinations of signs that the arguments may have, positive[u] for u > 0.
func cofunctionSignPatterns(arguments map[string]ast.Expr, variable string) []map[string]bool {
	texts := make([]string, 0, len(arguments))
	for text := range arguments {
		texts = append(texts, text)
	}
	sort.Strings(texts)
	patterns := []map[string]bool{{}}
	for _, text := range texts {
		signs := []bool{true, false}
		if s := realLineSign(arguments[text], variable); s != 0 {
			signs = []bool{s > 0}
		}
		var next []map[string]bool
		for _, pattern := range patterns {
			for _, sign := range signs {
				extended := map[string]bool{text: sign}
				for k, v := range pattern {
					extended[k] = v
				}
				next = append(next, extended)
			}
		}
		patterns = next
	}
	return patterns
}

// mentionsInverseTangent reports an inverse circular or hyperbolic tangent or cotangent in e, or the imaginary unit, with
// which a route can write one as a logarithm: the places where the sum can hide.
func mentionsInverseTangent(e ast.Expr) bool {
	found := containsImaginaryUnit(e)
	mapExprAST(e, func(e ast.Expr) ast.Expr {
		if call, ok := e.(*ast.CallExpr); ok && call.Callee != nil {
			switch strings.ToLower(call.Callee.Name) {
			case "atan", "arctan", "acot", "arccot", "atanh", "arctanh", "acoth", "arccoth":
				found = true
			}
		}
		return e
	})
	return found
}

// provedNonzero reports a proof that e is not the zero function: it is p/q with p a nonzero polynomial over Q in the
// symbols and in at most one subexpression that is not rational, and that one is an elementary function of a
// non-constant rational function of the variable, hence transcendental over the rational functions. Two such
// subexpressions may be related (arctan(x) and atanh(i*x)), and so are a radical and its radicand.
func provedNonzero(e ast.Expr, variable string) bool {
	reader := &exactRationalReader{atoms: true}
	v, ok := reader.read(e)
	if !ok || densePolyIsZero(v.num) {
		return false
	}
	atoms := 0
	for _, name := range densePolyVars(v.num) {
		if readsAsConstant(name) && name != "pi" {
			return false // i^2 = -1, and no relation of e and pi is excluded
		}
		if !strings.HasPrefix(name, atomOpen) {
			continue
		}
		atoms++
		if !isTranscendentalOverRationals(name, variable) {
			return false
		}
	}
	return atoms <= 1
}

// isTranscendentalOverRationals reads an atom of exactRationalReader: an exponential, a logarithm or an inverse tangent
// of a rational function that depends on the variable.
func isTranscendentalOverRationals(atom, variable string) bool {
	parsed := mustParseOrNil(strings.TrimSuffix(strings.TrimPrefix(atom, atomOpen), atomClose))
	call, ok := parsed.(*ast.CallExpr)
	if !ok || call.Callee == nil || len(call.Args) != 1 {
		return false
	}
	switch strings.ToLower(call.Callee.Name) {
	case "exp", "log", "ln", "atan", "arctan":
	default:
		return false
	}
	v, ok := readExactRational(call.Args[0])
	if !ok || containsImaginaryUnit(call.Args[0]) {
		return false
	}
	// Written with a common factor a constant can show the variable, so the derivative p'q - pq' is read.
	p, err := denseToPolyOverFieldByVar(v.num, variable)
	if err != nil {
		return false
	}
	q, err := denseToPolyOverFieldByVar(v.den, variable)
	if err != nil {
		return false
	}
	dp, err := p.Differentiate()
	if err != nil {
		return false
	}
	dq, err := q.Differentiate()
	if err != nil {
		return false
	}
	return !dp.Mul(q).Sub(p.Mul(dq)).IsZero()
}

// entireInverseTangentCallers are the functions that are defined at every value of their argument.
var entireInverseTangentCallers = map[string]bool{
	"exp": true, "sin": true, "cos": true, "sinh": true, "cosh": true, "sqrt": true, "cbrt": true,
	"erf": true, "erfc": true, "erfi": true, "atan": true, "arctan": true, "acot": true, "arccot": true,
}

// unprovedDivisor returns a divisor, a logarithm's argument, a base of a symbolic power, or a call of a function that
// is not entire, which has an inverse tangent in it and is not proved nonzero (defined, for the call); nil if none.
func unprovedDivisor(e ast.Expr, variable string) (bad ast.Expr) {
	examine := func(d ast.Expr) {
		if bad == nil && mentionsInverseTangent(d) && !provedNonzero(d, variable) {
			bad = d
		}
	}
	visitAnswerDivisors(e, func(d ast.Expr) bool {
		examine(d)
		return bad != nil
	})
	mapExprAST(e, func(e ast.Expr) ast.Expr {
		switch n := e.(type) {
		case *ast.BinaryExpr:
			if _, literal := extractSimpleRationalLiteral(n.Right); n.Op == ast.BinaryPow && !literal {
				examine(n.Left)
			}
		case *ast.CallExpr:
			name := ""
			if n.Callee != nil {
				name = strings.ToLower(n.Callee.Name)
			}
			if entireInverseTangentCallers[name] || name == "log" || name == "ln" {
				return e
			}
			for _, a := range n.Args {
				if bad == nil && mentionsInverseTangent(a) {
					bad = e
				}
			}
		}
		return e
	})
	return bad
}

// answerUnprovedAtCofunctionSum says why the answer is not known to be defined at each value of the sums
// arctan(u) + arccot(u) of the integrand and the answer; "" when it is, or when there is no such sum. blocks are the
// root sums of the answer and body its terms outside them. A root sum with an inverse tangent in it is not known to be:
// its polynomial can lose its degree or its simple roots at the value.
func answerUnprovedAtCofunctionSum(body ast.Expr, blocks []numericRootSumBlock, integrand ast.Expr, variable string) string {
	arguments := map[string]ast.Expr{}
	cofunctionSumArguments(integrand, arguments)
	cofunctionSumArguments(body, arguments)
	for _, b := range blocks {
		for _, part := range []ast.Expr{b.rootPoly, b.coeff, b.arg} {
			cofunctionSumArguments(part, arguments)
		}
	}
	if len(arguments) == 0 {
		return ""
	}
	for _, b := range blocks {
		for _, part := range []ast.Expr{b.rootPoly, b.coeff, b.arg} {
			if mentionsInverseTangent(part) {
				return "a root sum depends on arctan(u) + arccot(u), whose value it is not proved to be defined at"
			}
		}
	}
	patterns := []map[string]bool{{}}
	if len(arguments) <= cofunctionSumMaxArguments {
		patterns = cofunctionSignPatterns(arguments, variable)
	}
	for _, positive := range patterns {
		if answerDividesByIdenticalZero(withCofunctionSumValues(integrand, positive)) != "" {
			continue // the integrand is undefined there too
		}
		if bad := unprovedDivisor(withCofunctionSumValues(body, positive), variable); bad != nil {
			return "it is not proved to be defined at every value of arctan(u) + arccot(u): " + formatExpr(bad) +
				" is not proved nonzero there"
		}
	}
	return ""
}
