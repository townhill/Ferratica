package polynomial

import (
	"math/big"
	"math/cmplx"
	"strconv"
	"strings"

	"ferratica/ast"
)

// What dsolve adds to the implicit solution int(dy/h(y)) = int(g(x) dx) + C1 of a separable equation
// y' = g(x)*h(y): the constant solutions that the division by h(y) loses, and, for the equations whose
// factors the half-angle form used to hide, a solution in which C1 stands where a reader expects it.

// dsolveSeparatedFactors reads g and h back from the normal form "y' = (g)*(h)" of the report.
func dsolveSeparatedFactors(fields map[string]string) (g, h ast.Expr, ok bool) {
	if fields["type"] != "separable_first_order" {
		return nil, nil, false
	}
	_, rhs, found := strings.Cut(fields["normal_form"], "' = ")
	if !found {
		return nil, nil, false
	}
	parsed, err := parseStandaloneExpr(rhs)
	if err != nil {
		return nil, nil, false
	}
	product, isProduct := parsed.(*ast.BinaryExpr)
	if !isProduct || product.Op != ast.BinaryMul {
		return nil, nil, false
	}
	return product.Left, product.Right, true
}

// dsolveConstantSolutions lists the real zeros of h, each of which is a constant solution of
// y' = g(x)*h(y). Of the zeros of a periodic function it lists those of one period: pi/2 and -pi/2
// for cos(y).
func dsolveConstantSolutions(h ast.Expr, depName string) []string {
	var zeros []string
	add := func(text string) {
		if simple, err := SimplifyExactString(text); err == nil {
			text = simple
		}
		if parsed, err := parseStandaloneExpr(text); err == nil {
			if r, ok := limitPiMultiple(parsed); ok && r.Sign() != 0 {
				text = dsolvePiMultipleText(r)
			}
		}
		if len(symbolNamesOfText(text)) == 0 {
			v, ok := dsolveNumericValue(text, depName, map[string]complex128{})
			if !ok || cmplx.IsNaN(v) || cmplx.IsInf(v) || imag(v) != 0 {
				return
			}
		}
		if !containsString(zeros, text) {
			zeros = append(zeros, text)
		}
	}
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if !containsVariable(e, depName) {
			return
		}
		switch n := e.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr)
			return
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryMul:
				walk(n.Left)
				walk(n.Right)
				return
			case ast.BinaryDiv:
				walk(n.Left)
				return
			case ast.BinaryPow:
				if k, ok := evalNumericRat(n.Right); ok && k != nil {
					if k.Sign() > 0 {
						walk(n.Left)
					}
					return
				}
			}
		}
		if p, q, ok := affineInSymbol(e, depName); ok {
			add("-(" + ast.Format(q) + ")/(" + ast.Format(p) + ")")
			return
		}
		solved, err := SolveEquationString(ast.Format(e)+" = 0", depName)
		if err != nil {
			return
		}
		for i, s := range solved.Solutions {
			member := map[string]string{}
			for _, p := range solved.Parameters {
				member[p] = "0"
				if i < len(solved.members) {
					member[p] = strconv.FormatInt(solved.members[i], 10)
				}
			}
			if len(member) > 0 {
				if s, err = SubsExprString(s, member); err != nil {
					continue
				}
			}
			add(s)
		}
	}
	walk(h)
	return zeros
}

// symbolNamesOfText lists the symbols of an expression text, nil when it cannot be read.
func symbolNamesOfText(text string) []string {
	names, _, err := ExprSymbolsString(text)
	if err != nil {
		return nil
	}
	return names
}

// dsolveFactorsWereHidden reports that g*h, written in half angles, does not show its two factors.
// Such an equation was declined as unclassified before the half-angle form was kept out of the
// results; the text of the answers to the others is left as it was.
func dsolveFactorsWereHidden(g, h ast.Expr, depName, variable string) bool {
	product := ast.NewMul(g, h)
	if circularMultiple(product, variable) >= halfAngleRingMultiple {
		return true
	}
	text, err := SimplifyString(ast.Format(product), simplifyVariable(product))
	if err != nil {
		return false
	}
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return false
	}
	_, _, separable := dsolveSplitSeparable(normalizeStandaloneExpr(parsed, variable), variable, depName)
	return !separable
}

// dsolveRenamedConstant gives the arbitrary constant of a solution a simpler place. The largest part
// of the form s*C1 + q, s = 1 or -1, that holds every C1 becomes C1 + q, and the exponential
// exp(C1 + q) becomes C1*exp(q): both only name the constant anew. The sum is then written with the
// constant first, and a quotient by a rational number as a product.
func dsolveRenamedConstant(solution, variable string) string {
	parsed, err := parseStandaloneExpr(solution)
	if err != nil {
		return solution
	}
	total := countSymbol(parsed, dsolveConst)
	if total == 0 {
		return solution
	}
	var whole ast.Expr // the part s*C1 + q
	var rest string    // q
	var find func(ast.Expr) bool
	find = func(e ast.Expr) bool {
		if countSymbol(e, dsolveConst) != total {
			return false
		}
		if p, q, ok := affineInSymbol(e, dsolveConst); ok && total == 1 {
			if s, ok := evalNumericRat(p); ok && s != nil && new(big.Rat).Abs(s).Cmp(big.NewRat(1, 1)) == 0 {
				whole, rest = e, ast.Format(rewriteNeutralElements(q))
				return true
			}
		}
		switch n := e.(type) {
		case *ast.UnaryExpr:
			return find(n.Expr)
		case *ast.BinaryExpr:
			return find(n.Left) || find(n.Right)
		case *ast.CallExpr:
			for _, a := range n.Args {
				if find(a) {
					return true
				}
			}
		}
		return false
	}
	if !find(parsed) {
		return solution
	}
	sum := dsolveConst
	if tidy, ok := dsolveTidySum(rest, variable); ok && tidy != "0" {
		sum = dsolveJoinSum(dsolveConst, tidy)
		rest = tidy
	}
	replacement, err := parseStandaloneExpr(sum)
	if err != nil {
		return solution
	}
	product, err := parseStandaloneExpr(dsolveConst + "*exp(" + rest + ")")
	if err != nil {
		return solution
	}
	var replace func(ast.Expr) ast.Expr
	replace = func(e ast.Expr) ast.Expr {
		if e == whole {
			return replacement
		}
		switch n := e.(type) {
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: replace(n.Expr)}
		case *ast.BinaryExpr:
			if divisor, ok := evalNumericRat(n.Right); ok && n.Op == ast.BinaryDiv && divisor != nil && divisor.Num().IsInt64() && divisor.Num().Int64() == 1 {
				return ast.NewMul(ast.NewNumberLiteral(new(big.Rat).Inv(divisor)), replace(n.Left)) // u/(1/2) = 2*u
			}
			return &ast.BinaryExpr{Op: n.Op, Left: replace(n.Left), Right: replace(n.Right)}
		case *ast.CallExpr:
			if len(n.Args) == 1 && n.Args[0] == whole && n.Callee != nil && n.Callee.Name == "exp" {
				return product
			}
			args := make([]ast.Expr, len(n.Args))
			for i, a := range n.Args {
				args[i] = replace(a)
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}
		}
		return e
	}
	return ast.Format(rewriteNeutralElements(replace(parsed)))
}

// countSymbol counts the places where the symbol stands in e.
func countSymbol(e ast.Expr, name string) int {
	count := 0
	mapExprAST(e, func(n ast.Expr) ast.Expr {
		if s, ok := n.(*ast.Symbol); ok && s.Name == name {
			count++
		}
		return n
	})
	return count
}

// countSymbolText is countSymbol in an equation L = R given as text.
func countSymbolText(equation, name string) int {
	count := 0
	left, right, _ := splitTopLevelEquality(equation)
	for _, side := range []string{left, right} {
		if e, err := parseStandaloneExpr(side); err == nil {
			count += countSymbol(e, name)
		}
	}
	return count
}

// gudermannianArgument returns u for sec(u) + tan(u), which is (1 + s)/(1 - s) with s = tan(u/2). So
// log(sec(u) + tan(u)) = r is s = (exp(r) - 1)/(exp(r) + 1) = tanh(r/2), or u = 2*arctan(tanh(r/2)).
func gudermannianArgument(e ast.Expr) (ast.Expr, bool) {
	sum, ok := e.(*ast.BinaryExpr)
	if !ok || sum.Op != ast.BinaryAdd {
		return nil, false
	}
	name1, u1, ok1 := circularCall(sum.Left)
	name2, u2, ok2 := circularCall(sum.Right)
	if !ok1 || !ok2 || !sameExprAST(u1, u2) || !(name1 == "sec" && name2 == "tan" || name1 == "tan" && name2 == "sec") {
		return nil, false
	}
	return u1, true
}

// dsolveIsGudermannian reports a solution of the form that gudermannianArgument leads to.
func dsolveIsGudermannian(solutions []string) bool {
	for _, s := range solutions {
		if strings.Contains(s, "arctan(tanh(") {
			return true
		}
	}
	return false
}

// dsolvePiMultipleText writes r*pi as pi/2, -3*pi/4 or 2*pi.
func dsolvePiMultipleText(r *big.Rat) string {
	text := "pi"
	switch n := r.Num().String(); n {
	case "1":
	case "-1":
		text = "-pi"
	default:
		text = n + "*pi"
	}
	if !r.IsInt() {
		text += "/" + r.Denom().String()
	}
	return text
}

// dsolveInvertedConstant solves the condition, "(general at the point) - (value)", for the constant
// by undoing the operations around it one at a time. It returns nil when that is not possible. The
// caller checks the solutions.
func dsolveInvertedConstant(condition, constant string) []string {
	parsed, err := parseStandaloneExpr(condition)
	if err != nil {
		return nil
	}
	values, ok := dsolveInvertImplicit(ast.Format(dsolveFoldConstants(parsed))+" = 0", constant)
	if !ok {
		return nil
	}
	for i, v := range values {
		if parsed, err := parseStandaloneExpr(v); err == nil {
			values[i] = plainForm(ast.Format(dsolveFoldConstants(parsed)))
		}
	}
	return values
}
