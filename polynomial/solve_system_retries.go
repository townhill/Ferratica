package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
)

// SolveSystemStrings solves the equations ("lhs = rhs", or an expression meaning expression = 0) for the
// unknowns vars. solveSystemOnce says how, and what the result guarantees. A system that it declines is
// tried in two other forms with the same solutions:
//
//   - Functions without an unknown, such as cos(2), are not numbers that the exact zero tests take. One with
//     an exact value, cos(0), is replaced by it, and any other by a new symbol. The solutions for that symbol
//     hold where its conditions do, and each condition is decided at the value of the function.
//   - When a polynomial in the last unknown could not be factored over the field of the parameters, the
//     unknowns are eliminated in another order, or in the same one with a quadratic proved irreducible.
func SolveSystemStrings(equations, vars []string) (*SystemSolution, error) {
	res, err := solveSystemOnce(equations, vars, systemOptions{})
	var input *ExactInputError
	if err == nil || errors.As(err, &input) {
		return res, err
	}
	if res, ok := solveSystemWithConstants(equations, vars); ok {
		return res, nil
	}
	if errors.As(err, new(*factorOverKDeclined)) {
		if res, ok := solveSystemInOtherOrder(equations, vars); ok {
			return res, nil
		}
		if res, err := solveSystemOnce(equations, vars, systemOptions{quadraticsByProof: true}); err == nil {
			return res, nil
		}
	}
	return nil, err
}

// systemOptions are what the forms of a system differ in: rootTexts is that of exSystem, and
// quadraticsByProof that of exCtx.
type systemOptions struct {
	rootTexts         func(br exBranch, k int, constant string) (roots []string, ok bool)
	quadraticsByProof bool
}

// factorOverKDeclined is the error of factorOverK for a polynomial that could not be factored.
type factorOverKDeclined struct {
	degree int
	reason error
}

func (e *factorOverKDeclined) Error() string {
	return fmt.Sprintf("a polynomial of degree %d could not be factored over the field of the parameters (%v)", e.degree, e.reason)
}

// solveSystemInOtherOrder solves the system with each other unknown last, which is found first.
func solveSystemInOtherOrder(equations, vars []string) (*SystemSolution, bool) {
	for last := range len(vars) - 1 {
		order := append(slices.Delete(slices.Clone(vars), last, last+1), vars[last])
		res, err := solveSystemOnce(equations, order, systemOptions{rootTexts: squareRootTexts, quadraticsByProof: true})
		if err != nil || res.Free != nil {
			continue
		}
		back := func(row []string) []string {
			if row == nil {
				return nil
			}
			out := slices.Insert(slices.Clone(row[:len(row)-1]), last, row[len(row)-1])
			return out
		}
		res.Variables = back(res.Variables)
		for i, row := range res.Solutions {
			for j := range row {
				row[j] = plainQuotient(row[j])
			}
			res.Solutions[i] = back(row)
		}
		res.Particular = back(res.Particular)
		for i := range res.Basis {
			res.Basis[i] = back(res.Basis[i])
		}
		exSortSolutions(res.Solutions)
		return res, true
	}
	return nil, false
}

// sortedGenerators is a table with the symbols of text in alphabetical order, which is the order of printing.
func sortedGenerators(text string) *spGens {
	g := newSpGens()
	symbols, _, _ := ExprSymbolsString(text)
	slices.Sort(symbols)
	for _, s := range symbols {
		g.intern(s, false, true)
	}
	return g
}

// plainQuotient writes a product with quotients in it as one quotient: ((-b)*a)/sqrt(c) is -a*b/sqrt(c).
func plainQuotient(text string) string {
	e, err := parseStandaloneExpr(text)
	if err != nil {
		return text
	}
	g := sortedGenerators(text)
	e = mapExprAST(e, func(n ast.Expr) ast.Expr {
		if call, ok := n.(*ast.CallExpr); ok && call.Callee.Name == "sqrt" && len(call.Args) == 1 {
			if p, err := spFromAST(call.Args[0], g, false); err == nil {
				inside, _ := p.format(g)
				if radicand, err := parseStandaloneExpr(inside); err == nil {
					return ast.NewCall("sqrt", radicand)
				}
			}
		}
		return n
	})
	frac, err := spFractionFromAST(e, solveSymbolLeaf(g))
	if err != nil {
		return text
	}
	num, den := spCancelCommonFactor(frac.num, frac.den, g)
	top, terms := num.format(g)
	bottom, _ := den.format(g)
	if bottom == "1" {
		return top
	}
	if _, single := spSingleGenerator(den); !single || terms != 1 {
		return text
	}
	return top + "/" + bottom
}

// squareRootTexts writes the two roots of t^2 = constant with the squares taken out of the root:
// a*b/sqrt(a^2*m^2 + b^2) and its negative. They are the two square roots whatever the signs of the
// symbols are, so no absolute value is needed.
func squareRootTexts(br exBranch, k int, constant string) ([]string, bool) {
	if constant == "" || br.t.deg[k] != 2 {
		return nil, false
	}
	e, err := parseStandaloneExpr(constant)
	if err != nil {
		return nil, false
	}
	g := sortedGenerators(constant)
	frac, err := spFractionFromAST(e, spPolynomialLeaf(g))
	if err != nil || frac.num.isZero() {
		return nil, false
	}
	num, den := spCancelCommonFactor(frac.num, frac.den, g)
	outside, inside := [2]*spPoly{}, [2]*spPoly{}
	unit := big.NewRat(1, 1)
	for i, p := range []*spPoly{num, den} {
		u, factors, err := spFactorize(p, g)
		if err != nil {
			return nil, false
		}
		if i == 1 {
			u = new(big.Rat).Inv(u)
		}
		unit.Mul(unit, u)
		outside[i], inside[i] = spConst(big.NewRat(1, 1)), spConst(big.NewRat(1, 1))
		for _, f := range factors {
			out, err1 := f.poly.pow(f.mult / 2)
			in, err2 := f.poly.pow(f.mult % 2)
			if err1 != nil || err2 != nil {
				return nil, false
			}
			if outside[i], err = outside[i].mul(out); err != nil {
				return nil, false
			}
			if inside[i], err = inside[i].mul(in); err != nil {
				return nil, false
			}
		}
	}
	if root, square := exactSqrtRat(unit); square {
		outside[0].scaleBy(root)
	} else {
		inside[0].scaleBy(unit)
	}
	text := func(p *spPoly) (string, bool) {
		t, terms := p.format(g)
		if terms > 1 {
			return "(" + t + ")", false
		}
		return t, t == "1"
	}
	var top, bottom []string
	add := func(to *[]string, s string, one bool) {
		if !one {
			*to = append(*to, s)
		}
	}
	for i, to := range []*[]string{&top, &bottom} {
		s, one := text(outside[i])
		add(to, s, one)
		in, _ := inside[i].format(g)
		add(to, "sqrt("+in+")", in == "1")
	}
	root := strings.Join(top, "*")
	if root == "" {
		root = "1"
	}
	switch len(bottom) {
	case 0:
	case 1:
		root += "/" + bottom[0]
	default:
		root += "/(" + strings.Join(bottom, "*") + ")"
	}
	if e, err := parseStandaloneExpr(root); err != nil || ast.Format(e) == "" {
		return nil, false
	}
	return []string{root, "-" + root}, true
}

// solveSystemWithConstants solves the system with every function that has no unknown in it replaced.
func solveSystemWithConstants(equations, vars []string) (*SystemSolution, bool) {
	used := identifiersIn(append(slices.Clone(equations), vars...)...)
	values := map[string]string{} // the new symbols and what they stand for
	names := map[string]string{}
	changed := false
	replaced := make([]string, len(equations))
	for i, equation := range equations {
		sides := EquationSides(equation)
		for j, side := range sides {
			e, err := parseStandaloneExpr(side)
			if err != nil {
				return nil, false
			}
			e = replaceConstantCalls(e, vars, func(call *ast.CallExpr) ast.Expr {
				text := ast.Format(call)
				if exact, err := SimplifyExactString(text); err == nil {
					if v, err := parseStandaloneExpr(exact); err == nil && !hasFunctionBesidesRoots(v) {
						changed = true
						return v
					}
				}
				if names[text] == "" {
					names[text] = unusedSymbol("solveConstant", used)
					used[names[text]] = true
					values[names[text]] = text
				}
				changed = true
				return ast.NewVariable(names[text])
			})
			sides[j] = ast.Format(e)
		}
		replaced[i] = strings.Join(sides, " = ")
	}
	if !changed {
		return nil, false
	}
	res, err := solveSystemOnce(replaced, vars, systemOptions{quadraticsByProof: true})
	if err != nil {
		return nil, false
	}
	if len(values) == 0 {
		return res, true
	}
	bind := map[string]string{}
	for name, value := range values {
		bind[name] = "(" + value + ")"
	}
	back := func(text string) (string, bool) {
		if !mentionsAny(identifiersIn(text), values) {
			return text, true
		}
		out, err := SubsExprString(text, bind)
		return out, err == nil
	}
	rows := append(slices.Clone(res.Solutions), res.Basis...)
	if res.Particular != nil {
		rows = append(rows, res.Particular)
	}
	for _, row := range rows {
		for j := range row {
			ok := false
			if row[j], ok = back(row[j]); !ok {
				return nil, false
			}
		}
	}
	decide := func(conditions []string) ([]string, bool) {
		var open []string
		for _, c := range conditions {
			mentioned := identifiersIn(c)
			if !mentionsAny(mentioned, values) {
				open = append(open, c)
				continue
			}
			left, relation, right, ok := conditionSides(c)
			if !ok || relation != "!=" {
				return nil, false
			}
			difference, ok := back("(" + left + ") - (" + right + ")")
			if !ok {
				return nil, false
			}
			if zero, err := dsEntryOf(difference).isZero(""); err != nil || zero {
				return nil, false
			}
			if symbols, _, err := ExprSymbolsString(difference); err != nil {
				return nil, false
			} else if len(symbols) > 0 {
				l, okL := back(left)
				r, okR := back(right)
				if !okL || !okR {
					return nil, false
				}
				open = append(open, l+" != "+r)
			}
		}
		return open, true
	}
	ok := false
	if res.Conditions, ok = decide(res.Conditions); !ok {
		return nil, false
	}
	for i := range res.SolutionConditions {
		own, ok := decide(res.SolutionConditions[i])
		if !ok {
			return nil, false
		}
		if res.SolutionConditions[i] = own; own == nil {
			res.SolutionConditions[i] = []string{}
		}
	}
	return res, true
}

// replaceConstantCalls replaces the outermost functions, other than square roots, with no unknown in them.
func replaceConstantCalls(e ast.Expr, vars []string, replace func(*ast.CallExpr) ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: replaceConstantCalls(n.Expr, vars, replace)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: replaceConstantCalls(n.Left, vars, replace), Right: replaceConstantCalls(n.Right, vars, replace)}
	case *ast.CallExpr:
		if n.Callee.Name != "sqrt" && !slices.ContainsFunc(vars, func(v string) bool { return containsVariable(n, v) }) {
			return replace(n)
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = replaceConstantCalls(a, vars, replace)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

func hasFunctionBesidesRoots(e ast.Expr) bool {
	found := false
	mapExprAST(e, func(n ast.Expr) ast.Expr {
		if call, ok := n.(*ast.CallExpr); ok && call.Callee.Name != "sqrt" {
			found = true
		}
		return n
	})
	return found
}

func mentionsAny(names map[string]bool, of map[string]string) bool {
	for name := range of {
		if names[name] {
			return true
		}
	}
	return false
}
