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
//     hold where its conditions do, and each condition is decided at the value of the function. A linear
//     system for which that is too much goes to the arithmetic of linsolve (systemConstants.solveLinear).
//   - When a polynomial in the last unknown could not be factored over the field of the parameters, the
//     unknowns are eliminated in another order, or in the same one with a quadratic proved irreducible. So they are
//     for a quadratic in many symbols (nonlinearInManySymbols): the other order often needs fewer conditions. For
//     y = m*x and an ellipse it finds x first, and the solutions hold for m = 0 too.
func SolveSystemStrings(equations, vars []string) (*SystemSolution, error) {
	res, err := solveSystemOnce(equations, vars, systemOptions{otherOrderFirst: true})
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

// systemOptions are what the forms of a system differ in: rootTexts and maxTerms are those of exSystem, and
// quadraticsByProof and otherOrderFirst those of exCtx.
type systemOptions struct {
	rootTexts         func(br exBranch, k int, constant string) (roots []string, ok bool)
	maxTerms          int
	quadraticsByProof bool
	otherOrderFirst   bool
}

// nonlinearInManySymbols reports that p has four symbols or more and is linear in none of them.
func nonlinearInManySymbols(p *spPoly) bool {
	vars, degs := spVarDegrees(p)
	return len(vars) >= 4 && !slices.Contains(degs, 1)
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

// systemConstants is a system in which every function without an unknown has been replaced: one with an exact
// value by that, and any other by a new symbol.
type systemConstants struct {
	equations []string
	values    map[string]string // the new symbols and what they stand for
	bind      map[string]string // the same, with the values in parentheses
}

// readSystemConstants reports false when there is nothing to replace.
func readSystemConstants(equations, vars []string) (*systemConstants, bool) {
	used := identifiersIn(append(slices.Clone(equations), vars...)...)
	k := &systemConstants{equations: make([]string, len(equations)), values: map[string]string{}, bind: map[string]string{}}
	names := map[string]string{}
	changed := false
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
					name := unusedSymbol("solveConstant", used)
					names[text], used[name] = name, true
					k.values[name], k.bind[name] = text, "("+text+")"
				}
				changed = true
				return ast.NewVariable(names[text])
			})
			sides[j] = ast.Format(e)
		}
		k.equations[i] = strings.Join(sides, " = ")
	}
	return k, changed
}

// back writes text with the functions in place of the symbols.
func (k *systemConstants) back(text string) (string, bool) {
	if !mentionsAny(identifiersIn(text), k.values) {
		return text, true
	}
	out, err := SubsExprString(text, k.bind)
	return out, err == nil
}

// decide goes through conditions "left != right" and returns those that are left for the parameters. ok is
// false when one does not hold at the values of the functions, or could not be decided.
func (k *systemConstants) decide(conditions []string) (open []string, ok bool) {
	for _, c := range conditions {
		if !mentionsAny(identifiersIn(c), k.values) {
			open = append(open, c)
			continue
		}
		left, relation, right, ok := conditionSides(c)
		if !ok || relation != "!=" {
			return nil, false
		}
		difference, ok := k.back("(" + left + ") - (" + right + ")")
		if !ok {
			return nil, false
		}
		symbols, _, err := ExprSymbolsString(difference)
		if err != nil {
			return nil, false
		}
		if !certifiedNonzeroAtSample(difference, symbols) {
			if zero, err := dsEntryOf(difference).isZero(""); err != nil || zero {
				return nil, false
			}
		}
		if len(symbols) > 0 {
			l, okL := k.back(left)
			r, okR := k.back(right)
			if !okL || !okR {
				return nil, false
			}
			open = append(open, l+" != "+r)
		}
	}
	return open, true
}

// certifiedNonzeroAtSample reports whether text is certainly not 0 at a sample point, which for a number is its value.
// It comes before the exact zero test, which writes the whole expression in a differential field first: for the
// determinant of a system with four unknowns that did not end.
func certifiedNonzeroAtSample(text string, symbols []string) bool {
	names := map[string]bool{}
	for _, name := range symbols {
		names[name] = true
	}
	nonzero, ok := exNonzeroAt(text, exSamplePoint(names, 0))
	return ok && nonzero
}

// solveSystemWithConstants solves the system with every function that has no unknown in it replaced.
func solveSystemWithConstants(equations, vars []string) (*SystemSolution, bool) {
	k, ok := readSystemConstants(equations, vars)
	if !ok {
		return nil, false
	}
	res, err := solveSystemOnce(k.equations, vars, systemOptions{quadraticsByProof: true, maxTerms: systemMaxEntryTerms})
	if errors.Is(err, errExEntriesTooLarge) {
		if res, ok := k.solveLinear(equations, vars); ok {
			return res, true
		}
		res, err = solveSystemOnce(k.equations, vars, systemOptions{quadraticsByProof: true})
	}
	if err == nil && k.restore(res) {
		return res, true
	}
	return k.solveLinear(equations, vars)
}

// restore puts the functions back into a solution for the symbols. It reports false when a condition of the
// solution does not hold or could not be decided.
func (k *systemConstants) restore(res *SystemSolution) bool {
	if len(k.values) == 0 {
		return true
	}
	rows := append(slices.Clone(res.Solutions), res.Basis...)
	if res.Particular != nil {
		rows = append(rows, res.Particular)
	}
	for _, row := range rows {
		for j := range row {
			ok := false
			if row[j], ok = k.back(row[j]); !ok {
				return false
			}
		}
	}
	ok := false
	if res.Conditions, ok = k.decide(res.Conditions); !ok {
		return false
	}
	for i := range res.SolutionConditions {
		own, ok := k.decide(res.SolutionConditions[i])
		if !ok {
			return false
		}
		if res.SolutionConditions[i] = own; own == nil {
			res.SolutionConditions[i] = []string{}
		}
	}
	return true
}

// systemMaxEntryTerms bounds the entries in the elimination of a linear system whose functions are symbols.
// To the elimination cos(4), sin(4) and cos(8) are unrelated, and an entry that is 0 or short for the functions
// can be a long polynomial in the symbols. In a system of four unknowns the entries have some 40 terms; in
// larger ones, where they passed 200 terms, the elimination did not end.
const systemMaxEntryTerms = 100

// solveLinear solves a linear system as linsolve does (exact_functions.go), where the relations between the
// functions are known: exp(-2) is the square of exp(-1), and cos(8) a polynomial in cos(4) and sin(4). equations
// are those before the replacement.
func (k *systemConstants) solveLinear(equations, vars []string) (*SystemSolution, bool) {
	read, err := readSystem(k.equations, vars, systemOptions{})
	if err != nil || !read.polynomial || read.divided || !read.s.isLinear() {
		return nil, false
	}
	s := read.s
	rows, rhs := make([]string, len(s.nums)), make([]string, len(s.nums))
	for i, p := range s.nums {
		row := slices.Repeat([]string{"0"}, len(s.vars))
		rhs[i] = "0"
		// The denominator stays in the entries, for the conditions that linsolve gives.
		denominator, _ := read.dens[i].format(s.c.g)
		for _, tm := range s.varTerms(p) {
			text, _ := tm.coeff.format(s.c.g)
			value, ok := k.back("(" + text + ")/(" + denominator + ")")
			if !ok {
				return nil, false
			}
			if at := slices.Index(tm.exp, 1); at >= 0 {
				row[at] = value
			} else {
				rhs[i] = "-(" + value + ")"
			}
		}
		rows[i] = "[" + strings.Join(row, ",") + "]"
	}
	sol, err := LinearSolveExact("["+strings.Join(rows, ",")+"]", "["+strings.Join(rhs, ",")+"]")
	if err != nil {
		return nil, false
	}
	res := &SystemSolution{Variables: s.vars, Method: "linear", Consistent: sol.Consistent, Conditions: sol.Conditions}
	switch {
	case !sol.Consistent:
		res.Solutions = [][]string{}
	case len(sol.Basis) == 0:
		res.Solutions = [][]string{sol.Particular}
	default:
		res.Particular, res.Basis = sol.Particular, sol.Basis
		res.Constants = unusedConstantNames(len(sol.Basis), append(slices.Clone(equations), s.vars...)...)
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
