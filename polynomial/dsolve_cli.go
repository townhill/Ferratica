package polynomial

import (
	"fmt"
	"math/big"
	"math/cmplx"
	"regexp"
	"sort"
	"strings"

	"ferratica/ast"
)

// The explicit form of dsolve, for the scriptable command line (cmd/algebra_cli.go): the solution
// y(x) as one expression, with initial conditions applied.
//
// The solving is dsolveInternal's, unchanged. This file reads its report, solves an implicit
// solution for y, determines the arbitrary constants from the conditions, and then CHECKS the
// answer: the candidate is substituted into the equation as the user wrote it and the residual is
// evaluated at several points (256-bit arithmetic, AnswerEvaluator), and so is every condition. A
// candidate that fails, or that cannot be evaluated, is declined. The check is numerical, so it
// can only reject: it is a guard against returning a wrong expression, not a proof, and the
// derivation above it is what the answer rests on.

// DSolveSolution is an explicit solution of an ordinary differential equation.
type DSolveSolution struct {
	Type      string   // the family dsolve recognised
	Solutions []string // y as an expression in the variable, one per branch
	Constants []string // the arbitrary constants left in Solutions
}

// ODECondition is y^(Order)(Point) = Value.
type ODECondition struct {
	Order int
	Point string
	Value string
}

var dsolveConstantName = regexp.MustCompile(`^C[0-9]+$`)

// CheckODEString reports whether ode reads as an equation in dependent(variable); y' and y”
// are accepted for the derivatives, as in the REPL.
func CheckODEString(ode, dependent, variable string) error {
	_, _, err := dsolveResidual(ode, dependent, variable)
	return err
}

func dsolveResidual(ode, dependent, variable string) (ast.Expr, string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	depName, err := parseDependentFunctionName(dependent, variable)
	if err != nil {
		return nil, "", err
	}
	if strings.TrimSpace(ode) == "" {
		return nil, "", fmt.Errorf("empty equation")
	}
	residual, err := parseODEEquationToResidualAST(dsolvePreprocessPrimeNotation(ode, depName, variable), variable)
	return residual, depName, err
}

// ParseODEConditionString reads "y(0) = 1", "y'(0) = 0", "y”(a) = b".
func ParseODEConditionString(condition, dependent string) (ODECondition, error) {
	lhs, rhs, ok := splitTopLevelEquality(condition)
	bad := func() (ODECondition, error) {
		return ODECondition{}, fmt.Errorf("the condition %q is not of the form %s(0) = 1 or %s'(0) = 1", condition, dependent, dependent)
	}
	lhs = strings.TrimSpace(lhs)
	if !ok || !strings.HasPrefix(lhs, dependent) || !strings.HasSuffix(lhs, ")") {
		return bad()
	}
	rest := strings.TrimSpace(lhs[len(dependent):])
	order := 0
	for strings.HasPrefix(rest, "'") {
		order++
		rest = strings.TrimSpace(rest[1:])
	}
	if !strings.HasPrefix(rest, "(") {
		return bad()
	}
	point, value := strings.TrimSpace(rest[1:len(rest)-1]), strings.TrimSpace(rhs)
	for _, s := range []string{point, value} {
		if s == "" {
			return bad()
		}
		if _, err := parseStandaloneExpr(s); err != nil {
			return ODECondition{}, fmt.Errorf("cannot read %q in the condition %q: %v", s, condition, err)
		}
	}
	return ODECondition{Order: order, Point: point, Value: value}, nil
}

// dsolveReportFields reads the "{ key = value, ... }" report of dsolveInternal.
func dsolveReportFields(report string) map[string]string {
	fields := map[string]string{}
	body := strings.TrimSuffix(strings.TrimPrefix(strings.TrimSpace(report), "{"), "}")
	for _, line := range strings.Split(body, ",\n") {
		if key, value, ok := strings.Cut(strings.TrimSpace(line), " = "); ok {
			fields[key] = value
		}
	}
	return fields
}

// DSolveExplicitString solves ode for dependent(variable). Without conditions the result is the
// general solution, with its arbitrary constants named in Constants; with as many conditions as
// there are constants, it is the solution that satisfies them.
func DSolveExplicitString(ode, dependent, variable string, conditions []ODECondition) (*DSolveSolution, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	residual, depName, err := dsolveResidual(ode, dependent, variable)
	if err != nil {
		return nil, err
	}
	if depName == variable {
		return nil, fmt.Errorf("the function and its variable are both %s", variable)
	}
	if !dsolveMentionsDerivative(residual, depName, variable) {
		return nil, fmt.Errorf("no derivative of %s with respect to %s appears in the equation", depName, variable)
	}
	if symbols, _, err := ExprSymbolsString(ast.Format(residual)); err == nil {
		for _, s := range symbols {
			if dsolveConstantName.MatchString(s) {
				return nil, fmt.Errorf("the equation uses the name %s, which the solution needs for an arbitrary constant", s)
			}
		}
	}
	report, _, err := dsolveInternal(ode, dependent, variable, false)
	if err != nil {
		return nil, err
	}
	fields := dsolveReportFields(report)
	out := &DSolveSolution{Type: fields["type"]}

	general, err := dsolveExplicitBranches(fields, depName, variable)
	if err != nil {
		return nil, err
	}

	var lastErr error
	seen := map[string]bool{}
	for _, branch := range general {
		constants := dsolveConstantsOf(branch)
		candidates := []string{branch}
		if len(conditions) > 0 {
			if len(conditions) != len(constants) {
				lastErr = fmt.Errorf("the general solution has %d arbitrary constant(s) and %d condition(s) were given", len(constants), len(conditions))
				continue
			}
			if candidates, err = dsolveApplyConditions(branch, constants, conditions, variable); err != nil {
				lastErr = err
				continue
			}
		}
		for _, candidate := range candidates {
			for _, form := range dsolveDisplayForms(candidate, variable) {
				if err := dsolveCheckSolution(residual, depName, variable, form, conditions); err != nil {
					lastErr = err
					continue
				}
				if !seen[form] {
					seen[form] = true
					out.Solutions = append(out.Solutions, form)
					for _, c := range dsolveConstantsOf(form) {
						if !containsString(out.Constants, c) {
							out.Constants = append(out.Constants, c)
						}
					}
				}
				break
			}
		}
	}
	if len(out.Solutions) == 0 {
		if lastErr == nil {
			lastErr = fmt.Errorf("no explicit solution found")
		}
		return nil, lastErr
	}
	sort.Strings(out.Constants)
	return out, nil
}

func dsolveConstantsOf(expr string) []string {
	symbols, _, err := ExprSymbolsString(expr)
	if err != nil {
		return nil
	}
	var out []string
	for _, s := range symbols {
		if dsolveConstantName.MatchString(s) {
			out = append(out, s)
		}
	}
	return out
}

func dsolveMentionsDerivative(e ast.Expr, depName, variable string) bool {
	if base, order, ok := matchDiffCall(e, variable); ok && order >= 1 && isDependentAtom(base, depName, variable) {
		return true
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return dsolveMentionsDerivative(n.Expr, depName, variable)
	case *ast.BinaryExpr:
		return dsolveMentionsDerivative(n.Left, depName, variable) || dsolveMentionsDerivative(n.Right, depName, variable)
	case *ast.CallExpr:
		for _, a := range n.Args {
			if dsolveMentionsDerivative(a, depName, variable) {
				return true
			}
		}
	}
	return false
}

// dsolveExplicitBranches turns the report into expressions for y: the general solution when the
// solver printed one, otherwise its implicit solution solved for y.
func dsolveExplicitBranches(fields map[string]string, depName, variable string) ([]string, error) {
	evaluable := func(s string) bool {
		return !strings.Contains(s, "int(") && !strings.Contains(s, "y_p") && !strings.Contains(s, "unsupported") &&
			!strings.Contains(s, dsolveAuxVar) && !strings.Contains(s, dsolveConvVar)
	}
	if general, ok := fields["general_solution"]; ok {
		_, rhs, found := strings.Cut(general, " = ")
		if !found || !evaluable(rhs) {
			return nil, fmt.Errorf("the %s equation has no closed-form solution here: %s", fields["type"], oneLineText(general))
		}
		if _, err := parseStandaloneExpr(rhs); err != nil {
			return nil, fmt.Errorf("cannot read the solution %q: %v", rhs, err)
		}
		return []string{rhs}, nil
	}
	if implicit, ok := fields["implicit_solution"]; ok && evaluable(implicit) && !strings.Contains(implicit, " with ") {
		if branches, ok := dsolveInvertImplicit(implicit, depName); ok {
			return branches, nil
		}
		solved, err := SolveEquationString(implicit, depName)
		if err != nil {
			return nil, fmt.Errorf("the implicit solution %s could not be solved for %s: %v", implicit, depName, err)
		}
		if len(solved.Parameters) > 0 || len(solved.Solutions) == 0 {
			return nil, fmt.Errorf("the implicit solution %s has no single explicit form for %s", implicit, depName)
		}
		for _, s := range solved.Solutions {
			if parsed, err := parseStandaloneExpr(s); err != nil || containsVariable(parsed, depName) {
				return nil, fmt.Errorf("the implicit solution %s could not be solved for %s", implicit, depName)
			}
		}
		return solved.Solutions, nil
	}
	reason := fields["reason"]
	if reason == "" {
		reason = "the solver has no closed form for this family"
	}
	kind := fields["type"]
	if kind == "" || kind == "unsupported" {
		return nil, fmt.Errorf("%s", reason)
	}
	return nil, fmt.Errorf("%s: %s", kind, reason)
}

func oneLineText(s string) string { return strings.Join(strings.Fields(s), " ") }

var dsolveFunctionName = regexp.MustCompile(`[A-Za-z_][A-Za-z0-9_]*\(`)

// dsolveDisplayForms lists the ways to print a solution, best first: the solver's own text, the
// simplifier's and the trigonometric simplifier's, the shorter the better. A form that brings in
// tan, cot, sec or csc where the solver's text has none comes last: the simplifier rewrites
// cos(t) and sin(t) in tan(t/2), which is equal as a function but has poles the solution does
// not. The caller prints the first form that passes the check.
func dsolveDisplayForms(solution, variable string) []string {
	functions := func(s string) map[string]bool {
		set := map[string]bool{}
		for _, name := range dsolveFunctionName.FindAllString(s, -1) {
			set[name] = true
		}
		return set
	}
	have := functions(solution)
	halfAngle := map[string]bool{"tan(": true, "cot(": true, "sec(": true, "csc(": true}
	score := func(s string) int {
		n := len(s)
		for name := range functions(s) {
			if halfAngle[name] && !have[name] {
				n += 1 << 20
			}
		}
		return n
	}
	forms := []string{solution}
	add := func(s string, err error) {
		if err == nil && strings.TrimSpace(s) != "" && !containsString(forms, s) {
			forms = append(forms, s)
		}
	}
	add(SimplifyAutoString(solution))
	add(TrigSimplifyString(solution, variable))
	sort.SliceStable(forms, func(i, j int) bool { return score(forms[i]) < score(forms[j]) })
	return forms
}

// dsolveInverseFunctions maps f to g with f(g(r)) = r for every r: u = g(r) is then a solution
// of f(u) = r.
var dsolveInverseFunctions = map[string]string{
	"log": "exp", "exp": "log",
	"arctan": "tan", "tan": "arctan",
	"arcsin": "sin", "sin": "arcsin",
	"arccos": "cos", "cos": "arccos",
	"arctanh": "tanh", "tanh": "arctanh",
	"arcsinh": "sinh", "sinh": "arcsinh",
	"arccosh": "cosh", "cosh": "arccosh",
}

// dsolveInvertImplicit solves L(y) = R for y when y is on one side only and is reached through
// operations that can be undone one at a time, down to y itself or to an expression linear (or
// linear-fractional) in y. Each step replaces f(u) = r by u = g(r) with f(g(r)) = r identically,
// so every branch returned satisfies the implicit relation wherever it is defined. (u^k = r has
// k such branches; the principal one is returned, and its negative for an even k.)
func dsolveInvertImplicit(implicit, depName string) ([]string, bool) {
	lhsText, rhsText, ok := splitTopLevelEquality(implicit)
	if !ok {
		return nil, false
	}
	lhs, err1 := parseStandaloneExpr(lhsText)
	rhs, err2 := parseStandaloneExpr(rhsText)
	if err1 != nil || err2 != nil {
		return nil, false
	}
	if containsVariable(rhs, depName) {
		if containsVariable(lhs, depName) {
			return nil, false
		}
		lhs, rhs = rhs, lhs
	}
	num := func(v int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(v, 1)) }
	bin := func(op ast.BinaryOp, l, r ast.Expr) ast.Expr { return &ast.BinaryExpr{Op: op, Left: l, Right: r} }
	neg := func(e ast.Expr) ast.Expr { return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: e} }

	rights := []ast.Expr{rhs}
	mapRights := func(f func(ast.Expr) ast.Expr) {
		for i, r := range rights {
			rights[i] = f(r)
		}
	}
	finish := func() ([]string, bool) {
		out := make([]string, len(rights))
		for i, r := range rights {
			out[i] = ast.Format(rewriteNeutralElements(r))
		}
		return out, true
	}
	for {
		switch n := lhs.(type) {
		case *ast.Symbol:
			return finish()
		case *ast.UnaryExpr:
			if n.Op == ast.UnaryMinus {
				mapRights(neg)
			}
			lhs = n.Expr
		case *ast.BinaryExpr:
			inLeft := containsVariable(n.Left, depName)
			if inLeft && containsVariable(n.Right, depName) {
				// y on both sides of the operator: p*y + q = r, or a quotient of two such,
				// (p1*y + q1)/(p2*y + q2) = r, which is linear in y as well.
				if p, q, ok := affineInSymbol(n, depName); ok {
					mapRights(func(r ast.Expr) ast.Expr { return bin(ast.BinaryDiv, bin(ast.BinarySub, r, q), p) })
					return finish()
				}
				if n.Op != ast.BinaryDiv {
					return nil, false
				}
				p1, q1, ok1 := affineInSymbol(n.Left, depName)
				p2, q2, ok2 := affineInSymbol(n.Right, depName)
				if !ok1 || !ok2 {
					return nil, false
				}
				mapRights(func(r ast.Expr) ast.Expr {
					return bin(ast.BinaryDiv,
						bin(ast.BinarySub, bin(ast.BinaryMul, r, q2), q1),
						bin(ast.BinarySub, p1, bin(ast.BinaryMul, r, p2)))
				})
				return finish()
			}
			other := n.Right
			if !inLeft {
				other = n.Left
			}
			switch n.Op {
			case ast.BinaryAdd:
				mapRights(func(r ast.Expr) ast.Expr { return bin(ast.BinarySub, r, other) })
			case ast.BinarySub:
				if inLeft { // u - c = r
					mapRights(func(r ast.Expr) ast.Expr { return bin(ast.BinaryAdd, r, other) })
				} else { // c - u = r
					mapRights(func(r ast.Expr) ast.Expr { return bin(ast.BinarySub, other, r) })
				}
			case ast.BinaryMul:
				mapRights(func(r ast.Expr) ast.Expr { return bin(ast.BinaryDiv, r, other) })
			case ast.BinaryDiv:
				if inLeft { // u / c = r
					mapRights(func(r ast.Expr) ast.Expr { return bin(ast.BinaryMul, r, other) })
				} else { // c / u = r
					mapRights(func(r ast.Expr) ast.Expr { return bin(ast.BinaryDiv, other, r) })
				}
			case ast.BinaryPow:
				if !inLeft {
					return nil, false // c^u: left to the general solver
				}
				k, ok := dsolveIntegerLiteral(other)
				if !ok || k == 0 {
					return nil, false
				}
				// u^k = r: u = r^(1/k), and -r^(1/k) as well when k is even.
				root := func(r ast.Expr) ast.Expr {
					switch k {
					case 1:
						return r
					case -1:
						return bin(ast.BinaryDiv, num(1), r)
					}
					return bin(ast.BinaryPow, r, ast.NewNumberLiteral(big.NewRat(1, k)))
				}
				mapRights(root)
				if k%2 == 0 {
					for _, r := range append([]ast.Expr(nil), rights...) {
						rights = append(rights, neg(r))
					}
				}
			default:
				return nil, false
			}
			if inLeft {
				lhs = n.Left
			} else {
				lhs = n.Right
			}
		case *ast.CallExpr:
			if n.Callee == nil || len(n.Args) != 1 {
				return nil, false
			}
			name := n.Callee.Name
			if name == "sqrt" {
				// sqrt(u) = r: u = r^2 where r is a value of sqrt; the check decides.
				mapRights(func(r ast.Expr) ast.Expr { return bin(ast.BinaryPow, r, num(2)) })
			} else if inverse, ok := dsolveInverseFunctions[name]; ok {
				mapRights(func(r ast.Expr) ast.Expr {
					return &ast.CallExpr{Callee: &ast.Symbol{Name: inverse}, Args: []ast.Expr{r}}
				})
			} else {
				return nil, false
			}
			lhs = n.Args[0]
		default:
			return nil, false
		}
	}
}

func dsolveIntegerLiteral(e ast.Expr) (int64, bool) {
	sign := int64(1)
	if u, ok := e.(*ast.UnaryExpr); ok && u.Op == ast.UnaryMinus {
		e, sign = u.Expr, -1
	}
	lit, ok := e.(*ast.NumberLiteral)
	if !ok || !lit.Value.IsInt() || !lit.Value.Num().IsInt64() {
		return 0, false
	}
	return sign * lit.Value.Num().Int64(), true
}

// dsolveApplyConditions determines the constants of general from the conditions and returns the
// resulting solutions (several when one constant has several admissible values).
func dsolveApplyConditions(general string, constants []string, conditions []ODECondition, variable string) ([]string, error) {
	// e_i(C) = y^(k_i)(x_i) - v_i
	equations := make([]string, len(conditions))
	for i, c := range conditions {
		d := general
		for k := 0; k < c.Order; k++ {
			var err error
			if d, err = DiffExprString(d, variable); err != nil {
				return nil, err
			}
		}
		at, err := SubsExprString(d, map[string]string{variable: "(" + c.Point + ")"})
		if err != nil {
			return nil, err
		}
		equations[i] = "(" + at + ") - (" + c.Value + ")"
	}

	var values [][]string // one assignment of the constants per entry
	if len(constants) == 1 {
		solved, err := SolveEquationString(equations[0]+" = 0", constants[0])
		if err != nil {
			return nil, fmt.Errorf("the condition could not be solved for %s: %v", constants[0], err)
		}
		if len(solved.Solutions) == 0 {
			return nil, fmt.Errorf("the condition does not determine %s", constants[0])
		}
		// A periodic condition (tan(C1) = 0) has a family of solutions, indexed by an integer
		// parameter; they give the same or equally valid solutions, and the one at 0 is taken.
		zero := map[string]string{}
		for _, p := range solved.Parameters {
			zero[p] = "0"
		}
		for _, s := range solved.Solutions {
			if len(zero) > 0 {
				if s, err = SubsExprString(s, zero); err != nil {
					return nil, err
				}
			}
			values = append(values, []string{s})
		}
	} else {
		// Several constants enter linearly (the solution of a linear equation): e(C) = A*C + e(0),
		// solved by Cramer's rule. A solution that is not affine in its constants fails the check
		// of the conditions afterwards.
		n := len(constants)
		at := func(eq string, one int) (string, error) {
			bind := map[string]string{}
			for j, c := range constants {
				bind[c] = "0"
				if j == one {
					bind[c] = "1"
				}
			}
			return SubsExprString(eq, bind)
		}
		a := make([][]string, n)
		rhs := make([]string, n)
		for i, eq := range equations {
			e0, err := at(eq, -1)
			if err != nil {
				return nil, err
			}
			rhs[i] = "(0 - (" + e0 + "))"
			a[i] = make([]string, n)
			for j := range constants {
				ej, err := at(eq, j)
				if err != nil {
					return nil, err
				}
				a[i][j] = "((" + ej + ") - (" + e0 + "))"
			}
		}
		det, err := SimplifyAutoString(dsolveDetString(a))
		if err != nil {
			return nil, err
		}
		if symbolicIsZero(det) {
			return nil, fmt.Errorf("the conditions do not determine the constants")
		}
		assignment := make([]string, n)
		for j := range constants {
			replaced := make([][]string, n)
			for i := range a {
				replaced[i] = append([]string(nil), a[i]...)
				replaced[i][j] = rhs[i]
			}
			if assignment[j], err = SimplifyAutoString("(" + dsolveDetString(replaced) + ")/(" + det + ")"); err != nil {
				return nil, err
			}
		}
		values = append(values, assignment)
	}

	var out []string
	for _, assignment := range values {
		bind := map[string]string{}
		for j, c := range constants {
			value := assignment[j]
			if simple, err := SimplifyAutoString(value); err == nil {
				value = simple
			}
			bind[c] = "(" + value + ")"
		}
		particular, err := SubsExprString(general, bind)
		if err != nil {
			return nil, err
		}
		out = append(out, particular)
	}
	return out, nil
}

// dsolveDetString is the determinant of a square matrix of expressions, by expansion along the
// first row (the matrices here have the order of the equation).
func dsolveDetString(m [][]string) string {
	if len(m) == 1 {
		return m[0][0]
	}
	terms := make([]string, 0, len(m))
	for j := range m {
		minor := make([][]string, 0, len(m)-1)
		for _, row := range m[1:] {
			r := make([]string, 0, len(m)-1)
			r = append(r, row[:j]...)
			r = append(r, row[j+1:]...)
			minor = append(minor, r)
		}
		term := m[0][j] + "*(" + dsolveDetString(minor) + ")"
		if j%2 == 1 {
			term = "(0 - " + term + ")"
		}
		terms = append(terms, term)
	}
	return strings.Join(terms, " + ")
}

// dsolveSubstituteSolution replaces y and its derivatives in the equation's residual by the
// derivatives of a candidate; derivs[k] is its k-th derivative, extended as needed.
func dsolveSubstituteSolution(e ast.Expr, depName, variable string, derivs *[]ast.Expr) (ast.Expr, error) {
	if base, order, ok := matchDiffCall(e, variable); ok && isDependentAtom(base, depName, variable) {
		if order < 0 || order > 16 {
			return nil, fmt.Errorf("derivative of order %d", order)
		}
		for len(*derivs) <= order {
			next, err := differentiateStandaloneRealAST((*derivs)[len(*derivs)-1], variable)
			if err != nil {
				return nil, err
			}
			*derivs = append(*derivs, next)
		}
		return (*derivs)[order], nil
	}
	if isDependentAtom(e, depName, variable) {
		return (*derivs)[0], nil
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		inner, err := dsolveSubstituteSolution(n.Expr, depName, variable, derivs)
		if err != nil {
			return nil, err
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, nil
	case *ast.BinaryExpr:
		left, err := dsolveSubstituteSolution(n.Left, depName, variable, derivs)
		if err != nil {
			return nil, err
		}
		right, err := dsolveSubstituteSolution(n.Right, depName, variable, derivs)
		if err != nil {
			return nil, err
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, nil
	case *ast.CallExpr:
		if n.Callee != nil && n.Callee.Name == depName {
			return nil, fmt.Errorf("%s is evaluated at something other than %s", depName, variable)
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			var err error
			if args[i], err = dsolveSubstituteSolution(a, depName, variable, derivs); err != nil {
				return nil, err
			}
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}, nil
	}
	return e, nil
}

// dsolveCheckSolution evaluates the equation's residual for the candidate at sample points, and
// each condition at its point. Every symbol other than the variable gets a fixed generic value.
func dsolveCheckSolution(residual ast.Expr, depName, variable, solution string, conditions []ODECondition) error {
	parsed, err := parseStandaloneExpr(solution)
	if err != nil {
		return fmt.Errorf("cannot read the candidate solution: %v", err)
	}
	if containsVariable(parsed, depName) {
		return fmt.Errorf("the candidate solution still contains %s", depName)
	}
	derivs := []ast.Expr{parsed}
	substituted, err := dsolveSubstituteSolution(residual, depName, variable, &derivs)
	if err != nil {
		return fmt.Errorf("the solution could not be checked: %v", err)
	}
	residualText := ast.Format(substituted)
	derivTexts := make([]string, len(derivs))
	for k, d := range derivs {
		derivTexts[k] = ast.Format(d)
	}

	// Generic values, away from the integers and from one another.
	generic := []complex128{0.7310585786, -1.2174311562, 1.6180339887, 0.4142135624, -0.5772156649, 2.2360679775, 1.2020569032, -0.9159655942}
	bindings := func(texts ...string) map[string]complex128 {
		names := map[string]bool{}
		for _, text := range texts {
			if symbols, _, err := ExprSymbolsString(text); err == nil {
				for _, s := range symbols {
					names[s] = true
				}
			}
		}
		delete(names, variable)
		sorted := make([]string, 0, len(names))
		for s := range names {
			sorted = append(sorted, s)
		}
		sort.Strings(sorted)
		point := map[string]complex128{}
		for i, s := range sorted {
			point[s] = generic[i%len(generic)] * complex(float64(1+i/len(generic)), 0)
		}
		return point
	}
	value := func(text string, point map[string]complex128) (complex128, bool) {
		ev, err := NewAnswerEvaluator(text, variable)
		if err != nil {
			return 0, false
		}
		v := ev.Eval(point)
		if v.Err != "" || v.Re == nil || v.Im == nil {
			return 0, false
		}
		re, _ := v.Re.Float64()
		im, _ := v.Im.Float64()
		return complex(re, im), true
	}
	const tolerance = 1e-9

	point := bindings(append([]string{residualText}, derivTexts...)...)
	checked := 0
	for _, x := range []complex128{0.3719, 1.1327, 2.4113, -0.8341, 3.7729, complex(0.6113, 0.4507)} {
		point[variable] = x
		r, ok := value(residualText, point)
		if !ok {
			continue
		}
		scale, all := 1.0, true
		for _, text := range derivTexts {
			d, ok := value(text, point)
			if !ok {
				all = false
				break
			}
			scale += cmplx.Abs(d)
		}
		if !all {
			continue
		}
		if cmplx.Abs(r) > tolerance*scale {
			return fmt.Errorf("internal check failed: the candidate solution %s does not satisfy the equation at %s = %v", solution, variable, x)
		}
		checked++
	}
	if checked < 2 {
		return fmt.Errorf("the candidate solution %s could not be checked numerically", solution)
	}

	for _, c := range conditions {
		d := solution
		for k := 0; k < c.Order; k++ {
			if d, err = DiffExprString(d, variable); err != nil {
				return err
			}
		}
		at, err := SubsExprString(d, map[string]string{variable: "(" + c.Point + ")"})
		if err != nil {
			return err
		}
		difference := "(" + at + ") - (" + c.Value + ")"
		condPoint := bindings(difference)
		got, ok := value(difference, condPoint)
		want, okWant := value(c.Value, condPoint)
		if !ok || !okWant || cmplx.Abs(got) > tolerance*(1+cmplx.Abs(want)) {
			return fmt.Errorf("no solution of this form satisfies %s%s(%s) = %s", depName, strings.Repeat("'", c.Order), c.Point, c.Value)
		}
	}
	return nil
}
