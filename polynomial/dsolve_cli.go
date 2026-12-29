package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"math/cmplx"
	"regexp"
	"slices"
	"sort"
	"strconv"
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
	Order     int      // the order of the equation, 0 when the solver did not report one
	Solutions []string // y as an expression in the variable, one per branch
	Constants []string // the arbitrary constants left in Solutions
	// Singular lists solutions that belong to the family for no value of the constants (y = 0
	// of a Bernoulli equation). With conditions, one that satisfies them is in Solutions instead.
	Singular []string
	// ValidWhere lists what the solution needs, such as "t != 0" when the equation was divided
	// by t to solve it.
	ValidWhere []string
	// Implicit is an equation in y and the variable that the solutions satisfy, given when it
	// could not be solved for y; Solutions is then empty.
	Implicit string
}

// ODECondition is y^(Order)(Point) = Value.
type ODECondition struct {
	Order int
	Point string
	Value string
}

var dsolveConstantName = regexp.MustCompile(`^C[0-9]+$`)

// CheckODEString reports whether ode reads as an equation in dependent(variable); y' and y”
// are accepted for the derivatives, as in the REPL, with or without the argument: y'(t). An equation
// with the function at another argument, y(t - 1), does read; the solver declines it.
func CheckODEString(ode, dependent, variable string) error {
	_, _, err := dsolveResidual(ode, dependent, variable)
	var elsewhere dsolveElsewhereError
	if errors.As(err, &elsewhere) {
		return nil
	}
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
	residual, err := dsolveReadEquation(ode, []string{depName}, variable)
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
//
// A linear equation takes any number of conditions (dsolveApplyLinearConditions): fewer than
// the order leave some constants in the answer, redundant ones are accepted when consistent, and
// inconsistent ones are an error.
//
// The assumptions in force about the function and its variable are set aside. The others give values
// to symbols and decide whether characteristic roots are real; what follows from them is left out of
// ValidWhere.
func DSolveExplicitString(ode, dependent, variable string, conditions []ODECondition) (*DSolveSolution, error) {
	if !anyAssumptionInForce() {
		return dsolveExplicitString(ode, dependent, variable, conditions)
	}
	var out *DSolveSolution
	var err error
	withoutAssumptions([]string{strings.TrimSpace(dependent), strings.TrimSpace(variable)}, func() {
		given := make([]ODECondition, len(conditions))
		for i, c := range conditions {
			given[i] = ODECondition{c.Order, assumedValuesInText(c.Point), assumedValuesInText(c.Value)}
		}
		if out, err = dsolveExplicitString(assumedValuesInText(ode), dependent, variable, given); err != nil {
			return
		}
		if out.ValidWhere, err = OpenConditions(out.ValidWhere); err != nil {
			out = nil
		}
	})
	return out, err
}

func dsolveExplicitString(ode, dependent, variable string, conditions []ODECondition) (*DSolveSolution, error) {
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
	if holdsImpulse(residual, variable) {
		return dsolveWithImpulses(residual, depName, variable, conditions)
	}
	if holdsCases(residual) {
		return dsolveByCases(residual, depName, variable, conditions)
	}
	out, err := dsolveExplicitWhole(ode, dependent, variable, residual, depName, conditions)
	if err != nil {
		var first *DSolveFirstIntegral
		if errors.As(err, &first) {
			return nil, err
		}
		if withIntegrals, linear, unknownErr := dsolveUnknownFunctions(residual, depName, variable, conditions); linear {
			return withIntegrals, unknownErr
		}
		if _, steps := stepsAsCases(residual, "abs", "sign", "max", "min", "heaviside"); steps {
			if byCases, casesErr := dsolveByCases(residual, depName, variable, conditions); casesErr == nil {
				return byCases, nil
			}
		}
	}
	return out, err
}

func dsolveExplicitWhole(ode, dependent, variable string, residual ast.Expr, depName string, conditions []ODECondition) (*DSolveSolution, error) {
	report, _, err := dsolveInternal(ode, dependent, variable, false)
	if err != nil {
		return nil, err
	}
	fields := dsolveReportFields(report)
	out, err := dsolveExplicitFromFields(residual, depName, variable, fields, conditions)
	if err != nil && (fields["type"] == "unsupported" || fields["type"] == "first_order_nonlinear_unclassified") {
		found, errNonlinear := dsolveNonlinear(residual, depName, variable, conditions)
		if errNonlinear == nil {
			return found, nil
		}
		if !errors.Is(errNonlinear, errNotNonlinear) {
			return nil, errNonlinear
		}
	}
	return out, err
}

// dsolveLinearFamily reports a class whose solutions are affine in their constants.
func dsolveLinearFamily(class string) bool {
	return class == "constant_coefficient_linear" || class == "first_order_linear" ||
		class == "euler_cauchy_linear" || class == "bessel_linear" || class == "polynomial_solution_linear" || class == "reduction_of_order" ||
		class == "liouvillian_linear" || class == "confluent_hypergeometric"
}

// dsolveExplicitFromFields turns the fields of a solver report into explicit solutions: it reads
// the general solution, applies the conditions, and prints the first form of each branch that
// passes the check against the residual.
func dsolveExplicitFromFields(residual ast.Expr, depName, variable string, fields map[string]string, conditions []ODECondition) (*DSolveSolution, error) {
	out := &DSolveSolution{Type: fields["type"]}
	if order, ok := dsolveParseRat(fields["order"]); ok && order.IsInt() && order.Num().IsInt64() {
		out.Order = int(order.Num().Int64())
	}
	if where, ok := fields["valid_where"]; ok {
		out.ValidWhere = strings.Split(where, " and ")
	}
	// The solutions of these families are affine in their constants.
	linearFamily := dsolveLinearFamily(out.Type)

	general, branchErr := dsolveExplicitBranches(fields, depName, variable)
	if branchErr != nil && fields["implicit_solution"] == "" {
		return nil, branchErr
	}
	var lost []string // the constant solutions that separating the variables divides away
	inverted := false // the constant comes from undoing the solution step by step, not from solve
	if g, h, ok := dsolveSeparatedFactors(fields); ok {
		lost = dsolveConstantSolutions(h, depName)
		if dsolveFactorsWereHidden(g, h, depName, variable) {
			inverted = true
			for i := range general {
				general[i] = dsolveRenamedConstant(general[i], variable)
			}
		}
		inverted = inverted || dsolveIsGudermannian(general)
	}

	lastErr := branchErr
	var err error
	seen := map[string]bool{}
	for _, branch := range general {
		constants := dsolveConstantsOf(branch)
		candidates := []string{branch}
		if err := dsolveCheckIndependent(branch, variable, out.Order); err != nil {
			lastErr = err
			continue
		}
		byWronskian := false
		if len(conditions) > 0 {
			err = nil
			for _, c := range conditions {
				if err = dsolveConditionPointDefined(residual, depName, variable, branch, c); err != nil {
					break
				}
				if p, ok := dsolveParseRat(c.Point); ok && out.Type == "bessel_linear" && p.Sign() <= 0 {
					err = fmt.Errorf("the solution holds for %s > 0, so a condition at %s = %s cannot be applied", variable, variable, c.Point)
					break
				}
			}
			fromWronskian := ""
			if err == nil && fields["wronskian"] != "" && (out.Type == "bessel_linear" || out.Type == "polynomial_solution_linear") {
				fromWronskian, byWronskian = dsolveBesselInitialValues(branch, fields["wronskian"], variable, conditions)
			}
			switch {
			case err != nil:
			case byWronskian:
				candidates = []string{fromWronskian}
			case (linearFamily || out.Type == "gauss_hypergeometric") && (len(constants) != 1 || len(conditions) != 1):
				candidates, err = dsolveApplyLinearConditions(branch, constants, conditions, depName, variable)
			case len(conditions) != len(constants):
				err = fmt.Errorf("the general solution has %d arbitrary constant(s) and %d condition(s) were given", len(constants), len(conditions))
			default:
				candidates, err = dsolveApplyConditions(branch, constants, conditions, variable, inverted)
				if err != nil && len(constants) == 1 && conditions[0].Order == 0 && dsolveHasSymbols(conditions[0]) {
					var text string
					var needs []string
					if text, needs, err = dsolveSymbolicCondition(residual, branch, constants[0], conditions[0], depName, variable); err == nil {
						if !seen[text] {
							seen[text] = true
							out.Solutions = append(out.Solutions, text)
							out.ValidWhere = append(out.ValidWhere, needs...)
						}
						continue
					}
				}
			}
			if err != nil {
				lastErr = err
				continue
			}
		}
		for _, candidate := range candidates {
			// The forms are produced in batches, and a later batch is computed only when no form
			// of an earlier one passed: simplifying a solution of order six takes seconds.
			batches := []func() []string{func() []string { return dsolveDisplayForms(candidate, variable) }}
			if ((out.Type == "euler_cauchy_linear" || out.Type == "liouvillian_linear") && len(conditions) == 0) ||
				out.Type == "bessel_linear" || out.Type == "confluent_hypergeometric" ||
				(out.Type == "polynomial_solution_linear" && (len(conditions) == 0 || byWronskian)) {
				// The sum as the solver built it, one term per basis function.
				written := candidate
				batches = append([]func() []string{func() []string { return []string{written} }}, batches...)
			} else if linearFamily {
				batches = dsolveLinearDisplayForms(candidate, variable, fields["particular_method"], out.Order, len(conditions) > 0, out.Type == "constant_coefficient_linear")
			}
			var forms []string
			tried := map[string]bool{}
			for len(forms) > 0 || len(batches) > 0 {
				if len(forms) == 0 {
					forms, batches = batches[0](), batches[1:]
					continue
				}
				form := forms[0]
				forms = forms[1:]
				if tried[form] {
					continue
				}
				tried[form] = true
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
	if implicit := fields["implicit_solution"]; implicit != "" && len(out.Solutions) == 0 {
		if out.Implicit, err = dsolveImplicitSolution(residual, depName, variable, implicit, conditions); err != nil && branchErr != nil {
			lastErr = fmt.Errorf("%v; %w", branchErr, err)
		}
	}
	if _, rhs, found := strings.Cut(fields["singular_solution"], " = "); found {
		lost = append(lost, rhs)
	}
	for _, singular := range lost {
		// The same check as for the family, conditions included.
		if dsolveCheckSolution(residual, depName, variable, singular, conditions) != nil || seen[singular] {
			continue
		}
		if len(conditions) > 0 {
			// 2*arctan(0*exp(-cos(t))) is the constant solution 0, not a second one.
			out.Solutions = append(slices.DeleteFunc(out.Solutions, func(s string) bool {
				return dsolveExprIsZero("("+s+")-("+singular+")", variable)
			}), singular)
		} else if len(out.Solutions) > 0 || out.Implicit != "" {
			out.Singular = append(out.Singular, singular)
		}
	}
	if len(out.Solutions) > 0 {
		out.Implicit = ""
	}
	if out.Implicit != "" && countSymbolText(out.Implicit, dsolveConst) > 0 {
		out.Constants = []string{dsolveConst}
	}
	if len(out.Solutions) == 0 && out.Implicit == "" {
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

// dsolveEvaluable reports a solution of the report without parts that were not computed.
func dsolveEvaluable(s string) bool {
	return !strings.Contains(s, "int(") && !strings.Contains(s, "y_p") && !strings.Contains(s, "unsupported") &&
		!strings.Contains(s, dsolveAuxVar) && !strings.Contains(s, dsolveConvVar)
}

// dsolveExplicitBranches turns the report into expressions for y: the general solution when the
// solver printed one, otherwise its implicit solution solved for y.
func dsolveExplicitBranches(fields map[string]string, depName, variable string) ([]string, error) {
	if general, ok := fields["general_solution"]; ok {
		_, rhs, found := strings.Cut(general, " = ")
		if !found || !dsolveEvaluable(rhs) {
			return nil, fmt.Errorf("the %s equation has no closed-form solution here: %s", fields["type"], oneLineText(general))
		}
		if _, err := parseStandaloneExpr(rhs); err != nil {
			return nil, fmt.Errorf("cannot read the solution %q: %v", rhs, err)
		}
		return []string{rhs}, nil
	}
	if implicit, ok := fields["implicit_solution"]; ok && dsolveEvaluable(implicit) && !strings.Contains(implicit, " with ") {
		if branches, ok := dsolveInvertImplicit(implicit, depName); ok {
			return branches, nil
		}
		solved, err := solveEquationRoots(implicit, depName)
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
// not. So does the form that stands in for such a one (simplifyAuto): the text of an answer does not
// depend on whether the simplifier's half angles were written out. The caller prints the first form
// that passes the check.
func dsolveDisplayForms(solution, variable string, extra ...string) []string {
	functions := func(s string) map[string]bool {
		set := map[string]bool{}
		for _, name := range dsolveFunctionName.FindAllString(s, -1) {
			set[name] = true
		}
		return set
	}
	have := functions(solution)
	halfAngle := map[string]bool{"tan(": true, "cot(": true, "sec(": true, "csc(": true}
	standIn := ""
	score := func(s string) int {
		n := len(s)
		if s == standIn {
			n += 1 << 20
		}
		// Two signs in a row, as in 32*exp(t)+-32, read badly; a form without them is preferred.
		compact := strings.ReplaceAll(s, " ", "")
		for _, glitch := range []string{"+-", "--", "*-"} {
			if strings.Contains(compact, glitch) {
				n += 1 << 19
				break
			}
		}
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
	simple, replaced, err := simplifyAuto(solution, nil)
	add(simple, err)
	if replaced && !containsString(forms[:1], simple) {
		standIn = simple
	}
	add(TrigSimplifyString(solution, variable))
	for _, form := range extra {
		add(form, nil)
	}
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
			if u, ok := gudermannianArgument(n.Args[0]); ok && name == "log" {
				mapRights(func(r ast.Expr) ast.Expr {
					return bin(ast.BinaryMul, num(2), ast.NewCall("arctan", ast.NewCall("tanh", bin(ast.BinaryDiv, r, num(2)))))
				})
				lhs = u
				continue
			}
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
// resulting solutions (several when one constant has several admissible values). With inverted, a single
// constant is found by undoing the operations around it (dsolveInvertImplicit) when that is possible.
func dsolveApplyConditions(general string, constants []string, conditions []ODECondition, variable string, inverted bool) ([]string, error) {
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
	if inverted && len(constants) == 1 {
		for _, value := range dsolveInvertedConstant(equations[0], constants[0]) {
			values = append(values, []string{value})
		}
	}
	if len(values) > 0 {
	} else if len(constants) == 1 {
		solved, err := solveEquationRoots(equations[0]+" = 0", constants[0])
		if err != nil {
			return nil, fmt.Errorf("the condition could not be solved for %s: %v", constants[0], err)
		}
		if len(solved.Solutions) == 0 {
			return nil, fmt.Errorf("the condition does not determine %s", constants[0])
		}
		// A periodic condition (tan(C1) = 0) has a family of solutions, indexed by an integer
		// parameter; they give the same or equally valid solutions, and the first real one is taken.
		for j, s := range solved.Solutions {
			first := map[string]string{}
			for _, p := range solved.Parameters {
				first[p] = strconv.FormatInt(solved.members[j], 10)
			}
			if len(first) > 0 {
				if s, err = SubsExprString(s, first); err != nil {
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
		if order < 0 || order > dsolveMaxLinOrder {
			return nil, fmt.Errorf("derivative of order %d", order)
		}
		for len(*derivs) <= order {
			// The general power rule is safe here: the check is numerical, and x^(1-c) has a derivative.
			next, err := standaloneRealDiff{generalPower: true}.diff((*derivs)[len(*derivs)-1], variable)
			if err != nil {
				return nil, err
			}
			// From the third derivative on, like terms are collected after each step. Without
			// that the product rule triples the expression at every order.
			if len(*derivs) >= 3 {
				next = dsolveCollectTerms(next, variable)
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

// dsolveSamplePoints are the values of the variable at which solutions are checked.
var dsolveSamplePoints = []complex128{0.3719, 1.1327, 2.4113, -0.8341, 3.7729, complex(0.6113, 0.4507)}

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

	bindings := func(texts ...string) map[string]complex128 { return dsolveGenericBindings(variable, texts...) }
	value := func(text string, point map[string]complex128) (complex128, bool) {
		return dsolveNumericValue(text, variable, point)
	}
	const tolerance = 1e-9
	// The functions that the digits evaluator knows better are evaluated by it, one derivative at a time, and the
	// equation is evaluated in their values. (Never the residual itself: it is 0, which has no digits.)
	valueOf := value
	var slots []string
	if dsolveWantsDigits(solution) {
		valueOf = func(text string, point map[string]complex128) (complex128, bool) {
			if v, ok := digitsComplexValue(text, variable, point, dsolveCheckDigits); ok {
				re, _ := v.re.Float64()
				im, _ := v.im.Float64()
				return complex(re, im), true
			}
			return value(text, point)
		}
		used := residualText + " " + variable
		symbols := make([]ast.Expr, len(derivs))
		for k := range symbols {
			name := dsolveFreshSymbol(used, fmt.Sprintf("yd%d", k))
			used += " " + name
			slots = append(slots, name)
			symbols[k] = &ast.Symbol{Name: name}
		}
		inSlots, err := dsolveSubstituteSolution(residual, depName, variable, &symbols)
		if err != nil {
			return fmt.Errorf("the solution could not be checked: %v", err)
		}
		residualText = ast.Format(inSlots)
	}

	point := bindings(append([]string{residualText}, derivTexts...)...)
	checked := 0
	for _, x := range dsolveSamplePoints {
		point[variable] = x
		scale, all := 1.0, true
		for k, text := range derivTexts {
			d, ok := valueOf(text, point)
			if !ok {
				all = false
				break
			}
			scale += cmplx.Abs(d)
			if slots != nil {
				point[slots[k]] = d
			}
		}
		if !all {
			continue
		}
		r, ok := value(residualText, point)
		if !ok {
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

// dsolveCheckDigits is how many digits of a solution's value the check asks of the digits evaluator.
const dsolveCheckDigits = 25

// dsolveWantsDigits reports a solution with functions that the digits evaluator is much faster at (Hypergeometric2F1 on its
// cut) or alone knows.
func dsolveWantsDigits(solution string) bool {
	return strings.Contains(solution, "Hypergeometric") || strings.Contains(solution, "ParabolicCylinder")
}

// dsolveGenericBindings gives every symbol of the texts other than the variable a fixed generic
// value, away from the integers and from one another.
func dsolveGenericBindings(variable string, texts ...string) map[string]complex128 {
	generic := []complex128{0.7310585786, -1.2174311562, 1.6180339887, 0.4142135624, -0.5772156649, 2.2360679775, 1.2020569032, -0.9159655942}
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
	for s, x := range assumptionSample() {
		if names[s] {
			point[s] = complex(x, 0)
		}
	}
	return point
}

// dsolveNumericValue evaluates text at the point with the 256-bit evaluator.
func dsolveNumericValue(text, variable string, point map[string]complex128) (complex128, bool) {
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

// dsEntry is an entry of the linear system for the constants: a rational number when rat is set,
// otherwise the expression text.
type dsEntry struct {
	rat  *big.Rat
	text string
}

// dsEntryOf folds the constants of text (dsolveFoldConstants). What is left when the value is
// not rational is kept as folded, or as the simplifier writes it when that is shorter and does
// not bring in half-angle tangents.
func dsEntryOf(text string) dsEntry {
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return dsEntry{text: text}
	}
	folded := dsolveFoldConstants(parsed)
	if r, ok := evalNumericRat(folded); ok && r != nil {
		return dsEntry{rat: new(big.Rat).Set(r)}
	}
	text = ast.Format(folded)
	if simple, err := SimplifyAutoString(text); err == nil && strings.TrimSpace(simple) != "" {
		if reparsed, err := parseStandaloneExpr(simple); err == nil {
			if r, ok := evalNumericRat(reparsed); ok && r != nil {
				return dsEntry{rat: new(big.Rat).Set(r)}
			}
		}
		text = dsolveShorterConstant(text, simple)
	}
	return dsEntry{text: text}
}

// dsolveShorterConstant returns simple when it is the shorter text and has no more circular
// functions than text has, and text otherwise. The simplifier rewrites sin(a) and cos(a) through
// tan(a/2), which is correct but turns a constant such as cos(1/2*sqrt(3)) into a quotient.
func dsolveShorterConstant(text, simple string) string {
	circular := func(s string) int {
		return strings.Count(s, "sin(") + strings.Count(s, "cos(") + strings.Count(s, "tan(")
	}
	if len(simple) < len(text) && circular(simple) <= circular(text) && strings.Count(simple, "tan(") <= strings.Count(text, "tan(") {
		return simple
	}
	return text
}

// dsolveFoldConstants evaluates the rational arithmetic in an expression and removes neutral
// elements: 0*u = 0, 1*u = u, u + 0 = u, 0/u = 0, u^1 = u, exp(0) = 1, cos(0) = 1, sin(0) = 0,
// log(1) = 0 and the like. 0*u = 0 and 0/u = 0 assume that u is defined (and nonzero under the
// quotient); the caller has checked that numerically (dsolveConditionPointDefined).
func dsolveFoldConstants(e ast.Expr) ast.Expr {
	number := func(e ast.Expr) (*big.Rat, bool) {
		lit, ok := e.(*ast.NumberLiteral)
		if !ok || lit == nil || lit.Value == nil {
			return nil, false
		}
		return lit.Value, true
	}
	literal := func(r *big.Rat) ast.Expr { return ast.NewNumberLiteral(new(big.Rat).Set(r)) }
	isValue := func(e ast.Expr, v int64) bool {
		r, ok := number(e)
		return ok && r.Cmp(big.NewRat(v, 1)) == 0
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		inner := dsolveFoldConstants(n.Expr)
		if n.Op != ast.UnaryMinus {
			return inner
		}
		if r, ok := number(inner); ok {
			return literal(new(big.Rat).Neg(r))
		}
		if twice, ok := inner.(*ast.UnaryExpr); ok && twice.Op == ast.UnaryMinus {
			return twice.Expr
		}
		return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: inner}
	case *ast.BinaryExpr:
		left, right := dsolveFoldConstants(n.Left), dsolveFoldConstants(n.Right)
		l, lok := number(left)
		r, rok := number(right)
		switch n.Op {
		case ast.BinaryAdd:
			switch {
			case lok && rok:
				return literal(new(big.Rat).Add(l, r))
			case isValue(left, 0):
				return right
			case isValue(right, 0):
				return left
			}
		case ast.BinarySub:
			switch {
			case lok && rok:
				return literal(new(big.Rat).Sub(l, r))
			case isValue(right, 0):
				return left
			case isValue(left, 0):
				return dsolveFoldConstants(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: right})
			}
		case ast.BinaryMul:
			switch {
			case lok && rok:
				return literal(new(big.Rat).Mul(l, r))
			case isValue(left, 0) || isValue(right, 0):
				return literal(new(big.Rat))
			case isValue(left, 1):
				return right
			case isValue(right, 1):
				return left
			}
		case ast.BinaryDiv:
			switch {
			case lok && rok && r.Sign() != 0:
				return literal(new(big.Rat).Quo(l, r))
			case isValue(left, 0) && !isValue(right, 0):
				return literal(new(big.Rat))
			case isValue(right, 1):
				return left
			}
		case ast.BinaryPow:
			if k, ok := dsolveIntegerLiteral(right); ok && k >= -64 && k <= 64 {
				switch {
				case k == 1:
					return left
				case lok && (k >= 0 || l.Sign() != 0):
					out, base := big.NewRat(1, 1), new(big.Rat).Set(l)
					if k < 0 {
						base.Inv(base)
						k = -k
					}
					for i := int64(0); i < k; i++ {
						out.Mul(out, base)
					}
					return literal(out)
				}
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = dsolveFoldConstants(a)
		}
		if n.Callee != nil && len(args) == 1 {
			switch name := n.Callee.Name; {
			case isValue(args[0], 0) && (name == "exp" || name == "cos" || name == "cosh" || name == "sec" || name == "sech"):
				return literal(big.NewRat(1, 1))
			case isValue(args[0], 0) && (name == "sin" || name == "tan" || name == "sinh" || name == "tanh" || name == "sqrt" || name == "cbrt" || name == "erf" || name == "erfi"):
				return literal(new(big.Rat))
			case isValue(args[0], 1) && name == "log":
				return literal(new(big.Rat))
			case isValue(args[0], 1) && (name == "sqrt" || name == "cbrt"):
				return literal(big.NewRat(1, 1))
			}
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// dsolveConditionPointDefined checks that a condition is given at a point where the equation
// and the solution are defined: every part of the equation that does not involve y (its
// coefficients and its forcing function), and the solution's derivative that the condition
// names, must evaluate to a finite number of moderate size there. sec(t) at t = pi/2 evaluates to
// about 10^77 in 256-bit arithmetic, and 1/t at t = 0 does not evaluate at all.
func dsolveConditionPointDefined(residual ast.Expr, depName, variable, solution string, c ODECondition) error {
	label := depName + strings.Repeat("'", c.Order) + "(" + c.Point + ")"
	derivative := solution
	for k := 0; k < c.Order; k++ {
		var err error
		if derivative, err = DiffExprString(derivative, variable); err != nil {
			return err
		}
	}
	var texts []string
	var collect func(e ast.Expr)
	var mentions func(e ast.Expr) bool
	mentions = func(e ast.Expr) bool {
		switch n := e.(type) {
		case *ast.Symbol:
			return n.Name == depName
		case *ast.UnaryExpr:
			return mentions(n.Expr)
		case *ast.BinaryExpr:
			return mentions(n.Left) || mentions(n.Right)
		case *ast.CallExpr:
			if n.Callee != nil && n.Callee.Name == depName {
				return true
			}
			for _, a := range n.Args {
				if mentions(a) {
					return true
				}
			}
		}
		return false
	}
	collect = func(e ast.Expr) {
		if !mentions(e) {
			if containsVariable(e, variable) {
				texts = append(texts, ast.Format(e))
			}
			return
		}
		switch n := e.(type) {
		case *ast.UnaryExpr:
			collect(n.Expr)
		case *ast.BinaryExpr:
			collect(n.Left)
			collect(n.Right)
		}
	}
	collect(residual)
	all := append(append([]string{c.Point}, texts...), derivative)
	point := dsolveGenericBindings(variable, all...)
	at, ok := dsolveNumericValue(c.Point, variable, point)
	if !ok {
		return fmt.Errorf("the point %s of the condition on %s could not be evaluated", c.Point, label)
	}
	point[variable] = at
	// A pole at the point shows as a value far larger than the value a little to the side: the
	// point pi/2 is only known to working precision, so sec(pi/2) evaluates to a huge finite
	// number, while at pi/2 + 10^-6 it is about 10^6.
	const large, step, jump = 1e40, 1e-6, 1e6
	beside := map[string]complex128{}
	for name, value := range point {
		beside[name] = value
	}
	beside[variable] = at + complex(step, step)
	for i, text := range append(texts, derivative) {
		v, ok := dsolveNumericValue(text, variable, point)
		finite := ok && !cmplx.IsNaN(v) && !cmplx.IsInf(v) && cmplx.Abs(v) < large
		if finite {
			if w, ok := dsolveNumericValue(text, variable, beside); ok && !cmplx.IsNaN(w) && !cmplx.IsInf(w) {
				finite = cmplx.Abs(v) <= jump*(1+cmplx.Abs(w))
			}
		}
		if finite {
			continue
		}
		if i < len(texts) {
			return fmt.Errorf("the equation is not defined at %s = %s (%s), so the condition on %s cannot be applied", variable, c.Point, text, label)
		}
		return fmt.Errorf("the solution is not defined at %s = %s, so the condition on %s cannot be applied", variable, c.Point, label)
	}
	return nil
}

func (e dsEntry) String() string {
	if e.rat != nil {
		return formatRat(e.rat)
	}
	return e.text
}

// a - b*c
func dsEntrySubMul(a, b, c dsEntry) dsEntry {
	if a.rat != nil && b.rat != nil && c.rat != nil {
		return dsEntry{rat: new(big.Rat).Sub(a.rat, new(big.Rat).Mul(b.rat, c.rat))}
	}
	return dsEntryOf("(" + a.String() + ") - (" + b.String() + ")*(" + c.String() + ")")
}

func dsEntryDiv(a, b dsEntry) dsEntry {
	if a.rat != nil && b.rat != nil {
		return dsEntry{rat: new(big.Rat).Quo(a.rat, b.rat)}
	}
	return dsEntryOf("(" + a.String() + ")/(" + b.String() + ")")
}

// isZero decides whether the entry is zero. A rational entry is decided exactly. Otherwise zero
// needs the simplifier to reduce the expression to 0, and nonzero needs a 256-bit evaluation that
// is clearly away from 0 (with generic values for any parameters, so a system with parameters is
// solved for generic parameter values). An entry that is neither is undecided, and one that
// cannot be evaluated is an error: the caller never guesses.
func (e dsEntry) isZero(variable string) (bool, error) {
	if e.rat != nil {
		return e.rat.Sign() == 0, nil
	}
	if symbolicIsZero(e.text) {
		return true, nil
	}
	v, ok := dsolveNumericValue(e.text, variable, dsolveGenericBindings(variable, e.text))
	if !ok || cmplx.IsNaN(v) || cmplx.IsInf(v) {
		return false, fmt.Errorf("%s could not be evaluated", e.text)
	}
	if cmplx.Abs(v) > 1e-30 {
		return false, nil
	}
	if dsolveExprIsZero(e.text, variable) {
		return true, nil
	}
	return false, fmt.Errorf("could not decide whether %s is zero", e.text)
}

// dsolveApplyLinearConditions imposes conditions on a solution that is affine in its constants,
// y = y_0 + sum_j C_j*y_j (the general solution of a linear equation). Each condition
// y^(k)(x_0) = v is one linear equation sum_j C_j*y_j^(k)(x_0) = v - y_0^(k)(x_0). The system is
// reduced by Gauss-Jordan elimination with exact arithmetic:
//
//   - a row 0 = c with c != 0 means the conditions are inconsistent, which is an error;
//   - a row 0 = 0 is a redundant condition and is dropped;
//   - a constant without a pivot stays in the answer under its own name.
//
// It returns the one resulting solution.
// dsolveConditionRow is the linear equation that the condition "expr at point = value" puts on
// the constants: the n coefficients, then the right-hand side. expr is affine in the constants;
// label names the condition in an error.
func dsolveConditionRow(d string, constants []string, variable, point, value, label string) ([]dsEntry, error) {
	n := len(constants)
	at := func(one int) (string, error) {
		bind := map[string]string{variable: "(" + point + ")"}
		withPoint, err := SubsExprString(d, bind)
		if err != nil {
			return "", err
		}
		if n == 0 {
			return withPoint, nil
		}
		values := map[string]string{}
		for j, name := range constants {
			values[name] = "0"
			if j == one {
				values[name] = "1"
			}
		}
		return SubsExprString(withPoint, values)
	}
	undefined := func(err error) error {
		return fmt.Errorf("the solution is not defined at %s = %s, so the condition on %s cannot be applied (%v)", variable, point, label, err)
	}
	e0, err := at(-1)
	if err != nil {
		return nil, undefined(err)
	}
	row := make([]dsEntry, n+1)
	for j := range constants {
		ej, err := at(j)
		if err != nil {
			return nil, undefined(err)
		}
		row[j] = dsEntryOf("(" + ej + ") - (" + e0 + ")")
	}
	row[n] = dsEntryOf("(" + value + ") - (" + e0 + ")")
	for _, entry := range row {
		if _, err := entry.isZero(variable); err != nil {
			return nil, undefined(err)
		}
	}
	return row, nil
}

// dsolveSolveConditionRows solves the linear equations rows (dsolveConditionRow) for the
// constants by Gauss-Jordan elimination with decided zero tests. It returns the value of each
// constant that the equations determine, in terms of the others, and an error when the
// equations are inconsistent.
func dsolveSolveConditionRows(rows [][]dsEntry, constants []string, variable string) (map[string]string, error) {
	if bind, done, err := dsolveSurdConditionRows(rows, constants); done {
		return bind, err
	}
	n := len(constants)
	pivotRow := make([]int, n) // the row that holds the pivot of each column, or -1
	next := 0
	for col := 0; col < n; col++ {
		pivotRow[col] = -1
		found := -1
		for r := next; r < len(rows); r++ {
			zero, err := rows[r][col].isZero(variable)
			if err != nil {
				return nil, fmt.Errorf("the conditions could not be solved for the constants: %v", err)
			}
			// A rational pivot is preferred: it keeps the arithmetic exact and small.
			if !zero && (found < 0 || rows[found][col].rat == nil && rows[r][col].rat != nil) {
				found = r
			}
		}
		if found < 0 {
			continue
		}
		rows[next], rows[found] = rows[found], rows[next]
		pivot := rows[next][col]
		for k := col; k <= n; k++ {
			rows[next][k] = dsEntryDiv(rows[next][k], pivot)
		}
		for r := range rows {
			if r == next {
				continue
			}
			factor := rows[r][col]
			if zero, err := factor.isZero(variable); err != nil {
				return nil, fmt.Errorf("the conditions could not be solved for the constants: %v", err)
			} else if zero {
				continue
			}
			for k := col; k <= n; k++ {
				rows[r][k] = dsEntrySubMul(rows[r][k], factor, rows[next][k])
			}
		}
		pivotRow[col] = next
		next++
	}
	for r := next; r < len(rows); r++ {
		zero, err := rows[r][n].isZero(variable)
		if err != nil {
			return nil, fmt.Errorf("the conditions could not be checked for consistency: %v", err)
		}
		if !zero {
			return nil, fmt.Errorf("the conditions are inconsistent: no solution of the equation satisfies all of them")
		}
	}

	bind := map[string]string{}
	for col, name := range constants {
		r := pivotRow[col]
		if r < 0 {
			continue
		}
		value := "(" + rows[r][n].String() + ")"
		for free, freeName := range constants {
			if pivotRow[free] >= 0 {
				continue
			}
			if zero, _ := rows[r][free].isZero(variable); !zero {
				value += " - (" + rows[r][free].String() + ")*" + freeName
			}
		}
		if simple, err := SimplifyAutoString(value); err == nil && strings.TrimSpace(simple) != "" {
			value = dsolveShorterConstant(value, simple)
		}
		bind[name] = "(" + value + ")"
	}
	return bind, nil
}

func dsolveApplyLinearConditions(general string, constants []string, conditions []ODECondition, depName, variable string) ([]string, error) {
	rows := make([][]dsEntry, len(conditions)) // the coefficients, then the right-hand side
	for i, c := range conditions {
		label := depName + strings.Repeat("'", c.Order) + "(" + c.Point + ")"
		d := general
		for k := 0; k < c.Order; k++ {
			var err error
			if d, err = DiffExprString(d, variable); err != nil {
				return nil, err
			}
		}
		row, err := dsolveConditionRow(d, constants, variable, c.Point, c.Value, label)
		if err != nil {
			return nil, err
		}
		rows[i] = row
	}
	bind, err := dsolveSolveConditionRows(rows, constants, variable)
	if err != nil {
		return nil, err
	}
	if len(bind) == 0 {
		return []string{general}, nil
	}
	particular, err := SubsExprString(general, bind)
	if err != nil {
		return nil, err
	}
	if text, ok := dsolveSurdSum(particular); ok {
		particular = text
	}
	return []string{particular}, nil
}

// dsolveNeedsTidying reports whether a solution text divides by something that depends on the
// variable, as in (32*exp(t) - 32)/exp(t), or has two signs in a row.
func dsolveNeedsTidying(solution, variable string) bool {
	compact := strings.ReplaceAll(solution, " ", "")
	if strings.Contains(compact, "+-") || strings.Contains(compact, "--") {
		return true
	}
	parsed, err := parseStandaloneExpr(solution)
	if err != nil {
		return false
	}
	var divides func(ast.Expr) bool
	divides = func(e ast.Expr) bool {
		switch n := e.(type) {
		case *ast.UnaryExpr:
			return divides(n.Expr)
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryDiv && containsVariable(n.Right, variable) {
				return true
			}
			return divides(n.Left) || divides(n.Right)
		case *ast.CallExpr:
			for _, a := range n.Args {
				if divides(a) {
					return true
				}
			}
		}
		return false
	}
	return divides(parsed)
}

// dsolveLinearNormalForm prints a solution that is affine in its constants,
// y = sum_j C_j*y_j + y_0, with every y_j and y_0 written as an exponential polynomial in normal
// form (dsolve_exppoly.go): (32*exp(t) - 32)/exp(t) becomes 32 - 32*exp(-t). ok is false when
// some part is not an exponential polynomial. The caller checks the text like any other form.
func dsolveLinearNormalForm(solution, variable string) (string, bool) {
	constants := dsolveConstantsOf(solution)
	sort.Slice(constants, func(i, j int) bool {
		if len(constants[i]) != len(constants[j]) {
			return len(constants[i]) < len(constants[j])
		}
		return constants[i] < constants[j]
	})
	parts := func(one int) (map[string]*dsExpPoly, []string, bool) {
		text := solution
		if len(constants) > 0 {
			values := map[string]string{}
			for j, name := range constants {
				values[name] = "0"
				if j == one {
					values[name] = "1"
				}
			}
			var err error
			if text, err = SubsExprString(solution, values); err != nil {
				return nil, nil, false
			}
		}
		parsed, err := parseStandaloneExpr(text)
		if err != nil {
			return nil, nil, false
		}
		// The constants were replaced by 0 and 1 in place: fold 0*u and 1*u before reading.
		list, ok := dsForcingParts(dsolveFoldConstants(parsed), variable)
		if !ok {
			return nil, nil, false
		}
		byMultiplier := map[string]*dsExpPoly{}
		var order []string
		for _, part := range list {
			multiplier, poly := part.multiplier, part.poly
			if multiplier != "" {
				entry := dsEntryOf(multiplier)
				if entry.rat != nil {
					multiplier, poly = "", poly.scale(dsGQRat(entry.rat))
				} else {
					multiplier = entry.text
				}
			}
			if byMultiplier[multiplier] == nil {
				byMultiplier[multiplier] = newDsExpPoly()
				order = append(order, multiplier)
			}
			byMultiplier[multiplier] = byMultiplier[multiplier].add(poly)
		}
		return byMultiplier, order, true
	}
	text := func(byMultiplier map[string]*dsExpPoly, order []string) (string, int, bool) {
		var texts []string
		terms := 0
		for _, m := range order {
			poly := byMultiplier[m]
			if poly == nil || poly.isZero() {
				continue
			}
			real, ok := poly.realTerms()
			if !ok {
				return "", 0, false
			}
			body := dsFormatRealTerms(real, variable)
			if m == "" {
				texts = append([]string{body}, texts...)
				terms += len(real)
				continue
			}
			if body == "1" {
				texts = append(texts, m)
			} else if len(real) == 1 && !strings.HasPrefix(body, "-") && !dsolveStartsWithNumber(body) {
				texts = append(texts, dsWrapSum(m)+"*"+body)
			} else {
				texts = append(texts, dsWrapSum(m)+"*("+body+")")
			}
			terms += 2
		}
		if len(texts) == 0 {
			return "0", 0, true
		}
		out := texts[0]
		for _, t := range texts[1:] {
			out = dsolveJoinSum(out, t)
		}
		return out, terms, true
	}
	base, baseOrder, ok := parts(-1)
	if !ok {
		return "", false
	}
	result := ""
	appendTerm := func(t string) {
		if result == "" {
			result = t
		} else {
			result = dsolveJoinSum(result, t)
		}
	}
	for j, name := range constants {
		withOne, order, ok := parts(j)
		if !ok {
			return "", false
		}
		for m, poly := range base {
			if withOne[m] == nil {
				withOne[m] = newDsExpPoly()
				order = append(order, m)
			}
			withOne[m] = withOne[m].sub(poly)
		}
		body, terms, ok := text(withOne, order)
		if !ok {
			return "", false
		}
		switch {
		case terms == 0:
		case body == "1":
			appendTerm(name)
		case body == "-1":
			appendTerm("-" + name)
		case terms == 1 && !strings.HasPrefix(body, "-") && !dsolveStartsWithNumber(body):
			appendTerm(name + "*" + body)
		default:
			appendTerm(name + "*(" + body + ")")
		}
	}
	body, terms, ok := text(base, baseOrder)
	if !ok {
		return "", false
	}
	if terms > 0 || result == "" {
		appendTerm(body)
	}
	return result, true
}

func dsolveStartsWithNumber(text string) bool {
	return text != "" && text[0] >= '0' && text[0] <= '9'
}

// dsolveLinearDisplayForms lists the ways to print a solution of a linear equation, best first,
// in two batches (the second is the simplifier's forms, which are expensive); the caller prints
// the first form that passes the check.
//
//  1. With conditions, or when the text divides by a function of the variable or has two signs
//     in a row: the exponential-polynomial normal form, when there is one.
//  2. Without conditions, the solver's own text when it was assembled term by term (every
//     equation of order three and above, and any solved by undetermined coefficients).
//  3. A solver text of the shape (homogeneous)+(particular), or one with two signs in a row,
//     retyped as one sum (dsolveTidySum).
//  4. The forms of dsolveDisplayForms. A solution by variation of parameters is a sum of
//     products of sums, which the simplifier usually shortens, so there the shortest form wins.
func dsolveLinearDisplayForms(candidate, variable, method string, order int, conditioned, constantCoefficients bool) []func() []string {
	var forms []string
	add := func(form string) {
		if strings.TrimSpace(form) != "" && !containsString(forms, form) {
			forms = append(forms, form)
		}
	}
	untidy := dsolveNeedsTidying(candidate, variable)
	tidy, tidied := dsolveTidySum(candidate, variable)
	if conditioned || untidy {
		if normal, ok := dsolveLinearNormalForm(candidate, variable); ok {
			add(normal)
		} else if tidied && conditioned && constantCoefficients {
			// The constants were replaced by their values in place: fold 0*u and 1*u away.
			if parsed, err := parseStandaloneExpr(candidate); err == nil {
				if folded, ok := dsolveTidySum(ast.Format(dsolveFoldConstants(parsed)), variable); ok {
					add(folded)
				}
			}
		}
	}
	viaVoP := method == "variation_of_parameters"
	if !constantCoefficients {
		// A first-order equation with variable coefficients: only the normal form is added.
		early := forms
		return []func() []string{
			func() []string { return early },
			func() []string { return dsolveDisplayForms(candidate, variable) },
		}
	}
	if !conditioned && !viaVoP && (order >= 3 || method == "undetermined_coefficients") {
		add(candidate)
	}
	if tidied && !viaVoP && (untidy || strings.Contains(candidate, ")+(")) {
		add(tidy)
	}
	var extra []string
	if tidied && viaVoP {
		extra = append(extra, tidy)
	}
	if viaVoP {
		// The shortest form wins here, so the simplifier's forms are ranked with the others.
		early := forms
		return []func() []string{func() []string {
			return append(early, dsolveDisplayForms(candidate, variable, extra...)...)
		}}
	}
	early := forms
	return []func() []string{
		func() []string { return early },
		func() []string { return dsolveDisplayForms(candidate, variable, extra...) },
	}
}

// dsolveTidySum retypes a sum: nested sums are flattened, each term is printed as
// sign, rational coefficient, factors, and the arbitrary constants, the parameters and the powers
// of the variable come first. sin(3*t)*1/3*t - cos(3*t)*(-1/9)*u becomes
// 1/3*t*sin(3*t) + 1/9*cos(3*t)*u. Only the commutative and associative laws and the sign rules
// are used, and products are not multiplied out.
func dsolveTidySum(text, variable string) (string, bool) {
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return "", false
	}
	rank := func(e ast.Expr) int {
		if pow, ok := e.(*ast.BinaryExpr); ok && pow.Op == ast.BinaryPow {
			e = pow.Left
		}
		sym, isSymbol := e.(*ast.Symbol)
		switch {
		case isSymbol && dsolveConstantName.MatchString(sym.Name):
			return 0
		case !containsVariable(e, variable):
			return 1
		case isSymbol:
			return 2
		}
		return 3
	}
	var terms []dsSigned
	for _, term := range dsolveAdditiveTermsAST(parsed) {
		negative := false
		coef := big.NewRat(1, 1)
		var numerator, denominator []ast.Expr
		var walk func(e ast.Expr, inverted bool) bool
		walk = func(e ast.Expr, inverted bool) bool {
			switch n := e.(type) {
			case *ast.NumberLiteral:
				if n.Value == nil || inverted && n.Value.Sign() == 0 {
					return false
				}
				if inverted {
					coef.Quo(coef, n.Value)
				} else {
					coef.Mul(coef, n.Value)
				}
				return true
			case *ast.UnaryExpr:
				if n.Op == ast.UnaryMinus {
					negative = !negative
				}
				return walk(n.Expr, inverted)
			case *ast.BinaryExpr:
				switch n.Op {
				case ast.BinaryMul:
					return walk(n.Left, inverted) && walk(n.Right, inverted)
				case ast.BinaryDiv:
					return walk(n.Left, inverted) && walk(n.Right, !inverted)
				}
			}
			if inverted {
				denominator = append(denominator, e)
			} else {
				numerator = append(numerator, e)
			}
			return true
		}
		if !walk(term, false) {
			return "", false
		}
		if coef.Sign() == 0 {
			continue
		}
		if coef.Sign() < 0 {
			negative = !negative
			coef.Neg(coef)
		}
		sort.SliceStable(numerator, func(i, j int) bool { return rank(numerator[i]) < rank(numerator[j]) })
		var body ast.Expr
		for _, f := range numerator {
			if body == nil {
				body = f
			} else {
				body = ast.NewMul(body, f)
			}
		}
		one := coef.Cmp(big.NewRat(1, 1)) == 0
		if body == nil && len(denominator) > 0 {
			body, one = ast.NewNumberLiteral(coef), true
		}
		for _, f := range denominator {
			body = ast.NewDiv(body, f)
		}
		var printed string
		switch {
		case body == nil:
			printed = formatRat(coef)
		case one:
			printed = ast.Format(body)
		default:
			printed = formatRat(coef) + "*" + ast.Format(body)
			if _, isSum := body.(*ast.BinaryExpr); isSum && len(numerator) == 1 && len(denominator) == 0 {
				if op := body.(*ast.BinaryExpr).Op; op == ast.BinaryAdd || op == ast.BinarySub {
					printed = formatRat(coef) + "*(" + ast.Format(body) + ")"
				}
			}
		}
		terms = append(terms, dsSigned{negative: negative, body: printed})
	}
	return dsSignedSum(terms), true
}

// dsolveCollectMax bounds the number of monomials dsolveCollectTerms works with.
const dsolveCollectMax = 4096

// dsolveCollectTerms multiplies out the products of sums in an expression and adds like terms:
// a*exp(a*t)*cos(b*t) + exp(a*t)*(-b*sin(b*t)) + a*(exp(a*t)*cos(b*t)) becomes
// 2*a*exp(a*t)*cos(b*t) - b*exp(a*t)*sin(b*t). A term is a rational number times powers of
// atoms, an atom being anything that is not a sum, product, quotient, sign or integer power
// (a symbol, a function call, a power with another exponent); two terms are alike when they have
// the same atoms to the same powers. A divisor that is a sum is kept whole as an atom. Only the
// laws of a commutative ring are used, so the value is unchanged wherever the expression is
// defined. The expression is returned as it was when the expansion is too large.
func dsolveCollectTerms(e ast.Expr, variable string) ast.Expr {
	type monomial struct {
		coef   *big.Rat
		powers map[string]int64
	}
	atoms := map[string]ast.Expr{}
	one := func() []monomial { return []monomial{{coef: big.NewRat(1, 1), powers: map[string]int64{}}} }
	atom := func(e ast.Expr, exp int64) []monomial {
		key := ast.Format(e)
		atoms[key] = e
		return []monomial{{coef: big.NewRat(1, 1), powers: map[string]int64{key: exp}}}
	}
	multiply := func(a, b []monomial) ([]monomial, bool) {
		if len(a)*len(b) > dsolveCollectMax {
			return nil, false
		}
		out := make([]monomial, 0, len(a)*len(b))
		for _, x := range a {
			for _, y := range b {
				powers := make(map[string]int64, len(x.powers)+len(y.powers))
				for k, v := range x.powers {
					powers[k] = v
				}
				for k, v := range y.powers {
					if powers[k] += v; powers[k] == 0 {
						delete(powers, k)
					}
				}
				out = append(out, monomial{coef: new(big.Rat).Mul(x.coef, y.coef), powers: powers})
			}
		}
		return out, true
	}
	var expand func(e ast.Expr) ([]monomial, bool)
	// invert returns 1/e as monomials: a single monomial is inverted, a sum is one atom.
	invert := func(e ast.Expr, k int64) ([]monomial, bool) {
		inner, ok := expand(e)
		if !ok {
			return nil, false
		}
		if len(inner) != 1 || inner[0].coef.Sign() == 0 {
			return atom(e, -k), true
		}
		m := monomial{coef: big.NewRat(1, 1), powers: map[string]int64{}}
		inverse := new(big.Rat).Inv(inner[0].coef)
		for i := int64(0); i < k; i++ {
			m.coef.Mul(m.coef, inverse)
		}
		for key, v := range inner[0].powers {
			m.powers[key] = -v * k
		}
		return []monomial{m}, true
	}
	expand = func(e ast.Expr) ([]monomial, bool) {
		switch n := e.(type) {
		case *ast.NumberLiteral:
			if n.Value == nil {
				return nil, false
			}
			return []monomial{{coef: new(big.Rat).Set(n.Value), powers: map[string]int64{}}}, true
		case *ast.UnaryExpr:
			inner, ok := expand(n.Expr)
			if !ok || n.Op != ast.UnaryMinus {
				return inner, ok
			}
			return multiply(inner, []monomial{{coef: big.NewRat(-1, 1), powers: map[string]int64{}}})
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryAdd, ast.BinarySub:
				left, ok := expand(n.Left)
				if !ok {
					return nil, false
				}
				right, ok := expand(n.Right)
				if !ok {
					return nil, false
				}
				if n.Op == ast.BinarySub {
					if right, ok = multiply(right, []monomial{{coef: big.NewRat(-1, 1), powers: map[string]int64{}}}); !ok {
						return nil, false
					}
				}
				if len(left)+len(right) > dsolveCollectMax {
					return nil, false
				}
				return append(left, right...), true
			case ast.BinaryMul:
				left, ok := expand(n.Left)
				if !ok {
					return nil, false
				}
				right, ok := expand(n.Right)
				if !ok {
					return nil, false
				}
				return multiply(left, right)
			case ast.BinaryDiv:
				left, ok := expand(n.Left)
				if !ok {
					return nil, false
				}
				right, ok := invert(n.Right, 1)
				if !ok {
					return nil, false
				}
				return multiply(left, right)
			case ast.BinaryPow:
				k, isInt := dsolveIntegerLiteral(n.Right)
				if !isInt || k < -64 || k > 64 {
					break
				}
				if k < 0 {
					return invert(n.Left, -k)
				}
				base, ok := expand(n.Left)
				if !ok {
					return nil, false
				}
				if len(base) != 1 {
					return atom(n.Left, k), true // a power of a sum is not multiplied out
				}
				out := one()
				for i := int64(0); i < k; i++ {
					if out, ok = multiply(out, base); !ok {
						return nil, false
					}
				}
				return out, true
			}
		}
		return atom(e, 1), true
	}
	list, ok := expand(e)
	if !ok {
		return e
	}
	keyOf := func(m monomial) string {
		names := make([]string, 0, len(m.powers))
		for k, v := range m.powers {
			names = append(names, fmt.Sprintf("%s^%d", k, v))
		}
		sort.Strings(names)
		return strings.Join(names, "\x00")
	}
	index := map[string]int{}
	var merged []monomial
	for _, m := range list {
		key := keyOf(m)
		if i, seen := index[key]; seen {
			merged[i].coef.Add(merged[i].coef, m.coef)
			continue
		}
		index[key] = len(merged)
		merged = append(merged, m)
	}
	var sum ast.Expr
	for _, m := range merged {
		if m.coef.Sign() == 0 {
			continue
		}
		names := make([]string, 0, len(m.powers))
		for k := range m.powers {
			names = append(names, k)
		}
		sort.Strings(names)
		var term ast.Expr = ast.NewNumberLiteral(new(big.Rat).Abs(m.coef))
		for _, name := range names {
			exp := m.powers[name]
			magnitude := exp
			if magnitude < 0 {
				magnitude = -magnitude
			}
			factor := atoms[name]
			if magnitude != 1 {
				factor = ast.NewPower(factor, ast.NewNumberLiteral(big.NewRat(magnitude, 1)))
			}
			if exp > 0 {
				term = ast.NewMul(term, factor)
			} else {
				term = ast.NewDiv(term, factor)
			}
		}
		switch {
		case sum == nil && m.coef.Sign() < 0:
			sum = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: term}
		case sum == nil:
			sum = term
		case m.coef.Sign() < 0:
			sum = ast.NewSub(sum, term)
		default:
			sum = ast.NewAdd(sum, term)
		}
	}
	if sum == nil {
		return ast.NewNumberLiteral(new(big.Rat))
	}
	return sum
}
