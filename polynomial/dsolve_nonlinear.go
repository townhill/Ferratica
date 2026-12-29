package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
)

// Nonlinear equations that a substitution brings to an equation dsolve knows. This is tried after the classes of
// dsolveInternal, on the equation read as F(x, y, p) = 0 or F(x, y, p, q) = 0 with p = y' and q = y''.
//
// The equations that a substitution leads to are solved by dsolve itself, with the symbol k in the place of a constant of an
// earlier step. Every solution returned is put back into the original equation.

// DSolveFirstIntegral is the error for an equation of the second order of which only the first of two integrations has a
// closed form: Integral is an equation in y, y' and the variable, with the constant C1. It is not a solution.
type DSolveFirstIntegral struct {
	Integral, Class string
	Order           int
}

func (e *DSolveFirstIntegral) Error() string {
	return e.Class + ": the first integral " + e.Integral + " was found, but no closed form for the second integration"
}

// dsolveNonlinearReport is the report of dsolveNonlinear for DSolveString, "" without a result.
func dsolveNonlinearReport(residual ast.Expr, depName, variable string) string {
	out, err := dsolveNonlinear(residual, depName, variable, nil)
	var first *DSolveFirstIntegral
	if errors.As(err, &first) {
		return formatBlumFields("type = "+first.Class, "order = "+fmt.Sprint(first.Order), "linear = false", "first_integral = "+first.Integral,
			"solution = unsupported", "reason = no closed form was found for the second integration")
	}
	if err != nil {
		return ""
	}
	fields := []string{"type = " + out.Type, "order = " + fmt.Sprint(out.Order), "linear = false"}
	if len(out.ValidWhere) > 0 {
		fields = append(fields, "valid_where = "+strings.Join(out.ValidWhere, " and "))
	}
	for _, s := range out.Solutions {
		fields = append(fields, "general_solution = "+depName+" = "+s)
	}
	if out.Implicit != "" {
		fields = append(fields, "implicit_solution = "+out.Implicit)
	}
	for _, s := range out.Singular {
		fields = append(fields, "singular_solution = "+depName+" = "+s)
	}
	return formatBlumFields(fields...)
}

// nonlinearODE is the equation and what its solution is made from.
type nonlinearODE struct {
	residual   ast.Expr
	dep, x     string
	p, q, k    string // symbols that the equation does not use
	form       string // F with y, p and q as symbols
	order      int
	classical  bool // see step
	conditions []ODECondition
}

// nonlinearFound are the parts of an answer before they are checked.
type nonlinearFound struct {
	class              string
	general, singular  []string
	implicit           string
	where              []string
	constantsOfGeneral int
}

var errNotNonlinear = errors.New("no substitution was found")

func dsolveNonlinear(residual ast.Expr, depName, variable string, conditions []ODECondition) (*DSolveSolution, error) {
	eq := &nonlinearODE{residual: residual, dep: depName, x: variable, conditions: conditions}
	used := ast.Format(residual) + " " + depName + " " + variable
	eq.p = dsolveFreshSymbol(used, "p_1")
	eq.q = dsolveFreshSymbol(used, "q_1")
	eq.k = dsolveFreshSymbol(used, "k_1")
	symbols := []ast.Expr{ast.NewVariable(depName), ast.NewVariable(eq.p), ast.NewVariable(eq.q)}
	form, err := dsolveSubstituteSolution(residual, depName, variable, &symbols)
	if err != nil || len(symbols) != 3 || holdsUnknownFunction(form, variable) {
		return nil, errNotNonlinear // of order three or more, or with a function that is only named
	}
	eq.form = ast.Format(form)
	switch {
	case containsVariable(form, eq.q):
		eq.order = 2
		return eq.second()
	case containsVariable(form, eq.p):
		eq.order = 1
		return eq.first()
	}
	return nil, errNotNonlinear
}

// first tries the methods for F(x, y, p) = 0.
func (eq *nonlinearODE) first() (*DSolveSolution, error) {
	eq.classical = true
	methods := []func() (nonlinearFound, bool){eq.clairaut, eq.slopeBranches}
	if slope, ok := eq.solvedFor(eq.p); ok {
		methods = eq.substitutions(slope)
	}
	var last error = errNotNonlinear
	for _, method := range methods {
		found, ok := method()
		if !ok {
			continue
		}
		out, err := eq.finish(found)
		if err == nil {
			return out, nil
		}
		last = fmt.Errorf("%s: %w", found.class, err)
	}
	return nil, last
}

// substitutions are the methods for y' = slope.
func (eq *nonlinearODE) substitutions(slope string) []func() (nonlinearFound, bool) {
	return []func() (nonlinearFound, bool){
		func() (nonlinearFound, bool) { return eq.linearBracket(slope) },
		func() (nonlinearFound, bool) { return eq.commonPoint(slope) },
		func() (nonlinearFound, bool) { return eq.riccati(slope) },
	}
}

// solvedFor solves F = 0 for a symbol in which F is affine.
func (eq *nonlinearODE) solvedFor(symbol string) (string, bool) {
	slope, err := DiffExprString(eq.form, symbol)
	if err != nil {
		return "", false
	}
	if slope = dsolveClean(slope, eq.x); eq.uses(slope, symbol) || symbolicIsZero(slope) {
		return "", false
	}
	rest, ok := eq.at(eq.form, symbol, "0")
	if !ok {
		return "", false
	}
	value, err := symbolicDiv(dsolveNegText(rest, eq.x), slope)
	if err != nil {
		return "", false
	}
	return dsolveClean(value, eq.x), true
}

func (eq *nonlinearODE) uses(text, symbol string) bool {
	e, err := parseStandaloneExpr(text)
	return err != nil || containsVariable(e, symbol)
}

func (eq *nonlinearODE) at(text, symbol, value string) (string, bool) {
	return eq.with(text, map[string]string{symbol: "(" + value + ")"})
}

func (eq *nonlinearODE) with(text string, values map[string]string) (string, bool) {
	out, err := SubsExprString(text, values)
	return out, err == nil && !strings.Contains(out, "Inf") && !strings.Contains(out, "NaN")
}

// simple is the text simplified, or as it is.
func (eq *nonlinearODE) simple(text string) string {
	if out, err := SimplifyAutoString(text); err == nil {
		return out
	}
	return text
}

func (eq *nonlinearODE) zero(text string) bool { return dsolveExprIsZero(text, eq.x) }

// partial is the derivative by one symbol, simplified.
func (eq *nonlinearODE) partial(text, symbol string) (string, bool) {
	d, err := DiffExprString(text, symbol)
	if err != nil {
		return "", false
	}
	return eq.simple(d), true
}

// ---- equations that a step leads to ----

// step solves an equation that a substitution led to. Its solutions are candidates for the original equation: one that is not
// confirmed for the step itself, because a root has the other sign there, may still solve the original.
//
// The steps of an equation of the first order lead to classes of dsolveInternal and do not come back here (classical); those of the
// second order lead to the first. So no chain of steps is without end.
func (eq *nonlinearODE) step(equation, dependent, variable string) (out *DSolveSolution, ok bool) {
	solve := func() (*DSolveSolution, error) { return dsolveExplicitString(equation, dependent, variable, nil) }
	if eq.classical {
		solve = func() (*DSolveSolution, error) {
			residual, depName, err := dsolveResidual(equation, dependent, variable)
			if err != nil {
				return nil, err
			}
			report, _, err := dsolveInternal(equation, dependent, variable, false)
			if err != nil {
				return nil, err
			}
			return dsolveExplicitFromFields(residual, depName, variable, dsolveReportFields(report), nil)
		}
	}
	out, err := solve()
	if err == nil {
		if out.Implicit != "" {
			if roots, ok := solvedImplicit(out.Implicit, dependent); ok {
				out.Solutions, out.Implicit = roots, ""
			}
		}
		return out, true
	}
	report, _, err := dsolveInternal(equation, dependent, variable, false)
	if err != nil {
		return nil, false
	}
	fields := dsolveReportFields(report)
	branches, err := dsolveExplicitBranches(fields, dependent, variable)
	if err != nil {
		var ok bool
		if branches, ok = solvedImplicit(fields["implicit_solution"], dependent); !ok {
			return nil, false
		}
	}
	return &DSolveSolution{Type: fields["type"], Solutions: branches}, true
}

// solvedImplicit solves L(y) = R for y: by undoing the steps of L from outside when y occurs once in it, and through L^2 = R^2
// where L holds a square root. Both may give solutions of another branch, which the check of the caller decides.
func solvedImplicit(implicit, dependent string) ([]string, bool) {
	left, right, ok := splitTopLevelEquality(implicit)
	if !ok || !dsolveEvaluable(implicit) || strings.Contains(implicit, " with ") {
		return nil, false
	}
	l, err1 := parseStandaloneExpr(left)
	r, err2 := parseStandaloneExpr(right)
	if err1 != nil || err2 != nil {
		return nil, false
	}
	if values, ok := undone(l, r, dependent); ok {
		var out []string
		for _, v := range values {
			out = append(out, ast.Format(v))
		}
		return out, true
	}
	if !strings.Contains(left, "sqrt(") {
		return nil, false
	}
	square, err := SimplifyAutoString("(" + left + ")^2")
	if err != nil {
		return nil, false
	}
	square = dsolveClean(square, dependent)
	side := dsolveFreshSymbol(implicit, "s_1")
	var values []string
	if e, err := parseStandaloneExpr(square); err != nil || strings.Contains(square, "sqrt("+dependent) {
		return nil, false
	} else if inverse, ok := undone(e, ast.NewPower(ast.NewVariable(side), ast.NewInteger(big.NewInt(2))), dependent); ok {
		for _, v := range inverse {
			values = append(values, ast.Format(v))
		}
	} else if solved, err := solveEquationRoots(square+" = "+side+"^2", dependent); err == nil && len(solved.Parameters) == 0 {
		values = solved.Solutions
	}
	for i, v := range values {
		if e, err := parseStandaloneExpr(v); err != nil || containsVariable(e, dependent) {
			return nil, false
		}
		if values[i], err = SubsExprString(v, map[string]string{side: "(" + right + ")"}); err != nil {
			return nil, false
		}
	}
	return values, len(values) > 0
}

// inverseOf names the function that undoes a function, on some interval.
var inverseOf = map[string]string{
	"arcsin": "sin", "arccos": "cos", "arctan": "tan", "arcsinh": "sinh", "arccosh": "cosh", "arctanh": "tanh", "log": "exp", "exp": "log",
	"tan": "arctan", "sinh": "arcsinh", "tanh": "arctanh",
}

// undone solves left = right for a symbol that occurs once in left.
func undone(left, right ast.Expr, symbol string) ([]ast.Expr, bool) {
	if countSymbol(left, symbol) != 1 {
		return nil, false
	}
	integer := func(n int64) ast.Expr { return ast.NewInteger(big.NewInt(n)) }
	switch n := left.(type) {
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			return undone(n.Expr, &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: right}, symbol)
		}
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			return nil, false
		}
		switch name := n.Callee.Name; {
		case name == "sqrt":
			return undone(n.Args[0], ast.NewPower(right, integer(2)), symbol)
		case name == "cbrt":
			return undone(n.Args[0], ast.NewPower(right, integer(3)), symbol)
		case inverseOf[name] != "":
			return undone(n.Args[0], ast.NewCall(inverseOf[name], right), symbol)
		}
	case *ast.BinaryExpr:
		inLeft := countSymbol(n.Left, symbol) == 1
		switch n.Op {
		case ast.BinaryAdd:
			if inLeft {
				return undone(n.Left, ast.NewSub(right, n.Right), symbol)
			}
			return undone(n.Right, ast.NewSub(right, n.Left), symbol)
		case ast.BinarySub:
			if inLeft {
				return undone(n.Left, ast.NewAdd(right, n.Right), symbol)
			}
			return undone(n.Right, ast.NewSub(n.Left, right), symbol)
		case ast.BinaryMul:
			if inLeft {
				return undone(n.Left, ast.NewDiv(right, n.Right), symbol)
			}
			return undone(n.Right, ast.NewDiv(right, n.Left), symbol)
		case ast.BinaryDiv:
			if inLeft {
				return undone(n.Left, ast.NewMul(right, n.Right), symbol)
			}
			return undone(n.Right, ast.NewDiv(n.Left, right), symbol)
		case ast.BinaryPow:
			exponent, ok := evalNumericRat(n.Right)
			if !inLeft || !ok || exponent.Sign() == 0 {
				return nil, false
			}
			root := ast.NewPower(right, ast.NewDiv(integer(1), n.Right))
			values, ok := undone(n.Left, root, symbol)
			if ok && exponent.Num().Bit(0) == 0 { // an even power has two roots
				if more, ok := undone(n.Left, &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: root}, symbol); ok {
					values = append(values, more...)
				}
			}
			return values, ok
		}
	default:
		return []ast.Expr{right}, true
	}
	return nil, false
}

// ---- first order: substitutions ----

// linearBracket solves y' = f(a*x + b*y + c): with v = y + r*x, r = a/b, it is v' = f + r, a separable equation in v.
func (eq *nonlinearODE) linearBracket(slope string) (nonlinearFound, bool) {
	fx, ok1 := eq.partial(slope, eq.x)
	fy, ok2 := eq.partial(slope, eq.dep)
	if !ok1 || !ok2 || eq.zero(fx) || eq.zero(fy) {
		return nonlinearFound{}, false
	}
	ratio, err := symbolicDiv(fx, fy)
	if err != nil {
		return nonlinearFound{}, false
	}
	if ratio = eq.simple(ratio); eq.uses(ratio, eq.x) || eq.uses(ratio, eq.dep) {
		return nonlinearFound{}, false
	}
	for _, at := range []string{"0", "1"} { // f(x, v - r*x) does not depend on x
		inV, ok := eq.with(slope, map[string]string{eq.x: at, eq.dep: "(" + eq.dep + "-(" + ratio + ")*" + at + ")"})
		if !ok {
			continue
		}
		right := dsolveClean("("+inV+")+("+ratio+")", eq.x)
		solved, ok := eq.step(eq.dep+"' = "+right, eq.dep, eq.x)
		if !ok {
			continue
		}
		shift := "(" + ratio + ")*" + eq.x
		found := nonlinearFound{class: "linear_substitution_first_order", where: solved.ValidWhere}
		for _, s := range solved.Solutions {
			found.general = append(found.general, "("+s+")-"+shift)
		}
		for _, s := range solved.Singular {
			found.singular = append(found.singular, eq.simple("("+s+")-"+shift))
		}
		if solved.Implicit != "" {
			found.implicit, _ = eq.inImplicit(solved.Implicit, map[string]string{eq.dep: "(" + eq.simple(eq.dep+"+"+shift) + ")"})
		}
		return found, true
	}
	return nonlinearFound{}, false
}

// inImplicit substitutes in both sides of an implicit solution.
func (eq *nonlinearODE) inImplicit(implicit string, values map[string]string) (string, bool) {
	left, right, ok := splitTopLevelEquality(implicit)
	if !ok {
		return "", false
	}
	left, ok1 := eq.with(left, values)
	right, ok2 := eq.with(right, values)
	return left + " = " + right, ok1 && ok2
}

// commonPoint solves an equation whose slope is constant on the lines through one point (h, k), as a function of a quotient of
// two linear forms is: (x-h)*f_x + (y-k)*f_y = 0. Two places give h and k. From (h, k) the equation is homogeneous.
func (eq *nonlinearODE) commonPoint(slope string) (nonlinearFound, bool) {
	fx, ok1 := eq.partial(slope, eq.x)
	fy, ok2 := eq.partial(slope, eq.dep)
	if !ok1 || !ok2 || eq.zero(fx) || eq.zero(fy) {
		return nonlinearFound{}, false
	}
	type row struct{ a, b, c string }
	var rows []row
	h, k := "", ""
	for _, at := range [][2]string{{"2", "3"}, {"5", "-7"}, {"-11/3", "4/5"}, {"7", "13"}} {
		place := map[string]string{eq.x: "(" + at[0] + ")", eq.dep: "(" + at[1] + ")"}
		a, ok1 := eq.with(fx, place)
		b, ok2 := eq.with(fy, place)
		if !ok1 || !ok2 {
			continue
		}
		rows = append(rows, row{a, b, "((" + a + ")*(" + at[0] + ")+(" + b + ")*(" + at[1] + "))"})
		for i := range len(rows) - 1 {
			r, s := rows[i], rows[len(rows)-1]
			det := eq.simple("(" + r.a + ")*(" + s.b + ")-(" + r.b + ")*(" + s.a + ")")
			if eq.zero(det) {
				continue
			}
			h = eq.simple("((" + r.c + ")*(" + s.b + ")-(" + r.b + ")*(" + s.c + "))/(" + det + ")")
			k = eq.simple("((" + r.a + ")*(" + s.c + ")-(" + r.c + ")*(" + s.a + "))/(" + det + ")")
			break
		}
		if h != "" {
			break
		}
	}
	if h == "" || h == "0" && k == "0" { // homogeneous already
		return nonlinearFound{}, false
	}
	if !eq.zero("(" + eq.x + "-(" + h + "))*(" + fx + ")+(" + eq.dep + "-(" + k + "))*(" + fy + ")") {
		return nonlinearFound{}, false
	}
	moved, ok := eq.with(slope, map[string]string{eq.x: "(" + eq.x + "+(" + h + "))", eq.dep: "(" + eq.dep + "+(" + k + "))"})
	if !ok {
		return nonlinearFound{}, false
	}
	moved = dsolveClean(moved, eq.x)
	solved, ok := eq.step(eq.dep+"' = "+moved, eq.dep, eq.x)
	if !ok {
		return nonlinearFound{}, false
	}
	back := map[string]string{eq.x: "(" + eq.simple(eq.x+"-("+h+")") + ")", eq.dep: "(" + eq.simple(eq.dep+"-("+k+")") + ")"}
	found := nonlinearFound{class: "linear_fractional_first_order", where: solved.ValidWhere}
	shifted := func(s string) (string, bool) {
		text, ok := eq.with(s, map[string]string{eq.x: back[eq.x]})
		return "(" + text + ")+(" + k + ")", ok
	}
	for _, s := range solved.Solutions {
		if text, ok := shifted(s); ok {
			found.general = append(found.general, text)
		}
	}
	// The lines y = v*x with f(1, v) = v are divided away.
	if onLine, ok := eq.with(moved, map[string]string{eq.x: "1"}); ok {
		if zeros, err := parseStandaloneExpr(dsolveClean("("+onLine+")-"+eq.dep, eq.x)); err == nil {
			for _, v := range dsolveConstantSolutions(zeros, eq.dep) {
				if text, ok := shifted("(" + v + ")*" + eq.x); ok {
					found.singular = append(found.singular, eq.simple(text))
				}
			}
		}
	}
	if solved.Implicit != "" {
		found.implicit, _ = eq.inImplicit(solved.Implicit, back)
	}
	return found, true
}

// ---- first order: Riccati ----

// riccati solves y' = q0 + q1*y + q2*y^2. With y = -w'/(q2*w) it is w” - (q1 + q2'/q2)*w' + q0*q2*w = 0. A rational w'/w, which case 1
// of Kovacic's algorithm finds, gives a solution s, and y = s + 1/z with z' = -(q1 + 2*q2*s)*z - q2; so does a constant s.
// Otherwise the linear equation is solved.
func (eq *nonlinearODE) riccati(slope string) (nonlinearFound, bool) {
	first, ok := eq.partial(slope, eq.dep)
	if !ok {
		return nonlinearFound{}, false
	}
	second, ok := eq.partial(first, eq.dep)
	if !ok || eq.uses(second, eq.dep) || eq.zero(second) {
		return nonlinearFound{}, false
	}
	q2 := dsolveClean("("+second+")/2", eq.x)
	q1, ok1 := eq.at(first, eq.dep, "0")
	q0, ok0 := eq.at(slope, eq.dep, "0")
	dq2, ok2 := eq.partial(q2, eq.x)
	if !ok0 || !ok1 || !ok2 {
		return nonlinearFound{}, false
	}
	q0, q1 = dsolveClean(q0, eq.x), dsolveClean(q1, eq.x)
	middle := dsolveClean("-(("+q1+")+("+dq2+")/("+q2+"))", eq.x)
	last := dsolveClean("("+q0+")*("+q2+")", eq.x)
	if short := eq.simple(last); len(short) < len(last) {
		last = short
	}
	found := nonlinearFound{class: "riccati_first_order"}

	for _, s := range eq.riccatiParticular(slope, q2, middle, last) {
		solved, ok := eq.step(eq.dep+"' + ("+dsolveClean("("+q1+")+2*("+q2+")*("+s+")", eq.x)+")*"+eq.dep+" = -("+q2+")", eq.dep, eq.x)
		if !ok || len(solved.Solutions) == 0 {
			continue
		}
		for _, z := range solved.Solutions {
			found.general = append(found.general, "("+s+")+1/("+z+")")
		}
		found.singular, found.where = []string{s}, solved.ValidWhere
		return found, true
	}

	linear := eq.dep + "'' + (" + middle + ")*" + eq.dep + "' + (" + last + ")*" + eq.dep + " = 0"
	solved, ok := eq.step(linear, eq.dep, eq.x)
	if !ok || len(solved.Solutions) != 1 {
		return nonlinearFound{}, false
	}
	of := func(values map[string]string) (string, bool) {
		w, ok := eq.with(solved.Solutions[0], values)
		if !ok {
			return "", false
		}
		if tidy, ok := dsolveTidySum(w, eq.x); ok {
			w = tidy
		}
		d, err := DiffExprString(w, eq.x)
		if err != nil {
			return "", false
		}
		if symbolicIsOne(q2) {
			return "-(" + d + ")/(" + w + ")", true
		}
		return "-(" + d + ")/((" + q2 + ")*(" + w + "))", true
	}
	general, ok := of(map[string]string{dsolveConstTwo: "1"})
	if !ok {
		return nonlinearFound{}, false
	}
	found.general, found.where = []string{general}, solved.ValidWhere
	if lost, ok := of(map[string]string{dsolveConst: "1", dsolveConstTwo: "0"}); ok {
		found.singular = []string{lost}
	}
	return found, true
}

// riccatiParticular are solutions of the Riccati equation that are rational, the shortest first, or constant.
func (eq *nonlinearODE) riccatiParticular(slope, q2, middle, last string) []string {
	var out []string
	if zeros, err := parseStandaloneExpr(slope); err == nil {
		if at, ok := eq.at(slope, eq.x, "3/7"); ok {
			if e, err := parseStandaloneExpr(at); err == nil {
				for _, c := range dsolveConstantSolutions(e, eq.dep) {
					if v, ok := eq.at(ast.Format(zeros), eq.dep, c); ok && eq.zero(v) {
						out = append(out, c)
					}
				}
			}
		}
	}
	coefficients := dsolveLinearComponent{coeffs: map[int]ast.Expr{}}
	for i, text := range []string{last, middle, "1"} {
		e, err := parseStandaloneExpr(text)
		if err != nil {
			return out
		}
		coefficients.coeffs[i] = e
	}
	P, Q, R, ok := dsolvePolynomialCoefficients(coefficients, eq.x)
	if !ok {
		return out
	}
	r, p := liouvillianNormal(P, Q, R)
	var rational []string
	for _, h := range liouvillianCase1(r) {
		w := h.logDerivative().add(p.times(halfRat).times(big.NewRat(-1, 1)))
		text := dsolveClean("-("+dsolvePolyQuotientText(w.num, w.den, eq.x)+")/("+q2+")", eq.x)
		if tidy, ok := dsolveTidySum(text, eq.x); ok {
			text = tidy
		}
		rational = append(rational, text)
	}
	slices.SortStableFunc(rational, func(a, b string) int { return len(a) - len(b) })
	return append(out, rational...)
}

// ---- first order: not solved for y' ----

// clairaut solves y = x*y' + g(y'): the lines y = C1*x + g(C1), and their envelope, x + g'(p) = 0.
func (eq *nonlinearODE) clairaut() (nonlinearFound, bool) {
	y, ok := eq.solvedFor(eq.dep)
	if !ok {
		return nonlinearFound{}, false
	}
	g := eq.simple("(" + y + ")-" + eq.x + "*" + eq.p)
	if eq.uses(g, eq.x) || eq.uses(g, eq.dep) {
		return nonlinearFound{}, false
	}
	found := nonlinearFound{class: "clairaut"}
	line, ok := eq.at(g, eq.p, dsolveConst)
	if !ok {
		return nonlinearFound{}, false
	}
	found.general = []string{dsolveConst + "*" + eq.x + " + " + dsolveWrapSumOnly(eq.simple(line))}
	if slope, ok := eq.partial(g, eq.p); ok && !eq.zero(slope) {
		if solved, err := solveEquationRoots(eq.x+" + ("+slope+") = 0", eq.p); err == nil && len(solved.Parameters) == 0 {
			for _, root := range solved.Solutions {
				if s, ok := eq.at(y, eq.p, root); ok {
					found.singular = append(found.singular, eq.simple(s))
				}
			}
		}
	}
	return found, true
}

// slopeBranches solves F(x, y, p) = 0 for p and then each equation y' = f(x, y). The solutions on which two of the branches meet are
// among those of F = F_p = 0; of these and of the constants, those that solve the equation and are not in the family are singular.
func (eq *nonlinearODE) slopeBranches() (nonlinearFound, bool) {
	found := nonlinearFound{class: "first_order_higher_degree"}
	roots, separated := eq.slopeFactors(), false
	if len(roots) == 0 {
		separated = eq.separatedSquare(&found)
	}
	if len(roots) == 0 && !separated {
		solved, err := solveEquationRoots(eq.form+" = 0", eq.p)
		if err != nil || len(solved.Solutions) == 0 || len(solved.Parameters) > 0 {
			return nonlinearFound{}, false
		}
		roots = slices.DeleteFunc(solved.Solutions, holdsImaginaryConstant)
	}
	var implicit []string
	for _, root := range roots {
		if eq.uses(root, eq.p) {
			return nonlinearFound{}, false
		}
		branch, ok := eq.step(eq.dep+"' = "+root, eq.dep, eq.x)
		for _, method := range eq.substitutions(root) {
			if ok {
				break
			}
			var part nonlinearFound
			if part, ok = method(); ok {
				branch = &DSolveSolution{Solutions: part.general, Singular: part.singular, Implicit: part.implicit, ValidWhere: part.where}
			}
		}
		if !ok {
			return nonlinearFound{}, false // a family would be missing
		}
		found.general = append(found.general, branch.Solutions...)
		found.singular = append(found.singular, branch.Singular...)
		found.where = append(found.where, branch.ValidWhere...)
		if branch.Implicit != "" {
			implicit = append(implicit, branch.Implicit)
		}
	}
	if len(implicit) > 0 {
		if len(implicit) != 1 || len(found.general) > 0 {
			return nonlinearFound{}, false // one equation cannot stand for several families
		}
		found.implicit = implicit[0]
	}
	if constants, ok := eq.at(eq.form, eq.p, "0"); ok {
		if e, err := parseStandaloneExpr(dsolveClean(constants, eq.x)); err == nil {
			for _, c := range dsolveConstantSolutions(e, eq.dep) {
				if !eq.uses(c, eq.x) {
					found.singular = append(found.singular, c)
				}
			}
		}
	}
	found.singular = append(found.singular, eq.meetingPoints()...)
	return found, true
}

// slopeFactors are the slopes of an equation that is a product of factors, each of the first degree in p.
func (eq *nonlinearODE) slopeFactors() []string {
	factored, err := FactorExprString(eq.form)
	if err != nil || len(factored.Factors) < 2 {
		return nil
	}
	var out []string
	for _, f := range factored.Factors {
		if !eq.uses(f.Factor, eq.p) {
			continue
		}
		factor := &nonlinearODE{dep: eq.dep, x: eq.x, form: f.Factor}
		slope, ok := factor.solvedFor(eq.p)
		if !ok {
			return nil
		}
		out = append(out, slope)
	}
	return out
}

// separatedSquare solves p^2 = g(x)*h(y) through int(dy/sqrt(h)) = +-int(sqrt(g) dx) + C1. The product of the roots is the root of the
// product up to a sign, and both signs are taken.
func (eq *nonlinearODE) separatedSquare(found *nonlinearFound) bool {
	square := dsolveFreshSymbol(eq.form+eq.p, "s_1")
	e, err := parseStandaloneExpr(eq.form)
	if err != nil {
		return false
	}
	other := &nonlinearODE{dep: eq.dep, x: eq.x, form: ast.Format(mapExprAST(e, func(n ast.Expr) ast.Expr {
		if b, ok := n.(*ast.BinaryExpr); ok && b.Op == ast.BinaryPow && ast.Format(b.Left) == eq.p {
			if r, ok := evalNumericRat(b.Right); ok && r.Cmp(big.NewRat(2, 1)) == 0 {
				return ast.NewVariable(square)
			}
		}
		return n
	}))}
	if other.uses(other.form, eq.p) {
		return false
	}
	value, ok := other.solvedFor(square)
	if !ok {
		return false
	}
	parsed, err := parseStandaloneExpr(value)
	if err != nil {
		return false
	}
	g, h, ok := dsolveSplitSeparable(normalizeStandaloneExpr(parsed, eq.x), eq.x, eq.dep)
	if !ok {
		return false
	}
	if e, err := parseStandaloneExpr(h); err == nil { // 4*y is 4 times y
		if b, ok := e.(*ast.BinaryExpr); ok && b.Op == ast.BinaryMul {
			if c, ok := evalNumericRat(b.Left); ok && c.Sign() > 0 {
				g, h = dsolveClean("("+g+")*"+formatRat(c), eq.x), ast.Format(b.Right)
			}
		}
	}
	left, ok1 := dsolveAntiderivative("1/sqrt("+h+")", eq.dep)
	right, ok2 := dsolveAntiderivative("sqrt("+g+")", eq.x)
	if !ok1 || !ok2 {
		return false
	}
	for _, sign := range []string{"", "-"} {
		solutions, ok := solvedImplicit(left+" = "+sign+"("+right+") + "+dsolveConst, eq.dep)
		if !ok {
			found.general = nil
			return false
		}
		found.general = append(found.general, solutions...)
	}
	return true
}

// holdsImaginaryConstant reports the square root of a negative number.
func holdsImaginaryConstant(text string) bool {
	e, err := parseStandaloneExpr(text)
	found := false
	if err == nil {
		mapExprAST(e, func(n ast.Expr) ast.Expr {
			if call, ok := n.(*ast.CallExpr); ok && call.Callee != nil && call.Callee.Name == "sqrt" && len(call.Args) == 1 {
				if r, ok := evalNumericRat(call.Args[0]); ok && r.Sign() < 0 {
					found = true
				}
			}
			return n
		})
	}
	return found
}

// meetingPoints are the y(x) at which a quadratic equation in p has one root.
func (eq *nonlinearODE) meetingPoints() []string {
	first, ok1 := eq.partial(eq.form, eq.p)
	second, ok2 := eq.partial(first, eq.p)
	if !ok1 || !ok2 || eq.uses(second, eq.p) || eq.zero(second) {
		return nil
	}
	b, ok1 := eq.at(first, eq.p, "0")
	c, ok2 := eq.at(eq.form, eq.p, "0")
	if !ok1 || !ok2 {
		return nil
	}
	solved, err := solveEquationRoots(dsolveClean("("+b+")^2-2*("+second+")*("+c+")", eq.x)+" = 0", eq.dep)
	if err != nil || len(solved.Parameters) > 0 {
		return nil
	}
	var out []string
	for _, s := range solved.Solutions {
		if !eq.uses(s, eq.dep) {
			out = append(out, eq.simple(s))
		}
	}
	return out
}

// ---- the check ----

// finish applies the conditions, puts every solution into the original equation, and leaves out what is there twice.
func (eq *nonlinearODE) finish(found nonlinearFound) (*DSolveSolution, error) {
	out := &DSolveSolution{Type: found.class, Order: eq.order, ValidWhere: slices.Compact(found.where)}
	var last error = errors.New("no solution was confirmed")
	var families []string
	for _, general := range found.general {
		if len(dsolveConstantsOf(general)) != eq.order {
			continue
		}
		if err := dsolveCheckIndependent(general, eq.x, eq.order); err != nil {
			last = err
			continue
		}
		text, err := eq.confirmed(general, nil)
		if err != nil {
			last = err
			continue
		}
		if renamed, err := eq.confirmed(dsolveRenamedConstantOf(text, dsolveConst, eq.x), nil); err == nil && len(renamed) < len(text) &&
			dsolveCheckIndependent(renamed, eq.x, eq.order) == nil {
			text = renamed
		}
		if slices.ContainsFunc(families, func(f string) bool { return eq.sameFamily(f, text) }) {
			continue
		}
		families = append(families, text)
		if len(eq.conditions) == 0 {
			out.Solutions = append(out.Solutions, text)
			continue
		}
		if len(eq.conditions) != 1 || eq.order != 1 {
			last = fmt.Errorf("the general solution has %d arbitrary constant(s) and %d condition(s) were given", eq.order, len(eq.conditions))
			continue
		}
		applied, err := dsolveApplyConditions(text, []string{dsolveConst}, eq.conditions, eq.x, false)
		if err != nil {
			last = err
			continue
		}
		for _, s := range applied {
			if s, err := eq.confirmed(s, eq.conditions); err != nil {
				last = err
			} else if !slices.ContainsFunc(out.Solutions, func(o string) bool { return eq.zero("(" + o + ")-(" + s + ")") }) {
				out.Solutions = append(out.Solutions, s)
			}
		}
	}
	if found.implicit != "" && len(families) == 0 {
		implicit, err := dsolveImplicitSolution(eq.residual, eq.dep, eq.x, found.implicit, eq.conditions)
		if err != nil {
			last = err
		} else {
			out.Implicit = implicit
		}
	}
	for _, s := range found.singular {
		text, err := eq.confirmed(s, eq.conditions)
		if err != nil || slices.ContainsFunc(append(slices.Clone(out.Solutions), out.Singular...), func(o string) bool { return eq.zero("(" + o + ")-(" + text + ")") }) {
			continue
		}
		switch {
		case len(eq.conditions) > 0:
			out.Solutions = append(out.Solutions, text)
		case !slices.ContainsFunc(families, func(f string) bool { return eq.inFamily(f, text) }):
			out.Singular = append(out.Singular, text)
		}
	}
	if len(out.Solutions) == 0 && out.Implicit == "" {
		return nil, last
	}
	if len(out.Solutions) > 0 {
		out.Implicit = ""
	}
	if len(eq.conditions) == 0 {
		out.Constants = []string{dsolveConst}
	}
	return out, nil
}

// confirmed is the first form of a solution that passes the check.
func (eq *nonlinearODE) confirmed(solution string, conditions []ODECondition) (string, error) {
	if e, err := parseStandaloneExpr(solution); err == nil {
		e = mapExprAST(dsolveFoldConstants(e), func(n ast.Expr) ast.Expr { // C/exp(-v) is C*exp(v)
			if b, ok := n.(*ast.BinaryExpr); ok && b.Op == ast.BinaryDiv {
				if call, ok := b.Right.(*ast.CallExpr); ok && call.Callee != nil && call.Callee.Name == "exp" && len(call.Args) == 1 {
					if up := eq.simple("-(" + ast.Format(call.Args[0]) + ")"); !strings.HasPrefix(up, "-") {
						if exponent, err := parseStandaloneExpr(up); err == nil {
							return ast.NewMul(b.Left, ast.NewCall("exp", exponent))
						}
					}
				}
			}
			return n
		})
		solution = ast.Format(rewriteNeutralElements(e))
	}
	forms := dsolveDisplayForms(solution, eq.x)
	if tidy, ok := dsolveTidySum(solution, eq.x); ok {
		if forms = append(forms, tidy); !dsolveNeedsTidying(solution, eq.x) {
			forms = append(forms, solution)
		}
		slices.SortStableFunc(forms, func(a, b string) int {
			return len(strings.ReplaceAll(a, " ", "")) - len(strings.ReplaceAll(b, " ", ""))
		})
	}
	var last error
	for _, form := range append(forms, solution) {
		if last = dsolveCheckSolution(eq.residual, eq.dep, eq.x, form, conditions); last == nil {
			return form, nil
		}
	}
	return "", last
}

// sameFamily compares two families whose constants may have the other sign, or differ by half a period.
func (eq *nonlinearODE) sameFamily(a, b string) bool {
	if eq.zero("(" + a + ")-(" + b + ")") {
		return true
	}
	if other, ok := eq.at(b, dsolveConstTwo, "-"+dsolveConstTwo); ok && eq.zero("("+a+")-("+other+")") {
		return true
	}
	values := []string{"-" + dsolveConst}
	if strings.Contains(b, "sin(") || strings.Contains(b, "cos(") {
		values = append(values, dsolveConst+"+pi", "pi-"+dsolveConst)
	}
	return slices.ContainsFunc(values, func(c string) bool {
		turned, ok := eq.at(b, dsolveConst, c)
		return ok && eq.zero("("+a+")-("+turned+")")
	})
}

// inFamily reports that a value of the constant gives the solution. What is not decided counts as outside: the solution is then
// listed beside the family.
func (eq *nonlinearODE) inFamily(family, solution string) bool {
	if len(dsolveConstantsOf(family)) != 1 || len(dsolveConstantsOf(solution)) != 0 {
		return false
	}
	for _, x := range []string{"1", "2"} {
		at, ok := eq.at("("+family+")-("+solution+")", eq.x, x)
		if !ok {
			continue
		}
		solved, err := solveEquationRoots(at+" = 0", dsolveConst)
		if err != nil || len(solved.Parameters) > 0 {
			continue
		}
		for _, c := range solved.Solutions {
			if member, ok := eq.at(family, dsolveConst, c); ok && eq.zero("("+member+")-("+solution+")") {
				return true
			}
		}
		return false
	}
	return false
}
