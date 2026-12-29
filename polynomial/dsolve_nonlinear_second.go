package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"math/cmplx"
	"slices"
	"strings"

	"ferratica/ast"
)

// Nonlinear equations of the second order, y'' = H, in which y or x does not occur.
//
// Without y, p = y' solves the first-order equation p' = H(x, p), and y is its integral. Without x, p as a function of y has
// y'' = p*dp/dy, so that dp/dy = H(y, p)/p, and y' = p(y) is separable. k is the constant of the first step; it is C1 in the
// answer.

func (eq *nonlinearODE) second() (*DSolveSolution, error) {
	H, ok := eq.solvedFor(eq.q)
	if !ok {
		return nil, errNotNonlinear
	}
	var last error = errNotNonlinear
	if !eq.uses(H, eq.dep) {
		if out, err := eq.withoutFunction(H); err == nil {
			return out, nil
		} else if !errors.Is(err, errNotNonlinear) {
			last = err
		}
	}
	if !eq.uses(H, eq.x) {
		if out, err := eq.withoutVariable(H); err == nil {
			return out, nil
		} else if !errors.Is(err, errNotNonlinear) {
			last = err
		}
	}
	return nil, last
}

// asK writes k for the constant of the first step.
func (eq *nonlinearODE) asK(text string) (string, bool) {
	return eq.at(powersOfLogarithms(text), dsolveConst, eq.k)
}

// powersOfLogarithms writes exp(r*C1 + s*log(u) + v) as C1*u^s*exp(v) where it holds the only C1; the constant is a new one.
func powersOfLogarithms(text string) string {
	e, err := parseStandaloneExpr(text)
	if err != nil || countSymbol(e, dsolveConst) != 1 {
		return text
	}
	return ast.Format(mapExprAST(e, func(n ast.Expr) ast.Expr {
		call, ok := n.(*ast.CallExpr)
		if !ok || call.Callee == nil || call.Callee.Name != "exp" || len(call.Args) != 1 || countSymbol(n, dsolveConst) != 1 {
			return n
		}
		product := ast.Expr(ast.NewVariable(dsolveConst))
		for _, term := range dsolveAdditiveTermsAST(call.Args[0]) {
			if countSymbol(term, dsolveConst) == 1 {
				if p, q, ok := affineInSymbol(term, dsolveConst); !ok || !symbolicIsZero(ast.Format(q)) {
					return n
				} else if _, ok := evalNumericRat(p); !ok {
					return n
				}
				continue
			}
			if power, base, ok := multipleOfLogarithm(term); ok {
				product = ast.NewMul(product, ast.NewPower(base, power))
				continue
			}
			product = ast.NewMul(product, ast.NewCall("exp", term))
		}
		return product
	}))
}

// multipleOfLogarithm reads r*log(u) with a number r.
func multipleOfLogarithm(e ast.Expr) (power, base ast.Expr, ok bool) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			power, base, ok = multipleOfLogarithm(n.Expr)
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: power}, base, ok
		}
	case *ast.CallExpr:
		if n.Callee != nil && n.Callee.Name == "log" && len(n.Args) == 1 {
			return ast.NewInteger(big.NewInt(1)), n.Args[0], true
		}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryMul {
			if _, number := evalNumericRat(n.Left); number {
				if power, base, ok = multipleOfLogarithm(n.Right); ok {
					return ast.NewMul(n.Left, power), base, true
				}
			}
		}
	}
	return nil, nil, false
}

// named gives the constants of the second step and of the first the names C2 and C1.
func (eq *nonlinearODE) named(text string) (string, bool) {
	return eq.with(text, map[string]string{dsolveConst: dsolveConstTwo, eq.k: dsolveConst})
}

// initialValues are x0, y(x0) and y'(x0) from the two conditions.
func (eq *nonlinearODE) initialValues() (x0, y0, p0 string, err error) {
	if len(eq.conditions) == 0 {
		return "", "", "", nil
	}
	if len(eq.conditions) != 2 {
		return "", "", "", fmt.Errorf("the general solution has 2 arbitrary constants and %d condition(s) were given", len(eq.conditions))
	}
	a, b := eq.conditions[0], eq.conditions[1]
	if a.Order > b.Order {
		a, b = b, a
	}
	if a.Order != 0 || b.Order != 1 || !eq.zero("("+a.Point+")-("+b.Point+")") {
		return "", "", "", fmt.Errorf("a nonlinear equation of the second order takes the values of %s and %s' at one place", eq.dep, eq.dep)
	}
	return a.Point, a.Value, b.Value, nil
}

// withoutFunction integrates y' = p(x).
func (eq *nonlinearODE) withoutFunction(H string) (*DSolveSolution, error) {
	x0, y0, p0, err := eq.initialValues()
	if err != nil {
		return nil, err
	}
	const class = "second_order_missing_function"
	found := nonlinearFound{class: class}
	if x0 != "" {
		first, err := dsolveExplicitString(eq.p+"' = "+H, eq.p, eq.x, []ODECondition{{0, x0, p0}})
		if err != nil {
			return nil, err
		}
		for _, p := range first.Solutions {
			integral, ok := dsolveAntiderivative(p, eq.x)
			if !ok {
				return nil, fmt.Errorf("%s: %s' = %s was found, but no closed form for its integral", class, eq.dep, p)
			}
			integral = eq.realLogarithms(integral, x0)
			at, ok := eq.at(integral, eq.x, x0)
			if !ok {
				continue
			}
			found.general = append(found.general, "("+integral+")-("+at+")+("+y0+")")
		}
		return eq.finishSecond(found)
	}
	first, ok := eq.step(eq.p+"' = "+H, eq.p, eq.x)
	if !ok {
		return nil, errNotNonlinear
	}
	found.where = first.ValidWhere
	missing := ""
	for _, p := range first.Solutions {
		slope, ok := eq.asK(p)
		if !ok {
			continue
		}
		integral, ok := dsolveAntiderivative(slope, eq.x)
		if !ok {
			missing = p
			continue
		}
		if general, ok := eq.named("(" + integral + ")+" + dsolveConst); ok {
			found.general = append(found.general, general)
		}
	}
	for _, p := range first.Singular {
		if integral, ok := dsolveAntiderivative(p, eq.x); ok || eq.zero(p) {
			if eq.zero(p) {
				integral = "0"
			}
			found.singular = append(found.singular, "("+integral+")+"+dsolveConst)
		}
	}
	if missing != "" {
		return nil, &DSolveFirstIntegral{Integral: eq.dep + "' = " + missing, Class: class, Order: 2}
	}
	if first.Implicit != "" {
		if relation, ok := eq.inImplicit(first.Implicit, map[string]string{eq.p: eq.p}); ok {
			return nil, eq.firstIntegral(class, relation, H)
		}
	}
	return eq.finishSecond(found)
}

// realLogarithms writes log(-u) for a log(u) with u < 0 at x0, which changes the integral by a constant.
func (eq *nonlinearODE) realLogarithms(integral, x0 string) string {
	e, err := parseStandaloneExpr(integral)
	if err != nil {
		return integral
	}
	return ast.Format(mapExprAST(e, func(n ast.Expr) ast.Expr {
		call, ok := n.(*ast.CallExpr)
		if !ok || call.Callee == nil || call.Callee.Name != "log" || len(call.Args) != 1 {
			return n
		}
		at, ok := eq.at(ast.Format(call.Args[0]), eq.x, x0)
		if !ok {
			return n
		}
		if v, ok := dsolveNumericValue(at, eq.x, map[string]complex128{}); ok && imag(v) == 0 && real(v) < 0 {
			return ast.NewLog(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: call.Args[0]})
		}
		return n
	}))
}

// withoutVariable solves dp/dy = H(y, p)/p and then y' = p(y).
func (eq *nonlinearODE) withoutVariable(H string) (*DSolveSolution, error) {
	x0, y0, p0, err := eq.initialValues()
	if err != nil {
		return nil, err
	}
	const class = "second_order_missing_variable"
	right, err := symbolicDiv(H, eq.p)
	if err != nil {
		return nil, errNotNonlinear
	}
	right = eq.simple(right)
	first, ok := eq.step(eq.p+"' = "+right, eq.p, eq.dep)
	energy := ""
	if !eq.uses(H, eq.p) {
		if potential, ok := dsolveAntiderivative(H, eq.dep); ok {
			energy = "1/2*" + eq.p + "^2-(" + potential + ") = " + dsolveConst
		}
	}
	if !ok {
		if energy != "" {
			return nil, eq.firstIntegral(class, energy, H)
		}
		return nil, errNotNonlinear
	}
	found := nonlinearFound{class: class}
	if at, ok := eq.at(H, eq.p, "0"); ok && eq.zero(at) {
		found.singular = append(found.singular, dsolveConst) // y'' = 0 where y' = 0
	}
	var missing string
	for _, p := range first.Solutions {
		slope, ok := eq.asK(p)
		if !ok {
			continue
		}
		if x0 != "" {
			values, err := eq.throughPoint(slope, x0, y0, p0)
			if err != nil {
				missing = p
				continue
			}
			found.general = append(found.general, values...)
			continue
		}
		if forms := eq.quadraticSlope(slope); forms != nil {
			found.general = append(found.general, forms...)
			continue
		}
		solved, ok := eq.step(eq.dep+"' = "+slope, eq.dep, eq.x)
		if !ok || len(solved.Solutions) == 0 {
			missing = p
			continue
		}
		for _, s := range solved.Solutions {
			if s, ok := eq.named(s); ok {
				found.general = append(found.general, eq.absorbed(s))
			}
		}
		found.where = append(found.where, solved.ValidWhere...)
	}
	if first.Implicit != "" || missing != "" || len(first.Solutions) == 0 {
		switch {
		case energy != "":
			return nil, eq.firstIntegral(class, energy, H)
		case missing != "":
			return nil, &DSolveFirstIntegral{Integral: eq.dep + "' = " + missing, Class: class, Order: 2}
		case first.Implicit != "":
			return nil, eq.firstIntegral(class, first.Implicit, H)
		}
		return nil, errNotNonlinear
	}
	out, err := eq.finishSecond(found)
	if err != nil && energy != "" {
		return nil, eq.firstIntegral(class, energy, H)
	}
	return out, err
}

// throughPoint solves y' = p(y; k), y(x0) = y0 for the k with p(y0; k) = p0.
func (eq *nonlinearODE) throughPoint(slope, x0, y0, p0 string) ([]string, error) {
	at, ok := eq.at(slope, eq.dep, y0)
	if !ok {
		return nil, errNotNonlinear
	}
	solved, err := solveEquationRoots("("+at+")^2 = ("+p0+")^2", eq.k)
	if err != nil {
		return nil, err
	}
	var out []string
	for _, k := range solved.Solutions {
		fixed, ok := eq.at(slope, eq.k, k)
		if !ok {
			continue
		}
		equation := eq.dep + "' = " + eq.simple(fixed)
		if s, err := dsolveExplicitString(equation, eq.dep, eq.x, []ODECondition{{0, x0, y0}}); err == nil {
			out = append(out, s.Solutions...)
		}
		general, ok := eq.step(equation, eq.dep, eq.x)
		if !ok || len(general.Solutions) == 0 {
			if general, ok = eq.step(eq.dep+"'^2 = "+eq.simple("("+fixed+")^2"), eq.dep, eq.x); !ok {
				continue
			}
		}
		for _, s := range general.Solutions {
			if applied, err := dsolveApplyConditions(s, []string{dsolveConst}, []ODECondition{{0, x0, y0}}, eq.x, false); err == nil {
				out = append(out, applied...)
			}
		}
	}
	if len(out) == 0 {
		return nil, errNotNonlinear
	}
	return out, nil
}

// quadraticSlope solves y' = a*y^2 + b*y + c with the constant k in c alone, to which c is affine: w = a*y + b/2 has w' = w^2 + s with
// s = a*c - b^2/4, and s takes every value. It is C1^2, 0 or -C1^2, with w a tangent, -1/(x + C2), or a hyperbolic tangent or
// cotangent.
func (eq *nonlinearODE) quadraticSlope(slope string) []string {
	first, ok1 := eq.partial(slope, eq.dep)
	if !ok1 {
		return nil
	}
	second, ok2 := eq.partial(first, eq.dep)
	b, ok3 := eq.at(first, eq.dep, "0")
	byK, ok4 := eq.partial(slope, eq.k)
	if !ok2 || !ok3 || !ok4 || eq.uses(second, eq.dep) || eq.uses(second, eq.k) || eq.uses(b, eq.k) || eq.zero(second) ||
		eq.zero(byK) || eq.uses(byK, eq.k) || eq.uses(byK, eq.dep) {
		return nil
	}
	b = eq.simple(b)
	a := eq.simple("(" + second + ")/2")
	angle := "(" + dsolveConst + "*" + eq.x + "+" + dsolveConstTwo + ")"
	var out []string
	for _, w := range []string{dsolveConst + "*tan" + angle, "-1/(" + eq.x + "+" + dsolveConstTwo + ")", "-" + dsolveConst + "*tanh" + angle, "-" + dsolveConst + "*coth" + angle} {
		if !symbolicIsOne(a) {
			w = "(" + eq.simple("1/("+a+")") + ")*(" + w + ")"
		}
		if !eq.zero(b) {
			w += " + (" + eq.simple("-("+b+")/(2*("+a+"))") + ")"
		}
		if tidy, ok := dsolveTidySum(w, eq.x); ok {
			w = tidy
		}
		out = append(out, w)
	}
	return out
}

// absorbed writes C for a constant times C, or C plus a constant, where C2 and then C1 occur once.
func (eq *nonlinearODE) absorbed(text string) string {
	for _, c := range []string{dsolveConstTwo, dsolveConst} {
		renamed := dsolveRenamedConstantOf(text, c, eq.x)
		if eq.valid(renamed) {
			text = renamed
		}
	}
	return text
}

func (eq *nonlinearODE) valid(text string) bool {
	return len(dsolveConstantsOf(text)) == 2 && dsolveCheckIndependent(text, eq.x, 2) == nil &&
		dsolveCheckSolution(eq.residual, eq.dep, eq.x, text, nil) == nil
}

// finishSecond checks the solutions with two constants, or those that satisfy the conditions.
func (eq *nonlinearODE) finishSecond(found nonlinearFound) (*DSolveSolution, error) {
	out := &DSolveSolution{Type: found.class, Order: 2, ValidWhere: slices.Compact(found.where)}
	var last error = errors.New("no solution was confirmed")
	add := func(list *[]string, text string) {
		confirmed, err := eq.confirmed(text, eq.conditions)
		if err != nil {
			last = err
			return
		}
		for _, o := range append(slices.Clone(out.Solutions), out.Singular...) {
			if eq.sameFamily(o, confirmed) {
				return
			}
		}
		*list = append(*list, confirmed)
	}
	for _, general := range found.general {
		constants := len(dsolveConstantsOf(general))
		switch {
		case len(eq.conditions) > 0 && constants > 0:
			continue
		case len(eq.conditions) > 0:
			add(&out.Solutions, general)
		case constants == 2:
			if err := dsolveCheckIndependent(general, eq.x, 2); err != nil {
				last = err
				continue
			}
			add(&out.Solutions, general)
		case constants == 1: // the case between two families
			add(&out.Singular, general)
		}
	}
	if len(eq.conditions) == 0 {
		for _, s := range found.singular {
			if s != dsolveConst || !slices.ContainsFunc(out.Solutions, eq.holdsConstants) {
				add(&out.Singular, s)
			}
		}
	} else if _, y0, p0, err := eq.initialValues(); err == nil && len(found.singular) > 0 && eq.zero(p0) {
		add(&out.Solutions, y0)
	}
	if len(out.Solutions) == 0 {
		return nil, fmt.Errorf("%s: %w", found.class, last)
	}
	if len(eq.conditions) == 0 {
		out.Constants = []string{dsolveConst, dsolveConstTwo}
	}
	return out, nil
}

// holdsConstants reports that the family has the constant solutions: one of its constants is 0 there, and the other gives the value.
func (eq *nonlinearODE) holdsConstants(family string) bool {
	for _, c := range []string{dsolveConst, dsolveConstTwo} {
		if at, ok := eq.at(family, c, "0"); ok {
			if at = eq.simple(at); !eq.uses(at, eq.x) && len(dsolveConstantsOf(at)) == 1 {
				return true
			}
		}
	}
	return false
}

// firstIntegral is the relation between y, p and x with the constant on its right side, once it is confirmed: its derivative along
// a solution, G_x + p*G_y + H*G_p, is 0.
func (eq *nonlinearODE) firstIntegral(class, relation, H string) error {
	left, right, ok := splitTopLevelEquality(relation)
	if !ok {
		return errNotNonlinear
	}
	rest, ok := eq.at(right, dsolveConst, "0")
	if !ok || !dsolveEvaluable(relation) {
		return errNotNonlinear
	}
	G := "(" + left + ")-(" + rest + ")"
	total := ""
	for symbol, factor := range map[string]string{eq.x: "1", eq.dep: eq.p, eq.p: H} {
		d, err := DiffExprString(G, symbol)
		if err != nil {
			return errNotNonlinear
		}
		total += "+(" + d + ")*(" + factor + ")"
	}
	total = strings.TrimPrefix(total, "+")
	point := dsolveGenericBindings(eq.x, total)
	checked := 0
	for _, at := range [][3]complex128{{0.37, 0.61, 0.83}, {1.13, -0.42, 1.31}, {2.41, 1.31, -0.77}, {-0.83, 0.27, 2.1}, {0.77, 2.3, 0.4}} {
		point[eq.x], point[eq.dep], point[eq.p] = at[0], at[1], at[2]
		v, ok := dsolveNumericValue(total, eq.x, point)
		if !ok || cmplx.IsNaN(v) || cmplx.IsInf(v) {
			continue
		}
		if cmplx.Abs(v) > 1e-8 {
			return errNotNonlinear
		}
		checked++
	}
	if checked < 2 {
		return errNotNonlinear
	}
	text := dsolveTidySide(G, eq.x)
	return &DSolveFirstIntegral{Integral: strings.ReplaceAll(text, eq.p, eq.dep+"'") + " = " + dsolveConst, Class: class, Order: 2}
}
