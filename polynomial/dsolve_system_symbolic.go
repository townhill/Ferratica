package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"slices"
	"sort"
	"strings"

	"ferratica/ast"
)

// First-order linear systems x' = A*x + b(t) with symbols among the entries of A or in b.
//
// The fundamental matrix is X(t) = exp(t*A), the solution of X' = A*X with X(0) = I
// (Coddington-Levinson Ch. 3, Theorem 4.1, p. 75). Its Laplace transform is (s*I - A)^-1, since the
// transform of X' is s*L[X] - I, so its entries are the inverse transforms of adj(s*I - A)/p(s),
// p the characteristic polynomial (laplace_inverse_symbolic.go). This covers different and repeated
// eigenvalues alike, and the arbitrary constants are the values of the functions at 0.
//
// A particular solution is the part of (s*I - A)^-1*B(s) that belongs to the poles of B = L[b]. The
// rest belongs to poles of 1/p only; writing (s*I - A)*(part) - B = -(s*I - A)*(rest), the two
// sides have no pole in common, so both are constant in s and the part solves the system with some
// initial value.
//
// X' = A*X, X(0) = I and x_p' = A*x_p + b are checked exactly over Q(symbols); the printed solutions
// are then substituted into the equations as they were entered (dsolveSystemCheck).
//
// The symbols stand for real numbers. Where a pair of eigenvalues is real or complex depending on
// them, the assumptions decide between hyperbolic and circular functions. When they do not, the
// answer is written for one sign and Conditions says which.

const dsSymbolicOnePoint = "the conditions of a system with symbols must all be at the same point"

func dsolveSymbolicSystem(system *dsSystemEquations, variable string, conditions []string, first error) (*DSolveSystemSolution, error) {
	var out *DSolveSystemSolution
	read := false // the system is of the kind solved here: later reasons are about it
	var stop error
	s := &dsSymbolicSystem{system: system, variable: variable, n: len(system.names)}
	why, ok := dfTry(func() {
		if stop = s.read(); stop != nil {
			return
		}
		read = true
		out, stop = s.solve(conditions)
	})
	switch {
	case !read && s.forced != "" && !strings.HasPrefix(first.Error(), "the forcing term"):
		return nil, errors.New(s.forced)
	case !read, !s.confirmed && (!ok || stop != nil) && !s.symbols():
		return nil, first
	case !ok:
		return nil, errors.New(why)
	case stop != nil:
		return nil, stop
	}
	return out, nil
}

type dsSymbolicSystem struct {
	*ilField
	system   *dsSystemEquations
	variable string
	n        int
	a        [][]ilFrac
	b        []ilFrac // the transforms of the forcing terms
	det      ilFrac   // of the matrix of the coefficients of the derivatives
	// confirmed says that the matrix exponential was found, so a later reason is about the rest.
	confirmed bool
	forced    string // while a forcing term is read: the reason if it cannot be
}

// symbols reports whether the equations hold a symbol besides the functions and their variable.
func (s *dsSymbolicSystem) symbols() bool {
	for _, e := range s.system.flat {
		names, _, err := ExprSymbolsString(ast.Format(e))
		if err != nil {
			return true
		}
		for _, name := range names {
			_, constant := IsBuiltinConstantName(name)
			if !constant && name != s.variable && !containsString(s.system.values, name) && !containsString(s.system.derivatives, name) {
				return true
			}
		}
	}
	return false
}

// read extracts M*x' + N*x + g = 0 and computes A = -M^-1*N and the transform of b = -M^-1*g.
func (s *dsSymbolicSystem) read() error {
	all := s.variable
	for _, e := range s.system.flat {
		all += " " + ast.Format(e)
	}
	s.ilField = newIlField(newPwEnv(), dsolveFreshSymbol(all, "r"))
	n := s.n
	m, nn, g := make([][]ilFrac, n), make([][]ilFrac, n), make([]ilFrac, n)
	for i, flat := range s.system.flat {
		free := s.system.at(i, "")
		linear := ast.Expr(cloneExprAST(free))
		coefficient := func(symbol string) (ilFrac, bool) {
			difference := &ast.BinaryExpr{Op: ast.BinarySub, Left: s.system.at(i, symbol), Right: cloneExprAST(free)}
			text, err := spExpandedText(difference)
			if err != nil {
				return ilFrac{}, false
			}
			e, err := parseStandaloneExpr(text)
			if err != nil || containsVariable(e, s.variable) {
				e, err = parseStandaloneExpr(simplifyStandaloneFormattedExpr(difference, s.variable))
			}
			if err != nil || containsVariable(e, s.variable) {
				return ilFrac{}, false
			}
			linear = &ast.BinaryExpr{Op: ast.BinaryAdd, Left: linear, Right: &ast.BinaryExpr{Op: ast.BinaryMul, Left: e, Right: &ast.Symbol{Name: symbol}}}
			return s.constant(e), true
		}
		m[i], nn[i] = make([]ilFrac, n), make([]ilFrac, n)
		for j := range n {
			var ok, okValue bool
			m[i][j], ok = coefficient(s.system.derivatives[j])
			nn[i][j], okValue = coefficient(s.system.values[j])
			if !ok || !okValue {
				return errors.New("not constant")
			}
		}
		rest := &ast.BinaryExpr{Op: ast.BinarySub, Left: flat, Right: linear}
		if text, err := spExpandedText(rest); (err != nil || text != "0") && !dsolveExprIsZero(simplifyStandaloneFormattedExpr(rest, s.variable), s.variable) {
			return errors.New("not linear")
		}
		shown, err := spExpandedText(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: free})
		if err != nil {
			return err
		}
		s.forced = fmt.Sprintf("the forcing term %s of equation %d is not a sum of polynomials times exponentials, sines and cosines: other forcing terms are not solved for systems", shown, i+1)
		g[i] = s.forcing(free)
		s.forced = ""
	}
	s.det = s.determinant(m)
	if s.det.isZero() {
		return errors.New("singular")
	}
	inverse := s.adjugate(m)
	s.a, s.b = make([][]ilFrac, n), make([]ilFrac, n)
	for i := range n {
		s.a[i], s.b[i] = make([]ilFrac, n), s.int(0)
		for j := range n {
			s.a[i][j] = s.int(0)
		}
		for l := range n {
			entry := s.neg(s.div(inverse[i][l], s.det))
			for j := range n {
				s.a[i][j] = s.add(s.a[i][j], s.mul(entry, nn[l][j]))
			}
			s.b[i] = s.add(s.b[i], s.mul(entry, g[l]))
		}
	}
	return nil
}

// forcing is the Laplace transform of a term without the unknown functions.
func (s *dsSymbolicSystem) forcing(e ast.Expr) ilFrac {
	if !containsVariable(e, s.variable) {
		return s.div(s.constant(e), s.name(s.sName, true))
	}
	s.rememberConstants(e)
	given := s.given
	defer func() { s.given = given }() // the divisions in the transform are not those of the input
	// Term by term, without the constant factors.
	g := newSpGens()
	sum, err := spFromAST(s.splitPhases(e), g, true)
	if err != nil {
		s.env.fail(err.Error())
	}
	total := s.int(0)
	for _, t := range sum.sortedTerms(g.generatorRank()) {
		c := s.rat(new(big.Rat).SetFrac(t.coeff, sum.den))
		var factors []string
		for x, gi := range t.idx {
			name, err := parseStandaloneExpr(g.names[gi])
			if err != nil {
				s.env.fail(err.Error())
			}
			power := t.exp[x]
			if g.inverse[gi] {
				power = -power
			}
			if containsVariable(name, s.variable) {
				factor := "(" + g.names[gi] + ")"
				if power != 1 {
					factor += fmt.Sprintf("^(%d)", power)
				}
				factors = append(factors, factor)
			} else {
				c = s.mul(c, s.pow(s.constant(name), power))
			}
		}
		if len(factors) == 0 {
			total = s.add(total, s.div(c, s.name(s.sName, true)))
			continue
		}
		function, err := parseStandaloneExpr(strings.Join(factors, "*"))
		if err != nil {
			s.env.fail(err.Error())
		}
		total = s.add(total, s.mul(c, s.transformOf(function)))
	}
	return total
}

// transformOf is the transform of a function of t, which must be a proper rational function.
func (s *dsSymbolicSystem) transformOf(function ast.Expr) ilFrac {
	text, err := LaplaceString(ast.Format(function), s.variable, s.sName)
	if err != nil {
		// Products of sines and cosines with rational rates, such as sin(t)^2, become sums.
		if sum, ok := dsExpPolyFromAST(function, s.variable); ok {
			if shown, ok := sum.realString(s.variable); ok && shown != ast.Format(function) {
				if e, parseErr := parseStandaloneExpr(shown); parseErr == nil && isSumAST(e) {
					return s.forcing(e)
				}
			}
		}
		s.env.fail(err.Error())
	}
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		s.env.fail(err.Error())
	}
	parts := s.ilField.read(parsed)
	if len(parts) != 1 || !parts[0].delay.isZero() || s.degree(parts[0].r.num) >= max(1, s.degree(parts[0].r.den)) {
		s.env.fail(s.forced)
	}
	return parts[0].r
}

// splitPhases writes the sine and cosine of a sum with a part p free of t by the addition theorems:
// sin(u + p) = sin(u)*cos(p) + cos(u)*sin(p).
func (s *dsSymbolicSystem) splitPhases(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: s.splitPhases(n.Expr)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: s.splitPhases(n.Left), Right: s.splitPhases(n.Right)}
	case *ast.CallExpr:
		if n.Callee == nil || n.Callee.Name != "sin" && n.Callee.Name != "cos" || len(n.Args) != 1 {
			return e
		}
		expanded, err := spExpandedText(n.Args[0])
		if err != nil {
			return e
		}
		arg, err := parseStandaloneExpr(expanded)
		if err != nil {
			return e
		}
		zero := &ast.NumberLiteral{Value: new(big.Rat)}
		phase := substituteSymbolAST(cloneExprAST(arg), s.variable, zero)
		moving, err := spExpandedText(&ast.BinaryExpr{Op: ast.BinarySub, Left: arg, Right: phase})
		if err != nil {
			return e
		}
		fixed, err := spExpandedText(phase)
		if err != nil || fixed == "0" || moving == "0" {
			return e
		}
		text := "sin(%[1]s)*cos(%[2]s) + cos(%[1]s)*sin(%[2]s)"
		if n.Callee.Name == "cos" {
			text = "cos(%[1]s)*cos(%[2]s) - sin(%[1]s)*sin(%[2]s)"
		}
		if out, err := parseStandaloneExpr(fmt.Sprintf(text, moving, fixed)); err == nil {
			return out
		}
	}
	return e
}

func isSumAST(e ast.Expr) bool {
	n, ok := e.(*ast.BinaryExpr)
	return ok && (n.Op == ast.BinaryAdd || n.Op == ast.BinarySub)
}

// rememberConstants remembers the constant divisors in e: they are not zero.
func (s *dsSymbolicSystem) rememberConstants(e ast.Expr) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		s.rememberConstants(n.Expr)
	case *ast.BinaryExpr:
		if !containsVariable(e, s.variable) {
			s.constant(e)
			return
		}
		s.rememberConstants(n.Left)
		s.rememberConstants(n.Right)
		if n.Op == ast.BinaryDiv && !containsVariable(n.Right, s.variable) {
			if d := s.constant(n.Right); !d.isZero() {
				s.remember(d.num)
			}
		}
	case *ast.CallExpr:
		for _, arg := range n.Args {
			s.rememberConstants(arg)
		}
	}
}

func (k *ilField) determinant(m [][]ilFrac) ilFrac {
	if len(m) == 0 {
		return k.int(1)
	}
	total := k.int(0)
	for j := range m {
		if m[0][j].isZero() {
			continue
		}
		term := k.mul(m[0][j], k.determinant(ilMinor(m, 0, j)))
		if j%2 == 1 {
			term = k.neg(term)
		}
		total = k.add(total, term)
	}
	return total
}

func ilMinor(m [][]ilFrac, row, column int) [][]ilFrac {
	var out [][]ilFrac
	for i := range m {
		if i != row {
			out = append(out, slices.Delete(slices.Clone(m[i]), column, column+1))
		}
	}
	return out
}

func (k *ilField) adjugate(m [][]ilFrac) [][]ilFrac {
	out := make([][]ilFrac, len(m))
	for i := range m {
		out[i] = make([]ilFrac, len(m))
		for j := range m {
			out[i][j] = k.determinant(ilMinor(m, j, i))
			if (i+j)%2 == 1 {
				out[i][j] = k.neg(out[i][j])
			}
		}
	}
	return out
}

// rememberBlocks finds the factors of the characteristic polynomial that belong to the groups of
// functions that depend on one another: the determinant is the product of theirs.
func (s *dsSymbolicSystem) rememberBlocks(m [][]ilFrac) {
	reach := make([][]bool, s.n)
	for i := range reach {
		reach[i] = make([]bool, s.n)
		for j := range reach[i] {
			reach[i][j] = i == j || !s.a[i][j].isZero()
		}
	}
	for l := range s.n {
		for i := range s.n {
			for j := range s.n {
				reach[i][j] = reach[i][j] || reach[i][l] && reach[l][j]
			}
		}
	}
	done := make([]bool, s.n)
	for i := range s.n {
		if done[i] {
			continue
		}
		var block []int
		for j := range s.n {
			if reach[i][j] && reach[j][i] {
				block = append(block, j)
				done[j] = true
			}
		}
		sub := make([][]ilFrac, len(block))
		for x, row := range block {
			for _, column := range block {
				sub[x] = append(sub[x], m[row][column])
			}
		}
		s.remember(s.determinant(sub).num)
	}
}

func (s *dsSymbolicSystem) solve(conditions []string) (*DSolveSystemSolution, error) {
	n, names := s.n, s.system.names
	m := make([][]ilFrac, n)
	for i := range m {
		m[i] = make([]ilFrac, n)
		for j := range m[i] {
			m[i][j] = s.neg(s.a[i][j])
		}
		m[i][i] = s.add(m[i][i], s.name(s.sName, true))
	}
	s.rememberBlocks(m)
	p := s.determinant(m)
	s.factored = "characteristic polynomial"
	factors := s.factorsInS(p.num)
	s.factored = ""
	for _, f := range factors {
		if d := s.degree(f.poly); d > 2 {
			return nil, fmt.Errorf("the characteristic polynomial has the irreducible factor %s of degree %d in %s: with symbols, eigenvalues are found from factors of degree 1 and 2",
				s.factorText(f.poly), d, s.sName)
		}
	}
	resolvent := s.adjugate(m)
	x := make([][][]ilMode, n) // x[i][j] is the entry (i, j) of exp(t*A)
	for i := range x {
		x[i] = make([][]ilMode, n)
		for j := range x[i] {
			resolvent[i][j] = s.div(resolvent[i][j], p)
			_, x[i][j] = s.inverse(resolvent[i][j])
		}
	}
	for j := range n {
		for i := range n {
			start := s.int(0)
			if i == j {
				start = s.int(1)
			}
			rest := s.derivative(x[i][j])
			for l := range n {
				rest = s.addModes(rest, s.neg(s.a[i][l]), x[l][j])
			}
			if len(rest) > 0 || !s.equal(s.atZero(x[i][j]), start) {
				return nil, errors.New("the matrix exponential of the system could not be confirmed")
			}
		}
	}
	s.confirmed = true
	particular, err := s.particular(resolvent)
	if err != nil {
		return nil, err
	}

	applied, point, err := s.readConditions(conditions)
	if err != nil {
		return nil, err
	}
	at := ilTime{name: s.variable}
	if !point.isZero() {
		at = ilTime{name: s.variable, minus: point, shifted: true}
	}
	constants := make([]ilFrac, n)
	free := make([]string, n)
	var left []string
	for j := range n {
		if c, ok := applied[j]; ok {
			start, err := s.valueAt(particular[j], point)
			if err != nil {
				return nil, err
			}
			constants[j] = s.sub(c, start)
			continue
		}
		free[j] = fmt.Sprintf("C%d", j+1)
		constants[j] = s.name(free[j], true)
		left = append(left, free[j])
	}

	final := &ilPrinter{ilField: s.ilField, real: true}
	final.need(s.det.num)
	solutions := make([]string, n)
	for i := range n {
		// The terms by constants, C1*cos(a*t) + C2*sin(a*t), or by functions of t,
		// exp(t)*(C1 + C2*t): the shorter text is kept.
		byConstant := &ilPrinter{ilField: s.ilField, real: true}
		var terms []ilTerm
		var known []ilMode
		for j := range n {
			if free[j] == "" {
				known = s.addModes(known, constants[j], x[i][j])
				continue
			}
			items := byConstant.items(x[i][j], at)
			if len(items) == 0 {
				continue
			}
			one := byConstant.single(items)
			one.prefix = free[j]
			terms = append(terms, byConstant.write(one))
		}
		var together []ilMode
		for j := range n {
			together = s.addModes(together, constants[j], x[i][j])
		}
		byFunction := &ilPrinter{ilField: s.ilField, real: true}
		var others []ilItem
		if at.shifted {
			terms = append(terms, byConstant.terms(append(byConstant.items(known, at), byConstant.items(particular[i], ilTime{name: s.variable})...))...)
			others = byFunction.items(particular[i], ilTime{name: s.variable})
		} else {
			terms = append(terms, byConstant.terms(byConstant.items(s.addModes(known, s.int(1), particular[i]), at))...)
			together = s.addModes(together, s.int(1), particular[i])
		}
		solutions[i] = ilJoin(terms)
		chosen := byConstant
		if text := byFunction.sum(append(byFunction.items(together, at), others...)); len(text) < len(solutions[i]) {
			solutions[i], chosen = text, byFunction
		}
		final.need(chosen.nonzero...)
		for _, q := range chosen.positive {
			final.positive = appendNewPoly(final.positive, q)
		}
	}
	if err := dsolveSystemCheck(s.system.residuals, names, s.variable, solutions); err != nil {
		return nil, err
	}
	var checks []dsSystemCondition
	for _, raw := range conditions {
		for j, name := range names {
			if c, err := ParseODEConditionString(raw, name); err == nil {
				checks = append(checks, dsSystemCondition{j, c.Point, c.Value})
				break
			}
		}
	}
	if err := dsolveSystemConditionCheck(checks, names, s.variable, solutions); err != nil {
		return nil, err
	}
	sort.Strings(left)
	return &DSolveSystemSolution{Type: "linear_system_constant_coefficients", Functions: names,
		Solutions: solutions, Constants: left, Conditions: final.conditions()}, nil
}

// particular is a solution of x' = A*x + b, nil entries for b = 0.
func (s *dsSymbolicSystem) particular(resolvent [][]ilFrac) ([][]ilMode, error) {
	out := make([][]ilMode, s.n)
	var poles []*spPoly
	forcing := make([][]ilMode, s.n)
	for i, b := range s.b {
		if b.isZero() {
			continue
		}
		for _, f := range s.factorsInS(b.den) {
			poles = appendNewPoly(poles, f.poly)
		}
		_, forcing[i] = s.inverse(b)
	}
	if len(poles) == 0 {
		return out, nil
	}
	for i := range out {
		y := s.int(0)
		for j, b := range s.b {
			y = s.add(y, s.mul(resolvent[i][j], b))
		}
		_, f := s.inverse(y)
		for _, mode := range f {
			if len(appendNewPoly(poles, mode.factor)) == len(poles) {
				out[i] = append(out[i], mode)
			}
		}
	}
	for i := range out {
		rest := s.addModes(s.derivative(out[i]), s.int(-1), forcing[i])
		for l := range out {
			rest = s.addModes(rest, s.neg(s.a[i][l]), out[l])
		}
		if len(rest) > 0 {
			return nil, errors.New("the particular solution of the system could not be confirmed")
		}
	}
	return out, nil
}

// readConditions reads conditions x(t0) = value, all at one t0: the values by function, and t0.
func (s *dsSymbolicSystem) readConditions(conditions []string) (map[int]ilFrac, ilFrac, error) {
	values, point := map[int]ilFrac{}, s.int(0)
	for i, raw := range conditions {
		function := -1
		var c ODECondition
		for j, name := range s.system.names {
			var err error
			if c, err = ParseODEConditionString(raw, name); err == nil {
				function = j
				break
			}
		}
		if function < 0 {
			return nil, point, fmt.Errorf("the condition %q is not of the form %s(0) = 1 for one of the functions %s", raw, s.system.names[0], strings.Join(s.system.names, ", "))
		}
		if c.Order != 0 {
			return nil, point, fmt.Errorf("the condition %q is on a derivative; conditions of a system are on the functions themselves", raw)
		}
		where, err := s.number(c.Point)
		if err != nil {
			return nil, point, err
		}
		value, err := s.number(c.Value)
		if err != nil {
			return nil, point, err
		}
		if i > 0 && !s.equal(where, point) {
			return nil, point, errors.New(dsSymbolicOnePoint)
		}
		point = where
		if old, ok := values[function]; ok && !s.equal(old, value) {
			return nil, point, fmt.Errorf("the conditions are inconsistent: %s(%s) has two values", s.system.names[function], c.Point)
		}
		values[function] = value
	}
	return values, point, nil
}

func (s *dsSymbolicSystem) number(text string) (ilFrac, error) {
	e, err := parseStandaloneExpr(text)
	if err != nil {
		return ilFrac{}, err
	}
	if containsVariable(e, s.variable) {
		return ilFrac{}, fmt.Errorf("the condition contains the variable %s in %s", s.variable, text)
	}
	return s.constant(e), nil
}

// valueAt is f(point).
func (s *dsSymbolicSystem) valueAt(f []ilMode, point ilFrac) (ilFrac, error) {
	if point.isZero() || len(f) == 0 {
		return s.atZero(f), nil
	}
	p := &ilPrinter{ilField: s.ilField, real: true}
	text, err := SubsExprString(p.sum(p.items(f, ilTime{name: s.variable})), map[string]string{s.variable: "(" + s.text(point) + ")"})
	if err != nil {
		return ilFrac{}, err
	}
	given := s.given
	defer func() { s.given = given }()
	return s.number(text)
}
