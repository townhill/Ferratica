package polynomial

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"slices"
	"sort"
	"strings"

	"ferratica/ast"
)

// Critical points of a real function of several variables, for the command critical
// (cmd/vector_calculus_cli.go).
//
// The points are the real solutions of gradient = 0, which SolveSystemStrings lists over the
// complex numbers. A point is kept or dropped only when it is established that it is real, or that
// it is not, so the list is complete or there is none: a family of solutions, infinitely many real
// solutions, and a point that is neither are declined. Two arguments beyond the form of a coordinate:
//
//   - The equations of a gradient that is rational with real coefficients have their solutions in
//     conjugate pairs. So a point is real when its conjugate is none of the other solutions
//     (criticalRealByConjugation). This settles the real roots that Cardano's formula writes with
//     complex cube roots.
//   - A solution with an integer parameter, y = 2*n*pi*i of exp(y) = 1, is real only for the n at
//     which its imaginary part vanishes (realInstance). So is a function whose gradient may have
// no value at a point where the function has one (gradientEverywhere): x^2*sqrt(x^2+y^2) has a
// critical point at the origin, where the formula of its gradient divides by zero.
//
// The function must have a value at the point, and be real around it: critical_domain.go.
//
// A point is classified by the signs of the eigenvalues of the Hessian H there. By Taylor's theorem
// f - f(p) has the sign of H's quadratic form near p in every direction where that is not zero, so
// p is a strict minimum when all eigenvalues are positive, a strict maximum when all are negative,
// and neither when there are both. Otherwise H says nothing about the directions of its kernel.
//
// The signs come from the characteristic polynomial, with no eigenvalue computed:
//
//	det(t - H) = t^n - e1*t^(n-1) + e2*t^(n-2) - ... + (-1)^n*en,   ek = sum of the principal k x k minors.
//
// H is symmetric, so all its roots are real, and then Descartes' rule of signs is exact: the number
// of positive roots is the number of sign changes of the coefficients, and that of the negative
// roots the number for t -> -t.

// The kinds of a critical point.
const (
	CriticalMinimum   = "local_minimum"
	CriticalMaximum   = "local_maximum"
	CriticalSaddle    = "saddle"
	CriticalUndecided = "undecided"
)

// criticalMaxVariables bounds the 2^n principal minors.
const criticalMaxVariables = 8

// CriticalPoint is one critical point; Coordinates are in the order of the variables. Determinant
// is that of the Hessian, "" where a second derivative has no value.
type CriticalPoint struct {
	Coordinates    []string
	Value          string
	Classification string
	Determinant    string
}

// CriticalPointsStrings lists the real critical points of expr. The conditions are on the other
// symbols of expr, which are taken to be real: the list is that of the generic case.
func CriticalPointsStrings(expr string, vars []string) (points []CriticalPoint, conditions []string, err error) {
	if len(vars) > criticalMaxVariables {
		return nil, nil, fmt.Errorf("critical points are classified for at most %d variables", criticalMaxVariables)
	}
	f, err := scalarField(expr, vars)
	if err != nil {
		return nil, nil, err
	}
	defer dcGuard(&err)
	if f.entries[0].hasUnit() {
		return nil, nil, fmt.Errorf("the function has the imaginary unit in it: critical points are those of a real function")
	}
	if err := f.notReal(f.source); err != nil {
		return nil, nil, err
	}
	gradient := f.gradient(f.entries[0])
	constant := true
	for _, d := range gradient {
		constant = constant && d.isZero()
	}
	if constant {
		return nil, nil, fmt.Errorf("the function does not depend on the variables: every point is critical")
	}
	if err := f.gradientEverywhere(gradient); err != nil {
		return nil, nil, err
	}
	hessian := f.hessian(gradient)
	system, err := SolveSystemStrings(f.texts(gradient), vars)
	if err != nil {
		return nil, nil, fmt.Errorf("the critical points are not all found: %w", err)
	}
	switch {
	case !system.Consistent:
		return []CriticalPoint{}, system.Conditions, nil
	case system.Solutions == nil:
		return nil, nil, fmt.Errorf("there are infinitely many critical points, or infinitely many complex ones")
	}
	rational := criticalPlainlyReal(f.entries[0].expr())
	for _, d := range gradient {
		rational = rational && criticalPlainlyReal(d.expr())
	}
	for i := range system.Solutions {
		if system.Free != nil && len(system.Free[i]) > 0 {
			return nil, nil, fmt.Errorf("the critical points are not isolated: they form a family, or the complex ones do")
		}
		if system.SolutionConditions != nil && len(system.SolutionConditions[i]) > 0 {
			return nil, nil, fmt.Errorf("a critical point depends on a condition that is not decided: %s", system.SolutionConditions[i][0])
		}
	}
	points = []CriticalPoint{}
	conditions = append(conditions, system.Conditions...)
	for i, at := range system.Solutions {
		if len(system.Parameters) > 0 {
			var isReal bool
			if at, isReal, err = f.realInstance(at, system.Parameters); err != nil {
				return nil, nil, err
			}
			if !isReal {
				continue
			}
		}
		known := rational && len(system.Parameters) == 0 && criticalRealByConjugation(system.Solutions, i)
		p, more, ok, err := f.criticalPoint(at, known, hessian)
		if err != nil {
			return nil, nil, err
		}
		if !ok {
			continue
		}
		points = append(points, p)
		for _, condition := range more {
			if !slices.Contains(conditions, condition) {
				conditions = append(conditions, condition)
			}
		}
	}
	return points, conditions, nil
}

// criticalRealByConjugation reports that solution i of a system with real coefficients is real: its
// complex conjugate is a solution too, and it is none of the others.
func criticalRealByConjugation(solutions [][]string, i int) bool {
	values := make([][]complex128, len(solutions))
	for k, s := range solutions {
		for _, x := range s {
			v, ok := systemValue(x, nil)
			if !ok || cmplx.IsNaN(v) || cmplx.IsInf(v) {
				return false
			}
			values[k] = append(values[k], v)
		}
	}
	for k, other := range values {
		distance := 0.0
		for j, v := range other {
			distance = math.Max(distance, cmplx.Abs(v-cmplx.Conj(values[i][j])))
		}
		if (k == i) != (distance < criticalSeparation) {
			return false
		}
	}
	return true
}

// criticalSeparation is the distance at which two values, computed at 256 bits and rounded to
// float64, are taken to be different numbers, as in solveDecideZero.
const criticalSeparation = 1e-10

// realInstance finds the one value of each integer parameter for which a solution can be real, and
// puts it in. A parameter must occur in the imaginary part of some coordinate as a + b*n, with a/b
// rational, and in no real part. isReal is false when no integer makes that vanish.
func (f *vectorField) realInstance(at, parameters []string) (out []string, isReal bool, err error) {
	infinite := fmt.Errorf("there are infinitely many critical points, or it is not decided which are real: %s",
		strings.Join(at, ", "))
	bindings := map[string]ast.Expr{}
	for _, x := range at {
		parsed, err := parseStandaloneExpr(x)
		if err != nil {
			return nil, false, err
		}
		s := f.c.read(criticalSplitLogs(parsed))
		realPart, imaginary := &dcSum{}, &dcSum{}
		for _, t := range s.live() {
			rest := &dcTerm{coef: t.coef}
			into := realPart
			for _, g := range t.factors {
				if g.base.kind == dcUnit {
					into = imaginary
				} else {
					rest.factors = append(rest.factors, g)
				}
			}
			into.add(rest)
		}
		if realPart.hasUnit() || imaginary.hasUnit() {
			return nil, false, infinite
		}
		for _, n := range parameters {
			if realPart.dependsOn(n) {
				return nil, false, infinite
			}
			if !imaginary.dependsOn(n) {
				continue
			}
			slope := f.c.diff(imaginary, n)
			start, err := f.c.at(imaginary, map[string]ast.Expr{n: ast.NewNumberLiteral(new(big.Rat))})
			if err != nil || slope.dependsOn(n) || slope.isZero() {
				return nil, false, infinite
			}
			ratio, ok := f.c.mul(start, f.c.power(slope, dcConst(big.NewRat(-1, 1)))).constant()
			if !ok || !criticalPlainlyReal(realPart.expr()) && !solveIsEnclosed(realPart.expr()) || !solveIsEnclosed(slope.expr()) {
				return nil, false, infinite
			}
			if !ratio.IsInt() {
				return nil, false, nil
			}
			value := ast.NewNumberLiteral(new(big.Rat).Neg(ratio))
			if old, seen := bindings[n]; seen && ast.Format(old) != ast.Format(value) {
				return nil, false, nil // two coordinates are never real for the same n
			}
			bindings[n] = value
		}
	}
	for _, x := range at {
		parsed, _ := parseStandaloneExpr(x)
		value, err := f.c.at(f.c.read(parsed), bindings)
		if err != nil {
			return nil, false, err
		}
		out = append(out, tidySystemText(ast.Format(value.expr())))
	}
	return out, true, nil
}

// criticalSplitLogs writes log(q) for a rational q < 0 as log(-q) + i*pi, its principal value.
func criticalSplitLogs(e ast.Expr) ast.Expr {
	return mapExprAST(e, func(n ast.Expr) ast.Expr {
		call, ok := n.(*ast.CallExpr)
		if !ok || call.Callee == nil || len(call.Args) != 1 || !strings.EqualFold(call.Callee.Name, "log") {
			return n
		}
		q, ok := constantRat(call.Args[0])
		if !ok || q.Sign() >= 0 {
			return n
		}
		modulus := ast.NewCall("log", ast.NewNumberLiteral(new(big.Rat).Neg(q)))
		return &ast.BinaryExpr{Op: ast.BinaryAdd, Left: modulus, Right: &ast.BinaryExpr{Op: ast.BinaryMul, Left: &ast.Symbol{Name: "i"}, Right: &ast.Symbol{Name: "pi"}}}
	})
}

// criticalPoint is the point at, with ok = false when it, or the value there, is not real, or the
// function has no value there. known says that the point and the values of rational operations on it
// are real. The conditions are those for the function to have a value.
func (f *vectorField) criticalPoint(at []string, known bool, hessian [][]*dcSum) (p CriticalPoint, conditions []string, ok bool, err error) {
	for i, x := range at {
		if known {
			break
		}
		isReal, err := criticalIsReal(x)
		if err != nil {
			return p, nil, false, fmt.Errorf("whether the solution %s = %s is real is not decided", f.vars[i], x)
		}
		if !isReal {
			return p, nil, false, nil
		}
	}
	bindings := map[string]ast.Expr{}
	for i, x := range at {
		if bindings[f.vars[i]], err = parseStandaloneExpr(x); err != nil {
			return p, nil, false, err
		}
	}
	defined, conditions, err := f.definedAt(bindings)
	if err != nil {
		return p, nil, false, fmt.Errorf("whether the function has a value at the point %v is not decided: %w", at, err)
	}
	if !defined {
		return p, nil, false, nil
	}
	value, err := f.c.at(f.entries[0], bindings)
	if err != nil {
		return p, nil, false, fmt.Errorf("the value at the critical point %v is not found: %w", at, err)
	}
	text := tidySystemText(ast.Format(value.expr()))
	if len(value.symbols()) == 0 {
		if v, ok := systemValue(text, nil); !ok || cmplx.IsNaN(v) || cmplx.IsInf(v) {
			return p, nil, false, fmt.Errorf("the value at the critical point %v is not found", at)
		}
		if isReal, err := criticalIsReal(text); !known && err == nil && !isReal {
			return p, nil, false, nil
		}
	}
	inside, err := f.realNear(f.entries[0].expr(), bindings)
	if err != nil {
		return p, nil, false, fmt.Errorf("the function is not known to be real around the point %v: %w", at, err)
	}
	p = CriticalPoint{Coordinates: at, Value: text, Classification: CriticalUndecided}
	n := len(at)
	matrix := make([][]*dcSum, n)
	for i := range matrix {
		matrix[i] = make([]*dcSum, n)
		for j := range matrix[i] {
			if matrix[i][j], err = f.c.at(hessian[i][j], bindings); err != nil {
				return p, conditions, true, nil // a second derivative has no value here, so there is no Hessian
			}
		}
	}
	coefficients := make([]string, n+1) // e1, ..., en from index 1
	sums := make([]*dcSum, n+1)
	for k := range sums {
		sums[k] = &dcSum{}
	}
	for subset := 1; subset < 1<<n; subset++ {
		var rows []int
		for i := 0; i < n; i++ {
			if subset>>i&1 == 1 {
				rows = append(rows, i)
			}
		}
		sums[len(rows)].addScaled(f.c.minor(matrix, rows, rows), dcOneRat)
	}
	signs := make([]int, n+1)
	signs[0] = 1
	var open []int // the positions of the signs that are not known
	for k := 1; k <= n; k++ {
		coefficients[k] = tidySystemText(ast.Format(sums[k].expr()))
		if v, ok := systemValue(coefficients[k], nil); len(sums[k].symbols()) == 0 && (!ok || cmplx.IsNaN(v) || cmplx.IsInf(v)) {
			return p, conditions, true, nil // as above
		}
		sign, ok := criticalSign(coefficients[k])
		if signs[k] = sign; !ok {
			open = append(open, k)
		}
	}
	p.Determinant = coefficients[n]
	if inside {
		p.Classification = criticalKindOpen(signs, open)
	}
	return p, conditions, true, nil
}

// at substitutes the coordinates of a point. The error is a division by zero, or the like.
func (c *dcCollector) at(s *dcSum, bindings map[string]ast.Expr) (out *dcSum, err error) {
	defer dcGuard(&err)
	return c.read(mapExprAST(s.expr(), func(e ast.Expr) ast.Expr {
		if sym, ok := e.(*ast.Symbol); ok {
			if v, ok := bindings[sym.Name]; ok {
				return v
			}
		}
		return e
	})), nil
}

// minor is the determinant of the given rows and columns, expanded along the first row.
func (c *dcCollector) minor(m [][]*dcSum, rows, cols []int) *dcSum {
	if len(rows) == 0 {
		return dcConst(dcOneRat)
	}
	out := &dcSum{}
	for k, col := range cols {
		if m[rows[0]][col].isZero() {
			continue
		}
		rest := append(append([]int(nil), cols[:k]...), cols[k+1:]...)
		sign := dcOneRat
		if k%2 == 1 {
			sign = big.NewRat(-1, 1)
		}
		out.addScaled(c.mul(m[rows[0]][col], c.minor(m, rows[1:], rest)), sign)
	}
	return out
}

// criticalKindOpen is the kind that the signs give whatever those at the open positions are:
// a negative determinant of two variables is a saddle for every trace.
func criticalKindOpen(signs, open []int) string {
	if len(open) == 0 {
		return criticalKind(signs)
	}
	kind := ""
	for sign := -1; sign <= 1; sign++ {
		tried := slices.Clone(signs)
		tried[open[0]] = sign
		k := criticalKindOpen(tried, open[1:])
		if k == CriticalUndecided || kind != "" && k != kind {
			return CriticalUndecided
		}
		kind = k
	}
	return kind
}

// criticalKind reads the kind from the signs of 1, e1, ..., en.
func criticalKind(signs []int) string {
	n := len(signs) - 1
	changes := func(negate bool) int {
		count, last := 0, 0
		for k, s := range signs {
			// The coefficient of t^(n-k) is (-1)^k*ek, and for t -> -t it is ek up to a common sign.
			if !negate && k%2 == 1 {
				s = -s
			}
			if s != 0 {
				if last != 0 && s != last {
					count++
				}
				last = s
			}
		}
		return count
	}
	positive, negative := changes(false), changes(true)
	switch {
	case positive > 0 && negative > 0:
		return CriticalSaddle
	case positive == n:
		return CriticalMinimum
	case negative == n:
		return CriticalMaximum
	}
	return CriticalUndecided
}

// criticalSign is the sign of a real constant, ok = false when it is not established, as for an
// expression with a symbol in it.
func criticalSign(text string) (sign int, ok bool) {
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return 0, false
	}
	if q, ok := rationalConstant(parsed); ok {
		return q.Sign(), true
	}
	if holdsRootNumber(parsed) {
		if sign, isReal, ok := algebraicConstantSign(parsed); ok && isReal {
			return sign, true
		}
	}
	if standaloneExprHasFreeSymbols(parsed) {
		if anyAssumptionInForce() {
			for sign, op := range map[int]string{1: ">", -1: "<", 0: "="} {
				if holds, _ := assumptionsDecide(text + " " + op + " 0"); holds {
					return sign, true
				}
			}
		}
		return 0, false
	}
	re, im, ok := solveConstantParts(text)
	if ok && im == nil {
		if sign, ok := solveRealSign(re); ok {
			return sign, true
		}
	}
	zero, err := solveDecideZero(text)
	if err != nil {
		return 0, false
	}
	if zero {
		return 0, true
	}
	// The value is real, not zero, and written with complex numbers.
	if v, ok := systemValue(text, nil); ok && math.Abs(real(v)) > criticalSeparation {
		if real(v) > 0 {
			return 1, true
		}
		return -1, true
	}
	return 0, false
}

// criticalIsReal decides whether a value is real, for real values of the symbols in it. The error
// is that neither is established.
func criticalIsReal(text string) (bool, error) {
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return false, err
	}
	if criticalPlainlyReal(parsed) {
		return true, nil
	}
	if holdsRootNumber(parsed) {
		if _, isReal, ok := algebraicConstantSign(parsed); ok {
			return isReal, nil
		}
	}
	undecided := fmt.Errorf("not decided")
	if standaloneExprHasFreeSymbols(parsed) {
		isReal, known := false, false
		if anyAssumptionInForce() {
			dfTry(func() {
				v := newPwEnv() // the symbols are real, with what is assumed about them
				u := v.fromAST(parsed)
				if isReal = v.isReal(u); isReal {
					known = true
				} else if _, im, ok := v.parts(u); ok {
					known = v.sign(im) != 0
				}
			})
		}
		if !known {
			return false, undecided
		}
		return isReal, nil
	}
	if v, ok := systemValue(text, nil); ok && !cmplx.IsNaN(v) && !cmplx.IsInf(v) && math.Abs(imag(v)) > criticalSeparation {
		return false, nil
	}
	re, im, ok := solveConstantParts(text)
	if !ok || !solveIsEnclosed(re) {
		return false, undecided
	}
	if sign, ok := solveRealSign(im); ok {
		return sign == 0, nil
	}
	return false, undecided
}

// criticalPlainlyReal reports an expression that is real for real symbols because of its form:
// rational operations on real numbers and symbols.
func criticalPlainlyReal(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return true
	case *ast.Symbol:
		return n.Name != "i" && n.Name != "I"
	case *ast.UnaryExpr:
		return criticalPlainlyReal(n.Expr)
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			q, ok := rationalConstant(n.Right)
			return ok && q.IsInt() && criticalPlainlyReal(n.Left)
		}
		return criticalPlainlyReal(n.Left) && criticalPlainlyReal(n.Right)
	case *ast.CallExpr:
		if ast.IsRootNumber(n) {
			r, err := readRootNumber(n)
			return err == nil && r.isReal()
		}
		if n.Callee.Name == "sqrt" && len(n.Args) == 1 {
			q, ok := rationalConstant(n.Args[0])
			return ok && q.Sign() >= 0
		}
	}
	return false
}

// gradientEverywhere checks that the gradient, as written, has a value wherever the function has
// one. Each base that the gradient divides by must be nonzero for real values of the variables, or
// be one at whose zeros the function has no value either: it divides by it too, or takes its
// logarithm.
func (f *vectorField) gradientEverywhere(gradient []*dcSum) error {
	singular := map[*dcAtom]bool{}
	f.c.divisors(f.entries[0], singular, true)
	divisors := map[*dcAtom]bool{}
	for _, d := range gradient {
		f.c.divisors(d, divisors, false)
	}
	ordered := make([]*dcAtom, 0, len(divisors))
	for a := range divisors {
		ordered = append(ordered, a)
	}
	sort.Slice(ordered, func(i, j int) bool { return ordered[i].id < ordered[j].id })
	for _, a := range ordered {
		if singular[a] || a.positive() {
			continue
		}
		var in []string
		for _, v := range f.vars {
			if a.deps[v] {
				in = append(in, v)
			}
		}
		base := dcDisplay(f.c.baseSum(a))
		if len(in) == 0 || len(in) == 1 && criticalNeverZero(base, in[0]) {
			continue
		}
		return fmt.Errorf("the gradient may have no value where %s = 0, so the critical points are not all found", base)
	}
	return nil
}

// criticalNeverZero reports a function of one variable proved to have no real zero.
func criticalNeverZero(text, variable string) bool {
	system, err := SolveSystemStrings([]string{text}, []string{variable})
	if err != nil {
		return false
	}
	if !system.Consistent {
		return len(system.Conditions) == 0
	}
	if system.Solutions == nil || system.Free != nil || len(system.Parameters) > 0 || len(system.Conditions) > 0 {
		return false
	}
	for _, s := range system.Solutions {
		if isReal, err := criticalIsReal(s[0]); err != nil || isReal {
			return false
		}
	}
	return true
}

// divisors collects the bases that s divides by, anywhere in it: those under an exponent that is
// negative, or not known to be positive. With logs, the factors of the argument of a logarithm count
// too.
func (c *dcCollector) divisors(s *dcSum, into map[*dcAtom]bool, logs bool) {
	for _, t := range s.live() {
		for _, f := range t.factors {
			if f.exp.s != nil {
				c.divisors(f.exp.s, into, logs)
			}
			if f.exp.s != nil || f.exp.r.Sign() < 0 {
				into[f.base] = true
			}
			if f.base.inner != nil {
				c.divisors(f.base.inner, into, logs)
			}
			for _, a := range f.base.args {
				c.divisors(a, into, logs)
			}
			if name := strings.ToLower(f.base.name); logs && f.base.kind == dcCall && (name == "log" || name == "ln") && len(f.base.args) == 1 {
				if t, ok := f.base.args[0].single(); ok {
					for _, g := range t.factors {
						into[g.base] = true
					}
				} else {
					into[c.paren(f.base.args[0])] = true
				}
			}
		}
	}
}

// positive reports a base that is positive for real values of its symbols, because of its form.
func (a *dcAtom) positive() bool {
	switch a.kind {
	case dcNumber:
		return a.num.Sign() > 0
	case dcSymbol:
		return a.name == "e" || a.name == "pi"
	case dcCall:
		switch a.name {
		case "exp", "cosh":
			return a.orders == nil && len(a.args) == 1 && a.args[0].real()
		}
	case dcParen:
		return a.inner.positive()
	}
	return false
}

// real reports a sum of rational operations on real symbols.
func (s *dcSum) real() bool { return criticalPlainlyReal(s.expr()) }

// positive reports a sum of terms that are never negative, one of them never zero.
func (s *dcSum) positive() bool {
	_, strict := s.signForm()
	return strict
}

// signForm reports what the form of s says for real values of its symbols: that it is never
// negative, and that it is always positive.
func (s *dcSum) signForm() (nonnegative, strict bool) {
	for _, t := range s.live() {
		if t.coef.Sign() < 0 {
			return false, false
		}
		nonzero := true
		for _, f := range t.factors {
			if f.base.positive() && (f.exp.s == nil || f.exp.s.real()) {
				continue
			}
			nonzero = false
			if f.exp.s == nil && f.base.kind == dcCall && f.base.name == "abs" && len(f.base.args) == 1 {
				continue
			}
			even := f.exp.s == nil && f.exp.r.IsInt() && f.exp.r.Num().Bit(0) == 0
			if !even || !dcAtomSum(f.base, dcRat(dcOneRat)).real() {
				return false, false
			}
		}
		strict = strict || nonzero
	}
	return true, strict
}
