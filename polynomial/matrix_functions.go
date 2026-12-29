package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// exp(t*A) and A^n for a symbol n, for a square matrix A over K = Q(parameters).
//
// For a function f that is analytic at the eigenvalues, f(A) = p(A) for every polynomial p that agrees with f at each
// eigenvalue together with as many derivatives as its multiplicity less one. That p is put together here from the
// irreducible factors g of the characteristic polynomial, of multiplicity m:
//
//	E_g      the polynomial in A that is 1 modulo g^m and 0 modulo the others (Chinese remainders)
//	degree 1 E_g * sum_{j<m} f^(j)(r)/j! * (A-r)^j, for the root r
//	degree 2 the roots are c +- sqrt(D). With B = A - c, B^2 = D + N for the nilpotent N = B^2 - D, and
//	         f(c + sqrt(w)) = C(w) + S(w)*sqrt(w), so that f(A) is E_g * sum_{j<m} N^j*(C_j + S_j*B) for the Taylor
//	         coefficients C_j, S_j of C and S at w = D. These are combinations over K(t) of C(D) and S(D), by the
//	         differential equations of C and S in w.
//
// No Jordan form is computed. The answer is a combination of the functions exp(r*t) or r^n, C(D) and S(D) with
// matrices over K(t) or K(n), and it is checked in that form, exactly: X' = A*X and X = 1 at t = 0, and
// X(n+1) = A*X(n) with X(0) = 1, or X(m) = A^m when 0 is an eigenvalue of multiplicity m.

// MatrixFunction is exp(t*A) or A^n.
type MatrixFunction struct {
	Matrix     [][]string
	Conditions []string
}

// matrixFunctionOrder is the largest order of the matrix.
const matrixFunctionOrder = 24

type matrixFunction struct {
	c     *exCtx
	A     [][]*RationalFunc
	name  string        // the generator t or n
	v     *RationalFunc // that generator
	power bool
	parts []matrixPart
	// zero is the multiplicity of the eigenvalue 0 in a power.
	zero int
}

// matrixPart is the summand of one factor: root is r, or c with square = D. first belongs to the functions exp(r*t),
// r^n and C, second to S.
type matrixPart struct {
	root, square  *RationalFunc
	first, second [][]*RationalFunc
}

// MatrixExpString is exp(variable*A).
func MatrixExpString(matrixRaw, variable string) (*MatrixFunction, error) {
	variable = strings.TrimSpace(variable)
	if !isStandaloneIdentifier(variable) || exIsNumberSymbol(variable) || variable == "i" || variable == "I" {
		return nil, exInputErr("%q is not a variable name", variable)
	}
	e, err := parseStandaloneExpr(matrixRaw)
	if err == nil && containsVariable(e, variable) {
		return nil, exInputErr("the matrix contains %s: exp(%s*A) is found for a matrix that does not depend on %s, so choose another name with --var", variable, variable, variable)
	}
	return matrixFunctionOf(matrixRaw, variable, false)
}

// MatrixPowerString is A^exponent for an expression that stands for a whole number.
func MatrixPowerString(matrixRaw, exponent string) (*MatrixFunction, error) {
	return matrixFunctionOf(matrixRaw, exponent, true)
}

func matrixFunctionOf(matrixRaw, argument string, power bool) (*MatrixFunction, error) {
	rows, err := parseSymbolicMatrix(matrixRaw)
	if err != nil {
		return nil, exInputErr("%v", err)
	}
	if len(rows) != len(rows[0]) {
		return nil, exInputErr("the matrix must be square, and this one is %d by %d", len(rows), len(rows[0]))
	}
	if len(rows) > matrixFunctionOrder {
		return nil, fmt.Errorf("functions of a matrix are found for up to %d rows", matrixFunctionOrder)
	}
	f := &matrixFunction{c: newExCtx(), power: power}
	kernels := newKernelNames(matrixRaw + " " + argument)
	f.A = make([][]*RationalFunc, len(rows))
	for i, row := range rows {
		f.A[i] = make([]*RationalFunc, len(row))
		for j, entry := range row {
			e, err := parseStandaloneExpr(entry)
			if err != nil {
				return nil, exInputErr("matrix entry (%d,%d): %v", i, j, err)
			}
			if f.A[i][j], err = f.c.parse(ast.Format(kernels.hide(e))); err != nil {
				return nil, fmt.Errorf("matrix entry (%d,%d): %w", i, j, err)
			}
		}
	}
	f.name = kernels.fresh()
	if f.v, err = f.c.parse(f.name); err != nil {
		return nil, err
	}
	if err := f.build(); err != nil {
		return nil, err
	}
	if err := f.check(); err != nil {
		return nil, err
	}
	out := &MatrixFunction{Matrix: make([][]string, len(rows))}
	kernels.names[f.name] = txParse(argument)
	for i := range rows {
		out.Matrix[i] = make([]string, len(rows))
		for j := range rows {
			out.Matrix[i][j] = TidyDisplayString(kernels.show(f.entry(i, j)))
		}
	}
	if out.Conditions, err = kernels.conditions(f.c.conditions(), f.name); err != nil {
		return nil, err
	}
	if f.zero > 0 {
		out.Conditions = append(out.Conditions, fmt.Sprintf("%s >= %d", argument, f.zero))
	}
	return out, nil
}

// ---- functions and roots as symbols ----

// kernelNames gives a symbol to every subexpression that is no rational function: a function, a root, i. A result over
// Q(symbols) holds at every value of the symbols where its conditions hold, so also at those that they stand for.
type kernelNames struct {
	used  string
	next  int
	names map[string]ast.Expr
	known map[string]string // text to name
}

func newKernelNames(used string) *kernelNames {
	return &kernelNames{used: used, names: map[string]ast.Expr{}, known: map[string]string{}}
}

func (k *kernelNames) fresh() string {
	for {
		k.next++
		if name := fmt.Sprintf("mfk%d", k.next); !strings.Contains(k.used, name) {
			return name
		}
	}
}

func (k *kernelNames) name(e ast.Expr) ast.Expr {
	text := ast.Format(e)
	name, known := k.known[text]
	if !known {
		name = k.fresh()
		k.known[text], k.names[name] = name, e
	}
	return &ast.Symbol{Name: name}
}

func (k *kernelNames) hide(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.Symbol:
		if n.Name == "e" || n.Name == "pi" || n.Name == "i" || n.Name == "I" {
			return k.name(n)
		}
	case *ast.ComplexLiteral, *ast.CallExpr:
		return k.name(n)
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: k.hide(n.Expr)}
	case *ast.BinaryExpr:
		if _, whole := spSmallInteger(n.Right); n.Op == ast.BinaryPow && !whole {
			return k.name(n)
		}
		right := n.Right
		if n.Op != ast.BinaryPow {
			right = k.hide(right)
		}
		return &ast.BinaryExpr{Op: n.Op, Left: k.hide(n.Left), Right: right}
	}
	return e
}

func (k *kernelNames) show(text string) string {
	e, err := parseStandaloneExpr(text)
	if err != nil {
		return text
	}
	return ast.Format(mapExprAST(e, func(n ast.Expr) ast.Expr {
		if s, ok := n.(*ast.Symbol); ok && k.names[s.Name] != nil {
			return k.names[s.Name]
		}
		return n
	}))
}

// conditions are those on the symbols of the input. One without symbols must hold, by its value.
func (k *kernelNames) conditions(over []string, variable string) ([]string, error) {
	var out []string
	for _, condition := range over {
		factor := strings.TrimSuffix(condition, " != 0")
		if e := txParse(factor); e != nil && containsVariable(e, variable) {
			continue // n - 1 divides nothing: the denominators of the coefficients are free of t and n
		}
		shown := k.show(factor)
		if shown == factor {
			out = append(out, condition)
			continue
		}
		if txIsZero(shown) {
			return nil, fmt.Errorf("the eigenvalues coincide where the method needs them to be different: %s = 0", shown)
		}
		if symbols, _, err := ExprSymbolsString(shown); err == nil && len(symbols) == 0 {
			if z, ok := dfEvaluate(shown, nil); !ok || real(z)*real(z)+imag(z)*imag(z) < 1e-16 {
				return nil, fmt.Errorf("whether %s is 0 could not be decided", shown)
			}
			continue
		}
		out = append(out, TidyDisplayString(shown)+" != 0")
	}
	return out, nil
}

// ---- the summands ----

func rfInt(n int64) *RationalFunc { return NewRationalConst(big.NewRat(n, 1)) }

func (f *matrixFunction) build() error {
	n := len(f.A)
	unknown := f.c.freshName("eigenvalueUnknown")
	charpoly := exCharpolyCoefficients(f.A)
	diagonal := make([]*RationalFunc, n)
	for i := range f.A {
		diagonal[i] = f.A[i][i]
	}
	factors, err := f.c.factorOverK(charpoly, unknown, diagonal...)
	if err != nil {
		return err
	}
	for _, g := range factors {
		if len(g.lower) > 2 {
			return fmt.Errorf("the characteristic polynomial has the irreducible factor %s of degree %d, and the functions of a matrix are found from factors of degree 1 and 2",
				strings.ReplaceAll(g.text, unknown, "lambda"), len(g.lower))
		}
	}
	if err := f.requireDistinct(factors); err != nil {
		return err
	}
	for _, g := range factors {
		projector, err := f.projector(charpoly, g)
		if err != nil {
			return err
		}
		part := matrixPart{}
		if len(g.lower) == 1 {
			part.root = g.lower[0].Neg()
			f.linear(&part, projector, g.mult)
		} else {
			half := NewRationalConst(big.NewRat(-1, 2))
			part.root = g.lower[1].Mul(half)
			part.square = part.root.Mul(part.root).Sub(g.lower[0])
			f.quadratic(&part, projector, g.mult)
		}
		f.parts = append(f.parts, part)
	}
	return nil
}

// requireDistinct records that different factors have no common root and none has a double root.
func (f *matrixFunction) requireDistinct(factors []exMonicFactor) error {
	if !f.c.hasParameters() {
		return nil
	}
	base := &exTower{c: f.c}
	for i, g := range factors {
		if len(g.lower) == 2 {
			f.c.inv(g.lower[1].Mul(g.lower[1]).Sub(g.lower[0].Mul(rfInt(4))))
		}
		lower := make([]exElem, len(g.lower))
		for j, a := range g.lower {
			lower[j] = base.fromK(a)
		}
		t := base.extend(lower)
		at := t.gen(0)
		for _, other := range factors[i+1:] {
			if _, err := t.inv(t.evalMonic(other.lower, at)); err != nil {
				return err
			}
		}
	}
	return nil
}

// projector is the polynomial in A that is 1 modulo g^m and 0 modulo the rest of the characteristic polynomial.
func (f *matrixFunction) projector(charpoly []*RationalFunc, g exMonicFactor) ([][]*RationalFunc, error) {
	block := []*RationalFunc{exOne}
	monic := append(append([]*RationalFunc(nil), g.lower...), exOne)
	for range g.mult {
		block = kPolyMul(block, monic)
	}
	rest, _ := kPolyDivide(charpoly, block)
	if len(rest) == 1 {
		return exIdentity(len(f.A)), nil
	}
	// s*rest = 1 modulo block, by the extended algorithm of Euclid.
	a, b := block, rest
	sa, sb := []*RationalFunc(nil), []*RationalFunc{exOne}
	for len(b) > 1 {
		q, r := kPolyDivide(a, b)
		a, b = b, r
		sa, sb = sb, kPolySub(sa, kPolyMul(q, sb))
	}
	if len(b) == 0 {
		return nil, errors.New("two factors of the characteristic polynomial are not coprime")
	}
	for i := range sb {
		sb[i] = sb[i].Mul(b[0].Inv())
	}
	_, reduced := kPolyDivide(kPolyMul(sb, rest), charpoly)
	return f.polynomialAt(reduced), nil
}

func (f *matrixFunction) polynomialAt(p []*RationalFunc) [][]*RationalFunc {
	out := exScaled(exIdentity(len(f.A)), exZero)
	for k := len(p) - 1; k >= 0; k-- {
		out = exMatMul(out, f.A)
		for i := range out {
			out[i][i] = out[i][i].Add(p[k])
		}
	}
	return out
}

func (f *matrixFunction) shifted(by *RationalFunc) [][]*RationalFunc {
	out := exScaled(f.A, exOne)
	for i := range out {
		out[i][i] = out[i][i].Sub(by)
	}
	return out
}

func (f *matrixFunction) linear(part *matrixPart, projector [][]*RationalFunc, m int) {
	if f.power && part.root.IsZero() {
		f.zero = m // A^n is 0 on this part from n = m on
		part.first = exScaled(projector, exZero)
		return
	}
	step := f.shifted(part.root)
	if f.power && m > 1 {
		step = exScaled(step, f.c.inv(part.root))
	}
	term, coefficient := projector, exOne
	part.first = projector
	for j := 1; j < m; j++ {
		term = exMatMul(term, step)
		factor := f.v // t^j/j!, or the binomial coefficient of n over j
		if f.power {
			factor = f.v.Sub(rfInt(int64(j - 1)))
		}
		coefficient = coefficient.Mul(factor).Mul(NewRationalConst(big.NewRat(1, int64(j))))
		part.first = exSum(part.first, exScaled(term, coefficient))
	}
}

// quadratic uses the Taylor coefficients C_j, S_j at w = D, as pairs of coefficients of C(D) and S(D).
//
//	exp:   C = cosh(t*sqrt(w)), S = sinh(t*sqrt(w))/sqrt(w):  C' = t*S/2,  2*w*S' = t*C - S
//	power: C = (p^n + q^n)/2, S = (p^n - q^n)/(2*sqrt(w)) for p, q = c +- sqrt(w), and P = p*q = c^2 - w:
//	       2*P*C' = n*(c*S - C),  2*w*P*S' = n*(c*C - w*S) - P*S
func (f *matrixFunction) quadratic(part *matrixPart, projector [][]*RationalFunc, m int) {
	type pair [2]*RationalFunc
	scale := func(p pair, by *RationalFunc) pair { return pair{p[0].Mul(by), p[1].Mul(by)} }
	add := func(ps ...pair) pair {
		sum := pair{exZero, exZero}
		for _, p := range ps {
			sum = pair{sum[0].Add(p[0]), sum[1].Add(p[1])}
		}
		return sum
	}
	c, D := part.root, part.square
	C, S := []pair{{exOne, exZero}}, []pair{{exZero, exOne}}
	product := c.Mul(c).Sub(D)
	for j := 0; j+1 < m; j++ {
		next := rfInt(int64(j + 1))
		k := rfInt(int64(j))
		two := rfInt(2)
		if !f.power {
			C = append(C, scale(S[j], f.v.Mul(f.c.inv(two.Mul(next)))))
			S = append(S, scale(add(scale(C[j], f.v), scale(S[j], rfInt(int64(-2*j-1)))), f.c.inv(two.Mul(D).Mul(next))))
			continue
		}
		before := pair{exZero, exZero}
		if j > 0 {
			before = S[j-1]
		}
		n := f.v
		// 2*(P-e)*C' for w = D + e: 2*P*(j+1)*C_(j+1) - 2*j*C_j = n*(c*S_j - C_j)
		right := add(scale(S[j], n.Mul(c)), scale(C[j], two.Mul(k).Sub(n)))
		C = append(C, scale(right, f.c.inv(two.Mul(product).Mul(next))))
		// 2*(D+e)*(P-e)*S' = n*(c*C - (D+e)*S) - (P-e)*S
		right = add(scale(C[j], n.Mul(c)),
			scale(S[j], n.Mul(D).Neg().Sub(product).Sub(two.Mul(k).Mul(product.Sub(D)))),
			scale(before, exOne.Sub(n).Add(two.Mul(rfInt(int64(j-1))))))
		S = append(S, scale(right, f.c.inv(two.Mul(D).Mul(product).Mul(next))))
	}
	B := f.shifted(c)
	N := exMatMul(B, B)
	for i := range N {
		N[i][i] = N[i][i].Sub(D)
	}
	part.first, part.second = exScaled(projector, exZero), exScaled(projector, exZero)
	term := projector
	for j := range C {
		withB := exMatMul(term, B)
		part.first = exSum(part.first, exSum(exScaled(term, C[j][0]), exScaled(withB, S[j][0])))
		part.second = exSum(part.second, exSum(exScaled(term, C[j][1]), exScaled(withB, S[j][1])))
		term = exMatMul(term, N)
	}
}

// ---- the check ----

func (f *matrixFunction) check() error {
	failed := errors.New("the function of the matrix failed the check of its defining equation")
	start := exScaled(exIdentity(len(f.A)), exZero)
	at := func(M [][]*RationalFunc, value func(*RationalFunc) (*RationalFunc, error)) ([][]*RationalFunc, error) {
		out := make([][]*RationalFunc, len(M))
		for i, row := range M {
			out[i] = make([]*RationalFunc, len(row))
			for j, a := range row {
				var err error
				if out[i][j], err = value(a); err != nil {
					return nil, err
				}
			}
		}
		return out, nil
	}
	for _, part := range f.parts {
		first, second := part.first, part.second
		if second == nil {
			second = exScaled(first, exZero)
		}
		square := part.square
		if square == nil {
			square = exZero
		}
		// The functions satisfy C' = c*C + D*S and S' = C + c*S, and the same for the step from n to n+1.
		moved := func(M [][]*RationalFunc) ([][]*RationalFunc, error) {
			if f.power {
				return at(M, func(a *RationalFunc) (*RationalFunc, error) { return f.replaced(a, f.v.Add(exOne)) })
			}
			return at(M, f.derivative)
		}
		movedFirst, err := moved(first)
		if err != nil {
			return err
		}
		movedSecond, err := moved(second)
		if err != nil {
			return err
		}
		var nextFirst, nextSecond [][]*RationalFunc
		if f.power {
			nextFirst = exSum(exScaled(movedFirst, part.root), movedSecond)
			nextSecond = exSum(exScaled(movedFirst, square), exScaled(movedSecond, part.root))
		} else {
			nextFirst = exSum(movedFirst, exSum(exScaled(first, part.root), second))
			nextSecond = exSum(movedSecond, exSum(exScaled(first, square), exScaled(second, part.root)))
		}
		if !exMatEqual(nextFirst, exMatMul(f.A, first)) || !exMatEqual(nextSecond, exMatMul(f.A, second)) {
			return failed
		}
		// At t = 0 or n = 0, C = 1 and S = 0. For a power that starts at n = m, C and S follow from there.
		C, S := exOne, exZero
		for range f.zero {
			C, S = C.Mul(part.root).Add(S.Mul(square)), C.Add(S.Mul(part.root))
		}
		from := rfInt(int64(f.zero))
		constant := func(M [][]*RationalFunc) ([][]*RationalFunc, error) {
			return at(M, func(a *RationalFunc) (*RationalFunc, error) { return f.replaced(a, from) })
		}
		a, err := constant(first)
		if err != nil {
			return err
		}
		b, err := constant(second)
		if err != nil {
			return err
		}
		start = exSum(start, exSum(exScaled(a, C), exScaled(b, S)))
	}
	want := exIdentity(len(f.A))
	for range f.zero {
		want = exMatMul(want, f.A)
	}
	if !exMatEqual(start, want) {
		return failed
	}
	return nil
}

// coefficients are those of a in the powers of t or n. The denominator is free of it.
func (f *matrixFunction) coefficients(a *RationalFunc) ([]*RationalFunc, error) {
	num, err := spFromPolyMV(a.Num, f.c.g)
	if err != nil {
		return nil, err
	}
	den, err := spFromPolyMV(a.Den, f.c.g)
	if err != nil {
		return nil, err
	}
	gi := f.c.g.index[f.name]
	if spHasGenerator(den, gi) {
		return nil, errors.New("a coefficient of the function of the matrix is no polynomial")
	}
	inverse := f.c.toK(den).Inv()
	var out []*RationalFunc
	for _, p := range exCoefficientsIn(num, gi) {
		out = append(out, f.c.toK(p).Mul(inverse))
	}
	return out, nil
}

func (f *matrixFunction) replaced(a, by *RationalFunc) (*RationalFunc, error) {
	coefficients, err := f.coefficients(a)
	sum := exZero
	for k := len(coefficients) - 1; k >= 0; k-- {
		sum = sum.Mul(by).Add(coefficients[k])
	}
	return sum, err
}

func (f *matrixFunction) derivative(a *RationalFunc) (*RationalFunc, error) {
	coefficients, err := f.coefficients(a)
	sum := exZero
	for k := len(coefficients) - 1; k >= 1; k-- {
		sum = sum.Mul(f.v).Add(coefficients[k].Mul(rfInt(int64(k))))
	}
	return sum, err
}

// ---- the text ----

// entry is the entry (i, j) of the answer, a sum of coefficients times functions.
func (f *matrixFunction) entry(i, j int) string {
	type summand struct {
		coefficient *RationalFunc
		function    string
	}
	var summands []summand
	add := func(coefficient *RationalFunc, function string) {
		if !coefficient.IsZero() {
			summands = append(summands, summand{coefficient, function})
		}
	}
	for _, part := range f.parts {
		if part.square == nil {
			add(part.first[i][j], f.single(part.root))
			continue
		}
		r := f.rootOf(part.square)
		factor := NewRationalConst(r.factor)
		first, second := part.first[i][j], part.second[i][j].Mul(factor.Inv())
		root := r.text
		if r.root != nil {
			second = second.Mul(r.root.Inv())
		}
		over := "/" + root
		if r.root != nil {
			over = ""
		}
		if f.power {
			half := NewRationalConst(big.NewRat(1, 2))
			full := "(" + r.factor.RatString() + ")*" + root
			if r.negative {
				full += "*i"
			}
			base := f.c.format(part.root)
			p := fmt.Sprintf("(%s + %s)^%s", base, full, f.name)
			q := fmt.Sprintf("(%s - %s)^%s", base, full, f.name)
			add(first.Mul(half), "("+p+" + "+q+")")
			if r.negative {
				over += "/i"
			}
			add(second.Mul(half), "("+p+" - "+q+")"+over)
			continue
		}
		angle := fmt.Sprintf("(%s)*%s*%s", r.factor.RatString(), f.name, root)
		even, odd := "cosh", "sinh"
		if r.negative {
			even, odd = "cos", "sin"
		}
		growth := f.single(part.root)
		add(first, growth+"*"+even+"("+angle+")")
		add(second, growth+"*"+odd+"("+angle+")"+over)
	}
	if len(summands) == 0 {
		return "0"
	}
	// One common number under the whole sum: (exp(3*t) + exp(-t))/2.
	common := big.NewInt(1)
	if len(summands) > 1 {
		for _, s := range summands {
			q, number := ratConstant(s.coefficient)
			if !number {
				common = big.NewInt(1)
				break
			}
			if common.Cmp(big.NewInt(1)) == 0 {
				common.Set(q.Denom())
			} else if common.Cmp(q.Denom()) != 0 {
				common = big.NewInt(1)
				break
			}
		}
	}
	text := ""
	for _, s := range summands {
		c := f.c.format(s.coefficient.Mul(NewRationalConst(new(big.Rat).SetInt(common))))
		switch {
		case s.function == "1":
			text += " + (" + c + ")"
		default:
			text += " + (" + c + ")*" + s.function
		}
	}
	text = strings.TrimPrefix(text, " + ")
	if common.Cmp(big.NewInt(1)) != 0 {
		text = "(" + text + ")/" + common.String()
	}
	return text
}

// single is exp(r*t) or r^n.
func (f *matrixFunction) single(r *RationalFunc) string {
	q, number := ratConstant(r)
	switch {
	case number && !f.power && q.Sign() == 0, number && f.power && q.Cmp(big.NewRat(1, 1)) == 0:
		return "1"
	case f.power:
		return "(" + f.c.format(r) + ")^" + f.name
	}
	return "exp((" + f.c.format(r) + ")*" + f.name + ")"
}

// matrixRoot writes D as (factor*text)^2, or as minus that.
type matrixRoot struct {
	factor   *big.Rat
	text     string
	root     *RationalFunc // of text, when that is in K
	negative bool
}

func (f *matrixFunction) rootOf(D *RationalFunc) matrixRoot {
	r := matrixRoot{factor: big.NewRat(1, 1)}
	split := func(q *big.Rat) (factor *big.Rat, rest *big.Int) { // q = factor^2*rest for q > 0
		rest = new(big.Int).Mul(q.Num(), q.Denom())
		factor = new(big.Rat).SetFrac(big.NewInt(1), q.Denom())
		for p := int64(2); p < 1000; p++ {
			square := big.NewInt(p * p)
			for {
				quotient, remainder := new(big.Int).QuoRem(rest, square, new(big.Int))
				if remainder.Sign() != 0 {
					break
				}
				rest = quotient
				factor.Mul(factor, big.NewRat(p, 1))
			}
		}
		if root := new(big.Int).Sqrt(rest); new(big.Int).Mul(root, root).Cmp(rest) == 0 {
			factor.Mul(factor, new(big.Rat).SetInt(root))
			rest = big.NewInt(1)
		}
		return factor, rest
	}
	num, errN := spFromPolyMV(D.Num, f.c.g)
	den, errD := spFromPolyMV(D.Den, f.c.g)
	if errN != nil || errD != nil {
		r.text = "sqrt(" + f.c.format(D) + ")"
		return r
	}
	if q, number := ratConstant(D); number {
		r.negative = q.Sign() < 0
		factor, rest := split(new(big.Rat).Abs(q))
		r.factor, r.text = factor, "sqrt("+rest.String()+")"
		if rest.Cmp(big.NewInt(1)) == 0 {
			r.text = "1"
		}
		return r
	}
	scale := new(big.Rat).Quo(spPrimitiveScale(num, f.c.g), spPrimitiveScale(den, f.c.g))
	r.negative = scale.Sign() < 0
	factor, rest := split(new(big.Rat).Abs(scale))
	r.factor = factor
	inside := D.Mul(NewRationalConst(new(big.Rat).Quo(new(big.Rat).SetInt(rest), scale)))
	text := f.c.format(inside)
	if w, ok := perfectSquareRoot(text); ok {
		if r.root, _ = f.c.parse(w); r.root != nil {
			r.text = "(" + w + ")"
			return r
		}
	}
	r.text = "sqrt(" + text + ")"
	return r
}

// ---- polynomials and matrices over K ----

func kPolyTrim(p []*RationalFunc) []*RationalFunc {
	for len(p) > 0 && p[len(p)-1].IsZero() {
		p = p[:len(p)-1]
	}
	return p
}

func kPolyMul(a, b []*RationalFunc) []*RationalFunc {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	out := make([]*RationalFunc, len(a)+len(b)-1)
	for i := range out {
		out[i] = exZero
	}
	for i, x := range a {
		for j, y := range b {
			out[i+j] = out[i+j].Add(x.Mul(y))
		}
	}
	return kPolyTrim(out)
}

func kPolySub(a, b []*RationalFunc) []*RationalFunc {
	out := make([]*RationalFunc, max(len(a), len(b)))
	for i := range out {
		out[i] = exZero
		if i < len(a) {
			out[i] = a[i]
		}
		if i < len(b) {
			out[i] = out[i].Sub(b[i])
		}
	}
	return kPolyTrim(out)
}

func kPolyDivide(a, b []*RationalFunc) (quotient, rest []*RationalFunc) {
	rest = append([]*RationalFunc(nil), kPolyTrim(a)...)
	if len(rest) < len(b) {
		return nil, rest
	}
	inverse := b[len(b)-1].Inv()
	quotient = make([]*RationalFunc, len(rest)-len(b)+1)
	for k := len(quotient) - 1; k >= 0; k-- {
		q := rest[k+len(b)-1].Mul(inverse)
		quotient[k] = q
		for i := range b {
			rest[k+i] = rest[k+i].Sub(q.Mul(b[i]))
		}
	}
	return kPolyTrim(quotient), kPolyTrim(rest[:len(b)-1])
}

func exIdentity(n int) [][]*RationalFunc {
	out := make([][]*RationalFunc, n)
	for i := range out {
		out[i] = make([]*RationalFunc, n)
		for j := range out[i] {
			out[i][j] = exZero
		}
		out[i][i] = exOne
	}
	return out
}

func exScaled(M [][]*RationalFunc, by *RationalFunc) [][]*RationalFunc {
	out := make([][]*RationalFunc, len(M))
	for i, row := range M {
		out[i] = make([]*RationalFunc, len(row))
		for j, a := range row {
			out[i][j] = a.Mul(by)
		}
	}
	return out
}

func exSum(A, B [][]*RationalFunc) [][]*RationalFunc {
	out := make([][]*RationalFunc, len(A))
	for i, row := range A {
		out[i] = make([]*RationalFunc, len(row))
		for j, a := range row {
			out[i][j] = a.Add(B[i][j])
		}
	}
	return out
}

func exMatEqual(A, B [][]*RationalFunc) bool {
	for i, row := range A {
		for j, a := range row {
			if !a.Sub(B[i][j]).IsZero() {
				return false
			}
		}
	}
	return true
}
