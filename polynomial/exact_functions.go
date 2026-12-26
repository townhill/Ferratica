package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"regexp"
	"slices"
	"sort"
	"strconv"
	"strings"

	"ferratica/ast"
)

// Exact linear algebra on entries that are not rational functions of symbols: sin(t), exp(2*t),
// sqrt(a^2+b^2), i. The operations of exact_linalg.go and exact_eigen.go come here when an entry is
// not in K = Q(symbols).
//
// The ring. Each function value is a generator of K, or of an exTower over it with its relation:
//
//	sin(u), cos(u)    a generator s of K, and a level c with c^2 = 1 - s^2
//	sinh(u), cosh(u)  the same with c^2 = 1 + s^2; written with exp when the input has exp
//	tan, cot, sec, csc, tanh, coth, sech, csch    quotients of these
//	exp(u)            a generator of K
//	u^(p/q), sqrt(u)  the p-th power of a level r with r^q = u
//	i                 a level with i^2 = -1
//	any other call    a generator of K, by its text
//
// Arguments that are combinations of one another with rational coefficients, t and 2*t, or a, b and
// a+b, share the generators of a basis of the lattice they span, through the addition formulas.
//
// What this proves. Every relation holds for the functions, so what is zero in the ring is zero:
// sin(t)^2 + cos(t)^2 - 1 is. The converse fails when a relation is missing: log(4) - 2*log(2) is
// not zero in the ring. That never makes a result wrong. Every element that was divided by is
// recorded, as in exact_linalg.go, and exFunctions.conditions accepts a result only when all of
// these are nonzero together at a sample point, evaluated in ball arithmetic. The
// conditions can then be met, and wherever they are met every step of the computation holds. A
// recorded constant must itself be nonzero, and is then no condition. When no sample point shows
// it, whether the quantity is 0 is not decided and the matrix is declined.

type exKernelKind int

const (
	kernelOpaque exKernelKind = iota
	kernelExp
	kernelSine      // of K; partner is the level of the cosine
	kernelCosine    // a level
	kernelHypSine   // of K
	kernelHypCosine // a level
	kernelRoot      // a level
	kernelUndefined // the value of a function without a definition, f(t)
	kernelNorm      // the root of a square that is nonzero by another condition (exact_orthogonal.go)
)

type exKernel struct {
	symbol  string // its name in K
	text    string // how it prints
	arg     string // the argument of exp, for its powers
	kind    exKernelKind
	partner int // the index of the cosine of a sine, and of the sine of a cosine
}

// exFunctions reads entries into a tower and prints its elements.
type exFunctions struct {
	c       *exCtx
	t       *exTower
	prefix  string // of the names of the kernels
	kernels []*exKernel
	levels  []int          // the kernel of each level of t
	index   map[string]int // kernels by identity
	// The bases of the arguments, by class ("exp", "trig", "hyp") and height of the argument.
	bases    map[string][]exArgument
	hasExp   bool
	names    map[string]bool // the symbols of the input
	divisors []exDivisor
}

// exDivisor is an element that was divided by, with the numerator of its norm.
type exDivisor struct {
	value *RationalFunc
	norm  *PolyMV
}

// exArgument is an argument of exp, sin, ...: a combination of monomials with rational coefficients.
type exArgument struct {
	coef map[string]*big.Rat
	text string
}

const (
	// exMaxMultiple bounds n in sin(n*u) and exp(n*u) for the generators at u.
	exMaxMultiple = 64
	// exMaxDimension bounds the dimension of the tower over K.
	// CLAUDE.md section 7 override (work limit): the arithmetic is right in any dimension, but an
	// inverse takes the cube of it. A larger one is declined.
	exMaxDimension = 64
)

// readFunctions reads a matrix and a right-hand side (empty for none) with functions as entries.
func readFunctions(matrixRaw, rhsRaw string) (f *exFunctions, A [][]exElem, b []exElem, err error) {
	rows, err := parseSymbolicMatrix(matrixRaw)
	if err != nil {
		return nil, nil, nil, exInputErr("%v", err)
	}
	var rhs []string
	if rhsRaw != "" {
		if rhs, err = parseBracketCSVList(rhsRaw); err != nil {
			return nil, nil, nil, exInputErr("--rhs: %v", err)
		}
	}
	f = &exFunctions{c: newExCtx(), index: map[string]int{}, bases: map[string][]exArgument{}}
	f.t = &exTower{c: f.c, record: f.inverted}
	parse := func(text, where string) (ast.Expr, error) {
		e, err := parseStandaloneExpr(text)
		if err != nil {
			return nil, exInputErr("%s: cannot read %q: %v", where, text, err)
		}
		return e, nil
	}
	parsed := make([][]ast.Expr, len(rows)+1)
	where := func(i, j int) string {
		if i == len(rows) {
			return fmt.Sprintf("--rhs entry %d", j)
		}
		return fmt.Sprintf("matrix entry (%d,%d)", i, j)
	}
	f.names = map[string]bool{}
	for i, row := range append(slices.Clone(rows), rhs) {
		for j, text := range row {
			e, err := parse(text, where(i, j))
			if err != nil {
				return nil, nil, nil, err
			}
			collectSymbolNames(e, f.names)
			parsed[i] = append(parsed[i], e)
		}
	}
	for f.prefix = "zzF"; ; f.prefix += "F" {
		if !slices.ContainsFunc(sortedKeys(f.names), func(n string) bool { return strings.HasPrefix(n, f.prefix) }) {
			break
		}
	}
	if err := f.collectArguments(parsed); err != nil {
		return nil, nil, nil, err
	}
	for i, row := range parsed {
		var values []exElem
		for j, e := range row {
			v, err := f.read(e)
			if err != nil {
				var in *ExactInputError
				if errors.As(err, &in) {
					return nil, nil, nil, exInputErr("%s: %s", where(i, j), in.Msg)
				}
				return nil, nil, nil, fmt.Errorf("%s: %w", where(i, j), err)
			}
			values = append(values, v)
		}
		if i == len(rows) {
			b = values
		} else {
			A = append(A, values)
		}
	}
	return f, A, b, nil
}

// exMultiple is an integer of moderate size.
func exMultiple(r *big.Rat) (int, bool) {
	if !r.IsInt() || r.Num().CmpAbs(big.NewInt(exMaxMultiple)) > 0 {
		return 0, false
	}
	return int(r.Num().Int64()), true
}

// --- kernels ---

func (f *exFunctions) kernel(identity string, k exKernel) (int, bool) {
	if i, ok := f.index[identity]; ok {
		return i, false
	}
	k.symbol = f.prefix + strconv.Itoa(len(f.kernels)+100)
	f.kernels = append(f.kernels, &k)
	f.index[identity] = len(f.kernels) - 1
	return len(f.kernels) - 1, true
}

// inK is the element of a kernel that is a generator of K.
func (f *exFunctions) inK(k int) exElem {
	return f.t.fromK(f.symbol(k))
}

// level adjoins kernel k with k^len(lower) = -sum lower[j]*k^j.
func (f *exFunctions) level(k int, lower []exElem) error {
	if f.t.dim()*len(lower) > exMaxDimension {
		return fmt.Errorf("the entries need an algebraic extension of degree above %d", exMaxDimension)
	}
	f.t = f.t.extend(lower)
	f.levels = append(f.levels, k)
	return nil
}

func (f *exFunctions) levelOf(k int) exElem { return f.t.gen(slices.Index(f.levels, k)) }

func (f *exFunctions) constant(r *big.Rat) exElem { return f.t.fromK(NewRationalConst(r)) }

func (f *exFunctions) one() exElem { return f.t.fromK(exOne) }

func (f *exFunctions) power(u exElem, n int) (exElem, error) {
	if n < 0 {
		if exIsZero(u) {
			return nil, exInputErr("division by zero")
		}
		inv, err := f.t.inv(u)
		if err != nil {
			return nil, err
		}
		u, n = inv, -n
	}
	out := f.one()
	for ; n > 0; n >>= 1 {
		if n&1 == 1 {
			out = f.t.mul(out, u)
		}
		if n > 1 {
			u = f.t.mul(u, u)
		}
	}
	return out, nil
}

// exFunctionClass is the class of a function whose arguments are combined, or "".
func exFunctionClass(name string) string {
	switch name {
	case "exp":
		return "exp"
	case "sin", "cos", "tan", "cot", "sec", "csc":
		return "trig"
	case "sinh", "cosh", "tanh", "coth", "sech", "csch":
		return "hyp"
	}
	return ""
}

// functionCall is the class, the name and the argument of a call of one of these functions. e^u is exp(u).
func (f *exFunctions) functionCall(e ast.Expr) (class, name string, arg ast.Expr) {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 || ast.IsListCall(n) || ast.IsDerivativeCall(n) {
			return "", "", nil
		}
		name = strings.ToLower(n.Callee.Name)
		class, arg = exFunctionClass(name), n.Args[0]
	case *ast.BinaryExpr:
		if s, ok := n.Left.(*ast.Symbol); ok && n.Op == ast.BinaryPow && s.Name == "e" {
			if _, whole := spSmallInteger(n.Right); !whole {
				class, name, arg = "exp", "exp", n.Right
			}
		}
	}
	if class == "hyp" && f.hasExp {
		class = "exp"
	}
	if class == "" {
		return "", "", nil
	}
	return class, name, arg
}

// height is the depth to which functions with combined arguments are nested in e.
func (f *exFunctions) height(e ast.Expr) int {
	h := 0
	switch n := e.(type) {
	case *ast.UnaryExpr:
		h = f.height(n.Expr)
	case *ast.BinaryExpr:
		h = max(f.height(n.Left), f.height(n.Right))
	case *ast.CallExpr:
		for _, a := range n.Args {
			h = max(h, f.height(a))
		}
	}
	if class, _, _ := f.functionCall(e); class != "" {
		h++
	}
	return h
}

// collectArguments finds a basis for the arguments of each class and height.
func (f *exFunctions) collectArguments(rows [][]ast.Expr) error {
	walk := func(visit func(ast.Expr)) {
		for _, row := range rows {
			for _, e := range row {
				mapExprAST(e, func(n ast.Expr) ast.Expr {
					visit(n)
					return n
				})
			}
		}
	}
	found := false
	walk(func(n ast.Expr) {
		if class, _, _ := f.functionCall(n); class == "exp" {
			found = true
		}
	})
	f.hasExp = found
	args := map[string][]exArgument{}
	var err error
	walk(func(n ast.Expr) {
		class, _, arg := f.functionCall(n)
		if class == "" || err != nil {
			return
		}
		var a exArgument
		if a, err = readArgument(arg); err == nil && len(a.coef) > 0 {
			key := class + strconv.Itoa(f.height(arg))
			args[key] = append(args[key], a)
		}
	})
	if err != nil {
		return err
	}
	for key, list := range args {
		f.bases[key] = argumentBasis(list)
	}
	return nil
}

// readArgument writes u as a combination of monomials over a common denominator.
func readArgument(e ast.Expr) (exArgument, error) {
	a := exArgument{coef: map[string]*big.Rat{}, text: ast.Format(e)}
	if text, _, err := ExpandFlatString(a.text); err == nil {
		a.text = text
	}
	g := newSpGens()
	frac, err := spFractionFromAST(e, func(n ast.Expr) (*spPoly, bool, error) {
		if b, ok := n.(*ast.BinaryExpr); ok {
			if b.Op != ast.BinaryPow {
				return nil, false, nil
			}
			if _, whole := spSmallInteger(b.Right); whole {
				return nil, false, nil
			}
		} else if _, ok := n.(*ast.UnaryExpr); ok {
			return nil, false, nil
		}
		p, err := spFromAST(n, g, true)
		return p, true, err
	})
	if err != nil {
		return a, err
	}
	if frac.den.isZero() {
		return a, exInputErr("division by zero")
	}
	r := NewRationalFunc(spToPolyMV(frac.num, g), spToPolyMV(frac.den, g))
	if r.IsZero() {
		return a, nil
	}
	num, err := spFromPolyMV(r.Num, g)
	if err != nil {
		return a, err
	}
	den, err := spFromPolyMV(r.Den, g)
	if err != nil {
		return a, err
	}
	scale := new(big.Rat).Inv(spPrimitiveScale(den, g))
	num.scaleBy(scale)
	den.scaleBy(scale)
	below, terms := den.format(g)
	if terms > 1 || len(below) > 1 && !exAtomic(below) {
		below = "(" + below + ")"
	}
	for key, c := range num.terms {
		one := spZero()
		one.terms[key] = big.NewInt(1)
		text, _ := one.format(g)
		if below != "1" {
			text += "/" + below
		}
		a.coef[text] = new(big.Rat).SetFrac(c, num.den)
	}
	return a, nil
}

// argumentBasis is a basis of the lattice that the arguments span: the arguments themselves when they
// are independent, up to sign, and else the rows of the Hermite normal form.
func argumentBasis(args []exArgument) []exArgument {
	keys := map[string]bool{}
	var list []exArgument
	seen := map[string]bool{}
	for _, a := range args {
		id, negative := a.identity(1), a.identity(-1)
		if seen[id] || seen[negative] {
			continue
		}
		seen[id] = true
		list = append(list, a)
		for k := range a.coef {
			keys[k] = true
		}
	}
	columns := sortedKeys(keys)
	common := big.NewInt(1)
	for _, a := range list {
		for _, c := range a.coef {
			g := new(big.Int).GCD(nil, nil, common, c.Denom())
			common.Mul(common, new(big.Int).Quo(c.Denom(), g))
		}
	}
	M := make([][]*big.Int, len(list))
	for i, a := range list {
		M[i] = make([]*big.Int, len(columns))
		for j, k := range columns {
			M[i][j] = new(big.Int)
			if c := a.coef[k]; c != nil {
				M[i][j].Quo(new(big.Int).Mul(c.Num(), common), c.Denom())
			}
		}
	}
	rank := 0
	for col := 0; col < len(columns) && rank < len(M); col++ {
		for {
			best := -1
			for i := rank; i < len(M); i++ {
				if M[i][col].Sign() != 0 && (best < 0 || M[i][col].CmpAbs(M[best][col]) < 0) {
					best = i
				}
			}
			if best < 0 {
				break
			}
			M[rank], M[best] = M[best], M[rank]
			clear := true
			for i := rank + 1; i < len(M); i++ {
				if M[i][col].Sign() == 0 {
					continue
				}
				q := new(big.Int).Quo(M[i][col], M[rank][col])
				for j := range M[i] {
					M[i][j].Sub(M[i][j], new(big.Int).Mul(q, M[rank][j]))
				}
				clear = clear && M[i][col].Sign() == 0
			}
			if clear {
				rank++
				break
			}
		}
	}
	if rank == len(list) {
		return list
	}
	var out []exArgument
	for _, row := range M[:rank] {
		b := exArgument{coef: map[string]*big.Rat{}}
		sign := 0
		var text strings.Builder
		for j, v := range row {
			if v.Sign() == 0 {
				continue
			}
			if sign == 0 {
				sign = v.Sign()
			}
			c := new(big.Rat).SetFrac(new(big.Int).Mul(v, big.NewInt(int64(sign))), common)
			b.coef[columns[j]] = c
			fmt.Fprintf(&text, "+(%s)*(%s)", c.RatString(), columns[j])
		}
		b.text = text.String()[1:]
		if flat, _, err := ExpandFlatString(b.text); err == nil {
			b.text = flat
		}
		out = append(out, b)
	}
	return out
}

func (a exArgument) identity(sign int64) string {
	parts := make([]string, 0, len(a.coef))
	for k, c := range a.coef {
		parts = append(parts, k+":"+new(big.Rat).Mul(c, big.NewRat(sign, 1)).RatString())
	}
	sort.Strings(parts)
	return strings.Join(parts, ";")
}

// inBasis writes a as an integer combination of the basis.
func (a exArgument) inBasis(basis []exArgument) ([]int, error) {
	keys := map[string]bool{}
	for _, b := range append([]exArgument{a}, basis...) {
		for k := range b.coef {
			keys[k] = true
		}
	}
	columns := sortedKeys(keys)
	// One equation for each monomial: sum_b n_b*b = a, solved over Q.
	M := make([][]*RationalFunc, len(columns))
	at := func(b exArgument, k string) *RationalFunc {
		if c := b.coef[k]; c != nil {
			return NewRationalConst(c)
		}
		return exZero
	}
	rhs := make([]exElem, len(columns))
	for i, k := range columns {
		for _, b := range basis {
			M[i] = append(M[i], at(b, k))
		}
		rhs[i] = exElem{at(a, k)}
	}
	t := &exTower{c: newExCtx()}
	sol, err := t.linsolve(t.lift(M), rhs)
	if err != nil {
		return nil, err
	}
	out := make([]int, len(basis))
	for i := range out {
		if !sol.consistent {
			return nil, fmt.Errorf("the argument %s is not in the basis found for it", a.text)
		}
		n, ok := exMultiple(exConstant(sol.particular[i][0]))
		if !ok {
			return nil, fmt.Errorf("the arguments of the functions have multiples above %d of a common part", exMaxMultiple)
		}
		out[i] = n
	}
	return out, nil
}

// --- reading ---

func (f *exFunctions) read(e ast.Expr) (exElem, error) {
	if class, name, arg := f.functionCall(e); class != "" {
		return f.readFunction(class, name, arg)
	}
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return f.constant(n.Value), nil
	case *ast.ComplexLiteral:
		z, ok := complexLiteralExact(n)
		if !ok {
			return nil, fmt.Errorf("%s is not an exact number", ast.Format(e))
		}
		i, err := f.imaginaryUnit()
		if err != nil {
			return nil, err
		}
		return f.t.add(f.constant(z.re), f.t.mul(f.constant(z.im), i), 1), nil
	case *ast.Symbol:
		if n.Name == "i" || n.Name == "I" {
			return f.imaginaryUnit()
		}
		i, err := f.c.g.intern(n.Name, false, true)
		if err != nil {
			return nil, err
		}
		return f.t.fromK(f.c.toK(spGen(i))), nil
	case *ast.UnaryExpr:
		u, err := f.read(n.Expr)
		if err == nil && n.Op == ast.UnaryMinus {
			u = f.t.neg(u)
		}
		return u, err
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			return f.readPower(n)
		}
		l, err := f.read(n.Left)
		if err != nil {
			return nil, err
		}
		r, err := f.read(n.Right)
		if err != nil {
			return nil, err
		}
		switch n.Op {
		case ast.BinaryAdd:
			return f.t.add(l, r, 1), nil
		case ast.BinarySub:
			return f.t.add(l, r, -1), nil
		case ast.BinaryMul:
			return f.t.mul(l, r), nil
		case ast.BinaryDiv:
			if r, err = f.power(r, -1); err != nil {
				return nil, err
			}
			return f.t.mul(l, r), nil
		}
	case *ast.CallExpr:
		if n.Callee == nil || ast.IsListCall(n) || ast.IsPiecewiseCall(n) {
			break
		}
		if strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 {
			return f.root(n.Args[0], 2)
		}
		return f.opaque(e, ast.IsDerivativeCall(n) || diffUndefinedFunction(n.Callee.Name))
	}
	return nil, fmt.Errorf("%s is not a number or a function value that can be calculated with", ast.Format(e))
}

func (f *exFunctions) opaque(e ast.Expr, undefined bool) (exElem, error) {
	text, err := spExpandedText(e)
	if err != nil {
		text = ast.Format(e)
	}
	kind := kernelOpaque
	if undefined {
		kind = kernelUndefined
	}
	k, _ := f.kernel("call "+text, exKernel{text: text, kind: kind})
	return f.inK(k), nil
}

func (f *exFunctions) imaginaryUnit() (exElem, error) {
	k, fresh := f.kernel("i", exKernel{text: "i", kind: kernelRoot})
	if fresh {
		if err := f.level(k, []exElem{f.one(), f.t.zero()}); err != nil {
			return nil, err
		}
	}
	return f.levelOf(k), nil
}

func (f *exFunctions) readPower(n *ast.BinaryExpr) (exElem, error) {
	if exp, ok := spSmallInteger(n.Right); ok {
		if max(exp, -exp) > exMaxMultiple {
			return nil, fmt.Errorf("the power %s is above the limit of %d for entries with functions", ast.Format(n), exMaxMultiple)
		}
		u, err := f.read(n.Left)
		if err != nil {
			return nil, err
		}
		return f.power(u, exp)
	}
	if _, z := foldNumbers(n.Right); z != nil && z.im.Sign() == 0 {
		q := z.re.Denom()
		if p, ok := exMultiple(new(big.Rat).SetInt(z.re.Num())); ok && q.Cmp(big.NewInt(12)) <= 0 {
			// u^(p/q) = exp(p/q*log(u)) is the p-th power of u^(1/q) on the principal branch.
			r, err := f.root(n.Left, int(q.Int64()))
			if err != nil {
				return nil, err
			}
			return f.power(r, p)
		}
	}
	return f.opaque(n, false)
}

// root is the principal q-th root of an expression. A positive rational factor is taken out, which
// holds on the principal branch, and split into primes, so that sqrt(8) is 2*sqrt(2).
func (f *exFunctions) root(e ast.Expr, q int) (exElem, error) {
	u, err := f.read(e)
	if err != nil {
		return nil, err
	}
	u = f.t.pad(u)
	if exIsZero(u) {
		return f.t.zero(), nil
	}
	out := f.one()
	if exIsZero(u[1:]) {
		num, err := spFromPolyMV(u[0].Num, f.c.g)
		if err != nil {
			return nil, err
		}
		den, err := spFromPolyMV(u[0].Den, f.c.g)
		if err != nil {
			return nil, err
		}
		content := new(big.Rat).Quo(spPrimitiveScale(num, f.c.g), spPrimitiveScale(den, f.c.g))
		content.Abs(content)
		if out, err = f.rationalRoot(content, q); err != nil {
			return nil, err
		}
		u = f.t.fromK(u[0].Mul(NewRationalConst(new(big.Rat).Inv(content))))
		if u[0].IsOne() {
			return out, nil
		}
		if u[0].Neg().IsOne() && q == 2 {
			i, err := f.imaginaryUnit()
			return f.t.mul(out, i), err
		}
	}
	text := f.text(u)
	name := "sqrt(" + text + ")"
	if q != 2 {
		name = "(" + text + ")^(1/" + strconv.Itoa(q) + ")"
	}
	k, fresh := f.kernel("root "+name, exKernel{text: name, kind: kernelRoot})
	if fresh {
		lower := make([]exElem, q)
		for j := range lower {
			lower[j] = f.t.zero()
		}
		lower[0] = f.t.neg(u)
		if err := f.level(k, lower); err != nil {
			return nil, err
		}
	}
	return f.t.mul(out, f.levelOf(k)), nil
}

// rationalRoot is the q-th root of r > 0, as a rational multiple of roots of primes.
func (f *exFunctions) rationalRoot(r *big.Rat, q int) (exElem, error) {
	out := f.one()
	for sign, n := range map[int]*big.Int{1: r.Num(), -1: r.Denom()} {
		rest := new(big.Int).Set(n)
		take := func(p *big.Int, exp int) error {
			whole, part := exp/q, exp%q
			factor := f.constant(new(big.Rat).SetInt(new(big.Int).Exp(p, big.NewInt(int64(whole)), nil)))
			if part > 0 {
				name := "sqrt(" + p.String() + ")"
				if q != 2 {
					name = p.String() + "^(1/" + strconv.Itoa(q) + ")"
				}
				k, fresh := f.kernel("root "+name, exKernel{text: name, kind: kernelRoot})
				if fresh {
					lower := make([]exElem, q)
					for j := range lower {
						lower[j] = f.t.zero()
					}
					lower[0] = f.constant(new(big.Rat).Neg(new(big.Rat).SetInt(p)))
					if err := f.level(k, lower); err != nil {
						return err
					}
				}
				power, err := f.power(f.levelOf(k), part)
				if err != nil {
					return err
				}
				factor = f.t.mul(factor, power)
			}
			if sign < 0 {
				var err error
				if factor, err = f.power(factor, -1); err != nil {
					return err
				}
			}
			out = f.t.mul(out, factor)
			return nil
		}
		for p := int64(2); p < 10000 && rest.Cmp(big.NewInt(1)) > 0; p++ {
			prime, exp := big.NewInt(p), 0
			for {
				quo, rem := new(big.Int).QuoRem(rest, prime, new(big.Int))
				if rem.Sign() != 0 {
					break
				}
				rest, exp = quo, exp+1
			}
			if exp > 0 {
				if err := take(prime, exp); err != nil {
					return nil, err
				}
			}
		}
		if rest.Cmp(big.NewInt(1)) > 0 {
			// What has no prime factor below 10000 is taken as one number.
			if err := take(rest, 1); err != nil {
				return nil, err
			}
		}
	}
	return out, nil
}

func (f *exFunctions) readFunction(class, name string, arg ast.Expr) (exElem, error) {
	a, err := readArgument(arg)
	if err != nil {
		return nil, err
	}
	basis := f.bases[class+strconv.Itoa(f.height(arg))]
	n := make([]int, len(basis))
	if len(a.coef) > 0 {
		if n, err = a.inBasis(basis); err != nil {
			return nil, err
		}
	}
	if class == "exp" {
		value := f.one()
		for i, b := range basis {
			if n[i] == 0 {
				continue
			}
			k, _ := f.kernel("exp "+b.text, exKernel{text: "exp(" + b.text + ")", arg: b.text, kind: kernelExp})
			power, err := f.power(f.inK(k), n[i])
			if err != nil {
				return nil, err
			}
			value = f.t.mul(value, power)
		}
		if name == "exp" {
			return value, nil
		}
		inverse, err := f.power(value, -1)
		if err != nil {
			return nil, err
		}
		half := f.constant(big.NewRat(1, 2))
		return f.quotient(name, f.t.mul(half, f.t.add(value, inverse, -1)), f.t.mul(half, f.t.add(value, inverse, 1)))
	}
	// The sum and the multiples by (c + s*j)(c' + s'*j) with j^2 = -1, or j^2 = 1 for the hyperbolic ones.
	sign := -1
	if class == "hyp" {
		sign = 1
	}
	s, c := f.t.zero(), f.one()
	for i, b := range basis {
		if n[i] == 0 {
			continue
		}
		s1, c1, err := f.sineAndCosine(class, b)
		if err != nil {
			return nil, err
		}
		if n[i] < 0 {
			s1 = f.t.neg(s1)
		}
		for m := max(n[i], -n[i]); m > 0; m-- {
			s, c = f.t.add(f.t.mul(s, c1), f.t.mul(c, s1), 1), f.t.add(f.t.mul(c, c1), f.t.mul(s, s1), sign)
		}
	}
	return f.quotient(name, s, c)
}

func (f *exFunctions) sineAndCosine(class string, b exArgument) (s, c exElem, err error) {
	sine, cosine, sineKind, cosineKind, sign := "sin", "cos", kernelSine, kernelCosine, 1
	if class == "hyp" {
		sine, cosine, sineKind, cosineKind, sign = "sinh", "cosh", kernelHypSine, kernelHypCosine, -1
	}
	if class == "trig" && len(b.coef) == 1 && b.coef["pi"] != nil {
		// sin(pi/5) is a number with a value in radicals; one without stays a kernel.
		values := make([]exElem, 2)
		for i, name := range []string{sine, cosine} {
			text, err := SimplifyExactString(name + "(" + b.text + ")")
			if err != nil {
				break
			}
			value, err := parseStandaloneExpr(text)
			if err != nil || f.height(value) > 0 {
				break
			}
			if values[i], err = f.read(value); err != nil {
				return nil, nil, err
			}
		}
		if values[0] != nil && values[1] != nil {
			return values[0], values[1], nil
		}
	}
	ks, fresh := f.kernel(sine+" "+b.text, exKernel{text: sine + "(" + b.text + ")", kind: sineKind})
	if fresh {
		kc, _ := f.kernel(cosine+" "+b.text, exKernel{text: cosine + "(" + b.text + ")", kind: cosineKind, partner: ks})
		f.kernels[ks].partner = kc
		s = f.inK(ks)
		// c^2 + (s^2 - 1) = 0, and c^2 - (s^2 + 1) = 0 for the hyperbolic ones.
		square := f.t.mul(s, s)
		if sign < 0 {
			square = f.t.neg(square)
		}
		if err := f.level(kc, []exElem{f.t.add(square, f.one(), -1), f.t.zero()}); err != nil {
			return nil, nil, err
		}
	}
	return f.inK(ks), f.levelOf(f.kernels[ks].partner), nil
}

// quotient is the function of that name with sine s and cosine c.
func (f *exFunctions) quotient(name string, s, c exElem) (exElem, error) {
	over := func(u, v exElem) (exElem, error) {
		inv, err := f.power(v, -1)
		if err != nil {
			return nil, err
		}
		return f.t.mul(u, inv), nil
	}
	switch strings.TrimSuffix(name, "h") {
	case "sin":
		return s, nil
	case "cos":
		return c, nil
	case "tan":
		return over(s, c)
	case "cot":
		return over(c, s)
	case "sec":
		return over(f.one(), c)
	default: // csc
		return over(f.one(), s)
	}
}

// --- printing ---

// symbolic writes an element as a fraction in the symbols, with the levels as further symbols, and
// 1 - sin(u)^2 as cos(u)^2 where it is a factor.
func (f *exFunctions) symbolic(u exElem) *RationalFunc {
	u = f.t.pad(u)
	sum := exZero
	for idx, coeff := range u {
		if coeff.IsZero() {
			continue
		}
		rest := idx
		for l, d := range f.t.deg {
			for e := rest % d; e > 0; e-- {
				coeff = coeff.Mul(f.symbol(f.levels[l]))
			}
			rest /= d
		}
		sum = sum.Add(coeff)
	}
	if sum.IsZero() {
		return sum
	}
	for k, kernel := range f.kernels {
		if kernel.kind != kernelSine && kernel.kind != kernelHypSine {
			continue
		}
		s, c := f.symbol(k), f.symbol(kernel.partner)
		square := exOne.Sub(s.Mul(s))
		if kernel.kind == kernelHypSine {
			square = exOne.Add(s.Mul(s))
		}
		divides := func(p *PolyMV) bool {
			return NewRationalFunc(p, NewPolyConst(big.NewRat(1, 1))).Mul(square.Inv()).Den.IsConstant()
		}
		for !sum.Num.IsConstant() && divides(sum.Num) {
			sum = sum.Mul(square.Inv()).Mul(c).Mul(c)
		}
		for !sum.Den.IsConstant() && divides(sum.Den) {
			sum = sum.Mul(square).Mul(c.Inv()).Mul(c.Inv())
		}
	}
	return sum
}

func (f *exFunctions) text(u exElem) string { return f.fraction(f.symbolic(u)) }

// fraction is exCtx.format, without parentheses around a power as the denominator.
func (f *exFunctions) fraction(r *RationalFunc) string {
	text := f.c.format(r)
	if at := strings.LastIndex(text, "/("); at >= 0 && strings.HasSuffix(text, ")") {
		if name, exp, ok := strings.Cut(text[at+2:len(text)-1], "^"); ok && exAtomic(name) && exAtomic(exp) {
			text = text[:at+1] + name + "^" + exp
		}
	}
	return f.shown(text)
}

// symbol is a kernel as an element of K.
func (f *exFunctions) symbol(k int) *RationalFunc {
	i, _ := f.c.g.intern(f.kernels[k].symbol, false, true)
	return f.c.toK(spGen(i))
}

// shown puts the text of each kernel for its symbol.
func (f *exFunctions) shown(text string) string { return f.show(text, false) }

// show is shown; with values, the functions without a definition keep their symbols, which stand for any
// value.
func (f *exFunctions) show(text string, values bool) string {
	pattern := regexp.MustCompile(regexp.QuoteMeta(f.prefix) + `(\d+)(?:\^(\d+))?`)
	whole := false
	out := pattern.ReplaceAllStringFunc(text, func(found string) string {
		m := pattern.FindStringSubmatch(found)
		n, _ := strconv.Atoi(m[1])
		k := f.kernels[n-100]
		whole = found == text
		switch {
		case values && k.kind == kernelUndefined:
			return found
		case k.kind == kernelExp && m[2] != "":
			if arg, _, err := ExpandFlatString(m[2] + "*(" + k.arg + ")"); err == nil {
				return "exp(" + arg + ")"
			}
		case k.kind == kernelExp || exAtomic(k.text):
		case whole && m[2] == "":
			return k.text
		default:
			found = "(" + k.text + ")"
			if m[2] != "" {
				found += "^" + m[2]
			}
			return found
		}
		if m[2] != "" {
			return k.text + "^" + m[2]
		}
		return k.text
	})
	return out
}

func (f *exFunctions) texts(rows [][]exElem) [][]string {
	out := make([][]string, len(rows))
	for i, row := range rows {
		out[i] = make([]string, len(row))
		for j, u := range row {
			out[i][j] = f.text(u)
		}
	}
	return out
}

// --- conditions ---

// inverted records that u was divided by. Where u is not zero, the computation done with the values of
// the functions gives what the ring gives, also at points where the norm of u vanishes and the form
// adjoint/norm of its inverse is not defined: both sides of each identity are continuous there. So the
// condition is u != 0; the denominators that are printed are recorded by exCtx.format. An element with
// the root of a factor of the characteristic polynomial in it is recorded by its norm.
func (f *exFunctions) inverted(t *exTower, u exElem, norm *PolyMV) {
	if f.c.silent > 0 {
		return
	}
	if t.dim() != f.t.dim() {
		f.c.requireNonzero(norm)
		return
	}
	f.divisors = append(f.divisors, exDivisor{f.symbolic(u), norm})
}

// factorsOf is what exCtx records for one quantity.
func (f *exFunctions) factorsOf(p *PolyMV) []string {
	own := &exCtx{g: f.c.g, seen: map[string]bool{}, required: map[string]bool{}}
	own.requireNonzero(p)
	out := make([]string, len(own.conds))
	for i, cond := range own.conds {
		out[i] = strings.TrimSuffix(cond, " != 0")
	}
	return out
}

// squareFactors are the factors of 1 - sin(u)^2 or 1 + sinh(u)^2, the square of the partner of k, or nil.
func (k *exKernel) squareFactors() []string {
	switch k.kind {
	case kernelSine:
		return []string{k.symbol + " - 1", k.symbol + " + 1"}
	case kernelHypSine:
		return []string{k.symbol + "^2 + 1"}
	}
	return nil
}

// quantities are the texts, in the symbols, of all that must not be zero: the recorded denominators and
// the divisors. A divisor whose norm is not zero because of the denominators is left out.
func (f *exFunctions) quantities() []string {
	raw := make([]string, 0, len(f.c.conds))
	for _, cond := range f.c.conds {
		raw = append(raw, strings.TrimSuffix(cond, " != 0"))
	}
	missing := func(all []string) func(string) bool {
		return func(s string) bool { return !slices.Contains(all, s) }
	}
	known := slices.Clone(raw)
	for _, k := range f.kernels {
		if k.squareFactors() != nil && slices.Contains(raw, f.kernels[k.partner].symbol) {
			known = append(known, k.squareFactors()...)
		}
	}
	for _, d := range f.divisors {
		if slices.ContainsFunc(f.factorsOf(d.norm), missing(known)) {
			raw = append(append(raw, f.factorsOf(d.value.Num)...), f.factorsOf(d.value.Den)...)
		}
	}
	// sin(u) - 1 and sin(u) + 1 are nonzero exactly where cos(u) is.
	for _, k := range f.kernels {
		factors := k.squareFactors()
		if factors == nil || slices.ContainsFunc(factors, missing(raw)) {
			continue
		}
		raw = slices.DeleteFunc(raw, func(s string) bool { return slices.Contains(factors, s) })
		raw = append(raw, f.kernels[k.partner].symbol)
	}
	raw = slices.DeleteFunc(raw, func(s string) bool { // exp has no zero
		return slices.ContainsFunc(f.kernels, func(k *exKernel) bool {
			return (k.kind == kernelExp || k.kind == kernelNorm) && k.symbol == s
		})
	})
	slices.Sort(raw)
	return slices.Compact(raw)
}

// exSamples are the points at which conditions are tried: the k-th symbol has the value
// start + k*step. The numbers have no meaning beyond being unlikely zeros.
var exSamples = []struct{ start, step, imagStart, imagStep *big.Rat }{
	{big.NewRat(37, 100), big.NewRat(23, 100), new(big.Rat), new(big.Rat)},
	{big.NewRat(131, 100), big.NewRat(47, 100), new(big.Rat), new(big.Rat)},
	{big.NewRat(29, 10), big.NewRat(113, 100), new(big.Rat), new(big.Rat)},
	{big.NewRat(-83, 100), big.NewRat(71, 100), new(big.Rat), new(big.Rat)},
	{big.NewRat(41, 100), big.NewRat(17, 100), big.NewRat(29, 100), big.NewRat(1, 20)},
}

func exSamplePoint(names map[string]bool, sample int) map[string]Coordinate {
	point := map[string]Coordinate{}
	at := func(start, step *big.Rat, k int) string {
		x := new(big.Rat).Mul(step, big.NewRat(int64(k), 1))
		return x.Add(x, start).FloatString(4)
	}
	p := exSamples[sample]
	for k, name := range sortedKeys(names) {
		if diffConstantName(name) {
			continue
		}
		if c, err := ReadCoordinate(at(p.start, p.step, k), at(p.imagStart, p.imagStep, k)); err == nil {
			point[name] = c
		}
	}
	return point
}

// exNonzeroAt reports whether the value of text at a point is certainly not 0. The evaluator works with
// balls and says how many digits of the value are certain.
func exNonzeroAt(text string, point map[string]Coordinate) (nonzero, ok bool) {
	ev, err := NewDigitsEvaluator(text, "")
	if err != nil {
		return false, false
	}
	v := ev.Eval(point, 10)
	if v.Kind != ValueFound {
		return false, false
	}
	for _, part := range []string{v.Re, v.Im} {
		x, _, err := big.ParseFloat(part, 10, 64, big.ToNearestEven)
		if err == nil && x.Sign() != 0 && v.Digits > 0 {
			return true, true
		}
	}
	return false, true
}

// conditions is exCtx.conditions with the text of the functions, after the check in the file comment.
func (f *exFunctions) conditions() ([]string, error) {
	type condition struct {
		text    string // shown
		value   string // with symbols for the undefined functions
		symbols map[string]bool
	}
	var conds []condition
	for _, s := range f.quantities() {
		c := condition{text: f.shown(s), value: s, symbols: map[string]bool{}}
		c.value = f.show(s, true)
		e, err := parseStandaloneExpr(c.value)
		if err != nil {
			return nil, fmt.Errorf("whether %s is 0 could not be decided (%v)", c.text, err)
		}
		collectSymbolNames(e, c.symbols)
		for name := range c.symbols {
			if diffConstantName(name) {
				delete(c.symbols, name)
			}
		}
		conds = append(conds, c)
	}
	names := map[string]bool{}
	for _, c := range conds {
		for name := range c.symbols {
			names[name] = true
		}
	}
	failed := ""
	for sample := range exSamples {
		point := exSamplePoint(names, sample)
		failed = ""
		for _, c := range conds {
			if nonzero, ok := exNonzeroAt(c.value, point); !ok || !nonzero {
				failed = c.text
				break
			}
		}
		if failed == "" {
			break
		}
	}
	if failed != "" {
		return nil, fmt.Errorf("whether %s is 0 could not be decided", failed)
	}
	var out []string
	for _, c := range conds {
		if len(c.symbols) > 0 {
			out = append(out, c.text+" != 0")
		}
	}
	sort.Strings(out)
	return slices.Compact(out), nil
}
