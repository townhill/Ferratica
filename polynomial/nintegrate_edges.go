package polynomial

// The edges of a multiple integral: where the integrand of nintegrate_multiple.go jumps.
//
// WHY. The integral of piecewise(1, x^2+y^2 < 1, 0) over x has a jump at x = -sqrt(1-y^2) and at
// x = sqrt(1-y^2). Halving closes in on a jump, but gains one bit each time, and it would have to do so
// on every line. Here each line is cut at its jumps instead, and the integrand is smooth on each part.
//
// METHOD. An edge is where an expression g is 0, or for floor and the like an integer:
//
//	a condition L < R (any comparison)   g = L - R
//	max(a, b), min(a, b)                 g = a - b
//	abs(u), sign(u), heaviside(u)        g = u
//	floor(u), ceil(u), trunc(u), frac(u) g = u, at every integer
//	round(u), mod(u, m)                  g = u + 1/2 and g = u/m, at every integer
//
// On the line of one variable, the others being numbers, the edges are roots of functions of one
// variable. A polynomial in it is monotone between the roots of its derivative, which are found first, so
// all its roots are (edgeRoots). Any other function is sampled, its extrema are refined, and the
// roots are those between the samples.
//
// The variable further out sees an integral that is continuous, but not smooth where an edge enters or
// leaves the range, where two edges on the line meet, or where they cross. Those are the roots in the
// outer variable of g at the bounds, of the discriminant of a quadratic g, and of the resultant of two linear ones
// (outerEdges). That is the projection of a cylindrical decomposition for these cases only.
//
// NOTHING RESTS ON THIS for correctness. A cut where there is no jump changes the integral by nothing,
// and a jump that no cut hits is closed in on by the halving, as before, with an error estimate that
// says so. When the budget runs out first, the value is reported with that estimate.

import (
	"math"
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
	"ferratica/internal/f64eval"
)

const (
	// nintegrateMaxEdges is the largest number of cuts on one line.
	nintegrateMaxEdges = 512
	// nintegrateMaxEdgeFunctions is the largest number of functions whose roots are the cuts of one variable.
	nintegrateMaxEdgeFunctions = 48
	// nintegrateEdgeDegree is the largest degree treated as a polynomial.
	nintegrateEdgeDegree = 12
	// nintegrateEdgeSamples is the least number of samples on a line of a function that is not a
	// polynomial. It is doubled while that shows more extrema, up to nintegrateMaxEdgeSamples.
	nintegrateEdgeSamples    = 64
	nintegrateMaxEdgeSamples = 4096
)

// edgeExpr is an expression that is 0, or with integers set an integer, on an edge.
type edgeExpr struct {
	g        ast.Expr
	integers bool
}

// edgeFunction is an edgeExpr on the lines of one variable: a polynomial with these coefficients, the
// constant one first, or else the function whole.
type edgeFunction struct {
	coefficients []*f64eval.Program
	whole        *f64eval.Program
	integers     bool
}

// nintegrateEdges holds the edge functions of each variable, innermost first, and the current point.
type nintegrateEdges struct {
	functions [][]edgeFunction
	point     []float64
}

// hasJump reports whether e has a function whose value jumps. abs, max and min only have a kink, which
// the halving resolves.
func hasJump(e ast.Expr) bool {
	return holdsCall(e, func(c *ast.CallExpr) bool {
		switch stepFunctionName(c) {
		case "sign", "floor", "ceiling", "heaviside", "round", "trunc", "frac", "mod":
			return true
		}
		return ast.IsPiecewiseCall(c)
	})
}

// newNIntegrateEdges finds the edge functions of an integrand with a jump, and is nil for any other.
func newNIntegrateEdges(integrand ast.Expr, variables []nintegrateVariable) *nintegrateEdges {
	if len(variables) < 2 || !hasJump(integrand) {
		return nil
	}
	names := make([]string, len(variables))
	for i, v := range variables {
		names[i] = v.name
	}
	edges := &nintegrateEdges{point: make([]float64, len(variables))}
	level := uniqueEdges(collectEdges(integrand))
	for k := range variables {
		var functions []edgeFunction
		var next []edgeExpr
		var here []edgeExpr
		for _, e := range level {
			if exprContainsSymbol(e.g, names[k]) {
				here = append(here, e)
				if f, ok := compileEdge(e, names[k], names); ok {
					functions = append(functions, f)
				}
			} else {
				next = append(next, e)
			}
		}
		edges.functions = append(edges.functions, functions)
		level = uniqueEdges(append(next, outerEdges(here, &variables[k])...))
	}
	return edges
}

// uniqueEdges drops what is there twice, and what is beyond nintegrateMaxEdgeFunctions.
func uniqueEdges(all []edgeExpr) []edgeExpr {
	seen := map[string]bool{}
	var out []edgeExpr
	for _, e := range all {
		key := ast.Format(e.g)
		if e.integers {
			key += " in Z"
		}
		if !seen[key] && len(out) < nintegrateMaxEdgeFunctions {
			seen[key] = true
			out = append(out, e)
		}
	}
	return out
}

// collectEdges lists the edges of e, those inside an argument before the ones of the function itself.
func collectEdges(e ast.Expr) []edgeExpr {
	var out []edgeExpr
	half := ast.NewNumberLiteral(big.NewRat(1, 2))
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.CallExpr:
			for _, a := range n.Args {
				walk(a)
			}
			if _, left, right, ok := ast.ComparisonParts(n); ok {
				out = append(out, edgeExpr{g: ast.NewSub(left, right)})
				return
			}
			switch stepFunctionName(n) {
			case "abs", "sign", "heaviside":
				out = append(out, edgeExpr{g: n.Args[0]})
			case "max", "min":
				for i, a := range n.Args {
					for _, b := range n.Args[i+1:] {
						out = append(out, edgeExpr{g: ast.NewSub(a, b)})
					}
				}
			case "floor", "ceiling", "trunc", "frac":
				out = append(out, edgeExpr{n.Args[0], true})
			case "round":
				out = append(out, edgeExpr{ast.NewAdd(n.Args[0], half), true})
			case "mod":
				out = append(out, edgeExpr{ast.NewDiv(n.Args[0], n.Args[1]), true})
			}
		}
	}
	walk(e)
	return out
}

// outerEdges lists where the integral over v, with these edges, is not smooth in the variables after it.
func outerEdges(here []edgeExpr, v *nintegrateVariable) []edgeExpr {
	var out []edgeExpr
	var linear [][]ast.Expr
	for _, e := range here {
		for _, b := range []*nintegrateBound{&v.lower, &v.upper} {
			if b.infinite != 0 {
				continue
			}
			if at, err := parseStandaloneExpr(b.text); err == nil {
				out = append(out, edgeExpr{substituteSymbolAST(e.g, v.name, at), e.integers})
			}
		}
		c, ok := edgePolynomial(e.g, v.name)
		if !ok || e.integers {
			continue
		}
		switch len(c) {
		case 2:
			linear = append(linear, c)
		case 3:
			four := ast.NewNumberLiteral(big.NewRat(4, 1))
			out = append(out, edgeExpr{g: ast.NewSub(edgeMul(edgeOrZero(c[1]), edgeOrZero(c[1])),
				edgeMul(four, edgeMul(edgeOrZero(c[2]), edgeOrZero(c[0]))))})
		}
	}
	for i, a := range linear {
		for _, b := range linear[i+1:] {
			out = append(out, edgeExpr{g: ast.NewSub(edgeMul(edgeOrZero(a[1]), edgeOrZero(b[0])), edgeMul(edgeOrZero(b[1]), edgeOrZero(a[0])))})
		}
	}
	return out
}

func edgeOrZero(e ast.Expr) ast.Expr {
	if e == nil {
		return ast.NewNumberLiteral(new(big.Rat))
	}
	return e
}

func isLiteral(e ast.Expr, n int64) bool {
	lit, ok := e.(*ast.NumberLiteral)
	return ok && lit.Value != nil && lit.Value.Cmp(big.NewRat(n, 1)) == 0
}

func edgeMul(a, b ast.Expr) ast.Expr {
	switch {
	case isLiteral(a, 0) || isLiteral(b, 0):
		return edgeOrZero(nil)
	case isLiteral(a, 1):
		return b
	case isLiteral(b, 1):
		return a
	}
	return ast.NewMul(a, b)
}

// edgePolynomial is e as a polynomial in the variable, with nil for a coefficient that is 0.
func edgePolynomial(e ast.Expr, variable string) ([]ast.Expr, bool) {
	if !exprContainsSymbol(e, variable) {
		return []ast.Expr{e}, true
	}
	add := func(a, b []ast.Expr, negative bool) []ast.Expr {
		out := make([]ast.Expr, max(len(a), len(b)))
		copy(out, a)
		for i, c := range b {
			switch {
			case c == nil:
			case out[i] == nil && negative:
				out[i] = ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), c)
			case out[i] == nil:
				out[i] = c
			case negative:
				out[i] = ast.NewSub(out[i], c)
			default:
				out[i] = ast.NewAdd(out[i], c)
			}
		}
		return out
	}
	mul := func(a, b []ast.Expr) ([]ast.Expr, bool) {
		if len(a)+len(b)-2 > nintegrateEdgeDegree {
			return nil, false
		}
		out := make([]ast.Expr, len(a)+len(b)-1)
		for i, x := range a {
			for j, y := range b {
				if x == nil || y == nil {
					continue
				}
				if term := edgeMul(x, y); out[i+j] == nil {
					out[i+j] = term
				} else {
					out[i+j] = ast.NewAdd(out[i+j], term)
				}
			}
		}
		return out, true
	}
	switch n := e.(type) {
	case *ast.Symbol:
		return []ast.Expr{nil, ast.NewNumberLiteral(big.NewRat(1, 1))}, true
	case *ast.UnaryExpr:
		a, ok := edgePolynomial(n.Expr, variable)
		if !ok || n.Op != ast.UnaryMinus && n.Op != ast.UnaryPlus {
			return nil, false
		}
		return add(nil, a, n.Op == ast.UnaryMinus), true
	case *ast.BinaryExpr:
		a, ok := edgePolynomial(n.Left, variable)
		if !ok {
			return nil, false
		}
		if n.Op == ast.BinaryPow {
			k, ok := smallIntegerLiteral(n.Right)
			if !ok || k < 1 {
				return nil, false
			}
			out := a
			for ; k > 1; k-- {
				if out, ok = mul(out, a); !ok {
					return nil, false
				}
			}
			return out, true
		}
		b, ok := edgePolynomial(n.Right, variable)
		if !ok {
			return nil, false
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			return add(a, b, n.Op == ast.BinarySub), true
		case ast.BinaryMul:
			return mul(a, b)
		case ast.BinaryDiv:
			if len(b) != 1 {
				return nil, false
			}
			out := make([]ast.Expr, len(a))
			for i, c := range a {
				if c != nil {
					out[i] = ast.NewDiv(c, b[0])
				}
			}
			return out, true
		}
	}
	return nil, false
}

func compileEdge(e edgeExpr, variable string, names []string) (edgeFunction, bool) {
	f := edgeFunction{integers: e.integers}
	if c, ok := edgePolynomial(e.g, variable); ok {
		for _, one := range c {
			p, err := f64eval.Compile(edgeOrZero(one), names)
			if err != nil {
				return f, false
			}
			f.coefficients = append(f.coefficients, p)
		}
		return f, true
	}
	var err error
	f.whole, err = f64eval.Compile(e.g, names)
	return f, err == nil
}

// cut splits the range of the k-th variable at the edges on the current line.
func (s *nintegrateEdges) cut(k int, m *nintegrateMap) []*nintegrateMap {
	whole := []*nintegrateMap{m}
	if s == nil || len(s.functions[k]) == 0 {
		return whole
	}
	lo, hi := math.Inf(-1), math.Inf(1)
	if m.lo != nil {
		lo, _ = m.lo.Float64()
	}
	if m.hi != nil {
		hi, _ = m.hi.Float64()
	}
	if !(lo < hi) {
		return whole
	}
	var cuts []float64
	for i := range s.functions[k] {
		f := &s.functions[k][i]
		if f.whole != nil {
			value := func(x float64) float64 {
				s.point[k] = x
				return f.whole.Eval(s.point)
			}
			cuts = append(cuts, edgeRoots(value, sampleNodes(value, m, lo, hi, cuts), f.integers)...)
			continue
		}
		c := make([]float64, len(f.coefficients))
		finite := true
		for j, p := range f.coefficients {
			c[j] = p.Eval(s.point)
			finite = finite && !math.IsNaN(c[j]) && !math.IsInf(c[j], 0)
		}
		if finite {
			cuts = append(cuts, polynomialEdges(c, lo, hi, f.integers)...)
		}
	}
	if m.lo == nil || m.hi == nil {
		cuts = append(cuts, scaleCuts(cuts, lo, hi)...)
	}
	slices.Sort(cuts)
	var parts []*nintegrateMap
	from, last := m.lo, lo
	for _, x := range cuts {
		at := rsBFloat().SetFloat64(x)
		// Two cuts that are neighbouring numbers are one edge that two functions share.
		if x-last <= 8*(math.Nextafter(math.Abs(x), math.Inf(1))-math.Abs(x)) || from != nil && at.Cmp(from) <= 0 {
			continue
		}
		if m.hi != nil && at.Cmp(m.hi) >= 0 || len(parts) >= nintegrateMaxEdges {
			break
		}
		parts = append(parts, newNIntegrateMap(from, at))
		from, last = at, x
	}
	if len(parts) >= nintegrateMaxEdges {
		return whole
	}
	return append(parts, newNIntegrateMap(from, m.hi))
}

// scaleCuts are further cuts of an infinite range that has edges far out. The change of variable of an
// infinite range samples it at every scale, but that of the part up to an edge at 10^7 has its first
// sample beyond 100, and would not see what exp(-x) is at 0. So the parts grow by a constant factor
// from the finite end, or from 0.
func scaleCuts(cuts []float64, lo, hi float64) []float64 {
	const factor = 8
	origin := 0.0
	switch {
	case !math.IsInf(lo, 0):
		origin = lo
	case !math.IsInf(hi, 0):
		origin = hi
	}
	before, after := 0.0, 0.0
	for _, x := range cuts {
		if lo < x && x < hi {
			before, after = math.Max(before, origin-x), math.Max(after, x-origin)
		}
	}
	var out []float64
	for d := 1.0; d*factor < before; d *= factor {
		out = append(out, origin-d)
	}
	for d := 1.0; d*factor < after; d *= factor {
		out = append(out, origin+d)
	}
	if math.IsInf(lo, 0) && math.IsInf(hi, 0) && len(out) > 0 {
		out = append(out, 0)
	}
	return out
}

// newNIntegrateMap is the change of variable from lo to hi, which are in this order.
func newNIntegrateMap(lo, hi *big.Float) *nintegrateMap {
	m := &nintegrateMap{lo: lo, hi: hi}
	if lo != nil && hi != nil {
		m.width = rsBFloat().Sub(hi, lo)
		m.size, _ = m.width.Float64()
	}
	return m
}

// polynomialEdges are the edges strictly inside a range, of the polynomial with these coefficients.
func polynomialEdges(c []float64, lo, hi float64, integers bool) []float64 {
	for len(c) > 0 && c[len(c)-1] == 0 {
		c = c[:len(c)-1]
	}
	if len(c) < 2 || integers && (math.IsInf(lo, 0) || math.IsInf(hi, 0)) {
		return nil
	}
	// Cauchy: no root is larger than this.
	size := 0.0
	for _, a := range c[:len(c)-1] {
		size = math.Max(size, math.Abs(a/c[len(c)-1]))
	}
	if !integers {
		lo, hi = math.Max(lo, -1-size), math.Min(hi, 1+size)
	}
	if !(lo < hi) || math.IsInf(hi-lo, 0) {
		return nil
	}
	if len(c) == 2 && !integers {
		return []float64{-c[0] / c[1]}
	}
	derivative := make([]float64, len(c)-1)
	for i := range derivative {
		derivative[i] = float64(i+1) * c[i+1]
	}
	nodes := []float64{lo}
	for _, x := range polynomialEdges(derivative, lo, hi, false) {
		if lo < x && x < hi {
			nodes = append(nodes, x)
		}
	}
	slices.Sort(nodes)
	value := func(x float64) float64 {
		v := 0.0
		for i := len(c) - 1; i >= 0; i-- {
			v = v*x + c[i]
		}
		return v
	}
	return edgeRoots(value, append(nodes, hi), integers)
}

// edgeRoots finds where f is 0, or an integer, between nodes in increasing order between which f is
// monotone.
func edgeRoots(f func(float64) float64, nodes []float64, integers bool) []float64 {
	var out []float64
	between := func(a, b, fa, level float64) {
		for range 200 {
			mid := a + (b-a)/2
			if mid <= a || mid >= b {
				break
			}
			fm := f(mid) - level
			if math.IsNaN(fm) {
				return
			}
			if fm == 0 {
				out = append(out, mid)
				return
			}
			if (fm > 0) == (fa > level) {
				a = mid
			} else {
				b = mid
			}
		}
		out = append(out, a)
	}
	for i := 0; i+1 < len(nodes); i++ {
		a, b := nodes[i], nodes[i+1]
		fa, fb := f(a), f(b)
		if math.IsNaN(fa) || math.IsNaN(fb) || math.IsInf(fa, 0) || math.IsInf(fb, 0) {
			continue
		}
		low, high := math.Min(fa, fb), math.Max(fa, fb)
		if !integers {
			switch {
			case fa == 0 && fb == 0:
			case fa == 0:
				out = append(out, a)
			case low < 0 && high > 0:
				between(a, b, fa, 0)
			}
			continue
		}
		if high-low > nintegrateMaxEdges {
			return nil
		}
		for level := math.Ceil(low); level <= high; level++ {
			switch {
			case level == fa && level == fb:
			case level == fa:
				out = append(out, a)
			case level == fb:
				out = append(out, b)
			default:
				between(a, b, fa, level)
			}
		}
	}
	return out
}

// sampleNodes are samples of f over the range, the known cuts among them, with the extrema between
// them refined.
func sampleNodes(f func(float64) float64, m *nintegrateMap, lo, hi float64, cuts []float64) []float64 {
	nodes, extrema := nodesAndExtrema(f, m, lo, hi, cuts, nintegrateEdgeSamples)
	for n := 2 * nintegrateEdgeSamples; n <= nintegrateMaxEdgeSamples; n *= 2 {
		more, moreExtrema := nodesAndExtrema(f, m, lo, hi, cuts, n)
		if len(moreExtrema) == len(extrema) {
			break
		}
		nodes, extrema = more, moreExtrema
	}
	out := slices.Clone(nodes)
	for _, i := range extrema {
		out = append(out, refineExtremum(f, nodes[i-1], nodes[i], nodes[i+1]))
	}
	slices.Sort(out)
	return slices.Compact(out)
}

// nodesAndExtrema are n samples, and the indices of those where f is larger or smaller than at both
// neighbours.
func nodesAndExtrema(f func(float64) float64, m *nintegrateMap, lo, hi float64, cuts []float64, n int) (nodes []float64, extrema []int) {
	if !math.IsInf(lo, 0) {
		nodes = append(nodes, lo)
	}
	if !math.IsInf(hi, 0) {
		nodes = append(nodes, hi)
	}
	for i := 1; i < n; i++ {
		d, upper := float64(i)/float64(n), false
		if d > 0.5 {
			d, upper = 1-d, true
		}
		x, _ := m.at(d, upper)
		v, _ := x.Float64()
		nodes = append(nodes, v)
	}
	for _, x := range cuts {
		if lo < x && x < hi {
			nodes = append(nodes, x)
		}
	}
	slices.Sort(nodes)
	nodes = slices.Compact(nodes)
	values := make([]float64, len(nodes))
	for i, x := range nodes {
		values[i] = f(x)
	}
	for i := 1; i+1 < len(nodes); i++ {
		if (values[i] < values[i-1]) == (values[i] < values[i+1]) && values[i] != values[i-1] && values[i] != values[i+1] {
			extrema = append(extrema, i)
		}
	}
	return nodes, extrema
}

// refineExtremum is a golden section search for the extremum of f between a and b, near middle.
func refineExtremum(f func(float64) float64, a, middle, b float64) float64 {
	const ratio = 0.6180339887498949
	sign := 1.0
	if f(middle) < f(a) {
		sign = -1
	}
	x, y := b-ratio*(b-a), a+ratio*(b-a)
	fx, fy := sign*f(x), sign*f(y)
	for range 60 {
		if fx > fy {
			b, y, fy = y, x, fx
			x = b - ratio*(b-a)
			fx = sign * f(x)
		} else {
			a, x, fx = x, y, fy
			y = a + ratio*(b-a)
			fy = sign * f(y)
		}
	}
	return a + (b-a)/2
}

// compileBoundedSign compiles the sign of left - right, or of left alone when right is nil: 1, -1, or 0
// when it is not known. When only the rounding of the two sides leaves it open, the point is as close to the
// edge as the float64 numbers at which the line is cut, and the side does not matter to the integral:
// the sign of the rounded difference is taken, and 1 for 0.
func compileBoundedSign(left, right ast.Expr, variables []string) func(point []boundedFloat) int {
	if right == nil {
		if n, ok := left.(*ast.BinaryExpr); ok && n.Op == ast.BinarySub {
			left, right = n.Left, n.Right
		} else if ok && n.Op == ast.BinaryAdd {
			left, right = n.Left, &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: n.Right}
		} else {
			right = ast.NewNumberLiteral(new(big.Rat))
		}
	}
	a, b := compileBoundedFloat(left, variables), compileBoundedFloat(right, variables)
	if a == nil || b == nil {
		return nil
	}
	return func(p []boundedFloat) int {
		x, y := a(p), b(p)
		gap := boundedAdd(x, boundedNeg(y))
		switch {
		case math.IsNaN(gap.v) || math.IsInf(gap.v, 0) || gap.v == 0 && gap.err == 0:
			return 0
		case !(math.Abs(gap.v) > gap.err) && !(gap.err <= 0x1p-40*(math.Abs(x.v)+math.Abs(y.v))):
			return 0
		case gap.v < 0:
			return -1
		}
		return 1
	}
}

// boundedTruth decides a condition in float64: 1, 0, or -1 when that is not known.
type boundedTruth func(point []boundedFloat) int

// compileBoundedCondition compiles a condition, or returns nil.
func compileBoundedCondition(e ast.Expr, variables []string) boundedTruth {
	if sign, left, right, ok := ast.ComparisonParts(e); ok {
		order := compileBoundedSign(left, right, variables)
		if order == nil {
			return nil
		}
		return func(p []boundedFloat) int {
			switch s := order(p); {
			case s == 0:
				return -1
			case compareSign(sign, s) == pwTrue:
				return 1
			}
			return 0
		}
	}
	head, parts, ok := ast.ConnectiveParts(e)
	if !ok {
		return nil
	}
	truths := make([]boundedTruth, len(parts))
	for i, part := range parts {
		if truths[i] = compileBoundedCondition(part, variables); truths[i] == nil {
			return nil
		}
	}
	decisive := 0 // the truth of one part that decides an and
	switch head {
	case ast.AndHead:
	case ast.OrHead:
		decisive = 1
	default:
		return nil
	}
	return func(p []boundedFloat) int {
		open := false
		for _, t := range truths {
			switch t(p) {
			case decisive:
				return decisive
			case -1:
				open = true
			}
		}
		if open {
			return -1
		}
		return 1 - decisive
	}
}

// compileBoundedStep compiles a function by cases or with a step, or returns nil. Where the case is not
// known, neither is the value, and the 256-bit evaluator takes the point.
func compileBoundedStep(c *ast.CallExpr, variables []string) boundedFloatFunc {
	if ast.IsPiecewiseCall(c) {
		type branch struct {
			when  boundedTruth
			value boundedFloatFunc
		}
		var branches []branch
		for _, one := range ast.PiecewiseCases(c) {
			b := branch{value: compileBoundedFloat(one.Value, variables)}
			if one.Condition != nil {
				if b.when = compileBoundedCondition(one.Condition, variables); b.when == nil {
					return nil
				}
			}
			if b.value == nil {
				return nil
			}
			branches = append(branches, b)
		}
		return func(p []boundedFloat) boundedFloat {
			for _, b := range branches {
				if b.when == nil {
					return b.value(p)
				}
				switch b.when(p) {
				case 1:
					return b.value(p)
				case -1:
					return boundedUnknown
				}
			}
			return boundedUnknown
		}
	}
	name := stepFunctionName(c)
	if name == "" {
		return nil
	}
	args := make([]boundedFloatFunc, len(c.Args))
	for i, a := range c.Args {
		if args[i] = compileBoundedFloat(a, variables); args[i] == nil {
			return nil
		}
	}
	switch name {
	case "abs":
		return func(p []boundedFloat) boundedFloat {
			a := args[0](p)
			return boundedFloat{math.Abs(a.v), a.err}
		}
	case "sign", "heaviside":
		order := compileBoundedSign(c.Args[0], nil, variables)
		return func(p []boundedFloat) boundedFloat {
			switch s := float64(order(p)); {
			case s == 0:
				return boundedUnknown
			case name == "sign":
				return boundedFloat{v: s}
			default:
				return boundedFloat{v: (1 + s) / 2}
			}
		}
	case "max", "min":
		want := 1.0
		if name == "min" {
			want = -1
		}
		return func(p []boundedFloat) boundedFloat {
			best := args[0](p)
			for _, arg := range args[1:] {
				a := arg(p)
				// The one that is not taken by mistake is within the error bounds of the other.
				err := math.Max(a.err, best.err)
				if want*(a.v-best.v) > 0 {
					best = a
				}
				best.err = err
			}
			return best
		}
	case "floor", "ceiling":
		return func(p []boundedFloat) boundedFloat {
			a := args[0](p)
			n := math.Floor(a.v)
			if !(a.v-n > a.err && n+1-a.v > a.err) || math.Abs(a.v) > 0x1p52 {
				return boundedUnknown
			}
			if name == "ceiling" {
				n++
			}
			return boundedFloat{v: n}
		}
	}
	return nil
}

// noCaseApplies is the reason casesAt gives at a point outside every case.
const noCaseApplies = "the function is undefined there: no case applies"

// besidePoint is the value of an integrand with a jump at a point where no case applies, such as
// heaviside(y-x) on x = y. One point does not matter to an integral, so when the function has values on
// both sides of it, the one after it is taken. Where a whole region has no value, neither side has
// one, or another sample does not.
func (p *nintegrateProblem) besidePoint(cause error) (float64, error) {
	if p.edges == nil || !strings.Contains(cause.Error(), noCaseApplies) {
		return 0, cause
	}
	var after float64
	for _, side := range []float64{-1, 1} {
		beside := make(map[string]*big.Float, len(p.point))
		for i, v := range p.variables {
			x, _ := p.point[v.name].Float64()
			// Steps in ratios that no edge with rational coefficients follows.
			step := side * 0x1p-60 * math.Max(1, math.Abs(x)) * math.Exp(-0.37*float64(i))
			beside[v.name] = rsBFloat().Add(p.point[v.name], rsBFloat().SetFloat64(step))
		}
		var err error
		if _, after, err = p.integrand.at(beside); err != nil {
			return 0, cause
		}
	}
	return after, nil
}
