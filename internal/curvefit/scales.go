package curvefit

import (
	"math"
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// What size a parameter may have follows from its unit. A model a*exp(-k*x) can only be read with k in the
// unit of 1/x, because the argument of exp has none, and x - m needs m in the unit of x. So the size of k is 1
// over a length that occurs in the points, from their spacing to their range, and that of m is a position
// among them. unitsOf finds the units; sampler (below) turns them into trial values.
//
// The units only choose where a search begins. Nothing that is answered rests on them.

// role is what a parameter is to the search.
type role struct {
	// exponents are those of the units of the variables and, last, of the values: 1/x has -1 for x.
	// known is false when the model does not fix them.
	exponents []float64
	known     bool
	// periodic: the parameter occurs in the argument of a trigonometric function.
	periodic bool
}

// unitSystem holds linear equations between the exponents of the units of unknown quantities: the
// parameters, and the numbers written in a sum, which may stand for any quantity (the 1 of 1 + x).
type unitSystem struct {
	known    map[string][]*big.Rat // of the variables and the values
	unknowns map[string]int
	columns  int // unknowns so far
	units    int
	rows     []unitForm // each is 0, with its pivot in pivots
	pivots   []int
}

// unitForm is the exponents of a quantity: a number for each unit, plus multiples of those of the unknowns.
type unitForm struct {
	fixed []*big.Rat
	of    map[int]*big.Rat
}

func (s *unitSystem) none() unitForm {
	f := unitForm{fixed: make([]*big.Rat, s.units), of: map[int]*big.Rat{}}
	for i := range f.fixed {
		f.fixed[i] = new(big.Rat)
	}
	return f
}

func (s *unitSystem) unknown() unitForm {
	f := s.none()
	f.of[s.columns] = big.NewRat(1, 1)
	s.columns++
	return f
}

// plus is a + c b.
func (s *unitSystem) plus(a, b unitForm, c *big.Rat) unitForm {
	out := s.none()
	for i := range out.fixed {
		out.fixed[i].Add(a.fixed[i], new(big.Rat).Mul(c, b.fixed[i]))
	}
	for k, v := range a.of {
		out.of[k] = new(big.Rat).Set(v)
	}
	for k, v := range b.of {
		sum := new(big.Rat).Mul(c, v)
		if before, ok := out.of[k]; ok {
			sum.Add(sum, before)
		}
		if delete(out.of, k); sum.Sign() != 0 {
			out.of[k] = sum
		}
	}
	return out
}

var one, minusOne = big.NewRat(1, 1), big.NewRat(-1, 1)

// reduce removes the pivots of the equations from f.
func (s *unitSystem) reduce(f unitForm) unitForm {
	for i, row := range s.rows {
		if c, ok := f.of[s.pivots[i]]; ok {
			f = s.plus(f, row, new(big.Rat).Neg(c))
		}
	}
	return f
}

// equal adds the equation a = b. One that contradicts those before it is left out: exp(-x^2) takes x for a
// number, and then says nothing about the parameters.
func (s *unitSystem) equal(a, b unitForm) {
	f := s.reduce(s.plus(a, b, minusOne))
	if len(f.of) == 0 {
		return
	}
	pivot := -1
	for k := range f.of {
		if pivot < 0 || k < pivot {
			pivot = k
		}
	}
	inverse := new(big.Rat).Inv(f.of[pivot])
	f = s.plus(s.none(), f, inverse)
	for i := range s.rows {
		if c, ok := s.rows[i].of[pivot]; ok {
			s.rows[i] = s.plus(s.rows[i], f, new(big.Rat).Neg(c))
		}
	}
	s.rows, s.pivots = append(s.rows, f), append(s.pivots, pivot)
}

// of gives the unit of an expression and records what the expression requires of its parts.
func (s *unitSystem) of(e ast.Expr) unitForm {
	switch n := e.(type) {
	case *ast.Symbol:
		if fixed, ok := s.known[n.Name]; ok {
			f := s.none()
			for i, v := range fixed {
				f.fixed[i].Set(v)
			}
			return f
		}
		if k, ok := s.unknowns[n.Name]; ok {
			f := s.none()
			f.of[k] = big.NewRat(1, 1)
			return f
		}
	case *ast.UnaryExpr:
		return s.of(n.Expr)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			left, right := s.term(n.Left), s.term(n.Right)
			s.equal(left, right)
			return left
		case ast.BinaryMul:
			return s.plus(s.of(n.Left), s.of(n.Right), one)
		case ast.BinaryDiv:
			return s.plus(s.of(n.Left), s.of(n.Right), minusOne)
		case ast.BinaryPow:
			base := s.of(n.Left)
			if k := constantOf(n.Right); k != nil {
				return s.plus(s.none(), base, k)
			}
			s.equal(s.of(n.Right), s.none())
			if len(base.of) == 0 && !slices.ContainsFunc(base.fixed, func(v *big.Rat) bool { return v.Sign() != 0 }) {
				return base // e^x, 2^x
			}
			return s.unknown() // x^b has the unit of x to the power b
		}
	case *ast.CallExpr:
		name := ""
		if n.Callee != nil {
			name = strings.ToLower(n.Callee.Name)
		}
		if ast.IsPiecewiseCall(n) {
			value := s.unknown()
			for _, c := range ast.PiecewiseCases(n) {
				s.equal(s.term(c.Value), value)
				if _, left, right, ok := ast.ComparisonParts(c.Condition); ok {
					s.equal(s.term(left), s.term(right))
				}
			}
			return value
		}
		args := make([]unitForm, len(n.Args))
		for i, a := range n.Args {
			args[i] = s.term(a)
		}
		switch name {
		case "abs", "sqrt", "max", "min":
			for _, a := range args[1:] {
				s.equal(args[0], a)
			}
			if name == "sqrt" {
				return s.plus(s.none(), args[0], big.NewRat(1, 2))
			}
			return args[0]
		case "log", "ln": // log(x) is log(x/unit) and a constant
		default:
			for _, a := range args {
				s.equal(a, s.none())
			}
		}
	}
	return s.none()
}

// term is of for a part of a sum, where a number may have any unit.
func (s *unitSystem) term(e ast.Expr) unitForm {
	if constantOf(e) != nil {
		return s.unknown()
	}
	return s.of(e)
}

// constantOf is the value of a number, or of a quotient of numbers, or nil.
func constantOf(e ast.Expr) *big.Rat {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return n.Value
	case *ast.UnaryExpr:
		if v := constantOf(n.Expr); v != nil && n.Op == ast.UnaryMinus {
			return new(big.Rat).Neg(v)
		}
	case *ast.BinaryExpr:
		a, b := constantOf(n.Left), constantOf(n.Right)
		if a != nil && b != nil && n.Op == ast.BinaryDiv && b.Sign() != 0 {
			return new(big.Rat).Quo(a, b)
		}
	}
	return nil
}

// rolesOf finds the role of each parameter.
func rolesOf(expr string, vars, parameters []string) []role {
	roles := make([]role, len(parameters))
	tree, errs := parser.Parse(expr)
	if len(errs) > 0 || tree == nil {
		return roles
	}
	s := &unitSystem{known: map[string][]*big.Rat{}, unknowns: map[string]int{}, units: len(vars) + 1}
	unit := func(k int) []*big.Rat {
		out := s.none().fixed
		out[k].SetInt64(1)
		return out
	}
	for k, name := range vars {
		s.known[name] = unit(k)
	}
	for _, name := range parameters {
		s.unknowns[name] = s.columns
		s.columns++
	}
	values := s.none()
	values.fixed = unit(len(vars))
	s.equal(s.term(tree), values)

	periodic := map[string]bool{}
	var walk func(e ast.Expr, inside bool)
	walk = func(e ast.Expr, inside bool) {
		switch n := e.(type) {
		case *ast.Symbol:
			periodic[n.Name] = periodic[n.Name] || inside
		case *ast.UnaryExpr:
			walk(n.Expr, inside)
		case *ast.BinaryExpr:
			walk(n.Left, inside)
			walk(n.Right, inside)
		case *ast.CallExpr:
			trig := n.Callee != nil && slices.Contains([]string{"sin", "cos", "tan", "cot", "sec", "csc"}, strings.ToLower(n.Callee.Name))
			for _, a := range n.Args {
				walk(a, inside || trig)
			}
		}
	}
	walk(tree, false)

	for j, name := range parameters {
		f := s.none()
		f.of[s.unknowns[name]] = big.NewRat(1, 1)
		f = s.reduce(f)
		roles[j] = role{known: len(f.of) == 0, periodic: periodic[name], exponents: make([]float64, s.units)}
		for k, v := range f.fixed {
			roles[j].exponents[k], _ = v.Float64()
		}
	}
	return roles
}

// length is a range of sizes: from the spacing of some numbers to their range.
type length struct{ least, most, smallest, largest float64 }

func lengthsOf(values []float64) length {
	sorted := slices.Clone(values)
	slices.Sort(sorted)
	distinct := len(slices.Compact(slices.Clone(sorted)))
	l := length{smallest: sorted[0], largest: sorted[len(sorted)-1]}
	l.most = l.largest - l.smallest
	if l.most == 0 {
		if l.most = math.Abs(l.largest); l.most == 0 {
			l.most = 1
		}
		l.least = l.most
		return l
	}
	l.least = l.most / float64(distinct-1)
	return l
}

// between spreads u from (0, 1) over sizes from a to b, evenly in the logarithm.
func between(u, a, b float64) float64 { return a * math.Pow(b/a, u) }

// sampler gives a trial value for each u in (0, 1). cells is how many separate places it has to tell apart:
// the number of periods that fit into the points for a frequency, and a few for anything else.
type sampler struct {
	value func(u float64) float64
	cells int
}

// mostCells bounds the frequencies that are tried, in units of half a period over the range.
const mostCells = 4000

func samplerOf(r role, lengths []length) sampler {
	vars := len(lengths) - 1
	signed := func(u float64, size func(u float64) float64) float64 {
		if u < 0.5 {
			return size(2 * u)
		}
		return -size(2*u - 1)
	}
	power := func(u float64) float64 { // the product of the lengths to the powers of the role
		v := 1.0
		for k, e := range r.exponents {
			l := lengths[k]
			if k == vars { // sizes of the values: any part of the largest
				l.most = math.Max(math.Abs(l.smallest), math.Abs(l.largest))
				if l.most == 0 {
					l.most = 1
				}
				l.least = l.most / 100
			}
			if e != 0 {
				v *= math.Pow(between(u, l.least, 3*l.most), e)
			}
		}
		return v
	}
	only := -1 // the one variable whose unit it has
	for k, e := range r.exponents {
		if e != 0 {
			if only >= 0 || k == vars {
				only = -2
			} else if only == -1 {
				only = k
			}
		}
	}
	number := func(u float64) float64 { // for a parameter without a unit
		switch {
		case r.periodic:
			return 2 * math.Pi * u
		case u < 0.5:
			return 16*u - 4 // an exponent, or a number to be added
		case u < 0.9:
			return signed((u-0.5)/0.4, func(u float64) float64 { return between(u, 0.02, 50) })
		}
		high := math.Max(math.Abs(lengths[vars].smallest), math.Abs(lengths[vars].largest))
		return (u - 0.9) / 0.1 * math.Log(math.Max(high, math.SmallestNonzeroFloat64))
	}
	switch {
	case !r.known:
		return sampler{cells: 12, value: func(u float64) float64 {
			if u < 0.4 {
				return number(u / 0.4)
			}
			l := lengths[0]
			return signed(math.Mod((u-0.4)/0.3, 1), func(v float64) float64 {
				if u < 0.7 {
					return 1 / between(v, l.least, 3*l.most)
				}
				return between(v, l.least, 3*l.most)
			})
		}}
	case only >= 0 && r.exponents[only] == -1 && r.periodic:
		// A frequency: up to half a period between neighbouring points, evenly.
		l := lengths[only]
		cells := min(int(math.Ceil(l.most/l.least)), mostCells)
		highest := math.Pi * float64(cells) / l.most
		return sampler{cells: cells + 4, value: func(u float64) float64 {
			if u < 0.85 {
				return highest * u / 0.85
			}
			return between((u-0.85)/0.15, 0.03/l.most, 10/l.most)
		}}
	case only >= 0 && r.exponents[only] == 1:
		// A position among the points, or a width.
		l := lengths[only]
		return sampler{cells: 8, value: func(u float64) float64 {
			if u < 0.5 {
				return l.smallest + (2.4*u-0.1)*l.most
			}
			return signed(2*u-1, power)
		}}
	case only == -1:
		return sampler{cells: 6, value: number}
	}
	return sampler{cells: 8, value: func(u float64) float64 { return signed(u, power) }}
}
