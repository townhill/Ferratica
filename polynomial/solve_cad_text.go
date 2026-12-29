package polynomial

import (
	"math/big"
	"strconv"
	"strings"
)

// The solution set of a decomposition (solve_cad.go) in words: bounds with radicals, and neighbouring cells joined.

// cadBound is a zero over a cell. Over a point it is a number, and over any other cell a function of the
// unknowns before it, center + sign*(root of radicand), all over divisor.
type cadBound struct {
	text string
	err  error // why it cannot be written; reported only when the answer needs it

	of               cadPoly   // the polynomial it is a zero of; nil for a number
	vanishing        []cadPoly // leading coefficients of it that are 0 on the cell
	center, radicand cadPoly
	divisor          cadPoly
	scale            *big.Rat   // of the root, with its sign; 0 without a root
	index            int        // of the root
	number           *cadNumber // instead of the formula, for a zero that does not depend on the other unknowns
}

// cadSet describes the solutions over a cell: pieces of the next unknown, or, after the last one, whether the
// conditions hold.
type cadSet struct {
	holds  bool
	pieces []cadPiece
}

type cadPiece struct {
	low, high             *cadBound // nil: unbounded
	lowClosed, highClosed bool
	over                  *cadSet // the later unknowns
}

func (s *cadSet) empty() bool { return !s.holds && len(s.pieces) == 0 }

func (s *cadSet) key() string {
	if len(s.pieces) == 0 {
		return strconv.FormatBool(s.holds)
	}
	var b strings.Builder
	bound := func(u *cadBound, closed bool) {
		if u != nil {
			b.WriteString(u.key())
		}
		b.WriteString("|" + strconv.FormatBool(closed) + "|")
	}
	for _, p := range s.pieces {
		b.WriteString("[")
		bound(p.low, p.lowClosed)
		bound(p.high, p.highClosed)
		b.WriteString(p.over.key() + "]")
	}
	return b.String()
}

func (b *cadBound) key() string {
	if b.err != nil {
		return "unwritten " + b.err.Error()
	}
	return b.text
}

// describe joins the cells over a node. A run of cells has the description of its open cells, which must be
// the same text; a zero between or beside them joins when that description gives its solutions as well.
func (s *cadSolver) describe(node *cadNode) *cadSet {
	out := &cadSet{}
	cells := node.children
	for i := 0; i < len(cells); i++ {
		set, last := cells[i].set, i
		if i%2 == 1 && !set.empty() && !cells[i+1].set.empty() && s.agrees(cells[i+1].set, cells[i]) {
			set, last = cells[i+1].set, i+1
		}
		if set.empty() {
			continue
		}
		for last%2 == 0 && last+1 < len(cells) && s.agrees(set, cells[last+1]) {
			if cells[last+2].set.key() == set.key() {
				last += 2
			} else {
				if !cells[last+1].set.empty() {
					last++
				}
				break
			}
		}
		piece := cadPiece{over: set}
		if i > 0 { // cell 2k+1 is the zero k, and cell 2k lies after the zero k-1
			piece.low, piece.lowClosed = s.bound(node, (i-1)/2), i%2 == 1
		}
		if last < len(cells)-1 {
			piece.high, piece.highClosed = s.bound(node, last/2), last%2 == 1
		}
		out.pieces = append(out.pieces, piece)
		i = last
	}
	return out
}

// agrees reports whether a description that was made over another cell gives the solutions over this one.
func (s *cadSolver) agrees(set *cadSet, node *cadNode) bool {
	if len(node.sample) == len(s.names) {
		return set.holds == node.set.holds
	}
	inside := make([][]*cadSet, len(node.children))
	for _, p := range set.pieces {
		first, last := 0, len(node.children)-1
		if p.low != nil {
			k, ok := p.low.among(node)
			if !ok {
				return false
			}
			if first = 2*k + 2; p.lowClosed {
				first--
			}
		}
		if p.high != nil {
			k, ok := p.high.among(node)
			if !ok {
				return false
			}
			if last = 2 * k; p.highClosed {
				last++
			}
		}
		for j := first; j <= last; j++ {
			inside[j] = append(inside[j], p.over)
		}
	}
	for j, child := range node.children {
		if len(inside[j]) == 0 && !child.set.empty() {
			return false
		}
		for _, over := range inside[j] {
			if !s.agrees(over, child) {
				return false
			}
		}
	}
	return true
}

// among finds the zero over the node that the function has as its value there. The value is a zero of the polynomial of
// the function, so that it is the only zero over the node that an interval for the value meets.
func (b *cadBound) among(node *cadNode) (int, bool) {
	if b.of == nil || b.err != nil || b.number == nil && cadSign(b.divisor, node.sample) == 0 || cadVanishes(b.of, node.sample) {
		return 0, false
	}
	for _, c := range b.vanishing {
		if cadSign(c, node.sample) != 0 {
			return 0, false
		}
	}
	if b.scale != nil && b.scale.Sign() != 0 && cadSign(b.radicand, node.sample) < 0 {
		return 0, false
	}
	key := b.of.key()
	for bits := uint(16); bits < cadMaxRefinements; bits += 16 {
		if value, ok := b.enclose(node.sample, bits); ok {
			found, count := 0, 0
			for i, a := range node.roots {
				if r := a.interval(); r.lo.Cmp(value.hi) <= 0 && value.lo.Cmp(r.hi) <= 0 {
					found, count = i, count+1
				}
			}
			switch count {
			case 0:
				return 0, false
			case 1:
				for _, f := range node.roots[found].of {
					if f.key() == key {
						return found, true
					}
				}
				return 0, false
			}
		}
		cadRefine(node.sample, 16)
		if b.number != nil {
			cadRefine([]*cadNumber{b.number}, 16)
		}
		for _, a := range node.roots {
			for i := 0; i < 16; i++ {
				a.refine()
			}
		}
	}
	return 0, false
}

func (b *cadBound) enclose(point []*cadNumber, bits uint) (cadInterval, bool) {
	if b.number != nil {
		return b.number.interval(), true
	}
	value := b.center.enclose(point)
	if b.scale.Sign() != 0 {
		root, ok := b.radicand.enclose(point).root(b.index, bits)
		if !ok {
			return cadInterval{}, false
		}
		value = value.plus(root.times(cadInterval{b.scale, b.scale}))
	}
	inverse, ok := b.divisor.enclose(point).inverse()
	if !ok {
		return cadInterval{}, false
	}
	return value.times(inverse), true
}

// bound writes the zero number k over a node.
func (s *cadSolver) bound(node *cadNode, k int) *cadBound {
	level, root := len(node.sample), node.roots[k]
	if node.point {
		text, err := inequalityRootText(root.inequalityRoot, s.names[level])
		return &cadBound{text: text, err: err}
	}
	var best *cadBound
	for _, f := range root.of {
		for _, b := range s.branches(f, node.sample) {
			if b.err != nil {
				if best == nil {
					best = b
				}
				continue
			}
			if best != nil && best.err == nil && len(best.text) <= len(b.text) {
				continue
			}
			if at, ok := b.among(node); ok && at == k {
				best = b
			}
		}
	}
	if best == nil {
		return &cadBound{err: declineCommand("a bound of %s could not be written", s.names[level])}
	}
	return best
}

// branches writes the zeros of f in the next unknown over the cell of the point: of degree 1 and 2, of c*y^n + d, and of
// polynomials without the other unknowns.
func (s *cadSolver) branches(f cadPoly, point []*cadNumber) []*cadBound {
	level := len(point)
	one := big.NewRat(1, 1)
	coeffs := f.coefficients(level)
	var vanishing []cadPoly
	for len(coeffs) > 1 && cadSign(coeffs[len(coeffs)-1], point) == 0 {
		vanishing = append(vanishing, coeffs[len(coeffs)-1])
		coeffs = coeffs[:len(coeffs)-1]
	}
	n := len(coeffs) - 1
	middle := false
	for _, c := range coeffs[1:max(n, 1)] {
		middle = middle || len(c) > 0
	}
	branch := func(center, radicand, divisor cadPoly, scale *big.Rat, index int) *cadBound {
		b := &cadBound{of: f, vanishing: vanishing, center: center, radicand: radicand, divisor: divisor, scale: scale, index: index}
		b.normalize()
		b.text = b.write(s.names)
		return b
	}
	negated := func(p cadPoly) cadPoly { return cadPoly{}.plus(p, big.NewRat(-1, 1)) }
	switch {
	case n == 1:
		return []*cadBound{branch(negated(coeffs[0]), cadPoly{}, coeffs[1], new(big.Rat), 1)}
	case n == 2:
		a, b, c := coeffs[2], coeffs[1], coeffs[0]
		radicand := b.times(b).plus(a.times(c), big.NewRat(-4, 1))
		divisor := cadPoly{}.plus(a, big.NewRat(2, 1))
		return []*cadBound{branch(negated(b), radicand, divisor, one, 2), branch(negated(b), radicand, divisor, big.NewRat(-1, 1), 2)}
	case n > 2 && !middle && coeffs[n].isConstant():
		// y^n = q; the principal root is that of a positive number, and q has one sign on the cell.
		q := cadPoly{}.plus(coeffs[0], new(big.Rat).Neg(new(big.Rat).Inv(coeffs[n].constant())))
		unit := cadConstant(one)
		switch sign := cadSign(q, point); {
		case sign < 0 && n%2 == 1:
			return []*cadBound{branch(cadPoly{}, negated(q), unit, big.NewRat(-1, 1), n)}
		case sign < 0:
			return nil
		case n%2 == 1:
			return []*cadBound{branch(cadPoly{}, q, unit, one, n)}
		}
		return []*cadBound{branch(cadPoly{}, q, unit, one, n), branch(cadPoly{}, q, unit, big.NewRat(-1, 1), n)}
	}
	if f.equal(cadFromUnivariate(f.constants(level), level)) {
		var out []*cadBound
		for _, a := range cadRealRoots(f.constants(level)) {
			text, err := inequalityRootText(a.inequalityRoot, s.names[level])
			out = append(out, &cadBound{text: text, err: err, of: f, number: a})
		}
		return out
	}
	return []*cadBound{{of: f, err: declineCommand("a bound of %s is a zero of %s, which was not written with roots", s.names[level], f.text(s.names))}}
}

// normalize takes squares out of the root and divides by the common factor of all parts, so that the numbers are integers.
func (b *cadBound) normalize() {
	if b.scale.Sign() != 0 && b.index == 2 {
		// sqrt(p/q*R) = s/q*sqrt(t*R) with p*q = s^2*t, for a primitive R.
		_, c := b.radicand.primitive()
		size := new(big.Rat).Abs(c)
		square, rest := cadSquarePart(new(big.Int).Mul(size.Num(), size.Denom()))
		b.radicand = cadPoly{}.plus(b.radicand, new(big.Rat).Quo(new(big.Rat).SetInt(rest), size))
		b.scale = new(big.Rat).Mul(b.scale, new(big.Rat).SetFrac(square, size.Denom()))
	}
	_, common := b.divisor.primitive() // has the sign of the divisor
	negative := common.Sign() < 0
	if len(b.center) > 0 {
		_, c := b.center.primitive()
		common = cadCommonFactor(common, c)
	}
	if b.scale.Sign() != 0 {
		common = cadCommonFactor(common, b.scale)
	}
	if common = new(big.Rat).Abs(common); negative {
		common.Neg(common)
	}
	inverse := new(big.Rat).Inv(common)
	b.divisor = cadPoly{}.plus(b.divisor, inverse)
	b.center = cadPoly{}.plus(b.center, inverse)
	b.scale = new(big.Rat).Mul(b.scale, inverse)
}

// cadCommonFactor is the largest rational number that both are integer multiples of.
func cadCommonFactor(a, b *big.Rat) *big.Rat {
	num := new(big.Int).GCD(nil, nil, new(big.Int).Abs(a.Num()), new(big.Int).Abs(b.Num()))
	g := new(big.Int).GCD(nil, nil, a.Denom(), b.Denom())
	return new(big.Rat).SetFrac(num, new(big.Int).Mul(a.Denom(), new(big.Int).Quo(b.Denom(), g)))
}

// cadSquarePart writes n = s^2*t for n > 0; only squares of small primes, and a square that is left, are taken out.
func cadSquarePart(n *big.Int) (s, t *big.Int) {
	s, t = big.NewInt(1), new(big.Int).Set(n)
	for p := int64(2); p < 1000; p++ {
		q, square := big.NewInt(p), big.NewInt(p*p)
		for {
			quotient, remainder := new(big.Int).QuoRem(t, square, new(big.Int))
			if remainder.Sign() != 0 {
				break
			}
			s, t = new(big.Int).Mul(s, q), quotient
		}
	}
	if root := new(big.Int).Sqrt(t); new(big.Int).Mul(root, root).Cmp(t) == 0 {
		return s.Mul(s, root), big.NewInt(1)
	}
	return s, t
}

func (b *cadBound) write(names []string) string {
	top := ""
	if len(b.center) > 0 || b.scale.Sign() == 0 {
		top = b.center.text(names)
	}
	if b.scale.Sign() != 0 {
		root := "sqrt(" + b.radicand.text(names) + ")"
		if b.index != 2 {
			root = b.radicand.text(names)
			if len(b.radicand) > 1 || strings.ContainsAny(root, "*^/-") {
				root = "(" + root + ")"
			}
			root += "^(1/" + strconv.Itoa(b.index) + ")"
		}
		size := new(big.Rat).Abs(b.scale)
		if size.Cmp(big.NewRat(1, 1)) != 0 {
			if size.IsInt() {
				root = size.RatString() + "*" + root
			} else {
				root = "(" + size.RatString() + ")*" + root
			}
		}
		switch {
		case top == "" && b.scale.Sign() < 0:
			top = "-" + root
		case top == "":
			top = root
		case b.scale.Sign() < 0:
			top += " - " + root
		default:
			top += " + " + root
		}
	}
	if b.divisor.equal(cadConstant(big.NewRat(1, 1))) {
		return top
	}
	if len(b.center) > 1 || len(b.center) > 0 && b.scale.Sign() != 0 {
		top = "(" + top + ")"
	}
	below := b.divisor.text(names)
	if len(b.divisor) > 1 || strings.Contains(below, "*") {
		below = "(" + below + ")"
	}
	return top + "/" + below
}

// write lists the pieces, each with all unknowns.
func (s *cadSolver) write(root *cadNode) []string {
	var out []string
	var visit func(set *cadSet, level int, before []string)
	visit = func(set *cadSet, level int, before []string) {
		if level == len(s.names) {
			out = append(out, strings.Join(before, " and "))
			return
		}
		for _, p := range set.pieces {
			for _, b := range []*cadBound{p.low, p.high} {
				if b != nil && b.err != nil {
					panic(cadStop{b.err})
				}
			}
			visit(p.over, level+1, append(before[:len(before):len(before)], p.write(s.names[level])))
		}
	}
	visit(root.set, 0, nil)
	return out
}

func (p cadPiece) write(name string) string {
	sign := func(closed bool) string {
		if closed {
			return "="
		}
		return ""
	}
	switch {
	case p.low == nil && p.high == nil:
		return name + " real"
	case p.low == nil:
		return name + " <" + sign(p.highClosed) + " " + p.high.text
	case p.high == nil:
		return name + " >" + sign(p.lowClosed) + " " + p.low.text
	case p.lowClosed && p.highClosed && p.low.text == p.high.text:
		return name + " = " + p.low.text
	}
	return p.low.text + " <" + sign(p.lowClosed) + " " + name + " <" + sign(p.highClosed) + " " + p.high.text
}
