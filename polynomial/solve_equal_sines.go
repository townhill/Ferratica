package polynomial

import (
	"errors"
	"fmt"
	"maps"
	"math"
	"math/big"
	"math/cmplx"
	"slices"
	"strings"

	"ferratica/ast"
)

// One sine or cosine equal to another, sin(x+pi/3) = cos(2*x).
//
// sin(u) = sin(v) exactly when u = v + 2*n*pi or u = pi - v + 2*n*pi, for complex u and v too, because
// sin(u) - sin(v) = 2*cos((u+v)/2)*sin((u-v)/2). A cosine is cos(u) = sin(pi/2 - u), and -sin(v) = sin(-v). With
// arguments linear in the unknown both equations are linear, and no other step is needed.
//
// The other methods come first: they write the solutions of sin(2*x) = cos(x) and the like as they always did.

// reduceOrEqualSines is reduce, and for a sine equal to another sine that reduce declines the solutions of the
// two linear equations. Candidates that have to be checked are no solutions beside other symbols, where they
// cannot be, as for sin(a*x) = cos(a*x). num is the numerator of f in the kernels.
func (s *eqSolver) reduceOrEqualSines(f ast.Expr, x string, hasX bool, num *spPoly, g *spGens, ks []int, kernels map[int]ast.Expr, depth int) ([]string, error) {
	before := *s
	before.known, before.settled, before.also = maps.Clone(s.known), maps.Clone(s.settled), slices.Clone(s.also)
	solutions, err := s.reduce(f, x, hasX, ks, kernels, depth)
	unchecked := err == nil && s.symbolic && s.needsVerify && !before.needsVerify
	// Angles that are a rational part of a turn have a tangent of any degree: a root RootOf(P, k) of its polynomial is correct, but
	// says less than the family of the angle itself.
	numbered := err == nil && slices.ContainsFunc(solutions, func(c string) bool { return strings.Contains(c, ast.RootOfHead+"(") })
	if hasX || !unchecked && !numbered && !errors.Is(err, ErrSolveDeclined) {
		return solutions, err
	}
	u, v, coefficient, ok := equalSines(num, g, ks, kernels, x)
	if !ok {
		return solutions, err
	}
	// What the first attempt noted about its own candidates does not count here.
	after := *s
	*s = before
	s.fresh, s.guardZeroCache = after.fresh, after.guardZeroCache
	own, ownErr := s.solveEqualSines(u, v, coefficient, x, depth)
	if ownErr != nil && !errors.Is(ownErr, errSolveReducesToZero) {
		*s = after
		return solutions, err
	}
	return own, ownErr
}

// equalSines reads num = c*S(u) ± c*T(v), S and T one of sin and cos and u and v linear in x, as
// sin(first) = sin(second).
func equalSines(num *spPoly, g *spGens, ks []int, kernels map[int]ast.Expr, x string) (first, second, coefficient ast.Expr, ok bool) {
	if len(ks) != 2 {
		return nil, nil, nil, false
	}
	rest := num
	var sines [2]ast.Expr
	var factors [2]*spPoly
	for k, gi := range ks {
		call, isCall := kernels[gi].(*ast.CallExpr)
		if !isCall || len(call.Args) != 1 {
			return nil, nil, nil, false
		}
		if _, _, linear := affineInSymbol(call.Args[0], x); !linear {
			return nil, nil, nil, false
		}
		switch call.Callee.Name {
		case "sin":
			sines[k] = call.Args[0]
		case "cos":
			sines[k] = ast.NewSub(ast.NewDiv(ast.NewVariable("pi"), ast.NewNumberLiteral(big.NewRat(2, 1))), call.Args[0])
		default:
			return nil, nil, nil, false
		}
		parts, degree := spCoefficientsIn(num, gi)
		if degree != 1 {
			return nil, nil, nil, false
		}
		factors[k] = parts[1]
		term, err := parts[1].mul(spGen(gi))
		if err != nil {
			return nil, nil, nil, false
		}
		rest = rest.add(term, -1)
	}
	if !rest.isZero() {
		return nil, nil, nil, false
	}
	switch {
	case factors[0].add(factors[1], 1).isZero():
	case factors[0].add(factors[1], -1).isZero():
		sines[1] = ast.NewSub(ast.NewNumberLiteral(new(big.Rat)), sines[1])
	default:
		return nil, nil, nil, false
	}
	coefficient, err := spExpr(factors[0], g)
	return sines[0], sines[1], coefficient, err == nil
}

// sineFamily is slope*x + offset = 2*n*pi, for all integers n.
type sineFamily struct{ slope, offset *spPoly }

var errEqualSinesUndecided = errors.New("the two linear equations are not decided")

// solveEqualSines solves c*(sin(u) - sin(v)) = 0 for u and v linear in x.
//
// With symbols in the equation it can hold for every x at some of their values: where c is 0, and where one of
// the two linear equations has the slope 0 and an offset that is a multiple of 2*pi. The first is a condition of
// the solutions, and so is the second where one of the two is known: a != 1 for sin(a*x) = sin(x), and
// sin(a/2) != 0 for sin(x+a) = sin(x). (sin(a*x+b) = sin(x) needs a = 1 and b = 2*k*pi together, which is not
// said, as b/a solves a*x = b for a != 0 and nothing is said of a = b = 0.)
func (s *eqSolver) solveEqualSines(u, v, c ast.Expr, x string, depth int) ([]string, error) {
	g := newSpGens()
	xi, err := g.intern(x, false, true)
	if err != nil {
		return nil, err
	}
	var conditions []string
	notZero := func(e ast.Expr) error {
		own, zero, err := nonzeroConditions(e, nil)
		if err == nil && zero {
			err = errEqualSinesUndecided
		}
		for _, condition := range own {
			if !slices.Contains(conditions, condition) {
				conditions = append(conditions, condition)
			}
		}
		return err
	}
	if err := notZero(c); err != nil {
		return nil, err
	}
	var families []sineFamily
	for _, difference := range []ast.Expr{ast.NewSub(u, v), ast.NewSub(ast.NewAdd(u, v), ast.NewVariable("pi"))} {
		p, err := spFromAST(difference, g, true)
		if err != nil {
			return nil, err
		}
		family := sineFamily{slope: spZero(), offset: spZero()}
		parts, _ := spCoefficientsIn(p, xi)
		if parts[1] != nil {
			family.slope = parts[1]
		}
		if parts[0] != nil {
			family.offset = parts[0]
		}
		always := twicePiMultiple(family.offset, g)
		if !family.slope.isZero() {
			if negativeSlope(family.slope, g) { // n runs through all integers, so the sign is free
				family.slope, family.offset = family.slope.neg(), family.offset.neg()
			}
			families = append(families, family)
			slope, err := spExpr(family.slope, g)
			if err != nil {
				return nil, err
			}
			if symbols, _, err := ExprSymbolsString(ast.Format(slope)); err != nil {
				return nil, err
			} else if always && len(symbols) > 0 {
				if err := notZero(slope); err != nil {
					return nil, err
				}
			}
			continue
		}
		if !always {
			if always, err = s.offsetIsPeriod(family.offset, g, notZero); err != nil {
				return nil, err
			}
		}
		if always {
			return nil, errSolveReducesToZero
		}
	}
	if len(families) == 2 {
		switch {
		case families[0].contains(families[1], g):
			families = families[:1]
		case families[1].contains(families[0], g):
			families = families[1:]
		}
	}
	if len(conditions) > 0 && depth > 0 {
		return nil, errEqualSinesUndecided // the conditions of a candidate are those that the outermost step notes
	}
	s.conditional = s.conditional || len(conditions) > 0
	var out []string
	for _, family := range families {
		slope, err := spExpr(family.slope, g)
		if err != nil {
			return nil, err
		}
		offset, err := spExpr(family.offset, g)
		if err != nil {
			return nil, err
		}
		found, err := s.solveEqual(ast.NewAdd(ast.NewMul(slope, ast.NewVariable(x)), offset), "2*pi*"+s.param, x, depth)
		if err != nil {
			return nil, err
		}
		for _, solution := range found {
			s.known[solution] = conditions
		}
		out = append(out, found...)
	}
	return out, nil
}

// offsetIsPeriod decides whether an offset without the unknown is 2*n*pi for an integer n. One with symbols is
// not, under the condition sin(offset/2) != 0, which goes to notZero.
func (s *eqSolver) offsetIsPeriod(p *spPoly, g *spGens, notZero func(ast.Expr) error) (bool, error) {
	offset, err := spExpr(p, g)
	if err != nil {
		return false, err
	}
	text := ast.Format(offset)
	if symbols, _, err := ExprSymbolsString(text); err != nil {
		return false, err
	} else if len(symbols) > 0 {
		half := p.clone()
		half.scaleBy(big.NewRat(1, 2))
		if negativeSlope(half, g) {
			half = half.neg()
		}
		argument, err := spExpr(half, g)
		if err != nil {
			return false, err
		}
		return false, notZero(ast.NewCall("sin", argument))
	}
	value, ok := systemValue("("+text+")/(2*pi)", nil)
	if !ok || math.Abs(real(value)) > 1<<50 {
		return false, errEqualSinesUndecided
	}
	return s.constantVanishes(fmt.Sprintf("(%s) - 2*pi*(%d)", text, int64(math.Round(real(value)))))
}

// negativeSlope reports a number that is negative, or i times one, and an expression in symbols that is
// written with a minus in front.
func negativeSlope(p *spPoly, g *spGens) bool {
	text, _ := p.format(g)
	if value, ok := systemValue(text, nil); ok {
		noise := 1e-10 * cmplx.Abs(value)
		return real(value) < -noise || math.Abs(real(value)) <= noise && imag(value) < 0
	}
	return strings.HasPrefix(text, "-")
}

func spExpr(p *spPoly, g *spGens) (ast.Expr, error) {
	text, _ := p.format(g)
	return parseStandaloneExpr(text)
}

// contains reports that every solution of other is one of f: with the slopes in the ratio m = f.slope/other.slope,
// an integer, f.offset - m*other.offset is a multiple of 2*pi.
func (f sineFamily) contains(other sineFamily, g *spGens) bool {
	m, ok := spRationalRatio(f.slope, other.slope)
	if !ok || !m.IsInt() {
		return false
	}
	scaled := other.offset.clone()
	scaled.scaleBy(m)
	return twicePiMultiple(f.offset.add(scaled, -1), g)
}

// twicePiMultiple reads p as 2*k*pi, k an integer.
func twicePiMultiple(p *spPoly, g *spGens) bool {
	if p.isZero() {
		return true
	}
	pi, known := g.index["pi"]
	if !known {
		return false
	}
	q, ok := spRationalRatio(p, spGen(pi))
	return ok && new(big.Rat).Quo(q, big.NewRat(2, 1)).IsInt()
}
