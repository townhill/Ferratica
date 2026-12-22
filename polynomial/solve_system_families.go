package polynomial

import (
	"context"
	"errors"
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
)

// Systems whose solution set is not a finite list, and unknowns in denominators.
//
// Families. When the elimination of solve_system.go reaches an unknown x_i that no polynomial
// restricts, x_i is free: it stands for itself, and the computation goes on over K(x_i). The
// result is a list of branches. A branch is a map from the unknowns to expressions in its free
// unknowns, for every chain of roots of its tower.
//
//   - A branch contains only solutions. Its values satisfy every equation as an identity over
//     the free unknowns, so they solve the system wherever they are defined, that is where the
//     denominators in them do not vanish. These are the conditions of the branch.
//   - The branches miss a solution only where the computation does not specialise: where one of
//     the elements inverted on the way vanishes (exact_linalg.go). Each such element is a
//     polynomial c in the free unknowns and the parameters. The solutions with c = 0 are the
//     solutions of the system with the equation c = 0 added, and that system is solved in the
//     same way. c is a nonzero element of K[free unknowns], and the ideal of the system contains
//     no such element (the free unknowns are independent modulo it), so the ideal grows each
//     time, and by Hilbert's basis theorem this ends.
//
// So the union of all branches is the complete solution set. An element inverted that has no
// unknown in it is a condition on the parameters, as before, and holds for the whole answer.
// Branches that lie in another branch are then left out. That is decided exactly, and a branch
// is kept in every case of doubt: the union is the same either way.
//
// Factors. An equation f*g = 0 holds where f = 0 or g = 0, so the system is first split into one
// subsystem for each choice of an irreducible factor of every equation. Repeated factors go. This
// changes nothing about the solutions, and the bases of the parts are far smaller than that of
// the whole.
//
// Denominators. An equation is multiplied by its denominators, which can add solutions at which
// the equation as typed has no value. Let d be the product of all the divisors, as written
// (x/x has the divisor x, and 1/(1/x) has the divisors 1/x and x). A further unknown z and the
// equation z*d = 1 remove exactly the points with d = 0 (Rabinowitsch's trick): over the others
// z is determined, z = 1/d.

// CLAUDE.md section 7 override (work guards). The decomposition above always ends, but there is
// no useful bound on its cost, and lexicographic Groebner bases can grow beyond any practical
// limit. The systems of this file used to be declined at once, so they get limits: on the number
// of subsystems, on the work of their Groebner bases together, and on the arithmetic in the values
// of the solutions. The work is counted, not timed, so that the outcome does not depend on the
// machine. Running out declines the system; it never shortens the list. The correct version has no
// limit.
const (
	exMaxSubsystems = 100
	// exFamilyBasisWork is counted by the engine (gbMeter). Three dense systems of degree 3 to 7
	// took 1 to 31 seconds to reach it.
	exFamilyBasisWork = 1 << 26
	// exFamilyFieldWork is counted by exCtx.mulK. The systems tried by hand took at most 1,300;
	// sums of three square roots reached it in 4 to 15 seconds.
	exFamilyFieldWork = 1 << 15
	// exMaxFactorChoices: with more choices of factors than this, repeated factors are removed and
	// the system is left whole.
	exMaxFactorChoices = 64
)

var errExSystemBudget = errors.New("the system was not solved within the work limit of this command")

// boundedBasis is the exact lexicographic Groebner basis within the work left, which it reduces.
func (s *exSystem) boundedBasis(texts []string, left *int64) ([]string, error) {
	order := s.order()
	inputs, err := gbParseInputs(texts, order)
	if err != nil {
		return nil, err
	}
	kind, err := gbOrderKind("lex")
	if err != nil {
		return nil, err
	}
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	meter := &gbMeter{ctx: ctx, headStartWork: *left, onHeadStart: cancel}
	basis, err := groebnerBuchbergerStrings(inputs, order, kind, nil, meter)
	*left -= meter.work
	if errors.Is(err, context.Canceled) {
		return nil, errExSystemBudget
	}
	return basis, err
}

// decompose returns the branches of the complete solution set (see the file comment). From here on
// a factor with an unknown in it is no longer recorded as a condition of the whole answer.
func (s *exSystem) decompose() (branches []exBranch, err error) {
	c := s.c
	fieldWork := int64(exFamilyFieldWork)
	c.fieldWork = &fieldWork
	defer func() {
		c.fieldWork = nil
		if r := recover(); r != nil {
			if _, ok := r.(exAbort); !ok {
				panic(r)
			}
			branches, err = nil, errExSystemBudget
		}
	}()
	s.families = true
	c.splitOn = map[int]bool{}
	for gi := range s.isVar {
		c.splitOn[gi] = true
	}

	queue, err := s.factorChoices()
	if err != nil {
		return nil, err
	}
	seen := map[string]bool{}
	var all []exBranch
	left := int64(exFamilyBasisWork)
	for n := 0; len(queue) > 0; n++ {
		if n >= exMaxSubsystems+exMaxFactorChoices {
			return nil, errExSystemBudget
		}
		job := queue[0]
		queue = queue[1:]
		basis := []string{}
		if len(job) > 0 {
			var err error
			if basis, err = s.boundedBasis(job, &left); err != nil {
				return nil, err
			}
		}
		key := strings.Join(basis, "\x00")
		if seen[key] {
			continue
		}
		seen[key] = true
		c.splits, c.required = nil, map[string]bool{}
		parameterOnly, err := s.loadBasis(basis)
		if err != nil {
			return nil, err
		}
		if parameterOnly != nil {
			c.requireNonzeroSp(parameterOnly) // no solution where it does not vanish
			continue
		}
		if err := s.enumerate(); err != nil {
			return nil, err
		}
		for _, br := range s.branches {
			s.denominators(br) // recorded: the values must be defined
		}
		all = append(all, s.branches...)
		for _, f := range c.splits {
			text, _ := f.format(c.g)
			queue = append(queue, append(append([]string(nil), basis...), text))
		}
	}
	return s.irredundant(all)
}

// factorChoices splits the equations into their factors (see the file comment): a list of systems
// that together have the solutions of s.nums. A factor without an unknown is a condition on the
// parameters.
func (s *exSystem) factorChoices() ([][]string, error) {
	var factors [][]string
	choices := 1
	for _, p := range s.nums {
		if p.isZero() {
			continue
		}
		var list []string
		radical := spConst(big.NewRat(1, 1))
		if vars, _ := spVarDegrees(p); s.hasUnknown(vars) {
			for _, f := range s.c.conditionFactors(p) {
				if vars, _ := spVarDegrees(f); !s.hasUnknown(vars) {
					s.c.requireNonzeroSp(f)
					continue
				}
				text, _ := f.format(s.c.g)
				list = append(list, text)
				var err error
				if radical, err = radical.mul(f); err != nil {
					return nil, err
				}
			}
		} else {
			text, _ := p.format(s.c.g)
			list = []string{text}
			radical = p
		}
		if choices*len(list) > exMaxFactorChoices {
			text, _ := radical.format(s.c.g)
			list = []string{text}
		}
		choices *= len(list)
		factors = append(factors, list)
	}
	out := [][]string{nil}
	for _, list := range factors {
		var next [][]string
		for _, chosen := range out {
			for _, f := range list {
				next = append(next, append(append([]string(nil), chosen...), f))
			}
		}
		out = next
	}
	return out, nil
}

// denominators lists the irreducible factors of the denominators in the values and relations of
// a branch that contain an unknown, sorted by their text, and records all of them.
func (s *exSystem) denominators(br exBranch) []string {
	seen := map[string]bool{}
	var out []string
	collect := func(e exElem) {
		for _, r := range e {
			if r == nil || r.IsZero() || r.Den.IsConstant() {
				continue
			}
			den, err := spFromPolyMV(r.Den, s.c.g)
			if err != nil {
				continue
			}
			s.c.requireNonzeroSp(den)
			for _, f := range s.c.conditionFactors(den) {
				vars, _ := spVarDegrees(f)
				text, _ := f.format(s.c.g)
				if s.c.splitsAt(vars) && !seen[text] {
					seen[text] = true
					out = append(out, text)
				}
			}
		}
	}
	for _, v := range br.vals {
		collect(v)
	}
	for _, rel := range br.t.rel {
		for _, r := range rel {
			collect(r)
		}
	}
	sort.Strings(out)
	return out
}

// conditionFactors splits p into irreducible factors, or returns p made primitive when the
// factorizer does not finish (exConditionFactorBudget).
func (c *exCtx) conditionFactors(p *spPoly) []*spPoly {
	factors, err := exFactorize(p, c.g, exConditionFactorBudget)
	if err != nil || len(factors) == 0 {
		prim := p.clone()
		prim.scaleBy(new(big.Rat).Inv(spPrimitiveScale(prim, c.g)))
		return []*spPoly{prim}
	}
	out := make([]*spPoly, len(factors))
	for i, f := range factors {
		out[i] = f.poly
	}
	return out
}

func (br exBranch) freeCount() int {
	n := 0
	for _, f := range br.free {
		if f {
			n++
		}
	}
	return n
}

// irredundant leaves out the branches that lie in another one, larger families first.
func (s *exSystem) irredundant(all []exBranch) ([]exBranch, error) {
	sort.SliceStable(all, func(a, b int) bool { return all[a].freeCount() > all[b].freeCount() })
	var kept []exBranch
	for _, br := range all {
		covered := false
		for _, other := range kept {
			if s.contains(other, br) {
				covered = true
				break
			}
		}
		if !covered {
			kept = append(kept, br)
		}
	}
	return kept, nil
}

// contains reports that every point of b is a point of the family f. The points of f are given
// by triangular equations: each generator of its tower is the value of one unknown and satisfies
// its relation, and every other unknown equals its value, an expression in the generators and
// the free unknowns. b lies in f when all of these hold at b and no denominator in them
// vanishes there. "False" is not a statement about b.
func (s *exSystem) contains(f, b exBranch) bool {
	var norms []*PolyMV
	at := func(e exElem) (exElem, bool) {
		sum := b.t.zero()
		for idx, coeff := range f.t.pad(e) {
			if coeff.IsZero() {
				continue
			}
			num, err := spFromPolyMV(coeff.Num, s.c.g)
			if err != nil {
				return nil, false
			}
			den, err := spFromPolyMV(coeff.Den, s.c.g)
			if err != nil {
				return nil, false
			}
			inv, norm, err := b.t.tryInv(s.eval(den, b, -1)[0])
			if err != nil {
				return nil, false
			}
			norms = append(norms, norm)
			term := b.t.mul(s.eval(num, b, -1)[0], inv)
			for k, d := range f.t.deg {
				for e := idx % d; e > 0; e-- {
					term = b.t.mul(term, b.vals[f.gens[k]])
				}
				idx /= d
			}
			sum = b.t.add(sum, term, 1)
		}
		return sum, true
	}
	for j, v := range f.vals {
		if f.free[j] {
			continue
		}
		got, ok := at(v)
		if !ok || !exIsZero(b.t.add(got, b.vals[j], -1)) {
			return false
		}
	}
	for k, d := range f.t.deg {
		sum, power := b.t.zero(), b.t.fromK(exOne)
		for j := 0; j < d; j++ {
			got, ok := at(f.t.rel[k][j])
			if !ok {
				return false
			}
			sum = b.t.add(sum, b.t.mul(got, power), 1)
			power = b.t.mul(power, b.vals[f.gens[k]])
		}
		if !exIsZero(b.t.add(sum, power, 1)) {
			return false
		}
	}
	for _, norm := range norms {
		p, err := spFromPolyMV(norm, s.c.g)
		if err != nil {
			return false
		}
		if vars, _ := spVarDegrees(p); s.c.splitsAt(vars) {
			return false // b lies in f only where this does not vanish
		}
	}
	for _, norm := range norms {
		s.c.requireNonzero(norm)
	}
	return true
}

// systemDivisors lists every expression that e, as written, divides by: the right side of each
// quotient and the base of each negative power, at every depth.
func systemDivisors(e ast.Expr) []ast.Expr {
	var out []ast.Expr
	mapExprAST(e, func(n ast.Expr) ast.Expr {
		if b, ok := n.(*ast.BinaryExpr); ok {
			switch b.Op {
			case ast.BinaryDiv:
				out = append(out, b.Right)
			case ast.BinaryPow:
				if q, ok := rationalConstant(b.Right); ok && q.Sign() < 0 {
					out = append(out, b.Left)
				}
			}
		}
		return n
	})
	return out
}

// rationalConstant reads an expression with a rational value and no symbol in it.
func rationalConstant(e ast.Expr) (*big.Rat, bool) {
	p, err := spFromAST(e, newSpGens(), false)
	if err != nil || len(p.terms) > 1 {
		return nil, false
	}
	if p.isZero() {
		return new(big.Rat), true
	}
	c, ok := p.terms[""]
	if !ok {
		return nil, false
	}
	return new(big.Rat).SetFrac(c, p.den), true
}

// addGuard adds the unknown z and the equation z*d - 1 = 0, where d is the product of the
// distinct irreducible factors of the divisors that contain an unknown. z must already be the
// first unknown of s.
func (s *exSystem) addGuard(z string, divisors []ast.Expr) error {
	seen := map[string]bool{}
	product := spConst(big.NewRat(1, 1))
	for _, d := range divisors {
		frac, err := spFractionFromAST(d, spPolynomialLeaf(s.c.g))
		if err != nil {
			return err
		}
		if frac.num.isZero() {
			return exInputErr("division by zero")
		}
		if vars, _ := spVarDegrees(frac.num); !s.hasUnknown(vars) {
			s.c.requireNonzeroSp(frac.num)
			continue
		}
		for _, f := range s.c.conditionFactors(frac.num) {
			vars, _ := spVarDegrees(f)
			text, _ := f.format(s.c.g)
			if !s.hasUnknown(vars) || seen[text] {
				if !seen[text] {
					s.c.requireNonzeroSp(f)
				}
				continue
			}
			seen[text] = true
			if product, err = product.mul(f); err != nil {
				return err
			}
		}
	}
	guard, err := spGen(s.c.g.index[z]).mul(product)
	if err != nil {
		return err
	}
	s.nums = append(s.nums, guard.add(spConst(big.NewRat(1, 1)), -1))
	return nil
}

func (s *exSystem) hasUnknown(gens []int) bool {
	for _, gi := range gens {
		if _, ok := s.isVar[gi]; ok {
			return true
		}
	}
	return false
}
