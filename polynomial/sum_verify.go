package polynomial

import (
	"fmt"
	"math/big"
	"sort"

	"ferratica/ast"
)

// This file checks a closed form of the sum command against the terms added one by one, in
// exact rational arithmetic (sum_exact_eval.go), before it is printed. It follows the check of
// dsolve (dsolveCheckSolution): every symbol gets generic values, and a candidate that fails, or
// that cannot be evaluated at enough points, is declined. Unlike dsolve's, the comparison is
// exact, since a hypergeometric term at integer points and rational parameter values is a
// rational number. The check guards the reading of the summand and the printing of the result;
// the antidifference itself is proved symbolically (sumProblem.gosper).

// sumSampleRationals are the values the parameters take: away from 0, 1 and -1, where closed
// forms degenerate, and on both sides of 1 in absolute value.
var sumSampleRationals = []*big.Rat{
	big.NewRat(3, 2), big.NewRat(-2, 3), big.NewRat(5, 4), big.NewRat(7, 3), big.NewRat(-5, 2), big.NewRat(2, 5),
	big.NewRat(-7, 4), big.NewRat(4, 3), big.NewRat(9, 5), big.NewRat(-1, 3), big.NewRat(3, 1), big.NewRat(-2, 1),
}

// sumSmallRationals are parameter values for a convergence condition abs(c) < 1; the larger
// ones serve a base that occurs inverted.
var sumSmallRationals = []*big.Rat{
	big.NewRat(1, 3), big.NewRat(-1, 4), big.NewRat(2, 5), big.NewRat(-3, 7), big.NewRat(1, 6), big.NewRat(-2, 9),
	big.NewRat(3, 1), big.NewRat(-4, 1), big.NewRat(5, 2), big.NewRat(-7, 3), big.NewRat(1, 2), big.NewRat(-1, 5),
}

var sumSampleOffsets = []int64{0, 1, 2, 3, 5, 8, 13, 4, 7, 11, 6, 9}

func sumSortedSymbols(k string, exprs ...ast.Expr) []string {
	syms := map[string]bool{}
	for _, e := range exprs {
		if e != nil {
			sumCollectSymbols(e, syms)
		}
	}
	delete(syms, k)
	names := make([]string, 0, len(syms))
	for s := range syms {
		names = append(names, s)
	}
	sort.Strings(names)
	return names
}

func sumRatInt64(v *big.Rat) (int64, bool) {
	if v == nil || !v.IsInt() || !v.Num().IsInt64() {
		return 0, false
	}
	return v.Num().Int64(), true
}

// verifyFinite checks result = sum_{k=lo}^{hi} summand at sample values of the symbols.
func (p *sumProblem) verifyFinite(result string, hi ast.Expr) error {
	resultAST, err := parseStandaloneExpr(result)
	if err != nil {
		return fmt.Errorf("internal check failed: the closed form %s does not parse", result)
	}
	names := sumSortedSymbols(p.k, p.norm, p.lo, hi, resultAST)
	inLimits := map[string]bool{}
	for _, s := range sumSortedSymbols(p.k, p.lo, hi) {
		inLimits[s] = true
	}
	base := int64(0)
	if p.loInt != nil {
		base = *p.loInt
	}
	need := 4
	if len(names) == 0 {
		need = 1
	}
	passed := 0
	for attempt := 0; attempt < 60 && passed < need; attempt++ {
		env := map[string]*big.Rat{}
		for i, name := range names {
			if inLimits[name] {
				env[name] = big.NewRat(base+sumSampleOffsets[(attempt*(i+1)+2*i)%len(sumSampleOffsets)], 1)
			} else {
				env[name] = sumSampleRationals[(attempt*5+i*3)%len(sumSampleRationals)]
			}
		}
		loV, err := sumEvalExact(p.lo, env)
		if err != nil {
			continue
		}
		hiV, err := sumEvalExact(hi, env)
		if err != nil {
			continue
		}
		lo, okL := sumRatInt64(loV)
		top, okH := sumRatInt64(hiV)
		if !okL || !okH || top < lo-1 || top-lo >= sumDirectMaxTerms {
			continue
		}
		if len(names) > 0 && top-lo > 40 {
			continue
		}
		if p.upperBound != nil && top >= *p.upperBound {
			continue
		}
		direct, err := sumDirect(p.norm, p.k, lo, top, env)
		if err != nil {
			continue
		}
		closed, err := sumEvalExact(resultAST, env)
		if err != nil {
			continue
		}
		if direct.Cmp(closed) != 0 {
			return fmt.Errorf("internal check failed: the closed form disagrees with the terms added one by one")
		}
		passed++
	}
	if passed < need {
		return fmt.Errorf("the closed form could not be checked against the terms added one by one")
	}
	return nil
}

// verifyLimit checks that the partial sums approach value: with the upper limit at lo + 12 and
// at lo + 192, the distance to value must at least halve (or be zero). Convergence is proved
// before this is called; the check guards the value.
func (p *sumProblem) verifyLimit(partial, upper, value string) error {
	partialAST, err := parseStandaloneExpr(partial)
	if err != nil {
		return fmt.Errorf("internal check failed: the partial sum %s does not parse", partial)
	}
	valueAST, err := parseStandaloneExpr(value)
	if err != nil {
		return fmt.Errorf("internal check failed: the value %s does not parse", value)
	}
	names := sumSortedSymbols(upper, partialAST, valueAST, p.lo)
	inLimits := map[string]bool{}
	for _, s := range sumSortedSymbols(p.k, p.lo) {
		inLimits[s] = true
	}
	var bases []ast.Expr
	for _, c := range p.absBelowOne {
		parsed, err := parseStandaloneExpr(c.String())
		if err != nil {
			return fmt.Errorf("internal check failed: cannot read the base %s", c.String())
		}
		bases = append(bases, parsed)
	}
	// A base that is a constant must be below 1 at the sample value of its symbol too.
	for _, g := range p.groups {
		if !g.kernel.hasAtoms() && p.onlyConstants(g.kernel.base) {
			if parsed, err := parseStandaloneExpr(g.kernel.base.String()); err == nil {
				bases = append(bases, parsed)
			}
		}
	}
	need := 2
	if len(names) == 0 {
		need = 1
	}
	passed := 0
	one := big.NewRat(1, 1)
	for attempt := 0; attempt < 80 && passed < need; attempt++ {
		env := map[string]*big.Rat{}
		for i, name := range names {
			if inLimits[name] {
				env[name] = big.NewRat(sumSampleOffsets[(attempt+i)%len(sumSampleOffsets)], 1)
			} else {
				env[name] = sumSmallRationals[(attempt*(i+1)+i*5)%len(sumSmallRationals)]
			}
		}
		inside := true
		for _, b := range bases {
			v, err := sumEvalExact(b, env)
			if err != nil || new(big.Rat).Abs(v).Cmp(one) >= 0 {
				inside = false
				break
			}
		}
		if !inside {
			continue
		}
		loV, err := sumEvalExact(p.lo, env)
		if err != nil {
			continue
		}
		lo, ok := sumRatInt64(loV)
		if !ok {
			continue
		}
		v, err := sumEvalExact(valueAST, env)
		if err != nil {
			continue
		}
		distance := func(n int64) (*big.Rat, error) {
			env[upper] = big.NewRat(n, 1)
			s, err := sumEvalExact(partialAST, env)
			if err != nil {
				return nil, err
			}
			d := s.Sub(s, v)
			return d.Abs(d), nil
		}
		d1, err := distance(lo + 12)
		if err != nil {
			continue
		}
		d2, err := distance(lo + 192)
		if err != nil {
			continue
		}
		if d2.Sign() != 0 && new(big.Rat).Add(d2, d2).Cmp(d1) > 0 {
			return fmt.Errorf("internal check failed: the partial sums do not approach %s", value)
		}
		passed++
	}
	if passed < need {
		return fmt.Errorf("the value of the series could not be checked against its partial sums")
	}
	return nil
}
