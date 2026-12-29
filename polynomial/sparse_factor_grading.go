package polynomial

import (
	"math/big"
	"sort"
)

// Gradings of a polynomial, for spFactorize: fewer variables, and so a smaller image.
//
// Let w be integer weights, not all 0, such that every monomial of f has the same w-degree. Suppose the weight of one
// variable v is 1 or -1. Then x_j -> x_j * v^(-w_j*w_v) for the other variables is an automorphism of the ring of Laurent
// polynomials, and it maps f to a power of v times f(v = 1). An automorphism keeps irreducible elements irreducible,
// and the units of the ring are the monomials, so the irreducible factors of f that are not variables are those of f(v = 1),
// with the powers of v put back. That power is read off the weights: a factor of f is homogeneous too.
//
// Weights without a 1 or -1 (x^3 - y^2 has 2, 3) are brought to that by automorphisms x_i -> x_i * x_j^q, which
// is Euclid's algorithm on the weights: they are divided by their gcd first. Setting a variable of weight 2 to 1 would be
// wrong: x^2 - y becomes x^2 - 1.
//
// The weights are the vectors orthogonal to the differences of the exponents. One variable goes for each independent one.

// spGradingStep is one step of the reduction, on the exponents by position.
type spGradingStep struct {
	drop    int   // the variable set to 1, or -1
	weights []int // for drop: the weights, that of drop being 1 or -1
	i, j, q int   // otherwise: exponent j has q times exponent i added
}

// spGradingReduce returns a polynomial in fewer of the variables vars whose irreducible factors are those of f (see above), and the
// steps that lead to it. f must have integer coefficients and no variable as a factor; so has the result.
func spGradingReduce(f *spPoly, vars []int) (*spPoly, []spGradingStep) {
	keys := make([]string, 0, len(f.terms))
	for k := range f.terms {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	exps := make([][]int, len(keys))
	for t, k := range keys {
		exps[t] = spExponents(k, vars)
	}
	dropped := make([]bool, len(vars))
	var steps []spGradingStep
	for {
		weights := spGrading(exps, dropped)
		if weights == nil {
			break
		}
		// Euclid on the weights, until one of them is 1 or -1.
		for spUnitWeight(weights, exps) < 0 {
			i, j := -1, -1 // the largest and the smallest weight that is not 0
			for v, w := range weights {
				if w == 0 {
					continue
				}
				if i < 0 || absInt(w) > absInt(weights[i]) {
					i = v
				}
				if j < 0 || absInt(w) < absInt(weights[j]) {
					j = v
				}
			}
			q := weights[i] / weights[j]
			// w_i*e_i + w_j*e_j = (w_i - q*w_j)*e_i + w_j*(e_j + q*e_i)
			for _, e := range exps {
				e[j] += q * e[i]
			}
			weights[i] -= q * weights[j]
			steps = append(steps, spGradingStep{drop: -1, i: i, j: j, q: q})
		}
		v := spUnitWeight(weights, exps)
		for _, e := range exps {
			e[v] = 0
		}
		dropped[v] = true
		steps = append(steps, spGradingStep{drop: v, weights: weights})
	}
	if len(steps) == 0 {
		return f, nil
	}
	// Steps of Euclid's algorithm can make the exponents larger than they were.
	original := make([][]int, len(keys))
	for t, k := range keys {
		original[t] = spExponents(k, vars)
	}
	if spImageSize(exps) > spImageSize(original) {
		return f, nil
	}
	return spFromExponents(exps, func(t int) *big.Int { return f.terms[keys[t]] }, vars), steps
}

// spImageSize is the size of the image that spFactorize makes of a polynomial with these exponents.
func spImageSize(exps [][]int) float64 {
	size := 1.0
	for v := range exps[0] {
		low, high := exps[0][v], exps[0][v]
		for _, e := range exps {
			low, high = min(low, e[v]), max(high, e[v])
		}
		size *= float64(high-low) + 1
	}
	return size
}

// spGradingRestore puts a factor of the reduced polynomial back into the variables of the original one.
func spGradingRestore(p *spPoly, vars []int, steps []spGradingStep) *spPoly {
	if len(steps) == 0 {
		return p
	}
	keys := make([]string, 0, len(p.terms))
	exps := make([][]int, 0, len(p.terms))
	for k := range p.terms {
		keys = append(keys, k)
		exps = append(exps, spExponents(k, vars))
	}
	for s := len(steps) - 1; s >= 0; s-- {
		step := steps[s]
		for _, e := range exps {
			if step.drop < 0 {
				e[step.j] -= step.q * e[step.i]
				continue
			}
			// The degree becomes 0. The shift in spFromExponents makes the exponents positive.
			degree := 0
			for v, w := range step.weights {
				if v != step.drop {
					degree += w * e[v]
				}
			}
			e[step.drop] = -degree * step.weights[step.drop]
		}
	}
	return spFromExponents(exps, func(t int) *big.Int { return p.terms[keys[t]] }, vars)
}

// spExponents reads a monomial as the exponents of vars, which holds all its variables.
func spExponents(k string, vars []int) []int {
	out := make([]int, len(vars))
	idx, exp := spKeyPairs(k)
	for j, gi := range idx {
		out[sort.SearchInts(vars, gi)] = exp[j]
	}
	return out
}

// spFromExponents is the integer polynomial with these exponents of vars, which may be negative, times the monomial that
// makes the lowest exponent of each variable 0.
func spFromExponents(exps [][]int, coefficient func(term int) *big.Int, vars []int) *spPoly {
	low := append([]int(nil), exps[0]...)
	for _, e := range exps {
		for v := range low {
			low[v] = min(low[v], e[v])
		}
	}
	out := spZero()
	shifted := make([]int, len(vars))
	for t, e := range exps {
		for v := range shifted {
			shifted[v] = e[v] - low[v]
		}
		out.terms[spKey(vars, shifted)] = new(big.Int).Set(coefficient(t))
	}
	return out
}

// spUnitWeight is the variable of weight 1 or -1 with the widest range of exponents, or -1 when there is none.
func spUnitWeight(weights []int, exps [][]int) int {
	best, width := -1, -1
	for v, w := range weights {
		if absInt(w) != 1 {
			continue
		}
		low, high := exps[0][v], exps[0][v]
		for _, e := range exps {
			low, high = min(low, e[v]), max(high, e[v])
		}
		if high-low > width {
			best, width = v, high-low
		}
	}
	return best
}

// spGrading returns integer weights without a common factor, 0 for the dropped variables, that give all rows of exps the
// same degree, or nil when there are none (or none of a size that is safe to work with).
func spGrading(exps [][]int, dropped []bool) []int {
	n := len(dropped)
	// Row reduction of the differences: pivots[c] is the row with its leading 1 in column c.
	pivots := make([][]*big.Rat, n)
	for _, e := range exps[1:] {
		row := make([]*big.Rat, n)
		for v := range row {
			row[v] = big.NewRat(int64(e[v]-exps[0][v]), 1)
		}
		for c := 0; c < n; c++ {
			if row[c].Sign() == 0 {
				continue
			}
			if pivots[c] == nil {
				inverse := new(big.Rat).Inv(row[c])
				for v := range row {
					row[v].Mul(row[v], inverse)
				}
				pivots[c] = row
				break
			}
			factor := new(big.Rat).Set(row[c])
			for v := range row {
				row[v].Sub(row[v], new(big.Rat).Mul(factor, pivots[c][v]))
			}
		}
	}
	for free := 0; free < n; free++ {
		if pivots[free] != nil || dropped[free] {
			continue
		}
		weights := make([]*big.Rat, n)
		for v := range weights {
			weights[v] = new(big.Rat)
		}
		weights[free].SetInt64(1)
		denominators := big.NewInt(1)
		for c := n - 1; c >= 0; c-- {
			if pivots[c] == nil {
				continue
			}
			for v := c + 1; v < n; v++ {
				weights[c].Sub(weights[c], new(big.Rat).Mul(pivots[c][v], weights[v]))
			}
			d := weights[c].Denom()
			denominators.Mul(denominators, new(big.Int).Quo(d, new(big.Int).GCD(nil, nil, denominators, d)))
		}
		out := make([]int, n)
		common := new(big.Int)
		ints := make([]*big.Int, n)
		for v, w := range weights {
			ints[v] = new(big.Int).Mul(w.Num(), new(big.Int).Quo(denominators, w.Denom()))
			common.GCD(nil, nil, common, new(big.Int).Abs(ints[v]))
		}
		small := true
		for v, w := range ints {
			w.Quo(w, common)
			small = small && w.IsInt64() && absInt(int(w.Int64())) < 1<<16
			out[v] = int(w.Int64())
		}
		if small {
			return out
		}
	}
	return nil
}
