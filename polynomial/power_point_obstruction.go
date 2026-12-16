package polynomial

import (
	"math/big"
	"sort"
)

// A proof that an element of Q(v_1, ..., v_n) is NOT an m-th power, by evaluation at rational
// points (Ferratica-ib1ic). Derived here, not transcribed from a source page.
//
// STATEMENT. Let r = N/D with N, D in Q[v_1, ..., v_n] coprime, m >= 2, and let p be a rational
// point with D(p) != 0. If r(p) is not the m-th power of a rational number, r is not an m-th
// power in Q(v_1, ..., v_n).
//
// PROOF. Suppose r = s^m with s = A/B, A and B coprime. Then N*B^m = D*A^m. B^m is coprime to
// A^m, so B^m divides D; D is coprime to N, so D divides B^m. Hence B^m = c*D for a nonzero
// rational c, and B(p)^m = c*D(p) != 0. So s is defined at p and r(p) = s(p)^m is a rational
// m-th power, a contradiction. (If N and D are not coprime the argument applies to the reduced
// fraction, whose denominator divides D and so is nonzero at p as well, and whose value at p
// is the same.)
//
// The test is one-sided. A point where r(p) IS an m-th power, or where D(p) = 0, or where
// r(p) = 0, says nothing, and the caller then runs its exact test. So this can only turn "not
// a power, after a long exact computation" into "not a power" sooner; it never changes an
// answer.
//
// WHY IT IS NEEDED. tryPerfectNthRootInField decides the question by a squarefree
// factorization in one variable over the field of the others. For the discriminant of a
// quadratic factor with seven parameters (308 terms) that did not finish in ten minutes, in
// factorQuadraticOverQ and again in the log-part formatter, while four evaluations take
// microseconds. Almost every radicand met there is not a power.

// powerPointObstructionTrials is the number of points tried. Each trial that does not refute
// costs one evaluation; more trials only matter for a true power, which no trial can refute.
const powerPointObstructionTrials = 4

// powerPointObstructionValues are the coordinates the points are drawn from. They are small
// (evaluation stays cheap), nonzero and distinct from +-1, so that a factor such as v or v-1
// does not vanish at every point.
var powerPointObstructionValues = []int64{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}

// rationalFuncProvedNonPowerAtPoint reports whether evaluation at a rational point proves that
// r is not a degree-th power in Q(variables of r). false means "no proof found", never "is a
// power".
func rationalFuncProvedNonPowerAtPoint(r *RationalFunc, degree int) bool {
	if r == nil || r.Num == nil || r.Den == nil || degree < 2 {
		return false
	}
	vars := collectAllVariablesPolyMV(r.Num)
	for v := range collectAllVariablesPolyMV(r.Den) {
		vars[v] = true
	}
	names := make([]string, 0, len(vars))
	for v := range vars {
		names = append(names, v)
	}
	sort.Strings(names)

	for trial := 0; trial < powerPointObstructionTrials; trial++ {
		point := make(map[string]*big.Rat, len(names))
		for i, name := range names {
			// A different coordinate pattern per trial: the stride is coprime to the table size.
			idx := (i*(2*trial+1) + 5*trial) % len(powerPointObstructionValues)
			point[name] = big.NewRat(powerPointObstructionValues[idx], 1)
		}
		den, ok := evalPolyMVAtRatPoint(r.Den, point)
		if !ok || den.Sign() == 0 {
			continue
		}
		num, ok := evalPolyMVAtRatPoint(r.Num, point)
		if !ok || num.Sign() == 0 {
			continue
		}
		if _, isPower := ratNthRootIfPerfectPower(new(big.Rat).Quo(num, den), degree); !isPower {
			return true
		}
	}
	return false
}

// evalPolyMVAtRatPoint evaluates p at the point. ok = false when p mentions a variable the point
// does not bind or has a negative exponent.
func evalPolyMVAtRatPoint(p *PolyMV, point map[string]*big.Rat) (*big.Rat, bool) {
	if p == nil || p.IsZero() {
		return new(big.Rat), true
	}
	out := new(big.Rat)
	if p.Const != nil {
		out.Set(p.Const)
	}
	if p.Var == "" {
		return out, true
	}
	x, bound := point[p.Var]
	if !bound || x == nil {
		return nil, false
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp < 0 {
			return nil, false
		}
		cv, ok := evalPolyMVAtRatPoint(t.Coeff, point)
		if !ok {
			return nil, false
		}
		out.Add(out, cv.Mul(cv, ratPowNonNegativeQRQ(x, t.Exp)))
	}
	return out, true
}
