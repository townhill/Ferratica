package algebraic

import (
	"math/big"

	"ferratica/polynomial"
)

// System (S), Bronstein 1990 pp.164-170. Store the principal parts
// together modulo b^n-a0, using the CRT projectors of mrFibre. Each
// generator carries a SINGLE multiplier of G, shared by all places.
// Thus a compatibility condition in a later row also restricts all the
// previously solved rows, including those on other orbits.
type mrPrincipal struct {
	parts  mrSeries
	lambda *big.Rat
}

func mrPrincipalCombination(gens []mrPrincipal, c []*big.Rat) mrPrincipal {
	out := mrPrincipal{mrSeries{}, new(big.Rat)}
	for i, v := range c {
		if v.Sign() == 0 {
			continue
		}
		out.lambda.Add(out.lambda, new(big.Rat).Mul(v, gens[i].lambda))
		for w, a := range gens[i].parts {
			out.parts[w] = mxAdd(out.parts[w], mxScale(a, polynomial.NewRationalConst(v)))
		}
	}
	return out
}

// Return the RHS after removing all contributions from larger weights.
// For phi>0 use the equation at t=w+phi to determine X_w algebraically
// (divide by F_phi, correcting a_alpha on p.167). Otherwise the unknown
// derivative and F_0 X_w stay on the left. In the logarithmic case
// Dθ^(v/n) lowers the weight by n, with coefficient (v/n)θ'.
func (f *mrFibre) principalRHS(gen mrPrincipal, F, G mrSeries, w, phi int) mxPoly {
	cv := f.cv
	t := w + phi
	rhs := mxScale(G[t], polynomial.NewRationalConst(gen.lambda))
	for v, x := range gen.parts {
		if v > w {
			rhs = mxSub(rhs, mxMul(F[t-v], x))
		}
	}
	if phi > 0 {
		x := gen.parts[t]
		deriv := make(mxPoly, len(x))
		for i, a := range x {
			d := f.dlogB.Mul(mxRatConst(int64(i)))
			if cv.isExp {
				d = d.Add(cv.etaPrime.Mul(polynomial.NewRationalConst(big.NewRat(int64(t), int64(cv.n)))))
			}
			deriv[i] = cv.baseField.DerivOp.DerivRationalFunc(a).Add(a.Mul(d))
		}
		rhs = mxSub(rhs, deriv)
	}
	if !cv.isExp {
		sigma := cv.etaPrime.Mul(polynomial.NewRationalConst(big.NewRat(int64(t+cv.n), int64(cv.n))))
		rhs = mxSub(rhs, mxScale(gen.parts[t+cv.n], sigma))
	}
	return rhs
}

func (f *mrFibre) solvePrincipalRow(gens []mrPrincipal, place mrPlace, F, G mrSeries, w int) ([]mrPrincipal, bool) {
	phi := F.highest(place, 0)
	rhs := make([]mxPoly, len(gens))
	for k, gen := range gens {
		rhs[k] = mxMod(f.principalRHS(gen, F, G, w, phi), place.mod)
	}
	lift := func(v mxPoly) mxPoly {
		return mxMod(mxMul(v, place.idempotent), f.modulus)
	}
	if phi > 0 {
		inv, ok := mxInvMod(F[phi], place.mod)
		if !ok {
			return nil, false
		}
		for k, gen := range gens {
			gen.parts[w] = mxAdd(gen.parts[w], lift(mxMul(inv, rhs[k])))
		}
		return gens, true
	}
	a := F[0]
	if f.cv.isExp {
		shift := f.cv.etaPrime.Mul(polynomial.NewRationalConst(big.NewRat(int64(w), int64(f.cv.n))))
		a = mxAdd(a, mxConst(shift))
	}
	sols, ok := f.equation(place, w, a, rhs)
	if !ok {
		return nil, false
	}
	next := make([]mrPrincipal, 0, len(sols))
	for _, sol := range sols {
		gen := mrPrincipalCombination(gens, sol.c)
		gen.parts[w] = mxAdd(gen.parts[w], lift(sol.y))
		next = append(next, gen)
	}
	return next, true
}

// Invert (S) in the power basis. For Z=sum_i q_i y^i, the b^i
// coordinate of the simultaneous expansion is exactly
//
//	q_i(θ) θ^(di/n) U(1/θ)^(i/n).
//
// Multiplying by U^(-i/n) is triangular with diagonal 1. For j<0
// the coefficient of θ^j in q_i must vanish. Impose these constraints
// as soon as the corresponding weight is known. All j>=0 are then
// recovered uniquely. The independent check in combine still imposes
// every row of (R_2), including the regular tails omitted here.
func mrRecoverCoordinate(parts mrSeries, inverse mxPoly, i, w, n int) *polynomial.RationalFunc {
	x := polynomial.NewRationalZero()
	for j, c := range inverse {
		x = x.Add(c.Mul(mxAt(parts[w+n*j], i)))
	}
	return x.Simplify()
}

func (f *mrFibre) principalParts(F, G mrElem, A int) ([]mrGenerator, string) {
	fs, okF := f.expand(F, -A)
	gs, okG := f.expand(G, 0)
	if !okF || !okG {
		return nil, "could not expand (R_2) at infinity"
	}
	n := f.cv.n
	inverse := make([]mxPoly, n)
	for i := range inverse {
		inverse[i] = seriesRationalPower(f.unit, big.NewRat(-int64(i), int64(n)), A/n)
	}
	gens := []mrPrincipal{{mrSeries{}, big.NewRat(1, 1)}}
	step := n / f.r
	for w := A - A%step; w >= 0; w -= step {
		for _, place := range f.places {
			var ok bool
			gens, ok = f.solvePrincipalRow(gens, place, fs, gs, w)
			if !ok {
				return nil, "the residue-field equation in system (S) was not decided"
			}
		}
		s, ok := f.twist(w)
		if !ok {
			return nil, "unknown ramification class in system (S)"
		}
		var constraints []mxPoly
		for i := s; i < n; i += f.r {
			if w >= f.d*i {
				continue
			}
			row := make(mxPoly, len(gens))
			for k, gen := range gens {
				row[k] = mrRecoverCoordinate(gen.parts, inverse[i], i, w, n)
			}
			constraints = append(constraints, row)
		}
		if len(constraints) > 0 {
			kernel, ok := mrConstantKernel(constraints, len(gens), f.cv.x)
			if !ok {
				return nil, "could not impose the polynomial conditions of system (S)"
			}
			next := make([]mrPrincipal, 0, len(kernel))
			for _, v := range kernel {
				next = append(next, mrPrincipalCombination(gens, v))
			}
			gens = next
		}
		if len(gens) > mixedRischMaxGenerators {
			return nil, "the family in system (S) exceeds the free-constant budget"
		}
	}
	out := make([]mrGenerator, len(gens))
	for k, gen := range gens {
		X := map[mrTerm]*polynomial.RationalFunc{}
		for i := 0; i < n; i++ {
			for j := 0; n*j+f.d*i <= A; j++ {
				X[mrTerm{i, j}] = mrRecoverCoordinate(gen.parts, inverse[i], i, n*j+f.d*i, n)
			}
		}
		out[k] = mrGenerator{X: X, lambda: gen.lambda}
	}
	return out, ""
}
