package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// Bronstein §6.2, (6.8), and §6.6. Solve Dz/z = alpha by retaining
// the nonzero homogeneous solution of Dz - alpha z = 0. The rational
// system over the algebraic base handles poles on all sheets together.
func (b *mixedAlgebraicBase) logFactor(alpha *polynomial.RationalFunc) (*polynomial.RationalFunc, bool) {
	if alpha.IsZero() {
		return polynomial.NewRationalOne(), true
	}
	for _, v := range b.family(alpha.Neg(), nil) {
		z := mxAt(v.y, 0)
		if !z.IsZero() && mixedVanishesInField(b.operator(alpha.Neg(), z), b.field) {
			return z, true
		}
	}
	return nil, false
}

// alpha = m eta + Dz/z. Determine m by the pole conditions on a
// logarithmic derivative, then require an actual z in the lower field.
// Apply Lemma 7.3.1 (p.251) at each monomial. Each lower exponential
// contributes an unknown multiple of its logarithmic derivative, as
// in (7.40), p.253. The trace calculation below extends these linear
// constraints to the algebraic base. Only substitution accepts a shift.
func (l *mixedTowerLevel) logShift(alpha *polynomial.RationalFunc) (int, *polynomial.RationalFunc, bool) {
	if r, ok := mxRFRat(l.K.cmul(alpha, l.K.cinv(l.eta))); ok {
		if r.IsInt() {
			return mixedTowerInteger(r), polynomial.NewRationalOne(), true
		}
		return 0, nil, false
	}
	cols := mxPoly{alpha, l.eta.Neg()}
	k := l.below
	for _, e := range k.field.Extensions {
		if e.Type == polynomial.ExtensionExp {
			cols = append(cols, l.K.canon(k.field.DerivOp.DerivRationalFunc(e.Operand)))
		}
	}
	var rows [][]*big.Rat
	for !k.onlyAlgebraic() {
		level := k.level()
		if level == nil {
			break
		}
		// A logarithmic derivative has only simple normal poles,
		// no pole at zero for an exponential and no positive powers.
		fr := make([]mxFrac, len(cols))
		for i, c := range cols {
			f, err := level.fraction(c)
			if err != nil {
				panic(mxFieldFailure{err})
			}
			fr[i] = f
		}
		elem := level.K.elemFromFracs(fr)
		normal, _ := level.splitSpecial(elem.den)
		radical, _ := level.K.exactDiv(normal, level.gcd(normal, mxDerivative(normal)))
		excess, _ := level.K.exactDiv(elem.den, radical)
		bad := make([]mxPoly, len(cols))
		for i, a := range elem.A {
			q, r, _ := level.K.divMod(a, elem.den)
			cols[i] = mxAt(q, 0)
			bad[i] = level.K.mod(r, excess)
			if mxDeg(q) > 0 {
				bad[i] = mxAdd(bad[i], level.shift(q[1:], mxDeg(excess)))
			}
		}
		rows = append(rows, mixedCoefficientRows(bad)...)
		k = level.below
	}
	basis := rationalNullspaceBasis(rows, len(cols))
	basis = k.logPoleKernel(cols, basis)
	accept := func(m *big.Rat) (int, *polynomial.RationalFunc, bool) {
		z, ok := l.below.logFactor(alpha.Sub(l.eta.Mul(polynomial.NewRationalConst(m))))
		if !ok {
			return 0, nil, false
		}
		return mixedTowerInteger(m), z, true
	}
	// The conditions above are necessary. They leave at most one m when the surviving vectors
	// (v0, v1, ...), v0*alpha - v1*eta + ..., project to a line in (v0, v1).
	var ratio []*big.Rat
	determined := true
	for _, v := range basis {
		switch {
		case v[0].Sign() == 0 && v[1].Sign() == 0:
		case ratio == nil:
			ratio = v
		default:
			cross := new(big.Rat).Sub(new(big.Rat).Mul(ratio[0], v[1]), new(big.Rat).Mul(ratio[1], v[0]))
			determined = determined && cross.Sign() == 0
		}
	}
	if determined {
		if ratio == nil || ratio[0].Sign() == 0 {
			return 0, nil, false
		}
		m := new(big.Rat).Quo(ratio[1], ratio[0])
		if !m.IsInt() {
			return 0, nil, false
		}
		return accept(m)
	}
	// eta itself passes the pole conditions, so they say nothing about m: eta = D(sqrt(log(x))) has a
	// half-integral pole of trace 0 at log(x) = 0, eta = sqrt(2)/x a simple one. CLAUDE.md §7 override:
	// small m are tried, each checked exactly, and a failure is a decline; reading it as "no m" refuted
	// solvable equations. The complete version needs a bound on m from the residues of alpha.
	const maxTried = 4
	for n := int64(0); n <= maxTried; n++ {
		for _, m := range []int64{n, -n} {
			if got, z, ok := accept(big.NewRat(m, 1)); ok {
				return got, z, true
			}
			if n == 0 {
				break
			}
		}
	}
	panic(mxFieldFailure{fmt.Errorf("the multiple of the exponent %v in %v is not determined by its poles", l.eta, alpha)})
}

func mixedCoefficientRows(cols []mxPoly) [][]*big.Rat {
	var rows [][]*big.Rat
	for j := 0; ; j++ {
		col := make(mxPoly, len(cols))
		more := false
		for i, r := range cols {
			if j < len(r) {
				col[i] = r[j]
				more = true
			}
		}
		if !more {
			return rows
		}
		rows = append(rows, mixedExpRows(col)...)
	}
}

func mixedScalarProduct(cols mxPoly, v []*big.Rat) *polynomial.RationalFunc {
	z := polynomial.NewRationalZero()
	for i, c := range v {
		if c.Sign() != 0 {
			z = z.Add(cols[i].Mul(polynomial.NewRationalConst(c)))
		}
	}
	return z.Simplify()
}

// Trace from the algebraic generators to the rational function field.
func (b *mixedAlgebraicBase) trace(v *polynomial.RationalFunc) *polynomial.RationalFunc {
	sum := polynomial.NewRationalZero()
	for i, e := range b.powerBasis() {
		q, ok := b.coordinates(v.Mul(e))
		if !ok {
			panic(mxFieldFailure{fmt.Errorf("missing trace coordinates")})
		}
		sum = sum.Add(mxAt(q, i))
	}
	return sum.Simplify()
}

// At a base place P, write pole orders in units of P (divide by the
// ramification index). The largest order rho of v on the sheets is
// max_{1<=j<=d} pole_P(Tr(v^j))/j. Indeed the leading coefficients
// of the sheets attaining rho cannot have all d power sums zero
// (Newton identities). If rho exceeds the allowed order, choose v
// attaining the maximum among all columns and such a j. Every allowed
// combination w has strictly smaller order, hence Tr(v^(j-1) w)
// must lose its leading pole. This gives linear equations over Q and
// strictly drops the dimension. No choice of a branch is needed.
func (b *mixedAlgebraicBase) logPoleKernel(cols mxPoly, basis [][]*big.Rat) [][]*big.Rat {
	variable := b.x
	var ext *polynomial.Extension
	for _, e := range b.field.Extensions {
		if e.Type != polynomial.ExtensionAlgebraic {
			ext = e
			variable = e.Var
		}
	}
	for len(basis) > 0 {
		var powers mxPoly
		var traces []mxFrac
		den := mxOne()
		for _, u := range basis {
			v := mixedScalarProduct(cols, u)
			w := polynomial.NewRationalOne()
			for j := 1; j <= b.degree; j++ {
				powers = append(powers, w)
				var ok bool
				w, ok = mixedReduceModuloLower(w.Mul(v), b.lower, b.field)
				if !ok {
					panic(mxFieldFailure{fmt.Errorf("cannot form trace power")})
				}
				n, d, err := mxFromRF(b.trace(w), variable)
				if err != nil {
					panic(mxFieldFailure{err})
				}
				traces = append(traces, mxFrac{n, d})
				den = mxLCM(den, d)
			}
		}
		rad, _ := mxExactDiv(den, mxGCD(den, mxDerivative(den)))
		dens := make([]mxPoly, len(traces))
		for i, f := range traces {
			dens[i] = f.den
		}
		if ext != nil && ext.Type == polynomial.ExtensionExp {
			dens = append(dens, mxMonomial(polynomial.NewRationalOne(), 1))
		}
		pieces, orders := mxRationals.refineByAll(rad, dens)
		// nil denotes infinity. At x=infinity Dlog z is O(1/x).
		pieces = append(pieces, nil)
		var constraints [][]*big.Rat
		for p, P := range pieces {
			limit := 1
			if P == nil {
				limit = 0
				if ext == nil {
					limit = -1
				}
			} else if ext != nil && ext.Type == polynomial.ExtensionExp && mxAt(P, 0).IsZero() {
				limit = 0
			}
			best, ord, j := -1, limit, 1
			for i, f := range traces {
				if mxIsZero(f.num) {
					continue
				}
				r := mxDeg(f.num) - mxDeg(f.den)
				if P != nil {
					r = orders[i][p]
				}
				e := i%b.degree + 1
				if r*j > ord*e {
					best, ord, j = i, r, e
				}
			}
			if best < 0 {
				continue
			}
			lead := make([]mxPoly, len(basis))
			products := make([]mxFrac, len(basis))
			for i, u := range basis {
				f := b.trace(powers[best].Mul(mixedScalarProduct(cols, u)))
				n, d, err := mxFromRF(f, variable)
				if err != nil {
					panic(mxFieldFailure{err})
				}
				if P == nil {
					if !mxIsZero(n) && mxDeg(n)-mxDeg(d) == ord {
						lead[i] = mxConst(mxLC(n).Div(mxLC(d)))
					}
				} else {
					products[i] = mxFrac{n, d}
				}
			}
			if P != nil {
				// A squarefree piece can contain several irreducible
				// factors. A mixed product may lose its pole at only
				// some of them. Clear the same denominator in every
				// column before reducing modulo the whole piece.
				common := mxRationals.elemFromFracs(products)
				for i, num := range common.A {
					lead[i] = mxMod(num, P)
				}
			}
			constraints = mixedCoefficientRows(lead)
			if len(constraints) == 0 {
				panic(mxFieldFailure{fmt.Errorf("missing leading trace equation")})
			}
			break
		}
		if len(constraints) == 0 {
			if ext != nil {
				// Descend the constant part of the normalized trace.
				next := make(mxPoly, len(cols))
				for i, c := range cols {
					n, d, err := mxFromRF(b.trace(c), variable)
					if err != nil {
						panic(mxFieldFailure{err})
					}
					q, _, _ := mxDivMod(n, d)
					next[i] = mxAt(q, 0)
				}
				base := &mixedAlgebraicBase{x: b.x, field: b.monomialField().GetSubField(), degree: 1}
				return base.logPoleKernel(next, basis)
			}
			return basis
		}
		var reduced [][]*big.Rat
		for _, v := range rationalNullspaceBasis(constraints, len(basis)) {
			var row hzPoly
			for i, w := range v {
				row = hzAdd(row, hzScale(basis[i], w))
			}
			out := make([]*big.Rat, len(cols))
			for i := range out {
				out[i] = hzCoef(row, i)
			}
			reduced = append(reduced, out)
		}
		basis = reduced
	}
	return nil
}
