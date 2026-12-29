package polynomial

import "fmt"

// The parametric Risch equation over a radical generator (Ferratica-uj1wd).
//
// Chapter 7 (Bronstein, pp.217-245) solves Dv + f*v = sum c_i*g_i for v in k(t), t a monomial over k. When
// the top generator is a radical y, y^r = P over the field k0 below, with 1, y, ..., y^(r-1) a k0-basis of
// k0(y) and f in k0, the equation splits exactly like the one of Chapter 6 (rde_radical_coefficient.go, step
// B): with eta = Dy/y in k0 and g_i = sum_j g_ij*y^j,
//
//	Dv_j + (f + j*eta)*v_j = sum_i c_i*g_ij   in k0, for j = 0, ..., r-1,
//
// with the SAME constants c_i. The solution spaces are intersected one component at a time: when
// (c^(l), v^(l)) spans the solutions of the components done so far, component j is solved with the right-hand
// sides sum_i c^(l)_i*g_ij, and each solution (d, v_j) gives (sum_l d_l*c^(l), sum_l d_l*v^(l) + v_j*y^j).
// A solution with d = 0 is one of the homogeneous equation and needs nothing from later components.

// paramSolveOverRadical returns a spanning set of the solutions over k0(y), and whether it is complete.
// handled = false means that y is not a certified radical or the split does not apply.
func paramSolveOverRadical(f *RationalFunc, gs []*RationalFunc, D *DiffOperator, field *DifferentialField, y string, depth int) (sols []paramSol, complete bool, reason string, handled bool) {
	rad, ok := rdeRadicalGenerator(D, field, y, depth)
	if !ok {
		return nil, false, "", false
	}
	if f == nil {
		f = rationalZero
	}
	m := len(gs)
	components := make([][]*RationalFunc, m) // components[i][j] = g_ij
	for name := range rad.removed {
		if rationalFuncDependsOnVar(f, name) {
			return nil, false, "", false
		}
	}
	for i, g := range gs {
		if g == nil {
			g = rationalZero
		}
		for name := range rad.removed {
			if name != y && rationalFuncDependsOnVar(g, name) {
				return nil, false, "", false
			}
		}
		if components[i], ok = rdeRadicalComponents(g, rad, field); !ok {
			return nil, false, "", false
		}
	}
	span := make([]paramSol, m)
	for i := range span {
		c := zeroVector(m)
		c[i] = rationalOne
		span[i] = paramSol{c: c, y: rationalZero}
	}
	var homogeneous []paramSol
	complete = true
	yPower := rationalOne
	for j := 0; j < rad.r; j++ {
		rhs := make([]*RationalFunc, len(span))
		for l, s := range span {
			rhs[l] = rationalZero
			for i, c := range s.c {
				rhs[l] = rhs[l].Add(c.Mul(components[i][j]))
			}
			rhs[l] = rad.sub.norm(rhs[l])
		}
		fj := f.Add(NewRationalFuncFromInt(j).Mul(rad.eta)).Simplify()
		found, all, why, err := rad.sub.paramSolve(fj, rhs)
		if err != nil {
			return nil, false, err.Error(), true
		}
		if !all && complete {
			complete, reason = false, fmt.Sprintf("coefficient of %s^%d: %s", y, j, why)
		}
		var next []paramSol
		for _, s := range found {
			joined := paramSol{c: zeroVector(m), y: s.y.Mul(yPower)}
			mixed := false
			for l, d := range s.c {
				if d == nil || d.IsZero() {
					continue
				}
				mixed = true
				joined.y = joined.y.Add(d.Mul(span[l].y))
				for i, c := range span[l].c {
					joined.c[i] = rad.sub.norm(joined.c[i].Add(d.Mul(c)))
				}
			}
			joined.y = joined.y.Simplify()
			if mixed {
				next = append(next, joined)
			} else if !joined.y.IsZero() {
				homogeneous = append(homogeneous, joined)
			}
		}
		span = next
		yPower = yPower.Mul(NewRationalFunc(NewPolyVar(y), polyOne))
	}
	whole := &rdeCoeffField{D: D, field: field, rootD: D, rootField: field, top: y, depth: depth}
	for _, s := range append(span, homogeneous...) {
		residual := D.DerivRationalFunc(s.y).Add(f.Mul(s.y))
		for i, c := range s.c {
			if g := gs[i]; g != nil {
				residual = residual.Sub(c.Mul(g))
			}
		}
		if whole.zeroStatus(residual) != rdeSolved && !IsZeroInField(residual, field) {
			complete, reason = false, fmt.Sprintf("basis element (%v, %v) does not verify", s.c, s.y)
			continue
		}
		sols = append(sols, s)
	}
	return sols, complete, reason, true
}
