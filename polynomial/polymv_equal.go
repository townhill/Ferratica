package polynomial

// polyMVEqual checks if two PolyMV polynomials are equal.
func polyMVEqual(p, q *PolyMV) bool {
	if p == nil && q == nil {
		return true
	}
	if p == nil || q == nil {
		return false
	}

	// Check variable
	if p.Var != q.Var {
		return false
	}

	// Check constant term
	if p.Const == nil && q.Const != nil {
		return q.Const.Sign() == 0
	}
	if p.Const != nil && q.Const == nil {
		return p.Const.Sign() == 0
	}
	if p.Const != nil && q.Const != nil {
		if p.Const.Cmp(q.Const) != 0 {
			return false
		}
	}

	// Check terms
	pt, qt := p.Head, q.Head
	for pt != nil && qt != nil {
		if pt.Exp != qt.Exp {
			return false
		}
		if !polyMVEqual(pt.Coeff, qt.Coeff) {
			return false
		}
		pt, qt = pt.Next, qt.Next
	}

	return pt == nil && qt == nil
}
