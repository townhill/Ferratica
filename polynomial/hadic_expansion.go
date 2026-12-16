package polynomial

import "fmt"

// GeneralizedTaylorHAdicExpansion computes the h-adic expansion
//
//	f = g_0 + g_1*h + ... + g_m*h^m
//
// with deg(g_i) < deg(h) for every i.
//
// Source: Modern Computer Algebra, Algorithm 9.14 (generalized Taylor / h-adic expansion).
func GeneralizedTaylorHAdicExpansion(f, h *PolyOverField) ([]*PolyOverField, error) {
	f = normalizePolyOverFieldInput(f)
	h = normalizePolyOverFieldInput(h)
	if f == nil {
		return nil, fmt.Errorf("h-adic expansion: f must not be nil")
	}
	if h == nil || h.IsZero() {
		return nil, fmt.Errorf("h-adic expansion: h must be non-zero")
	}
	degH := h.Degree()
	if degH <= 0 {
		return nil, fmt.Errorf("h-adic expansion: h must have positive degree")
	}
	if f.IsZero() {
		return []*PolyOverField{NewPolyOverFieldZero()}, nil
	}

	maxIters := f.Degree()/degH + 2
	if maxIters < 2 {
		maxIters = 2
	}
	coeffs := make([]*PolyOverField, 0, maxIters)
	cur := f
	for i := 0; !cur.IsZero(); i++ {
		if i > maxIters {
			return nil, fmt.Errorf("h-adic expansion: exceeded expected iteration bound")
		}
		q, rem, err := PolyDivide(cur, h)
		if err != nil {
			return nil, err
		}
		rem = normalizePolyOverFieldInput(rem)
		if !rem.IsZero() && rem.Degree() >= degH {
			return nil, fmt.Errorf("h-adic expansion: remainder degree %d is not < deg(h)=%d", rem.Degree(), degH)
		}
		coeffs = append(coeffs, rem)
		cur = normalizePolyOverFieldInput(q)
	}

	for len(coeffs) > 1 && coeffs[len(coeffs)-1].IsZero() {
		coeffs = coeffs[:len(coeffs)-1]
	}
	return coeffs, nil
}
