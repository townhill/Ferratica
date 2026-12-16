package polynomial

import (
	"fmt"
	"os"
	"strings"
)

const (
	fastExtGCDThreshold = 64
	maxFastExtGCDDepth  = 128
)

// HalfGCDKernelResult stores the partial Euclidean state after a degree drop.
type HalfGCDKernelResult struct {
	R0, R1    *PolyOverField
	S0, T0    *PolyOverField
	S1, T1    *PolyOverField
	Quotients []*PolyOverField
}

func useFastExtendedGCDBackend(a, b *PolyOverField) bool {
	mode := strings.TrimSpace(strings.ToLower(os.Getenv("BRONSTEIN_EXTGCD_BACKEND")))
	switch mode {
	case "classic", "euclid", "euclidean":
		return false
	case "fast", "halfgcd":
		return true
	case "", "auto":
		// Heuristic only for larger constant-coefficient univariate inputs.
	default:
		// Unknown values default to auto.
	}

	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)
	if a == nil || b == nil || a.IsZero() || b.IsZero() {
		return false
	}
	if a.Degree() < fastExtGCDThreshold || b.Degree() < fastExtGCDThreshold {
		return false
	}
	if _, _, err := toIntPoly(a); err != nil {
		return false
	}
	if _, _, err := toIntPoly(b); err != nil {
		return false
	}
	return true
}

// PolyHalfGCDKernel computes a partial Euclidean state that drops the degree by at least drop.
// The returned rows satisfy:
//
//	r0 = s0*a + t0*b
//	r1 = s1*a + t1*b
func PolyHalfGCDKernel(a, b *PolyOverField, drop int) (*HalfGCDKernelResult, error) {
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)
	if _, err := resolveFieldVarErr(b, a); err != nil {
		return nil, err
	}
	if drop <= 0 {
		drop = 1
	}

	r0 := a
	r1 := b
	s0 := NewPolyOverFieldConst(rationalOne)
	t0 := NewPolyOverFieldZero()
	s1 := NewPolyOverFieldZero()
	t1 := NewPolyOverFieldConst(rationalOne)
	quotients := make([]*PolyOverField, 0, 8)

	if r1.IsZero() {
		return &HalfGCDKernelResult{
			R0: r0, R1: r1,
			S0: s0, T0: t0,
			S1: s1, T1: t1,
			Quotients: quotients,
		}, nil
	}

	startDeg := r0.Degree()
	for !r1.IsZero() && startDeg-r1.Degree() < drop {
		q, rem, err := PolyDivide(r0, r1)
		if err != nil {
			return nil, fmt.Errorf("PolyHalfGCDKernel: division failed: %w", err)
		}

		quotients = append(quotients, q)
		r0, r1 = r1, rem

		ns := s0.Sub(q.Mul(s1))
		nt := t0.Sub(q.Mul(t1))
		s0, s1 = s1, ns
		t0, t1 = t1, nt
	}

	return &HalfGCDKernelResult{
		R0: r0, R1: r1,
		S0: s0, T0: t0,
		S1: s1, T1: t1,
		Quotients: quotients,
	}, nil
}

// PolyExtendedGCDFast computes s,t,g with s*a + t*b = g using a recursive
// half-GCD reduction, with classical fallback for small/base cases.
func PolyExtendedGCDFast(a, b *PolyOverField) (*PolyOverField, *PolyOverField, *PolyOverField, error) {
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)
	if _, err := resolveFieldVarErr(b, a); err != nil {
		return nil, nil, nil, err
	}
	return polyExtendedGCDFastRec(a, b, 0)
}

func polyExtendedGCDFastRec(a, b *PolyOverField, depth int) (*PolyOverField, *PolyOverField, *PolyOverField, error) {
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)

	if b.IsZero() {
		return NewPolyOverFieldConst(rationalOne), NewPolyOverFieldZero(), a, nil
	}
	if depth >= maxFastExtGCDDepth || a.Degree() < fastExtGCDThreshold || b.Degree() < fastExtGCDThreshold {
		return polyExtendedGCDClassical(a, b)
	}

	drop := max(1, a.Degree()/2)
	state, err := PolyHalfGCDKernel(a, b, drop)
	if err != nil {
		return nil, nil, nil, err
	}

	if state.R1.IsZero() {
		return state.S0, state.T0, state.R0, nil
	}

	sr, tr, g, err := polyExtendedGCDFastRec(state.R0, state.R1, depth+1)
	if err != nil {
		return nil, nil, nil, err
	}

	// Combine Bézout rows: [sr tr] * [ [s0 t0], [s1 t1] ].
	s := sr.Mul(state.S0).Add(tr.Mul(state.S1))
	t := sr.Mul(state.T0).Add(tr.Mul(state.T1))
	return s, t, g, nil
}

// PolyHalfExtendedGCDFast returns (s,g) with s*a ≡ g (mod b), derived from fast xgcd.
func PolyHalfExtendedGCDFast(a, b *PolyOverField) (*PolyOverField, *PolyOverField, error) {
	s, _, g, err := PolyExtendedGCDFast(a, b)
	if err != nil {
		return nil, nil, err
	}
	return s, g, nil
}
