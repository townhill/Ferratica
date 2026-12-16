package polynomial

import (
	"errors"
	"fmt"
)

// ParamPolyRDELimitationError reports a branch of Bronstein Ch.7 that the parametric polynomial
// RDE pipeline did not decide: the solution space it found may miss solutions, so it is not
// returned as a complete answer. It wraps ErrRischDEUndecided (errors.Is) and is never a proof that
// no solution exists.
type ParamPolyRDELimitationError struct {
	FieldVar string
	Delta    int
	Kind     string
	Details  string
}

func (e *ParamPolyRDELimitationError) Error() string {
	if e == nil {
		return "parametric polynomial RDE limitation"
	}
	msg := fmt.Sprintf("ParamPolyRischDE: unsupported %s for %s with δ=%d", e.Kind, e.FieldVar, e.Delta)
	if e.Details != "" {
		msg += ": " + e.Details
	}
	return msg
}

// Unwrap makes a limitation an ErrRischDEUndecided for errors.Is.
func (e *ParamPolyRDELimitationError) Unwrap() error { return ErrRischDEUndecided }

// IsParamPolyRDELimitation reports whether err is an explicit Ch.7 limitation
// certificate emitted by the parametric polynomial RDE pipeline.
func IsParamPolyRDELimitation(err error) bool {
	var target *ParamPolyRDELimitationError
	return errors.As(err, &target)
}

// ParamRdeBoundDegreeProper bounds deg(q) for the solutions q ∈ k[t] of a·Dq + b·q = Σ c_i·q_i
// (Bronstein §7.1, pp.227-230: ParamRdeBoundDegreeBase/Prim/Exp/NonLinear).
//
// The cancellation tests are the decided Chapter 6 ones (rdeDriver.degreeBound). In particular
// ParamRdeBoundDegreePrim (p.228) asks whether alpha = -lc(b)/lc(a) = s·Dt + Dz for z ∈ k (a
// limited integration problem); before Ferratica-vut4j this function asked
// alpha = m·eta + Du/u instead, and with t = log x, a = t, b = -(3/x + 1) it returned 2 for an
// equation solved by q = t³ + x t² (alpha = 3/x + 1 = 3·Dt + D(x)). A test that is not decided is
// an error wrapping ErrRischDEUndecided; it used to be replaced by a guessed bound.
func ParamRdeBoundDegreeProper(a, b *PolyOverField, qList []*PolyOverField, D *DiffOperator, fieldVar string) (int, error) {
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)
	if a.IsZero() {
		return -1, fmt.Errorf("ParamRdeBoundDegreeProper: a must be nonzero")
	}
	dc := -1
	for _, q := range qList {
		q = normalizePolyOverFieldInput(q)
		if !q.IsZero() && q.Degree() > dc {
			dc = q.Degree()
		}
	}
	if D == nil {
		// Base case: D = d/dt over a field of constants.
		return paramRdeBoundDegreeBaseProper(a, b, dc)
	}
	d, _, err := newParamRDEDriver(D, nil, fieldVar, 0)
	if err != nil {
		return -1, err
	}
	cSyn := NewPolyOverFieldZero()
	if dc >= 0 {
		cSyn = NewPolyOverFieldMonomial(fieldVar, rationalOne, dc)
	}
	n, err := d.degreeBound(a, b, cSyn)
	if err != nil {
		return -1, err
	}
	if !d.decided() {
		return -1, rdeUndecidedError("ParamRdeBoundDegreeProper: %s", d.reason())
	}
	return n, nil
}

// paramRdeBoundDegreeBaseProper implements Bronstein §7.1 ParamRdeBoundDegreeBase (p.228).
//
// Given a, b, q_1, ..., q_m ∈ k[t] with a ≠ 0 and k a field of constants, returns n such that
// deg(q) ≤ n for any solution of a·dq/dt + b·q = Σ c_i·q_i. dc < 0 means every q_i is zero.
func paramRdeBoundDegreeBaseProper(a, b *PolyOverField, dc int) (int, error) {
	da := a.Degree()
	db := b.Degree()

	// n = max(0, d_c - max(d_b, d_a - 1))
	maxBD := db
	if da-1 > maxBD {
		maxBD = da - 1
	}
	n := dc - maxBD
	if n < 0 {
		n = 0
	}

	// If d_b = d_a - 1, possible cancellation: s = -lc(b)/lc(a)
	if !b.IsZero() && db == da-1 {
		lcA := a.LeadingCoeff()
		lcB := b.LeadingCoeff()
		if !lcA.IsZero() && !lcB.IsZero() {
			s := lcB.Neg().Div(lcA).Simplify()
			if sInt, ok := tryNonNegativeInteger(s); ok {
				n = max(0, max(sInt, dc-db))
			}
		}
	}

	return n, nil
}

// ParamPolyRischDE solves the parametric polynomial Risch DE of Bronstein Ch.7 (pp.233-245).
//
// Given D on k[t], b ∈ k[t], q_1, ..., q_m ∈ k[t], and a degree bound n, it returns (H, A) such
// that the solutions q ∈ k[t], deg(q) ≤ n, c_i ∈ Const(k) of Dq + b·q = Σ c_i·q_i are exactly
// q = Σ d_j·H_j with A·(c_1, ..., c_m, d_1, ..., d_r)^T = 0 (A over Const(k)).
//
// The dispatch is the book's (param_rde_ch7.go polyRDE): NoCancel1 for b ≠ 0 and (D = d/dt or
// deg b > max(0, δ-1)); NoCancel2 for deg b < δ-1 and (D = d/dt or δ ≥ 2), including b = 0 with
// D = d/dt (the review's finding C1: it used to be sent to NoCancel1, which refused b = 0); the
// δ ≥ 2, deg b = δ-1 case with its cancellation degree; and the Liouvillian cancellation case
// (7.22)/(7.23) by recursive PARAMETRIC solves in k followed by ConstantSystem.
//
// The result is always COMPLETE. When a step is not decided (a cancellation test, a sub-problem in
// k, the nonlinear cancellation case of p.242, the hypertangent cancellation case over a
// non-constant k) the error is a ParamPolyRDELimitationError wrapping ErrRischDEUndecided, never a
// smaller space presented as complete.
func ParamPolyRischDE(b *PolyOverField, qList []*PolyOverField, D *DiffOperator, fieldVar string, n int, field *DifferentialField) (*ParamPolyRischDEResult, error) {
	b = normalizePolyOverFieldInput(b)
	qs := normalizeParamPolyRDEList(qList)
	d, err := paramPolyEntry(D, field, fieldVar, append([]*PolyOverField{b}, qs...)...)
	if err != nil {
		return nil, &ParamPolyRDELimitationError{FieldVar: fieldVar, Kind: "coefficient field", Details: err.Error()}
	}
	b = d.reduce(b)
	for i := range qs {
		qs[i] = d.reduce(qs[i])
	}
	sols, err := d.polyRDE(b, qs, n)
	return d.paramPolyResult(b, qs, sols, err)
}

// ParamPolyRischDECancelLiouvillian is the Liouvillian cancellation case of Bronstein Ch.7
// (pp.241-242): δ(t) ≤ 1, b ∈ k and D ≠ d/dt. At each degree the coefficient solves the
// PARAMETRIC Risch equation (7.22) (primitive t) or (7.23) (hyperexponential t) in k, whose
// constants include those introduced at the higher degrees; the constraints are reduced to
// constant coefficients (ConstantSystem, p.225). Before Ferratica-vut4j this function kept
// only one homogeneous solution per degree, never ran ConstantSystem, and appended arbitrary
// c_i = d_i rows.
func ParamPolyRischDECancelLiouvillian(b *PolyOverField, qList []*PolyOverField, D *DiffOperator, fieldVar string, n int, field *DifferentialField) (*ParamPolyRischDEResult, error) {
	b = normalizePolyOverFieldInput(b)
	qs := normalizeParamPolyRDEList(qList)
	d, err := paramPolyEntry(D, field, fieldVar, append([]*PolyOverField{b}, qs...)...)
	if err != nil {
		return nil, &ParamPolyRDELimitationError{FieldVar: fieldVar, Kind: "coefficient field", Details: err.Error()}
	}
	if d.delta() > 1 || b.Degree() > 0 || d.isDdt() {
		return nil, fmt.Errorf("ParamPolyRischDECancelLiouvillian: needs delta <= 1, b in k and D != d/dt")
	}
	b = d.reduce(b)
	for i := range qs {
		qs[i] = d.reduce(qs[i])
	}
	var sols []paramPolySol
	if n < 0 {
		sols, err = d.polyZeroOnly(qs)
	} else {
		sols, err = d.cancelLiouvillian(b, qs, n)
	}
	return d.paramPolyResult(b, qs, sols, err)
}

// ParamPolyRischDEToParticular extracts one solution from a ParamPolyRischDE result whose first
// constant c_1 is the FORCING coefficient of the right-hand side g (the convention of
// RischDEParametric: a fixed term g is folded in as q_1 with c_1 = 1).
//
// When g is zero, y = 0 with every constant 0 is returned. Otherwise the kernel of A over the
// constants is computed exactly, and an element with c_1 = 1 is returned, all of its constants in
// Const(k); hasSolution is false exactly when c_1 = 0 on the whole kernel. The result is only as
// complete as the given (H, A).
//
// Before Ferratica-vut4j this function solved A·x = 0 over k rather than Const(k), pinned
// c_2 = 1 when c_1 = 1 was infeasible while its caller assumed c_1 = 1, and returned y = 0, c = 0
// for an empty basis without looking at A.
func ParamPolyRischDEToParticular(result *ParamPolyRischDEResult, g *PolyOverField, m int, D *DiffOperator, field *DifferentialField) (*PolyOverField, []*RationalFunc, bool, error) {
	if result == nil || !result.HasSolution {
		return nil, nil, false, nil
	}
	if g == nil || normalizePolyOverFieldInput(g).IsZero() {
		return NewPolyOverFieldZero(), zeroVector(m), true, nil
	}
	if m <= 0 {
		return nil, nil, false, fmt.Errorf("ParamPolyRischDEToParticular: no forcing column")
	}
	r := len(result.H)
	zero := func(x *RationalFunc) rdeDecision {
		switch CertifyZeroInField(x, field).Status {
		case ZeroInFieldZero:
			return rdeSolved
		case ZeroInFieldNonZero:
			return rdeDecidedNoSolution
		}
		return rdeUndecided
	}
	norm := func(x *RationalFunc) *RationalFunc {
		if x == nil {
			return rationalZero
		}
		x = x.Simplify()
		if field != nil && field.HasAlgebraicConstants() && !x.IsZero() {
			if red, err := ReduceRationalFuncModuloField(x, field); err == nil && red != nil {
				x = red.Simplify()
			}
		}
		return x
	}
	var rows [][]*RationalFunc
	if result.A != nil {
		if result.A.Rows > 0 && result.A.Cols != m+r {
			return nil, nil, false, fmt.Errorf("ParamPolyRischDEToParticular: A has %d columns, want %d", result.A.Cols, m+r)
		}
		for i := 0; i < result.A.Rows; i++ {
			row := make([]*RationalFunc, m+r)
			for j := 0; j < m+r; j++ {
				row[j] = result.A.Get(i, j)
				if D != nil && zero(row[j]) != rdeSolved && zero(norm(D.DerivRationalFunc(row[j]))) != rdeSolved {
					return nil, nil, false, rdeUndecidedError("ParamPolyRischDEToParticular: A has the non-constant entry %v", row[j])
				}
			}
			rows = append(rows, row)
		}
	}
	K, _, err := constKernel(rows, m+r, zero, norm)
	if err != nil {
		return nil, nil, false, err
	}
	sols := make([]paramPolySol, len(K))
	for l, v := range K {
		y := NewPolyOverFieldZero()
		for j := 0; j < r; j++ {
			if v[m+j].IsZero() {
				continue
			}
			y = y.Add(result.H[j].Mul(NewPolyOverFieldConst(v[m+j])))
		}
		sols[l] = paramPolySol{c: v[:m], y: normalizePolyOverFieldInput(y)}
	}
	return pinForcingCoefficient(sols, m, zero, norm, normalizePolyOverFieldInput)
}
