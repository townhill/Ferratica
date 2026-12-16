package polynomial

import "fmt"

// ParamPolyRischDEResult is the source-level output of Bronstein Ch.7's parametric polynomial
// RDE algorithms (p.217-218). The solution space is represented as
//
//	q = sum_j d_j H[j]
//
// subject to A*(c_1,...,c_m,d_1,...,d_r)^T = 0 with A over Const(k). The computations of
// param_rde_ch7.go return a spanning set {(c^(j), H[j])} of the solution space, which is written
// in this shape with A = [I_m | -C] (rows c_i - sum_j c_i^(j) d_j = 0).
type ParamPolyRischDEResult struct {
	H           []*PolyOverField
	A           *RFMatrix
	HasSolution bool
}

// ParamPolyRischDENoCancel1 is Bronstein's ParamPolyRischDENoCancel1 (p.234) for
//
//	Dq + b*q = sum_i c_i*q_i,  deg(q) <= n,
//
// in the no-cancellation case b != 0 and (D = d/dt or deg(b) > max(0, delta(t)-1)). The remaining
// constraints are reduced to constant coefficients by ConstantSystem (p.225), so every returned
// parameter is a constant. A step that is not decided is a ParamPolyRDELimitationError.
func ParamPolyRischDENoCancel1(b *PolyOverField, qList []*PolyOverField, D *DiffOperator, fieldVar string, n int, field *DifferentialField) (*ParamPolyRischDEResult, error) {
	b = normalizePolyOverFieldInput(b)
	if b.IsZero() {
		return nil, fmt.Errorf("ParamPolyRischDENoCancel1: b must be nonzero")
	}
	qs := normalizeParamPolyRDEList(qList)
	d, err := paramPolyEntry(D, field, fieldVar, append([]*PolyOverField{b}, qs...)...)
	if err != nil {
		return nil, err
	}
	b = d.reduce(b)
	for i := range qs {
		qs[i] = d.reduce(qs[i])
	}
	var sols []paramPolySol
	if n < 0 {
		sols, err = d.polyZeroOnly(qs)
	} else {
		sols, err = d.noCancel1(b, qs, n)
	}
	return d.paramPolyResult(b, qs, sols, err)
}

// ParamPolyRischDENoCancel2 is Bronstein's ParamPolyRischDENoCancel2 (p.238) for deg(b) < delta-1
// and either D = d/dt (so b = 0) or delta >= 2. Its b in k branch solves the PARAMETRIC Risch
// equation (7.20) Dy + b y = sum c_i q_i(0) in k recursively (param_rde_ch7.go) and adds the
// resulting constant constraints. Before Ferratica-vut4j that branch kept only one
// homogeneous solution and never imposed the constraints of the recursive solve.
func ParamPolyRischDENoCancel2(b *PolyOverField, qList []*PolyOverField, D *DiffOperator, fieldVar string, n int, field *DifferentialField) (*ParamPolyRischDEResult, error) {
	b = normalizePolyOverFieldInput(b)
	qs := normalizeParamPolyRDEList(qList)
	d, err := paramPolyEntry(D, field, fieldVar, append([]*PolyOverField{b}, qs...)...)
	if err != nil {
		return nil, err
	}
	b = d.reduce(b)
	for i := range qs {
		qs[i] = d.reduce(qs[i])
	}
	var sols []paramPolySol
	if n < 0 {
		sols, err = d.polyZeroOnly(qs)
	} else {
		sols, err = d.noCancel2(b, qs, n)
	}
	return d.paramPolyResult(b, qs, sols, err)
}

func normalizeParamPolyRDEList(qList []*PolyOverField) []*PolyOverField {
	out := make([]*PolyOverField, len(qList))
	for i, q := range qList {
		out[i] = normalizePolyOverFieldInput(q)
	}
	return out
}
