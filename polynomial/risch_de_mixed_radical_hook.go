package polynomial

import (
	"fmt"
	"sync"
)

// The Risch differential equation on a mixed curve
// (Ferratica-a0n0w; Bronstein 1990, Part 3, pp.160-170; PART3_INVESTIGATION.md Stage 3).
//
// The solver lives in the algebraic package (algebraic/mixed_risch_equation.go), which this
// package cannot import. It registers itself here, as the limited-integration residue obstruction
// does (limited_integrate_algebraic_obstruction.go). RischDEAlgebraic calls the hook for
// Dy + f*y = g over k(theta)(y), when f involves y or the basis is coupled and the tower is x, theta, y with
// theta one exponential or logarithm.
//
// The three outcomes are kept apart (CLAUDE.md "declining is not a proof"):
//   - Solution: a y the solver verified by exact substitution in the field.
//   - NoSolution: a proof, with the step, the theorem and the failed test.
//   - Declined: nothing decided; the caller falls through to the older searches, whose
//     uncertified negative RischDEGeneral reports as undecided.

// MixedRadicalRischVerdict is the answer of the registered solver.
type MixedRadicalRischVerdict struct {
	Solution   *PolyOverField // in the algebraic generator, reduced; nil unless solved
	NoSolution bool           // proved: no solution in the field
	Step       string         // certificate fields of a proof
	Theorem    string
	Statement  string
	Declined   string // reason, when neither solved nor proved
}

// MixedRadicalRischSolver solves Dy + f*y = g in k(theta)[y]/(minPoly); f and g are polynomials
// in fieldVar of degree below deg minPoly.
type MixedRadicalRischSolver func(f, g, minPoly *PolyOverField, fieldVar string, D *DiffOperator, field *DifferentialField) *MixedRadicalRischVerdict

var (
	mixedRadicalRischMu     sync.RWMutex
	mixedRadicalRischSolver MixedRadicalRischSolver
)

// RegisterMixedRadicalRischSolver installs the Part 3 solver. The algebraic package calls it at
// init time.
func RegisterMixedRadicalRischSolver(s MixedRadicalRischSolver) {
	mixedRadicalRischMu.Lock()
	defer mixedRadicalRischMu.Unlock()
	mixedRadicalRischSolver = s
}

func getMixedRadicalRischSolver() MixedRadicalRischSolver {
	mixedRadicalRischMu.RLock()
	defer mixedRadicalRischMu.RUnlock()
	return mixedRadicalRischSolver
}

const mixedRadicalRischStep = "RischDE on a radical curve over k(theta) (Bronstein 1990, Part 3)"

// rischDEMixedRadical tries the Part 3 solver. handled is false when the equation is outside the
// shape it is called for, no solver is registered, or the solver declined.
func rischDEMixedRadical(f, g, minPoly *PolyOverField, fieldVar string, D *DiffOperator, field *DifferentialField) (res *RischDEResult, handled bool) {
	if f == nil || minPoly == nil || field == nil || len(field.Extensions) < 2 {
		return nil, false
	}
	if f.Degree() < 1 && (len(field.Extensions) != 2 || isBinomialPoly(minPoly)) {
		return nil, false
	}
	if len(field.Extensions) > 2 {
		if getMixedRadicalRischSolver() == nil {
			return nil, false
		}
		return mixedRadicalLaurentRDE(f, g, minPoly, fieldVar, D, field)
	}
	top, below := field.Extensions[1], field.Extensions[0]
	if top == nil || below == nil || top.Type != ExtensionAlgebraic || top.Var != fieldVar ||
		(below.Type != ExtensionExp && below.Type != ExtensionLog) {
		return nil, false
	}
	solver := getMixedRadicalRischSolver()
	if solver == nil {
		return nil, false
	}
	v := solver(f, g, minPoly, fieldVar, D, field)
	switch {
	case v == nil:
		return nil, false
	case v.Solution != nil:
		return &RischDEResult{Y: v.Solution, HasSolution: true}, true
	case v.NoSolution && v.Statement != "":
		step := v.Step
		if step == "" {
			step = mixedRadicalRischStep
		}
		return &RischDEResult{HasSolution: false, Certificate: newNoSolution(step, v.Theorem, "%s", v.Statement)}, true
	}
	return nil, false
}

// mixedRadicalLaurentRDE handles a tower in which an independent
// exponential t was put below the radical, e.g. exp(θ−y) became
// exp(θ)/exp(y). For f free of t and g Laurent in t, coefficient
// comparison in Dz+fz=g gives Dv_i+(f+i Dt/t)v_i=g_i for every
// exponent, including zero (Bronstein §5.9, equation 5.16). Remove
// one generator per recursion. Verify the reconstructed element in
// the original tower. A failed projection supplies no certificate.
func mixedRadicalLaurentRDE(f, g, minPoly *PolyOverField, fieldVar string, D *DiffOperator, field *DifferentialField) (*RischDEResult, bool) {
	reordered, y, t, ok := radicalBelowMonomialTower(field)
	if !ok || y.Var != fieldVar || D == nil || g == nil || minPoly == nil || !y.MinimalPoly.Sub(minPoly).IsZero() {
		return nil, false
	}
	fr, err := polyOverFieldToRationalFuncMultivariate(f)
	if err != nil || fr == nil || rationalFuncDependsOnVar(fr, t.Var) {
		return nil, false
	}
	gr, err := polyOverFieldToRationalFuncMultivariate(g)
	if err != nil || gr == nil {
		return nil, false
	}
	coeffs, ok := laurentCoefficientsInVar(gr, t.Var)
	if !ok || len(coeffs) == 0 {
		return nil, false
	}
	sub := reordered.GetSubField()
	if sub == nil || len(sub.Extensions) != len(field.Extensions)-1 {
		return nil, false
	}
	logD := t.Deriv.Div(laurentBasisMonomial(t.Var, 1)).Simplify()
	z := NewRationalZero()
	for i, a := range coeffs {
		if a == nil || a.IsZero() {
			continue
		}
		gi, err := rationalFuncToAlgebraicElementPOF(a, fieldVar, minPoly)
		if err != nil || gi == nil {
			return nil, false
		}
		fi := f.Add(NewPolyOverFieldConst(logD.Mul(NewRationalFuncFromInt(i))))
		r, handled := rischDEMixedRadical(fi, gi, minPoly, fieldVar, sub.DerivOp, sub)
		if !handled || r == nil || !r.HasSolution || r.Y == nil {
			return nil, false
		}
		vi, err := polyOverFieldToRationalFuncMultivariate(r.Y)
		if err != nil || vi == nil {
			return nil, false
		}
		z = z.Add(vi.Mul(laurentBasisMonomial(t.Var, i)))
	}
	z = z.Simplify()
	dz := D.DerivRationalFunc(z)
	if dz == nil {
		return nil, false
	}
	check, err := rationalFuncToAlgebraicElementPOF(dz.Add(fr.Mul(z)).Sub(gr).Simplify(), fieldVar, minPoly)
	if err != nil || check == nil || !check.IsZero() {
		return nil, false
	}
	rep, err := rationalFuncToAlgebraicElementPOF(z, fieldVar, minPoly)
	if err != nil || rep == nil {
		return nil, false
	}
	return &RischDEResult{HasSolution: true, Y: rep}, true
}

// ParamRDESolution is one element (C, Y) of the solution space of Dy + f*y = sum_i C_i*g_i.
type ParamRDESolution struct {
	C []*RationalFunc
	Y *RationalFunc
}

// ParametricRischDEBasis solves Dy + f*y = sum_i c_i*g_i for y in k(t) and constants c_i, t a
// monomial over k (Bronstein, Symbolic Integration I, §7.1; paramRDEChapter7). It returns a
// spanning set of the solution space, each element verified by substitution. complete is true
// only when the driver decided every step, so that the span is the WHOLE solution space; when it
// is false the span may be a proper subspace and reason says why. An empty complete span means
// that only y = 0, c = 0 solves the equation.
func ParametricRischDEBasis(f *RationalFunc, gs []*RationalFunc, D *DiffOperator, field *DifferentialField, t string) (sols []ParamRDESolution, complete bool, reason string) {
	raw, decided, why, err := paramRDEChapter7(f, gs, D, field, t, 0)
	if err != nil {
		return nil, false, fmt.Sprintf("parametric Risch equation: %v", err)
	}
	sols = make([]ParamRDESolution, 0, len(raw))
	for _, s := range raw {
		sols = append(sols, ParamRDESolution{C: s.c, Y: s.y})
	}
	return sols, decided, why
}
