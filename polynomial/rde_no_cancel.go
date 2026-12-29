package polynomial

import (
	"fmt"
)

// NoCancelOutcome classifies what a non-cancellation algorithm returned. Bronstein's
// PolyRischDENoCancel2 (p.209) and PolyRischDENoCancel3 (p.210) can end with a CONTINUATION
// tuple instead of a solution; a tuple is neither a solution nor a refutation, and callers must
// finish it (Ferratica-rjcsr.1). The zero value is NoCancelNoSolution so that a bare
// &PolyRischDENoCancelResult{} keeps meaning "no solution".
type NoCancelOutcome int

const (
	// NoCancelNoSolution: Dq + bq = c has no solution of degree at most n in k[t].
	NoCancelNoSolution NoCancelOutcome = iota
	// NoCancelSolved: Q is a solution of degree at most n.
	NoCancelSolved
	// NoCancelReduceToK is PolyRischDENoCancel2's tuple (h, b0, c0), p.209: h ∈ k[t],
	// b0, c0 ∈ k, and for any solution q of degree at most n, y = q - h is a solution IN k
	// of Dy + b0 y = c0. The equation in k still has to be solved.
	NoCancelReduceToK
	// NoCancelContinue is PolyRischDENoCancel3's tuple (h, m, c̄), p.210: h ∈ k[t], m ∈ Z,
	// c̄ ∈ k[t], and for any solution q of degree at most n, y = q - h is a solution in k[t]
	// of degree at most m of Dy + by = c̄ (same b). This is the resonant cancellation case of
	// §6.6 (p.211, case 2), which still has to be solved.
	NoCancelContinue
)

// PolyRischDENoCancelResult holds the result of a non-cancellation algorithm.
//
// HasSolution is true exactly when Outcome == NoCancelSolved. A continuation tuple
// (NoCancelReduceToK, NoCancelContinue) has HasSolution == false but is NOT a refutation:
// only Outcome == NoCancelNoSolution is. PolyRischDENoCancel / PolyRischDENoCancelWithField
// never return a tuple; they finish it or return an error wrapping ErrRischDEUndecided.
type PolyRischDENoCancelResult struct {
	Q           *PolyOverField // Solution q, if Outcome == NoCancelSolved
	HasSolution bool           // True iff Outcome == NoCancelSolved
	Outcome     NoCancelOutcome

	// Continuation data (NoCancel2: H, B0, C0; NoCancel3: H, M, CBar).
	H    *PolyOverField
	B0   *RationalFunc
	C0   *RationalFunc
	M    int
	CBar *PolyOverField

	// Certificate says which test of the box proved "no solution" (Lemma 6.5.1, p.206); set
	// exactly when Outcome == NoCancelNoSolution. It is data: the decision is the Outcome.
	Certificate *NoSolutionCertificate
}

// IsContinuation reports whether r is an unfinished NoCancel2/NoCancel3 tuple.
func (r *PolyRischDENoCancelResult) IsContinuation() bool {
	return r != nil && (r.Outcome == NoCancelReduceToK || r.Outcome == NoCancelContinue)
}

func noCancelSolved(q *PolyOverField) *PolyRischDENoCancelResult {
	return &PolyRischDENoCancelResult{Q: q, HasSolution: true, Outcome: NoCancelSolved}
}

func noCancelNoSolution(cert *NoSolutionCertificate) *PolyRischDENoCancelResult {
	return &PolyRischDENoCancelResult{HasSolution: false, Outcome: NoCancelNoSolution, Certificate: cert}
}

// noCancelLambda returns λ(t) = lc(Dt) for a monomial t with Dt ∈ k[t]. Bronstein uses it in
// the leading-term identity lc(Dq) = deg(q) lc(q) λ(t) for δ(t) ≥ 2 (p.208, bottom: "deg(q)
// lc(q) λ(t) = lc(c)"). MonomialInfo.Lambda is NOT this for every type: it is Dt/(1-t²) for a
// hyperbolic tangent (whose lc(Dt) is its negative) and nil for a general nonlinear monomial.
func noCancelLambda(D *DiffOperator, fieldVar string) (*RationalFunc, error) {
	if D == nil || D.VarDeriv == nil {
		return nil, fmt.Errorf("noCancelLambda: no derivation for %s", fieldVar)
	}
	Dt := D.VarDeriv[fieldVar]
	if Dt == nil || Dt.IsZero() {
		return nil, fmt.Errorf("noCancelLambda: D%s = 0", fieldVar)
	}
	if rationalFuncDependsOnVar(NewRationalFunc(Dt.Den, polyOne), fieldVar) {
		return nil, fmt.Errorf("noCancelLambda: D%s = %v is not in k[%s]", fieldVar, Dt, fieldVar)
	}
	num := convertPolyMVToPolyOverField(Dt.Num, fieldVar)
	lc := num.LeadingCoeff()
	if lc == nil || lc.IsZero() {
		return nil, fmt.Errorf("noCancelLambda: zero leading coefficient of D%s", fieldVar)
	}
	return lc.Div(NewRationalFunc(Dt.Den, polyOne)).Simplify(), nil
}

// noCancelReduce reduces p modulo the algebraic relations of field, those of the algebraic constants
// (e.g. c^2 = 2) and of the algebraic function generators that p mentions (e.g. s^2 = x^2+1,
// Ferratica-cwp38, rde_function_relations.go), and drops terms whose coefficient reduced to
// zero, so that the Degree/IsZero/LeadingCoeff decisions of the non-cancellation loops are exact. It
// is the identity when no relation applies or field is nil; a negative reached then over an algebraic
// function generator is not a proof (unknownFunctionRelation). Review 2026-10-29: unreduced residuals
// produced a false NoSolution. A reduction failure is returned, never swallowed: continuing with the unreduced
// polynomial could turn a failure into a false verdict.
func noCancelReduce(p *PolyOverField, field *DifferentialField) (*PolyOverField, error) {
	p = normalizePolyOverFieldInput(p)
	if field == nil || (!noCancelAlgebraic(field) &&
		(!fieldHasExtensionType(field, ExtensionAlgebraic) || functionGeneratorInPolys(nil, field, p) == "")) {
		return p, nil
	}
	r, err := reducePolyOverFieldForExactArithmetic(p, field)
	if err != nil {
		return nil, fmt.Errorf("reducing modulo the algebraic relations: %w", err)
	}
	return normalizePolyOverFieldInput(r), nil
}

// noCancelProved passes on the result of a non-cancellation box, except a "no solution" about data
// with an algebraic function generator whose relation field does not record: the zero tests read
// that generator as a free symbol, so the negative is undecided (Ferratica-cwp38).
func noCancelProved(res *PolyRischDENoCancelResult, err error, b, c *PolyOverField, D *DiffOperator, field *DifferentialField) (*PolyRischDENoCancelResult, error) {
	if err != nil || res == nil || res.Outcome != NoCancelNoSolution {
		return res, err
	}
	if gen := unknownFunctionRelation(D, field, b, c); gen != "" {
		return nil, rdeUndecidedError("PolyRischDENoCancel: no solution found, but the relation of the algebraic generator %s is not known", gen)
	}
	return res, nil
}

// noCancelHasRelations reports whether r may simplify modulo a relation of field: field has algebraic
// constants, or r mentions an algebraic function generator (x/s = x*s/(x^2+1) for s^2 = x^2+1).
func noCancelHasRelations(field *DifferentialField, r *RationalFunc) bool {
	return noCancelAlgebraic(field) || (field != nil && functionGeneratorMentioned(nil, field, r) != "")
}

// noCancelAlgebraic reports whether field carries algebraic constants.
func noCancelAlgebraic(field *DifferentialField) bool {
	return field != nil && field.HasAlgebraicConstants()
}

// PolyRischDENoCancel1 implements the algorithm from Bronstein page 208.
//
// Given a derivation D on k[t], n either an integer or +∞, and b, c ∈ k[t]
// with b ≠ 0 and either D = d/dt or deg(b) > max(0, δ(t) - 1), returns either
// "no solution", in which case the equation Dq + bq = c has no solution of
// degree at most n in k[t], or a solution q ∈ k[t] of this equation with deg(q) ≤ n.
func PolyRischDENoCancel1(b, c *PolyOverField, D *DiffOperator, fieldVar string, n int) (*PolyRischDENoCancelResult, error) {
	res, err := polyRischDENoCancel1(b, c, D, fieldVar, n, nil)
	return noCancelProved(res, err, b, c, D, nil)
}

// polyRischDENoCancel1 is PolyRischDENoCancel1 over a coefficient field that may carry algebraic
// constants: every polynomial is reduced modulo their relations (field == nil: unchanged).
func polyRischDENoCancel1(b, c *PolyOverField, D *DiffOperator, fieldVar string, n int, field *DifferentialField) (*PolyRischDENoCancelResult, error) {
	var err error
	if b, err = noCancelReduce(b, field); err != nil {
		return nil, fmt.Errorf("PolyRischDENoCancel1: %w", err)
	}
	if c, err = noCancelReduce(c, field); err != nil {
		return nil, fmt.Errorf("PolyRischDENoCancel1: %w", err)
	}

	// If c = 0, the solution is q = 0
	if c.IsZero() {
		return noCancelSolved(NewPolyOverFieldZero()), nil
	}

	// Initialize q = 0
	q := NewPolyOverFieldZero()
	currentC := c
	rows := noCancel1RowSink(field)

	// Main loop: while c ≠ 0
	for !currentC.IsZero() {
		degC := currentC.Degree()
		degB := b.Degree()

		// m = deg(c) - deg(b)
		m := degC - degB

		// Check termination conditions
		if n < 0 || m < 0 || m > n {
			return noCancelNoSolution(noCancel1Certificate(n, m)), nil
		}

		// p = (lc(c) / lc(b)) * t^m
		lcC := currentC.LeadingCoeff()
		lcB := b.LeadingCoeff()

		if lcB.IsZero() {
			return nil, fmt.Errorf("PolyRischDENoCancel1: leading coefficient of b is zero")
		}

		coeff := lcC.Div(lcB)
		p := NewPolyOverFieldMonomial(fieldVar, coeff, m)

		// q = q + p
		q = q.Add(p)

		// n = m - 1
		n = m - 1

		// c = c - Dp - b*p
		Dp, err := D.DerivPolyOverField(p)
		if err != nil {
			return nil, fmt.Errorf("PolyRischDENoCancel1: error computing Dp: %w", err)
		}
		bp := b.Mul(p)
		currentC = currentC.Sub(Dp).Sub(bp)
		if currentC, err = noCancelReduce(currentC, field); err != nil {
			return nil, fmt.Errorf("PolyRischDENoCancel1: %w", err)
		}
		recordNoCancel1Row(rows, m, p, q, n, currentC)
	}

	return noCancelSolved(q), nil
}

// PolyRischDENoCancel2 implements the algorithm from Bronstein page 209.
//
// Given a derivation D on k[t], n either an integer or +∞, and b, c ∈ k[t]
// with deg(b) < δ(t) - 1 and either D = d/dt or δ(t) ≥ 2, returns either
// "no solution", or a solution q ∈ k[t] of Dq + bq = c with deg(q) ≤ n,
// or the tuple (h, b₀, c₀) such that h ∈ k[t], b₀, c₀ ∈ k, and for any solution
// q ∈ k[t] of degree at most n of Dq + bq = c, y = q - h is a solution in k of
// Dy + b₀y = c₀.
//
// The tuple is returned with Outcome == NoCancelReduceToK and HasSolution == false; it is a
// continuation, not a verdict (see PolyRischDENoCancelWithField, which finishes it).
func PolyRischDENoCancel2(b, c *PolyOverField, D *DiffOperator, fieldVar string, n int) (*PolyRischDENoCancelResult, error) {
	res, err := polyRischDENoCancel2(b, c, D, fieldVar, n, nil)
	return noCancelProved(res, err, b, c, D, nil)
}

// polyRischDENoCancel2 is PolyRischDENoCancel2 with the algebraic-constant reduction of
// polyRischDENoCancel1.
func polyRischDENoCancel2(b, c *PolyOverField, D *DiffOperator, fieldVar string, n int, field *DifferentialField) (*PolyRischDENoCancelResult, error) {
	var err error
	if b, err = noCancelReduce(b, field); err != nil {
		return nil, fmt.Errorf("PolyRischDENoCancel2: %w", err)
	}
	if c, err = noCancelReduce(c, field); err != nil {
		return nil, fmt.Errorf("PolyRischDENoCancel2: %w", err)
	}

	info, err := AnalyzeMonomial(D, fieldVar)
	if err != nil {
		return nil, err
	}
	delta := info.Delta
	lambda, err := noCancelLambda(D, fieldVar)
	if err != nil {
		return nil, fmt.Errorf("PolyRischDENoCancel2: %w", err)
	}

	// If c = 0, the solution is q = 0
	if c.IsZero() {
		return noCancelSolved(NewPolyOverFieldZero()), nil
	}

	// Initialize q = 0
	q := NewPolyOverFieldZero()
	currentC := c

	// Main loop: while c ≠ 0
	for !currentC.IsZero() {
		degC := currentC.Degree()

		// Bronstein p.208-209: a solution of positive degree has deg(q) = deg(c) + 1 - δ(t), and
		// a solution in k has Dq + bq ∈ k (deg b = 0) or deg = deg(b). So every solution of the
		// CURRENT equation has degree at most max(0, deg(c) - δ(t) + 1); this is also the bound
		// RdeBoundDegreeNonlinear returns for deg(b) < δ(t) - 1. The book's loop assumes its n
		// already obeys it (it sets m = deg(c) - δ(t) + 1 < 0 whenever n > 0, which would refute
		// an equation with a solution in k when a caller passes a looser n). Tightening n to the
		// bound is sound and keeps the m = 0 branch reachable.
		if delta >= 2 {
			if bound := max(0, degC-delta+1); n > bound {
				n = bound
			}
		}

		// Compute m based on the case
		var m int
		if n == 0 {
			m = 0
		} else {
			m = degC - delta + 1
		}

		// Check termination conditions
		if n < 0 || m < 0 || m > n {
			return noCancelNoSolution(noCancel2Certificate(n, m, degC, delta)), nil
		}

		if m > 0 {
			// p = (lc(c) / (m * λ(t))) * t^m
			lcC := currentC.LeadingCoeff()
			denom := lambda.Mul(NewRationalFuncFromInt(m))
			coeff := lcC.Div(denom)
			p := NewPolyOverFieldMonomial(fieldVar, coeff, m)

			q = q.Add(p)
			n = m - 1

			// c = c - Dp - b*p
			Dp, err := D.DerivPolyOverField(p)
			if err != nil {
				return nil, fmt.Errorf("PolyRischDENoCancel2: error computing Dp: %w", err)
			}
			currentC = currentC.Sub(Dp).Sub(b.Mul(p))
			if currentC, err = noCancelReduce(currentC, field); err != nil {
				return nil, fmt.Errorf("PolyRischDENoCancel2: %w", err)
			}
			continue
		}

		// m = 0
		degB := b.Degree()
		if degB != degC {
			return noCancelNoSolution(newNoSolution("PolyRischDENoCancel2 (Bronstein p.209)", "Lemma 6.5.1(ii), p.206",
				"m = 0 and deg(b) = %d != deg(c) = %d", degB, degC)), nil
		}

		// deg(b) = 0: return (q, b, c). Bronstein p.209: "we are reduced to solving a Risch
		// differential equation of type (6.1) over k".
		if degB == 0 {
			return &PolyRischDENoCancelResult{
				Outcome: NoCancelReduceToK,
				H:       q,
				B0:      b.LeadingCoeff(),
				C0:      currentC.LeadingCoeff(),
			}, nil
		}

		// p = lc(c) / lc(b)
		pCoeff := currentC.LeadingCoeff().Div(b.LeadingCoeff())
		p := NewPolyOverFieldConst(pCoeff)

		q = q.Add(p)
		n = -1

		Dp, err := D.DerivPolyOverField(p)
		if err != nil {
			return nil, fmt.Errorf("PolyRischDENoCancel2: error computing Dp: %w", err)
		}
		currentC = currentC.Sub(Dp).Sub(b.Mul(p))
		if currentC, err = noCancelReduce(currentC, field); err != nil {
			return nil, fmt.Errorf("PolyRischDENoCancel2: %w", err)
		}
	}

	return noCancelSolved(q), nil
}

// PolyRischDENoCancel3 implements the algorithm from Bronstein page 210.
//
// Given a derivation D on k[t] with δ(t) ≥ 2, n either an integer or +∞,
// and b, c ∈ k[t] with deg(b) = δ(t) - 1, returns either "no solution",
// or a solution q ∈ k[t] of Dq + bq = c with deg(q) ≤ n, or the tuple
// (h, m, c̄) such that h ∈ k[t], m ∈ ℤ, c̄ ∈ k[t], and for any solution q ∈ k[t]
// of degree at most n of Dq + bq = c, y = q - h is a solution in k[t] of
// degree at most m of Dy + by = c̄.
//
// The tuple is returned with Outcome == NoCancelContinue and HasSolution == false; it is a
// continuation, not a verdict (see PolyRischDENoCancelWithField, which finishes it).
func PolyRischDENoCancel3(b, c *PolyOverField, D *DiffOperator, fieldVar string, n int) (*PolyRischDENoCancelResult, error) {
	res, err := polyRischDENoCancel3(b, c, D, fieldVar, n, nil)
	return noCancelProved(res, err, b, c, D, nil)
}

// polyRischDENoCancel3 is PolyRischDENoCancel3 with the algebraic-constant reduction of
// polyRischDENoCancel1; u = m*λ + lc(b) and -lc(b)/λ are reduced before they are tested.
func polyRischDENoCancel3(b, c *PolyOverField, D *DiffOperator, fieldVar string, n int, field *DifferentialField) (*PolyRischDENoCancelResult, error) {
	var err error
	if b, err = noCancelReduce(b, field); err != nil {
		return nil, fmt.Errorf("PolyRischDENoCancel3: %w", err)
	}
	if c, err = noCancelReduce(c, field); err != nil {
		return nil, fmt.Errorf("PolyRischDENoCancel3: %w", err)
	}

	info, err := AnalyzeMonomial(D, fieldVar)
	if err != nil {
		return nil, err
	}
	delta := info.Delta
	if delta < 2 {
		return nil, fmt.Errorf("PolyRischDENoCancel3: requires δ(t) ≥ 2, got %d", delta)
	}
	if b.Degree() != delta-1 {
		return nil, fmt.Errorf("PolyRischDENoCancel3: requires deg(b) = δ(t) - 1 = %d, got %d", delta-1, b.Degree())
	}
	lambda, err := noCancelLambda(D, fieldVar)
	if err != nil {
		return nil, fmt.Errorf("PolyRischDENoCancel3: %w", err)
	}

	// If c = 0, the solution is q = 0
	if c.IsZero() {
		return noCancelSolved(NewPolyOverFieldZero()), nil
	}

	q := NewPolyOverFieldZero()
	currentC := c

	// if -lc(b)/λ(t) ∈ ℕ then M ← -lc(b)/λ(t) else M ← -1
	lcB := b.LeadingCoeff()
	M := -1
	ratio := lcB.Neg().Div(lambda).Simplify()
	if noCancelHasRelations(field, ratio) {
		if red, rerr := ReduceRationalFuncModuloField(ratio, field); rerr == nil && red != nil {
			ratio = red.Simplify()
		} else if rerr != nil {
			return nil, fmt.Errorf("PolyRischDENoCancel3: %w", rerr)
		}
	}
	if mVal, ok := RationalFuncIsNonNegativeInteger(ratio); ok {
		M = mVal
	}

	for !currentC.IsZero() {
		degC := currentC.Degree()

		// m = max(M, deg(c) - δ(t) + 1)
		m := degC - delta + 1
		if M > m {
			m = M
		}

		if n < 0 || m < 0 || m > n {
			return noCancelNoSolution(noCancel3Certificate(n, m, degC, delta)), nil
		}

		// u = m*λ(t) + lc(b)
		u := NewRationalFuncFromInt(m).Mul(lambda).Add(lcB).Simplify()
		uZero := u.IsZero()
		if !uZero && noCancelHasRelations(field, u) {
			// u may vanish only modulo the relation (u = c^2 - 2 and the like).
			red, rerr := ReduceRationalFuncModuloField(u, field)
			if rerr != nil {
				return nil, fmt.Errorf("PolyRischDENoCancel3: %w", rerr)
			}
			if red != nil && red.Simplify().IsZero() {
				uZero = true
			} else if red != nil {
				u = red.Simplify()
			}
		}
		if uZero {
			// return (q, m, c): the resonant cancellation case (p.211, case 2).
			return &PolyRischDENoCancelResult{
				Outcome: NoCancelContinue,
				H:       q,
				M:       m,
				CBar:    currentC,
			}, nil
		}

		var p *PolyOverField
		if m > 0 {
			// p = (lc(c) / u) * t^m
			p = NewPolyOverFieldMonomial(fieldVar, currentC.LeadingCoeff().Div(u), m)
		} else {
			// m = 0
			if degC != delta-1 {
				return noCancelNoSolution(newNoSolution("PolyRischDENoCancel3 (Bronstein p.210)", "Lemma 6.5.1(iii), p.206",
					"m = 0 and deg(c) = %d != δ(t) - 1 = %d", degC, delta-1)), nil
			}
			p = NewPolyOverFieldConst(currentC.LeadingCoeff().Div(lcB))
		}

		q = q.Add(p)
		n = m - 1

		Dp, err := D.DerivPolyOverField(p)
		if err != nil {
			return nil, fmt.Errorf("PolyRischDENoCancel3: error computing Dp: %w", err)
		}
		currentC = currentC.Sub(Dp).Sub(b.Mul(p))
		if currentC, err = noCancelReduce(currentC, field); err != nil {
			return nil, fmt.Errorf("PolyRischDENoCancel3: %w", err)
		}
	}

	return noCancelSolved(q), nil
}

// polyRischDENoCancelStep dispatches to the appropriate non-cancellation algorithm
// based on the monomial type and coefficient degrees (Lemma 6.5.1). It may return a
// continuation tuple.
func polyRischDENoCancelStep(b, c *PolyOverField, D *DiffOperator, fieldVar string, n int, field *DifferentialField) (*PolyRischDENoCancelResult, error) {
	// review 2026-10-29: reduce modulo the algebraic-constant relation; unreduced residuals
	// produced a false NoSolution. b is reduced first so deg(b) and b = 0 are exact.
	var rerr error
	if b, rerr = noCancelReduce(b, field); rerr != nil {
		return nil, fmt.Errorf("PolyRischDENoCancel: %w", rerr)
	}

	info, err := AnalyzeMonomial(D, fieldVar)
	if err != nil {
		return nil, err
	}

	delta := info.Delta
	degB := b.Degree()

	if b.IsZero() {
		// Special case: b = 0 means Dq = c, which is an integration problem
		return nil, fmt.Errorf("PolyRischDENoCancel: b = 0 case requires integration")
	}

	// NoCancel1: b ≠ 0 and (D = d/dt or deg(b) > max(0, δ(t) - 1))
	threshold := delta - 1
	if threshold < 0 {
		threshold = 0
	}
	if degB > threshold {
		return polyRischDENoCancel1(b, c, D, fieldVar, n, field)
	}

	// NoCancel2: deg(b) < δ(t) - 1 and δ(t) ≥ 2
	if delta >= 2 && degB < delta-1 {
		return polyRischDENoCancel2(b, c, D, fieldVar, n, field)
	}

	// NoCancel3: δ(t) ≥ 2 and deg(b) = δ(t) - 1
	if delta >= 2 && degB == delta-1 {
		return polyRischDENoCancel3(b, c, D, fieldVar, n, field)
	}

	// δ(t) ≤ 1 and b ∈ k: the cancellation case of p.211 (case 1).
	return nil, fmt.Errorf("PolyRischDENoCancel: cancellation case - use cancellation algorithms")
}

// PolyRischDENoCancel dispatches to the appropriate non-cancellation algorithm and FINISHES any
// continuation tuple it returns (see PolyRischDENoCancelWithField). It never returns a tuple.
func PolyRischDENoCancel(b, c *PolyOverField, D *DiffOperator, fieldVar string, n int) (*PolyRischDENoCancelResult, error) {
	return PolyRischDENoCancelWithField(b, c, D, fieldVar, n, nil)
}

// PolyRischDENoCancelWithField solves Dq + bq = c for q ∈ k[t] of degree at most n in the
// non-cancellation cases of Lemma 6.5.1 (Bronstein pp.208-210), finishing the continuation
// tuples of NoCancel2 and NoCancel3 instead of handing them back:
//
//   - NoCancel2's (h, b0, c0): solve Dy + b0 y = c0 IN k (p.209) and return q = h + y, or "no
//     solution" when that equation is PROVED to have none in k.
//   - NoCancel3's (h, m, c̄): solve Dy + by = c̄ for y ∈ k[t] of degree at most m in the
//     resonant cancellation case (p.211 case 2; PolyRischDECancelTan p.215 for a hypertangent)
//     and return q = h + y.
//
// When a sub-problem cannot be decided the result is an error wrapping ErrRischDEUndecided,
// never "no solution" and never a guessed solution. Every returned solution is checked by
// exact substitution into Dq + bq = c.
func PolyRischDENoCancelWithField(b, c *PolyOverField, D *DiffOperator, fieldVar string, n int, field *DifferentialField) (*PolyRischDENoCancelResult, error) {
	b = normalizePolyOverFieldInput(b)
	c = normalizePolyOverFieldInput(c)

	step, err := polyRischDENoCancelStep(b, c, D, fieldVar, n, field)
	step, err = noCancelProved(step, err, b, c, D, field)
	if err != nil {
		return nil, err
	}

	var q *PolyOverField
	switch step.Outcome {
	case NoCancelNoSolution:
		return noCancelNoSolution(step.Certificate), nil
	case NoCancelSolved:
		q = step.Q
	case NoCancelReduceToK:
		y, decision, inner, err := solveRDEInCoefficientField(step.B0, step.C0, D, fieldVar, field)
		if err != nil {
			return nil, fmt.Errorf("PolyRischDENoCancel2 continuation Dy + (%v)y = %v in k: %w", step.B0, step.C0, err)
		}
		switch decision {
		case rdeDecidedNoSolution:
			return noCancelNoSolution(noCancel2ContinuationCertificate(step, inner)), nil
		case rdeSolved:
			q = step.H.Add(NewPolyOverFieldConst(y))
		default:
			return nil, rdeUndecidedError("PolyRischDENoCancel2 continuation: Dy + (%v)y = %v in k", step.B0, step.C0)
		}
	case NoCancelContinue:
		y, decision, inner, err := solveNoCancel3Continuation(b, step.CBar, step.M, D, fieldVar, field)
		if err != nil {
			return nil, fmt.Errorf("PolyRischDENoCancel3 continuation (m=%d): %w", step.M, err)
		}
		switch decision {
		case rdeDecidedNoSolution:
			return noCancelNoSolution(noCancel3ContinuationCertificate(b, step, inner)), nil
		case rdeSolved:
			q = step.H.Add(y)
		default:
			return nil, rdeUndecidedError("PolyRischDENoCancel3 continuation: Dy + (%v)y = %v, deg(y) <= %d", b, step.CBar, step.M)
		}
	default:
		return nil, fmt.Errorf("PolyRischDENoCancel: unknown outcome %d", step.Outcome)
	}

	q = normalizePolyOverFieldInput(q)
	ok, verr := VerifyRischDESolutionWithField(q, b, c, D, field)
	if verr != nil {
		return nil, fmt.Errorf("PolyRischDENoCancel: verifying q = %v: %w", q, verr)
	}
	if !ok {
		// A candidate that fails the original equation is an internal inconsistency, not a
		// refutation of the equation.
		return nil, fmt.Errorf("PolyRischDENoCancel: candidate q = %v does not satisfy Dq + (%v)q = %v", q, b, c)
	}
	return noCancelSolved(q), nil
}

// IsNonCancellationCase reports whether Dq + bq = c is handled by the non-cancellation
// algorithms of Bronstein §6.5 (Lemma 6.5.1, pp.208-210), i.e. by PolyRischDENoCancel.
//
// That is the case when b ≠ 0 and either deg(b) > max(0, δ(t) - 1) (NoCancel1) or δ(t) ≥ 2
// (NoCancel2 for deg(b) < δ(t) - 1, NoCancel3 for deg(b) = δ(t) - 1). For δ(t) ≥ 2 the
// cancellation case of p.211 (case 2: deg(b) = δ(t) - 1 and deg(q) = -lc(b)/λ(t)) arises only
// through NoCancel3's (h, m, c̄) continuation, which PolyRischDENoCancel routes to the §6.6
// algorithm itself. The remaining cancellation case is δ(t) ≤ 1 with b ∈ k (p.211, case 1).
func IsNonCancellationCase(b *PolyOverField, D *DiffOperator, fieldVar string) (bool, error) {
	b = normalizePolyOverFieldInput(b)

	if b.IsZero() {
		return false, nil
	}
	if D == nil {
		return true, nil
	}

	info, err := AnalyzeMonomial(D, fieldVar)
	if err != nil {
		return false, err
	}

	delta := info.Delta
	if delta >= 2 {
		return true, nil
	}
	threshold := delta - 1
	if threshold < 0 {
		threshold = 0
	}
	return b.Degree() > threshold, nil
}
