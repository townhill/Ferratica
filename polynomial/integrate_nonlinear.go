package polynomial

import (
	"errors"
	"fmt"
)

// IntegrateNonlinearResult holds the result of nonlinear monomial integration.
//
// With IsElementary = true, f - D(g) = Residual lies in k, where
// g = GNum/GDen + Σ LogParts (Bronstein's beta = 1, printed p.173). Integrating Residual in k is the
// caller's job (integrateNonlinearWrapper does it). With IsElementary = false the integral of f
// over k(t) is PROVED non-elementary.
type IntegrateNonlinearResult struct {
	GNum         *PolyOverField // Numerator of rational part
	GDen         *PolyOverField // Denominator of rational part
	LogParts     []LogPart      // Logarithmic parts of the integral
	IsElementary bool           // beta: true means f - D(g) = Residual ∈ k; false is a proof
	Residual     *RationalFunc  // f - D(g) ∈ k when IsElementary (recomputed from f; may be zero)
}

// ErrNonlinearSpecialsUndecided is wrapped (together with ErrRischDEUndecided, so that the
// pipeline reports UNDECIDED) by every IntegrateNonlinear decline that is due to the monomial
// possibly having special polynomials, where Bronstein has no decision procedure.
var ErrNonlinearSpecialsUndecided = errors.New("nonlinear monomial: no decision procedure when special polynomials may exist (Bronstein Sect. 5.11 needs S^irr = empty)")

func nonlinearUndecided(format string, args ...any) error {
	return fmt.Errorf("%w: IntegrateNonlinear: "+format, append([]any{ErrRischDEUndecided}, args...)...)
}

func nonlinearSpecialsUndecided(format string, args ...any) error {
	return fmt.Errorf("%w: %w: IntegrateNonlinear: "+format, append([]any{ErrRischDEUndecided, ErrNonlinearSpecialsUndecided}, args...)...)
}

// IntegrateNonlinear integrates f ∈ k(t) over a monomial t with deg(Dt) = δ(t) ≥ 2.
//
// SOURCE. Bronstein, Symbolic Integration I, Sect. 5.11, printed pp.172-173
// (Bronstein/Images/Chapter 5/page_188.png, page_189.png): IntegrateNonLinearNoSpecial,
// Theorem 5.11.1 and Corollary 5.11.1. With the canonical representation f = f_p + f_s + f_n
// (Thm 5.10.1 / p.103) and Hermite reduction on the normal part only (p.139):
//
//	(g1, h) <- HermiteReduce(f_n)            h simple
//	(g2, beta) <- ResidueReduce(h)          beta = 0: f has no elementary integral (Thm 5.6.1)
//	(q1, q2) <- PolynomialReduce(h - Dg2 + f_p)    deg q2 < δ(t)  (Thm 5.4.1)
//	q2 ∈ k: return (g1 + g2 + q1, beta = 1), f - Dg = q2 ∈ k
//
// h - Dg2 is a polynomial (Thm 5.6.1); its polynomial part is computed exactly
// (logPartsDerivativePolynomialPart, Ferratica-pqu2o).
//
// The "q2 ∉ k ⟹ not elementary" step is Corollary 5.11.1, which needs S^irr = ∅: no special
// polynomials. Deciding S^irr = ∅ is not algorithmic here (Theorem 3.4.3 reduces it to the
// algebraic solutions of D(α) = Dt(α) over k̄; Example 5.11.1 proves it for Bessel by a Galois
// group argument, footnote p.174). So when q2 ∉ k the function only searches for a VERIFIED
// logarithmic part from special factors of Dt (Theorem 5.7.2: q2 - Σ c_i Ds_i/s_i ∈ k with
// constant c_i, e.g. Dt = t² + t, ∫(t + 1) = log t) and otherwise declines. A nonzero special
// part f_s of the denominator, which Sect. 5.11 excludes, is declined as well.
//
// Review finding T7 (Ferratica-0y53q.3): the historic code added the polynomial part of
// f a second time (HermiteReduce's h already contains it: Dt = x - t², f = Dt gave 2t), dropped
// the denominator of h - Dg2, applied Corollary 5.11.1 with specials present (Dt = t² + t,
// f = t + 1 "not elementary" although ∫ = log t), and integrated the k-part with a heuristic.
//
// Every decline is an error wrapping ErrRischDEUndecided; IsElementary = false is returned only
// for ResidueReduce's beta = 0.
func IntegrateNonlinear(fNum, fDen *PolyOverField, D *DiffOperator, fieldVar string) (*IntegrateNonlinearResult, error) {
	fNum = normalizePolyOverFieldInput(fNum)
	fDen = normalizePolyOverFieldInput(fDen)

	if fDen.IsZero() {
		return nil, fmt.Errorf("IntegrateNonlinear: zero denominator")
	}
	if D == nil || fieldVar == "" {
		return nil, nonlinearUndecided("no derivation or no monomial")
	}
	eta, err := nonlinearEta(D, fieldVar)
	if err != nil {
		return nil, err
	}
	delta := eta.Degree()

	if fNum.IsZero() {
		return &IntegrateNonlinearResult{GNum: NewPolyOverFieldZero(), GDen: NewPolyOverFieldConst(rationalOne), IsElementary: true, Residual: rationalZero}, nil
	}

	// Canonical representation f = f_p + f_s + f_n (Thm 5.10.1, p.103).
	canon, err := CanonicalRepresentation(fNum, fDen, D)
	if err != nil {
		return nil, nonlinearUndecided("canonical representation: %v", err)
	}
	fp := normalizePolyOverFieldInput(canon.PolyPart)
	if sNum := normalizePolyOverFieldInput(canon.SpecialNum); !sNum.IsZero() && canon.SpecialDen.Degree() > 0 {
		return nil, nonlinearSpecialsUndecided("the denominator has the special part %v (Sect. 5.11 assumes S^irr = ∅)", canon.SpecialDen)
	}

	// Hermite reduction on the normal part only (p.139).
	g1Num, g1Den := NewPolyOverFieldZero(), NewPolyOverFieldConst(rationalOne)
	hNum, hDen := NewPolyOverFieldZero(), NewPolyOverFieldConst(rationalOne)
	if nNum := normalizePolyOverFieldInput(canon.NormalNum); !nNum.IsZero() {
		g1Num, g1Den, hNum, hDen, err = HermiteReduce(nNum, canon.NormalDen, D)
		if err != nil {
			return nil, nonlinearUndecided("Hermite reduction: %v", err)
		}
		g1Num, g1Den = normalizePolyOverFieldInput(g1Num), normalizePolyOverFieldInput(g1Den)
		hNum, hDen = normalizePolyOverFieldInput(hNum), normalizePolyOverFieldInput(hDen)
	}

	// ResidueReduce on the simple part h (Thm 5.6.1).
	var logParts []LogPart
	hPoly := NewPolyOverFieldZero()
	if !hNum.IsZero() {
		var beta bool
		logParts, beta, err = ResidueReduce(hNum, hDen, D)
		if err != nil {
			return nil, nonlinearUndecided("ResidueReduce: %v", err)
		}
		if !beta {
			// Theorem 5.6.1 (ii): h + h' has no elementary integral for any h' ∈ k<t>. Here
			// f = D(g1) + h + f_p with f_p ∈ k[t] ⊂ k<t> (f_s = 0), so f has none either.
			return &IntegrateNonlinearResult{GNum: g1Num, GDen: g1Den, LogParts: logParts, IsElementary: false}, nil
		}
		if q, _, divErr := PolyDivide(hNum, hDen); divErr == nil && q != nil {
			hPoly = normalizePolyOverFieldInput(q)
		} else if divErr != nil {
			return nil, nonlinearUndecided("polynomial part of h: %v", divErr)
		}
	}
	dg2Poly, err := logPartsDerivativePolynomialPart(logParts, D, fieldVar)
	if err != nil {
		return nil, nonlinearUndecided("polynomial part of D(g2): %v", err)
	}

	// p = h - Dg2 + f_p ∈ k[t]; PolynomialReduce gives p = Dq1 + q2 with deg q2 < δ (Thm 5.4.1).
	p := normalizePolyOverFieldInput(hPoly.Sub(dg2Poly).Add(fp))
	derivFunc := func(poly *PolyOverField) (*PolyOverField, error) { return D.DerivPolyOverField(poly) }
	q1, q2 := NewPolyOverFieldZero(), p
	if !p.IsZero() && p.Degree() >= delta {
		q1, q2, err = PolynomialReduce(p, derivFunc)
		if err != nil {
			return nil, nonlinearUndecided("PolynomialReduce: %v", err)
		}
		q1, q2 = normalizePolyOverFieldInput(q1), normalizePolyOverFieldInput(q2)
	}

	// q2 ∈ k is beta = 1. Otherwise Corollary 5.11.1 would need S^irr = ∅; look for a verified
	// logarithmic part from special factors of Dt instead (Theorem 5.7.2).
	var specialLogs []LogPart
	remainder := q2
	if !q2.IsZero() && q2.Degree() > 0 {
		logs, rest, ok, serr := nonlinearSpecialLogPart(q2, eta, D, fieldVar, delta)
		if serr != nil {
			return nil, serr
		}
		if !ok {
			return nil, nonlinearSpecialsUndecided("the reduced remainder %v has degree %d in (0, δ = %d); Corollary 5.11.1 would prove it non-elementary only if S^irr = ∅, which is not certified", q2, q2.Degree(), delta)
		}
		specialLogs = logs
		remainder = rest
	}

	gNum := normalizePolyOverFieldInput(g1Num.Add(q1.Mul(g1Den)))
	gDen := g1Den
	allLogs := append(append([]LogPart(nil), logParts...), specialLogs...)

	// Residual in k, from the construction; then cross-checked against f itself.
	residual := rationalZero
	if !remainder.IsZero() {
		if remainder.Degree() > 0 || polyOverFieldCoeffsDependOnVar(remainder, fieldVar) {
			return nil, nonlinearUndecided("internal: the remainder %v is not in k", remainder)
		}
		residual = getCoeffAtDegree(remainder, 0).Simplify()
	}
	hProper := normalizePolyOverFieldInput(hNum.Sub(hPoly.Mul(hDen)))
	if err := verifyNonlinearAssembly(fNum, fDen, gNum, gDen, logParts, specialLogs, residual, hProper, hDen, dg2Poly, D); err != nil {
		return nil, err
	}

	return &IntegrateNonlinearResult{
		GNum:         gNum,
		GDen:         gDen,
		LogParts:     allLogs,
		IsElementary: true,
		Residual:     residual,
	}, nil
}

// nonlinearEta returns Dt as a polynomial in t and checks deg(Dt) ≥ 2.
func nonlinearEta(D *DiffOperator, fieldVar string) (*PolyOverField, error) {
	dt := D.VarDeriv[fieldVar]
	if dt == nil || dt.IsZero() {
		return nil, nonlinearUndecided("%s is a constant of D, not a monomial", fieldVar)
	}
	eta, err := rationalToPolyOverFieldExact(dt, fieldVar)
	if err != nil {
		return nil, nonlinearUndecided("D(%s) = %v is not a polynomial in %s: %v", fieldVar, dt, fieldVar, err)
	}
	eta = normalizePolyOverFieldInput(eta)
	if polyOverFieldCoeffsDependOnVar(eta, fieldVar) {
		return nil, nonlinearUndecided("D(%s) = %v has coefficients depending on %s", fieldVar, dt, fieldVar)
	}
	if eta.Degree() < 2 {
		return nil, fmt.Errorf("IntegrateNonlinear: expected deg(D%s) >= 2, got D(%s) = %v", fieldVar, fieldVar, dt)
	}
	return eta, nil
}

// verifyNonlinearAssembly checks f - D(g) - residual = 0 exactly, with
// g = gNum/gDen + Σ residueLogs + Σ specialLogs, by differentiating every log part. When
// differentiateLogParts cannot expand a RootSum, D(Σ residueLogs) is replaced by what Theorem 5.6.1
// (i)-(ii) says it is, (proper part of h) + (polynomial part of D(g2)) — the latter computed
// exactly by logPartsDerivativePolynomialPart — and the rest of the identity is still checked
// exactly. Any mismatch is a decline.
func verifyNonlinearAssembly(fNum, fDen, gNum, gDen *PolyOverField, residueLogs, specialLogs []LogPart, residual *RationalFunc, hProperNum, hDen, dg2Poly *PolyOverField, D *DiffOperator) error {
	f, err := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen)
	if err != nil {
		return nonlinearUndecided("verification: f: %v", err)
	}
	g, err := polyOverFieldFracToRationalFuncMultivariate(gNum, gDen)
	if err != nil {
		return nonlinearUndecided("verification: g: %v", err)
	}
	rest := f.Sub(D.DerivRationalFunc(g)).Sub(residual)
	derivOf := func(logs []LogPart) (*RationalFunc, error) {
		n, d, err := differentiateLogParts(logs, D)
		if err != nil {
			return nil, err
		}
		return polyOverFieldFracToRationalFuncMultivariate(n, d)
	}
	ds, err := derivOf(specialLogs)
	if err != nil {
		return nonlinearUndecided("verification: D(special logs): %v", err)
	}
	rest = rest.Sub(ds)
	dr, err := derivOf(residueLogs)
	if err != nil {
		hp, herr := polyOverFieldFracToRationalFuncMultivariate(hProperNum, hDen)
		dp, derr := PolyOverFieldToRationalFuncMultivariate(dg2Poly)
		if herr != nil || derr != nil {
			return nonlinearUndecided("verification: D(log part) not expandable (%v) and Theorem 5.6.1 form not available", err)
		}
		dr = hp.Add(dp)
	}
	if diff := rest.Sub(dr).Simplify(); !diff.IsZero() {
		return nonlinearUndecided("internal: f - D(g) - %v = %v, not 0", residual, diff)
	}
	return nil
}

// nonlinearSpecialLogPart looks for constants c_i and special factors s_i of Dt with
// q2 - Σ c_i Ds_i/s_i ∈ k (Bronstein Theorem 5.7.2, printed p.165: with s ∈ S \ k known, the
// reduced remainder can be taken modulo the logarithmic derivatives of specials). Candidates are
// the special factors of Dt: SplitFactor's special part, factored over Q when its coefficients
// are rational and split into squarefree factors otherwise; each is kept only if s | Ds. The
// constants are found by Bronstein's ConstantSystem (Ch.7) and must satisfy Dc_i = 0.
//
// ok = false means nothing was found; it is NOT a proof (the search is not complete).
func nonlinearSpecialLogPart(q2, eta *PolyOverField, D *DiffOperator, fieldVar string, delta int) ([]LogPart, *PolyOverField, bool, error) {
	cands := nonlinearSpecialFactorsOfDt(eta, D, fieldVar)
	if len(cands) == 0 {
		return nil, nil, false, nil
	}
	logDerivs := make([]*PolyOverField, 0, len(cands))
	for _, s := range cands {
		ds, err := D.DerivPolyOverField(s)
		if err != nil {
			return nil, nil, false, nil
		}
		quo, rem, err := PolyDivide(ds, s)
		if err != nil || !normalizePolyOverFieldInput(rem).IsZero() {
			return nil, nil, false, nil
		}
		logDerivs = append(logDerivs, normalizePolyOverFieldInput(quo))
	}
	rows := delta - 1
	if q2.Degree() > rows {
		rows = q2.Degree()
	}
	for _, l := range logDerivs {
		if l.Degree() > rows {
			rows = l.Degree()
		}
	}
	A := NewRFMatrix(rows, len(cands))
	u := make([]*RationalFunc, rows)
	for j := 1; j <= rows; j++ {
		for i, l := range logDerivs {
			A.Set(j-1, i, getCoeffAtDegree(l, j))
		}
		u[j-1] = getCoeffAtDegree(q2, j)
	}
	sol, ok, err := SolveConstantSystem(A, u, D, nil)
	if err != nil || !ok || len(sol) != len(cands) {
		return nil, nil, false, nil
	}
	rest := q2
	var logs []LogPart
	for i, c := range sol {
		if c == nil || c.IsZero() {
			continue
		}
		c = c.Simplify()
		if !D.DerivRationalFunc(c).Simplify().IsZero() {
			return nil, nil, false, nil
		}
		rest = rest.Sub(logDerivs[i].Mul(NewPolyOverFieldConst(c)))
		logs = append(logs, LogPart{CoeffPoly: NewPolyOverFieldConst(c), ArgPoly: cands[i]})
	}
	rest = normalizePolyOverFieldInput(rest)
	if rest.Degree() > 0 || polyOverFieldCoeffsDependOnVar(rest, fieldVar) {
		return nil, nil, false, nil
	}
	return logs, rest, true, nil
}

// nonlinearSpecialFactorsOfDt returns pairwise distinct special polynomials (s | Ds, deg s ≥ 1)
// among the factors of Dt.
func nonlinearSpecialFactorsOfDt(eta *PolyOverField, D *DiffOperator, fieldVar string) []*PolyOverField {
	_, special, err := SplitFactor(eta, D)
	if err != nil || special == nil || special.Degree() < 1 {
		return nil
	}
	var pieces []*PolyOverField
	if nonlinearPolyHasRationalCoeffs(special) {
		if fs, ferr := FactorUnivariateQ(special); ferr == nil {
			pieces = fs
		}
	}
	if pieces == nil {
		sq, serr := Squarefree(special)
		if serr != nil {
			return nil
		}
		if len(sq) > 1 {
			pieces = sq[1:]
		}
	}
	var out []*PolyOverField
	for _, s := range pieces {
		s = normalizePolyOverFieldInput(s)
		if s.Degree() < 1 {
			continue
		}
		if m, _, merr := PolyMonic(s); merr == nil && m != nil {
			s = normalizePolyOverFieldInput(m)
		}
		dup := false
		for _, o := range out {
			if o.Sub(s).IsZero() {
				dup = true
				break
			}
		}
		if dup {
			continue
		}
		ds, derr := D.DerivPolyOverField(s)
		if derr != nil {
			continue
		}
		if _, rem, perr := PolyDivide(ds, s); perr != nil || !normalizePolyOverFieldInput(rem).IsZero() {
			continue
		}
		out = append(out, s)
	}
	return out
}

func nonlinearPolyHasRationalCoeffs(p *PolyOverField) bool {
	if p.Const != nil && !p.Const.IsZero() {
		if _, ok := rationalFuncAsRat(p.Const); !ok {
			return false
		}
	}
	for term := p.Head; term != nil; term = term.Next {
		if term.Coeff == nil || term.Coeff.IsZero() {
			continue
		}
		if _, ok := rationalFuncAsRat(term.Coeff); !ok {
			return false
		}
	}
	return true
}

// IntegrateNonlinearPolynomialResult holds the result of polynomial integration
// over a nonlinear monomial.
type IntegrateNonlinearPolynomialResult struct {
	Q            *PolyOverField // p - D(Q) = Remainder
	Remainder    *PolyOverField // in k when IsElementary (to be integrated in k by the caller)
	IsElementary bool           // true: Remainder ∈ k (Bronstein beta = 1)
}

// IntegrateNonlinearPolynomial reduces p ∈ k[t] over a monomial with deg(Dt) = δ ≥ 2:
// p = D(Q) + Remainder by PolynomialReduce (Bronstein Thm 5.4.1, p.141). When the remainder lies
// in k the result has IsElementary = true and the remainder is left to the caller (it is
// integrated in k). A remainder of degree in (0, δ) is non-elementary only under Corollary 5.11.1,
// which needs S^irr = ∅ (printed p.172); that is not certified, so it is a decline (an error
// wrapping ErrRischDEUndecided), never a negative (Ferratica-0y53q.3).
func IntegrateNonlinearPolynomial(p *PolyOverField, D *DiffOperator, fieldVar string) (*IntegrateNonlinearPolynomialResult, error) {
	p = normalizePolyOverFieldInput(p)

	if p.IsZero() {
		return &IntegrateNonlinearPolynomialResult{
			Q:            NewPolyOverFieldZero(),
			Remainder:    NewPolyOverFieldZero(),
			IsElementary: true,
		}, nil
	}
	if D == nil {
		return nil, nonlinearUndecided("no derivation")
	}
	eta, err := nonlinearEta(D, fieldVar)
	if err != nil {
		return nil, err
	}
	q, r := NewPolyOverFieldZero(), p
	if p.Degree() >= eta.Degree() {
		q, r, err = PolynomialReduce(p, func(poly *PolyOverField) (*PolyOverField, error) {
			return D.DerivPolyOverField(poly)
		})
		if err != nil {
			return nil, nonlinearUndecided("PolynomialReduce: %v", err)
		}
		q, r = normalizePolyOverFieldInput(q), normalizePolyOverFieldInput(r)
	}
	if !r.IsZero() && (r.Degree() > 0 || polyOverFieldCoeffsDependOnVar(r, fieldVar)) {
		return nil, nonlinearSpecialsUndecided("the reduced remainder %v has degree %d in (0, δ = %d); Corollary 5.11.1 needs S^irr = ∅, which is not certified", r, r.Degree(), eta.Degree())
	}
	return &IntegrateNonlinearPolynomialResult{Q: q, Remainder: r, IsElementary: true}, nil
}

// ================================================================================
// Helper Functions for Nonlinear Integration
// ================================================================================

// integratePolynomialDE solves Dq = c for polynomial c.
// This is a helper for the b=0 case in differential equations.
func integratePolynomialDE(c *PolyOverField, D *DiffOperator, fieldVar string) (*PolyOverField, error) {
	c = normalizePolyOverFieldInput(c)

	if c.IsZero() {
		return NewPolyOverFieldZero(), nil
	}

	// Get monomial info
	info, err := AnalyzeMonomial(D, fieldVar)
	if err != nil {
		return nil, err
	}

	// For the equation Dq = c, we need to find q such that its derivative is c
	// This depends on the monomial type

	switch info.Type {
	case MonomialTypePrimitive:
		// For primitive monomial: Dt ∈ k
		// D(q) = dq/dt * Dt, so dq/dt = c/Dt
		// Integrate c/Dt with respect to t
		return integratePrimitiveDE(c, D, fieldVar)

	case MonomialTypeHyperexponential:
		// For hyperexp: Dt = λt
		// More complex - use coefficient matching
		return integrateHyperexpDE(c, D, fieldVar)

	case MonomialTypeHypertangent:
		// For hypertan: Dt = λ(t²+1)
		// Use the hypertangent polynomial integration
		return integrateHypertanDE(c, D, fieldVar)

	case MonomialTypeNonlinear:
		// For nonlinear: Dt = η(t) with deg(η) ≥ 2
		// Use coefficient matching with PolynomialReduce
		return integrateNonlinearDE(c, D)

	default:
		return nil, fmt.Errorf("integratePolynomialDE: unknown monomial type")
	}
}

// integratePrimitiveDE solves Dq = c for primitive monomial.
//
// For primitive: Dt = η ∈ k (constant in t)
// D(q) = ∂q/∂t * Dt + terms from coefficients
// For q = Σ q_i * t^i: D(q_i*t^i) = D(q_i)*t^i + q_i*i*η*t^(i-1)
//
// When D(q_i) = 0 (q_i constant in base variable): ∫c_i*t^i = (c_i/((i+1)*η))*t^{i+1}
// When D(q_i) ≠ 0: q_i must satisfy D(q_i) + (i+1)*η*q_i = c_i, which is a RischDE.
func integratePrimitiveDE(c *PolyOverField, D *DiffOperator, fieldVar string) (*PolyOverField, error) {
	c = normalizePolyOverFieldInput(c)
	if c.IsZero() {
		return NewPolyOverFieldZero(), nil
	}

	// Solve D(q) = c directly in k[t] via the polynomial Risch DE solver.
	rdeResult, err := RischDEPoly(NewPolyOverFieldZero(), c, D, fieldVar)
	if err != nil {
		return nil, fmt.Errorf("integratePrimitiveDE: RischDEPoly failed: %w", err)
	}
	if rdeResult == nil || !rdeResult.HasSolution || rdeResult.Y == nil {
		return nil, ErrNoPolynomialSolution
	}

	// Defensive verification: avoid returning a silent wrong antiderivative.
	qRF, err := polyOverFieldToRationalFuncMultivariate(rdeResult.Y)
	if err != nil {
		return nil, fmt.Errorf("integratePrimitiveDE: could not convert solution: %w", err)
	}
	cRF, err := polyOverFieldToRationalFuncMultivariate(c)
	if err != nil {
		return nil, fmt.Errorf("integratePrimitiveDE: could not convert rhs: %w", err)
	}
	if !D.DerivRationalFunc(qRF).Sub(cRF).Simplify().IsZero() {
		return nil, fmt.Errorf("integratePrimitiveDE: verification failed")
	}

	return rdeResult.Y, nil
}

// integrateHyperexpDE solves Dq = c for hyperexponential monomial.
// Delegates to the polynomial Risch DE solver and verifies the result.
func integrateHyperexpDE(c *PolyOverField, D *DiffOperator, fieldVar string) (*PolyOverField, error) {
	c = normalizePolyOverFieldInput(c)
	if c.IsZero() {
		return NewPolyOverFieldZero(), nil
	}

	// Solve D(q) = c directly via the polynomial Risch DE solver.
	rdeResult, err := RischDEPoly(NewPolyOverFieldZero(), c, D, fieldVar)
	if err != nil {
		return nil, fmt.Errorf("integrateHyperexpDE: RischDEPoly failed: %w", err)
	}
	if rdeResult == nil || !rdeResult.HasSolution || rdeResult.Y == nil {
		return nil, ErrNoPolynomialSolution
	}

	// Defensive verification: D(q) must equal c.
	qRF, err := polyOverFieldToRationalFuncMultivariate(rdeResult.Y)
	if err != nil {
		return nil, fmt.Errorf("integrateHyperexpDE: could not convert solution: %w", err)
	}
	cRF, err := polyOverFieldToRationalFuncMultivariate(c)
	if err != nil {
		return nil, fmt.Errorf("integrateHyperexpDE: could not convert rhs: %w", err)
	}
	if !D.DerivRationalFunc(qRF).Sub(cRF).Simplify().IsZero() {
		return nil, fmt.Errorf("integrateHyperexpDE: verification failed")
	}

	return rdeResult.Y, nil
}

// integrateHypertanDE solves Dq = c for hypertangent monomial.
func integrateHypertanDE(c *PolyOverField, D *DiffOperator, fieldVar string) (*PolyOverField, error) {
	c = normalizePolyOverFieldInput(c)
	if c.IsZero() {
		return NewPolyOverFieldZero(), nil
	}

	verifySolution := func(q *PolyOverField) error {
		qRF, err := polyOverFieldToRationalFuncMultivariate(q)
		if err != nil {
			return fmt.Errorf("could not convert solution: %w", err)
		}
		cRF, err := polyOverFieldToRationalFuncMultivariate(c)
		if err != nil {
			return fmt.Errorf("could not convert rhs: %w", err)
		}
		if !D.DerivRationalFunc(qRF).Sub(cRF).Simplify().IsZero() {
			return fmt.Errorf("verification failed")
		}
		return nil
	}

	// First try the dedicated hypertangent polynomial integrator.
	htResult, htErr := IntegrateHypertangentPolynomial(c, D, fieldVar)
	if htErr == nil && htResult != nil && htResult.Q != nil {
		if err := verifySolution(htResult.Q); err == nil {
			return htResult.Q, nil
		}
	}

	// Fall back to the general polynomial Risch DE solver.
	rdeResult, rdeErr := RischDEPoly(NewPolyOverFieldZero(), c, D, fieldVar)
	if rdeErr != nil {
		return nil, fmt.Errorf("integrateHypertanDE: no polynomial solution (hypertan=%v, RischDEPoly=%v)", htErr, rdeErr)
	}
	if rdeResult == nil || !rdeResult.HasSolution || rdeResult.Y == nil {
		return nil, fmt.Errorf("integrateHypertanDE evaluate constraints: %w", ErrNoPolynomialSolution)
	}
	if err := verifySolution(rdeResult.Y); err != nil {
		return nil, fmt.Errorf("integrateHypertanDE: %w", err)
	}

	return rdeResult.Y, nil
}

// integrateNonlinearDE solves Dq = c for nonlinear monomial.
func integrateNonlinearDE(c *PolyOverField, D *DiffOperator) (*PolyOverField, error) {
	// Use PolynomialReduce
	derivFunc := func(p *PolyOverField) (*PolyOverField, error) {
		return D.DerivPolyOverField(p)
	}

	q, r, err := PolynomialReduce(c, derivFunc)
	if err != nil {
		return nil, err
	}

	// If there's a non-zero remainder, the reduction did not yield D(q) = c.
	// Returning q here would give callers a wrong antiderivative.
	if !r.IsZero() {
		return nil, fmt.Errorf("integrateNonlinearDE: non-zero remainder, no polynomial solution")
	}

	return q, nil
}

// getCoefficientForNonlinear extracts the coefficient of t^exp from a polynomial.
// This is used internally for nonlinear integration.
func getCoefficientForNonlinear(p *PolyOverField, exp int) *RationalFunc {
	if p == nil {
		return rationalZero
	}

	if exp == 0 {
		if p.Const != nil {
			return p.Const
		}
		return rationalZero
	}

	for t := p.Head; t != nil; t = t.Next {
		if t.Exp == exp {
			return t.Coeff
		}
	}

	return rationalZero
}
