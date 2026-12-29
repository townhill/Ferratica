package polynomial

import (
	"errors"
	"fmt"
	"sort"
)

// Finishing the continuation tuples of PolyRischDENoCancel2 and PolyRischDENoCancel3
// (Ferratica-rjcsr.1, rjcsr.2).
//
// Source: Bronstein, Symbolic Integration I (2nd ed.), Chapter 6 (Bronstein/Images/Chapter 6/):
//   - p.209 (page_225.png): PolyRischDENoCancel2 ends, when m = 0 and deg(b) = 0, with the tuple
//     (h, b0, c0); every solution of degree <= n is h + y with y IN k solving Dy + b0 y = c0, "a
//     Risch differential equation of type (6.1) over k".
//   - p.210 (page_226.png): PolyRischDENoCancel3 ends, when u = m λ(t) + lc(b) = 0, with the tuple
//     (h, m, c̄); every solution is h + y with y ∈ k[t] of degree <= m solving Dy + by = c̄.
//   - p.211 (page_227.png) §6.6: this is cancellation case 2 (δ(t) >= 2, deg(b) = δ(t) - 1,
//     deg(q) = -lc(b)/λ(t)); Example 6.5.3 / 6.6.1 (pp.211, 216) is the worked hypertangent one.
//   - p.214-215 (page_230.png, page_231.png): for a hypertangent t (Dt = η(t²+1)) the case is
//     b = b0 - nηt and PolyRischDECancelTan solves it; for a general nonlinear monomial "there is
//     no general algorithm".
//
// Before this file, NoCancel2's tuple was treated as a solution with Q = nil (read as y = 0)
// and NoCancel3's m and c̄ were dropped. Dt = 1 + t² over Q(x), Dy + y = t² + t + x + 2 returned
// y = 0 with HasSolution = true; the correct y is t + x.
//
// Every sub-problem returns one of three decisions. "Undecided" is never turned into "no
// solution" (CLAUDE.md: declining is not a proof); the public entry points surface it as an
// error wrapping ErrRischDEUndecided.

// ErrRischDEUndecided reports a Risch differential equation (or a sub-problem of one) that the
// solver could neither solve nor prove unsolvable. Callers must propagate it (errors.Is) and
// must never read it as "no solution".
var ErrRischDEUndecided = errors.New("Risch differential equation not decided")

func rdeUndecidedError(format string, args ...any) error {
	return fmt.Errorf("%w: "+format, append([]any{ErrRischDEUndecided}, args...)...)
}

// undecidedTopLevelResult maps a top-level Integrate error that wraps ErrRischDEUndecided to the
// repository's UNDECIDED encoding: IsElementary = false with no NonElementaryPart, no
// NonElementaryReason and no integrated structure, which classifyIntegrationOutcome reports as
// unsupported (printed as UndecidedIntegralText), never as non_elementary. Inside the core an
// undecided step stays an error so that no caller can read it as "no solution"; only the request's
// top-level call converts it, so that the special-function and heuristic routes that follow the
// exact core still run instead of the request ending in a hard error (Ferratica-no1e4).
func undecidedTopLevelResult(err error) (*IntegrationResult, bool) {
	if err == nil || !errors.Is(err, ErrRischDEUndecided) {
		return nil, false
	}
	return undecidedCoreResult(), true
}

func undecidedCoreResult() *IntegrationResult {
	return &IntegrationResult{
		RationalPartNum: NewPolyOverFieldZero(),
		RationalPartDen: NewPolyOverFieldConst(rationalOne),
		IsElementary:    false,
	}
}

// errCoreTermDeclined marks a term the exact core could not finish for a reason other than an undecided
// Risch equation (hyperexpTermDeclined). It is a decline, never a proof.
var errCoreTermDeclined = errors.New("the exact core declined a term")

// outermostCoreDeclineResult is undecidedTopLevelResult for errCoreTermDeclined, on the outermost request only.
// There the decline used to end the request with "integration error" (casbench H 417, 419), although the
// routes after the core had not run. A nested request keeps the error: a route that tried a substituted or
// by-parts integrand reads it as "this attempt failed" and the next route in the outer list runs. Converting
// it there as well lets the nested request run its whole cascade first, which changed which route answers
// (a+i*a*tan(c+d*x))^m*(f-i*f*tan(c+d*x))^n (derivative-divides in 20 s, where the tangent-image route
// answers in 12 s). CLAUDE.md section 7: this keeps the nested behaviour as it was; treating every such
// decline as undecided at every depth is the uniform rule, and needs a RUBI run to judge.
func outermostCoreDeclineResult(err error, outermost bool) (*IntegrationResult, bool) {
	if err == nil || !outermost || !errors.Is(err, errCoreTermDeclined) {
		return nil, false
	}
	return undecidedTopLevelResult(fmt.Errorf("%w: %w", ErrRischDEUndecided, err))
}

type rdeDecision int

const (
	rdeUndecided rdeDecision = iota
	rdeSolved
	rdeDecidedNoSolution
)

// solveRDEInCoefficientField solves Dy + b0 y = c0 for y IN k, the coefficient field below
// fieldVar (Bronstein p.209 and PolyRischDECancelTan's n = 0 step, p.215).
//
// It decides the equation completely in two cases:
//   - k is a field of constants (no generator of k has a nonzero derivative): then Dy = 0 for
//     every y ∈ k, so y = c0/b0 when b0 ≠ 0, and there is no solution when b0 = 0 ≠ c0;
//   - k = C(x) with Dx = 1 and C generated over Q by free parameters (decideRischDEBaseCase).
//
// Otherwise it runs the Chapter 6 driver over k (rischDEChapter6), and failing a decision there it
// asks RischDEInKRecursiveWithField for a solution and accepts one only after an exact check; a
// failure there is UNDECIDED, because that solver is not a decision procedure (its denominator
// prediction and re-entrancy guard can both miss solutions).
//
// The third result is the certificate of a decided "no solution" (nil otherwise): Chapter 6's
// own, or the field-of-constants test below.
func solveRDEInCoefficientField(b0, c0 *RationalFunc, D *DiffOperator, fieldVar string, field *DifferentialField) (*RationalFunc, rdeDecision, *NoSolutionCertificate, error) {
	if b0 == nil {
		b0 = rationalZero
	}
	if c0 == nil || c0.IsZero() {
		return rationalZero, rdeSolved, nil, nil
	}
	b0 = b0.Simplify()
	c0 = c0.Simplify()

	subD, subField, err := cancelCaseSubfieldContext(D, field, fieldVar, b0, c0)
	if err != nil {
		return nil, rdeUndecided, nil, err
	}

	verify := func(y *RationalFunc) bool {
		if y == nil {
			return false
		}
		residual := subD.DerivRationalFunc(y).Add(b0.Mul(y)).Sub(c0).Simplify()
		if residual.IsZero() {
			return true
		}
		return subField != nil && IsZeroInField(residual, subField)
	}

	nonconstant := make([]string, 0, 2)
	for v, dv := range subD.VarDeriv {
		if dv != nil && !dv.IsZero() {
			nonconstant = append(nonconstant, v)
		}
	}
	sort.Strings(nonconstant)

	// k is a field of constants.
	if len(nonconstant) == 0 {
		if b0.IsZero() {
			return nil, rdeDecidedNoSolution, constantFieldCertificate(c0), nil
		}
		y := c0.Div(b0).Simplify()
		if !verify(y) {
			return nil, rdeUndecided, nil, fmt.Errorf("solveRDEInCoefficientField: c0/b0 = %v fails Dy + b0 y = c0 over a constant field", y)
		}
		return y, rdeSolved, nil, nil
	}

	// k = C(x), Dx = 1.
	if len(nonconstant) == 1 {
		x := nonconstant[0]
		if subD.VarDeriv[x].IsOne() && rdeBaseCaseCoefficientsArePure(x, subD, subField, b0, c0) {
			y, decision, cert, err := decideRischDEBaseCaseCert(b0, c0, x, subD)
			if err != nil {
				return nil, rdeUndecided, nil, err
			}
			if decision == rdeSolved && !verify(y) {
				return nil, rdeUndecided, nil, fmt.Errorf("solveRDEInCoefficientField: base-case solution %v fails Dy + b0 y = c0", y)
			}
			if decision != rdeUndecided {
				return y, decision, cert, nil
			}
		}
	}

	// General tower: the Chapter 6 driver over k (rde_driver.go, Ferratica-rjcsr.3), whose
	// negatives are proofs.
	if k, _, kErr := newRDECoeffField(D, field, fieldVar, 0); kErr == nil && !k.constant {
		y, decision, _, cert, err := k.solveRDE(b0, c0)
		if err != nil && errors.Is(err, errRischDEAlgebraicCoefficientField) {
			return nil, rdeUndecided, nil, err
		}
		switch {
		case decision == rdeSolved && verify(y):
			return y.Simplify(), rdeSolved, nil, nil
		case decision == rdeDecidedNoSolution:
			return nil, rdeDecidedNoSolution, cert, nil
		}
	}

	// Otherwise accept only a verified solution.
	y, hasSol, err := RischDEInKRecursiveWithField(b0, c0, subD, subField, 0)
	if err != nil {
		return nil, rdeUndecided, nil, err
	}
	if hasSol && verify(y) {
		return y.Simplify(), rdeSolved, nil, nil
	}
	return nil, rdeUndecided, nil, nil
}

// rdeBaseCaseCoefficientsArePure reports whether every variable of the coefficients other than x
// is a free parameter: absent from the derivation and not an algebraic constant. Over such a
// constant field C = Q(params), RationalFunc arithmetic is exact field arithmetic, which
// decideRischDEBaseCase relies on for its gcds and its linear system. Algebraic constants
// (registered in the derivation with D = 0) would need reduction modulo their minimal
// polynomials, so they are left to the general solver.
func rdeBaseCaseCoefficientsArePure(x string, D *DiffOperator, field *DifferentialField, coeffs ...*RationalFunc) bool {
	for _, r := range coeffs {
		if r == nil {
			continue
		}
		for _, p := range []*PolyMV{r.Num, r.Den} {
			for _, v := range collectPolyVariables(p) {
				if v == x {
					continue
				}
				if D != nil {
					if _, ok := D.VarDeriv[v]; ok {
						return false
					}
					if D.ConstantVars != nil && D.ConstantVars[v] {
						return false
					}
				}
				if field != nil && (field.GetExtension(v) != nil || field.GetAlgebraicConstant(v) != nil) {
					return false
				}
			}
		}
	}
	return true
}

// decideRischDEBaseCase decides Dy + f y = g for y ∈ C(x), D = d/dx, C = Q(params), by the
// algorithm of Bronstein Ch.6 specialized to the base case, where every polynomial is normal
// (there are no special polynomials, so k⟨x⟩ = k[x]):
//
//  1. WeakNormalizer (p.183, page_199.png): q_w = ∏ p^{n_p} over the simple-pole factors p of
//     den(f) whose residue is a positive integer n_p; f̄ = f - Dq_w/q_w, ḡ = q_w g, and
//     Dy + fy = g ⟺ Dz + f̄z = ḡ with z = q_w y.
//  2. RdeNormalDenominator (p.185, page_201.png; Theorem 6.1.2 and Corollary 6.1.1, pp.184-185):
//     either e_n ∤ d_n h² (no solution in C(x)), or every solution is z = q/h with q ∈ C[x]
//     solving a Dq + b q = c, a = d_n h, b = d_n h f̄ - d_n Dh, c = d_n h² ḡ.
//  3. RdeBoundDegreeBase (p.199, page_215.png; Corollary 6.3.1): deg(q) <= n.
//  4. The equation is C-linear in the n+1 coefficients of q (solveConstantBaseRDEByCoefficients,
//     which already reports a proved inconsistency separately from "not settled").
//
// The residues in step 1 are read in Q[x]/(p) for each irreducible factor p of d1: the residue of
// f at a root α of p is a(α)/d1'(α) (the book's a/d1), and it is a rational integer for one root
// iff it is the same integer for every conjugate, i.e. iff a·d1'^{-1} mod p is that integer.
// This needs a CERTIFIED factorization of d1 over Q; when d1 has parametric coefficients or the
// factorization is not certified the function returns rdeUndecided.
func decideRischDEBaseCase(f, g *RationalFunc, x string, D *DiffOperator) (*RationalFunc, rdeDecision, error) {
	y, decision, _, err := decideRischDEBaseCaseCert(f, g, x, D)
	return y, decision, err
}

// decideRischDEBaseCaseCert is decideRischDEBaseCase with the certificate of a decided "no
// solution": Corollary 6.1.1(ii) (p.185), the degree bound (p.199) or the coefficient system.
func decideRischDEBaseCaseCert(f, g *RationalFunc, x string, D *DiffOperator) (*RationalFunc, rdeDecision, *NoSolutionCertificate, error) {
	if g == nil || g.IsZero() {
		return rationalZero, rdeSolved, nil, nil
	}
	if f == nil {
		f = rationalZero
	}
	f = f.Simplify()
	g = g.Simplify()
	one := NewPolyOverFieldConst(rationalOne)

	// Step 1: weak normalizer.
	qw := one
	if !f.IsZero() {
		fNum := convertPolyMVToPolyOverField(f.Num, x)
		fDen := convertPolyMVToPolyOverField(f.Den, x)
		if fDen.Degree() > 0 {
			// The base case is entered only when rdeBaseCaseCoefficientsArePure holds (no algebraic
			// constants), so plain arithmetic is exact here: nil field.
			d1, err := rdeSimplePoleFactor(fDen, nil)
			if err != nil {
				return nil, rdeUndecided, nil, err
			}
			if d1.Degree() > 0 {
				w, decided, err := rdeBaseWeakNormalizer(fNum, fDen, d1)
				if err != nil {
					return nil, rdeUndecided, nil, err
				}
				if !decided {
					return nil, rdeUndecided, nil, nil
				}
				qw = w
			}
		}
	}
	qwRF, err := PolyOverFieldToRationalFuncMultivariate(qw)
	if err != nil {
		return nil, rdeUndecided, nil, err
	}
	fBar := f
	if qw.Degree() > 0 {
		qwPrime, err := qw.Differentiate()
		if err != nil {
			return nil, rdeUndecided, nil, err
		}
		qwPrimeRF, err := PolyOverFieldToRationalFuncMultivariate(qwPrime)
		if err != nil {
			return nil, rdeUndecided, nil, err
		}
		fBar = f.Sub(qwPrimeRF.Div(qwRF)).Simplify()
	}
	gBar := g.Mul(qwRF).Simplify()

	// Step 2: normal denominator.
	dn := convertPolyMVToPolyOverField(fBar.Den, x)
	en := convertPolyMVToPolyOverField(gBar.Den, x)
	p, err := PolyGCD(dn, en)
	if err != nil {
		return nil, rdeUndecided, nil, err
	}
	enPrime, err := en.Differentiate()
	if err != nil {
		return nil, rdeUndecided, nil, err
	}
	pPrime, err := p.Differentiate()
	if err != nil {
		return nil, rdeUndecided, nil, err
	}
	hNum, err := PolyGCD(en, enPrime)
	if err != nil {
		return nil, rdeUndecided, nil, err
	}
	hDen, err := PolyGCD(p, pPrime)
	if err != nil {
		return nil, rdeUndecided, nil, err
	}
	h, rem, err := PolyDivide(hNum, hDen)
	if err != nil {
		return nil, rdeUndecided, nil, err
	}
	if !rem.IsZero() {
		return nil, rdeUndecided, nil, fmt.Errorf("decideRischDEBaseCase: gcd(p, p') does not divide gcd(e_n, e_n')")
	}
	dnh2 := dn.Mul(h).Mul(h)
	if en.Degree() > 0 {
		_, rem, err = PolyDivide(dnh2, en)
		if err != nil {
			return nil, rdeUndecided, nil, err
		}
		if !rem.IsZero() {
			// Corollary 6.1.1 (ii): e_n ∤ d_n h², so there is no solution in C(x).
			return nil, rdeDecidedNoSolution, newNoSolution("RdeNormalDenominator (Bronstein p.185)", "Corollary 6.1.1(ii), p.185",
				"e_n = %s does not divide d_n*h^2 = %s", certValue(en), certValue(dnh2)), nil
		}
	}
	hPrime, err := h.Differentiate()
	if err != nil {
		return nil, rdeUndecided, nil, err
	}
	dnRF, err := PolyOverFieldToRationalFuncMultivariate(dn)
	if err != nil {
		return nil, rdeUndecided, nil, err
	}
	hRF, err := PolyOverFieldToRationalFuncMultivariate(h)
	if err != nil {
		return nil, rdeUndecided, nil, err
	}
	hPrimeRF, err := PolyOverFieldToRationalFuncMultivariate(hPrime)
	if err != nil {
		return nil, rdeUndecided, nil, err
	}
	A := dn.Mul(h)
	B := rischDERationalFuncToPolyOverField(dnRF.Mul(hRF).Mul(fBar).Sub(dnRF.Mul(hPrimeRF)).Simplify(), x)
	C := rischDERationalFuncToPolyOverField(dnRF.Mul(hRF).Mul(hRF).Mul(gBar).Simplify(), x)
	if B == nil || C == nil {
		return nil, rdeUndecided, nil, fmt.Errorf("decideRischDEBaseCase: normal-denominator coefficients are not polynomial in %s", x)
	}
	A = normalizePolyOverFieldInput(A)
	B = normalizePolyOverFieldInput(B)
	C = normalizePolyOverFieldInput(C)

	// Step 3: degree bound.
	bound := RdeBoundDegreeBase(A, B, C)
	if bound.NoSolution {
		return nil, rdeDecidedNoSolution, newNoSolution("RdeBoundDegreeBase (Bronstein p.199)",
			"page not in the map: RdeBoundDegreeBase reports no solution when a = d_n*h is zero",
			"a = %s", certValue(A)), nil
	}

	// Step 4: the C-linear coefficient system.
	q, hasSolution, decided := solveConstantBaseRDEByCoefficients(A, B, C, x, bound.Bound)
	if !decided {
		return nil, rdeUndecided, nil, nil
	}
	if !hasSolution {
		return nil, rdeDecidedNoSolution, coefficientSystemCertificate("Corollary 6.3.1, p.199", bound.Bound), nil
	}
	qRF, err := PolyOverFieldToRationalFuncMultivariate(q)
	if err != nil {
		return nil, rdeUndecided, nil, err
	}
	y := qRF.Div(hRF.Mul(qwRF)).Simplify()
	residual := D.DerivRationalFunc(y).Add(f.Mul(y)).Sub(g).Simplify()
	if !residual.IsZero() {
		return nil, rdeUndecided, nil, fmt.Errorf("decideRischDEBaseCase: candidate %v fails Dy + (%v)y = %v", y, f, g)
	}
	return y, rdeSolved, nil, nil
}

// rdeSimplePoleFactor returns d1, the product of the irreducible factors of d that occur with
// multiplicity exactly one (WeakNormalizer, p.183: g = gcd(d, d'), d* = d/g, d1 = d*/gcd(d*, g)).
func rdeSimplePoleFactor(d *PolyOverField, field *DifferentialField) (*PolyOverField, error) {
	// review 2026-10-29: reduce modulo the algebraic-constant relation; unreduced residuals
	// produced a false NoSolution (gcd(d, d') missed (x-c) for d = x^2-2cx+2, c^2 = 2).
	d, err := noCancelReduce(d, field)
	if err != nil {
		return nil, err
	}
	dPrime, err := d.Differentiate()
	if err != nil {
		return nil, err
	}
	if dPrime, err = noCancelReduce(dPrime, field); err != nil {
		return nil, err
	}
	g, err := rdeNDGCD(d, dPrime, field)
	if err != nil {
		return nil, err
	}
	dStar, rem, err := rdeNDDivide(d, g, field)
	if err != nil {
		return nil, err
	}
	if rem, err = noCancelReduce(rem, field); err != nil {
		return nil, err
	}
	if !rem.IsZero() {
		return nil, fmt.Errorf("rdeSimplePoleFactor: gcd(d, d') does not divide d")
	}
	gg, err := rdeNDGCD(dStar, g, field)
	if err != nil {
		return nil, err
	}
	d1, rem, err := rdeNDDivide(dStar, gg, field)
	if err != nil {
		return nil, err
	}
	if rem, err = noCancelReduce(rem, field); err != nil {
		return nil, err
	}
	if !rem.IsZero() {
		return nil, fmt.Errorf("rdeSimplePoleFactor: gcd(d*, g) does not divide d*")
	}
	return normalizePolyOverFieldInput(d1), nil
}

// rdeBaseWeakNormalizer is WeakNormalizer (p.183) for D = d/dx, given the simple-pole factor d1
// of den(f). It returns decided = false when d1 is not over Q or its factorization over Q is not
// certified complete.
func rdeBaseWeakNormalizer(fNum, fDen, d1 *PolyOverField) (*PolyOverField, bool, error) {
	if !polyOverFieldHasRationalCoefficients(d1) {
		return nil, false, nil
	}
	polyMod := func(a, m *PolyOverField) (*PolyOverField, error) {
		_, r, err := PolyDivide(a, m)
		if err != nil {
			return nil, err
		}
		return normalizePolyOverFieldInput(r), nil
	}
	// (a, b) <- ExtendedEuclidean(den(f)/d1, d1, num(f)): a ≡ num(f)·(den(f)/d1)^{-1} (mod d1).
	cof, rem, err := PolyDivide(fDen, d1)
	if err != nil {
		return nil, false, err
	}
	if !rem.IsZero() {
		return nil, false, fmt.Errorf("rdeBaseWeakNormalizer: d1 does not divide den(f)")
	}
	cofMod, err := polyMod(cof, d1)
	if err != nil {
		return nil, false, err
	}
	cofInv, err := PolyModInverse(cofMod, d1)
	if err != nil {
		return nil, false, err
	}
	a, err := polyMod(fNum.Mul(cofInv), d1)
	if err != nil {
		return nil, false, err
	}
	d1Prime, err := d1.Differentiate()
	if err != nil {
		return nil, false, err
	}

	factors, certified, err := FactorUnivariateQCertified(d1)
	if err != nil || !certified {
		return nil, false, nil
	}
	qw := NewPolyOverFieldConst(rationalOne)
	seen := map[string]bool{}
	for _, p := range factors {
		p = normalizePolyOverFieldInput(p)
		if p.IsZero() || p.Degree() <= 0 {
			continue
		}
		key := p.String()
		if seen[key] {
			continue
		}
		seen[key] = true
		dpMod, err := polyMod(d1Prime, p)
		if err != nil {
			return nil, false, err
		}
		dpInv, err := PolyModInverse(dpMod, p)
		if err != nil {
			return nil, false, err
		}
		rho, err := polyMod(a.Mul(dpInv), p)
		if err != nil {
			return nil, false, err
		}
		if rho.Degree() > 0 {
			continue // the residue is not in Q, so not a positive integer
		}
		r, ok := rationalFuncAsRat(rho.LeadingCoeff().Simplify())
		if !ok || !r.IsInt() || r.Sign() <= 0 || !r.Num().IsInt64() {
			continue
		}
		for i := int64(0); i < r.Num().Int64(); i++ {
			qw = qw.Mul(p)
		}
	}
	return normalizePolyOverFieldInput(qw), true, nil
}

func polyOverFieldHasRationalCoefficients(p *PolyOverField) bool {
	p = normalizePolyOverFieldInput(p)
	if p.Const != nil && !p.Const.IsZero() {
		if _, ok := rationalFuncAsRat(p.Const.Simplify()); !ok {
			return false
		}
	}
	for term := p.Head; term != nil; term = term.Next {
		if term.Coeff == nil {
			continue
		}
		if _, ok := rationalFuncAsRat(term.Coeff.Simplify()); !ok {
			return false
		}
	}
	return true
}

// solveNoCancel3Continuation finishes PolyRischDENoCancel3's tuple: it solves Dy + by = c̄ for
// y ∈ k[t] with deg(y) <= m, where m = -lc(b)/λ(t) (the resonant case, p.211 case 2).
//
// Hypertangent t (Dt = η(t²+1)): then λ(t) = η and b = b0 - mηt, which is exactly the input of
// PolyRischDECancelTan(b0, c̄, D, m) (p.215). Any other monomial with δ(t) >= 2 has no general
// algorithm (p.214); the existing cancellation solvers are tried for a VERIFIED solution and the
// equation is otherwise undecided.
//
// The third result is the certificate of a decided "no solution" (nil otherwise).
func solveNoCancel3Continuation(b, cBar *PolyOverField, m int, D *DiffOperator, fieldVar string, field *DifferentialField) (*PolyOverField, rdeDecision, *NoSolutionCertificate, error) {
	b = normalizePolyOverFieldInput(b)
	cBar = normalizePolyOverFieldInput(cBar)
	if cBar.IsZero() {
		return NewPolyOverFieldZero(), rdeSolved, nil, nil
	}
	if m < 0 {
		return nil, rdeDecidedNoSolution, newNoSolution("PolyRischDENoCancel3 (Bronstein p.210)",
			"page not in the map: the continuation degree bound m of the tuple (h, m, c-bar)",
			"m = %d < 0 and c-bar = %s != 0", m, certValue(cBar)), nil
	}

	var info *MonomialInfo
	var err error
	if field != nil {
		info, err = AnalyzeMonomialWithField(D, fieldVar, field)
	} else {
		info, err = AnalyzeMonomial(D, fieldVar)
	}
	if err != nil {
		return nil, rdeUndecided, nil, err
	}

	verified := func(y *PolyOverField) bool {
		if y == nil || y.Degree() > m {
			return false
		}
		ok, verr := VerifyRischDESolutionWithField(y, b, cBar, D, field)
		return verr == nil && ok
	}

	if info.Type == MonomialTypeHypertangent && !info.IsHyperbolic && info.Lambda != nil && !info.Lambda.IsZero() {
		eta := info.Lambda
		b0 := getCoeffAtDegree(b, 0)
		if b0 == nil {
			b0 = rationalZero
		}
		want := NewPolyOverFieldConst(b0).Sub(NewPolyOverFieldMonomial(fieldVar, NewRationalFuncFromInt(m).Mul(eta).Simplify(), 1))
		if !normalizePolyOverFieldInput(b.Sub(want)).IsZero() {
			return nil, rdeUndecided, nil, fmt.Errorf("solveNoCancel3Continuation: b = %v is not b0 - %d*eta*t (eta = %v)", b, m, eta)
		}
		y, decision, cert, err := polyRischDECancelTanDecideCert(b0, cBar, D, fieldVar, m, field)
		if err != nil {
			return nil, rdeUndecided, nil, err
		}
		if decision == rdeSolved {
			if !verified(y) {
				return nil, rdeUndecided, nil, fmt.Errorf("solveNoCancel3Continuation: PolyRischDECancelTan candidate %v fails Dy + (%v)y = %v", y, b, cBar)
			}
			return y, rdeSolved, nil, nil
		}
		if decision == rdeDecidedNoSolution {
			return nil, rdeDecidedNoSolution, cert, nil
		}
		// Undecided: a verified solution from the constant-coefficient solver is still a solution.
		if y, ok, err := solveHypertangentCancelConstCoeffWithField(b, cBar, D, fieldVar, m, field); err == nil && ok && verified(y) {
			return y, rdeSolved, nil, nil
		}
		return nil, rdeUndecided, nil, nil
	}

	// Other δ(t) >= 2 monomials (nonlinear, hyperbolic tangent): no general algorithm (p.214).
	if res, err := PolyRischDECancelWithField(b, cBar, D, fieldVar, m, field); err == nil && res != nil && res.HasSolution && verified(res.Q) {
		return normalizePolyOverFieldInput(res.Q), rdeSolved, nil, nil
	}
	return nil, rdeUndecided, nil, nil
}

// polyRischDECancelTanDecide is PolyRischDECancelTan (Bronstein p.215, page_231.png) with a
// three-way result. Given b0 ∈ k, c ∈ k[t], Dt = η(t²+1), it solves Dq + (b0 - nηt)q = c for
// q ∈ k[t] with deg(q) <= n.
//
// Decided negatives are returned only where they are proofs independent of any choice made by a
// sub-solver: n < 0 with c ≠ 0, n = 0 with c ∉ k, and n = 0 with the Risch DE in k decided
// unsolvable, and (6.28) itself proved unsolvable by Chapter 8 (solveHypertangentCancelUVInK;
// a failed search there is UNDECIDED, Ferratica-nesgr); and when (6.28) has several solutions in k
// (its homogeneous system has a nonzero solution) the book's recursion on ONE chosen (u, v) can
// fail although another choice succeeds, so a negative below a coupled step is also UNDECIDED.
func polyRischDECancelTanDecide(b0 *RationalFunc, c *PolyOverField, D *DiffOperator, fieldVar string, n int, field *DifferentialField) (*PolyOverField, rdeDecision, error) {
	q, decision, _, err := polyRischDECancelTanDecideCert(b0, c, D, fieldVar, n, field)
	return q, decision, err
}

// polyRischDECancelTanDecideCert is polyRischDECancelTanDecide with the certificate of a decided
// "no solution" (nil otherwise): the failed test of PolyRischDECancelTan (p.215) or the
// recursive problem over k that has none (pp.214-215).
func polyRischDECancelTanDecideCert(b0 *RationalFunc, c *PolyOverField, D *DiffOperator, fieldVar string, n int, field *DifferentialField) (*PolyOverField, rdeDecision, *NoSolutionCertificate, error) {
	c = normalizePolyOverFieldInput(c)
	if b0 == nil {
		b0 = rationalZero
	}
	if c.IsZero() {
		return NewPolyOverFieldZero(), rdeSolved, nil, nil
	}
	if n < 0 {
		return nil, rdeDecidedNoSolution, cancelTanCertificate(
			"page not in the map: the test n < 0 of PolyRischDECancelTan", "n = %d < 0 and c = %s != 0", n, certValue(c)), nil
	}

	eta, err := LambdaT(D, fieldVar)
	if err != nil {
		return nil, rdeUndecided, nil, err
	}
	if eta == nil || eta.IsZero() {
		return nil, rdeUndecided, nil, fmt.Errorf("polyRischDECancelTanDecide: %s is not a hypertangent monomial", fieldVar)
	}

	if n == 0 {
		// if c ∈ k then: if b0 ≠ 0 then return RischDE(b0, c) else if ∫c = q ∈ k ...
		if c.Degree() > 0 {
			return nil, rdeDecidedNoSolution, cancelTanCertificate(
				"page not in the map: the n = 0 case of PolyRischDECancelTan needs c in k", "n = 0 and c = %s is not in k", certValue(c)), nil
		}
		y, decision, inner, err := solveRDEInCoefficientField(b0, c.LeadingCoeff(), D, fieldVar, field)
		if err != nil || decision != rdeSolved {
			var cert *NoSolutionCertificate
			if decision == rdeDecidedNoSolution {
				cert = cancelTanRecursiveCertificate(b0, c.LeadingCoeff(), inner)
			}
			return nil, decision, cert, err
		}
		return NewPolyOverFieldConst(y), rdeSolved, nil, nil
	}

	p := createTSquaredPlusOne(fieldVar)
	_, rem, err := PolyDivide(c, p)
	if err != nil {
		return nil, rdeUndecided, nil, err
	}
	c0 := getCoeffAtDegree(rem, 0)
	if c0 == nil {
		c0 = rationalZero
	}
	c1 := getCoeffAtDegree(rem, 1)
	if c1 == nil {
		c1 = rationalZero
	}

	nEta := NewRationalFuncFromInt(n).Mul(eta).Simplify()
	u, v, uvDecision, uvCert, err := solveHypertangentCancelUVInK(b0, nEta, c0, c1, D, fieldVar, field)
	if err != nil {
		return nil, rdeUndecided, nil, err
	}
	switch uvDecision {
	case rdeDecidedNoSolution:
		// (6.28) proved unsolvable in k (Bronstein Ch.8): then (6.19) has no solution in k[t]
		// (p.215).
		return nil, rdeDecidedNoSolution, coupledSystemCertificate(b0, nEta, c0, c1, uvCert), nil
	case rdeUndecided:
		return nil, rdeUndecided, nil, nil
	}
	r := normalizePolyOverFieldInput(NewPolyOverFieldConst(u).Add(NewPolyOverFieldMonomial(fieldVar, v, 1)))
	if n == 1 {
		return r, rdeSolved, nil, nil
	}

	// c <- (c - Dr - (b0 - nηt)r)/p   (* this division is always exact *)
	Dr, err := D.DerivPolyOverField(r)
	if err != nil {
		return nil, rdeUndecided, nil, err
	}
	bPoly := NewPolyOverFieldConst(b0).Sub(NewPolyOverFieldMonomial(fieldVar, nEta, 1))
	cNext, cRem, err := PolyDivide(c.Sub(Dr).Sub(bPoly.Mul(r)), p)
	if err != nil {
		return nil, rdeUndecided, nil, err
	}
	if !normalizePolyOverFieldInput(cRem).IsZero() {
		return nil, rdeUndecided, nil, fmt.Errorf("polyRischDECancelTanDecide: (u, v) = (%v, %v) does not solve (6.28); remainder %v", u, v, cRem)
	}

	h, decision, _, err := polyRischDECancelTanDecideCert(b0, cNext, D, fieldVar, n-2, field)
	if err != nil {
		return nil, rdeUndecided, nil, err
	}
	if decision != rdeSolved {
		// See the function comment: below a coupled step a negative depends on the chosen (u, v).
		return nil, rdeUndecided, nil, nil
	}
	return normalizePolyOverFieldInput(p.Mul(h).Add(r)), rdeSolved, nil, nil
}
