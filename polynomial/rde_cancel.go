package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"sort"
	"strconv"
	"strings"
	"sync"
)

// PolyRischDECancelResult holds the result of a cancellation algorithm.
type PolyRischDECancelResult struct {
	Q           *PolyOverField // Solution q, if found
	HasSolution bool           // True if a solution was found
}

// PolyRischDECancelPrim implements the primitive cancellation algorithm
// from Bronstein page 212.
func PolyRischDECancelPrim(b, c *PolyOverField, D *DiffOperator, fieldVar string, n int) (*PolyRischDECancelResult, error) {
	return polyRischDECancelPrim(b, c, D, fieldVar, n, nil)
}

// PolyRischDECancelPrimWithField is the field-aware variant of PolyRischDECancelPrim.
func PolyRischDECancelPrimWithField(b, c *PolyOverField, D *DiffOperator, fieldVar string, n int, field *DifferentialField) (*PolyRischDECancelResult, error) {
	return polyRischDECancelPrim(b, c, D, fieldVar, n, field)
}

// Given a derivation D on k[t], n either an integer or +∞, b ∈ k and
// c ∈ k[t] with Dt ∈ k and b ≠ 0, returns either "no solution", in which
// case the equation Dq + bq = c has no solution of degree at most n in k[t],
// or a solution q ∈ k[t] of this equation with deg(q) ≤ n.
//
// The primitive case has δ(t) = 0.
//
// SOURCE. Bronstein, PolyRischDECancelPrim, printed p.212 (Bronstein/Images/Chapter 6/
// page_228.png), and the b = 0 integration case of p.211. The work is done by the Chapter 6
// driver's cancelPrim (rde_driver.go): b = 0 and b = Dz/z (z in k*) reduce to integration in k[t]
// (D(zq) = zc), and otherwise the leading-coefficient recursion, which is valid only because b is
// then NOT a logarithmic derivative. The historic implementation fell through to that recursion
// when it could not finish the b = Dz/z branch, and reported "no solution" for Dq - q/x = 2t over
// t = log(x) (q = x*t^2; Ferratica-0y53q.9, review finding D9(c)).
//
// "No solution" is returned only when the driver decided every step. When it did not, the
// historic greedy search is still tried, and only a solution verified against Dq + bq = c with
// deg(q) <= n is accepted; otherwise the result is an error wrapping ErrRischDEUndecided.
func polyRischDECancelPrim(b, c *PolyOverField, D *DiffOperator, fieldVar string, n int, field *DifferentialField) (*PolyRischDECancelResult, error) {
	b = normalizePolyOverFieldInput(b)
	c = normalizePolyOverFieldInput(c)
	if c.IsZero() {
		return &PolyRischDECancelResult{Q: NewPolyOverFieldZero(), HasSolution: true}, nil
	}
	if b.Degree() > 0 {
		return nil, fmt.Errorf("PolyRischDECancelPrim: b has degree > 0, use non-cancellation")
	}
	b0 := getCoeffAtDegree(b, 0)
	if polyOverFieldCoeffsDependOnVar(c, fieldVar) || rationalFuncDependsOnVar(b0, fieldVar) {
		return nil, rdeUndecidedError("PolyRischDECancelPrim: coefficients of b = %v or c = %v are not in k (they mention %s)", b, c, fieldVar)
	}

	reason := ""
	d, derr := newRDEDriverForStep(D, field, fieldVar)
	if derr == nil && d.info.Type != MonomialTypePrimitive {
		derr = fmt.Errorf("%s is not a primitive monomial (type %v)", fieldVar, d.info.Type)
	}
	if derr != nil {
		reason = derr.Error()
	} else {
		q, dec, err := d.cancelPrim(getCoeffAtDegree(d.reduce(b), 0), d.reduce(c), n)
		if err != nil && errors.Is(err, errRischDEAlgebraicCoefficientField) {
			return nil, err
		}
		switch {
		case err != nil:
			reason = err.Error()
		case dec == rdeSolved:
			if q = polyRischDECancelPrimAccept(q, b, c, D, fieldVar, n, field); q != nil {
				return &PolyRischDECancelResult{Q: q, HasSolution: true}, nil
			}
			reason = "the driver's solution failed verification"
		case dec == rdeDecidedNoSolution && d.decided():
			return &PolyRischDECancelResult{HasSolution: false}, nil
		default:
			reason = d.reason()
		}
	}

	// Not decided: the historic search may still find a solution; its failure proves nothing.
	if res, err := polyRischDECancelPrimSearch(b, c, D, fieldVar, n, field); err == nil && res != nil && res.HasSolution {
		if q := polyRischDECancelPrimAccept(res.Q, b, c, D, fieldVar, n, field); q != nil {
			return &PolyRischDECancelResult{Q: q, HasSolution: true}, nil
		}
	} else if err != nil && errors.Is(err, errRischDEAlgebraicCoefficientField) {
		return nil, err
	}
	if reason == "" {
		reason = "not decided"
	}
	return nil, rdeUndecidedError("PolyRischDECancelPrim: Dq + (%v)q = %v, deg(q) <= %d: %s", b0, c, n, reason)
}

// polyRischDECancelPrimAccept returns q as a well-formed polynomial in fieldVar (coefficients
// free of fieldVar) when it satisfies Dq + bq = c exactly and deg(q) <= n, and nil otherwise.
func polyRischDECancelPrimAccept(q, b, c *PolyOverField, D *DiffOperator, fieldVar string, n int, field *DifferentialField) *PolyOverField {
	if q == nil {
		return nil
	}
	rf, err := polyOverFieldToRationalFuncMultivariate(normalizePolyOverFieldInput(q))
	if err != nil || rf == nil {
		return nil
	}
	rf = rf.Simplify()
	if polyMVDependsOnVar(rf.Den, fieldVar) {
		return nil
	}
	poly := RationalFuncToPolyOverField(rf, fieldVar)
	if poly == nil {
		return nil
	}
	poly = normalizePolyOverFieldInput(poly)
	if polyOverFieldCoeffsDependOnVar(poly, fieldVar) {
		return nil
	}
	ok, verr := VerifyRischDESolutionWithField(poly, b, c, D, field)
	if verr != nil || !ok {
		return nil
	}
	if !poly.IsZero() && poly.Degree() > n {
		return nil
	}
	return poly
}

// polyRischDECancelPrimSearch is the historic implementation: the b = Dz/z branch when the
// in-field integration succeeds, then the leading-coefficient recursion. It is a SEARCH whose
// "no solution" answers are not proofs (the recursion is invalid when b is a logarithmic
// derivative); polyRischDECancelPrim uses only its verified positives.
func polyRischDECancelPrimSearch(b, c *PolyOverField, D *DiffOperator, fieldVar string, n int, field *DifferentialField) (*PolyRischDECancelResult, error) {
	b = normalizePolyOverFieldInput(b)
	c = normalizePolyOverFieldInput(c)

	// If c = 0, solution is q = 0
	if c.IsZero() {
		return &PolyRischDECancelResult{
			Q:           NewPolyOverFieldZero(),
			HasSolution: true,
		}, nil
	}

	// In the primitive case Dt ∈ k, so D(t^m) reduces degree:
	//   D(t^m) = m*Dt*t^(m-1)
	// Therefore the leading coefficient at t^m in D(s*t^m) + b*s*t^m is:
	//   D(s) + b*s
	// (the Dt term contributes to t^(m-1)).
	//
	// We solve coefficients top-down by repeatedly solving the base-field RDE
	//   D(s) + b*s = lc(currentC)
	// in the coefficient field k.

	if b.Degree() > 0 {
		// b has degree > 0, which shouldn't happen in the cancellation case
		return nil, fmt.Errorf("PolyRischDECancelPrim: b has degree > 0, use non-cancellation")
	}

	bCoeff := b.LeadingCoeff()

	// Bronstein p.212: the b = Dz/z test precedes the greedy loop below, and must.
	// The loop is justified only by D(lc(q)) + b*lc(q) != 0, which holds precisely
	// when b is NOT a logarithmic derivative; when it is, the coefficient equation
	// Ds + bs = 0 has the nonzero kernel {alpha/z} and deg(q) may exceed deg(c), so
	// the loop can decline an equation that has a solution.
	//
	// b = 0 is the degenerate witness z = 1. The loop already handles it as in-field
	// integration (see the bCoeff.IsZero() case below), and routing it here would
	// recurse, so it is left alone.
	if !bCoeff.IsZero() {
		branchResult, decided, err := cancelPrimLogDerivativeBranch(bCoeff, c, D, fieldVar, n, field)
		if err != nil {
			return nil, err
		}
		if decided {
			return branchResult, nil
		}
	}

	q := NewPolyOverFieldZero()
	currentC := c

	for !currentC.IsZero() {
		m := currentC.Degree()
		if n < 0 || m > n {
			return &PolyRischDECancelResult{HasSolution: false}, nil
		}

		lcC := currentC.LeadingCoeff()

		// Bronstein p.212: the recursive RischDE(b, lc(c)) is solved IN k,
		// the tower strictly below fieldVar, but ONLY when b (loop-invariant
		// here) is nonzero — never in D/field themselves (that would let
		// candidateRDESolveVars pivot back into t and cycle). When bCoeff =
		// 0, this is D(s) = lc(c), a pure in-field INTEGRATION problem over
		// k[t] (Bronstein p.211), whose solution may legitimately involve
		// fieldVar itself, so it must use the original, unrestricted D/field.
		solveD, solveField := D, field
		if !bCoeff.IsZero() {
			subD, subField, cerr := cancelCaseSubfieldContext(D, field, fieldVar, bCoeff, lcC)
			if cerr != nil {
				return nil, cerr
			}
			solveD, solveField = subD, subField
		}

		sCoeff, hasSol, err := RischDEInKRecursiveWithField(bCoeff, lcC, solveD, solveField, 0)
		if err != nil {
			return nil, err
		}
		if !hasSol {
			return &PolyRischDECancelResult{HasSolution: false}, nil
		}

		sTerm := NewPolyOverFieldMonomial(fieldVar, sCoeff, m)
		if !sTerm.IsZero() {
			q = q.Add(sTerm)
		}

		DsTerm, err := D.DerivPolyOverField(sTerm)
		if err != nil {
			return nil, err
		}
		currentC = currentC.Sub(DsTerm).Sub(b.Mul(sTerm))

		n = m - 1
		if n < 0 && !currentC.IsZero() {
			return &PolyRischDECancelResult{HasSolution: false}, nil
		}
	}

	return &PolyRischDECancelResult{Q: q, HasSolution: true}, nil
}

// cancelPrimLogDerivativeBranch implements the opening branch of Bronstein's
// PolyRischDECancelPrim (p.212, Bronstein/Chapter 6/page_228.png):
//
//	if b = Dz/z for z in k* then
//	    if zc = Dp for p in k[t] and deg(p) <= n then return(p/z)
//	    else return "no solution"
//
// The reduction is exact. With b = Dz/z,
//
//	D(zq) = z*Dq + q*Dz = z*(Dq + (Dz/z)*q) = z*(Dq + bq) = zc
//
// so Dq + bq = c has a solution of degree <= n in k[t] exactly when zc has an
// antiderivative p in k[t] with deg(p) <= n, and then q = p/z. Since z lies in k,
// deg(p) = deg(q) and the book's degree test on p is the degree test on q.
//
// The second return value reports whether the branch decided the problem. "No solution"
// is returned only when p was actually computed and its degree exceeds n: p is unique up
// to an additive constant, so its degree is determined and the verdict is a proof. When
// the in-field integration cannot produce a verified p, the branch declines to decide
// and the caller falls through to the greedy loop.
//
// INCOMPLETENESS (AGENTS.md section 7): the book's branch is unconditional. When b is a
// logarithmic derivative the greedy loop is not valid, so falling through is a documented
// partial implementation rather than the finished algorithm. Closing it requires the
// Sect. 5.12 in-field integration to be a complete decision procedure for k[t] over an
// arbitrary tower. Until then this is strictly better than the previous behaviour, which
// always took the invalid loop, and never worse: every path here either returns a
// solution verified to satisfy Dq + bq = c, returns a proven "no solution", or defers.
func cancelPrimLogDerivativeBranch(bCoeff *RationalFunc, c *PolyOverField, D *DiffOperator, fieldVar string, n int, field *DifferentialField) (*PolyRischDECancelResult, bool, error) {
	if bCoeff == nil || D == nil {
		return nil, false, nil
	}
	info := classifyLogDerivativeStructureWithField(bCoeff, D, field)
	if info == nil || !info.IsLogDerivative || info.U == nil || info.U.IsZero() {
		return nil, false, nil
	}
	z := info.U.Simplify()

	// The book requires z in k*, the field BELOW t. The classifier can legitimately
	// return a witness that mentions t (for instance D(x*t)/(x*t) when t is
	// hyperexponential), and such a z is not admissible here: the reduction D(zq) = zc
	// relies on z being a coefficient, not a polynomial in t.
	if rationalFuncDependsOnVar(z, fieldVar) {
		return nil, false, nil
	}

	// Never trust the witness without checking it: b must really equal Dz/z.
	if !D.DerivRationalFunc(z).Div(z).Simplify().Sub(bCoeff).Simplify().IsZero() {
		return nil, false, nil
	}

	zc := NewPolyOverFieldConst(z).Mul(c)
	p, err := integratePolynomialDE(zc, D, fieldVar)
	if err != nil || p == nil {
		return nil, false, nil
	}
	Dp, err := D.DerivPolyOverField(p)
	if err != nil || !Dp.Sub(zc).IsZero() {
		return nil, false, nil
	}

	if p.Degree() > n {
		return &PolyRischDECancelResult{HasSolution: false}, true, nil
	}

	q := NewPolyOverFieldConst(z.Inv()).Mul(p)
	Dq, err := D.DerivPolyOverField(q)
	if err != nil {
		return nil, false, nil
	}
	if !Dq.Add(NewPolyOverFieldConst(bCoeff).Mul(q)).Sub(c).IsZero() {
		return nil, false, nil
	}
	return &PolyRischDECancelResult{Q: q, HasSolution: true}, true, nil
}

// PolyRischDECancelExp implements the hyperexponential cancellation algorithm
// from Bronstein page 213.
func PolyRischDECancelExp(b, c *PolyOverField, D *DiffOperator, fieldVar string, n int) (*PolyRischDECancelResult, error) {
	return polyRischDECancelExp(b, c, D, fieldVar, n, nil)
}

// PolyRischDECancelExpWithField is the field-aware variant of PolyRischDECancelExp.
//
// LEGACY CONTRACT (see polyRischDECancelExp): HasSolution == false means "no solution was found
// by this search", never a proof that none exists. Callers needing a decision use the Chapter 6
// driver (rde_driver.go).
func PolyRischDECancelExpWithField(b, c *PolyOverField, D *DiffOperator, fieldVar string, n int, field *DifferentialField) (*PolyRischDECancelResult, error) {
	return polyRischDECancelExp(b, c, D, fieldVar, n, field)
}

// Given a derivation D on k[t], n either an integer or +∞, b ∈ k and
// c ∈ k[t] with Dt/t ∈ k and b ≠ 0, returns either "no solution", in which
// case the equation Dq + bq = c has no solution of degree at most n in k[t],
// or a solution q ∈ k[t] of this equation with deg(q) ≤ n.
//
// The hyperexponential case has δ(t) = 1.
//
// LEGACY CONTRACT, DOCUMENTED GAP (CLAUDE.md section 7): the paragraph above is the book's
// contract, not this implementation's. Here HasSolution == false means "no solution was found by
// this search", never a proof that none exists: the coefficient equations are solved with
// RischDEInKRecursiveWithField, whose (nil, false, nil) includes undecided and re-entered
// sub-problems, and the division fallback below can leave a residual that the degree test then
// rejects. Both are candidate misses. Callers needing a decision use the Chapter 6 driver
// (rde_driver.go).
func polyRischDECancelExp(b, c *PolyOverField, D *DiffOperator, fieldVar string, n int, field *DifferentialField) (*PolyRischDECancelResult, error) {
	b = normalizePolyOverFieldInput(b)
	c = normalizePolyOverFieldInput(c)

	// If c = 0, solution is q = 0
	if c.IsZero() {
		return &PolyRischDECancelResult{
			Q:           NewPolyOverFieldZero(),
			HasSolution: true,
		}, nil
	}

	// Get λ = Dt/t
	lambda, err := LambdaT(D, fieldVar)
	if err != nil {
		return nil, err
	}

	bCoeff := b.LeadingCoeff()
	if b.Degree() > 0 {
		return nil, fmt.Errorf("PolyRischDECancelExp: b has degree > 0, use non-cancellation")
	}

	// Bronstein p.213: the b = Dz/z + m*Dt/t test precedes the greedy loop. As in the
	// primitive case, b = 0 is the degenerate witness and is already handled below.
	if !bCoeff.IsZero() {
		branchResult, decided, err := cancelExpLogDerivativeBranch(bCoeff, c, lambda, D, fieldVar, n, field)
		if err != nil {
			return nil, err
		}
		if decided {
			return branchResult, nil
		}
	}

	// General iterative approach
	q := NewPolyOverFieldZero()
	currentC := c

	for !currentC.IsZero() {
		m := currentC.Degree()

		if n < 0 || m > n {
			return &PolyRischDECancelResult{HasSolution: false}, nil
		}

		lcC := currentC.LeadingCoeff()

		if m == 0 {
			// Constant term: try to solve Ds + b*s = lc(c) in k using the base-field solver.
			// If that fails, fall back to the simplified algebraic step below.
			// Bronstein p.213: this recursive RDE is IN k only when the
			// effective coefficient b is nonzero. When bCoeff = 0 the
			// equation is Ds = lc(c), a pure in-field INTEGRATION problem
			// over k[t] (Bronstein p.211), whose solution may legitimately
			// involve fieldVar itself (e.g. ∫1/x = log(x) = t) — so it must
			// be solved with the original, unrestricted D/field.
			solveD, solveField := D, field
			if !bCoeff.IsZero() {
				subD, subField, cerr := cancelCaseSubfieldContext(D, field, fieldVar, bCoeff, lcC)
				if cerr != nil {
					return nil, cerr
				}
				solveD, solveField = subD, subField
			}
			sCoeff, hasSol, err := RischDEInKRecursiveWithField(bCoeff, lcC, solveD, solveField, 0)
			if err != nil && errors.Is(err, errRischDEAlgebraicCoefficientField) {
				// Not handled, not "no solution": never fall through to the division below.
				return nil, err
			}
			if err == nil && hasSol {
				sTerm := NewPolyOverFieldConst(sCoeff)
				q = q.Add(sTerm)

				DsTerm, err := D.DerivPolyOverField(sTerm)
				if err != nil {
					return nil, err
				}
				bsTerm := b.Mul(sTerm)
				currentC = currentC.Sub(DsTerm).Sub(bsTerm)

				n = -1
				continue
			}
		}

		// For hyperexponential, D(s*t^m) = Ds*t^m + s*m*λ*t^m = (Ds + m*λ*s)*t^m
		// The leading coefficient equation is (m*λ + b)*s = lc(c)

		mRat := NewRationalFuncFromInt(m)
		mLambda := mRat.Mul(lambda)
		denom := mLambda.Add(bCoeff)

		if denom.IsZero() {
			// Cancellation case: m*λ + b = 0
			// This means we need to solve Ds = lc(c) in the subfield k
			// where s will be the coefficient of t^m in the solution.
			//
			// The equation D(s*t^m) + b*(s*t^m) = c_m*t^m + lower terms
			// When m*λ + b = 0, the t^m coefficient equation becomes:
			// Ds + (m*λ + b)*s = c_m, but m*λ + b = 0, so Ds = c_m
			//
			// The effective coefficient here is 0 (m*λ + b = 0), so this is
			// Ds = lc(c) — a pure in-field INTEGRATION problem over k[t]
			// (Bronstein p.211), not a nonzero-b coefficient RDE. Its
			// solution may legitimately involve fieldVar itself, so solve
			// with the original, unrestricted D/field (no subfield descent:
			// this branch is not part of the cancellation cycling that
			// motivated cancelCaseSubfieldContext, since
			// RischDEInKRecursiveWithField's b==0 path returns early via
			// integrateInBaseField and never reaches the general fallback).
			sCoeff, hasSol, err := RischDEInKRecursiveWithField(rationalZero, lcC, D, field, 0)
			if err != nil {
				return nil, err
			}
			if !hasSol {
				return &PolyRischDECancelResult{HasSolution: false}, nil
			}

			// Add s*t^m to the solution
			sTerm := NewPolyOverFieldMonomial(fieldVar, sCoeff, m)
			q = q.Add(sTerm)

			// Update c = c - D(s*t^m) - b*s*t^m
			DsTerm, err := D.DerivPolyOverField(sTerm)
			if err != nil {
				return nil, err
			}
			bsTerm := b.Mul(sTerm)
			currentC = currentC.Sub(DsTerm).Sub(bsTerm)

			n = m - 1
			continue
		}

		// Bronstein p.213 (Bronstein/Chapter 6/page_229.png), PolyRischDECancelExp:
		//
		//	s <- RischDE(b + m*Dt/t, lc(c))    (* Ds + (b + m*Dt/t)s = lc(c) *)
		//
		// i.e. the coefficient of t^m solves a RISCH DE in k, equation (6.24)
		// Dy + (b + deg(q)*eta)y = lc(c), not a division. Dividing is correct only when the
		// solution happens to be a D-constant: D(s*t^m) = (Ds + m*lambda*s)*t^m, so setting
		// s = lc(c)/(m*lambda + b) leaves the term Ds*t^m behind at the SAME degree m, after
		// which the loop's n <- m-1 rejects it. That is exactly how D(x*t^2) = (1+2x)t^2 with
		// Dt = t was reported as having no solution: the division gives s = (1+2x)/2, the
		// residual -t^2 stays at degree 2, and the next pass fails m > n. Solving the RDE gives
		// s = x directly, since Dx + 2x = 1 + 2x. (Ferratica-abfi)
		var sCoeff *RationalFunc
		solved := false
		{
			solveD, solveField := D, field
			if subD, subField, cerr := cancelCaseSubfieldContext(D, field, fieldVar, denom, lcC); cerr == nil {
				solveD, solveField = subD, subField
			}
			cand, hasSol, rerr := RischDEInKRecursiveWithField(denom, lcC, solveD, solveField, 0)
			if rerr != nil && errors.Is(rerr, errRischDEAlgebraicCoefficientField) {
				// Not handled, not "no solution": the division fallback below would be the same
				// unsound computation, and its failure would become a false verdict.
				return nil, rerr
			}
			if rerr == nil && hasSol && cand != nil {
				sCoeff = cand
				solved = true
			}
		}
		if !solved {
			// DOCUMENTED DEVIATION (CLAUDE.md section 7). The book returns "no solution" when the
			// coefficient RDE has none. RischDEInKRecursiveWithField is not a complete decision
			// procedure over every tower this package builds, so treating its failure as a proof
			// would turn "could not decide" into a false refutation and could reject integrands
			// that the previous division handled. Keep the old division as the fallback: it is
			// strictly the prior behaviour, and the verified step above can only add solutions.
			sCoeff = lcC.Div(denom)
		}
		sTerm := NewPolyOverFieldMonomial(fieldVar, sCoeff, m)
		q = q.Add(sTerm)

		DsTerm, err := D.DerivPolyOverField(sTerm)
		if err != nil {
			return nil, err
		}
		bsTerm := b.Mul(sTerm)
		currentC = currentC.Sub(DsTerm).Sub(bsTerm)

		n = m - 1
	}

	return &PolyRischDECancelResult{
		Q:           q,
		HasSolution: true,
	}, nil
}

// cancelExpLogDerivativeBranch implements the opening branch of Bronstein's
// PolyRischDECancelExp (p.213, Bronstein/Chapter 6/page_229.png):
//
//	if b = Dz/z + m*Dt/t for z in k* and m in Z then
//	    if c*z*t^m = Dp for p in k<t> and q = p/(z*t^m) in k[t] and deg(q) <= n then
//	        return(q)
//	    else return "no solution"
//
// Writing w = z*t^m gives Dw/w = Dz/z + m*Dt/t = b, so D(wq) = w*(Dq + bq) = wc and the
// equation again reduces to a single in-field integration, here in the Laurent ring
// k<t> = k[t, 1/t].
//
// The degree argument does not fail in this case the way it does in the primitive one:
// deg(Dp) = deg(p) always, since leading-coefficient cancellation would need
// Da + deg(p)*lambda*a = 0 for some a in k, i.e. t^deg(p) in k, contradicting t being a
// monomial. What the branch buys is the single degree i at which b + i*lambda is itself a
// logarithmic derivative; there the coefficient equation has the nonzero kernel
// {alpha/z} and the greedy loop can subtract a wrong section.
//
// Deciding b = Dz/z + m*Dt/t is the parametric logarithmic derivative problem of
// Sect. 7.3, so the existing ParametricLogarithmicDerivative supplies the witness.
//
// INCOMPLETENESS (AGENTS.md section 7). Three cases decline to decide and fall through
// rather than invent a verdict:
//   - a parametric witness with n != 1, which is not of the book's form b = Dz/z + m*Dt/t;
//   - m < 0, where w*c leaves k[t] and genuine Laurent arithmetic in k<t> is required;
//     PolyOverField does not model negative exponents;
//   - p not divisible by t^m, because p is fixed only up to an additive constant and that
//     constant can change the t^0 coefficient, so indivisibility is not yet a proof.
//
// Every other path either returns a q verified to satisfy Dq + bq = c, or a proven
// "no solution".
func cancelExpLogDerivativeBranch(bCoeff *RationalFunc, c *PolyOverField, lambda *RationalFunc, D *DiffOperator, fieldVar string, n int, field *DifferentialField) (*PolyRischDECancelResult, bool, error) {
	if bCoeff == nil || lambda == nil || D == nil {
		return nil, false, nil
	}
	z, m, found := expLogDerivativeWitness(bCoeff, lambda, c, D, fieldVar, field)
	if !found {
		return nil, false, nil
	}

	// Never trust the witness without checking it: b must equal Dz/z + m*lambda.
	witness := D.DerivRationalFunc(z).Div(z).Add(NewRationalFuncFromInt(m).Mul(lambda)).Simplify()
	if !witness.Sub(bCoeff).Simplify().IsZero() {
		return nil, false, nil
	}

	// Solve the equivalent decoupled system rather than integrating in k<t>.
	// Substituting q = r/z into Dq + bq = c with b = Dz/z + m*Dt/t gives
	//
	//	D(r/z) + (Dz/z + m*lambda)(r/z) = (Dr + m*lambda*r)/z = c
	//	=> Dr + m*lambda*r = zc
	//
	// and because Dt = lambda*t preserves degree, D(r_j t^j) = (Dr_j + j*lambda*r_j)t^j,
	// so the equation splits into INDEPENDENT coefficient equations in k:
	//
	//	D(r_j) + (j+m)*lambda*r_j = (zc)_j       for each j
	//
	// This is exactly the book's p = t^m * r divided through by z*t^m, so it decides the
	// same problem, but it needs no Laurent arithmetic in k<t> (any sign of m is fine)
	// and no hyperexponential in-field integrator. The decoupling is also the point of
	// the branch: unlike the primitive greedy loop there is no residual chaining, so a
	// wrong section at one degree cannot corrupt the others.
	zc := NewPolyOverFieldConst(z).Mul(c)
	r := NewPolyOverFieldZero()
	for j := 0; j <= zc.Degree(); j++ {
		rhs := polyOverFieldCoeff(zc, j)
		if rhs.IsZero() {
			continue
		}
		coeff := NewRationalFuncFromInt(j + m).Mul(lambda).Simplify()

		// Mirror the loop below: a nonzero coefficient is solved in the subfield k,
		// while a zero one is a pure in-field integration whose solution may
		// legitimately involve t and so needs the unrestricted derivation.
		solveD, solveField := D, field
		if !coeff.IsZero() {
			subD, subField, cerr := cancelCaseSubfieldContext(D, field, fieldVar, coeff, rhs)
			if cerr != nil {
				return nil, false, nil
			}
			solveD, solveField = subD, subField
		}
		rj, hasSol, err := RischDEInKRecursiveWithField(coeff, rhs, solveD, solveField, 0)
		if err != nil || !hasSol || rj == nil {
			return nil, false, nil
		}
		if rationalFuncDependsOnVar(rj, fieldVar) {
			return nil, false, nil
		}
		r = r.Add(NewPolyOverFieldMonomial(fieldVar, rj, j))
	}

	q := NewPolyOverFieldConst(z.Inv()).Mul(r)
	if q.Degree() > n {
		return &PolyRischDECancelResult{HasSolution: false}, true, nil
	}

	Dq, err := D.DerivPolyOverField(q)
	if err != nil {
		return nil, false, nil
	}
	if !Dq.Add(NewPolyOverFieldConst(bCoeff).Mul(q)).Sub(c).IsZero() {
		return nil, false, nil
	}
	return &PolyRischDECancelResult{Q: q, HasSolution: true}, true, nil
}

// expLogDerivativeWitness looks for z in k* and m in Z_{>=0} with b = Dz/z + m*Dt/t.
//
// Deciding this is the parametric logarithmic derivative problem of Bronstein Sect. 7.3,
// so ParametricLogarithmicDerivative is tried first. That routine is documented as a
// heuristic and returns "inconclusive" even for witnesses as simple as b = 1/x + 1 with
// z = x and m = 1, so a bounded direct search follows it: for each candidate m, b - m*Dt/t
// is handed to the same logarithmic-derivative classifier the primitive branch uses.
//
// The search range is tied to deg(c) because the greedy loop visits degrees 0..deg(c),
// and b + i*lambda is a logarithmic derivative for at most one i (two would make
// (i-i')*lambda one, forcing t^(i-i') into k and contradicting t being a monomial).
// Failing to find a witness only means the branch declines to decide, never that none
// exists, so a bounded search is sound here; it just cannot prove absence.
func expLogDerivativeWitness(bCoeff, lambda *RationalFunc, c *PolyOverField, D *DiffOperator, fieldVar string, field *DifferentialField) (*RationalFunc, int, bool) {
	verify := func(z *RationalFunc, m int) bool {
		if z == nil || z.IsZero() {
			return false
		}
		// z must lie in k*, so it may not mention t. Without this the classifier
		// happily returns z = x*t with m = 0 for b = 1/x + 1, which satisfies
		// b = Dz/z but is not the book's witness and breaks the q = p/(z*t^m) step.
		if rationalFuncDependsOnVar(z, fieldVar) {
			return false
		}
		got := D.DerivRationalFunc(z).Div(z).Add(NewRationalFuncFromInt(m).Mul(lambda)).Simplify()
		return got.Sub(bCoeff).Simplify().IsZero()
	}

	if res, err := ParametricLogarithmicDerivative(bCoeff, lambda, D, fieldVar); err == nil &&
		res != nil && res.Status == ParametricLogDerivativeSolved && res.N == 1 && res.M >= 0 &&
		verify(res.V, res.M) {
		return res.V.Simplify(), res.M, true
	}

	bound := c.Degree() + 1
	if bound < 1 {
		bound = 1
	}
	for m := 0; m <= bound; m++ {
		rest := bCoeff.Sub(NewRationalFuncFromInt(m).Mul(lambda)).Simplify()
		info := classifyLogDerivativeStructureWithField(rest, D, field)
		if info == nil || !info.IsLogDerivative || info.U == nil || info.U.IsZero() {
			continue
		}
		z := info.U.Simplify()
		if verify(z, m) {
			return z, m, true
		}
	}
	return nil, 0, false
}

// polyOverFieldCoeff returns the coefficient of t^j, or zero when absent. Head carries
// the terms of exponent >= 1 and Const the t^0 term, so the two are read separately.
func polyOverFieldCoeff(p *PolyOverField, j int) *RationalFunc {
	if p == nil {
		return rationalZero
	}
	if j == 0 {
		if p.Const == nil {
			return rationalZero
		}
		return p.Const
	}
	for term := p.Head; term != nil; term = term.Next {
		if term.Exp == j {
			if term.Coeff == nil {
				return rationalZero
			}
			return term.Coeff
		}
	}
	return rationalZero
}

// PolyRischDECancelTan implements the hypertangent cancellation algorithm
// from Bronstein page 215.
func PolyRischDECancelTan(b0 *RationalFunc, c *PolyOverField, D *DiffOperator, fieldVar string, n int) (*PolyRischDECancelResult, error) {
	return polyRischDECancelTan(b0, c, D, fieldVar, n, nil)
}

// PolyRischDECancelTanWithField is the field-aware variant of PolyRischDECancelTan.
func PolyRischDECancelTanWithField(b0 *RationalFunc, c *PolyOverField, D *DiffOperator, fieldVar string, n int, field *DifferentialField) (*PolyRischDECancelResult, error) {
	return polyRischDECancelTan(b0, c, D, fieldVar, n, field)
}

// Given a derivation D on k[t], n ∈ ℤ, b₀ ∈ k and c ∈ k[t] with
// Dt/(t²+1) = η ∈ k, √-1 ∉ k and n ≥ 0, returns either "no solution",
// in which case the equation Dq + (b₀ - nηt)q = c has no solution of
// degree at most n in k[t], or a solution q ∈ k[t] of this equation
// with deg(q) ≤ n.
//
// The hypertangent case has δ(t) = 2. The algorithm is polyRischDECancelTanDecide
// (rde_no_cancel_continuation.go), whose n = 0 step solves the Risch DE in k as the book says
// (it used to return c/b0 unchecked).
//
// LEGACY CONTRACT, DOCUMENTED GAP (CLAUDE.md section 7): this wrapper keeps the historic
// two-way result for its callers (RischDERecursive, the parametric hypertangent projection), so
// an UNDECIDED sub-problem is still reported as HasSolution == false here, i.e. as a candidate
// miss rather than a proof. Code that needs the distinction calls polyRischDECancelTanDecide.
func polyRischDECancelTan(b0 *RationalFunc, c *PolyOverField, D *DiffOperator, fieldVar string, n int, field *DifferentialField) (*PolyRischDECancelResult, error) {
	q, decision, err := polyRischDECancelTanDecide(b0, c, D, fieldVar, n, field)
	if err != nil {
		return nil, err
	}
	if decision != rdeSolved {
		return &PolyRischDECancelResult{HasSolution: false}, nil
	}
	return &PolyRischDECancelResult{Q: q, HasSolution: true}, nil
}

// solveHypertangentCancelUVInK solves the coupled system (6.28) of PolyRischDECancelTan
// (Bronstein p.215) for (u, v) in k: Du + b0 u + nEta v = c0, Dv - nEta u + b0 v = c1. It returns
// rdeDecidedNoSolution only from Chapter 8 (CoupledDESystemInK, a certified "no solution"); a
// failed search is rdeUndecided (Ferratica-nesgr).
func solveHypertangentCancelUVInK(
	b0, nEta, c0, c1 *RationalFunc,
	D *DiffOperator,
	fieldVar string,
	field *DifferentialField,
) (*RationalFunc, *RationalFunc, rdeDecision, *NoSolutionCertificate, error) {
	if b0 == nil {
		b0 = rationalZero
	}
	if nEta == nil {
		nEta = rationalZero
	}
	if c0 == nil {
		c0 = rationalZero
	}
	if c1 == nil {
		c1 = rationalZero
	}

	// Coupled system:
	// Du + b0*u + nEta*v = c0
	// Dv - nEta*u + b0*v = c1
	f1 := NewPolyOverFieldConst(b0)
	f2 := NewPolyOverFieldConst(nEta.Neg())
	g1 := NewPolyOverFieldConst(c0)
	g2 := NewPolyOverFieldConst(c1)

	// First try the direct rational-base coupled solver (with optional algebraic fallback
	// handled internally when field != nil).
	baseVar := ""
	if field != nil && field.BaseVar != "" {
		baseVar = field.BaseVar
	} else {
		baseVar = findBaseVar(D)
	}
	if baseVar == "" {
		baseVar = fieldVar
	}
	// Chapter 8 first: it decides the system over the base field.
	if field != nil {
		csys, err := CoupledDESystemInK(f1, f2, g1, g2, field, fieldVar, 0)
		switch {
		case err == nil && csys != nil && csys.HasSolution && csys.Y1 != nil && csys.Y2 != nil:
			return extractConstantCoeff(csys.Y1), extractConstantCoeff(csys.Y2), rdeSolved, nil, nil
		case err == nil && csys != nil && csys.Decision == rdeDecidedNoSolution:
			return nil, nil, rdeDecidedNoSolution, csys.Certificate, nil
		case err != nil && !errors.Is(err, errCoupledSystemUndecided):
			return nil, nil, rdeUndecided, nil, err
		}
	}
	// A search over the rational base field (a bounded ansatz whose candidate is verified): it can
	// find a solution, never prove that none exists.
	u, v, ok, err := solveQuadraticCoupledRationalBaseField(
		b0,
		nEta.Neg(),
		c0,
		c1,
		NewRationalConst(big.NewRat(-1, 1)), // Z = -1
		rationalZero,
		D,
		baseVar,
		nil,
	)
	if err != nil {
		return nil, nil, rdeUndecided, nil, err
	}
	if ok && u != nil && v != nil {
		return u.Simplify(), v.Simplify(), rdeSolved, nil, nil
	}
	return nil, nil, rdeUndecided, nil, nil
}

func solveHypertangentCancelConstCoeffWithField(b, c *PolyOverField, D *DiffOperator, fieldVar string, n int, field *DifferentialField) (*PolyOverField, bool, error) {
	b = normalizePolyOverFieldInput(b)
	c = normalizePolyOverFieldInput(c)

	if c.IsZero() {
		return NewPolyOverFieldZero(), true, nil
	}
	if D == nil {
		return nil, false, fmt.Errorf("solveHypertangentCancelConstCoeff: nil derivation")
	}
	if n < 0 {
		return nil, false, nil
	}
	if b.Degree() != 1 {
		return nil, false, nil
	}

	var info *MonomialInfo
	var err error
	if field != nil {
		info, err = AnalyzeMonomialWithField(D, fieldVar, field)
	} else {
		info, err = AnalyzeMonomial(D, fieldVar)
	}
	if err != nil {
		return nil, false, err
	}
	if info.Type != MonomialTypeHypertangent || info.Lambda == nil || info.Lambda.IsZero() {
		return nil, false, nil
	}

	// If c has degree > n+1, there is no polynomial q of degree <= n that can match it.
	if c.Degree() > n+1 {
		return nil, false, nil
	}

	eta := info.Lambda
	sign := 1
	if info.IsHyperbolic {
		sign = -1 // Dt = eta*(1-t^2) flips the t^{m} contribution from a_{m-1}
	}

	b0 := getCoeffAtDegree(b, 0)
	b1 := getCoeffAtDegree(b, 1)

	// Build augmented linear system for coefficients a_0..a_n (assumed constant):
	// For m=0..n+1:
	//   (m+1)*eta*a_{m+1} + b0*a_m + (sign*(m-1)*eta + b1)*a_{m-1} = c_m
	rows := n + 2
	cols := n + 2 // n+1 unknowns + 1 RHS
	aug := NewRFMatrix(rows, cols)

	for m := 0; m <= n+1; m++ {
		// a_m coefficient: b0 (when m<=n)
		if m <= n && b0 != nil && !b0.IsZero() {
			aug.Set(m, m, b0)
		}

		// a_{m+1} coefficient: (m+1)*eta (when m+1<=n)
		if m+1 <= n {
			mPlusOneEta := NewRationalFuncFromInt(m + 1).Mul(eta)
			if mPlusOneEta != nil && !mPlusOneEta.IsZero() {
				aug.Set(m, m+1, mPlusOneEta)
			}
		}

		// a_{m-1} coefficient: sign*(m-1)*eta + b1 (when m-1>=0)
		if m-1 >= 0 {
			mMinusOneEta := NewRationalFuncFromInt(m - 1).Mul(eta)
			if sign < 0 {
				mMinusOneEta = mMinusOneEta.Neg()
			}
			coef := mMinusOneEta
			if b1 != nil && !b1.IsZero() {
				coef = coef.Add(b1)
			}
			if coef != nil && !coef.IsZero() {
				aug.Set(m, m-1, aug.Get(m, m-1).Add(coef))
			}
		}

		// RHS: c_m
		rhs := getCoeffAtDegree(c, m)
		if rhs == nil {
			rhs = rationalZero
		}
		aug.Set(m, n+1, rhs)
	}

	var sol []*RationalFunc
	if field != nil {
		sol, err = SolveLinearSystemAugmentedWithField(aug, field)
	} else {
		sol, err = SolveLinearSystemAugmented(aug)
	}
	if err != nil || len(sol) != n+1 {
		return nil, false, nil
	}

	q := NewPolyOverFieldZero()
	for i := 0; i <= n; i++ {
		ai := sol[i]
		if ai == nil || ai.IsZero() {
			continue
		}
		if i == 0 {
			q = q.Add(NewPolyOverFieldConst(ai))
		} else {
			q = q.Add(NewPolyOverFieldMonomial(fieldVar, ai, i))
		}
	}

	// Verify against the full derivation (this rejects non-constant coefficients).
	ok, err := VerifyRischDESolutionWithField(q, b, c, D, field)
	if err != nil || !ok {
		return nil, false, nil
	}

	return q, true, nil
}

// PolyRischDECancel dispatches to the appropriate cancellation algorithm
// based on the monomial type.
func PolyRischDECancel(b, c *PolyOverField, D *DiffOperator, fieldVar string, n int) (*PolyRischDECancelResult, error) {
	return PolyRischDECancelWithField(b, c, D, fieldVar, n, nil)
}

// PolyRischDECancelWithField is the field-aware variant of PolyRischDECancel.
//
// LEGACY CONTRACT, DOCUMENTED GAP (CLAUDE.md section 7): the hyperexponential case returns the
// result of the legacy search polyRischDECancelExp unchanged, so for the dispatcher as a whole
// HasSolution == false means "no solution was found by this search", never a proof that none
// exists. (The primitive and hypertangent cases report it only when decided, and decline with
// ErrRischDEUndecided otherwise.) Callers needing a decision use the Chapter 6 driver
// (rde_driver.go).
func PolyRischDECancelWithField(b, c *PolyOverField, D *DiffOperator, fieldVar string, n int, field *DifferentialField) (*PolyRischDECancelResult, error) {
	b = normalizePolyOverFieldInput(b)
	c = normalizePolyOverFieldInput(c)

	var info *MonomialInfo
	var err error
	if field != nil {
		info, err = AnalyzeMonomialWithField(D, fieldVar, field)
	} else {
		info, err = AnalyzeMonomial(D, fieldVar)
	}
	if err != nil {
		return nil, err
	}

	switch info.Type {
	case MonomialTypePrimitive:
		return PolyRischDECancelPrimWithField(b, c, D, fieldVar, n, field)
	case MonomialTypeHyperexponential:
		return PolyRischDECancelExpWithField(b, c, D, fieldVar, n, field)
	case MonomialTypeHypertangent:
		// First try a lightweight constant-coefficient solve (verified) which
		// covers many trig-derived subproblems.
		if q, ok, err := solveHypertangentCancelConstCoeffWithField(b, c, D, fieldVar, n, field); err != nil {
			return nil, err
		} else if ok {
			return &PolyRischDECancelResult{Q: q, HasSolution: true}, nil
		}

		// PolyRischDECancelTan (Bronstein p.215) covers exactly b = b0 - m*eta*t with m > 0, the
		// resonant case that PolyRischDENoCancel3 (p.210) hands over as its (h, m, c̄)
		// continuation. Any other b is not a cancellation case for a hypertangent (Lemma 6.5.1
		// and p.214: "the only case not handled by Lemma 6.5.1 is b = b0 - nηt"), and b = 0 is an
		// integration problem (p.211); neither is decided here, so neither is reported as "no
		// solution" (Ferratica-rjcsr.2).
		if info.IsHyperbolic {
			return nil, rdeUndecidedError("PolyRischDECancel: hyperbolic tangent %s has no cancellation algorithm here (Dq + (%v)q = %v)", fieldVar, b, c)
		}
		lambda, err := LambdaT(D, fieldVar)
		if err != nil {
			return nil, err
		}
		if lambda == nil || lambda.IsZero() || b.Degree() != 1 {
			return nil, rdeUndecidedError("PolyRischDECancel: Dq + (%v)q = %v is not a hypertangent cancellation case b0 - n*eta*t", b, c)
		}
		m, ok := RationalFuncIsNonNegativeInteger(b.LeadingCoeff().Neg().Div(lambda).Simplify())
		if !ok || m <= 0 {
			return nil, rdeUndecidedError("PolyRischDECancel: Dq + (%v)q = %v is not a hypertangent cancellation case (-lc(b)/eta is not a positive integer); use PolyRischDENoCancel3", b, c)
		}
		b0 := getCoeffAtDegree(b, 0)
		q, decision, err := polyRischDECancelTanDecide(b0, c, D, fieldVar, m, field)
		if err != nil {
			return nil, err
		}
		switch decision {
		case rdeSolved:
			okSol, verr := VerifyRischDESolutionWithField(q, b, c, D, field)
			if verr != nil {
				return nil, verr
			}
			if okSol && (n < 0 || q.Degree() <= n) {
				return &PolyRischDECancelResult{Q: q, HasSolution: true}, nil
			}
		case rdeDecidedNoSolution:
			// No solution of degree <= m. A solution of degree d > m would have leading term
			// (d - m)·eta·lc(q)·t^(d+1) != 0, so with n <= m there is none of degree <= n either.
			if n <= m {
				return &PolyRischDECancelResult{HasSolution: false}, nil
			}
		}
		return nil, rdeUndecidedError("PolyRischDECancelTan: Dq + (%v)q = %v, deg(q) <= %d", b, c, n)
	case MonomialTypeNonlinear:
		// Bronstein has no cancellation algorithm for a general nonlinear monomial: Lemma 6.5.1
		// (PolyRischDENoCancel1-3, pp.208-210) covers every b except deg(b) = delta - 1 with
		// -lc(b)/lc(Dt) a positive integer m, and pp.211-215 treat that case only for primitive,
		// hyperexponential and hypertangent t. The searches below are kept for verified positives;
		// none of their failures is a proof (a solution of degree deg(c) - delta + 1 != m may exist
		// even when n < m), so each is an error wrapping ErrRischDEUndecided
		// (Ferratica-0y53q.9).
		m, ok := nonlinearCancellationIndex(b, D, fieldVar)
		if !ok || m < 0 {
			return nil, rdeUndecidedError("PolyRischDECancel: Dq + (%v)q = %v over the nonlinear monomial %s is not a cancellation case", b, c, fieldVar)
		}
		if n >= 0 && n < m {
			return nil, rdeUndecidedError("PolyRischDECancel: nonlinear cancellation index %d exceeds the bound %d for Dq + (%v)q = %v", m, n, b, c)
		}
		if q, ok, err := solveNonlinearCancelConstCoeffWithField(b, c, D, fieldVar, n, field); err != nil {
			return nil, err
		} else if ok {
			return &PolyRischDECancelResult{Q: q, HasSolution: true}, nil
		}
		// Try recursive solver for non-constant coefficients
		degBound := nonlinearPDEDegreeBound(b, c, D, fieldVar, m)
		if degBound > n {
			degBound = n
		}
		if q, ok, err := solveNonlinearCancelRecursive(b, c, D, fieldVar, degBound, field); err != nil {
			return nil, err
		} else if ok {
			return &PolyRischDECancelResult{Q: q, HasSolution: true}, nil
		}
		return nil, rdeUndecidedError("PolyRischDECancel: no solution of degree <= %d found for Dq + (%v)q = %v over the nonlinear monomial %s", degBound, b, c, fieldVar)
	default:
		return nil, fmt.Errorf("PolyRischDECancel: nonlinear case not supported")
	}
}

func solveNonlinearCancelConstCoeffWithField(b, c *PolyOverField, D *DiffOperator, fieldVar string, n int, field *DifferentialField) (*PolyOverField, bool, error) {
	b = normalizePolyOverFieldInput(b)
	c = normalizePolyOverFieldInput(c)

	if c.IsZero() {
		return NewPolyOverFieldZero(), true, nil
	}
	if D == nil || D.VarDeriv == nil {
		return nil, false, fmt.Errorf("solveNonlinearCancelConstCoeff: nil derivation")
	}
	if n < 0 {
		return nil, false, nil
	}

	var info *MonomialInfo
	var err error
	if field != nil {
		info, err = AnalyzeMonomialWithField(D, fieldVar, field)
	} else {
		info, err = AnalyzeMonomial(D, fieldVar)
	}
	if err != nil {
		return nil, false, err
	}
	if info.Type != MonomialTypeNonlinear || info.Delta < 2 {
		return nil, false, nil
	}

	Dt := D.VarDeriv[fieldVar]
	if Dt == nil || Dt.IsZero() {
		return nil, false, nil
	}
	if Dt.Den != nil && polyMVContainsVar(Dt.Den, fieldVar) {
		return nil, false, nil
	}

	delta := info.Delta
	etaCoeffs := make([]*RationalFunc, delta+1)
	for j := 0; j <= delta; j++ {
		coeff, ok := dtCoeffAtDegree(Dt, fieldVar, j)
		if !ok {
			return nil, false, nil
		}
		etaCoeffs[j] = coeff
	}

	maxDeg := c.Degree()
	topDeg := n + delta - 1
	if topDeg > maxDeg {
		maxDeg = topDeg
	}

	rows := maxDeg + 1
	cols := n + 2
	aug := NewRFMatrix(rows, cols)

	for k := 0; k <= maxDeg; k++ {
		for i := 0; i <= n; i++ {
			coeff := rationalZero
			if i >= 1 {
				j := k - i + 1
				if j >= 0 && j <= delta {
					eta := etaCoeffs[j]
					if eta != nil && !eta.IsZero() {
						coeff = coeff.Add(eta.Mul(NewRationalFuncFromInt(i)))
					}
				}
			}
			if k-i >= 0 {
				bCoeff := getCoeffAtDegree(b, k-i)
				if bCoeff != nil && !bCoeff.IsZero() {
					coeff = coeff.Add(bCoeff)
				}
			}
			aug.Set(k, i, coeff)
		}
		aug.Set(k, n+1, getCoeffAtDegree(c, k))
	}

	var sol []*RationalFunc
	if field != nil {
		sol, err = SolveLinearSystemAugmentedWithField(aug, field)
	} else {
		sol, err = SolveLinearSystemAugmented(aug)
	}
	if err != nil || len(sol) != n+1 {
		return nil, false, nil
	}

	q := NewPolyOverFieldZero()
	for i := 0; i <= n; i++ {
		ai := sol[i]
		if ai == nil || ai.IsZero() {
			continue
		}
		if i == 0 {
			q = q.Add(NewPolyOverFieldConst(ai))
		} else {
			q = q.Add(NewPolyOverFieldMonomial(fieldVar, ai, i))
		}
	}

	ok, err := VerifyRischDESolutionWithField(q, b, c, D, field)
	if err != nil || !ok {
		return nil, false, nil
	}
	return q, true, nil
}

// nonlinearPDEDegreeBound computes the parametric degree bound for the
// nonlinear cancellation case.
// For Dt = Σ η_j t^j with leading term η_δ t^δ and b with lc(b) = -m·η_δ,
// the degree bound is max(deg(c) - δ + 1, m).
func nonlinearPDEDegreeBound(b, c *PolyOverField, D *DiffOperator, fieldVar string, m int) int {
	degC := 0
	if c != nil {
		degC = c.Degree()
	}
	info, err := AnalyzeMonomial(D, fieldVar)
	if err != nil || info.Type != MonomialTypeNonlinear {
		return m
	}
	delta := info.Delta
	bound1 := degC - delta + 1
	if bound1 < 0 {
		bound1 = 0
	}
	if bound1 > m {
		return bound1
	}
	return m
}

// solveNonlinearCancelRecursive solves Dq + b*q = c for nonlinear extensions
// where q may have non-constant coefficients in k. It iteratively solves
// for each coefficient a_i from the leading term down.
//
// For q = Σ_{i=0}^n a_i t^i, substituting into Dq + bq = c gives:
// D(q) = Σ D(a_i) t^i + Σ i·a_i·Dt·t^{i-1}
//
// With Dt = Σ_{j=0}^δ η_j t^j, this creates a coupled system that can be
// solved by matching coefficients of t^k iteratively.
func solveNonlinearCancelRecursive(b, c *PolyOverField, D *DiffOperator, fieldVar string, n int, field *DifferentialField) (*PolyOverField, bool, error) {
	b = normalizePolyOverFieldInput(b)
	c = normalizePolyOverFieldInput(c)

	if c.IsZero() {
		return NewPolyOverFieldZero(), true, nil
	}
	if D == nil || D.VarDeriv == nil {
		return nil, false, fmt.Errorf("solveNonlinearCancelRecursive: nil derivation")
	}
	if n < 0 {
		return nil, false, nil
	}

	var info *MonomialInfo
	var err error
	if field != nil {
		info, err = AnalyzeMonomialWithField(D, fieldVar, field)
	} else {
		info, err = AnalyzeMonomial(D, fieldVar)
	}
	if err != nil {
		return nil, false, err
	}
	if info.Type != MonomialTypeNonlinear || info.Delta < 2 {
		return nil, false, nil
	}

	Dt := D.VarDeriv[fieldVar]
	if Dt == nil || Dt.IsZero() {
		return nil, false, nil
	}
	if Dt.Den != nil && polyMVContainsVar(Dt.Den, fieldVar) {
		return nil, false, nil
	}

	delta := info.Delta
	etaCoeffs := make([]*RationalFunc, delta+1)
	for j := 0; j <= delta; j++ {
		coeff, ok := dtCoeffAtDegree(Dt, fieldVar, j)
		if !ok {
			return nil, false, nil
		}
		etaCoeffs[j] = coeff
	}

	// Build solution iteratively from degree n down to 0
	q := NewPolyOverFieldZero()
	currentC := c
	coeffs := make([]*RationalFunc, n+1)

	for i := n; i >= 0; i-- {
		// Extract the coefficient of t^(i + delta - 1) from currentC
		// This determines a_i
		targetDegree := i + delta - 1
		cCoeff := getCoeffAtDegree(currentC, targetDegree)
		if cCoeff == nil {
			cCoeff = rationalZero
		}

		// The coefficient of t^(i+delta-1) in D(a_i t^i) + b·a_i t^i comes from:
		// - i·a_i·η_δ (from Dt contribution at degree delta)
		// - Plus b contributions
		bContrib := rationalZero
		for j := 0; j <= b.Degree(); j++ {
			bj := getCoeffAtDegree(b, j)
			if bj == nil || bj.IsZero() {
				continue
			}
			// b_j · a_i contributes to degree i+j
			if i+j == targetDegree {
				bContrib = bContrib.Add(bj)
			}
		}

		// Contribution from D(a_i)·t^i at degree i (only if i == targetDegree)
		// and from i·a_i·Dt at degree i-1+j for each j
		dtContrib := rationalZero
		if i > 0 {
			iRat := NewRationalFuncFromInt(i)
			if delta-1 >= 0 && delta-1 <= delta && i+delta-1 == targetDegree {
				dtContrib = iRat.Mul(etaCoeffs[delta])
			}
		}

		// Total coefficient on a_i for this target degree
		denomCoeff := dtContrib.Add(bContrib)

		if denomCoeff.IsZero() {
			// Need to solve D(a_i) = cCoeff. The effective coefficient here
			// is 0, so this is a pure in-field INTEGRATION problem over k[t]
			// (Bronstein p.211), not a nonzero-b coefficient RDE — its
			// solution may legitimately involve fieldVar, so solve with the
			// original, unrestricted D/field (no subfield descent).
			ai, hasSol, err := RischDEInKRecursiveWithField(rationalZero, cCoeff, D, field, 0)
			if err != nil && errors.Is(err, ErrRischDEUndecided) {
				// This routine is a SEARCH ("no general algorithm", p.214): an undecided
				// sub-problem ends it without a candidate, exactly like an unsolved one.
				// Ferratica-rjcsr.3 made the in-field solver report undecided equations
				// instead of answering "no solution".
				return nil, false, nil
			}
			if err != nil {
				return nil, false, err
			}
			if !hasSol {
				return nil, false, nil
			}
			coeffs[i] = ai
		} else {
			// a_i = cCoeff / denomCoeff, but we need to verify D(a_i) contribution is zero
			ai := cCoeff.Div(denomCoeff)
			// Check if D(a_i) = 0 (constant coefficient)
			Dai := D.DerivRationalFunc(ai)
			if Dai != nil && !Dai.IsZero() {
				// Solve exact coefficient equation in k:
				//   D(a_i) + denomCoeff*a_i = cCoeff.
				// f = denomCoeff is nonzero here (guaranteed by the
				// enclosing else-branch), so this recursive RDE is IN k per
				// Bronstein p.212 — solve over the tower strictly below
				// fieldVar.
				f := denomCoeff
				subD, subField, cerr := cancelCaseSubfieldContext(D, field, fieldVar, f, cCoeff)
				if cerr != nil {
					return nil, false, cerr
				}
				aiSol, hasSol, err := RischDEInKRecursiveWithField(f, cCoeff, subD, subField, 0)
				if err != nil && errors.Is(err, ErrRischDEUndecided) {
					return nil, false, nil // a search: see the integration case above
				}
				if err != nil {
					return nil, false, err
				}
				if !hasSol || aiSol == nil {
					// No exact coefficient solution in k.
					return nil, false, nil
				}
				coeffs[i] = aiSol
			} else {
				coeffs[i] = ai
			}
		}

		// Add a_i t^i to q and update currentC
		if coeffs[i] != nil && !coeffs[i].IsZero() {
			term := NewPolyOverFieldMonomial(fieldVar, coeffs[i], i)
			q = q.Add(term)

			// Subtract D(term) + b·term from currentC
			Dterm, err := D.DerivPolyOverField(term)
			if err != nil {
				return nil, false, err
			}
			bTerm := b.Mul(term)
			currentC = currentC.Sub(Dterm).Sub(bTerm)
		}
	}

	// Verify the solution
	ok, err := VerifyRischDESolutionWithField(q, b, c, D, field)
	if err != nil || !ok {
		return nil, false, nil
	}

	return q, true, nil
}

func nonlinearCancellationIndex(b *PolyOverField, D *DiffOperator, fieldVar string) (int, bool) {
	if D == nil || D.VarDeriv == nil {
		return 0, false
	}
	info, err := AnalyzeMonomial(D, fieldVar)
	if err != nil || info.Type != MonomialTypeNonlinear || info.Delta < 2 {
		return 0, false
	}
	Dt := D.VarDeriv[fieldVar]
	if Dt == nil || Dt.IsZero() {
		return 0, false
	}
	if Dt.Den != nil && polyMVContainsVar(Dt.Den, fieldVar) {
		return 0, false
	}
	etaDelta, ok := dtCoeffAtDegree(Dt, fieldVar, info.Delta)
	if !ok || etaDelta == nil || etaDelta.IsZero() {
		return 0, false
	}
	lcB := b.LeadingCoeff()
	if lcB == nil || lcB.IsZero() {
		return 0, false
	}
	mRF := lcB.Neg().Div(etaDelta)
	return RationalFuncIsNonNegativeInteger(mRF)
}

func dtCoeffAtDegree(Dt *RationalFunc, fieldVar string, degree int) (*RationalFunc, bool) {
	if Dt == nil || Dt.IsZero() {
		return rationalZero, true
	}
	if Dt.Den != nil && polyMVContainsVar(Dt.Den, fieldVar) {
		return nil, false
	}
	numCoeff := extractPolyCoeffAtDegree(Dt.Num, fieldVar, degree)
	denCoeff := extractPolyCoeffAtDegree(Dt.Den, fieldVar, 0)
	if denCoeff == nil || denCoeff.IsZero() {
		return nil, false
	}
	return numCoeff.Div(denCoeff), true
}

// cancelCaseSubfieldContext returns the derivation and field over which the
// recursive coefficient RDE of a §6.6 cancellation case must be solved.
// Bronstein p.212: for D on k[t] with b ∈ k, b ≠ 0, and c ∈ k[t], the
// recursive RischDE(b, lc(c)) is solved IN k — the tower strictly below t.
// Returning the restricted derivation (fieldVar and every generator above it
// removed) is what guarantees termination: candidateRDESolveVars can no
// longer pivot back into t.
//
// This applies ONLY to the nonzero-b coefficient RDE. When the effective b of
// a recursive instance is 0, the equation Ds = lc(c) is instead a pure
// in-field INTEGRATION problem over k[t] (Bronstein p.211: "If b = 0 ... an
// integration problem in k[t]"), whose solution may legitimately involve the
// tower variable itself (e.g. ∫1/x dx = log(x) = t) — callers MUST NOT
// restrict those instances to this subfield; they call
// RischDEInKRecursiveWithField with the original, unrestricted D/field
// instead. (Those b=0 instances are also not part of the non-termination
// cycle this helper fixes: RischDEInKRecursiveWithField's b==0 branch returns
// early via integrateInBaseField and never reaches the general fallback /
// candidateRDESolveVars pivot.)
//
// An error here means the cancellation preconditions were violated by the
// caller (coefficient not in k) — a hard error, matching the existing degree
// check.
func cancelCaseSubfieldContext(D *DiffOperator, field *DifferentialField, fieldVar string, coeffs ...*RationalFunc) (*DiffOperator, *DifferentialField, error) {
	removed := make(map[string]bool, 4)
	removedOrder := make([]string, 0, 4)
	markRemoved := func(v string) {
		if v == "" || removed[v] {
			return
		}
		removed[v] = true
		removedOrder = append(removedOrder, v)
	}

	// Determine whether fieldVar is genuinely one of field's extensions (as
	// opposed to the base variable, or field being nil/unrelated). Only in
	// that case does the field-tower walk below apply; otherwise fall back to
	// the D.VarDeriv fixed-point closure used by legacy (field == nil) callers.
	fieldVarIsExtension := false
	if field != nil {
		for _, ext := range field.Extensions {
			if ext != nil && ext.Var == fieldVar {
				fieldVarIsExtension = true
				break
			}
		}
	}

	var subField *DifferentialField
	if field != nil && fieldVarIsExtension {
		cur := field
		for cur != nil && cur.Contains(fieldVar) {
			markRemoved(cur.GetTopVariable())
			cur = cur.GetSubField()
		}
		subField = cur
	} else {
		// Legacy (field == nil) callers, or fieldVar not tracked by field's
		// extension list: close D.VarDeriv under "derivative mentions a
		// removed var" starting from fieldVar itself.
		markRemoved(fieldVar)
		if D != nil && D.VarDeriv != nil {
			changed := true
			for changed {
				changed = false
				for v, dv := range D.VarDeriv {
					if removed[v] || dv == nil {
						continue
					}
					for _, r := range removedOrder {
						if rationalFuncDependsOnVar(dv, r) {
							markRemoved(v)
							changed = true
							break
						}
					}
				}
			}
		}
		subField = nil
	}

	// Precondition check: every coeff must live in the subfield k, i.e. must
	// not mention fieldVar or anything above it.
	for _, rf := range coeffs {
		if rf == nil {
			continue
		}
		for _, r := range removedOrder {
			if rationalFuncDependsOnVar(rf, r) {
				return nil, nil, fmt.Errorf("PolyRischDECancelPrim: coefficient %v is not in the subfield k (mentions %s); Bronstein §6.6 p.212 preconditions violated", rf, r)
			}
		}
	}

	var subD *DiffOperator
	if subField != nil && subField.DerivOp != nil {
		// The field walk produced an authoritative restriction; it is exactly
		// this restriction by construction (field.go:171, GetSubField).
		subD = subField.DerivOp
	} else {
		// Build a NEW DiffOperator copying D.VarDeriv (and ConstantVars) minus
		// all removed entries. Never mutate D in place.
		subD = &DiffOperator{
			VarDeriv:     make(map[string]*RationalFunc),
			ConstantVars: make(map[string]bool),
		}
		if D != nil {
			for v, dv := range D.VarDeriv {
				if removed[v] {
					continue
				}
				subD.VarDeriv[v] = dv
			}
			for v, cv := range D.ConstantVars {
				if removed[v] {
					continue
				}
				subD.ConstantVars[v] = cv
			}
		}
	}

	return subD, subField, nil
}

// RischDEInK solves the Risch differential equation Dy + b*y = c in the base field k.
// This is used as the base case for recursive RischDE solving.
// For k = Q(x), this involves integration algorithms.
func RischDEInK(b, c *RationalFunc, D *DiffOperator) (*RationalFunc, bool, error) {
	// If c = 0, solution is y = 0
	if c == nil || c.IsZero() {
		return rationalZero, true, nil
	}

	// If b = 0, we need to integrate c: Dy = c
	if b == nil || b.IsZero() {
		// This is a pure integration problem
		y, hasSol, err := integrateInBaseField(c, D)
		if err != nil {
			return nil, false, err
		}
		if hasSol && y != nil {
			residual := D.DerivRationalFunc(y).Sub(c).Simplify()
			if residual.IsZero() || IsZeroConstant(residual) {
				return y, true, nil
			}
			return nil, false, nil
		}
		if hasSol {
			return y, true, nil
		}
		if findBaseVar(D) == "" {
			return solveRDEByGeneralFallback(rationalZero, c, D, nil, "")
		}
		return nil, false, nil
	}

	// For constant b and c, solution is y = c/b if Dy = 0
	if IsConstantWithDerivation(b, D) && IsConstantWithDerivation(c, D) {
		// Check if D is trivial on constants
		// For D = d/dx, constants have Dy = 0
		// So b*y = c => y = c/b
		y := c.Div(b)
		return y, true, nil
	}

	if findBaseVar(D) == "" {
		return solveRDEByGeneralFallback(b, c, D, nil, "")
	}
	return nil, false, nil
}

// maxRDERecursionDepth prevents infinite recursion in RDE solving
const maxRDERecursionDepth = 10

var (
	recursiveGeneralFallbackMu     sync.Mutex
	recursiveGeneralFallbackActive = map[string]int{}
	recursiveInKMu                 sync.Mutex
	recursiveInKActive             = map[string]int{}
)

// rdeReentryEnter marks the equation `key` as being solved by the CALLING goroutine in `active`
// (guarded by mu). It reports reentered = true, marking nothing, when this same goroutine is
// already solving that equation further up its own call stack; otherwise the caller must run
// leave when its solve returns.
//
// The guard is per call stack, not per process (integration_types.go: "package-global depth or
// work state makes concurrent integrations influence one another"; Ferratica-ww4p6). A
// process-wide key made an unrelated goroutine solving the same equation look like a re-entry,
// and a worker abandoned by a timed-out caller kept its equations "active" for every later
// request. Goroutine ids are never reused, so qualifying the key with one is enough. If the id
// cannot be read (goroutineID returns 0) the key stays unqualified, the historic behaviour.
func rdeReentryEnter(mu *sync.Mutex, active map[string]int, key string) (leave func(), reentered bool) {
	if id := goroutineID(); id != 0 {
		key = strconv.FormatUint(id, 10) + "@" + key
	}
	mu.Lock()
	defer mu.Unlock()
	if active[key] > 0 {
		return func() {}, true
	}
	active[key]++
	return func() {
		mu.Lock()
		defer mu.Unlock()
		if active[key] <= 1 {
			delete(active, key)
		} else {
			active[key]--
		}
	}, false
}

// RischDEInKRecursive solves Dy + b*y = c recursively in the coefficient field k.
// This handles nested extensions by descending the field tower.
//
// Parameters:
//   - b: coefficient in Dy + b*y = c (nil or zero means Dy = c)
//   - c: right-hand side
//   - D: the derivation operator
//   - depth: current recursion depth (for loop prevention)
//
// Returns (solution y, hasSolution bool, error).
func RischDEInKRecursive(b, c *RationalFunc, D *DiffOperator, depth int) (*RationalFunc, bool, error) {
	return RischDEInKRecursiveWithField(b, c, D, nil, depth)
}

// RischDEInKRecursiveWithField is the field-aware variant of RischDEInKRecursive.
// When field is provided, residual checks are reduced modulo algebraic constants.
func RischDEInKRecursiveWithField(b, c *RationalFunc, D *DiffOperator, field *DifferentialField, depth int) (*RationalFunc, bool, error) {
	// Prevent infinite recursion
	if depth > maxRDERecursionDepth {
		return nil, false, fmt.Errorf("RischDEInKRecursive: max recursion depth exceeded")
	}

	// Base cases
	if c == nil || c.IsZero() {
		return rationalZero, true, nil
	}

	// Bronstein §5.12 reduces in-field derivative/log-derivative recognition to
	// smaller coefficient-field problems. If this call stack re-enters the exact same
	// Dy + b*y = c instance, the implementation has failed to descend and would loop
	// forever, so the inner call stops. The (nil, false, nil) it returns means only "this
	// call stack is already solving this exact equation, so nothing was decided here": a
	// candidate miss that the caller must treat as undecided, never as a proof that the
	// equation has no solution (and so never as grounds for a non-elementary verdict).
	leave, reentered := rdeReentryEnter(&recursiveInKMu, recursiveInKActive,
		recursiveGeneralFallbackKey(b, c, D, field, "recursive-in-k"))
	if reentered {
		return nil, false, nil
	}
	defer leave()

	// If b = 0, we need to integrate c: Dy = c
	if b == nil || b.IsZero() {
		// This is an in-field INTEGRATION problem (Bronstein p.211/p.212). When c involves an
		// algebraic function generator the base-field routines below would treat that
		// generator as a constant symbol (x is not a monomial over K(y)), so the problem is
		// Trager's, not Chapter 2's: report "not handled" rather than a verdict
		// (rde_algebraic_coefficient_guard.go, Ferratica-cgs9b).
		if gen := algebraicFunctionGeneratorMentioned(nil, c, D, field); gen != "" {
			return nil, false, rdeAlgebraicCoefficientFieldError("in-field integration", gen, b, c)
		}
		// For simple cases, check if c is a derivative
		y, hasSol, err := integrateInBaseField(c, D)
		if err != nil {
			return nil, false, err
		}
		if hasSol && y != nil {
			residual := D.DerivRationalFunc(y).Sub(c).Simplify()
			if (field != nil && IsZeroInField(residual, field)) || residual.IsZero() || IsZeroConstant(residual) {
				return y, true, nil
			}
			return nil, false, nil
		}
		if hasSol {
			return y, true, nil
		}
		// Fast path: if c matches D(v) for a tower variable v, then y=v solves Dy=c. The
		// variables are tried in sorted order so that the choice does not depend on map order.
		if D != nil && D.VarDeriv != nil {
			vars := make([]string, 0, len(D.VarDeriv))
			for v := range D.VarDeriv {
				vars = append(vars, v)
			}
			sort.Strings(vars)
			for _, v := range vars {
				dv := D.VarDeriv[v]
				if dv == nil {
					continue
				}
				if dv.Sub(c).Simplify().IsZero() {
					return NewRationalFunc(NewPolyVar(v), polyOne), true, nil
				}
			}
		}

		// Use guarded general fallback to recover completeness while preventing
		// re-entrancy loops through cancellation->general-RDE->cancellation paths.
		return solveRDEByGeneralFallbackGuarded(rationalZero, c, D, field, "", depth)
	}

	// If both are constants
	if IsConstantWithDerivation(b, D) && IsConstantWithDerivation(c, D) {
		// D(y) = 0 for constants, so b*y = c => y = c/b
		if b.IsZero() {
			return nil, false, nil
		}
		y := c.Div(b)
		return y, true, nil
	}

	// For non-constant cases, we need to check if we're at the base field
	// or need to recurse further down the tower

	// Integrating-factor case: if b is a logarithmic derivative b = D(u)/u in Q(x),
	// then Dy + b*y = c is equivalent to D(u*y) = u*c.
	if u, ok := IsDerivativeOfLog(b, D); ok {
		uc := u.Mul(c)
		intUC, hasInt, err := integrateInBaseField(uc, D)
		// Best-effort: if integration fails internally, fall back to other approaches.
		if err != nil {
			hasInt = false
		}
		if hasInt {
			y := intUC.Div(u)
			residual := D.DerivRationalFunc(y).Add(b.Mul(y)).Sub(c)
			if IsZeroInField(residual, field) || IsZeroConstant(residual) {
				return y, true, nil
			}
		}
	}

	// Try the simple approach: look for a solution of the form y = c/b
	// This works when D(c/b) + b*(c/b) = D(c/b) + c equals c
	// i.e., when D(c/b) = 0
	candidate := c.Div(b)
	Dcandidate := D.DerivRationalFunc(candidate)
	residual := Dcandidate.Add(b.Mul(candidate)).Sub(c)

	if IsZeroInField(residual, field) || IsZeroConstant(residual) {
		return candidate, true, nil
	}

	solveVar := findBaseVar(D)
	if field != nil {
		// Bronstein p.212/p.213: the coefficient equation Ds + bs = lc(c) is solved IN k. Descend
		// to the smallest subfield containing b and c and solve over ITS top generator; the
		// generic solver then descends further on its own (trySolveRDEGeneralInUnusedTopSubfield)
		// and, when that top generator is algebraic, uses the y = u + v*theta decomposition
		// (RischDEGeneral's algebraic branch) instead of Chapter 6 over a non-field. A top
		// generator with zero derivative (an algebraic constant kept as an extension) keeps the
		// base variable, as before (Ferratica-cgs9b).
		if sub, v := descendRDECoefficientField(b, c, field); sub != nil && v != "" {
			field, solveVar = sub, v
		}
	}
	if solveVar == "" {
		return solveRDEByGeneralFallback(b, c, D, field, "")
	}
	if solveVar == findBaseVar(D) {
		// Chapter 6 with the base variable as the monomial assumes a CONSTANT coefficient field.
		// An algebraic function generator in b or c makes that field an algebraic function
		// field (x is algebraic over K(y)), outside p.181: not handled, never "no solution"
		// (rde_algebraic_coefficient_guard.go).
		if gen := algebraicFunctionGeneratorMentioned(b, c, D, field); gen != "" {
			return nil, false, rdeAlgebraicCoefficientFieldError("coefficient RDE over the base variable", gen, b, c)
		}
	}
	y, hasSol, err := RischDEGeneralFromRF(b, c, D, field, solveVar)
	if err != nil && errors.Is(err, errRischDEAlgebraicCoefficientField) {
		return nil, false, err
	}
	if err == nil && hasSol {
		return y, true, nil
	}
	return nil, false, nil
}

func candidateRDESolveVars(b, c *RationalFunc, D *DiffOperator, field *DifferentialField, preferred string) []string {
	candidates := make([]string, 0, 8)
	seen := make(map[string]struct{}, 8)
	add := func(v string) {
		if v == "" {
			return
		}
		if _, ok := seen[v]; ok {
			return
		}
		seen[v] = struct{}{}
		candidates = append(candidates, v)
	}

	add(preferred)
	add(findBaseVar(D))
	if field != nil {
		add(field.GetTopVariable())
	}

	if D != nil && D.VarDeriv != nil {
		var dependent []string
		var all []string
		for v := range D.VarDeriv {
			all = append(all, v)
			if rationalFuncDependsOnVar(b, v) || rationalFuncDependsOnVar(c, v) {
				dependent = append(dependent, v)
			}
		}
		sort.Strings(dependent)
		sort.Strings(all)
		for _, v := range dependent {
			add(v)
		}
		for _, v := range all {
			add(v)
		}
	}

	return candidates
}

func recursiveGeneralFallbackKey(b, c *RationalFunc, D *DiffOperator, field *DifferentialField, preferredVar string) string {
	bStr := ""
	cStr := ""
	if b != nil {
		bStr = b.String()
	}
	if c != nil {
		cStr = c.String()
	}
	top := ""
	if field != nil {
		top = field.GetTopVariable()
	}

	derivParts := make([]string, 0)
	if D != nil && D.VarDeriv != nil {
		var vars []string
		for v := range D.VarDeriv {
			vars = append(vars, v)
		}
		sort.Strings(vars)
		derivParts = make([]string, 0, len(vars))
		for _, v := range vars {
			dv := D.VarDeriv[v]
			dvStr := "0"
			if dv != nil {
				dvStr = dv.String()
			}
			derivParts = append(derivParts, v+"="+dvStr)
		}
	}

	return bStr + "||" + cStr + "||" + top + "||" + preferredVar + "||" + strings.Join(derivParts, ";")
}

// solveRDEByGeneralFallbackGuarded is solveRDEByGeneralFallback behind a re-entry guard for the
// cancellation -> general RDE -> cancellation cycle. When the calling stack is already inside
// the general fallback for this exact equation it returns (nil, false, nil), which means only
// "this call stack is already solving this exact equation, so nothing was decided here": a
// candidate miss that the caller must treat as undecided, never as a proof of no solution.
func solveRDEByGeneralFallbackGuarded(b, c *RationalFunc, D *DiffOperator, field *DifferentialField, preferredVar string, depth int) (*RationalFunc, bool, error) {
	if depth > maxRDERecursionDepth {
		return nil, false, fmt.Errorf("solveRDEByGeneralFallbackGuarded: max recursion depth exceeded")
	}
	leave, reentered := rdeReentryEnter(&recursiveGeneralFallbackMu, recursiveGeneralFallbackActive,
		recursiveGeneralFallbackKey(b, c, D, field, preferredVar))
	if reentered {
		return nil, false, nil
	}
	defer leave()

	return solveRDEByGeneralFallback(b, c, D, field, preferredVar)
}

func solveRDEByGeneralFallback(b, c *RationalFunc, D *DiffOperator, field *DifferentialField, preferredVar string) (*RationalFunc, bool, error) {
	candidates := candidateRDESolveVars(b, c, D, field, preferredVar)
	var firstErr error
	for _, solveVar := range candidates {
		y, hasSol, err := RischDEGeneralFromRF(b, c, D, field, solveVar)
		if err != nil {
			if firstErr == nil {
				firstErr = err
			}
			continue
		}
		if !hasSol || y == nil {
			continue
		}
		residual := D.DerivRationalFunc(y).Add(b.Mul(y)).Sub(c).Simplify()
		if field != nil {
			if IsZeroInField(residual, field) || IsZeroConstant(residual) {
				return y, true, nil
			}
		} else if residual.IsZero() || IsZeroConstant(residual) {
			return y, true, nil
		}
	}
	if firstErr != nil {
		return nil, false, firstErr
	}
	return nil, false, nil
}

// integrateInBaseField attempts to integrate a RationalFunc in the base field Q(x).
// Returns (integral, exists, error).
// For rational functions, this uses Hermite reduction and Rothstein-Trager.
func integrateInBaseField(f *RationalFunc, D *DiffOperator) (*RationalFunc, bool, error) {
	if f == nil || f.IsZero() {
		return rationalZero, true, nil
	}

	// Find the base variable
	baseVar := findBaseVar(D)
	if baseVar == "" {
		// No base variable with D(v)=1: this routine cannot integrate in a rational
		// base field model, so report "no solution in base field" without fabricating
		// a variable.
		return nil, false, nil
	}

	// For constants, integral is c*x
	if IsConstantWithDerivation(f, D) {
		// ∫ c dx = c*x
		x := NewPolyVar(baseVar)
		y := NewRationalFunc(x.Mul(f.Num), f.Den).Simplify()
		residual := D.DerivRationalFunc(y).Sub(f).Simplify()
		if residual.IsZero() || IsZeroConstant(residual) {
			return y, true, nil
		}
	}

	// For polynomials, use power rule
	if f.Den.IsOne() {
		// f is a polynomial
		integral := integratePolyMV(f.Num, D)
		if integral != nil {
			y := NewRationalFunc(integral, polyOne).Simplify()
			residual := D.DerivRationalFunc(y).Sub(f).Simplify()
			if residual.IsZero() || IsZeroConstant(residual) {
				return y, true, nil
			}
		}
	}

	// For general rational functions, use full Hermite + Rothstein-Trager
	// Convert the numerator and denominator of f separately to PolyOverField
	fNumPoly := convertPolyMVToPolyOverField(f.Num, baseVar)
	fDenPoly := convertPolyMVToPolyOverField(f.Den, baseVar)

	// Create a base differential field for Q(baseVar)
	field := NewDifferentialField(baseVar)

	// Call the main integration routine for the base case
	result, err := integrateBaseCase(fNumPoly, fDenPoly, field, NoOpTracer{})
	if err != nil {
		return nil, false, err
	}

	if !result.IsElementary {
		return nil, false, nil
	}

	// If there are log parts, the integral is not purely rational in Q(x)
	// (it involves logarithms), so we return "no purely rational solution"
	if len(result.LogParts) > 0 {
		return nil, false, nil
	}

	// Convert the rational part back to RationalFunc
	integralRF := polyOverFieldToRationalFunc(result.RationalPartNum, result.RationalPartDen)
	if integralRF == nil {
		return nil, false, nil
	}

	// Defensive verification: ensure returned rational part differentiates to f.
	// This rejects cases where integrateBaseCase provided only a partial rational
	// component and the remaining elementary part is logarithmic/arctan.
	residual := D.DerivRationalFunc(integralRF).Sub(f).Simplify()
	if !residual.IsZero() && !IsZeroConstant(residual) {
		return nil, false, nil
	}

	return integralRF, true, nil
}

// findBaseVar finds the base variable from a DiffOperator.
// The base variable is the one where D(x) = 1.
func findBaseVar(D *DiffOperator) string {
	if D == nil || D.VarDeriv == nil {
		return ""
	}
	candidates := make([]string, 0, len(D.VarDeriv))
	for v, dv := range D.VarDeriv {
		if dv != nil && dv.IsOne() {
			candidates = append(candidates, v)
		}
	}
	if len(candidates) > 0 {
		for _, v := range candidates {
			if v == "x" {
				return "x"
			}
		}
		sort.Strings(candidates)
		return candidates[0]
	}

	// No variable with D(v)=1: there is no valid base integration variable.
	return ""
}

// integratePolyMV integrates a polynomial using the power rule.
// For ∫ p(x) dx where p is a polynomial in x, we use:
// ∫ (a_n*x^n + ... + a_0) dx = a_n*x^(n+1)/(n+1) + ... + a_0*x
func integratePolyMV(p *PolyMV, D *DiffOperator) *PolyMV {
	if p == nil || p.IsZero() {
		return polyZero
	}

	baseVar := findBaseVar(D)
	if baseVar == "" {
		return nil
	}

	if p.IsConstant() {
		// ∫ c dx = c*x
		return NewPolyVar(baseVar).Mul(p)
	}

	// Check if the polynomial is in the base variable
	if p.Var != baseVar {
		// The polynomial is in a different variable - treat as constant w.r.t. baseVar
		// ∫ p(y) dx = p(y) * x (where p doesn't depend on x)
		return NewPolyVar(baseVar).Mul(p)
	}

	// For polynomial in baseVar:
	// ∫ (a_n*x^n + ... + a_0) dx = a_n*x^(n+1)/(n+1) + ... + a_0*x
	result := polyZero

	// Integrate each term
	for t := p.Head; t != nil; t = t.Next {
		// ∫ coeff * x^exp dx = coeff * x^(exp+1) / (exp+1)
		// (coeff is treated as constant w.r.t. x)
		newExp := t.Exp + 1
		divisor := big.NewRat(int64(newExp), 1)

		// Scale coefficient by 1/(exp+1)
		var newCoeff *PolyMV
		if t.Coeff.IsConstant() {
			newCoeff = NewPolyConst(new(big.Rat).Quo(t.Coeff.Const, divisor))
		} else {
			// Coefficient is not constant - scale it by 1/(exp+1)
			invDivisor := new(big.Rat).Inv(divisor)
			newCoeff = t.Coeff.Mul(NewPolyConst(invDivisor))
		}

		term := &PolyMV{
			Var:  p.Var,
			Head: newTermMV(newCoeff, newExp, nil),
		}
		result = result.Add(term)
	}

	// Integrate constant term: ∫ c dx = c*x
	if p.Const != nil && p.Const.Sign() != 0 {
		constTerm := &PolyMV{
			Var:  p.Var,
			Head: newTermMV(NewPolyConst(p.Const), 1, nil),
		}
		result = result.Add(constTerm)
	}

	return result
}

// NewRationalFuncFromBigRat creates a RationalFunc from a big.Rat.
func NewRationalFuncFromBigRat(r *big.Rat) *RationalFunc {
	if r == nil || r.Sign() == 0 {
		return rationalZero
	}
	return NewRationalConst(r)
}
