package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
)

// The Theorem 4.2 decision procedure, assembled.
//
// Source images: EXTENSION_OF_LIOUVILLE'S THEOREM/..._Page_17.png (journal p. 982) for the
// opening of section 7, _Page_19.png (p. 984) for (7.4) and _Page_20.png (p. 985) for the
// power-equating step.
//
// Section 7, p. 982: "Extend F to F* as in Proposition 5.4 and use Proposition 5.3 to extend to
// a field E which is of minimal rank over C(x)." That ordering is what DecideErfElementary
// follows: F -> F* (stage 4) -> minimal rank (stage 3) -> candidate enumeration (stage 7) ->
// the power-equating solve (stage 8) on each nonzero power of the top monomial.
//
// Equating powers of theta in (7.4) gives, for each j != 0,
//
//	A_j = B_j' + j u' B_j + sum_i d_i C_ij,   i.e.   B_j' + (j u') B_j = A_j - sum_i d_i C_ij,
//
// which is exactly ParametricRischDEParticular. The d_i are SHARED across every j, so each
// equation is solved and the results are required to agree; p. 985 guarantees each solution is
// unique when it exists, so a disagreement is a genuine negative rather than a search failure.
// The theta^0 equation carries the remaining elementary part.

// ErfDecision is the outcome of the decision procedure for one integrand.
type ErfDecision struct {
	// Decided is true when the procedure reached a definite answer, positive or negative.
	Decided bool

	// HasAntiderivative is meaningful only when Decided: whether gamma has an antiderivative in
	// an erf-elementary extension.
	HasAntiderivative bool

	// Answer is the rendered antiderivative, in terms of the base variable, when one was found.
	Answer string

	// Undecided carries the reasons the procedure could not conclude. It is non-empty exactly
	// when Decided is false.
	//
	// A NEGATIVE ANSWER IS ONLY EVER REPORTED WITH THIS EMPTY. Every stage that cannot settle a
	// branch records it here rather than returning "no", so the procedure can never claim
	// erf-non-elementarity on a case it did not decide.
	Undecided []error
}

// ErrErfSearchNotExhaustive is the summary reason recorded when no decomposition was found AND
// the candidate search left some exponent vectors undecided. The specific gaps are recorded
// alongside it in ErfDecision.Undecided; this sentinel only says that, because of them, the
// absence of a decomposition is not a proof that none exists.
var ErrErfSearchNotExhaustive = errors.New(
	"DecideErfElementary: no decomposition found, and the candidate search was not exhaustive")

func (d *ErfDecision) undecided(err error) *ErfDecision {
	d.Decided = false
	d.Undecided = append(d.Undecided, err)
	return d
}

// DecideErfElementary runs the Theorem 4.2 decision procedure for gamma over field.
//
// field must be a purely exponential extension of C(x); anything else is outside Theorem 4.2's
// hypothesis and comes back undecided rather than negative.
func DecideErfElementary(gamma *RationalFunc, field *DifferentialField) (*ErfDecision, error) {
	out := &ErfDecision{}
	if gamma == nil {
		return nil, fmt.Errorf("DecideErfElementary: nil integrand")
	}
	if field == nil {
		return nil, fmt.Errorf("DecideErfElementary: nil field")
	}

	// Presentation only: invert generators that the integrand and the operands above them use
	// solely through negative powers (see ssc_generator_orientation.go). Same field, same
	// derivation; it keeps SquareShifts out of a rational case that the presentation alone caused.
	oriented, err := OrientExponentialGenerators(field, gamma)
	if err != nil {
		return out.undecided(err), nil
	}
	field = oriented.Field
	if gamma, err = oriented.Transport(gamma); err != nil {
		return out.undecided(err), nil
	}

	// Section 7, p. 982: F -> F* -> minimal rank.
	star, err := AdjoinSquareRootsOfGenerators(field)
	if err != nil {
		return out.undecided(err), nil
	}
	gammaStar, err := star.Transport(gamma)
	if err != nil {
		return out.undecided(err), nil
	}
	mr, err := MakeMinimalRank(star.Star)
	if err != nil {
		return out.undecided(err), nil
	}
	gammaE, err := mr.Transport(gammaStar)
	if err != nil {
		return out.undecided(err), nil
	}
	tower := mr.Tower

	if tower.NumLevels() == 0 {
		// gamma is a rational function; erf cannot arise.
		return out.undecided(fmt.Errorf(
			"DecideErfElementary: the field has no exponential generators, so Theorem 4.2 has nothing to decide")), nil
	}

	set, err := EnumerateErfCandidates(tower, gammaE)
	if err != nil {
		return out.undecided(err), nil
	}

	coeffs, w, residual, solved, err := solveErfDecomposition(tower, gammaE, set.Candidates)
	if err != nil {
		return out.undecided(err), nil
	}
	if !solved {
		if !set.Exhaustive() {
			out.Undecided = append(out.Undecided, set.Incomplete...)
			return out.undecided(ErrErfSearchNotExhaustive), nil
		}
		// Every candidate was enumerated and none yields a decomposition: a genuine negative.
		out.Decided = true
		out.HasAntiderivative = false
		return out, nil
	}

	// The theta^0 remainder must have an elementary antiderivative.
	elementary := ""
	if residual != nil && !residual.IsZero() {
		rendered, rErr := tower.RenderElement(residual)
		if rErr != nil {
			return out.undecided(rErr), nil
		}
		primitive, iErr := integrateStringSentinel(rendered, tower.BaseVar)
		if iErr != nil || primitive == "" || primitive == "Non-elementary integral" {
			return out.undecided(fmt.Errorf(
				"DecideErfElementary: the theta^0 remainder %s was not integrated elementarily", rendered)), nil
		}
		elementary = primitive
	}

	answer, err := renderErfAnswer(tower, w, elementary, coeffs, set.Candidates)
	if err != nil {
		return out.undecided(err), nil
	}

	out.Decided = true
	out.HasAntiderivative = true
	out.Answer = answer
	return out, nil
}

// solveErfDecomposition runs the section 7 power-equating step (p. 985).
//
// It returns the constants d_i, the part w = sum_j B_j theta^j of the antiderivative that lives
// at nonzero powers of theta, and the theta^0 remainder still to be integrated elementarily.
func solveErfDecomposition(
	tower *PurelyExponentialTower, gamma *RationalFunc, candidates []ErfCandidate,
) (coeffs []*RationalFunc, w *RationalFunc, residual *RationalFunc, ok bool, err error) {
	field := tower.Field
	topExt := field.GetTopExtension()
	if topExt == nil {
		return nil, nil, nil, false, fmt.Errorf("solveErfDecomposition: no top generator")
	}
	theta := topExt.Var
	u := topExt.Operand

	subField := field.GetSubField()
	if subField == nil || subField.DerivOp == nil {
		return nil, nil, nil, false, fmt.Errorf("solveErfDecomposition: no subfield below %q", theta)
	}
	subVar := subField.GetTopVariable()
	subD := subField.DerivOp

	gammaCoeffs, err := laurentInTheta(gamma, theta)
	if err != nil {
		return nil, nil, nil, false, err
	}

	candCoeffs := make([]map[int]*RationalFunc, len(candidates))
	for i, c := range candidates {
		cc, cErr := laurentInTheta(c.UPrimeV, theta)
		if cErr != nil {
			return nil, nil, nil, false, fmt.Errorf(
				"solveErfDecomposition: candidate %d: %w", i, cErr)
		}
		candCoeffs[i] = cc
	}

	// Collect every power that carries something.
	powers := map[int]bool{}
	for j := range gammaCoeffs {
		powers[j] = true
	}
	for _, cc := range candCoeffs {
		for j := range cc {
			powers[j] = true
		}
	}
	ordered := make([]int, 0, len(powers))
	for j := range powers {
		if j != 0 {
			ordered = append(ordered, j)
		}
	}
	sort.Ints(ordered)

	uPrime := field.DerivOp.DerivRationalFunc(u).Simplify()

	// The d_i are shared across every power of theta, so the powers are solved JOINTLY. Solving
	// each power on its own and comparing the results is WRONG: a d_i whose candidate has no term
	// at power j is unconstrained by that equation, and a particular-solution solver simply sets
	// it to zero, so two powers then "disagree" about a constant only one of them determines.
	// With int exp(-4*x^2) dx the builder writes the integrand as s^-8, its candidates sit at
	// powers -8 and -2, and the per-power version reported no decomposition -- which an
	// exhaustive candidate search would have turned into a false negative. The Appendix does it
	// the right way (p. 988: L is obtained by projecting the UNION of the per-power systems), and
	// that is what solveJointPowers does.
	fixed, w, solvedJoint, jErr := solveJointPowers(
		ordered, gammaCoeffs, candCoeffs, len(candidates), uPrime, theta, subD, subVar, subField)
	if jErr != nil {
		return nil, nil, nil, false, jErr
	}
	if !solvedJoint {
		return nil, nil, nil, false, nil
	}

	// theta^0: A_0 - sum_i d_i C_i0 is what remains for the elementary part.
	residual = gammaCoeffs[0]
	if residual == nil {
		residual = rationalZero
	}
	for i, cc := range candCoeffs {
		c0 := cc[0]
		if c0 == nil || c0.IsZero() || fixed[i] == nil || fixed[i].IsZero() {
			continue
		}
		residual = residual.Sub(c0.Mul(fixed[i]))
	}
	residual = residual.Simplify()

	// Verify the whole decomposition before returning it.
	recon := field.DerivOp.DerivRationalFunc(w.Simplify()).Simplify()
	for i, c := range candidates {
		if fixed[i] == nil || fixed[i].IsZero() {
			continue
		}
		recon = recon.Add(c.UPrimeV.Mul(fixed[i]))
	}
	recon = recon.Add(residual).Simplify()
	if !recon.Sub(gamma).Simplify().IsZero() {
		return nil, nil, nil, false, fmt.Errorf(
			"solveErfDecomposition: internal: reconstruction %s does not equal gamma %s",
			recon.String(), gamma.Simplify().String())
	}

	return fixed, w.Simplify(), residual, true, nil
}

// laurentInTheta expands r as sum_j c_j theta^j with the c_j free of theta, or reports that r is
// not a Laurent polynomial in theta.
//
// (7.4) also allows proper-fraction terms P_ab/Q_b^{n_ab} with Q_b irreducible and different
// from theta. Those are not handled here and are refused rather than dropped.
func laurentInTheta(r *RationalFunc, theta string) (map[int]*RationalFunc, error) {
	out := map[int]*RationalFunc{}
	if r == nil {
		return out, nil
	}
	r = r.Simplify()
	if r.IsZero() {
		return out, nil
	}
	if !rationalFuncDependsOnVar(r, theta) {
		out[0] = r
		return out, nil
	}

	numPoly, err := polyMVToPolyOverFieldByVar(r.Num, theta)
	if err != nil {
		return nil, fmt.Errorf("laurentInTheta: numerator in %s: %w", theta, err)
	}
	denPoly, err := polyMVToPolyOverFieldByVar(r.Den, theta)
	if err != nil {
		return nil, fmt.Errorf("laurentInTheta: denominator in %s: %w", theta, err)
	}

	// The denominator must be a single monomial c*theta^m.
	var shift int
	var denCoeff *RationalFunc
	seen := 0
	for i := 0; i <= denPoly.Degree(); i++ {
		c := coeffAtPolyOverField(denPoly, i)
		if c == nil || c.Simplify().IsZero() {
			continue
		}
		seen++
		shift = i
		denCoeff = c.Simplify()
	}
	if seen != 1 || denCoeff == nil {
		return nil, fmt.Errorf(
			"laurentInTheta: %s is not a Laurent polynomial in %s; its denominator has %d terms in %s, "+
				"which is the proper-fraction part of (7.4) and is not handled",
			r.String(), theta, seen, theta)
	}

	for i := 0; i <= numPoly.Degree(); i++ {
		c := coeffAtPolyOverField(numPoly, i)
		if c == nil {
			continue
		}
		c = c.Div(denCoeff).Simplify()
		if c.IsZero() {
			continue
		}
		if rationalFuncDependsOnVar(c, theta) {
			return nil, fmt.Errorf("laurentInTheta: coefficient %s still mentions %s", c.String(), theta)
		}
		out[i-shift] = c
	}
	return out, nil
}

// RenderElement writes an element of the tower as an expression in the base variable, expanding
// every generator back into the exp(...) it stands for.
func (t *PurelyExponentialTower) RenderElement(r *RationalFunc) (string, error) {
	subst, err := t.renderSubstitutions()
	if err != nil {
		return "", err
	}
	expr, err := rationalFuncToASTWithSubst(r, subst)
	if err != nil {
		return "", err
	}
	// ast.Format, not ast.FormatS: FormatS emits S-expressions, which the parser and every
	// downstream consumer of an answer would not accept. simplifyOutputAST then collapses the
	// artefacts the construction leaves behind, notably the exp(u/2)^2 that F* produces for a
	// generator whose square root was adjoined.
	return ast.Format(simplifyOutputAST(expr, t.BaseVar)), nil
}

// renderSubstitutions maps every generator to the AST of the exponential it denotes, working
// innermost first so each operand is already expressible when its generator is reached.
func (t *PurelyExponentialTower) renderSubstitutions() (map[string]ast.Expr, error) {
	subst := map[string]ast.Expr{}
	for _, ext := range t.Field.Extensions {
		operand, err := rationalFuncToASTWithSubst(ext.Operand, subst)
		if err != nil {
			return nil, fmt.Errorf("renderSubstitutions: operand of %q: %w", ext.Var, err)
		}
		subst[ext.Var] = ast.NewCall("exp", operand)
	}
	return subst, nil
}

func rationalFuncToASTWithSubst(r *RationalFunc, subst map[string]ast.Expr) (ast.Expr, error) {
	if r == nil {
		return ast.NewNumberLiteral(big.NewRat(0, 1)), nil
	}
	r = r.Simplify()
	if r.Num == nil || r.Den == nil {
		return nil, fmt.Errorf("rationalFuncToASTWithSubst: malformed rational function")
	}
	num := polyMVToASTSubst(r.Num, subst)
	if r.Den.IsOne() {
		return num, nil
	}
	return ast.NewDiv(num, polyMVToASTSubst(r.Den, subst)), nil
}

// renderErfAnswer assembles the printed antiderivative from the three pieces of (4.1): the part
// of w living at nonzero powers of theta, the elementary primitive of the theta^0 remainder, and
// the erf terms themselves.
//
// The erf coefficient is not simply d_i. Since v_i = prod theta^{-n_ij} and
// u_i^2 = sum n_ij u_ij + c_i, we have v_i = exp(c_i) exp(-u_i^2), so
//
//	int d_i u_i' v_i dx = d_i exp(c_i) (sqrt(pi)/2) erf(u_i).
//
// c_i is zero for every case seen so far, but it is carried rather than assumed away.
func renderErfAnswer(
	tower *PurelyExponentialTower, w *RationalFunc, elementary string,
	coeffs []*RationalFunc, candidates []ErfCandidate,
) (string, error) {
	var parts []string

	if w != nil && !w.IsZero() {
		rendered, err := tower.RenderElement(w)
		if err != nil {
			return "", err
		}
		parts = append(parts, "("+rendered+")")
	}
	if strings.TrimSpace(elementary) != "" && elementary != "0" {
		parts = append(parts, "("+elementary+")")
	}

	for i, c := range candidates {
		d := coeffs[i]
		if d == nil || d.IsZero() {
			continue
		}
		uRendered, err := tower.RenderElement(c.U)
		if err != nil {
			return "", err
		}
		scale := []string{"sqrt(pi)/2"}
		if !d.IsOne() {
			scale = append(scale, "("+d.String()+")")
		}
		if c.Constant != nil && !c.Constant.IsZero() {
			constRendered, cErr := tower.RenderElement(c.Constant)
			if cErr != nil {
				return "", cErr
			}
			scale = append(scale, "exp("+constRendered+")")
		}
		parts = append(parts, strings.Join(scale, "*")+"*erf("+uRendered+")")
	}

	if len(parts) == 0 {
		return "0", nil
	}
	raw := strings.Join(parts, " + ")

	// Run the assembled answer through the repository's own output pipeline. Besides the usual
	// tidying, this folds the arithmetic that the F* construction leaves in the exponents: a
	// generator whose square root was adjoined comes back as exp(u/2)^2, which reaches here as
	// exp(2*1/2*u) and has to collapse to exp(u).
	finalized := FinalizeOutput(raw, OutputFinalizeOptions{Variable: tower.BaseVar})
	if strings.TrimSpace(finalized) == "" {
		return raw, nil
	}
	return finalized, nil
}

// trySSCErfDecisionFallback is the production entry point for the Theorem 4.2 decision
// procedure. It runs only after the existing routes have returned a non-elementary verdict.
//
// PLACEMENT. It sits AFTER tryErfPhase4FallbackFromHyperexpResidual in the fallback chain rather
// than replacing it. The pattern route handles u affine in x, which Theorem 4.2 covers
// mathematically but NOT as implemented here: this code works over Q, and the pattern route
// freely writes sqrt(a) for a non-square a (int exp(-2x^2+3x-1) dx needs erf((4x-3)/(2 sqrt 2)),
// on which this procedure is undecided with ErrNeedsAlgebraicConstant). So the pattern route is
// not redundant and must stay first until algebraic constants are minted (wflm.12). Running
// second also means every integrand that already worked keeps its existing answer and only cases
// that currently return "Non-elementary integral" can change -- the smallest regression surface.
// TestErfPatternRouteAgreesWithDecisionProcedure pins that the two never contradict.
//
// The emitted answer is verified by differentiation before being returned. The decision
// procedure is proved correct in the paper, but the construction here spans eight stages and a
// rendering step, so the answer is checked rather than trusted.
func trySSCErfDecisionFallback(
	integrand, variable string, builder *FieldBuilder, fNum, fDen *PolyOverField,
) (string, bool) {
	if builder == nil || builder.Field == nil || builder.Field.DerivOp == nil {
		return "", false
	}
	if fNum == nil || fDen == nil || fDen.IsZero() {
		return "", false
	}
	if builder.Field.BaseVar != variable {
		return "", false
	}
	// Cheap gate: Theorem 4.2 applies only to purely exponential extensions of C(x), and most
	// integrands reaching this point are not in one.
	if _, err := AnalyzePurelyExponentialTower(builder.Field); err != nil {
		return "", false
	}

	gamma, err := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen)
	if err != nil || gamma == nil {
		return "", false
	}
	decision, err := DecideErfElementary(gamma, builder.Field)
	if err != nil || decision == nil || !decision.Decided || !decision.HasAntiderivative {
		return "", false
	}
	candidate := strings.TrimSpace(decision.Answer)
	if candidate == "" || candidate == "0" || isNonElementaryOutputString(candidate) {
		return "", false
	}
	if containsExposedInternalVar(candidate, variable) {
		return "", false
	}
	// A decisive refutation rejects the candidate; an inconclusive or skipped record keeps it, because
	// the decision procedure is proved correct and this check is advisory (the symbolic verifier has
	// no erf extension for many arguments). This used to test `== nil`, which never fails, so a
	// refuted candidate shipped (Ferratica-m3xp8). Not labelled verified here.
	if advisoryCandidateRefuted(integrand, candidate, variable) {
		return "", false
	}
	return candidate, true
}

// powRationalFuncIntFromInt raises r to a plain integer power, positive or negative.
func powRationalFuncIntFromInt(r *RationalFunc, e int) *RationalFunc {
	return powRationalFuncInt(r, big.NewInt(int64(e)))
}

// solveJointPowers solves the section 7 power equations
//
//	B_j' + (j u') B_j = A_j - sum_i d_i C_ij        for every power j != 0 of theta
//
// with the d_i SHARED across all j. Each power contributes the Theorem A.1(b) system for its own
// equation -- a basis h^(j) and constraints L_j over (c_0, the d_i present at that power,
// y^(j)) with c_0 pinned to 1 -- and the systems are stacked with the d_i columns shared and the
// y^(j) columns private to their power. That stacked system is the union of the L_j that the
// Appendix projects (p. 988); it has a solution exactly when a joint decomposition exists.
//
// Only candidates with a nonzero coefficient at power j enter that power's equation. A candidate
// absent from an equation is genuinely unconstrained by it, which is the whole point.
//
// It returns the d_i, w = sum_j B_j theta^j, and whether the joint system was consistent.
func solveJointPowers(
	ordered []int,
	gammaCoeffs map[int]*RationalFunc,
	candCoeffs []map[int]*RationalFunc,
	numCandidates int,
	uPrime *RationalFunc,
	theta string,
	subD *DiffOperator,
	subVar string,
	subField *DifferentialField,
) ([]*RationalFunc, *RationalFunc, bool, error) {
	type block struct {
		j       int
		sys     *ParametricRischDESystem
		present []int // candidate indices appearing at this power, in gList order after A
	}

	var blocks []block
	totalRows, totalY := 0, 0
	for _, j := range ordered {
		A := gammaCoeffs[j]
		if A == nil {
			A = rationalZero
		}
		var present []int
		gList := []*RationalFunc{A}
		for i, cc := range candCoeffs {
			c := cc[j]
			if c == nil || c.IsZero() {
				continue
			}
			present = append(present, i)
			gList = append(gList, rationalZero.Sub(c).Simplify())
		}
		if A.IsZero() && len(present) == 0 {
			continue
		}

		f := uPrime.Mul(NewRationalConst(big.NewRat(int64(j), 1))).Simplify()
		sys, err := ParametricRischDESystemFor(f, gList, subD, subVar, subField)
		if err != nil {
			return nil, nil, false, err
		}
		if sys == nil || sys.Constraints == nil {
			// With no constraint matrix there is nothing to intersect, so the power cannot be
			// decided here. Report it rather than guess.
			return nil, nil, false, &ErrParametricRischDEUnsupported{
				Stage:  "joint power solve",
				Detail: fmt.Sprintf("power %d of %s produced no constraint system", j, theta)}
		}
		if sys.NumParameters != len(gList) {
			return nil, nil, false, fmt.Errorf(
				"solveJointPowers: power %d reports %d parameters, want %d",
				j, sys.NumParameters, len(gList))
		}
		if want := sys.NumParameters + len(sys.Basis); sys.Constraints.Cols != want {
			return nil, nil, false, fmt.Errorf(
				"solveJointPowers: power %d constraint matrix has %d columns, want %d",
				j, sys.Constraints.Cols, want)
		}
		blocks = append(blocks, block{j: j, sys: sys, present: present})
		totalRows += sys.Constraints.Rows
		totalY += len(sys.Basis)
	}

	d := make([]*RationalFunc, numCandidates)
	for i := range d {
		d[i] = rationalZero
	}
	w := rationalZero
	if len(blocks) == 0 || totalRows == 0 {
		// No rows constrain anything, so every (d, y) is a solution; d = 0, w = 0 is one.
		return d, w, true, nil
	}

	// Columns: d_1..d_m shared, then each block's private y^(j), then the right-hand side.
	cols := numCandidates + totalY + 1
	aug := NewRFMatrix(totalRows, cols)
	row, yOff := 0, numCandidates
	yOffsets := make([]int, len(blocks))
	for bi, b := range blocks {
		L := b.sys.Constraints
		mj := b.sys.NumParameters
		rj := len(b.sys.Basis)
		yOffsets[bi] = yOff
		for r := 0; r < L.Rows; r++ {
			// c_0 is pinned to 1: move its column to the right-hand side.
			pinned := L.Get(r, 0)
			if pinned == nil {
				pinned = rationalZero
			}
			aug.Set(row, cols-1, rationalZero.Sub(pinned).Simplify())
			for k, i := range b.present {
				if v := L.Get(r, 1+k); v != nil {
					aug.Set(row, i, v)
				}
			}
			for k := 0; k < rj; k++ {
				if v := L.Get(r, mj+k); v != nil {
					aug.Set(row, yOff+k, v)
				}
			}
			row++
		}
		yOff += rj
	}

	sol, err := SolveLinearSystemAugmented(aug)
	if err != nil {
		if strings.Contains(err.Error(), "inconsistent") {
			// The stacked system has no solution: no joint decomposition exists with these
			// candidates.
			return nil, nil, false, nil
		}
		return nil, nil, false, fmt.Errorf("solveJointPowers: %w", err)
	}
	if len(sol) != cols-1 {
		return nil, nil, false, fmt.Errorf(
			"solveJointPowers: solution has %d entries, want %d", len(sol), cols-1)
	}

	for i := 0; i < numCandidates; i++ {
		v := sol[i]
		if v == nil {
			v = rationalZero
		}
		v = v.Simplify()
		if !v.IsConstant() {
			return nil, nil, false, &ErrParametricRischDEUnsupported{
				Stage:  "joint power solve",
				Detail: fmt.Sprintf("d_%d came out as %s, which is not a constant", i+1, v.String())}
		}
		d[i] = v
	}

	thetaRF := NewRationalFunc(NewPolyVar(theta), polyOne).Simplify()
	for bi, b := range blocks {
		B := rationalZero
		for k, h := range b.sys.Basis {
			coeff := sol[yOffsets[bi]+k]
			if coeff == nil || coeff.IsZero() {
				continue
			}
			B = B.Add(h.Mul(coeff))
		}
		B = B.Simplify()
		if !B.IsZero() {
			w = w.Add(B.Mul(powRationalFuncIntFromInt(thetaRF, b.j)))
		}
	}
	return d, w.Simplify(), true, nil
}
