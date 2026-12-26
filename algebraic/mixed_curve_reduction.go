package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// Coordinates in a local or global basis. Recompose before using them
// for a pole order, including when the basis contains denominators.
func mixedCoordinates(f *AlgebraicFunction, b *IntegralBasis) (mxPoly, bool) {
	if f == nil || b == nil || b.Extension != f.Extension || len(b.Elements) != b.Extension.MinimalPoly.Degree() {
		return nil, false
	}
	c, err := getCoordinates(f, b, nil)
	if err != nil || len(c) != len(b.Elements) {
		return nil, false
	}
	if !polyOverFieldVanishes(mixedRecompose(b, c).Rep.Sub(f.Rep)) {
		return nil, false
	}
	return c, true
}

func mixedRecompose(b *IntegralBasis, c mxPoly) *AlgebraicFunction {
	v := NewAlgebraicFunction(nil, b.Extension)
	for i, w := range b.Elements {
		if !mxRFZero(mxAt(c, i)) {
			v = v.Add(w.Scale(c[i]))
		}
	}
	return v
}

// Bronstein 1990, pp.143–146, (E₃), (S_log). Normalized trace
// π=Tr/n commutes with D and fixes the base. Hence the scalar
// equation is πf = D(πv) + Σ d_j Dlog v_j, while the ENTIRE
// trace-zero subsystem is D(v−πv) = f−πf. This splits the first
// row without assuming that the other basis elements are eigenvectors.
func mixedCurveLogSystem(f *AlgebraicFunction, D *polynomial.DiffOperator, field *polynomial.DifferentialField) *GlobalAlgebraicPartResult {
	decline := func(why string) *GlobalAlgebraicPartResult {
		return &GlobalAlgebraicPartResult{Status: GlobalAlgebraicPartDeclined, Reason: why}
	}
	ext := f.Extension
	cv, ok := mrCurveBase(ext, D, field)
	if !ok || cv.isExp || !cv.validCoefficients(f.Rep, ext.ExtVar) {
		return decline("the curve is not over a logarithmic monomial in Q(x)")
	}
	b, err := ComputeIntegralBasis(ext)
	if err != nil || b == nil {
		return decline("no global integral basis")
	}
	coords, ok := mixedCoordinates(f, b)
	if !ok {
		return decline("the global coordinates could not be verified")
	}
	p := &globalAlgebraicPartProblem{f: f, ext: ext, D: D, field: field, theta: cv.theta, monomial: polynomial.ExtensionLog, n: cv.n, basis: b}
	if why := p.setLowerField(); why != "" {
		return decline(why)
	}
	if why := p.setDerivation(); why != "" {
		return decline(why)
	}
	if !p.componentsNormal(coords) {
		return decline("Hermite reduction must precede the global system")
	}
	sums, err := NewtonSums(ext.MinimalPoly, cv.n)
	if err != nil {
		return decline(err.Error())
	}
	tr, err := traceWithSums(f, sums, cv.n)
	if err != nil {
		return decline(err.Error())
	}
	mean := tr.Div(mxRatConst(int64(cv.n))).Simplify()
	p.coeffs = mxPoly{mean}
	first := p.solvePrimitiveEquation()
	out := &GlobalAlgebraicPartResult{Basis: b, Coefficients: coords}
	negative := func(i int, reason string) *GlobalAlgebraicPartResult {
		if !cv.certifyField(ext.MinimalPoly) {
			return decline("the curve was not certified irreducible")
		}
		out.Status = GlobalAlgebraicPartNoSolution
		out.Equation = i
		out.Theorem = "Bronstein 1990, Prop 2.14 and the coupled (S_log), pp.143–146, by normalized trace"
		out.Reason = reason
		return out
	}
	if first.proved {
		return negative(1, first.reason)
	}
	if !first.solved {
		return decline(first.reason)
	}
	rest := NewAlgebraicFunction(f.Rep.Sub(polynomial.NewPolyOverFieldConst(mean)), ext)
	zero := NewAlgebraicFunction(nil, ext)
	z := SolveMixedRischEquation(zero, rest, D, field)
	if z.Proof != nil {
		return negative(2, z.Proof.String())
	}
	if z.Solution == nil {
		return decline(z.Declined)
	}
	v := z.Solution.Add(NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(first.b), ext))
	bs, ok := mixedCoordinates(v, b)
	if !ok {
		return decline("failed to recompose the primitive")
	}
	for _, c := range bs {
		if _, ok, err := globalPartPolynomialInMonomial(c, cv.theta); err != nil || !ok {
			return decline("the primitive is not integral at the finite places")
		}
	}
	res, ok := verifyMixedCaseResult(f, &IntegrationResult{RationalPart: v, LogTerms: first.logs, ArctanTerms: first.arctans, IsElementary: true}, b, D, field)
	if !ok {
		return decline("the assembled solution failed differentiation")
	}
	out.Status = GlobalAlgebraicPartSolved
	out.V, out.B, out.LogTerms, out.ArctanTerms, out.Result = v, bs, res.LogTerms, res.ArctanTerms, res
	return out
}

// Solve the actual coupled (S_exp) of pp.150–152. The columns of M
// are D(w_j) in the local integral basis. At either special place D
// preserves the local ring. The coefficient of θ^(ε m) therefore
// satisfies (D_x + M(place) + ε m η' I)c = b. This computes all the
// Laurent principal parts of Prop 2.17 at once in local coordinates,
// including a nonsplit fibre. The index is measured in powers of the
// base uniformizer, so ramification remains in the connection matrix.
func (cv *mrCurve) specialLaurent(f *AlgebraicFunction, b *IntegralBasis, inf bool) (*mixedExpPoleReduction, string) {
	value := func(c *polynomial.RationalFunc) (*polynomial.RationalFunc, bool) {
		if inf {
			return thetaValueAtInfinity(c, cv.theta, 0)
		}
		return thetaValueAtZero(c, cv.theta)
	}
	sign, where := -1, "zero"
	if inf {
		sign, where = 1, "infinity"
	}
	out := &mixedExpPoleReduction{V: NewAlgebraicFunction(nil, f.Extension), Rest: f}
	var M []mxPoly
	previous := 0
	for {
		v, ok := mixedCoordinates(out.Rest, b)
		if !ok {
			return nil, "could not verify special-place coordinates"
		}
		order := 0
		rhs := make(mxPoly, cv.n)
		for i, c := range v {
			if mxRFZero(c) {
				continue
			}
			var m int
			var lc *polynomial.RationalFunc
			if inf {
				m, lc, ok = thetaDegree(c, cv.theta)
			} else {
				m, lc, ok = thetaPoleAtZero(c, cv.theta)
			}
			if !ok {
				return nil, "could not read the Laurent order"
			}
			if m > order {
				order = m
				rhs = make(mxPoly, cv.n)
			}
			if m == order && m > 0 {
				rhs[i] = lc
			}
		}
		if order == 0 {
			return out, ""
		}
		if previous > 0 && order >= previous {
			return nil, "the special-place order did not decrease"
		}
		previous = order
		if M == nil {
			M = make([]mxPoly, cv.n)
			for i := range M {
				M[i] = make(mxPoly, cv.n)
			}
			for j, w := range b.Elements {
				dw, err := w.Deriv(cv.D)
				if err != nil {
					return nil, err.Error()
				}
				column, ok := mixedCoordinates(dw, b)
				if !ok {
					return nil, "could not read the connection matrix"
				}
				for i, c := range column {
					M[i][j], ok = value(c)
					if !ok {
						return nil, "the local basis has a singular connection"
					}
				}
			}
		}
		A := make([]mxPoly, cv.n)
		for i := range A {
			A[i] = append(mxPoly{}, M[i]...)
			A[i][i] = A[i][i].Add(cv.etaPrime.Mul(mxRatConst(int64(sign * order))))
		}
		var coeff mxPoly
		if len(cv.baseField.Extensions) > 0 {
			// The rational-system degree bounds use d/dx. In a tower
			// solve over k instead. A failure to construct a solution
			// is not the inconsistency certificate of rationalSystem.
			coeff, ok = cv.mixedExpCoupledSolution(A, rhs)
			if !ok {
				return nil, "the coupled system over the lower tower was not decided"
			}
		} else {
			sols, ok := cv.rationalSystem(A, []mxPoly{rhs})
			if !ok {
				return nil, "the rational differential system was not decided"
			}
			for _, s := range sols {
				if s.c[0].Sign() != 0 {
					coeff = mxScale(s.y, polynomial.NewRationalConst(new(big.Rat).Inv(s.c[0])))
					break
				}
			}
		}
		if mxIsZero(coeff) {
			if !cv.certifyField(f.Extension.MinimalPoly) {
				return nil, "irreducibility was not certified"
			}
			out.Proof = &MixedExponentialCaseCertificate{Step: "special pole", Theorem: "Bronstein 1990, Props 2.17–2.18, pp.148–151",
				Reason: fmt.Sprintf("the coupled (S_exp) at %s, order %d, has no solution over Q(%s)", where, order, cv.x)}
			return out, ""
		}
		term := mixedRecompose(b, coeff).Scale(thetaPower(cv.theta, sign*order))
		dt, err := term.Deriv(cv.D)
		if err != nil {
			return nil, err.Error()
		}
		out.Rest = NewAlgebraicFunction(out.Rest.Rep.Sub(dt.Rep), f.Extension)
		out.V = out.V.Add(term)
		out.Steps++
	}
}

// Use a common global basis w_i and its infinity scalings r_i w_i.
// After the normal Hermite step, both prescribed Laurent parts must
// come from one global Laurent polynomial in w_i. Distinct negative
// coefficients at zero cannot cancel, so rechecking zero after infinity
// imposes the overlap equations of (S) on p.150.
func (cv *mrCurve) reduceCurveLaurent(f *AlgebraicFunction, field *polynomial.DifferentialField) (*mixedExpPoleReduction, *IntegralBasis) {
	ext := f.Extension
	global, err := ComputeIntegralBasis(ext)
	if err != nil || global == nil {
		return nil, nil
	}
	local, err := localIntegralBasisAtInfinity(ext)
	if err != nil {
		return nil, nil
	}
	w, r, err := normalizeGlobalBasisAtInfinity(ext, local, global.Elements)
	if err != nil {
		return nil, nil
	}
	b := &IntegralBasis{Elements: w, Degree: cv.n, Extension: ext, Discriminant: global.Discriminant}
	inf := &IntegralBasis{Elements: scaleBasis(w, r), Degree: cv.n, Extension: ext}
	first, _ := cv.specialLaurent(f, b, false)
	if first == nil || first.Proof != nil {
		return first, b
	}
	g, h, err := HermiteReduceWithField(first.Rest, b, cv.D, field)
	if err != nil || h == nil {
		return nil, nil
	}
	if g == nil {
		g = NewAlgebraicFunction(nil, ext)
	}
	if !decomposesExactly(first.Rest, g, h, cv.D, field) {
		return nil, nil
	}
	second, _ := cv.specialLaurent(h, b, false)
	if second == nil {
		return nil, nil
	}
	if second.Proof != nil {
		return second, b
	}
	third, _ := cv.specialLaurent(second.Rest, inf, true)
	if third == nil || third.Proof != nil {
		return third, b
	}
	third.V = first.V.Add(g).Add(second.V).Add(third.V)
	third.Steps += first.Steps + second.Steps
	if !decomposesExactly(f, third.V, third.Rest, cv.D, field) {
		return nil, nil
	}
	coords, ok := mixedCoordinates(third.Rest, b)
	if !ok {
		return nil, nil
	}
	for i, c := range coords {
		m, _, ok := thetaPoleAtZero(c, cv.theta)
		if !ok {
			return nil, nil
		}
		if m == 0 {
			continue
		}
		// The infinity primitive contains a negative θ power in
		// coordinate i, already fixed to zero by the reduction at 0.
		// A correction integral at infinity has only lower powers in
		// this coordinate. This proves incompatibility of (S) once
		// normality at all finite, nonspecial primes has been checked.
		hcoords, ok := mixedCoordinates(second.Rest, b)
		if !ok || !cv.certifyField(ext.MinimalPoly) {
			return nil, nil
		}
		for _, v := range hcoords {
			_, den, ok := thetaFraction(v, cv.theta)
			if !ok || !squarefreeInMainVar(den) {
				return nil, nil
			}
		}
		third.Proof = &MixedExponentialCaseCertificate{
			Step: "special pole", Theorem: "Bronstein 1990, Proposition 2.17 and system (S), pp.148–150",
			Reason: fmt.Sprintf("the unique principal part at infinity requires a pole over zero in coordinate %d, incompatible with the reduced Laurent coefficients there", i),
		}
		break
	}
	return third, b
}

// Above a log, solve (E₃) on the residual after subtracting the
// logarithmic part. Above an exponential, Prop 2.24 requires the
// remaining reduced term to belong to k. A failed construction
// of the logarithmic part is inconclusive in either case: the one
// negative verdict issued here is the resultant criterion of Prop 2.9.
func mixedCurveRemainder(f, g, h *AlgebraicFunction, b *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField, log bool) (*IntegrationResult, bool) {
	return mixedCurveRemainderOf(newMixedCurveResidues(h, D, field), f, g, h, b, D, field, log, nil)
}

// mixedCurveRemainderOf is mixedCurveRemainder with the residue data of h (nil when h has no pole
// over a finite θ or is outside the scope of newMixedCurveResidues), which a caller that needs to
// know whether a residue was read computes itself. The data is computed once and serves every
// step below (Ferratica-6nbz4).
//
// ORDER. Three exact routes can complete f = g' + h: (1) h has no log part from the curve, and
// the algebraic part solves it; (2) the residues of h give the log part or the Prop 2.9 verdict
// (mixedGeneralCurveResidueRoute); (3) the Trager-style log part. Route (1) cannot succeed when
// h has a nonzero residue at a normal place: it writes h as v' plus logarithmic derivatives of
// elements of k, and neither has a residue there. So with such a residue in hand route (2) runs
// first; route (1) still runs after it, because the order is a matter of cost and no route is
// dropped. On F = y^4 − 2x·y^2 + x^2 − x − log(x)^3 route (1) took 16 s to find no solution for
// an h that route (2) completes in 3 s.
func mixedCurveRemainderOf(res *mixedCurveResidues, f, g, h *AlgebraicFunction, b *IntegralBasis, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField, log bool, tracer polynomial.Tracer) (*IntegrationResult, bool) {
	finish := func(rest *AlgebraicFunction, terms []LogTerm) (*IntegrationResult, bool) {
		if log {
			alg := SolveLogarithmicGlobalAlgebraicPart(rest, D, field)
			if alg.Status != GlobalAlgebraicPartSolved {
				return nil, false
			}
			return mixedLogCaseElementary(f, g, alg, b, D, field, terms...)
		}
		res := &IntegrationResult{RationalPart: g, LogTerms: terms, IsElementary: true}
		if !polyOverFieldVanishes(rest.Rep) {
			if rest.Rep.Degree() > 0 || rest.Rep.Const == nil || rationalFuncHasVar(rest.Rep.Const, f.Extension.BaseVar) {
				return nil, false
			}
			k := mixedExpCoefficientField(f.Extension, D, field)
			base, why := mixedExpIntegrateRemainder(rest.Rep.Const, k, f.Extension)
			if base == nil || why != "" {
				return nil, false
			}
			if base.RationalPart != nil {
				res.RationalPart = g.Add(base.RationalPart)
			}
			res.LogTerms = append(res.LogTerms, base.LogTerms...)
			res.ArctanTerms = base.ArctanTerms
		}
		return verifyMixedCaseResult(f, res, b, D, field)
	}
	residuesFirst := res.nonzeroResidue()
	if !residuesFirst {
		if ans, ok := finish(h, nil); ok {
			return ans, true
		}
	}
	// The residues decide the rest (mixed_general_curve_outcome.go): the divisor construction of
	// Prop 2.13 (Bronstein 1990, pp.141-142; mixed_general_log_part.go) proposes the log part,
	// which counts only through an exact check against f, and Prop 2.9 (p.138) proves ∫f
	// non-elementary when a residue is not a constant; f = g' + h is re-checked there.
	if ans, ok := mixedGeneralCurveResidueRoute(res, f, g, h, b, D, field, log, tracer, finish); ok {
		return ans, true
	}
	if residuesFirst {
		if ans, ok := finish(h, nil); ok {
			return ans, true
		}
	}
	terms, err := IntegrateLogPart(h, b, D, field, nil)
	if err != nil || len(terms) == 0 {
		return nil, false
	}
	rest, ok := logPartRemainderAfterTerms(h, terms, b, D, field)
	if !ok {
		return nil, false
	}
	return finish(rest, terms)
}
