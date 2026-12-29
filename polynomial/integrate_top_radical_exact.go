package polynomial

// f in K(y), y^n = R a radical over ANY tower K, integrated one power of y at a time
// (Ferratica-uj1wd, -2w6kl).
//
// f = sum f_j*y^j with f_j in K. By Trager App. A.1 (printed p.289, stated for "any differential field"
// K), f has an elementary integral iff every f_j*y^j has one. For j != 0 the part of the integral inside
// K(y) is v_j*y^j with
//
//	Dv_j + j*(DR/(n*R))*v_j = f_j,
//
// a Risch differential equation over K, which Chapter 6 decides for every monomial on top of K (logarithm,
// exponential, tangent) and the basis split for a radical (rde_radical_coefficient.go). When every j != 0 has
// a solution, f - D(sum v_j*y^j) = f_0 lies in K, and f is elementary over K(y) iff f_0 is over K: apply the
// trace of K(y)/K to the Liouville form (Bronstein Theorem 3.2.4, p.85).
//
// This is only the part without logarithms: when some equation has no solution, the integral can still have
// logarithms of elements of K(y), and nothing is concluded. integrateRadicalTowerExactTerms does the same for
// radicals over a purely transcendental tower; here K may contain radicals that lie under its monomials, as
// in cbrt(x+5)*sqrt(log(sqrt(x+1)+4)) and in every integrand with asin(x).
func integrateTopRadicalExactly(fNum, fDen *PolyOverField, field *DifferentialField, tracer Tracer) (*IntegrationResult, bool) {
	if field == nil || field.DerivOp == nil || field.isFaithful() || !coefficientFieldHasTranscendental(field) {
		return nil, false
	}
	// CLAUDE.md §7 override: a tower of nested radicals over one monomial that the hang guard keeps out of
	// the mixed case stays out here too. The equation for v_j lives on the curve below y, so the guard's
	// measurements apply: sqrt(x+sqrt(x+sqrt(x+log(x)))) did not return in 100 s, on a coupled system over
	// a curve of degree 4. The complete version bounds that solver by the request's deadline.
	if block, _ := planNestedTowerBlock(field); block != nil && block.degree > nestedTowerMaxDegreeAheadOfHangGuard {
		return nil, false
	}
	y := field.GetTopVariable()
	rad, ok := rdeRadicalGenerator(field.DerivOp, field, y, 0)
	if !ok {
		return nil, false
	}
	f, err := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen)
	if err != nil || f == nil {
		return nil, false
	}
	if isAlgebraicInOneMonomial(f, field) {
		return nil, false
	}
	comps, ok := rdeRadicalComponents(f, rad, field)
	if !ok {
		return nil, false
	}
	exact, power := rationalZero, rationalOne
	solved := false
	for j := 1; j < rad.r; j++ {
		power = power.Mul(NewRationalFunc(NewPolyVar(y), polyOne))
		if comps[j].IsZero() {
			continue
		}
		v, decision, _, _, err := rad.sub.solveRDE(NewRationalFuncFromInt(j).Mul(rad.eta), comps[j])
		if err != nil || decision != rdeSolved {
			return nil, false
		}
		exact = exact.Add(v.Mul(power))
		solved = true
	}
	if !solved {
		return nil, false
	}
	exact = exact.Simplify()
	if !IsZeroInField(field.DerivOp.DerivRationalFunc(exact).Add(comps[0]).Sub(f).Simplify(), field) {
		return nil, false
	}
	if tracer == nil {
		tracer = NoOpTracer{}
	}
	tracer.AddStep("Radical part in closed form",
		"Each power of "+y+" gives a Risch differential equation over the field below it (Trager App. A.1); all were solved.", exact.String())
	num, e1 := PolyMVToPolyOverFieldSafe(exact.Num, y)
	den, e2 := PolyMVToPolyOverFieldSafe(exact.Den, y)
	if e1 != nil || e2 != nil {
		return nil, false
	}
	out := &IntegrationResult{RationalPartNum: num, RationalPartDen: den, IsElementary: true}
	if comps[0].IsZero() {
		return out, true
	}
	n0, e1 := PolyMVToPolyOverFieldSafe(comps[0].Num, y)
	d0, e2 := PolyMVToPolyOverFieldSafe(comps[0].Den, y)
	if e1 != nil || e2 != nil {
		return nil, false
	}
	rest, err := integrateInSubfield(n0, d0, field, tracer)
	if err != nil || rest == nil {
		return nil, false
	}
	combined := combineIntegrationResults(out, rest)
	if combined != nil && !combined.IsElementary && combined.residueCriterionProof == "" {
		combined.residueCriterionProof = rest.residueCriterionProof
	}
	return combined, combined != nil
}

// isAlgebraicInOneMonomial reports that f lies in C(t, y_1, ..., y_m) for one monomial t and radicals over it,
// without x, D(t) and the radicands included. With C the constants, f dx = f/D(t) dt is then the integral of an
// algebraic function of t, which Trager's algorithm decides. The equations solved here cost more on such an
// f: (c+d*sin(e+f*x))^(9/2)/(a+b*sin(e+f*x))^3 spent 13 s in them, and its answer has elliptic integrals.
func isAlgebraicInOneMonomial(f *RationalFunc, field *DifferentialField) bool {
	free := func(q *RationalFunc) bool {
		return q == nil || !polyMVDependsOnVar(q.Num, field.BaseVar) && !polyMVDependsOnVar(q.Den, field.BaseVar)
	}
	monomials := 0
	for _, ext := range field.Extensions {
		if ext == nil {
			return false
		}
		if ext.Type != ExtensionAlgebraic {
			monomials++
		} else if ext.MinimalPoly == nil {
			return false
		} else {
			// y^2 = t+x has D(y) = (D(t)+1)/(2*y), where x does not occur.
			for j := 0; j <= ext.MinimalPoly.Degree(); j++ {
				if !free(coeffAtPolyOverField(ext.MinimalPoly, j)) {
					return false
				}
			}
		}
		if !free(field.DerivOp.VarDeriv[ext.Var]) {
			return false
		}
	}
	return monomials == 1 && free(f)
}

// radicalCurveNeedsRischDE reports a tower whose top radical the mixed algebraic case (Bronstein 1990) does
// not take: its coefficient field holds another radical, or a monomial that is not a logarithm or an
// exponential. A radical whose radicand contains another one, as in sqrt(x+sqrt(x+log(x))), is not among
// them: its tower is re-presented as one curve that the mixed case does take (nested_tower_representation.go).
func radicalCurveNeedsRischDE(field *DifferentialField) bool {
	if !coefficientFieldHasTranscendental(field) || fieldHasNestedRadicand(field, nil) {
		return false
	}
	for _, ext := range field.Extensions[:len(field.Extensions)-1] {
		if ext.Type != ExtensionLog && ext.Type != ExtensionExp {
			return true
		}
	}
	return false
}

// coefficientFieldHasTranscendental reports a logarithm, exponential, tangent or other monomial below the top.
func coefficientFieldHasTranscendental(field *DifferentialField) bool {
	n := len(field.Extensions)
	if n < 2 || field.Extensions[n-1].Type != ExtensionAlgebraic {
		return false
	}
	for _, ext := range field.Extensions[:n-1] {
		if ext != nil && ext.Type != ExtensionAlgebraic {
			return true
		}
	}
	return false
}
