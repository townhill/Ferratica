package polynomial

import (
	"errors"
	"fmt"
)

// maxResidueReduceEscalatedPRSWork is the per-step coefficient-work budget of the base case's last
// attempt at the log part (Ferratica-1e4im). CLAUDE.md §7 override: a performance
// guardrail, not mathematics.
//
//   - What: when ResidueReduce's field and integral-domain subresultant PRS both exceed
//     maxIntegralSubresultantPseudoDivisionWork (100,000 term products per pseudo-division step)
//     and the pole-root sum (Thm 2.7.1) cannot be certified either, integrateBaseCase runs the box
//     ONCE more on the content-normalized pair (residueContentNormalization) with this budget, and
//     declines with all causes if that fails too. Every row the two earlier attempts decide keeps
//     its result unchanged.
//   - Why: the 100,000 budget is a hang guard, and it is far below the real cost of honest
//     three-parameter residue problems. The RUBI 4.1.9 rows {sin^2..4, cos^2..3, sec^1..3}(x)/
//     (a+b*sin(x)+c*sin(x)^2) reach the base case as a degree-6 denominator over Q(a,b,c); on the
//     normalized pair their PRS peaks at 2.1e6 (sec), 7.6e6 (sec^2), 8.6e6 (sin^4) and 1.95e7
//     (sec^3) term products and finishes in 0.25-2 s. Unnormalized, sec^2 took 4m47s and sec^3
//     8m18s, because clearing the numerator's parametric denominator multiplies the whole
//     z-part of A - z*D' by it.
//   - Correct version: a PRS whose cost is bounded by the size of its OUTPUT (modular or
//     evaluation/interpolation subresultants, Brown 1971 §4), so no guard is needed. 5e7 leaves
//     2.5x headroom over the largest row above and bounds one step to a few seconds.
const maxResidueReduceEscalatedPRSWork = 50_000_000

// residueReduceEscalated is integrateBaseCase's last attempt at the log part of num/den after
// ResidueReduce exceeded its work budget (failure) and the pole-root sum declined. It writes the
// proper part a = num mod den as alpha*a0 over den = delta*den0, runs the box on (a0, den0) with
// maxResidueReduceEscalatedPRSWork and rescales the log part to the residues of a/den
// (scaleResidueLogParts). A failure that is not a budget overrun is returned unchanged; when the
// retry fails, the error carries both causes.
func residueReduceEscalated(num, den *PolyOverField, D *DiffOperator, field *DifferentialField, failure error, tracer Tracer) ([]LogPart, bool, error) {
	if !errors.Is(failure, errPolynomialCoefficientWorkBudget) {
		return nil, false, failure
	}
	if tracer == nil {
		tracer = NoOpTracer{}
	}
	_, a, err := PolyDivide(num, den)
	if err != nil {
		return nil, false, fmt.Errorf("%w; escalated retry: %w", failure, err)
	}
	a0, den0, kappa, normalized := residueContentNormalization(a, den, D, field)
	rec := field.recorder()
	step := rec.Begin("rat.logpart.escalated", StepAlgorithm{Name: "IntRationalLogPart on the content-normalized fraction", Box: "Bronstein p.51"})
	defer rec.End(step)
	if step != nil {
		step.Why = "the subresultant PRS exceeded its work budget on A/D as given, so it is run on the primitive parts of A and D " +
			"with a larger budget and its log part rescaled"
		step.Justify = Justification{
			Theorem: "Thm 2.4.1, p.47, and (2.8)",
			Guarantees: "with A = alpha*A0, D = delta*D0 and alpha, delta constants, the residues of A/D are (alpha/delta) times " +
				"those of A0/D0, and gcd(D, A - aD') = gcd(D0, A0 - wD0') for a = (alpha/delta)*w",
		}
		step.AddInput("A", FieldValue{Tower: a.String()})
		step.AddInput("D", FieldValue{Tower: den.String()})
		step.AddWork("alpha/delta", kappa.String())
	}
	tracer.AddStep("Escalated Residue Reduction",
		fmt.Sprintf("Both subresultant presentations exceeded the work budget and the pole-root sum declined; running Lazard-Rioboo-Trager once more with %d term products per step on the content-normalized fraction (normalized=%v, alpha/delta=%s).",
			maxResidueReduceEscalatedPRSWork, normalized, kappa), "")
	parts, elementary, _, err := residueReduceCertifiedWithWork(a0, den0, D, field, maxResidueReduceEscalatedPRSWork, tracer)
	if err != nil {
		return nil, false, fmt.Errorf("%w; escalated retry with work budget %d: %w", failure, maxResidueReduceEscalatedPRSWork, err)
	}
	scaled, err := scaleResidueLogParts(parts, kappa)
	if err != nil {
		return nil, false, fmt.Errorf("%w; escalated retry: %w", failure, err)
	}
	if step != nil {
		recordResidueLogParts(step, scaled)
	}
	return scaled, elementary, nil
}

// residueContentNormalization writes a = alpha*a0 and den = delta*den0 with alpha, delta the
// contents of a and den over the coefficient field (lcm of the coefficient denominators and gcd of
// the cleared numerators), and returns (a0, den0, alpha/delta, true).
//
// Bronstein, Thm 2.4.1 (p.47) and (2.8): with a = (alpha/delta)*w,
// A - a*D' = alpha*(A0 - w*D0'), so resultant_x(D, A - zD') is a nonzero multiple of
// resultant_x(D0, A0 - (z*delta/alpha)*D0'), the residues of A/D are alpha/delta times those of
// A0/D0, and gcd(D, A - aD') = gcd(D0, A0 - wD0'). Hence the log part of A/D is
// Σ_{w | R0(w)=0} (alpha/delta)*w*log(S0(w, t)), which scaleResidueLogParts rewrites in the true
// residue z = (alpha/delta)*w. The tower box (ResidueReduce, p.153) has the same
// algebra when D(alpha) = D(delta) = 0, because then D(den) = delta*D(den0).
//
// The normalization is applied only when alpha and delta involve nothing but free parameters: no
// base or extension variable of the field, no algebraic constant generator (dividing by a
// polynomial in one is safe only in a genuine field) and no variable with a nonzero derivative.
// Otherwise it returns (a, den, 1, false) and the caller retries on the pair as it is.
func residueContentNormalization(a, den *PolyOverField, D *DiffOperator, field *DifferentialField) (*PolyOverField, *PolyOverField, *RationalFunc, bool) {
	one := NewRationalOne()
	if a == nil || den == nil || a.IsZero() || den.IsZero() || D == nil {
		return a, den, one, false
	}
	alpha, okA := polyOverFieldContentOverK(a)
	delta, okD := polyOverFieldContentOverK(den)
	if !okA || !okD || (alpha.IsOne() && delta.IsOne()) {
		return a, den, one, false
	}
	bound := residueContentBoundVars(D, field, den.Var)
	for _, c := range []*RationalFunc{alpha, delta} {
		if polyMVUsesAnyVar(c.Num, bound) || polyMVUsesAnyVar(c.Den, bound) || !D.DerivRationalFunc(c).IsZero() {
			return a, den, one, false
		}
	}
	a0 := a.Mul(NewPolyOverFieldConst(alpha.Inv()))
	den0 := den.Mul(NewPolyOverFieldConst(delta.Inv()))
	return a0, den0, alpha.Div(delta), true
}

// polyOverFieldContentOverK returns the content of p over the coefficient field: g/L with L the
// lcm of the coefficient denominators and g the gcd of the numerators of L*p, so p/(g/L) has
// polynomial coefficients with no common factor. ok is false for the zero polynomial.
func polyOverFieldContentOverK(p *PolyOverField) (*RationalFunc, bool) {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() {
		return nil, false
	}
	_, lcm := clearPolyDenominators(p)
	integral := makeIntegralPoly(p, lcm)
	var g *PolyMV
	visit := func(c *RationalFunc) {
		if c == nil || c.IsZero() {
			return
		}
		if g == nil {
			g = c.Num
			return
		}
		g = PolyMVGCD(g, c.Num)
	}
	visit(integral.Const)
	for term := integral.Head; term != nil; term = term.Next {
		visit(term.Coeff)
	}
	if g == nil || g.IsZero() {
		return nil, false
	}
	return NewRationalFunc(g, lcm), true
}

// residueContentBoundVars lists the variables a content must not involve: the polynomial
// variable, the field's base and extension variables, its algebraic constant generators, and
// every variable with a nonzero derivative under D.
func residueContentBoundVars(D *DiffOperator, field *DifferentialField, polyVar string) map[string]bool {
	bound := map[string]bool{polyVar: true}
	if field != nil {
		bound[field.BaseVar] = true
		for _, ext := range field.Extensions {
			if ext != nil {
				bound[ext.Var] = true
			}
		}
		if cf := field.ConstField; cf != nil {
			bound[cf.ConstVar] = true
			for _, an := range cf.AlgebraicConstants {
				if an != nil && an.MinimalPoly != nil {
					bound[an.MinimalPoly.Var] = true
				}
			}
		}
	}
	for v, d := range D.VarDeriv {
		if d != nil && !d.IsZero() {
			bound[v] = true
		}
	}
	delete(bound, "")
	return bound
}

// polyMVUsesAnyVar reports whether p involves (recursively) any variable in vars.
func polyMVUsesAnyVar(p *PolyMV, vars map[string]bool) bool {
	if p == nil || p.IsZero() || p.Var == "" {
		return false
	}
	if vars[p.Var] {
		return true
	}
	for t := p.Head; t != nil; t = t.Next {
		if polyMVUsesAnyVar(t.Coeff, vars) {
			return true
		}
	}
	return false
}

// scaleResidueLogParts multiplies a ResidueReduce log part by the constant kappa and writes it in
// the true residue variable z = kappa*w: Σ_{Q(w)=0} w*log(S(w, t)) times kappa is
// Σ_{Q(z/kappa)=0} z*log(S(z/kappa, t)). Each part's residue polynomial and log argument are
// substituted w -> z/kappa, so the result has the same shape as an unnormalized ResidueReduce
// (the PRS ran in w; only the final squarefree factors are rewritten). A generalized coefficient
// c(w) becomes kappa*c(z/kappa). Arctan parts and algebraic constant coefficients are refused.
func scaleResidueLogParts(parts []LogPart, kappa *RationalFunc) ([]LogPart, error) {
	if kappa == nil || kappa.IsOne() {
		return parts, nil
	}
	if kappa.IsZero() {
		return nil, fmt.Errorf("scaleResidueLogParts: zero scale")
	}
	kappaInv := kappa.Inv()
	out := make([]LogPart, len(parts))
	for i, lp := range parts {
		if lp.IsArctan || lp.AlgebraicCoeff != nil || lp.CoeffPoly == nil || lp.ArgPoly == nil || lp.CoeffPoly.Var == "" {
			return nil, fmt.Errorf("scaleResidueLogParts: part %d has a shape that cannot be rescaled", i)
		}
		zOverKappa := NewRationalFunc(NewPolyVar(lp.CoeffPoly.Var), polyOne).Mul(kappaInv)
		scaled := lp
		scaled.CoeffPoly = scalePolyOverFieldVariable(lp.CoeffPoly, kappaInv)
		scaled.ArgPoly = substituteVarInPolyOverFieldCoeffs(lp.ArgPoly, lp.CoeffPoly.Var, zOverKappa)
		if lp.RootCoeffPoly != nil {
			scaled.RootCoeffPoly = scalePolyOverFieldVariable(lp.RootCoeffPoly, kappaInv).Mul(NewPolyOverFieldConst(kappa))
		}
		out[i] = scaled
	}
	return out, nil
}

// scalePolyOverFieldVariable returns p(s*v) for p in K[v] with s in K: the coefficient of v^k is
// multiplied by s^k.
func scalePolyOverFieldVariable(p *PolyOverField, s *RationalFunc) *PolyOverField {
	p = normalizePolyOverFieldInput(p)
	// A fresh zero: NewPolyOverFieldZero returns the shared canonical zero, which must never be mutated.
	out := &PolyOverField{Var: p.Var}
	if p.Const != nil && !p.Const.IsZero() {
		out = out.Add(NewPolyOverFieldConst(p.Const))
	}
	for term := p.Head; term != nil; term = term.Next {
		if term.Coeff == nil || term.Coeff.IsZero() {
			continue
		}
		out = out.Add(NewPolyOverFieldMonomial(p.Var, term.Coeff.Mul(rationalFuncPow(s, term.Exp)), term.Exp))
	}
	return out
}

// substituteVarInPolyOverFieldCoeffs substitutes varName -> value in every coefficient of p.
func substituteVarInPolyOverFieldCoeffs(p *PolyOverField, varName string, value *RationalFunc) *PolyOverField {
	p = normalizePolyOverFieldInput(p)
	// A fresh zero: NewPolyOverFieldZero returns the shared canonical zero, which must never be mutated.
	out := &PolyOverField{Var: p.Var}
	if p.Const != nil && !p.Const.IsZero() {
		out = out.Add(NewPolyOverFieldConst(substituteVarInRationalFunc(p.Const, varName, value)))
	}
	for term := p.Head; term != nil; term = term.Next {
		if term.Coeff == nil || term.Coeff.IsZero() {
			continue
		}
		out = out.Add(NewPolyOverFieldMonomial(p.Var, substituteVarInRationalFunc(term.Coeff, varName, value), term.Exp))
	}
	return out
}
