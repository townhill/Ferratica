package algebraic

import (
	"errors"
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// The y-degree split of Trager's Appendix A.1 on y² = F(x). It transfers a non-elementarity PROOF
// from the y¹ component of an integrand to the whole integrand (Ferratica-hdq3o, a
// follow-up of xffvm), and it assembles an elementary integral from an elementary y¹ component
// and the rational integral of the y⁰ part.
//
// THE GAP. Several certificates decide only differentials that are odd in y. The finite-place
// orbit certificate needs the numerator to be a₁(x)·y (its SOUNDNESS (b)), and the hyperelliptic
// infinity route declines when the y⁰ part has a logarithmic integral. So
// x/((x+√2)·√(1+x⁴)) + 1/(x+√2) printed "Undecided", although its y¹ part alone is proved
// non-elementary: the y⁰ term moves the residues from ±r to 1 ± r and the certificate's
// oddness gate declines.
//
// THE THEOREM (Trager App. A.1, printed pp.289-290, Trager/images/Appendix/page_286.png and
// page_287.png; restated in Ch.5 §5.4, printed p.278, Trager/images/Chapter 5/page_277.png:
// "(Σ Gᵢ(x)Yⁱ)dx ... is integrable if and only if each summand is"). Let F be a differential field
// and y² = a ∈ F with y ∉ F. For n = 2 the primitive root of unity Trager assumes is ω = −1, which
// every field contains, so σ: y ↦ −y is a differential automorphism of F(y) over F (D(y) =
// (D(a)/2a)·y, and σ negates both sides). T₁ = (1 − σ)/2 maps g = g₀ + g₁y to g₁y and commutes
// with D. If g = v' + Σ cᵢ·wᵢ'/wᵢ (Liouville, eq. (1) on p.289, with cᵢ ∈ K(d) and wᵢ ∈ F(y, d)
// for a constant d algebraic over K), then
//
//	g₁y = T₁(g) = (T₁v)' + Σ (cᵢ/2)·(wᵢ/σwᵢ)'/(wᵢ/σwᵢ),
//
// so g₁y is elementary too. Contrapositive: a proof that g₁y dx has no elementary integral is a
// proof for g dx, whatever g₀ is.
//
// THE CONVERSE (the assembled answer). Over F = K(x), g₀ always has an elementary integral:
// Hermite reduction (Bronstein Ch.2 §2.2, printed p.39) leaves a squarefree denominator, whose
// integral is Σ a·log(gcd(D, A − aD')) over the roots a of the Rothstein-Trager resultant (Thm
// 2.4.1 and eq. (2.8), printed p.47). So when the y¹ component comes back ELEMENTARY,
// ∫g = ∫g₀ + ∫g₁y is elementary, and the sum of the two results is a candidate for it. The
// candidate is returned only after exact differentiation in the function field reproduces g
// (verifyIntegrationResultExactly); any failure on the way declines and leaves the whole run's
// outcome unchanged.
//
// SOUNDNESS CONDITIONS, each checked below (any failure declines, never a verdict):
//
//	(a) The model is y² − a, monic, with no y¹ term, so σ(y) = −y is the other root.
//	(b) a ∈ K(x) is not a square in K̄(x): the odd kernel of its squarefree factorisation has
//	    positive degree. Then y ∉ F(d) for every constant d, so σ extends to F(y, d), as the
//	    argument needs for the wᵢ. The radicand may mention parameters but no algebraic constant:
//	    the squarefree factorisation treats symbols as transcendental, which is exact for a
//	    parameter but not for, e.g., c1 with c1² = 2 (x² + 2·c1·x + 2 would look squarefree).
//	(c) The coefficients g₀, g₁ and D(x) lie in K(x): every symbol other than x is a constant
//	    (D = 0). A coefficient carrying another tower generator would make F larger than the
//	    field the integrator works over, so it declines.
//
// SCOPE (cost guards, declines only): genus 0 (odd kernel of degree ≤ 2) is skipped, because every
// integral on a conic is elementary and no component proof can exist there; a whole-integrand
// failure caused by the coefficient-work budget is skipped, because the component reruns the same
// residue construction. A component that is neither proved nor elementary leaves the integrand
// undecided (declining is not a proof).

// YDegreeComponentCertificate records that the integrand's y¹ component was PROVED non-elementary,
// which by Trager App. A.1 proves the integrand non-elementary. Certificate is the component's own
// typed proof, checked by the route that produced it.
type YDegreeComponentCertificate struct {
	YDegree         int
	Component       *AlgebraicFunction
	Certificate     *NonElementaryCertificate
	Description     string
	SourceCitations []string
}

// proves reports whether the component carries a typed proof (see provesNonElementary).
func (c *YDegreeComponentCertificate) proves() bool {
	return c != nil && c.YDegree >= 1 && c.Component != nil && c.Certificate.provesNonElementary()
}

// yDegreeComponentSplit runs after the whole-integrand pipeline (res, err) ended without an
// elementary answer and without a proof. On a quadratic simple radical it integrates the y¹
// component on its own. If that comes back PROVED non-elementary, it returns the verdict for the
// whole integrand; if it comes back ELEMENTARY, it returns the exactly verified sum with the
// rational integral of the y⁰ part (yDegreeComponentSum). ok=false leaves (res, err) as the
// outcome.
func yDegreeComponentSplit(
	f *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
	tracer polynomial.Tracer,
	res *IntegrationResult,
	err error,
) (*IntegrationResult, bool) {
	if err == nil && res != nil && (res.IsElementary || (res.Certificate != nil && res.Certificate.provesNonElementary())) {
		return nil, false
	}
	if err != nil && errors.Is(err, polynomial.ErrCoefficientWorkBudget) {
		return nil, false
	}
	if f == nil || f.Extension == nil {
		return nil, false
	}
	// The same default as the whole-integrand pass (integrateWithFieldTracedWhole): the field's own
	// derivation first. Substituting d/dx when the field supplies another D(x) decides a different
	// integral (Codex review of PR #238: with D(x) = 1/(x+2) on y² = x⁴+1, 1/(x+2) + x/((x+2)·y) is
	// D(x + ½·log(x²+y)), but its y¹ component is non-elementary under d/dx).
	if D == nil {
		if field != nil && field.DerivOp != nil {
			D = field.DerivOp
		} else if f.Extension.BaseVar != "" {
			D = polynomial.CreateBaseDiffOperator(f.Extension.BaseVar)
		}
	}
	odd, ok := quadraticOddComponent(f, D, field)
	if !ok {
		return nil, false
	}
	if tracer == nil {
		tracer = polynomial.NoOpTracer{}
	}
	ext := f.Extension
	tracer.PushSection("y-degree split (Trager App. A.1)")
	tracer.AddStep("y¹ component",
		fmt.Sprintf("The integrand on %s² = %s has nonzero %s⁰ and %s¹ parts and was not decided whole. σ: %s ↦ −%s commutes with D, so if the integrand were elementary its %s¹ component would be too (Trager App. A.1, printed pp.289-290); deciding that component alone.",
			ext.ExtVar, ext.MinimalPoly.Const.Neg().Simplify().String(), ext.ExtVar, ext.ExtVar, ext.ExtVar, ext.ExtVar, ext.ExtVar),
		compactAlgebraicTraceFormula(odd.Rep.String()))
	oddRes, oddErr := integrateWithFieldTracedWhole(odd, basis, D, field, tracer)
	if oddErr == nil && oddRes != nil && oddRes.IsElementary {
		out, ok := yDegreeComponentSum(f, oddRes, basis, D, field, tracer)
		tracer.PopSection()
		return out, ok
	}
	proved := oddErr == nil && oddRes != nil && !oddRes.IsElementary &&
		oddRes.Certificate != nil && oddRes.Certificate.provesNonElementary()
	if !proved {
		tracer.AddStep("y¹ component", "Neither elementary nor proved non-elementary on its own; the integrand stays undecided.", "")
		tracer.PopSection()
		return nil, false
	}
	tracer.PopSection()

	comp := &YDegreeComponentCertificate{
		YDegree:     1,
		Component:   odd,
		Certificate: oddRes.Certificate,
		Description: fmt.Sprintf("the %s¹ component %s is proved non-elementary (%s)",
			ext.ExtVar, compactAlgebraicTraceFormula(odd.Rep.String()), oddRes.Certificate.Reason),
		SourceCitations: []string{
			"Trager/images/Appendix/page_286.png and page_287.png (App. A.1, printed pp.289-290): T_i commutes with D, so g is integrable iff each g_i y^i is",
			"Trager/images/Chapter 5/page_277.png (§5.4, printed p.278): for Y^n = F(x), (Σ G_i(x) Y^i) dx is integrable iff each summand is",
		},
	}
	reason := fmt.Sprintf("certified non-elementary: the %s¹ component of the integrand is not elementary, and %s ↦ −%s commutes with D, so neither is the integrand (Trager App. A.1); component proof: %s",
		ext.ExtVar, ext.ExtVar, ext.ExtVar, oddRes.Certificate.Reason)

	// The verdict is about f itself, so the result is built from f. The whole run's decomposition is
	// not reused: its log terms are the candidates whose remainder did not close (unverified), and
	// shipping them would report part of a non-elementary integral as integrated.
	zero := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
	out := buildNonElementaryResultWithReason(zero, f, nil, basis, D, reason)
	out.Certificate.YDegreeComponent = comp
	return out, true
}

// yDegreeComponentSum assembles ∫g = ∫g₁·y + ∫g₀ from the elementary result oddRes for the y¹
// component and the rational integral of g₀ ∈ K(x), and returns it only when exact
// differentiation in the function field reproduces f. ok=false is a decline.
func yDegreeComponentSum(
	f *AlgebraicFunction,
	oddRes *IntegrationResult,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
	tracer polynomial.Tracer,
) (*IntegrationResult, bool) {
	ext := f.Extension
	decline := func(why string) (*IntegrationResult, bool) {
		tracer.AddStep("y-degree sum", "Not assembled: "+why+"; the integrand stays undecided.", "")
		return nil, false
	}
	// quadraticOddComponent accepted f, so f.Rep is g₀ + g₁·y with g₀ = f.Rep.Const ≠ 0 in K(x).
	g0 := f.Rep.Const.Simplify()
	tracer.AddStep("y¹ component",
		fmt.Sprintf("Elementary on its own. The %s⁰ part lies in K(x), where every element has an elementary integral (Hermite reduction and the Rothstein-Trager log part, Bronstein Ch.2, Thm 2.4.1, printed p.47), so the integrand is elementary; integrating the %s⁰ part.",
			ext.ExtVar, ext.ExtVar),
		compactAlgebraicTraceFormula(g0.String()))
	// Without a field there is no record of which symbols are algebraic constants: c1 with c1² = 2
	// would be integrated and checked as a free parameter, and a root sum that degenerates at
	// c1 = √2 would pass that generic check. So only declared parameters may occur, as for the
	// radicand in condition (b).
	if field == nil && !coefficientsUseOnlyDeclaredParameters(f, D) {
		return decline("a coefficient has a symbol that is not a declared parameter, and there is no field to say whether it is an algebraic constant")
	}
	even, why := integrateRationalComponent(g0, ext, D, field)
	if even == nil {
		return decline(why)
	}

	sum := &IntegrationResult{
		RationalPart: NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext),
		IsElementary: true,
	}
	for _, part := range []*IntegrationResult{oddRes, even} {
		if part.RationalPart != nil && part.RationalPart.Rep != nil && !part.RationalPart.Rep.IsZero() {
			rp, ok := onExtension(part.RationalPart, ext)
			if !ok {
				return decline("the component result lives on another model")
			}
			sum.RationalPart = sum.RationalPart.Add(rp)
		}
		for _, lt := range part.LogTerms {
			moved, ok := logTermOnExtension(lt, ext)
			if !ok {
				return decline("a component log term lives on another model")
			}
			sum.LogTerms = append(sum.LogTerms, moved)
		}
		sum.ArctanTerms = append(sum.ArctanTerms, part.ArctanTerms...)
	}

	// The exact derivative gate reads the model through the basis. The pipeline may have run with
	// none (it computes its own), so compute one for f's model when the caller's is not on it.
	vb := basis
	if vb == nil || vb.Extension != ext {
		var err error
		if vb, err = ComputeIntegralBasis(ext); err != nil || vb == nil {
			return decline("no integral basis for the exact derivative check")
		}
	}
	if !verifyIntegrationResultExactly(f, sum, vb, D, field) {
		return decline("exact differentiation of the sum does not reproduce the integrand")
	}
	sum.VerifiedExactly = true
	tracer.AddStep("y-degree sum",
		fmt.Sprintf("∫ = ∫(%s¹ component) + ∫(%s⁰ part), verified exactly: its derivative in the function field equals the integrand.", ext.ExtVar, ext.ExtVar), "")
	return sum, true
}

// yDegreeBaseField is K(x) for the y⁰ part: the plain derivation in baseVar, the algebraic constants
// of K, the parameters D declares constant, and the constant-arithmetic policy. The policy travels
// with the constants, as in GetSubField and base_derivation_rewrite.go: without it the base integrator
// runs its resultants and gcds on unreduced formal quotients in a promoted constant (Codex review of
// PR #246; polynomial/field.go records the coefficient swell and non-termination that causes).
func yDegreeBaseField(baseVar string, D *polynomial.DiffOperator, field *polynomial.DifferentialField) *polynomial.DifferentialField {
	kField := polynomial.NewDifferentialField(baseVar)
	if field != nil {
		kField.ConstField = field.ConstField // the algebraic constants of K, e.g. c1 with c1² = 2
		kField.CanonicalConstantArithmetic = field.CanonicalConstantArithmetic
	}
	if D != nil && len(D.ConstantVars) > 0 {
		kField.DerivOp.ConstantVars = make(map[string]bool, len(D.ConstantVars))
		for v, isConst := range D.ConstantVars {
			kField.DerivOp.ConstantVars[v] = isConst
		}
	}
	return kField
}

// integrateRationalComponent integrates g₀ ∈ K(x) for the derivation D (D(x) ∈ K(x), every other
// symbol a constant, checked by quadraticOddComponent): ∫g₀ = ∫(g₀/D(x)) dx over the field K(x)
// with the standard derivation, by the base-field integrator, and converts the result to terms on
// ext. A log argument u ∈ K(x) differentiates the same either way, D(u) = (du/dx)·D(x). Every part
// of the result is carried or the conversion declines (empty result plus the reason): dropping a
// term would return an incomplete integral, and the exact check of the sum would then reject it
// anyway.
func integrateRationalComponent(
	g0 *polynomial.RationalFunc,
	ext *AlgebraicExtension,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (*IntegrationResult, string) {
	baseVar := ext.BaseVar
	dx := D.VarDeriv[baseVar]
	if dx == nil || dx.IsZero() {
		return nil, "D(" + baseVar + ") is zero"
	}
	h := g0
	if !dx.IsOne() {
		h = g0.Div(dx).Simplify()
	}
	kField := yDegreeBaseField(baseVar, D, field)
	num, errN := polynomial.PolyMVToPolyOverFieldSafe(h.Num, baseVar)
	den, errD := polynomial.PolyMVToPolyOverFieldSafe(h.Den, baseVar)
	if errN != nil || errD != nil || num == nil || den == nil || den.IsZero() {
		return nil, "the y⁰ part is not a fraction of polynomials in " + baseVar
	}
	res, err := polynomial.Integrate(num, den, kField, polynomial.NoOpTracer{})
	if err != nil || res == nil || !res.IsElementary {
		return nil, "the base-field integrator did not integrate the y⁰ part"
	}
	return baseFieldResultOnExtension(res, ext, "y⁰")
}

// baseFieldResultOnExtension converts an elementary result of the base-field integrator, an
// integral computed in a field below ext's generator, to terms on ext: the rational part and every
// log argument become constants in ext.ExtVar. label names the integral in the decline reasons
// ("y⁰" for the y-degree split). Every part of the result is carried or the conversion declines
// (empty result plus the reason): dropping a term would return an incomplete integral.
func baseFieldResultOnExtension(res *polynomial.IntegrationResult, ext *AlgebraicExtension, label string) (*IntegrationResult, string) {
	if res == nil || !res.IsElementary {
		return nil, "the base-field result of the " + label + " part is not elementary"
	}
	if len(res.ExpLogParts) > 0 || res.WorkingNum != nil ||
		(res.NonElementaryPart != nil && !res.NonElementaryPart.IsZero()) {
		return nil, "the base-field result of the " + label + " part has an unsupported shape"
	}

	onExt := func(r *polynomial.RationalFunc) *AlgebraicFunction {
		return NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(r), ext)
	}
	out := &IntegrationResult{RationalPart: NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext), IsElementary: true}
	if res.RationalPartNum != nil && !res.RationalPartNum.IsZero() {
		r, err := polyOverFieldFracToRationalFuncExact(res.RationalPartNum, res.RationalPartDen)
		if err != nil || r == nil {
			return nil, "the rational part of the " + label + " integral could not be converted"
		}
		out.RationalPart = onExt(r.Simplify())
	}
	for i := range res.LogParts {
		lp := &res.LogParts[i]
		if lp.IsArctan || lp.HasAlgebraicCoeff() || lp.CoeffPoly == nil || lp.ArgPoly == nil || lp.ArgPoly.IsZero() {
			return nil, "a log term of the " + label + " integral has an unsupported shape"
		}
		arg, err := polyOverFieldToRationalFuncExact(lp.ArgPoly)
		if err != nil || arg == nil || arg.IsZero() {
			return nil, "a log argument of the " + label + " integral could not be converted"
		}
		// A degree-0 CoeffPoly encodes a residue in K: CoeffPoly.Const·log(ArgPoly), not a root sum
		// (polynomial.resolveLogCoefficient reads it the same way).
		if lp.CoeffPoly.Degree() == 0 {
			if lp.RootCoeffPoly != nil || lp.CoeffPoly.Const == nil {
				return nil, "a log term of the " + label + " integral has an unsupported shape"
			}
			out.LogTerms = append(out.LogTerms, LogTerm{Coeff: lp.CoeffPoly.Const, Argument: onExt(arg)})
			continue
		}
		// A linear CoeffPoly has its one root in K (Thm 2.4.1 (ii): the term is a·log(G_a) for
		// that root a), so it is the plain term the rest of the pipeline emits for a residue in K.
		if lp.CoeffPoly.Degree() == 1 {
			mapArg := func(p *polynomial.PolyOverField, _ string) (*AlgebraicFunction, error) {
				r, err := polyOverFieldToRationalFuncExact(p)
				if err != nil {
					return nil, err
				}
				return onExt(r), nil
			}
			if term, ok := plainLogTermOfLinearRootSum(*lp, mapArg); ok {
				out.LogTerms = append(out.LogTerms, term)
				continue
			}
		}
		out.LogTerms = append(out.LogTerms, LogTerm{
			CoeffPoly:                    lp.CoeffPoly,
			Argument:                     onExt(arg),
			RootCoeffPoly:                lp.RootCoeffPoly,
			ExplicitQuadratic:            lp.ExplicitQuadratic,
			ExplicitRootPair:             lp.ExplicitRootPair,
			ExplicitRootPairConstantNorm: lp.ExplicitRootPairConstantNorm,
			BaseFieldArgument:            true,
		})
	}
	for _, rt := range res.RealLogParts {
		if rt == nil || rt.Coeff == nil || rt.Arg == nil || rt.IsArcsin {
			return nil, "a real log term of the " + label + " integral has an unsupported shape"
		}
		if rt.IsArctan {
			out.ArctanTerms = append(out.ArctanTerms, rt)
			continue
		}
		out.LogTerms = append(out.LogTerms, LogTerm{Coeff: rt.Coeff, Argument: onExt(rt.Arg)})
	}
	for _, at := range res.ArctanParts {
		if at == nil || at.Coeff == nil || at.Arg == nil || at.IsArcsin {
			return nil, "an arctangent term of the " + label + " integral has an unsupported shape"
		}
		out.ArctanTerms = append(out.ArctanTerms, &polynomial.RealLogTerm{Coeff: at.Coeff, Arg: at.Arg, IsArctan: true})
	}
	return out, ""
}

// baseFieldLogArgPoly returns a log argument u ∈ K(x)[z], free of the extension generator, as a
// polynomial in baseVar with coefficients in K(z): the shape the base-field integrator gives the
// arguments of its own root sums (LogTerm.BaseFieldArgument). ok=false when u mentions the
// generator or has a denominator in baseVar.
func baseFieldLogArgPoly(arg *AlgebraicFunction, baseVar string) (*polynomial.PolyOverField, bool) {
	if arg == nil || arg.Rep == nil || arg.Rep.Head != nil || arg.Rep.Const == nil || baseVar == "" {
		return nil, false
	}
	u := arg.Rep.Const
	if polyMVContainsVar(u.Den, baseVar) {
		return nil, false
	}
	num, err := polynomial.PolyMVToPolyOverFieldSafe(u.Num, baseVar)
	if err != nil || num == nil || num.IsZero() || num.Var != baseVar {
		return nil, false
	}
	out, err := num.DivByCoeff(polynomial.NewRationalFunc(u.Den, polynomial.NewPolyConst(big.NewRat(1, 1))))
	if err != nil || out == nil {
		return nil, false
	}
	return out, true
}

// coefficientsUseOnlyDeclaredParameters reports whether every symbol in f's coefficients other
// than the base variable is a declared parameter (D.ConstantVars).
func coefficientsUseOnlyDeclaredParameters(f *AlgebraicFunction, D *polynomial.DiffOperator) bool {
	ok := func(r *polynomial.RationalFunc) bool {
		for _, v := range polynomial.RationalFuncVariableNames(r) {
			if v != f.Extension.BaseVar && (D.ConstantVars == nil || !D.ConstantVars[v]) {
				return false
			}
		}
		return true
	}
	if !ok(f.Rep.Const) {
		return false
	}
	for t := f.Rep.Head; t != nil; t = t.Next {
		if !ok(t.Coeff) {
			return false
		}
	}
	return true
}

// onExtension returns a as an element of ext. An element of another extension object is moved
// only when that object is the same model (same variables and minimal polynomial).
func onExtension(a *AlgebraicFunction, ext *AlgebraicExtension) (*AlgebraicFunction, bool) {
	if a == nil || a.Extension == ext {
		return a, true
	}
	o := a.Extension
	if o == nil || o.BaseVar != ext.BaseVar || o.ExtVar != ext.ExtVar || o.MinimalPoly == nil || ext.MinimalPoly == nil ||
		!o.MinimalPoly.Sub(ext.MinimalPoly).IsZero() {
		return nil, false
	}
	return NewAlgebraicFunction(a.Rep, ext), true
}

// logTermOnExtension moves a log term's arguments (and its VerifyAs representation) onto ext.
func logTermOnExtension(lt LogTerm, ext *AlgebraicExtension) (LogTerm, bool) {
	arg, ok := onExtension(lt.Argument, ext)
	if !ok {
		return LogTerm{}, false
	}
	lt.Argument = arg
	if len(lt.VerifyAs) > 0 {
		moved := make([]LogTerm, len(lt.VerifyAs))
		for i, v := range lt.VerifyAs {
			if moved[i], ok = logTermOnExtension(v, ext); !ok {
				return LogTerm{}, false
			}
		}
		lt.VerifyAs = moved
	}
	return lt, true
}

// quadraticOddComponent returns g₁·y for g = g₀ + g₁·y on y² = a, when the y-degree split is sound
// (conditions (a)-(c) above), the curve has genus ≥ 1, and both g₀ and g₁ are nonzero.
func quadraticOddComponent(f *AlgebraicFunction, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (*AlgebraicFunction, bool) {
	if f == nil || f.Rep == nil || f.Extension == nil || f.Extension.MinimalPoly == nil || D == nil {
		return nil, false
	}
	ext := f.Extension
	baseVar, extVar := ext.BaseVar, ext.ExtVar
	if baseVar == "" || extVar == "" || baseVar == extVar {
		return nil, false
	}

	// (a) y² − a, monic, no y¹ term.
	mp := ext.MinimalPoly
	if mp.Var != extVar || mp.Degree() != 2 || mp.Head == nil || mp.Head.Exp != 2 || mp.Head.Next != nil ||
		mp.Head.Coeff == nil || !mp.Head.Coeff.Simplify().IsOne() || mp.Const == nil || mp.Const.IsZero() {
		return nil, false
	}
	a := mp.Const.Neg().Simplify()

	algConsts := algebraicConstantNames(field)
	isConstant := func(v string) bool {
		if v == baseVar || v == extVar {
			return false
		}
		if D.ConstantVars != nil && D.ConstantVars[v] {
			return true
		}
		if dv, has := D.VarDeriv[v]; has {
			return dv != nil && dv.Simplify().IsZero()
		}
		if field != nil {
			for _, e := range field.Extensions {
				if e != nil && e.Var == v {
					return false // a tower generator with no recorded derivative
				}
			}
		}
		return true // a symbolic parameter
	}
	inKx := func(r *polynomial.RationalFunc, allowAlgebraicConstants bool) bool {
		for _, v := range polynomial.RationalFuncVariableNames(r) {
			if v == baseVar {
				continue
			}
			if !isConstant(v) || (!allowAlgebraicConstants && algConsts[v]) {
				return false
			}
		}
		return true
	}

	// (b) a ∈ Q(params)(x) with an odd kernel of degree ≥ 3 (≥ 1 for irreducibility over K̄(x),
	// ≥ 3 for genus ≥ 1). Without a field there is no record of which symbols are algebraic
	// constants, so only declared parameters (D.ConstantVars) may occur.
	if !inKx(a, false) {
		return nil, false
	}
	if field == nil {
		for _, v := range polynomial.RationalFuncVariableNames(a) {
			if v != baseVar && (D.ConstantVars == nil || !D.ConstantVars[v]) {
				return nil, false
			}
		}
	}
	num, errN := polynomial.PolyMVToPolyOverFieldSafe(a.Num, baseVar)
	den, errD := polynomial.PolyMVToPolyOverFieldSafe(a.Den, baseVar)
	if errN != nil || errD != nil || num == nil || den == nil || num.IsZero() || den.IsZero() {
		return nil, false
	}
	_, kNum, errKN := splitSquareAndOddKernel(num)
	_, kDen, errKD := splitSquareAndOddKernel(den)
	if errKN != nil || errKD != nil || kNum == nil || kDen == nil {
		return nil, false
	}
	if kNum.Degree()+kDen.Degree() < 3 {
		return nil, false
	}

	// (c) g = g₀ + g₁·y with g₀, g₁, D(x) in K(x).
	rep := f.Rep
	if rep.Var != "" && rep.Var != extVar {
		return nil, false
	}
	var g1 *polynomial.RationalFunc
	for t := rep.Head; t != nil; t = t.Next {
		if t.Coeff == nil {
			continue
		}
		c := t.Coeff.Simplify()
		if c.IsZero() {
			continue
		}
		if t.Exp != 1 || g1 != nil {
			return nil, false
		}
		g1 = c
	}
	if g1 == nil || rep.Const == nil {
		return nil, false
	}
	g0 := rep.Const.Simplify()
	if g0.IsZero() {
		return nil, false
	}
	if !inKx(g0, true) || !inKx(g1, true) {
		return nil, false
	}
	dx, has := D.VarDeriv[baseVar]
	if !has || dx == nil || dx.Simplify().IsZero() || !inKx(dx, true) {
		return nil, false
	}
	return NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(extVar, g1, 1), ext), true
}

// algebraicConstantNames lists the variables that name the field's algebraic constants.
func algebraicConstantNames(field *polynomial.DifferentialField) map[string]bool {
	out := map[string]bool{}
	if field == nil || field.ConstField == nil {
		return out
	}
	if field.ConstField.ConstVar != "" {
		out[field.ConstField.ConstVar] = true
	}
	for _, ac := range field.ConstField.AlgebraicConstants {
		if ac != nil && ac.MinimalPoly != nil && ac.MinimalPoly.Var != "" {
			out[ac.MinimalPoly.Var] = true
		}
	}
	return out
}
