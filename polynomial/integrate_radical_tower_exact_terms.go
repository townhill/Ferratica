package polynomial

import (
	"fmt"
	"math/big"
)

// Exact monomial terms of a radical compositum over a transcendental tower
// (Ferratica-2w6kl).
//
// THE PROBLEM. Trager's App. A.1 splits (integrate_sqrt_compositum_isotypic.go,
// integrate_radical_compositum_isotypic.go, integrate_compositum_monomial_base.go) need the
// radicands in K(x), or in K(u) for one monomial u. With A = 1+x+exp(x) and B = x^2+log(x),
//
//	(3*A'*B + 2*A*B')/(6*sqrt(A)*B^(2/3)) = D(sqrt(A)*B^(1/3))
//
// has its radicands in k = Q(x)(exp(x))(log(x)), so none of them applies, and the integrand went
// to the generic wrapper, which declines a degree-6 compositum.
//
// THE STEP. Let k be the tower below the radicals and G = k(y_1..y_m), y_i^{n_i} = R_i in k*.
// Trager App. A.1 (printed p.289, Trager/images/Appendix/page_286.png) states the splitting for
// "any differential field" F: g = sum_e g_e*y^e, g_e in k, y^e = prod y_i^{e_i}. Each monomial
// has a logarithmic derivative in k,
//
//	D(y^e)/y^e = sum_i e_i*D(R_i)/(n_i*R_i) =: f_e,
//
// so D(B*y^e) = (D(B) + f_e*B)*y^e for B in k, and B*y^e is an antiderivative of g_e*y^e exactly
// when B solves the Risch differential equation D(B) + f_e*B = g_e in k (Bronstein Ch.6, RischDE
// p.181). The route answers only when EVERY monomial term has such a B (and g_0 has an elementary
// integral over k); each B is checked by exact arithmetic in k, and the assembled answer is then
// differentiated in the full tower. A term without a solution decides nothing (its integral can
// still be elementary with logarithms): the route declines and the caller continues as before.
//
// SCOPE. handled=false for anything else.
//   - The tower is a transcendental part (at least one extension) with the algebraic extensions
//     on top of it, each y_i^{n_i} - R_i with R_i free of every y_j; no algebraic constants.
//   - At least two radicals, and the integrand involves one other than the top one (a single
//     radical stays with the single-radical route, as in the other App. A.1 splits).
//   - prod n_i <= 64, the size guard of radicalAlgebraNormalForm.
func integrateRadicalTowerExactTerms(fNum, fDen *PolyOverField, field *DifferentialField, tracer Tracer) (*IntegrationResult, bool, error) {
	if tracer == nil {
		tracer = NoOpTracer{}
	}
	gens, k, ok := radicalTowerOverTranscendentalBase(field)
	if !ok {
		return nil, false, nil
	}
	integrandRF, err := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen)
	if err != nil || integrandRF == nil {
		return nil, false, nil
	}
	topVar := field.GetTopVariable()
	genVars := make(map[string]bool, len(gens))
	for _, g := range gens {
		genVars[g.Var] = true
	}
	hasOther := false
	for _, v := range collectRationalFuncVariables(integrandRF) {
		if genVars[v] && v != topVar {
			hasOther = true
		}
	}
	if !hasOther {
		return nil, false, nil
	}

	gcoef, err := radicalAlgebraNormalForm(integrandRF.Num, integrandRF.Den, gens)
	if err != nil {
		return nil, false, nil
	}
	moduli := make([]int, len(gens))
	for i, g := range gens {
		moduli[i] = g.N
	}
	kTop := k.GetTopVariable()
	D := k.DerivOp

	answer := rationalZero
	terms := 0
	for idx, ge := range gcoef {
		if idx == 0 || ge == nil || ge.IsZero() {
			continue
		}
		e := expOfIndexRadical(idx, moduli)
		fe := rationalZero
		monomial := polyOne
		for i, g := range gens {
			if e[i] == 0 {
				continue
			}
			scale := NewRationalConst(big.NewRat(int64(e[i]), int64(g.N)))
			fe = fe.Add(D.DerivRationalFunc(g.R).Div(g.R).Mul(scale))
			monomial = monomial.Mul(NewPolyMVTerm(g.Var, e[i]))
		}
		fe = fe.Simplify()
		B, solved, rdeErr := RischDEGeneralFromRF(fe, ge, D, k, kTop)
		if rdeErr != nil || !solved || B == nil {
			return nil, false, nil
		}
		if !IsZeroInField(D.DerivRationalFunc(B).Add(fe.Mul(B)).Sub(ge).Simplify(), k) {
			return nil, false, nil
		}
		answer = answer.Add(B.Mul(NewRationalFunc(monomial, polyOne)))
		terms++
	}
	if terms == 0 {
		return nil, false, nil
	}
	answer = answer.Simplify()
	num, err := polyMVToPolyOverFieldByVar(answer.Num, topVar)
	if err != nil {
		return nil, false, nil
	}
	den, err := polyMVToPolyOverFieldByVar(answer.Den, topVar)
	if err != nil || den == nil || den.IsZero() {
		return nil, false, nil
	}
	result := &IntegrationResult{RationalPartNum: num, RationalPartDen: den, IsElementary: true}

	if g0 := gcoef[0]; g0 != nil && !g0.IsZero() {
		g0Num, e1 := polyMVToPolyOverFieldInVar(g0.Num, kTop)
		g0Den, e2 := polyMVToPolyOverFieldInVar(g0.Den, kTop)
		if e1 != nil || e2 != nil {
			return nil, false, nil
		}
		base, bErr := Integrate(g0Num, g0Den, k, tracer)
		if bErr != nil || base == nil || !base.IsElementary {
			return nil, false, nil
		}
		result = combineIntegrationResults(result, liftIntegrationResultAsConstant(base))
	}

	ver := VerifyIntegrationResult(result, fNum, fDen, field, &VerificationOptions{SkipNonElementary: true, SkipAlgebraic: false})
	if !ver.AcceptsUnskipped() {
		return nil, false, nil
	}
	// The check above is exact differentiation of this very result in the tower against fNum/fDen.
	result.CertifiedInFunctionField = true
	tracer.AddStep("Exact radical terms",
		fmt.Sprintf("Each of the %d monomial term(s) g_e*y^e has B in k with D(B) + f_e*B = g_e (Trager App. A.1 with RischDE); the sum differentiates back to the integrand in the tower.", terms),
		answer.String())
	return result, true, nil
}

// radicalTowerOverTranscendentalBase returns the radical generators on top of the tower and the
// field k below them, when the tower has the shape described in the file comment.
func radicalTowerOverTranscendentalBase(field *DifferentialField) ([]radicalCompositumGenerator, *DifferentialField, bool) {
	if field == nil || field.DerivOp == nil || field.HasAlgebraicConstants() {
		return nil, nil, false
	}
	exts := field.Extensions
	first := len(exts)
	for first > 0 && exts[first-1] != nil && exts[first-1].Type == ExtensionAlgebraic {
		first--
	}
	if first == 0 || len(exts)-first < 2 {
		return nil, nil, false
	}
	for _, ext := range exts[:first] {
		if ext == nil || ext.Type == ExtensionAlgebraic {
			return nil, nil, false
		}
	}
	genVars := make(map[string]bool)
	for _, ext := range exts[first:] {
		genVars[ext.Var] = true
	}
	gens := make([]radicalCompositumGenerator, 0, len(exts)-first)
	product := 1
	for _, ext := range exts[first:] {
		mp := ext.MinimalPoly
		if mp == nil || mp.Var != ext.Var || mp.Const == nil || mp.Const.IsZero() {
			return nil, nil, false
		}
		n := mp.Degree()
		if n < 2 || mp.Head == nil || mp.Head.Next != nil || mp.Head.Exp != n || mp.Head.Coeff == nil || !mp.Head.Coeff.Simplify().IsOne() {
			return nil, nil, false
		}
		R := mp.Const.Neg().Simplify()
		for _, v := range collectRationalFuncVariables(R) {
			if genVars[v] {
				return nil, nil, false
			}
		}
		product *= n
		if product > 64 {
			return nil, nil, false
		}
		gens = append(gens, radicalCompositumGenerator{Var: ext.Var, N: n, R: R})
	}
	k := field
	for range exts[first:] {
		if k = cloneFieldWithoutTopExtension(k); k == nil {
			return nil, nil, false
		}
	}
	return gens, k, true
}
