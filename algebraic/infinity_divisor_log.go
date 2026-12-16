package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// Phase 6F: infinity-divisor logarithmic construction (Abel's method / Trager Ch.6 spirit).
//
// Setting: on a quadratic tower y² = q(x) with q squarefree of even degree ≥ 4 and square
// leading coefficient, the reduced differential h has (potential) residues only at the two
// places at infinity. A polynomial Pell solution A² − q·B² = c (nonzero constant) gives the
// function v = A + B·y with divisor supported ONLY at infinity (v·(A − B·y) = c has no finite
// zeros, and v is finite at every finite place), i.e. div(v) = m·(∞₋ − ∞₊). So κ·dlog(v) is the
// residue-matched infinity log part for the right constant κ, and the FULL structure is found by
// solving ONE exact linear identity in (κ, c₁, bᵢ, aⱼ):
//
//	h = κ·dlog(v) + c₁·ω₁ + Σᵢ bᵢ·w2ᵢ + Σⱼ aⱼ·d(xˡ·ηᵢ)
//
// (ω₁/w2ᵢ present when the genus-1 H¹ machinery supports the model; the exact generators T are
// always available). The identity is re-verified coefficient-wise, making the verdicts
// self-proving:
//
//   - (c₁, b) = 0: ELEMENTARY — ∫h = κ·log(v) + E with E = Σ aⱼ·xˡ·ηᵢ explicit.
//   - (c₁, b) ≠ 0: h − κ·dlog(v) − D(E) = c₁·ω₁ + Σb·w2 is residue-free and, by the generator
//     independence modulo the exact span (verified), NOT exact — with the residue-matched log
//     part κ·dlog(v) subtracted, Liouville gives a PROVED non-elementary verdict carrying the
//     log part and the Abelian classification.
//
// Trager's thesis example ∫x/√(x⁴+10x²−96x−71)dx resolves here natively: the Pell solution has
// deg A = 8 and the identity yields κ = −1/8 with (c₁,b) = 0 — the famous degree-8 logarithm.
func tryInfinityPellLogOutcome(
	g *AlgebraicFunction,
	h *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
) (*IntegrationResult, bool) {
	if h == nil || h.Rep == nil || h.Rep.IsZero() ||
		basis == nil || basis.Extension == nil || basis.Extension.MinimalPoly == nil || D == nil {
		return nil, false
	}
	ext := basis.Extension
	if ext.MinimalPoly.Degree() != 2 {
		return nil, false
	}
	q, okQ := extensionRadicand(ext)
	if !okQ {
		return nil, false
	}
	qCoeffs, okC := univariateRatCoeffs(q, ext.BaseVar)
	if !okC || len(qCoeffs) < 5 || (len(qCoeffs)-1)%2 != 0 {
		return nil, false // Pell construction needs even degree ≥ 4
	}

	aCoeffs, bCoeffs, _, okP := polynomial.PolynomialPellFundamental(qCoeffs)
	if !okP {
		return nil, false // [∞₊−∞₋] non-torsion within budget: no infinity logarithm exists
	}
	aPoly := ratCoeffsToPolyMVIn(aCoeffs, ext.BaseVar)
	bPoly := ratCoeffsToPolyMVIn(bCoeffs, ext.BaseVar)
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	v := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(aPoly, one)).
			Add(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalFunc(bPoly, one), 1)),
		ext)
	dv, derr := v.Deriv(D)
	if derr != nil {
		return nil, false
	}
	vInv, ierr := v.Inv()
	if ierr != nil {
		return nil, false
	}
	dlogV := dv.Mul(vInv)

	// Span: dlog(v), then (when supported) the H¹ generators, then the exact generators.
	r, okR := obstructionExactSpanBound(h, basis)
	if !okR {
		return nil, false
	}
	exactGens, antiderivs, err := buildExactSpanGenerators(basis, D, r)
	if err != nil || len(exactGens) == 0 {
		return nil, false
	}
	gens := []*AlgebraicFunction{dlogV}
	nH1 := 0
	residueFreeW2 := false
	var w1 *AlgebraicFunction
	if Genus(basis) == 1 {
		w1 = NewAlgebraicFunction(
			polynomial.NewPolyOverFieldMonomial(ext.ExtVar,
				polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), q), 1),
			ext)
		spanCheck := append(append([]*AlgebraicFunction{}, exactGens...), dlogV)
		if inSpan, serr := inConstantSpanModuloBasis(w1, spanCheck, basis); serr == nil && !inSpan {
			gens = append(gens, w1)
			nH1 = 1
			spanCheck = append(spanCheck, w1)
			xPowers, xerr := precomputeXPowers(ext.BaseVar, r)
			if xerr == nil {
				for l := 0; l <= r && nH1 < 2; l++ {
					for _, eta := range basis.Elements {
						if nH1 == 2 || eta == nil || eta.Rep == nil || eta.Rep.IsZero() || l >= len(xPowers) {
							continue
						}
						cand := eta.Scale(xPowers[l])
						if cand == nil || cand.Rep == nil || cand.Rep.IsZero() {
							continue
						}
						if inSpan, serr := inConstantSpanModuloBasis(cand, spanCheck, basis); serr == nil && !inSpan {
							gens = append(gens, cand)
							spanCheck = append(spanCheck, cand)
							nH1 = 2
						}
					}
				}
			}
			// Schultz Lemma 5.2(3) / end of Lemma 5.5 (Ferratica-zoqh1): the candidate
			// xˡ·ηᵢ may carry residues at ∞± (y·dx on y² = x⁴+2x has ∓1), so it is not yet a
			// second-kind class. dlog(v) spans Ω₃^∞ modulo Ω₁ here (m = 2 places, residues ∓ord),
			// so subtract the multiple of dlog(v) that cancels the candidate's free residue
			// coordinate and re-verify the result residue-free at every place over ∞. The span
			// is unchanged, so no verdict changes — but κ below is then THE residue-matched
			// coefficient and the representative passed to the classification is genuinely
			// second kind. If the residues cannot be decided the H¹ generators are dropped
			// (the elementary outcome is still available; a non-elementary one then declines).
			if nH1 == 2 {
				if w2, okW2 := pellSecondKindRepresentative(gens[2], dlogV, ext); okW2 {
					gens[2] = w2
					residueFreeW2 = true
				} else {
					gens = gens[:1]
					nH1 = 0
				}
			}
		}
	}

	span := append(append([]*AlgebraicFunction{}, gens...), exactGens...)
	coeffs, ok, err := constantSpanCoefficientsModuloBasis(h, span, basis)
	if err != nil || !ok || len(coeffs) != len(span) {
		return nil, false
	}
	kappa := big.NewRat(0, 1)
	if coeffs[0] != nil {
		kappa = new(big.Rat).Set(coeffs[0])
	}
	if kappa.Sign() == 0 {
		return nil, false // no infinity log part used — leave to the residue-free machinery
	}
	h1Coeffs := make([]*big.Rat, len(gens)-1)
	h1Nonzero := false
	for i := 1; i < len(gens); i++ {
		h1Coeffs[i-1] = big.NewRat(0, 1)
		if coeffs[i] != nil {
			h1Coeffs[i-1] = new(big.Rat).Set(coeffs[i])
		}
		if h1Coeffs[i-1].Sign() != 0 {
			h1Nonzero = true
		}
	}

	// Explicit exact part E and full identity re-verification.
	E := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
	for j := range exactGens {
		a := coeffs[len(gens)+j]
		if a == nil || a.Sign() == 0 {
			continue
		}
		E = E.Add(antiderivs[j].Scale(polynomial.NewRationalConst(a)))
	}
	dE, derr2 := E.Deriv(D)
	if derr2 != nil {
		return nil, false
	}
	recon := dlogV.Scale(polynomial.NewRationalConst(kappa)).Add(dE)
	for i := 1; i < len(gens); i++ {
		if h1Coeffs[i-1].Sign() != 0 {
			recon = recon.Add(gens[i].Scale(polynomial.NewRationalConst(h1Coeffs[i-1])))
		}
	}
	minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
	if !algebraicFunctionIsZero(h.Add(recon.Scale(minusOne))) {
		return nil, false
	}

	logTerm := LogTerm{Coeff: polynomial.NewRationalConst(kappa), Argument: v}

	if !h1Nonzero {
		return &IntegrationResult{
			RationalPart: g.Add(E),
			LogTerms:     []LogTerm{logTerm},
			IsElementary: true,
		}, true
	}

	// Nonzero H¹ class after subtracting the residue-matched infinity log part: PROVED
	// non-elementary (the obstruction argument, with κ·dlog(v) as the certified log part).
	if len(gens) < 2 || (len(gens) == 3 && !residueFreeW2) || !hyperellipticRadicandSquarefree(ext) {
		// The non-elementary verdict below needs ω₁ and, when a class candidate is present, a
		// VERIFIED second-kind representative (never violated by the construction above; kept
		// as a guard for the certificate's claims). dx/y is holomorphic only for a squarefree q.
		return nil, false
	}
	obstruction := &FirstSecondKindObstructionCertificate{
		Genus:                    1,
		FirstKindCoefficient:     h1Coeffs[0],
		FirstKindCoefficients:    []*big.Rat{h1Coeffs[0]},
		SecondKindCoefficients:   h1Coeffs[1:],
		FirstKindDifferential:    w1,
		FirstKindDifferentials:   []*AlgebraicFunction{w1},
		ClassRepresentatives:     gens[2:],
		ThirdKindRepresentatives: []*AlgebraicFunction{dlogV},
		InfinitePlaces:           2,
		ResidueFreeVerified:      true,
		InfinityResidueMethod:    "y² = q with deg q even: two places ∞±; the second-kind representative's residues R_A ± √lc·ρ_B verified zero by exact Laurent expansion, dlog(A+B·y) carrying the whole infinity residue",
		ExactWitness:             E,
		ExactSpanBound:           r,
		IdentityVerified:         true,
		IndependenceVerified:     true,
		Description: fmt.Sprintf(
			"after the residue-matched infinity log part %s·log(A+B·%s), the remainder decomposes with a nonzero first/second-kind class (c=%s) — residue-free at every place and never exact on a genus-1 curve",
			kappa.RatString(), ext.ExtVar, h1Coeffs[0].RatString()),
		SourceCitations: []string{
			"Abel/Chebyshev polynomial Pell construction: A²−q·B²=c ⇒ div(A+B·y)=m(∞₋−∞₊)",
			"Schultz, Trager's Algorithm Revisited, Lemma 5.2 p.18 and Lemma 5.5 p.20 (second-kind representatives with the infinite residues removed)",
			"Trager/images/Chapter 6/page_279.png-page_280.png: principal infinity divisors give the log arguments",
		},
	}
	res := buildNonElementaryResultWithReason(
		g, h, []LogTerm{logTerm}, basis, D,
		fmt.Sprintf("certified non-elementary (first/second-kind obstruction after infinity log part): %s", obstruction.Description))
	if res.Certificate != nil {
		res.Certificate.FirstSecondKindObstruction = obstruction
		if classification, okC := buildAbelianIntegralClassification(obstruction, basis); okC {
			res.Certificate.AbelianClassification = classification
		}
	}
	return res, true
}

// pellSecondKindRepresentative returns cand − (ρ(cand)/ρ(dlog v))·dlog v, the Lemma 5.2(3)
// projection of a class candidate onto Ω₂^∞ using dlog v (residues ∓ord at ∞±) as the
// third-kind direction, re-verified residue-free at every place over ∞ (Ferratica-zoqh1).
// The returned differential has no finite pole: cand has none (xˡ·ηᵢ with ηᵢ integral) and
// neither has dlog v (v·(A − B·y) = c is a nonzero constant, so v is a unit at every finite place).
func pellSecondKindRepresentative(cand, dlogV *AlgebraicFunction, ext *AlgebraicExtension) (*AlgebraicFunction, bool) {
	model, why := newInfinityResidueModel(ext)
	if why != "" || model == nil || model.places != 2 {
		return nil, false
	}
	second, third, ok := model.splitSecondAndThirdKind([]*AlgebraicFunction{dlogV, cand})
	if !ok || len(second) != 1 || len(third) != 1 {
		return nil, false
	}
	return second[0], true
}

// univariateRatCoeffs extracts dense rational coefficients of p in varName; ok=false when p has
// other variables or non-constant coefficients.
func univariateRatCoeffs(p *polynomial.PolyMV, varName string) ([]*big.Rat, bool) {
	if p == nil {
		return nil, false
	}
	if p.Var == "" {
		c := big.NewRat(0, 1)
		if p.Const != nil {
			c = new(big.Rat).Set(p.Const)
		}
		return []*big.Rat{c}, true
	}
	if p.Var != varName {
		return nil, false
	}
	deg := p.Degree()
	out := make([]*big.Rat, deg+1)
	for i := range out {
		out[i] = big.NewRat(0, 1)
	}
	if p.Const != nil {
		out[0] = new(big.Rat).Set(p.Const)
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil {
			continue
		}
		if t.Coeff.Var != "" || t.Coeff.Const == nil {
			return nil, false
		}
		if t.Exp >= 0 && t.Exp < len(out) {
			out[t.Exp] = new(big.Rat).Set(t.Coeff.Const)
		}
	}
	return out, true
}

// ratCoeffsToPolyMVIn builds Σ coeffs[i]·varName^i.
func ratCoeffsToPolyMVIn(coeffs []*big.Rat, varName string) *polynomial.PolyMV {
	out := polynomial.NewPolyConst(big.NewRat(0, 1))
	x := polynomial.NewPolyVar(varName)
	pow := polynomial.NewPolyConst(big.NewRat(1, 1))
	for i, c := range coeffs {
		if c != nil && c.Sign() != 0 {
			out = out.Add(polynomial.NewPolyConst(c).Mul(pow))
		}
		if i < len(coeffs)-1 {
			pow = pow.Mul(x)
		}
	}
	return out
}
