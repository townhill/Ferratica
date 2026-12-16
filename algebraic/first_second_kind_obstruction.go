package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// Phase 6A: certified first/second-kind obstruction (Schultz §5, NewMath pages 20-21).
//
// Setting: h has been reduced to simple finite poles, and a CERTIFIED residue-correct log part T
// exists (residue lattice + combination divisors + Miller generators, or an exactly verified
// classical construction). Then ω = h − Σ dlog(T) has zero residues at the FINITE places. By
// Liouville + uniqueness of the residue-matched log part (a combination of log derivatives with
// zero residues at EVERY place is zero, Trager Ch.5 printed p.273), h is elementary ⟺ ω is EXACT
// — PROVIDED ω also has zero residue at every place over x = ∞. A remainder with a nonzero
// residue at infinity is NOT a second-kind differential (Schultz printed p.17: Ω₂ = residue 0 at
// EVERY place); its elementarity is decided by an infinity-divisor log part (Pell/torsion
// routes), never by this certificate (Ferratica-zoqh1).
//
// The certificate proves ω non-exact AND second kind constructively:
//
//	ω = Σⱼ cⱼ·ω₁ⱼ + Σᵢ bᵢ·w2ᵢ + Σₖ aₖ·πₖ + D(E),   aₖ = 0,   (c, b) ≠ 0,
//
// where the ω₁ⱼ are the holomorphic (first-kind) differentials; the w2ᵢ and πₖ come from
// Lemma 5.5-style candidates xˡ·ηᵢ selected HERE (greedily, each verified outside the span of
// the exact generators and the previously selected classes), 2g + m − 1 classes in all (m = the
// number of places over x = ∞; Lemma 5.2: dim Ω₃^∞ = g + m − 1); the m − 1 πₖ span Ω₃^∞ modulo
// Ω₁ and the w2ᵢ are the candidates with those residues REMOVED (Lemma 5.2(3), the last
// sentence of Lemma 5.5), each re-verified to have residue 0 at every place over ∞; and
// E = Σⱼ aⱼ·xˡ·ηᵢ is an EXPLICIT exact witness. Every ingredient is exact and re-verified:
//
//	(I1) {ω₁ⱼ} ∪ {w2ᵢ} ∪ {πₖ} is independent modulo the exact generators
//	     T = {d(xˡ·ηᵢ)} by construction (exact rational linear algebra at each selection);
//	(I2) the displayed identity reconstructs ω exactly (coefficient-wise re-verification);
//	(I3) (c, b) ≠ 0 and every πₖ coefficient is 0;
//	(I4) ω has residue 0 at every place: at finite places because every generator is regular
//	     there (ω₁ holomorphic for a squarefree radicand, xˡ·ηᵢ·dx with ηᵢ integral, exact
//	     differentials of integral functions) and (I2) holds; at the places over ∞ by the exact
//	     residue computation of infinityResidueModel (or, with a single place over ∞, by the
//	     residue theorem), applied to ω directly and to every w2ᵢ.
//
// With Lemma 5.5's completeness (Ω_ex ∩ Ω̄₂,r = span(T_r) for r at least ω's infinity pole
// bound — r is recorded in the certificate) an exact ω would lie in span(T), contradicting
// (I1)+(I3); hence ω is not exact and, being second kind (I4), h is PROVED non-elementary.
type FirstSecondKindObstructionCertificate struct {
	Genus                  int
	FirstKindCoefficient   *big.Rat   // c: coefficient of the FIRST holomorphic basis differential (= FirstKindCoefficients[0])
	FirstKindCoefficients  []*big.Rat // all g holomorphic coefficients (genus 2: dx/y and x·dx/y)
	SecondKindCoefficients []*big.Rat // bᵢ: coefficients of the selected second-kind class representatives
	// FirstKindDifferential is the first holomorphic differential (= FirstKindDifferentials[0])
	// and ClassRepresentatives are the selected w2ᵢ, so callers can present the Abelian-integral
	// classification ∫ω = Σⱼ cⱼ·∫ω₁ⱼ + Σᵢ bᵢ·∫w2ᵢ + E without re-deriving the generators.
	FirstKindDifferential  *AlgebraicFunction
	FirstKindDifferentials []*AlgebraicFunction
	ClassRepresentatives   []*AlgebraicFunction
	// ThirdKindRepresentatives are the m − 1 classes πₖ spanning Ω₃^∞ modulo Ω₁ (Schultz
	// Lemma 5.2) that were split off the candidates; ω's coefficient on each is ZERO. Empty when
	// there is a single place over x = ∞.
	ThirdKindRepresentatives []*AlgebraicFunction
	// InfinitePlaces is m, the number of places over x = ∞ over the algebraic closure.
	InfinitePlaces int
	// ResidueFreeVerified: ω and every ClassRepresentatives element were PROVED to have residue
	// 0 at every place, finite and infinite (I4); InfinityResidueMethod says how ∞ was decided.
	ResidueFreeVerified   bool
	InfinityResidueMethod string
	ExactWitness          *AlgebraicFunction
	ExactSpanBound        int // the r used for T = {d(xˡ·ηᵢ) : l ≤ r − δᵢ}
	IdentityVerified      bool
	IndependenceVerified  bool
	Description           string
	SourceCitations       []string
}

// CertifyFirstSecondKindObstruction attempts the constructive non-exactness proof for a
// differential coefficient omega that must be residue-free at EVERY place. ok=false is a typed
// decline (unsupported model, span solve failed, omega proved exact, or omega has — or may
// have — a nonzero residue at a place over x = ∞), never a verdict. The residue-freeness is
// PROVED here, not assumed from the caller (Ferratica-zoqh1).
func CertifyFirstSecondKindObstruction(
	omega *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
) (*FirstSecondKindObstructionCertificate, bool, error) {
	if omega == nil || omega.Rep == nil || omega.Rep.IsZero() ||
		basis == nil || basis.Extension == nil || basis.Extension.MinimalPoly == nil || D == nil {
		return nil, false, nil
	}
	ext := basis.Extension
	// The certificate reads omega as the differential omega·dx on a curve over the constants, which
	// is Schultz's setting (§4-§5: k(x) with D = d/dx and k the constants). Under any other
	// derivation the differential of the integrand is omega·dx/D(x), whose residues at the places
	// over x = ∞ differ, so a "residue-free" verdict about omega·dx proves nothing: under
	// D(x) = 1/(x+2), x/((x+2)·√(1+x^4)) is D(½·log(x²+√(1+x^4))), elementary, while
	// x/((x+2)·√(1+x^4))·dx is residue-free at infinity (Ferratica-pasar).
	if _, ok := infinitePlaceReductionDerivationOK(omega, ext, D); !ok {
		return nil, false, nil
	}
	g := Genus(basis)
	// Scope: superelliptic models with a known holomorphic basis —
	//   D=2 (hyperelliptic y²=f): ANY genus g ≥ 1, Ω₁ = span{xʲ·dx/y : j ≤ g−1}
	//     (coefficient functions xʲ·y/f since 1/y = y/f on the curve);
	//   D=3 direct genus-1 model y³ = M₂(x): Ω₁ = span{dx/y²} (coefficient y/M).
	//
	// The genus cap on the hyperelliptic branch was a scope gate, not a capability limit
	// (Ferratica-htue): everything below is written in terms of g, and the basis
	// formula is the classical one for every g. The superelliptic branch keeps its cap —
	// deriving Ω₁ for y^n = f at n ≥ 3 is Ferratica-mi36, and guessing there would
	// produce a wrong VERDICT rather than a missed one.
	deg := ext.MinimalPoly.Degree()
	switch {
	case deg == 2 && g >= 1:
	case deg == 3 && g == 1:
	default:
		return nil, false, nil
	}
	if deg == 2 && !hyperellipticRadicandSquarefree(ext) {
		// The holomorphic basis {xʲ·dx/y} and Genus' closed form are theorems only for a
		// SQUAREFREE radicand: on y² = x²·(x³+1), "dx/y" = dx/(x·√(x³+1)) has residues at x = 0,
		// so it is neither holomorphic nor a certificate ingredient (Ferratica-zoqh1).
		return nil, false, nil
	}
	resModel, why := newInfinityResidueModel(ext)
	if why != "" || resModel == nil {
		return nil, false, nil
	}
	w1s, okW1 := knownHolomorphicBasis(basis)
	if !okW1 || len(w1s) != g {
		return nil, false, nil
	}

	// Exact-span generators T = {d(xˡ·ηᵢ)} with antiderivatives xˡ·ηᵢ, with r covering both the
	// Lemma 5.5 default and omega's infinity pole bound (from its coordinate degrees).
	r, okR := obstructionExactSpanBound(omega, basis)
	if !okR {
		return nil, false, nil
	}
	exactGens, antiderivs, err := buildExactSpanGenerators(basis, D, r)
	if err != nil || len(exactGens) == 0 {
		return nil, false, nil
	}

	// (I1) Build the generating set BY CONSTRUCTION independent modulo span(T): start from the
	// ω₁ⱼ (which must themselves escape span(T) — a holomorphic differential is never exact),
	// then greedily add Lemma 5.5 candidates xˡ·ηᵢ not in the span of (T ∪ selected) until
	// 2g + m − 1 classes: g first-kind, g second-kind and m − 1 third-kind at infinity (Schultz
	// Lemma 5.2: dim Ω₃^∞ = g + m − 1). Stopping at 2g — as this routine did before
	// Ferratica-zoqh1 — can keep a third-kind class (e.g. y·dx on y² = x⁴+2x, residues
	// ∓1 at ∞±) and silently drop a second-kind one. NOTE: the shared
	// ComputeSecondKindDifferentials selection is not reused here — its representative can
	// degenerate to a first-kind class modulo the LARGER exact span this certificate uses
	// (observed on y³=x²+2: its w2=y satisfies y ≡ (4/5)·ω₁ mod d(xy)), and a dependent
	// generating set would break the verdict.
	need := 2*g + resModel.places - 1
	spanCheck := append([]*AlgebraicFunction{}, exactGens...)
	var gens []*AlgebraicFunction
	for _, w1 := range w1s {
		if inSpan, serr := inConstantSpanModuloBasis(w1, spanCheck, basis); serr != nil || inSpan {
			return nil, false, nil
		}
		gens = append(gens, w1)
		spanCheck = append(spanCheck, w1)
	}
	xPowers, xerr := precomputeXPowers(ext.BaseVar, r)
	if xerr != nil {
		return nil, false, nil
	}
	for l := 0; l <= r && len(gens) < need; l++ {
		for _, eta := range basis.Elements {
			if len(gens) == need {
				break
			}
			if eta == nil || eta.Rep == nil || eta.Rep.IsZero() || l >= len(xPowers) {
				continue
			}
			cand := eta.Scale(xPowers[l])
			if cand == nil || cand.Rep == nil || cand.Rep.IsZero() {
				continue
			}
			inSpan, serr := inConstantSpanModuloBasis(cand, spanCheck, basis)
			if serr != nil {
				return nil, false, nil
			}
			if !inSpan {
				gens = append(gens, cand)
				spanCheck = append(spanCheck, cand)
			}
		}
	}
	if len(gens) != need {
		return nil, false, nil
	}
	nHolo := len(w1s)

	// Schultz Lemma 5.2(3) / last sentence of Lemma 5.5: remove the residues at the places over
	// ∞ from the candidates. The m − 1 pivots πₖ span Ω₃^∞ modulo Ω₁; every remaining w2ᵢ is
	// re-verified to have residue 0 at every place over ∞ (it has no finite pole at all).
	w2s, thirdKind, okSplit := resModel.splitSecondAndThirdKind(gens[nHolo:])
	if !okSplit || len(w2s) != g || len(thirdKind) != resModel.places-1 {
		return nil, false, nil
	}

	// Solve ω = Σ c·ω₁ + Σ b·w2 + Σ a·π + Σ e·T as one exact linear identity.
	span := append([]*AlgebraicFunction{}, w1s...)
	span = append(span, w2s...)
	span = append(span, thirdKind...)
	span = append(span, exactGens...)
	coeffs, ok, err := constantSpanCoefficientsModuloBasis(omega, span, basis)
	if err != nil || !ok || len(coeffs) != len(span) {
		return nil, false, nil
	}
	nW2 := len(w2s)
	nThird := len(thirdKind)
	for k := 0; k < nThird; k++ {
		if a := coeffs[nHolo+nW2+k]; a != nil && a.Sign() != 0 {
			// ω has a NONZERO residue at a place over ∞ (the πₖ carry all of Ω₃^∞/Ω₁): it is not
			// a second-kind differential, so non-exactness proves nothing about elementarity —
			// an infinity-divisor logarithm may absorb it (Ferratica-zoqh1). Decline.
			return nil, false, nil
		}
	}
	// (I4) at infinity, directly on ω — independent of the decomposition above.
	if free, okRes := resModel.residueFreeAtInfinity(omega); !okRes || !free {
		return nil, false, nil
	}
	cs := make([]*big.Rat, nHolo)
	nonzero := false
	for j := 0; j < nHolo; j++ {
		cs[j] = big.NewRat(0, 1)
		if coeffs[j] != nil {
			cs[j] = new(big.Rat).Set(coeffs[j])
		}
		if cs[j].Sign() != 0 {
			nonzero = true
		}
	}
	c := cs[0]
	b := make([]*big.Rat, nW2)
	for i := range w2s {
		b[i] = big.NewRat(0, 1)
		if coeffs[nHolo+i] != nil {
			b[i] = new(big.Rat).Set(coeffs[nHolo+i])
		}
		if b[i].Sign() != 0 {
			nonzero = true
		}
	}
	if !nonzero {
		// ω lies in the exact span — it IS exact; no obstruction (the elementary completion
		// path should handle it).
		return nil, false, nil
	}

	// Explicit exact witness E = Σ a·(xˡ·ηᵢ) and full identity re-verification (I2).
	firstExact := nHolo + nW2 + nThird
	E := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
	for j := range exactGens {
		a := coeffs[firstExact+j]
		if a == nil || a.Sign() == 0 {
			continue
		}
		E = E.Add(antiderivs[j].Scale(polynomial.NewRationalConst(a)))
	}
	dE, derr := E.Deriv(D)
	if derr != nil {
		return nil, false, nil
	}
	recon := dE
	for j := range w1s {
		if cs[j].Sign() != 0 {
			recon = recon.Add(w1s[j].Scale(polynomial.NewRationalConst(cs[j])))
		}
	}
	for i := range w2s {
		if b[i].Sign() != 0 {
			recon = recon.Add(w2s[i].Scale(polynomial.NewRationalConst(b[i])))
		}
	}
	minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
	if !algebraicFunctionIsZero(omega.Add(recon.Scale(minusOne))) {
		return nil, false, fmt.Errorf("CertifyFirstSecondKindObstruction: solved identity failed exact reconstruction")
	}

	return &FirstSecondKindObstructionCertificate{
		Genus:                    g,
		FirstKindCoefficient:     c,
		FirstKindCoefficients:    cs,
		SecondKindCoefficients:   b,
		FirstKindDifferential:    w1s[0],
		FirstKindDifferentials:   w1s,
		ClassRepresentatives:     w2s,
		ThirdKindRepresentatives: thirdKind,
		InfinitePlaces:           resModel.places,
		ResidueFreeVerified:      true,
		InfinityResidueMethod:    resModel.method,
		ExactWitness:             E,
		ExactSpanBound:           r,
		IdentityVerified:         true,
		IndependenceVerified:     true,
		Description: fmt.Sprintf(
			"the remainder ω has residue 0 at every place (finite: regular generators; over x = ∞: %d place(s), verified exactly) and decomposes exactly as ω = %s·(dx/%s^%d) + Σ bᵢ·w2ᵢ + D(E) with (c,b) ≠ 0, where the w2ᵢ are second-kind representatives with their infinite residues removed (Schultz Lemmas 5.2/5.5, r=%d) and {ω₁} ∪ {w2ᵢ} ∪ {πₖ} is independent modulo the exact span; a nonzero second-kind class is never exact on a genus-%d curve, so the integral is NOT elementary",
			resModel.places, c.RatString(), ext.ExtVar, deg-1, r, g),
		SourceCitations: []string{
			"Schultz, Trager's Algorithm Revisited, printed p.17 (Ω₂: residue 0 at EVERY place), Lemma 5.2 p.18 (dim Ω₃^∞ = g+m−1; removing the infinite residues), Lemma 5.5 p.20 (representatives from S modulo T, then remove the residues at the infinite places)",
			"Stichtenoth GTM 254, Cor. 4.3.3 p.171 (residue theorem) and Prop. 3.7.3 p.122 (total ramification at ∞ when gcd(n, deg M) = 1)",
			"classical: a nonzero holomorphic differential on a genus ≥ 1 curve is not exact (an antiderivative would be everywhere regular, hence constant)",
			"Liouville + residue uniqueness (Trager Ch.5, printed p.273): with a certified residue-correct log part T and ω = h − Σ dlog(T) residue-free at every place, h elementary ⟺ ω exact",
		},
	}, true, nil
}

// hyperellipticRadicandSquarefree reports whether y² = q has a squarefree polynomial radicand
// with rational coefficients (gcd(q, q') constant). Only then are Genus' closed form and the
// holomorphic basis {xʲ·dx/y : j < g} theorems.
func hyperellipticRadicandSquarefree(ext *AlgebraicExtension) bool {
	M, ok := extensionRadicand(ext)
	if !ok {
		return false
	}
	fPoly := polynomial.PolyMVToPolyOverField(M, ext.BaseVar)
	if fPoly == nil || fPoly.IsZero() || !superellipticCoeffsAreConstant(fPoly) {
		return false
	}
	return superellipticRadicandIsSquarefree(fPoly)
}

// obstructionExactSpanBound picks r for the exact span T = {d(xˡ·ηᵢ) : l ≤ r − δᵢ}: the Lemma
// 5.5 default (max δᵢ) raised to cover omega's infinity pole bound, estimated from its
// integral-basis coordinate degrees (deg num − deg den + δᵢ), plus the 2g+2 safety extension the
// second-kind construction itself uses.
func obstructionExactSpanBound(omega *AlgebraicFunction, basis *IntegralBasis) (int, bool) {
	coords, err := getCoordinates(omega, basis, nil)
	if err != nil || len(coords) == 0 {
		return 0, false
	}
	delta := secondKindInfinityPoleOrders(basis)
	r := 1
	for _, d := range delta {
		if d > r {
			r = d
		}
	}
	g := Genus(basis)
	for i, rf := range coords {
		if rf == nil || rf.IsZero() {
			continue
		}
		degNum := rf.Num.Degree()
		degDen := 0
		if rf.Den != nil {
			degDen = rf.Den.Degree()
		}
		di := 0
		if i < len(delta) {
			di = delta[i]
		}
		if bound := degNum - degDen + di + 1; bound > r {
			r = bound
		}
	}
	return r + 2*g + 2, true
}

// buildExactSpanGenerators returns T = {d(xˡ·ηᵢ) : 0 ≤ l ≤ r − δᵢ} together with the matching
// antiderivatives xˡ·ηᵢ (so an exact witness can be assembled explicitly from span
// coefficients). This mirrors the T-construction inside ComputeSecondKindDifferentials.
func buildExactSpanGenerators(
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	r int,
) ([]*AlgebraicFunction, []*AlgebraicFunction, error) {
	if basis == nil || basis.Extension == nil || D == nil {
		return nil, nil, fmt.Errorf("buildExactSpanGenerators: missing inputs")
	}
	delta := secondKindInfinityPoleOrders(basis)
	xPowers, err := precomputeXPowers(basis.Extension.BaseVar, r)
	if err != nil {
		return nil, nil, err
	}
	var gens, antis []*AlgebraicFunction
	for i, eta := range basis.Elements {
		if eta == nil || eta.Rep == nil || eta.Rep.IsZero() {
			continue
		}
		maxL := r
		if i < len(delta) {
			maxL = r - delta[i]
		}
		if maxL < 0 {
			continue
		}
		for l := 0; l <= maxL && l < len(xPowers); l++ {
			w := eta.Scale(xPowers[l])
			dw, derr := w.Deriv(D)
			if derr != nil || dw == nil || dw.Rep == nil || dw.Rep.IsZero() {
				continue
			}
			gens = append(gens, dw)
			antis = append(antis, w)
		}
	}
	return gens, antis, nil
}

// knownHolomorphicBasis returns the holomorphic (first-kind) coefficient-function basis for the
// models where it is known exactly:
//
//	D=2 hyperelliptic y² = f, ANY genus g ≥ 1:  {xʲ·y/f : 0 ≤ j ≤ g−1}  (xʲ·dx/y)
//	D=3 direct genus-1 model y³ = M₂(x):        {y/M}                    (dx/y²)
//
// The hyperelliptic case is classical and genus-uniform: for f squarefree of degree d the smooth
// model has g = ⌊(d−1)/2⌋ and {xʲ dx/y : 0 ≤ j ≤ g−1} is a basis of Ω₁. Representing dx/y by the
// coefficient function y/f (valid since 1/y = y/f on the curve) turns that into the list below.
// The previous g ≤ 2 restriction was a scope gate rather than a limit of the formula
// (Ferratica-htue).
//
// ok=false for unsupported models (never a guess). Shared by the obstruction certificate and by
// the Lemma 5.5 second-kind selection (which must EXCLUDE Ω₁ classes from its representatives).

// superellipticHolomorphicBasis builds a basis of the holomorphic differentials on the
// superelliptic curve y^n = f(x) with f squarefree of degree d and gcd(n, d) = 1
// (Ferratica-mi36). The basis is DERIVED from the local data, not tabulated.
//
// THE VALUATIONS. Write omega = x^i * y^(-j) dx.
//
//   - At a finite branch place (f(a) = 0) the place is totally ramified, so v(x-a) = n. Since f
//     has a simple zero there, n*v(y) = v(f) = n gives v(y) = 1, and x - a = t^n gives
//     v(dx) = n-1. Hence v(omega) = -j + (n-1) >= 0 for every j <= n-1: the finite branch places
//     impose NO condition beyond the range of j.
//
//   - At infinity, gcd(n, d) = 1 means a single totally ramified place, so v(x) = -n,
//     n*v(y) = d*v(x) gives v(y) = -d, and v(dx) = -n-1. Hence
//
//     v(omega) = -i*n + j*d - n - 1 >= 0   <=>   i <= (j*d - n - 1)/n.
//
// So the basis is x^i dx / y^j for 1 <= j <= n-1 and 0 <= i <= floor((j*d - n - 1)/n).
//
// The coefficient of dx is represented as x^i * y^(n-j) / M, using y^n = M to clear the negative
// power: for j = n-1 that is y/M, which is exactly the element the previous hard-coded genus-1
// cubic case used, so this construction reproduces it rather than replacing it with something
// different.
//
// SELF-CHECK. The number of basis elements must equal the genus the caller already computed. That
// is a real check, not a formality: the count is sum over j of floor((j*d-n-1)/n)+1, while Genus
// comes from the integral basis, so agreement is two independent routes to the same number. On
// disagreement this DECLINES rather than emitting a partial basis, because a short basis would
// silently under-span Omega_1 and make the obstruction certificate unsound.
func superellipticHolomorphicBasis(
	ext *AlgebraicExtension,
	M *polynomial.PolyMV,
	n, g int,
) ([]*AlgebraicFunction, bool) {
	if ext == nil || M == nil || n < 3 || g < 1 {
		return nil, false
	}
	baseVar := ext.BaseVar
	if baseVar == "" {
		return nil, false
	}
	// f must be a genuine polynomial in the base variable.
	fPoly := polynomial.PolyMVToPolyOverField(M, baseVar)
	if fPoly == nil || fPoly.IsZero() {
		return nil, false
	}
	d := fPoly.Degree()
	if d < 1 {
		return nil, false
	}
	// Every coefficient must be a rational constant: if M mentions another variable the local
	// analysis above (v(x) = -n, v(y) = -d at a single place at infinity) does not apply.
	if !superellipticCoeffsAreConstant(fPoly) {
		return nil, false
	}
	// gcd(n, d) = 1: exactly one place at infinity, which is what the valuation above assumes.
	if new(big.Int).GCD(nil, nil, big.NewInt(int64(n)), big.NewInt(int64(d))).Cmp(big.NewInt(1)) != 0 {
		return nil, false
	}
	// f squarefree: the finite-branch valuation assumed a SIMPLE zero of f.
	if !superellipticRadicandIsSquarefree(fPoly) {
		return nil, false
	}

	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar(baseVar), one)
	xF := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(xRF), ext)

	var out []*AlgebraicFunction
	for j := 1; j <= n-1; j++ {
		// i <= (j*d - n - 1)/n, using FLOOR (the numerator is negative for small j).
		num := j*d - n - 1
		maxI := floorDivInt(num, n)
		if maxI < 0 {
			continue
		}
		// coefficient of dx is y^(n-j) / M, since 1/y^j = y^(n-j)/y^n = y^(n-j)/M.
		base := NewAlgebraicFunction(
			polynomial.NewPolyOverFieldMonomial(ext.ExtVar,
				polynomial.NewRationalFunc(one, M), n-j),
			ext)
		term := base
		for i := 0; i <= maxI; i++ {
			if i > 0 {
				term = xF.Mul(term)
			}
			out = append(out, term)
		}
	}
	if len(out) != g {
		return nil, false
	}
	return out, true
}

// floorDivInt is integer division rounding toward negative infinity, which Go's / does not do for
// negative numerators. The superelliptic bound needs a true floor: for small j the numerator
// j*d-n-1 is negative and truncation would admit a differential with a pole at infinity.
func floorDivInt(a, b int) int {
	q := a / b
	if (a%b != 0) && ((a < 0) != (b < 0)) {
		q--
	}
	return q
}

// superellipticCoeffsAreConstant reports whether every coefficient of f is a rational constant,
// i.e. f is a polynomial in the base variable alone.
func superellipticCoeffsAreConstant(f *polynomial.PolyOverField) bool {
	if f == nil {
		return false
	}
	if f.Const != nil && !f.Const.IsZero() {
		if _, ok := ratFromConstRationalFunc(f.Const); !ok {
			return false
		}
	}
	for t := f.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		if _, ok := ratFromConstRationalFunc(t.Coeff); !ok {
			return false
		}
	}
	return true
}

// superellipticRadicandIsSquarefree reports whether f has no repeated factor, i.e. gcd(f, f') is a
// nonzero constant.
func superellipticRadicandIsSquarefree(f *polynomial.PolyOverField) bool {
	if f == nil || f.IsZero() || f.Degree() < 1 {
		return false
	}
	fp, err := f.Differentiate()
	if err != nil || fp == nil || fp.IsZero() {
		return false
	}
	gcd, err := polynomial.PolyGCD(f, fp)
	if err != nil || gcd == nil || gcd.IsZero() {
		return false
	}
	return gcd.Degree() == 0
}

func knownHolomorphicBasis(basis *IntegralBasis) ([]*AlgebraicFunction, bool) {
	if basis == nil || basis.Extension == nil || basis.Extension.MinimalPoly == nil {
		return nil, false
	}
	ext := basis.Extension
	g := Genus(basis)
	deg := ext.MinimalPoly.Degree()
	M, okM := extensionRadicand(ext)
	if !okM {
		return nil, false
	}
	if deg >= 3 {
		// Superelliptic y^n = f(x), derived rather than tabulated (Ferratica-mi36).
		if out, ok := superellipticHolomorphicBasis(ext, M, deg, g); ok {
			return out, true
		}
		// Fall back to the original hard-coded genus-1 cubic model when the general
		// construction declines (e.g. gcd(n, deg f) > 1, which changes the places at infinity).
		if !(deg == 3 && g == 1) {
			return nil, false
		}
		if model, okModel := buildGenus1WeierstrassModel(M, ext.BaseVar); !okModel || model.kind != g1ModelDirect {
			return nil, false
		}
	} else if !(deg == 2 && g >= 1) {
		return nil, false
	}
	w1Base := NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial(ext.ExtVar,
			polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), M), 1),
		ext)
	out := []*AlgebraicFunction{w1Base}
	if deg == 2 {
		// xʲ·dx/y for j = 1 .. g−1. The j = g−1 element is the extremal one: one more would
		// have a pole at infinity, one fewer would leave Ω₁ under-spanned, and the caller
		// checks len(out) == g before using the result either way.
		xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar(ext.BaseVar), polynomial.NewPolyConst(big.NewRat(1, 1)))
		xF := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(xRF), ext)
		term := w1Base
		for j := 1; j <= g-1; j++ {
			term = xF.Mul(term)
			out = append(out, term)
		}
	}
	return out, true
}
