package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// Removal of the poles at the special places in the exponential mixed case (Ferratica-p72c5).
// Source: M. Bronstein, "Integration of elementary functions", J. Symbolic Computation 9 (1990)
// 117–173, the exponential case of Part 2: Prop 2.17 (p.148), Prop 2.18 and the systems (S_exp) /
// (S_exp2) (pp.150–152). Page numbers are journal pages; reading notes in
// docs/bronstein_1990_mixed_case.md §5.4.
//
// Over a k with algebraic generators (mixed_exponential_algebraic_base.go) the same steps run with
// another solver for the equations, and the proofs below are not used: algebraicBase sets proofBlock.
//
// SETTING. k a log/exp tower over Q(x), θ = exp(η) certified by mixedExpCoefficientField, K = k(θ, y) with
// y^n = a ∈ k[θ]. The special places are those over θ = 0 and θ = ∞ (Lemma 1.5, p.121). There
// differentiation does not lower the order (Lemma 1.8(2), p.123), so Hermite reduction cannot
// remove a pole and the paper removes it by solving Risch equations over k.
//
// THE RADICAL BASIS. w_i = y^i/d_i (i = 0..n−1, Trager's basis, p.128) has w_i' = λ_i·w_i with
// λ_i = M_ii/E ∈ k(θ) (p.146), so for γ ∈ k and an integer j
//
//	(γ·θ^j·w_i)' = (γ' + j·η'·γ + λ_i·γ)·θ^j·w_i.
//
// λ_i is regular at θ = 0 and at θ = ∞: with a = θ^μ·a₁, a'/a = μ·η' + a₁'/a₁ and D(a₁) is a
// polynomial of the same degree as a₁ (Lemma 1.2(2), p.121). Its values there are
//
//	λ_i(0) = φ·η' + s'/s, 0 ≤ φ < 1,    λ_i(∞) = q_i·η' + s'/s,  q_i = (i·deg a − n·deg d_i)/n ≥ 0,
//
// with s a radical of an element of k in each case.
//
// AT θ = 0. w_0..w_(n−1) is a local integral basis at θ, so f = Σ c_i·w_i is integral over θ = 0 iff
// every c_i ∈ k(θ) is regular at 0 (Prop 1.14, p.127). If c_i = b·θ^(−m) + … with m ≥ 1, the term of
// v with the same pole is γ·θ^(−m)·w_i where
//
//	γ' + (λ_i(0) − m·η')·γ = b,   γ ∈ k.                                   ((S_exp2), p.151)
//
// AT θ = ∞. The components are eigenvectors of the Galois group of K·k̄ over k̄(θ), which permutes the
// places over θ = ∞, so f is integral there iff every c_i·w_i is, i.e. iff deg c_i ≤ −κ_i with
// κ_i = ⌈q_i⌉ (deg of a quotient = deg num − deg den). If deg c_i = δ > −κ_i with leading
// coefficient b, the term of v is γ·θ^δ·w_i where
//
//	γ' + (λ_i(∞) + δ·η')·γ = b,   γ ∈ k.
//
// This is (S_exp2) for θ̄ = 1/θ = exp(−η) (step 6 on p.152) written in the original variable, which
// needs no second integral basis: w_i/θ^κ_i is the basis element of the chart at infinity.
//
// WHY A FAILURE IS A PROOF. Suppose f = v' + Σ c_i·u_i'/u_i (E₁). Each u_i'/u_i is integral at the
// special places (Lemma 1.8), so the polar parts of the components of f there are those of v'.
// Write v = Σ V_i·w_i, V_i ∈ k(θ). If V_i has a pole of order m' ≥ 1 at 0 with leading coefficient
// γ ≠ 0, the leading coefficient of V_i' + λ_i·V_i is γ' + (λ_i(0) − m'·η')·γ. It is not zero:
// otherwise γ'/γ = (m' − φ)·η' − s'/s with m' − φ > 0 would make η' a combination of logarithmic
// derivatives of radicals over k, which mixedExpLowerField excludes. So m' = m and γ solves the
// equation above; no solution in k proves that (E₁) has none (Prop 2.18, p.151). The same holds at
// ∞ with δ + q_i > 0. The equations use the top generator of k and its full derivation.
//
// A pole at ∞ of degree δ < 0 (possible only when κ_i ≥ 2) asks for a term γ·θ^δ·w_i, which has a
// pole over θ = 0. For a normal f, v is integral at the normal places (Lemma 2.7, p.138), so each
// V_i is a Laurent polynomial in θ; its part of negative degree is determined by the polar part of
// c_i at 0, which is zero once the reduction at 0 is done. Then V_i is a polynomial and cannot have
// degree δ < 0: (E₁) has no solution. For an f that is not normal the step declines.
//
// Each solution γ is verified by substitution, and the caller re-checks f = v' + remainder exactly.

// MixedExponentialCaseCertificate records a proof, from the exponential mixed case of Bronstein
// 1990, that the integrand has no elementary integral.
type MixedExponentialCaseCertificate struct {
	// Step names the step that proved it: "special pole", "normal residue", "special residue",
	// "log part" or "remainder".
	Step string
	// Reason is the step's own proof.
	Reason string
	// Theorem cites the results the proof rests on.
	Theorem string
}

func (c *MixedExponentialCaseCertificate) String() string {
	if c == nil {
		return ""
	}
	return fmt.Sprintf("%s: %s (%s)", c.Step, c.Reason, c.Theorem)
}

// mixedExponentialProofPrefix begins every reason the exponential mixed case proves.
const mixedExponentialProofPrefix = "certified non-elementary (exponential mixed case, Bronstein 1990)"

// mixedExpProblem is the exponential setting on a radical: the shared radical-basis data plus
// the coefficient field k, η' and the orders of the basis at θ = ∞.
type mixedExpProblem struct {
	*globalAlgebraicPartProblem
	x         string
	etaPrime  *polynomial.RationalFunc
	baseField *polynomial.DifferentialField // certified k below θ
	radDeg    int                           // deg_θ a
	kappa     []int                         // κ_i = ⌈(i·deg a − n·deg d_i)/n⌉
	lamZero   []*polynomial.RationalFunc    // λ_i(0)
	lamInf    []*polynomial.RationalFunc    // λ_i(∞)
	// algebraicBase is set when k has algebraic generators instead of being a log/exp tower
	// (mixed_exponential_algebraic_base.go). No step then proves anything.
	algebraicBase *mixedAlgebraicBase
}

// newMixedExpProblem checks the setting and returns it, or nil and the reason it is out of scope.
func newMixedExpProblem(f *AlgebraicFunction, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (*mixedExpProblem, string) {
	if f == nil {
		return nil, "missing integrand"
	}
	k := mixedExpCoefficientField(f.Extension, D, field)
	if k == nil {
		return nil, "θ is not a certified exponential monomial over the lower differential field"
	}
	return newMixedExpProblemOver(f, D, field, k, nil)
}

// newMixedExpProblemOver is newMixedExpProblem over a k the caller has certified. algebraicBase is k
// when it has algebraic generators, and nil for a log/exp tower.
func newMixedExpProblemOver(f *AlgebraicFunction, D *polynomial.DiffOperator, field, k *polynomial.DifferentialField,
	algebraicBase *mixedAlgebraicBase) (*mixedExpProblem, string) {
	base, why := newRadicalMonomialProblem(f, D, field, polynomial.ExtensionExp)
	if base == nil {
		return nil, why
	}
	p := &mixedExpProblem{globalAlgebraicPartProblem: base, x: field.BaseVar, algebraicBase: algebraicBase}
	if algebraicBase != nil {
		p.proofBlock = "k has algebraic generators, over which this case proves nothing"
	}
	inputs := append([]*polynomial.RationalFunc{}, polyOverFieldCoefficients(p.radicand)...)
	inputs = append(inputs, polyOverFieldCoefficients(f.Rep)...)
	vars, closed := splitFibreLowerFieldVars(inputs, p.theta, p.ext.ExtVar, D)
	if !closed {
		return nil, "the lower field is not closed under differentiation"
	}
	for _, v := range vars {
		if v != p.x && k.GetExtension(v) == nil {
			return nil, "a coefficient lies outside the certified lower field"
		}
	}
	eta := field.GetExtension(p.theta).Operand
	p.etaPrime = D.DerivRationalFunc(eta).Simplify()
	p.baseField = k
	p.radDeg = p.radicand.Degree()
	p.kappa = make([]int, p.n)
	p.lamZero = make([]*polynomial.RationalFunc, p.n)
	p.lamInf = make([]*polynomial.RationalFunc, p.n)
	for i := 0; i < p.n; i++ {
		q := i*p.radDeg - p.n*p.dDeg[i]
		if q < 0 {
			return nil, "a basis element has a zero at infinity of order above its index"
		}
		p.kappa[i] = (q + p.n - 1) / p.n
		var ok bool
		if p.logDerivs[i], ok = p.canonical(p.logDerivs[i]); !ok {
			return nil, fmt.Sprintf("w_%d'/w_%d has no canonical form over k", i+1, i+1)
		}
		var ok0, okInf bool
		if p.lamZero[i], ok0 = thetaValueAtZero(p.logDerivs[i], p.theta); !ok0 {
			return nil, fmt.Sprintf("w_%d'/w_%d is not regular at θ = 0", i+1, i+1)
		}
		if p.lamInf[i], okInf = thetaValueAtInfinity(p.logDerivs[i], p.theta, 0); !okInf {
			return nil, fmt.Sprintf("w_%d'/w_%d is not regular at θ = ∞", i+1, i+1)
		}
	}
	return p, ""
}

// canonical returns the representative of c ∈ k(θ) whose zero tests are decisions: c itself over a
// log/exp tower, and the reduced form of mixedAlgebraicBase over a k with algebraic generators.
func (p *mixedExpProblem) canonical(c *polynomial.RationalFunc) (*polynomial.RationalFunc, bool) {
	if p.algebraicBase == nil {
		return c, true
	}
	return p.algebraicBase.canonical(c, p.theta)
}

// thetaFraction writes c ∈ k(θ) as num/den with num, den ∈ k[θ] coprime.
func thetaFraction(c *polynomial.RationalFunc, theta string) (num, den *polynomial.PolyOverField, ok bool) {
	c = c.Simplify()
	num, errN := polynomial.PolyMVToPolyOverFieldSafe(c.Num, theta)
	den, errD := polynomial.PolyMVToPolyOverFieldSafe(c.Den, theta)
	if errN != nil || errD != nil || num == nil || den == nil || polyOverFieldVanishes(den) {
		return nil, nil, false
	}
	return num, den, true
}

// thetaLowTerm returns the lowest exponent of θ in p with a nonzero coefficient, and the coefficient.
func thetaLowTerm(p *polynomial.PolyOverField) (int, *polynomial.RationalFunc, bool) {
	for e, c := range coeffsFromPoly(p, p.Degree()+1) {
		if c != nil && !c.Simplify().IsZero() {
			return e, c.Simplify(), true
		}
	}
	return 0, nil, false
}

// thetaPoleAtZero returns the order m ≥ 0 of the pole of c at θ = 0 and, when m ≥ 1, the leading
// coefficient b ∈ k of c = b·θ^(−m) + ….
func thetaPoleAtZero(c *polynomial.RationalFunc, theta string) (int, *polynomial.RationalFunc, bool) {
	if c == nil || c.IsZero() {
		return 0, nil, true
	}
	num, den, ok := thetaFraction(c, theta)
	if !ok {
		return 0, nil, false
	}
	eN, cN, okN := thetaLowTerm(num)
	eD, cD, okD := thetaLowTerm(den)
	if !okN || !okD {
		return 0, nil, false
	}
	if eD <= eN {
		return 0, nil, true
	}
	return eD - eN, cN.Div(cD).Simplify(), true
}

// thetaDegree returns deg num − deg den of c ≠ 0 and its leading coefficient at θ = ∞.
func thetaDegree(c *polynomial.RationalFunc, theta string) (int, *polynomial.RationalFunc, bool) {
	num, den, ok := thetaFraction(c, theta)
	if !ok || polyOverFieldVanishes(num) {
		return 0, nil, false
	}
	lcN, lcD := num.LeadingCoeff(), den.LeadingCoeff()
	if lcN == nil || lcD == nil || lcN.IsZero() || lcD.IsZero() {
		return 0, nil, false
	}
	return num.Degree() - den.Degree(), lcN.Div(lcD).Simplify(), true
}

// thetaValueAtZero returns c(0) for c ∈ k(θ) regular at θ = 0.
func thetaValueAtZero(c *polynomial.RationalFunc, theta string) (*polynomial.RationalFunc, bool) {
	if c == nil || c.IsZero() {
		return polynomial.NewRationalZero(), true
	}
	num, den, ok := thetaFraction(c, theta)
	if !ok {
		return nil, false
	}
	eN, cN, okN := thetaLowTerm(num)
	eD, cD, okD := thetaLowTerm(den)
	if !okN || !okD || eD != 0 {
		return nil, false
	}
	if eN > 0 {
		return polynomial.NewRationalZero(), true
	}
	return cN.Div(cD).Simplify(), true
}

// thetaValueAtInfinity returns the value at θ = ∞ of c·θ^shift, which must have degree ≤ 0.
func thetaValueAtInfinity(c *polynomial.RationalFunc, theta string, shift int) (*polynomial.RationalFunc, bool) {
	if c == nil || c.IsZero() {
		return polynomial.NewRationalZero(), true
	}
	deg, lc, ok := thetaDegree(c, theta)
	if !ok || deg+shift > 0 {
		return nil, false
	}
	if deg+shift < 0 {
		return polynomial.NewRationalZero(), true
	}
	return lc, true
}

// thetaPower returns θ^j for any integer j.
func thetaPower(theta string, j int) *polynomial.RationalFunc {
	t := polynomial.NewRationalFunc(polynomial.NewPolyVar(theta), polynomial.NewPolyConst(big.NewRat(1, 1)))
	out := polynomial.NewRationalOne()
	for i := 0; i < absInt(j); i++ {
		out = out.Mul(t)
	}
	if j < 0 {
		return out.Inv()
	}
	return out
}

// solveOverBase solves γ' + F·γ = b in k. solved carries the verified γ; proved means the
// Chapter 6 driver proved there is no solution; otherwise why is the reason for a decline.
func (p *mixedExpProblem) solveOverBase(F, b *polynomial.RationalFunc) (gamma *polynomial.RationalFunc, solved, proved bool, why string) {
	for _, r := range []*polynomial.RationalFunc{F, b} {
		if !mixedExpElementOf(r, p.baseField) {
			return nil, false, false, "an equation over k has a coefficient outside k"
		}
	}
	if p.algebraicBase != nil {
		if gamma, solved = p.algebraicBase.solve(F, b); !solved {
			return nil, false, false, "the Risch equation over k gave no solution, which proves nothing over algebraic generators"
		}
		return gamma, true, false, ""
	}
	kD := p.baseField.DerivOp
	res, err := polynomial.RischDEGeneral(F, b, kD, p.baseField, p.baseField.GetTopVariable())
	if err != nil || res == nil {
		return nil, false, false, fmt.Sprintf("the Risch equation over %s was not decided: %v", mixedExpFieldName(p.baseField), errOrNilGlobal(err))
	}
	if !res.HasSolution {
		return nil, false, true, ""
	}
	gamma = res.Y
	if gamma == nil {
		gamma = polynomial.NewRationalZero()
	}
	if !mixedExpElementOf(gamma, p.baseField) || !kD.DerivRationalFunc(gamma).Add(F.Mul(gamma)).Sub(b).Simplify().IsZero() {
		return nil, false, false, "the solution of the Risch equation over k failed substitution"
	}
	return gamma.Simplify(), true, false, ""
}

// mixedExpPoleReduction is the outcome of reduceSpecialPoles.
type mixedExpPoleReduction struct {
	V    *AlgebraicFunction // Σ γ·θ^j·w_i
	Rest *AlgebraicFunction // f − V'
	// Proof is set when a step proved that f has no elementary integral.
	Proof *MixedExponentialCaseCertificate
	// Steps counts the terms γ·θ^j·w_i removed.
	Steps int
}

// reduceSpecialPoles removes the poles of f over θ = 0 and, with atInfinity, over θ = ∞. It returns
// nil and a reason on a decline. On success Rest = f − V' is integral over θ = 0 (and over θ = ∞
// with atInfinity), computed exactly in K.
func (p *mixedExpProblem) reduceSpecialPoles(f *AlgebraicFunction, atInfinity bool) (*mixedExpPoleReduction, string) {
	comps, why := p.components(f)
	if comps == nil {
		return nil, why
	}
	normal := p.componentsNormal(comps)
	out := &mixedExpPoleReduction{}
	B := make([]*polynomial.RationalFunc, p.n)
	for i := range comps {
		B[i] = polynomial.NewRationalZero()
		c, ok := p.canonical(comps[i])
		if !ok {
			return nil, "a coefficient has no canonical form over k"
		}
		for {
			m, b, ok := thetaPoleAtZero(c, p.theta)
			if !ok {
				return nil, "a coefficient could not be expanded at θ = 0"
			}
			if m == 0 {
				break
			}
			F := p.lamZero[i].Sub(p.etaPrime.Mul(polynomial.NewRationalConst(big.NewRat(int64(m), 1)))).Simplify()
			next, term, proof, why := p.removeLeadingTerm(i, c, F, b, -m, "θ = 0")
			if proof != nil || why != "" {
				out.Proof = proof
				return p.proofOrDecline(out, why, f, B, i, c)
			}
			if m2, _, ok := thetaPoleAtZero(next, p.theta); !ok || m2 >= m {
				return nil, "the pole order at θ = 0 did not drop"
			}
			c, B[i] = next, B[i].Add(term)
			out.Steps++
		}
		for atInfinity && !c.IsZero() {
			delta, b, ok := thetaDegree(c, p.theta)
			if !ok {
				return nil, "a coefficient could not be expanded at θ = ∞"
			}
			if delta+p.kappa[i] <= 0 {
				break
			}
			if delta < 0 {
				if !normal {
					return nil, "a pole at θ = ∞ needs a term with a pole at θ = 0 and the integrand is not normal"
				}
				if p.proofBlock != "" {
					return nil, "a pole at θ = ∞ looked irremovable, but " + p.proofBlock
				}
				out.Proof = &MixedExponentialCaseCertificate{
					Step: "special pole",
					Reason: fmt.Sprintf("the coefficient of w_%d is regular at θ = 0 and has a pole over θ = ∞ of degree %d < 0 in θ; the algebraic part of a normal integrand is a Laurent polynomial in θ whose part of negative degree is fixed by the poles over θ = 0, here none, so no v matches the pole at ∞",
						i+1, delta),
					Theorem: "Bronstein 1990, Lemma 1.8 (p.123), Lemma 2.7 (p.138) and Prop 2.17 (p.148)",
				}
				return p.proofOrDecline(out, "", f, B, i, c)
			}
			F := p.lamInf[i].Add(p.etaPrime.Mul(polynomial.NewRationalConst(big.NewRat(int64(delta), 1)))).Simplify()
			next, term, proof, why := p.removeLeadingTerm(i, c, F, b, delta, "θ = ∞")
			if proof != nil || why != "" {
				out.Proof = proof
				return p.proofOrDecline(out, why, f, B, i, c)
			}
			if !next.IsZero() {
				if d2, _, ok := thetaDegree(next, p.theta); !ok || d2 >= delta {
					return nil, "the degree at θ = ∞ did not drop"
				}
			}
			c, B[i] = next, B[i].Add(term)
			out.Steps++
		}
	}
	v := p.specialPart(B)
	out.V, out.Rest = v, f
	if out.Steps > 0 {
		dv, err := v.Deriv(p.D)
		if err != nil || dv == nil {
			return nil, "the derivative of the special-place part could not be formed"
		}
		out.Rest = f.Add(dv.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	}
	return out, ""
}

// specialPart returns Σ B_i·w_i.
func (p *mixedExpProblem) specialPart(B []*polynomial.RationalFunc) *AlgebraicFunction {
	v := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), p.ext)
	for i, b := range B {
		if b != nil && !b.IsZero() {
			v = v.Add(p.basis.Elements[i].Scale(b))
		}
	}
	return v
}

// proofOrDecline returns a reduction that carries a proof, or a decline with its reason. A proof is
// about the coefficient c of w_i in f − (Σ B_j·w_j)'. After earlier steps that coefficient was
// updated in k(θ) only, so it is recomputed exactly in K first; a mismatch is a decline.
func (p *mixedExpProblem) proofOrDecline(out *mixedExpPoleReduction, why string, f *AlgebraicFunction,
	B []*polynomial.RationalFunc, i int, c *polynomial.RationalFunc) (*mixedExpPoleReduction, string) {
	if out.Proof == nil {
		return nil, why
	}
	if out.Steps == 0 {
		return out, ""
	}
	dv, err := p.specialPart(B).Deriv(p.D)
	if err != nil || dv == nil {
		return nil, "the derivative of the special-place part could not be formed"
	}
	comps, why := p.components(f.Add(dv.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1)))))
	if comps == nil {
		return nil, why
	}
	if !comps[i].Sub(c).Simplify().IsZero() {
		return nil, "the partially reduced coefficient did not match its exact recomputation"
	}
	return out, ""
}

// removeLeadingTerm solves γ' + F·γ = b over k for the leading term b·θ^j of the coefficient c of
// w_i and returns c − ((γθ^j)' + λ_i·γθ^j) and the term γ·θ^j. A proved failure is a certificate.
func (p *mixedExpProblem) removeLeadingTerm(i int, c, F, b *polynomial.RationalFunc, j int, where string) (
	next, term *polynomial.RationalFunc, proof *MixedExponentialCaseCertificate, why string) {
	gamma, solved, proved, why := p.solveOverBase(F, b)
	if proved {
		if p.proofBlock != "" {
			return nil, nil, nil, "an equation of (S_exp2) looked unsolvable, but " + p.proofBlock
		}
		return nil, nil, &MixedExponentialCaseCertificate{
			Step: "special pole",
			Reason: fmt.Sprintf("the coefficient of w_%d has the term (%v)·θ^(%d) at %s, and γ' + (%v)·γ = %v has no solution in %s",
				i+1, b, j, where, F, b, mixedExpFieldName(p.baseField)),
			Theorem: "Bronstein 1990, Prop 2.18 and (S_exp2), p.151 (Lemma 1.8, p.123; Lemma 2.16, p.148); Bronstein, Symbolic Integration I, Ch.6 (RischDE)",
		}, ""
	}
	if !solved {
		return nil, nil, nil, why
	}
	term = gamma.Mul(thetaPower(p.theta, j)).Simplify()
	next, ok := p.canonical(c.Sub(p.kD.DerivRationalFunc(term)).Sub(p.logDerivs[i].Mul(term)).Simplify())
	if !ok {
		return nil, nil, nil, "a coefficient has no canonical form over k"
	}
	return next, term, nil, ""
}
