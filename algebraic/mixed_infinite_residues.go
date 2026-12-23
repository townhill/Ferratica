package algebraic

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"ferratica/polynomial"
)

// Residues at the infinite places of K = k(θ, y) in the LOGARITHMIC mixed case.
//
// SOURCE. M. Bronstein, "Integration of Elementary Functions", J. Symbolic Computation 9 (1990)
// 117-173 (pdf/Bronstein_Integration_of_Elementary_Functions_JSC_1990.pdf, PDF page N = journal
// page 116+N), read off the rendered pages:
//
//	p.121  (E0): limited integration f = v' + Σ d_i u_i, v in k, d_i constants.
//	p.126  Lemma 1.10: for θ primitive over k and an infinite place of ramification index r, the
//	       Puiseux expansion of g'/g in powers of θ^(-1/r) has θ^(-1)-coefficient
//	       C_r' − (ν_p(g)/r)·θ', with C_r algebraic over k.
//	p.130  the canonical representation: y integral over k[θ], (w_1..w_n) normal at θ = ∞.
//	p.139  (E2): f = v' + Σ d_j v_j'/v_j + Σ c_i u_i'/u_i, the logarithmic case θ = log η.
//	p.140  Definition 2.10: p an infinite k-place of ramification index r over θ = ∞, a the
//	       coefficient of θ^(-1) in the Puiseux expansion of f at p. If a = v' + c·η'/η with v in
//	       k̄ and c' = 0, then τ_p(f) = −r·c; otherwise τ_p(f) is undefined. c is unique because θ
//	       is an elementary monomial over k.
//	pp.140-141  Proposition 2.11: for every solution of (E2), τ_p(f) = Σ c_i ν_p(u_i). At an
//	       infinite place the proof never uses that f is normal: it reads a_r = (b_r + e_r)' −
//	       (η'/η)(1/r) Σ c_i ν_p(u_i) off the expansions. So a PROVED undefined τ_p at an infinite
//	       place means (E2) has no solution, i.e. f has no elementary integral (Liouville).
//	p.141  Proposition 2.12: f normal and (E2) solvable ⟹ Σ_p deg(p)·τ_p(f) = 0 over all places.
//	p.147  the worked example (the test oracle): y² = θ + x, θ = log x, one infinite place with
//	       r = 2, a = −2x + 1 + 1/x, ∫a = −x² + x + log x, so τ_{p∞}(f) = −2.
//
// THE PLACES OVER θ = ∞ OF y^n = A(θ). Write A = c·θ^d·P(1/θ) with c ∈ k*, d = deg_θ A (a
// difference of degrees when A is a fraction) and P(T) ∈ k[[T]], P(0) = 1. Let g = gcd(n, d) and
// r = n/g. The element u = y^r/θ^(d/g) satisfies u^g = c·P(1/θ): it is integral over the local
// ring at θ = ∞, its minimal polynomial over k(θ) is Z^g − c·P(1/θ) (degree g, otherwise y would
// have degree < n over k(θ)), and the reduction Z^g − c is separable. By Kummer's theorem
// (Stichtenoth, GTM 254, Thm 3.3.7, p.86) the places of k(θ, u) over θ = ∞ are in bijection with
// the irreducible factors φ of Z^g − c over k, each unramified with residue field k[Z]/(φ). In K,
// y^r = u·θ^(d/g) with gcd(d/g, r) = 1, so each of them is totally ramified of index r (a
// valuation argument: r·ν(y) = ν(u θ^(d/g)) = −e·d/g forces r | e). Hence: the k-places of K over
// θ = ∞ ↔ irreducible factors φ of Z^g − c over k, with ramification r and deg(p) = deg φ, and
// at p the residue ρ of u is a root of φ.
//
// THE COEFFICIENT a. With T = 1/θ = t^r, y = ζ·c^(1/n)·θ^(d/n)·P(T)^(1/n). For f = Σ_j f_j(θ)·y^j
// the term f_j y^j contributes the exponents −j·d/g + r·N of t; it reaches t^r = θ^(-1) only when
// r | j (gcd(d/g, r) = 1). For j = r·j', (ζ c^(1/n))^(r j') = ρ^(j'), so
//
//	a = Σ_{j'=0}^{g−1} α_j' ρ^(j'),   α_j' = [T^(1 + j'·d/g)] ( f_{r j'}(1/T) · P(T)^(j'/g) ) ∈ k,
//
// computed exactly by series division and the binomial power recurrence
// m·q_m = Σ_{i=1}^{m} ((e+1)·i − m)·p_i·q_{m−i} for Q = P^e. Only the residue ρ enters: a is an
// element of the residue field k(ρ), and conjugate places carry conjugate coefficients.
//
// THE RESIDUE FIELD. When c = q·s^g with q ∈ Q* and s ∈ k (c ∈ Q is the case s = 1), write ρ = s·ω:
// ω is a root of W^g − q, whose irreducible factors over Q stay irreducible over k (k is purely
// transcendental over Q: algebraic constants and algebraic generators decline), so the k-places
// correspond to the certified Q-factors φ(W) and κ_p = k(ω) = k ⊗ Q(ω), with ω a CONSTANT. Then
// a = Σ_i A_i ω^i with A_i ∈ k.
//
// DECIDING DEFINITION 2.10 (equation (E0)). If a = v' + C·θ' (θ' = η'/η) with v ∈ k̄ and C ∈ C̄,
// let M ⊇ k(ω) be a finite normal extension containing v and C, m = [M : k(ω)]; every embedding
// of M over k(ω) commutes with the derivation (its extension to an algebraic extension is unique),
// so applying (1/m)·Tr_{M/k(ω)} gives a = v₀' + C₀·θ' with v₀ ∈ k(ω) and C₀ a constant of k(ω),
// i.e. C₀ ∈ Const(k)(ω) (Const(k) is algebraically closed in k). By uniqueness C₀ = C. Since ω is a
// constant, v₀ = Σ b_i ω^i and C = Σ C_i ω^i split the equation into A_i = b_i' + C_i·θ' with
// b_i ∈ k, C_i ∈ Const(k), one limited-integration problem over k per component
// (polynomial.LimitedIntegrateInCoefficientField, Bronstein, Symbolic Integration I, §7.2,
// p.245: a parametric Risch DE over k). A component PROVED unsolvable proves τ_p undefined; all
// components solved give τ_p = −r·Σ C_i ω^i, a constant of k(ω); for a place of degree 1 it lies
// in Const(k). A zero component needs no call: (0, 0) solves it and C_i is unique.
//
// MOVING RESIDUES. Over Q(x) write c = q s^l with l the gcd of g and
// all orders of c, and set m=g/l. In the basis ρ^j ω^i for ρ^m=sω
// (ω^l=q), the blocks j>0 have no constant term in Definition 2.10.
// solvePlace solves their twisted rational differential equations.
//
// GROUPED PLACES. When c is not found to be q·s^g but every α_j' with j' ≥ 1 vanishes, a = α_0 ∈ k
// at EVERY place over θ = ∞, so all of them share one τ, decided over k as above. The split of the
// places into k-places is then not computed: the result is one entry flagged Grouped whose Degree
// is the total g, which is all Prop 2.12 needs (Σ deg(p)·τ = g·τ over those places).
//
// CLAUDE.md §7 (partial implementation, documented). What is incomplete, and what the correct
// version does:
//   - Only radical minimal polynomials L·y^n + F_0 (L, F_0 ∈ k(θ)). A general F needs the Newton
//     polygon of F at θ = ∞ over k and Puiseux expansions with coefficients in algebraic
//     extensions of k; it declines with the reason.
//   - Algebraic constants in the constant field, algebraic generators in k, and constants q that
//     are not rational numbers (a symbolic parameter in c) decline: the Q-factorization of
//     W^g − q would no longer describe the k-places.
//   - Undecided limited integration (the Chapter 7 solver records an undecided step) declines.
//
// WHICH k. The limited-integration solver works over the coefficient field it builds below θ (the
// tower below θ when a field is given, otherwise the D-closure of the variables of its input).
// Any differential subfield k below θ that contains Dθ and the coefficients of f is a valid base:
// θ stays a monomial over it, and by Liouville's theorem a solution of (E2) over k(θ, y) is what an
// elementary integral of f in ANY elementary extension yields. So a proof over a small k is a proof
// outright, and c is the same over every k where τ_p is defined (uniqueness above).
//
// Nothing here is a negative verdict except a PROVED undefined τ_p (Prop 2.11) and, through
// CheckMixedResidueSum, a nonzero certified residue sum (Prop 2.12). A decline decides nothing.

// mixedOmegaVar names the variable of W^g − q handed to the factorizer.
const mixedOmegaVar = "mixedInfOmega"

// InfiniteResidueStatus is the outcome of Definition 2.10 at one place.
type InfiniteResidueStatus int

const (
	// InfiniteResidueDeclined: nothing is decided at this place; Reason says why.
	InfiniteResidueDeclined InfiniteResidueStatus = iota
	// InfiniteResidueDefined: τ_p(f) is computed exactly (Tau).
	InfiniteResidueDefined
	// InfiniteResidueUndefined: PROVED undefined, so f has no elementary integral (Prop 2.11).
	InfiniteResidueUndefined
)

func (s InfiniteResidueStatus) String() string {
	switch s {
	case InfiniteResidueDefined:
		return "defined"
	case InfiniteResidueUndefined:
		return "proved undefined"
	default:
		return "declined"
	}
}

// MixedInfinitePlace is one k-place of K over θ = ∞ (or, when Grouped, all of them at once).
type MixedInfinitePlace struct {
	// Ramification is r, the ramification index over θ = ∞.
	Ramification int
	// Degree is deg(p) = [κ_p : k]; for a Grouped entry, the total degree g of the places it covers.
	Degree int
	// Grouped marks an entry standing for EVERY place over θ = ∞, whose split into k-places was not
	// computed. τ is common to all of them.
	Grouped bool
	// RhoScale is s ∈ k with ρ^RhoPower = s·ω, ρ the residue of y^r/θ^(d/g) at p (nil when Grouped).
	RhoScale *polynomial.RationalFunc
	RhoPower int // degree of ρ over k(ω), zero when grouped
	// OmegaMinPoly is the monic minimal polynomial of ω over Q, coefficients from degree 0 up
	// (nil when Grouped). ω = 1 (W − 1) for g = 1.
	OmegaMinPoly []*big.Rat
	// PuiseuxA is the θ^(-1)-coefficient a of the Puiseux expansion of f at p, a = Σ_{j,i} A[j·deg(φ)+i]·ρ^j·ω^i
	// with A[i] ∈ k (one entry when Grouped).
	PuiseuxA []*polynomial.RationalFunc
	// Status is the outcome of Definition 2.10.
	Status InfiniteResidueStatus
	// Tau is τ_p(f) = Σ_i Tau[i]·ω^i with Tau[i] constants of k; set iff Status is Defined.
	Tau []*polynomial.RationalFunc
	// Reason explains a decline or carries the proof of an undefined τ_p.
	Reason string
}

// TauInConstants returns τ_p(f) when it is a constant of k (every ω^i-component with i ≥ 1 is 0).
func (p MixedInfinitePlace) TauInConstants() (*polynomial.RationalFunc, bool) {
	if p.Status != InfiniteResidueDefined || len(p.Tau) == 0 {
		return nil, false
	}
	for _, c := range p.Tau[1:] {
		if c != nil && !c.IsZero() {
			return nil, false
		}
	}
	return p.Tau[0], true
}

// ResidueSumContribution returns the contribution of this entry to the sum of Prop 2.12, i.e. the
// sum of τ over the places of k̄K it stands for: RhoPower·Tr_{Q(ω)/Q}(τ_p) (conjugate
// places carry conjugate τ), which is deg(p)·τ_p when τ_p ∈ Const(k); Degree·τ for a Grouped entry.
func (p MixedInfinitePlace) ResidueSumContribution() (*polynomial.RationalFunc, bool) {
	if p.Status != InfiniteResidueDefined || len(p.Tau) == 0 {
		return nil, false
	}
	if p.Grouped {
		return p.Tau[0].Mul(polynomial.NewRationalConst(big.NewRat(int64(p.Degree), 1))).Simplify(), true
	}
	traces, ok := omegaPowerTraces(p.OmegaMinPoly)
	if !ok || len(traces) < len(p.Tau) {
		return nil, false
	}
	sum := polynomial.NewRationalZero()
	for i, c := range p.Tau {
		if c == nil || c.IsZero() || traces[i].Sign() == 0 {
			continue
		}
		sum = sum.Add(c.Mul(polynomial.NewRationalConst(traces[i])))
	}
	if p.RhoPower > 1 {
		sum = sum.Mul(mxRatConst(int64(p.RhoPower)))
	}
	return sum.Simplify(), true
}

// MixedInfiniteResidueResult is the outcome of MixedInfiniteResidues.
type MixedInfiniteResidueResult struct {
	// N, ThetaDegree, G and Ramification are n, d, g = gcd(n, d) and r = n/g for y^n = A(θ).
	N, ThetaDegree, G, Ramification int
	// Places lists the k-places over θ = ∞ (or one Grouped entry).
	Places []MixedInfinitePlace
	// Reason is non-empty when the whole computation declined (Places is then empty).
	Reason string
}

// ProvesNonElementary reports a place whose τ_p(f) is PROVED undefined, with its proof: by
// Proposition 2.11 f then has no elementary integral over k(θ, y).
func (r *MixedInfiniteResidueResult) ProvesNonElementary() (bool, string) {
	if r == nil {
		return false, ""
	}
	for _, p := range r.Places {
		if p.Status == InfiniteResidueUndefined {
			return true, p.Reason
		}
	}
	return false, ""
}

// MixedInfiniteResidues computes τ_p(f) (Bronstein 1990, Def 2.10) at every k-place p of
// K = k(θ, y) over θ = ∞, where θ = basis.Extension.BaseVar is a logarithm over k (D(θ) = η'/η ∈ k)
// and y = basis.Extension.ExtVar is a radical y^n = A(θ). f is the integrand in the y-power
// representation (the Hermite remainder of the algebraic core). With field nil the caller asserts
// that θ is a logarithmic monomial over the lower field k and that k is purely transcendental over
// Q (no algebraic constants or algebraic generators: those are checked only when a field is
// given); with a field, θ must be an ExtensionLog of it. The result never decides anything by
// default: see the file comment.
func MixedInfiniteResidues(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField) *MixedInfiniteResidueResult {
	prob, why := newMixedInfiniteProblem(f, basis, D, field)
	if prob == nil {
		return &MixedInfiniteResidueResult{Reason: why}
	}
	res := &MixedInfiniteResidueResult{N: prob.n, ThetaDegree: prob.d, G: prob.g, Ramification: prob.r}
	alpha, why := prob.alphaCoefficients()
	if why != "" {
		res.Reason = why
		return res
	}
	groups, why := prob.placeGroups(alpha)
	if why != "" {
		res.Reason = why
		return res
	}
	for _, grp := range groups {
		place := MixedInfinitePlace{Ramification: prob.r, Grouped: grp.grouped, RhoScale: grp.s, RhoPower: grp.power, OmegaMinPoly: grp.phi}
		if grp.grouped {
			place.Degree = prob.g
		} else {
			place.Degree = grp.power * (len(grp.phi) - 1)
		}
		place.PuiseuxA = prob.groupCoefficient(alpha, grp)
		place.Status, place.Tau, place.Reason = prob.solvePlace(place.PuiseuxA, grp)
		res.Places = append(res.Places, place)
	}
	return res
}

// mixedInfiniteProblem carries the data read off the inputs.
type mixedInfiniteProblem struct {
	D          *polynomial.DiffOperator
	field      *polynomial.DifferentialField
	theta      string
	dTheta     *polynomial.RationalFunc   // θ' = η'/η ∈ k
	n, d, g, r int                        // y^n = A, d = deg_θ A, g = gcd(n, d), r = n/g
	c          *polynomial.RationalFunc   // A = c·θ^d·P(1/θ)
	pNum, pDen []*polynomial.RationalFunc // P(T) = pNum(T)/pDen(T), pNum[0] = pDen[0] = 1
	fCoef      []*polynomial.RationalFunc // f = Σ_j fCoef[j]·y^j, j < n
}

// newMixedInfiniteProblem checks the preconditions. A nil problem is a decline with the reason.
func newMixedInfiniteProblem(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (*mixedInfiniteProblem, string) {
	if f == nil || f.Rep == nil || basis == nil || basis.Extension == nil || basis.Extension.MinimalPoly == nil ||
		D == nil || D.VarDeriv == nil {
		return nil, "missing input"
	}
	ext := basis.Extension
	theta, y := ext.BaseVar, ext.ExtVar
	if theta == "" || y == "" {
		return nil, "missing input"
	}
	if f.Extension != nil && f.Extension.ExtVar != y {
		return nil, "the integrand is not an element of the basis' extension"
	}
	if f.Rep.Var != "" && f.Rep.Var != y {
		return nil, fmt.Sprintf("the integrand is not a polynomial in %s", y)
	}
	dTheta, ok := D.VarDeriv[theta]
	if !ok || dTheta == nil || dTheta.IsZero() {
		return nil, fmt.Sprintf("%s has no derivative: it is not a monomial", theta)
	}
	dTheta = dTheta.Simplify()
	if rationalFuncHasVar(dTheta, theta) || rationalFuncHasVar(dTheta, y) {
		return nil, fmt.Sprintf("D(%s) = %s is not in k: %s is not primitive over k, and Definition 2.10 is the logarithmic case", theta, dTheta, theta)
	}
	if field != nil {
		if field.HasAlgebraicConstants() {
			return nil, "the constant field carries algebraic constants: the Q-factorization of W^g − q would not give the k-places (CLAUDE.md §7)"
		}
		fe := field.GetExtension(theta)
		if fe == nil {
			return nil, fmt.Sprintf("%s is not a generator of the field tower", theta)
		}
		if fe.Type != polynomial.ExtensionLog {
			return nil, fmt.Sprintf("%s is not a logarithm in the field tower: Definition 2.10 is the logarithmic case", theta)
		}
	}

	F := ext.MinimalPoly
	n := F.Degree()
	if F.Var != y || n < 2 {
		return nil, fmt.Sprintf("the minimal polynomial is not a polynomial of degree >= 2 in %s", y)
	}
	fc := coeffsFromPoly(F, n+1)
	for i := 1; i < n; i++ {
		if fc[i] != nil && !fc[i].IsZero() {
			return nil, "the minimal polynomial is not a radical y^n − A(θ): the places at infinity of a general curve need its Newton polygon over k, which is not implemented (CLAUDE.md §7)"
		}
	}
	if fc[0] == nil || fc[0].IsZero() {
		return nil, "the minimal polynomial y^n has the root 0: not a field"
	}
	A := fc[0].Neg().Div(fc[n]).Simplify()
	if rationalFuncHasVar(A, y) {
		return nil, "the radicand involves the extension variable"
	}
	if f.Rep.Degree() >= n {
		return nil, "the integrand is not reduced modulo the minimal polynomial"
	}
	fCoef := coeffsFromPoly(f.Rep, n)
	for _, c := range fCoef {
		if rationalFuncHasVar(c, y) {
			return nil, "an integrand coefficient involves the extension variable"
		}
	}
	if why := mixedInfiniteLowerFieldCheck(append([]*polynomial.RationalFunc{dTheta, A}, fCoef...), theta, y, D, field); why != "" {
		return nil, why
	}

	aNum, aDen, why := thetaCoefficients(A, theta)
	if why != "" {
		return nil, why
	}
	if len(aNum) == 0 || len(aDen) == 0 {
		return nil, "the radicand is zero"
	}
	d := (len(aNum) - 1) - (len(aDen) - 1)
	lcN, lcD := aNum[len(aNum)-1], aDen[len(aDen)-1]
	c := lcN.Div(lcD).Simplify()
	g := gcdInt(n, absInt(d))
	r := n / g
	pNum := make([]*polynomial.RationalFunc, len(aNum))
	for i := range aNum {
		pNum[i] = aNum[len(aNum)-1-i].Div(lcN).Simplify()
	}
	pDen := make([]*polynomial.RationalFunc, len(aDen))
	for i := range aDen {
		pDen[i] = aDen[len(aDen)-1-i].Div(lcD).Simplify()
	}
	return &mixedInfiniteProblem{
		D: D, field: field, theta: theta, dTheta: dTheta,
		n: n, d: d, g: g, r: r, c: c, pNum: pNum, pDen: pDen, fCoef: fCoef,
	}, ""
}

// mixedInfiniteLowerFieldCheck verifies that every variable of the inputs other than θ and y lies
// in a differential subfield k below θ that is purely transcendental over Q.
func mixedInfiniteLowerFieldCheck(inputs []*polynomial.RationalFunc, theta, y string, D *polynomial.DiffOperator, field *polynomial.DifferentialField) string {
	kVars, closed := splitFibreLowerFieldVars(inputs, theta, y, D)
	if !closed {
		return fmt.Sprintf("the derivation of the lower field involves %s or %s: k is not a differential subfield", theta, y)
	}
	if field == nil {
		return ""
	}
	thetaLevel := field.GetLevel(theta)
	for _, v := range kVars {
		if baseVarIsAlgebraicGenerator(field, v) {
			return fmt.Sprintf("the lower field contains the algebraic generator %s: Q is no longer algebraically closed in k (CLAUDE.md §7)", v)
		}
		if lv := field.GetLevel(v); lv >= thetaLevel {
			return fmt.Sprintf("%s lies at or above %s in the field tower", v, theta)
		}
	}
	return ""
}

// thetaCoefficients returns the θ-coefficients (degree 0 upwards, trimmed) of the numerator and
// the denominator of r, all in k.
func thetaCoefficients(r *polynomial.RationalFunc, theta string) ([]*polynomial.RationalFunc, []*polynomial.RationalFunc, string) {
	r = r.Simplify()
	num, err := polynomial.PolyMVToPolyOverFieldByVar(r.Num, theta)
	if err != nil {
		return nil, nil, fmt.Sprintf("numerator not readable as a polynomial in %s: %v", theta, err)
	}
	den, err := polynomial.PolyMVToPolyOverFieldByVar(r.Den, theta)
	if err != nil {
		return nil, nil, fmt.Sprintf("denominator not readable as a polynomial in %s: %v", theta, err)
	}
	nc := trimRationalCoeffs(coeffsFromPoly(num, num.Degree()+1))
	dc := trimRationalCoeffs(coeffsFromPoly(den, den.Degree()+1))
	for _, cs := range [][]*polynomial.RationalFunc{nc, dc} {
		for _, c := range cs {
			if rationalFuncHasVar(c, theta) {
				return nil, nil, fmt.Sprintf("a coefficient still involves %s", theta)
			}
		}
	}
	if len(dc) == 0 {
		return nil, nil, "zero denominator"
	}
	return nc, dc, ""
}

// alphaCoefficients returns α_0..α_{g−1} ∈ k: a = Σ α_j' ρ^(j') at every place over θ = ∞.
func (p *mixedInfiniteProblem) alphaCoefficients() ([]*polynomial.RationalFunc, string) {
	alpha := make([]*polynomial.RationalFunc, p.g)
	dg := p.d / p.g
	for jp := 0; jp < p.g; jp++ {
		alpha[jp] = polynomial.NewRationalZero()
		fj := p.fCoef[p.r*jp]
		if fj == nil || fj.IsZero() {
			continue
		}
		num, den, why := thetaCoefficients(fj, p.theta)
		if why != "" {
			return nil, why
		}
		if len(num) == 0 {
			continue
		}
		// f_j(1/T) = T^v0 · Ñ(T)/D̃(T), Ñ and D̃ the reversed coefficient lists, D̃(0) = lc ≠ 0.
		v0 := (len(den) - 1) - (len(num) - 1)
		target := 1 + jp*dg
		m := target - v0
		if m < 0 {
			continue
		}
		fSer := seriesQuotient(reverseRationalCoeffs(num), reverseRationalCoeffs(den), m)
		var pw []*polynomial.RationalFunc
		if jp == 0 {
			pw = seriesOne(m)
		} else {
			pw = seriesRationalPower(seriesQuotient(p.pNum, p.pDen, m), big.NewRat(int64(jp), int64(p.g)), m)
		}
		sum := polynomial.NewRationalZero()
		for i := 0; i <= m; i++ {
			if fSer[i].IsZero() || pw[m-i].IsZero() {
				continue
			}
			sum = sum.Add(fSer[i].Mul(pw[m-i]))
		}
		alpha[jp] = sum.Simplify()
	}
	return alpha, ""
}

// mixedPlaceGroup describes one k-place (or the Grouped union) over θ = ∞.
type mixedPlaceGroup struct {
	s       *polynomial.RationalFunc // ρ^power = s·ω
	power   int
	x       string     // Q(x) base for nonconstant ρ^power/ω
	phi     []*big.Rat // monic minimal polynomial of ω over Q, degree 0 upwards
	grouped bool
}

// placeGroups returns the k-places over θ = ∞ (see the file comment), or a Grouped entry, or a
// decline.
func (p *mixedInfiniteProblem) placeGroups(alpha []*polynomial.RationalFunc) ([]mixedPlaceGroup, string) {
	one := big.NewRat(1, 1)
	if p.g == 1 {
		// ρ = c ∈ k: one place, totally ramified, residue field k.
		return []mixedPlaceGroup{{s: p.c, power: 1, phi: []*big.Rat{big.NewRat(-1, 1), one}}}, ""
	}
	l, x := p.g, ""
	q, s, ok := constantTimesPower(p.c, p.g)
	if !ok {
		common := true
		for _, a := range alpha[1:] {
			common = common && a.IsZero()
		}
		if common {
			return []mixedPlaceGroup{{grouped: true}}, ""
		}
		vars, closed := splitFibreLowerFieldVars(append([]*polynomial.RationalFunc{p.c, p.dTheta}, alpha...), p.theta, "", p.D)
		if !closed || len(vars) != 1 || p.D.VarDeriv[vars[0]] == nil || !p.D.VarDeriv[vars[0]].IsOne() {
			return nil, "a moving residue field requires a Q(x) base"
		}
		x = vars[0]
		var c *polynomial.RationalFunc
		l, s, c, ok = mrSpecialPower(p.c, x, p.g)
		if !ok {
			return nil, "the leading coefficient could not be decomposed"
		}
		q, ok = mxRFRat(c)
		if !ok {
			return nil, "non-rational leading constant"
		}
	}
	w := polynomial.NewPolyOverFieldMonomial(mixedOmegaVar, polynomial.NewRationalOne(), l).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(q)))
	factors, cert, err := factorUnivariateQCertifiedFn(w)
	if err != nil {
		return nil, fmt.Sprintf("factorization of W^%d − %s over Q failed: %v", l, q.RatString(), err)
	}
	if !cert {
		return nil, fmt.Sprintf("W^%d − %s: %s", l, q.RatString(), factorizationNotCertifiedReason)
	}
	var groups []mixedPlaceGroup
	total := 0
	for _, fac := range factors {
		if fac == nil || fac.Degree() < 1 {
			continue
		}
		phi, ok := monicRationalCoefficients(fac)
		if !ok {
			return nil, fmt.Sprintf("a factor of W^%d − %s has non-rational coefficients", l, q.RatString())
		}
		groups = append(groups, mixedPlaceGroup{s: s, phi: phi, power: p.g / l, x: x})
		total += len(phi) - 1
	}
	if total != l {
		return nil, fmt.Sprintf("the factors of W^%d − %s have total degree %d", l, q.RatString(), total)
	}
	sort.SliceStable(groups, func(i, j int) bool { return phiKey(groups[i].phi) < phiKey(groups[j].phi) })
	return groups, ""
}

// Write c = q s^l, m = g/l, ρ^m = s ω, φ(ω) = 0. The orders of
// s and m have gcd one, so 1,...,ρ^(m-1) remain independent over
// the algebraic closure of the constants adjoined to Q(x).
func (p *mixedInfiniteProblem) groupCoefficient(alpha []*polynomial.RationalFunc, grp mixedPlaceGroup) []*polynomial.RationalFunc {
	if grp.grouped {
		return []*polynomial.RationalFunc{alpha[0]}
	}
	d, m := len(grp.phi)-1, grp.power
	out := make([]*polynomial.RationalFunc, d*m)
	for i := range out {
		out[i] = polynomial.NewRationalZero()
	}
	pows := omegaPowers(grp.phi, p.g/m-1)
	for j, a := range alpha {
		if a.IsZero() {
			continue
		}
		coef := a.Mul(powRationalFunc(grp.s, j/m))
		for i, w := range pows[j/m] {
			if w.Sign() != 0 {
				k := (j%m)*d + i
				out[k] = out[k].Add(coef.Mul(polynomial.NewRationalConst(w))).Simplify()
			}
		}
	}
	return out
}

// In Definition 2.10, normalized trace puts v and the constant in
// k(ρ). The constant belongs to Q(ω), since the remaining extension
// is geometrically integral. Thus only the ρ^0 block contains C Dθ.
// For j>0 solve b' + j c'/(g c) b = A_ji, including the derivative
// of the basis element. A rational obstruction in any block suffices.
func (p *mixedInfiniteProblem) solvePlace(A []*polynomial.RationalFunc, grp mixedPlaceGroup) (InfiniteResidueStatus, []*polynomial.RationalFunc, string) {
	if grp.power < 2 {
		return p.solveDefinition210(A)
	}
	cv := &mrCurve{x: grp.x, baseField: polynomial.NewDifferentialField(grp.x)}
	twist := cv.baseField.DerivOp.DerivRationalFunc(p.c).Div(p.c).Div(mxRatConst(int64(p.g)))
	d := len(grp.phi) - 1
	for i := d; i < len(A); i++ {
		if A[i].IsZero() {
			continue
		}
		a := twist.Mul(mxRatConst(int64(i / d))).Simplify()
		basis, ok := cv.rationalSystem([]mxPoly{{a}}, []mxPoly{{A[i]}})
		if !ok {
			return InfiniteResidueDeclined, nil, "could not solve a moving residue component"
		}
		found := false
		for _, b := range basis {
			found = found || b.c[0].Sign() != 0
		}
		if !found {
			return InfiniteResidueUndefined, nil, fmt.Sprintf("the ρ^%d ω^%d component requires b' + (%v)b = %v over Q(%s), which has no rational solution. Hence τ is undefined by Definition 2.10", i/d, i%d, a, A[i], grp.x)
		}
	}
	return p.solveDefinition210(A[:d])
}

// solveDefinition210 decides a = v' + C·θ' componentwise (see the file comment) and returns the
// status, τ_p = −r·Σ C_i ω^i, and the reason.
func (p *mixedInfiniteProblem) solveDefinition210(A []*polynomial.RationalFunc) (InfiniteResidueStatus, []*polynomial.RationalFunc, string) {
	tau := make([]*polynomial.RationalFunc, len(A))
	minusR := polynomial.NewRationalConst(big.NewRat(int64(-p.r), 1))
	var undecided []string
	for i, ai := range A {
		if ai == nil || ai.IsZero() {
			tau[i] = polynomial.NewRationalZero()
			continue
		}
		li := polynomial.LimitedIntegrateInCoefficientField(ai, p.dTheta, p.D, p.field, p.theta)
		switch {
		case li.ProvedNoSolution:
			return InfiniteResidueUndefined, nil, fmt.Sprintf(
				"the ω^%d-component %s of the θ^(-1)-coefficient a has no solution b' + c·(%s) with b in k and c constant (limited integration over k decided, equation (E0)); by the trace argument none exists with b algebraic over k, so τ_p(f) is undefined (Definition 2.10) and f has no elementary integral (Proposition 2.11)",
				i, ai, p.dTheta)
		case li.Solved:
			tau[i] = minusR.Mul(li.C).Simplify()
		default:
			undecided = append(undecided, fmt.Sprintf("component %d (%s): %s", i, ai, li.Reason))
		}
	}
	if len(undecided) > 0 {
		return InfiniteResidueDeclined, nil, "limited integration undecided: " + strings.Join(undecided, "; ")
	}
	return InfiniteResidueDefined, tau, ""
}

// constantTimesPower writes c = q·s^g with q ∈ Q* and s ∈ k when the exact perfect-power test finds
// it (q is the rational leading coefficient, so c/q is a g-th power iff c ∈ Q*·k^g). ok = false
// decides nothing.
func constantTimesPower(c *polynomial.RationalFunc, g int) (*big.Rat, *polynomial.RationalFunc, bool) {
	if c == nil || c.IsZero() {
		return nil, nil, false
	}
	c = c.Simplify()
	if c.IsConstant() {
		q, ok := rationalFuncRatValue(c)
		return q, polynomial.NewRationalOne(), ok
	}
	qN, okN := polyMVLeadingRational(c.Num)
	qD, okD := polyMVLeadingRational(c.Den)
	if !okN || !okD || qD.Sign() == 0 {
		return nil, nil, false
	}
	q := new(big.Rat).Quo(qN, qD)
	target := c.Div(polynomial.NewRationalConst(q)).Simplify()
	vars := map[string]bool{}
	polyMVVariablesInto(target.Num, vars)
	polyMVVariablesInto(target.Den, vars)
	names := make([]string, 0, len(vars))
	for v := range vars {
		names = append(names, v)
	}
	sort.Strings(names)
	for _, v := range names {
		root, ok, err := polynomial.PerfectNthRootInField(target, g, v)
		if err != nil || !ok || root == nil {
			continue
		}
		pow := polynomial.NewRationalOne()
		for i := 0; i < g; i++ {
			pow = pow.Mul(root)
		}
		if pow.Sub(target).Simplify().IsZero() {
			return q, root.Simplify(), true
		}
	}
	return nil, nil, false
}

// polyMVLeadingRational returns the rational leading coefficient of p in its recursive order.
func polyMVLeadingRational(p *polynomial.PolyMV) (*big.Rat, bool) {
	for p != nil && !p.IsZero() {
		if p.IsConstant() {
			return p.Const, p.Const != nil
		}
		p = p.LeadingCoeff()
	}
	return nil, false
}

// rationalFuncRatValue returns the value of a constant rational function.
func rationalFuncRatValue(r *polynomial.RationalFunc) (*big.Rat, bool) {
	if r == nil || r.IsZero() {
		return new(big.Rat), true
	}
	if !r.IsConstant() || r.Num.Const == nil || r.Den.Const == nil || r.Den.Const.Sign() == 0 {
		return nil, false
	}
	return new(big.Rat).Quo(r.Num.Const, r.Den.Const), true
}

// monicRationalCoefficients returns the monic coefficient list (degree 0 upwards) of a polynomial
// with rational coefficients.
func monicRationalCoefficients(f *polynomial.PolyOverField) ([]*big.Rat, bool) {
	deg := f.Degree()
	cs := coeffsFromPoly(f, deg+1)
	out := make([]*big.Rat, deg+1)
	for i, c := range cs {
		v, ok := rationalFuncRatValue(c)
		if !ok {
			return nil, false
		}
		out[i] = v
	}
	lc := out[deg]
	if lc.Sign() == 0 {
		return nil, false
	}
	for i := range out {
		out[i] = new(big.Rat).Quo(out[i], lc)
	}
	return out, true
}

// omegaPowers returns the coordinates of ω^0..ω^maxExp in the basis 1, ω, …, ω^(m−1) of Q(ω),
// φ = W^m + φ_{m−1} W^(m−1) + … + φ_0 monic (degree 0 upwards).
func omegaPowers(phi []*big.Rat, maxExp int) [][]*big.Rat {
	m := len(phi) - 1
	cur := make([]*big.Rat, m)
	for i := range cur {
		cur[i] = new(big.Rat)
	}
	cur[0].SetInt64(1)
	out := make([][]*big.Rat, 0, maxExp+1)
	for e := 0; e <= maxExp; e++ {
		out = append(out, cur)
		next := make([]*big.Rat, m)
		next[0] = new(big.Rat)
		for i := 1; i < m; i++ {
			next[i] = new(big.Rat).Set(cur[i-1])
		}
		top := cur[m-1]
		if top.Sign() != 0 {
			for i := 0; i < m; i++ {
				next[i].Sub(next[i], new(big.Rat).Mul(top, phi[i]))
			}
		}
		cur = next
	}
	return out
}

// omegaPowerTraces returns Tr_{Q(ω)/Q}(ω^i) for i < m: the trace of multiplication by ω^i,
// Σ_k [ω^k](ω^(i+k)).
func omegaPowerTraces(phi []*big.Rat) ([]*big.Rat, bool) {
	m := len(phi) - 1
	if m < 1 {
		return nil, false
	}
	pows := omegaPowers(phi, 2*m-2)
	out := make([]*big.Rat, m)
	for i := 0; i < m; i++ {
		tr := new(big.Rat)
		for k := 0; k < m; k++ {
			tr.Add(tr, pows[i+k][k])
		}
		out[i] = tr
	}
	return out, true
}

// phiKey orders the place groups deterministically by their minimal polynomials.
func phiKey(phi []*big.Rat) string {
	parts := make([]string, len(phi))
	for i := len(phi) - 1; i >= 0; i-- {
		parts[len(phi)-1-i] = phi[i].RatString()
	}
	return fmt.Sprintf("%03d:%s", len(phi), strings.Join(parts, ","))
}

// seriesQuotient returns the first m+1 coefficients of a(T)/b(T), b[0] ≠ 0.
func seriesQuotient(a, b []*polynomial.RationalFunc, m int) []*polynomial.RationalFunc {
	q := make([]*polynomial.RationalFunc, m+1)
	inv := polynomial.NewRationalOne().Div(b[0])
	for i := 0; i <= m; i++ {
		acc := polynomial.NewRationalZero()
		if i < len(a) && a[i] != nil {
			acc = a[i]
		}
		for j := 1; j <= i && j < len(b); j++ {
			if b[j] == nil || b[j].IsZero() || q[i-j].IsZero() {
				continue
			}
			acc = acc.Sub(b[j].Mul(q[i-j]))
		}
		q[i] = acc.Mul(inv).Simplify()
	}
	return q
}

// seriesRationalPower returns the first m+1 coefficients of P(T)^e for P(0) = 1 and e ∈ Q, by
// m·q_m = Σ_{i=1}^{m} ((e+1)·i − m)·p_i·q_{m−i} (from P·Q' = e·P'·Q).
func seriesRationalPower(p []*polynomial.RationalFunc, e *big.Rat, m int) []*polynomial.RationalFunc {
	q := make([]*polynomial.RationalFunc, m+1)
	q[0] = polynomial.NewRationalOne()
	ePlus1 := new(big.Rat).Add(e, big.NewRat(1, 1))
	for k := 1; k <= m; k++ {
		acc := polynomial.NewRationalZero()
		for i := 1; i <= k && i < len(p); i++ {
			if p[i] == nil || p[i].IsZero() || q[k-i].IsZero() {
				continue
			}
			w := new(big.Rat).Mul(ePlus1, big.NewRat(int64(i), 1))
			w.Sub(w, big.NewRat(int64(k), 1))
			if w.Sign() == 0 {
				continue
			}
			acc = acc.Add(polynomial.NewRationalConst(w).Mul(p[i]).Mul(q[k-i]))
		}
		q[k] = acc.Mul(polynomial.NewRationalConst(big.NewRat(1, int64(k)))).Simplify()
	}
	return q
}

func seriesOne(m int) []*polynomial.RationalFunc {
	out := make([]*polynomial.RationalFunc, m+1)
	out[0] = polynomial.NewRationalOne()
	for i := 1; i <= m; i++ {
		out[i] = polynomial.NewRationalZero()
	}
	return out
}

func reverseRationalCoeffs(c []*polynomial.RationalFunc) []*polynomial.RationalFunc {
	out := make([]*polynomial.RationalFunc, len(c))
	for i := range c {
		out[i] = c[len(c)-1-i]
	}
	return out
}

func absInt(a int) int {
	if a < 0 {
		return -a
	}
	return a
}

// MixedFiniteResidue is τ_p(f) at a finite k-place p of degree Degree (Definition 2.3, p.135), a
// constant of k. When τ_p is an algebraic constant (it lies in the residue field of p, not in
// Const(k)), pass the sum of its conjugates, Tr(τ_p), with Degree 1.
type MixedFiniteResidue struct {
	Tau    *polynomial.RationalFunc
	Degree int
}

// MixedResidueSumCheck is the outcome of CheckMixedResidueSum.
type MixedResidueSumCheck struct {
	// Sum is Σ deg(p)·τ_p(f) over the places supplied (traces for infinite places of degree > 1).
	Sum *polynomial.RationalFunc
	// Decided: every input was certified, so Zero is a statement about all places.
	Decided bool
	// Zero: Sum is exactly zero.
	Zero bool
	// ProvesNonElementary: Decided and Sum ≠ 0 (Proposition 2.12), or a τ_p at infinity was proved
	// undefined (Proposition 2.11).
	ProvesNonElementary bool
	// Reason explains an undecided check or carries the proof.
	Reason string
}

// CheckMixedResidueSum applies Proposition 2.12: for f NORMAL (the caller passes the Hermite
// remainder), if (E2) has a solution then Σ_p deg(p)·τ_p(f) = 0 over all k-places. finite must list
// every finite k-place with τ_p(f) ≠ 0 (places with τ = 0 may be omitted); finiteCertified states
// that the list is complete and each τ exact. A nonzero sum proves non-elementarity only when
// finiteCertified holds and every infinite place is Defined.
func CheckMixedResidueSum(finite []MixedFiniteResidue, finiteCertified bool, infinite *MixedInfiniteResidueResult) MixedResidueSumCheck {
	if infinite == nil {
		return MixedResidueSumCheck{Reason: "no infinite-place residues"}
	}
	if proved, why := infinite.ProvesNonElementary(); proved {
		return MixedResidueSumCheck{Decided: true, ProvesNonElementary: true,
			Reason: "τ_p(f) is undefined at an infinite place (Proposition 2.11): " + why}
	}
	if infinite.Reason != "" {
		return MixedResidueSumCheck{Reason: "the infinite places declined: " + infinite.Reason}
	}
	sum := polynomial.NewRationalZero()
	for i, fr := range finite {
		if fr.Tau == nil || fr.Degree < 1 {
			return MixedResidueSumCheck{Reason: fmt.Sprintf("finite residue %d is malformed", i)}
		}
		sum = sum.Add(fr.Tau.Mul(polynomial.NewRationalConst(big.NewRat(int64(fr.Degree), 1))))
	}
	var declined []string
	for i, p := range infinite.Places {
		contrib, ok := p.ResidueSumContribution()
		if !ok {
			declined = append(declined, fmt.Sprintf("infinite place %d: %s", i, p.Reason))
			continue
		}
		sum = sum.Add(contrib)
	}
	sum = sum.Simplify()
	out := MixedResidueSumCheck{Sum: sum, Zero: sum.IsZero()}
	switch {
	case len(declined) > 0:
		out.Reason = "infinite places without τ: " + strings.Join(declined, "; ")
	case !finiteCertified:
		out.Reason = "the finite residues are not certified complete"
	default:
		out.Decided = true
		if !out.Zero {
			out.ProvesNonElementary = true
			out.Reason = fmt.Sprintf("Σ deg(p)·τ_p(f) = %s ≠ 0, so (E2) has no solution (Proposition 2.12)", sum)
		}
	}
	return out
}
