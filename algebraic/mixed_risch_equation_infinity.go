package algebraic

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"ferratica/polynomial"
)

// The integral equation (R_2) of Bronstein 1990, p.162, on a radical curve whose place at θ = ∞ is
// totally ramified, and the recursion of pp.164-170 in the chart that such a place provides
// (Ferratica-a0n0w). See mixed_risch_equation.go for the setting and the soundness rules.
//
// THE CHART. Let d = deg_θ a and gcd(n, d) = 1. Then θ = ∞ has one place p, of index n and residue
// field k, and the monomial θ^j·y^i (0 ≤ i < n, j ∈ Z) has pole order n·j + d·i there. These
// "weights" are distinct, and every integer is the weight of exactly one monomial. So the
// expansion of u = Σ c_i(θ)·y^i at p is read off the Laurent expansions of the c_i at θ = ∞, and
// the weight of u is max_i (n·deg_θ c_i + d·i). No series is needed: the paper's coefficients x_l
// (p.164) are the coefficients X_w ∈ k of the monomials of Z, and the system (S) is the identity.
// For several infinite places solveByInverseWeight handles Case 1 simultaneously
// in the power basis. In the exponential case the recursion below also applies
// when the leading action of F is scalar (diagonalAtInfinity), or the paired leading equations
// split over the base (regularPairInfinity), or a quadratic has one
// polar and one regular sheet (splitInfinity). Other cases
// still need the general system (S).
//
// THE OPERATOR. Clear denominators: with Q ∈ k[θ] a common denominator of F = f − E'/E, G = E·g and
// a'/(n·a), put T(Z) = Q·(Z' + F·Z). For X ∈ k and a monomial m, T(X·m) = X·T(m) + X'·Q·m, and
// T(m), Q·m, Q·G have coordinates in k[θ]. Writing φ for the weight of F (φ = −β_p) and δ = deg Q:
//
//	weight T(m_w) = w + n·δ + φ if φ > 0,  ≤ w + n·δ if φ ≤ 0;   weight Q·m_w = w + n·δ.
//
// Z = Σ_w X_w·m_w runs over the weights 0 ≤ w ≤ A whose monomial has j ≥ 0. The coefficient of the
// monomial of weight L in T(Z) = Q·G is an equation over k:
//
//   - φ > 0 (Case 1 of pp.166, 168): at L = w + n·δ + φ it reads t·X_w + (terms in X_v, X_v' with
//     v > w) = (Q·G)_L with t ≠ 0, so X_w is determined algebraically. This is the corrected
//     recursion of PART3_INVESTIGATION.md §6.5: the divisor is the leading coefficient of F
//     (a_β), not a_α as printed.
//   - φ ≤ 0 (Cases 2 and 3): at L = w + n·δ it reads lc(Q)·X_w' + t·X_w + (terms in X_v, v > w)
//     = (Q·G)_L, a Risch equation over k whose right side depends linearly on the constants
//     introduced so far. It is solved as a parametric Risch equation, which returns the whole
//     solution space.
//
// The code does not trust these weight statements: it reads the position from T(m_w) itself and
// checks that no monomial of smaller weight contributes there.
//
// THE FAMILY. A generator is a pair (Z_k, λ_k) satisfying the equations used so far for the right
// side λ_k·Q·G. The family starts as {(0, 1)}. By induction every solution Z of (R_2), cut off
// below the current weight and paired with 1, lies in the span. The equations of weights that
// determine no unknown are not used in the recursion. They are imposed at the end: the residuals
// Z_k' + F·Z_k − λ_k·G are computed exactly and constants c_k with Σ c_k·residual_k = 0,
// Σ c_k·λ_k = 1 are found by linear algebra over Q (Lemma 3.8, pp.163-164; for k = Q(x) the
// constant solutions are read off the coefficients of the monomials in x and θ). This is the
// substitution that the "if and only if" of p.165 omits (PART3_INVESTIGATION.md §6.6).
//
// THE BOUND A on the pole order of Z at p (for φ ≤ 0 the propositions say nothing when Z has no
// pole at p, so A ≥ 0 there):
//   - φ > 0: the top coefficient of T(Z) is t·X_W alone, so W + φ = weight(G): A = weight(G) − φ.
//   - φ ≤ 0, exponential: if W > weight(G) the top equation is homogeneous,
//     X' + ((W/n)·η' + (i/n)·lc(a)'/lc(a) + F_0(∞))·X = 0 with X ∈ k*, i.e.
//     −(i/n)·lc(a)'/lc(a) − F_0(∞) = X'/X + (W/n)·η' (Prop 3.4(iii) at θ = ∞, index n).
//   - φ ≤ 0, logarithmic: Prop 3.5 (p.161), A = max(weight(G) + n, −n·μ(c)) with c the coefficient
//     of θ^(−1) in the expansion of F at p; only the y^0 coordinate of F contributes to it,
//     because the other monomials have weights that are not multiples of n.

// mrElem is an element of K in the power basis: Σ u[i]·y^i, u[i] ∈ k(θ).
type mrElem []*polynomial.RationalFunc

// mrCurve is K = k(θ)[y]/(y^n − a) with its derivation. n = 1 (a = 1) is k(θ) itself.
type mrCurve struct {
	n, d      int // index and deg_θ a
	x, theta  string
	isExp     bool
	a         *polynomial.RationalFunc // radicand
	lam       *polynomial.RationalFunc // y'/y = a'/(n·a)
	etaPrime  *polynomial.RationalFunc // η' (exponential) or θ' (logarithm)
	D         *polynomial.DiffOperator
	baseField *polynomial.DifferentialField // Q(x)
}

func (c *mrCurve) zero() mrElem {
	out := make(mrElem, c.n)
	for i := range out {
		out[i] = polynomial.NewRationalZero()
	}
	return out
}

func (c *mrCurve) isZero(u mrElem) bool {
	for _, ui := range u {
		if ui != nil && !ui.Simplify().IsZero() {
			return false
		}
	}
	return true
}

func (c *mrCurve) add(u, v mrElem) mrElem {
	out := make(mrElem, c.n)
	for i := range out {
		out[i] = u[i].Add(v[i]).Simplify()
	}
	return out
}

func (c *mrCurve) sub(u, v mrElem) mrElem {
	out := make(mrElem, c.n)
	for i := range out {
		out[i] = u[i].Sub(v[i]).Simplify()
	}
	return out
}

func (c *mrCurve) scale(u mrElem, s *polynomial.RationalFunc) mrElem {
	out := make(mrElem, c.n)
	for i := range out {
		out[i] = u[i].Mul(s).Simplify()
	}
	return out
}

func (c *mrCurve) mul(u, v mrElem) mrElem {
	out := c.zero()
	for i, ui := range u {
		if ui.IsZero() {
			continue
		}
		for j, vj := range v {
			if vj.IsZero() {
				continue
			}
			t, k := ui.Mul(vj), i+j
			if k >= c.n {
				t, k = t.Mul(c.a), k-c.n
			}
			out[k] = out[k].Add(t)
		}
	}
	for i := range out {
		out[i] = out[i].Simplify()
	}
	return out
}

// deriv is the derivation of K: (u_i·y^i)' = (D(u_i) + i·(a'/(n·a))·u_i)·y^i.
func (c *mrCurve) deriv(u mrElem) mrElem {
	out := make(mrElem, c.n)
	for i, ui := range u {
		di := c.D.DerivRationalFunc(ui)
		if i > 0 && !ui.IsZero() {
			di = di.Add(c.lam.Mul(ui).Mul(polynomial.NewRationalFuncFromInt(i)))
		}
		out[i] = di.Simplify()
	}
	return out
}

// monomial is θ^j·y^i.
func (c *mrCurve) monomial(i, j int) mrElem {
	out := c.zero()
	out[i] = thetaPower(c.theta, j)
	return out
}

// topWeight is the pole order of u at the place above θ = ∞: max_i (n·deg_θ u_i + d·i).
func (c *mrCurve) topWeight(u mrElem) (w int, zero, ok bool) {
	zero = true
	for i, ui := range u {
		if ui == nil || ui.IsZero() {
			continue
		}
		deg, _, ok := thetaDegree(ui, c.theta)
		if !ok {
			return 0, false, false
		}
		if v := c.n*deg + c.d*i; zero || v > w {
			w, zero = v, false
		}
	}
	return w, zero, true
}

// A weight alone need not identify a monomial. Keep each coordinate
// separately, including when several of them occur at the same weight.
type mrTerm struct{ i, j int }

func (m mrTerm) coeffAt(c *mrCurve, u mrElem) (*polynomial.RationalFunc, bool) {
	return thetaCoeff(u[m.i], c.theta, m.j)
}

// For an exponential, if W(F) <= 0 and all non-scalar terms have
// strictly negative weight, the weight-W equations decouple even at
// multiple places. For each i with n*j+d*i=W the leading operator is
//
//	D + (W/n) η' + (i/n) Dlog lc(a) + F_0(∞).
//
// Indeed, differentiation preserves the y-coordinate, and multiplication
// by F-F_0 strictly lowers weight. Thus a nonzero coordinate of Z above
// W(G) must solve the corresponding homogeneous equation over k. This
// gives exactly the tests in infinityBound for each possible i. No
// choice of a root of the leading coefficient is required.
func (c *mrCurve) diagonalAtInfinity(F mrElem) bool {
	if !c.isExp {
		return false
	}
	for i, f := range F {
		if f.IsZero() {
			continue
		}
		deg, _, ok := thetaDegree(f, c.theta)
		w := c.n*deg + c.d*i
		if !ok || w > 0 || (i != 0 && w == 0) {
			return false
		}
	}
	return true
}

// The quadratic, exponential case of system (S), Bronstein 1990 p.164.
// Write F=A+B y, Z=p+q y, deg a=2l. If A and B y have equal positive
// degree r and H=A−a B²/A is regular at infinity, one sheet has a pole
// and the other does not. Put c=B/A and b=lc(A)/lc(B), so b²=lc(a).
// Subtract c times the scalar row from the y row in (R_2):
//
//	Dp + A p + a B q = G_0
//	Dq + (λ+H) q − c Dp = G_1 − c G_0.
//
// At degree j=max(deg p,l+deg q) above W(G)/2, row one at j+r gives
// p_j = −b q_{j−l}. As c leads with θ^(−l)/b and λ tends to
// l η' + Db/b, the second row at j−l divided by two gives
//
//	DX + (j η' + Db/b + H(∞)/2) X = 0, X=q_{j−l} ≠ 0.
//
// This bounds j by the same logarithmic derivative test as in the
// single-place chart. Use θ^j and θ^(j−l)(y−b θ^l) as the two columns.
// Then the first row determines the first coefficient algebraically,
// and the second gives a parametric Risch equation for the other.
// For j<l only the first column exists. combine imposes all unused rows.
type mrSplitInfinity struct {
	r    int
	b, c *polynomial.RationalFunc
}

// regularPairInfinity solves the weight-zero coupling in system (S)
// when n=2m, d=2l and only A+B y^m survives at weight zero. For
// b²=lc(a), evaluation of y^m/θ^l at ±b splits the leading equations.
// Each pair of indices i,i+m has the two scalar leading operators
//
//	D + (w/n)η' + (i/n)Dlog lc(a) + A(∞) ± b (θ^l B)(∞).
//
// Indeed Dlog(y^m/θ^l) has leading value Dlog b. At a weight above
// W(G), some nonzero evaluation solves a homogeneous equation, so
// the larger of the two scalar bounds suffices. For elimination use
// the + row first and replace each second column by a multiple of
// y^m-b θ^l. It vanishes in that row at leading weight. Keeping the
// original second row makes this an invertible triangular change,
// including at low weights where only the first column exists.
func (p *mixedRischProblem) regularPairInfinity(F, G mrElem) (*mrSplitInfinity, int) {
	cv := p.cv
	if !cv.isExp || cv.n%2 != 0 || cv.d%2 != 0 {
		return nil, 0
	}
	m, l := cv.n/2, cv.d/2
	for i, v := range F {
		if v.IsZero() {
			continue
		}
		deg, _, ok := thetaDegree(v, cv.theta)
		w := cv.n*deg + cv.d*i
		if !ok || w > 0 || (w == 0 && i != 0 && i != m) {
			return nil, 0
		}
	}
	a, okA := thetaValueAtInfinity(F[0], cv.theta, 0)
	beta, okB := thetaValueAtInfinity(F[m], cv.theta, l)
	if !okA || !okB || beta.IsZero() {
		return nil, 0
	}
	lc := p.base.radicand.LeadingCoeff()
	b, found, err := polynomial.PerfectNthRootInField(lc, 2, cv.x)
	if err != nil || !found || b == nil || b.IsZero() || !p.shell.inBaseField(b) || !b.Mul(b).Sub(lc).Simplify().IsZero() {
		return nil, 0
	}
	bound := 0
	for _, v := range []*polynomial.RationalFunc{a.Add(b.Mul(beta)), a.Sub(b.Mul(beta))} {
		leading := cv.zero()
		leading[0] = v.Simplify()
		w, why := p.infinityBound(leading, G)
		if why != "" {
			return nil, 0
		}
		if w > bound {
			bound = w
		}
	}
	p.note("system (S): y^%d/θ^%d has leading values ±(%v), giving W(Z) ≤ %d", m, l, b, bound)
	return &mrSplitInfinity{b: b, c: b.Mul(thetaPower(cv.theta, l))}, bound
}

func (p *mixedRischProblem) splitInfinity(F, G mrElem) (*mrSplitInfinity, int) {
	cv := p.cv
	if !cv.isExp || cv.n != 2 || cv.d%2 != 0 || F[0].IsZero() || F[1].IsZero() {
		return nil, 0
	}
	r, a, ok := thetaDegree(F[0], cv.theta)
	if !ok || r <= 0 {
		return nil, 0
	}
	s, b, ok := thetaDegree(F[1], cv.theta)
	if !ok || s+cv.d/2 != r {
		return nil, 0
	}
	b = a.Div(b).Simplify()
	if !b.Mul(b).Sub(p.base.radicand.LeadingCoeff()).Simplify().IsZero() {
		return nil, 0
	}
	c := F[1].Div(F[0]).Simplify()
	H := F[0].Sub(cv.a.Mul(c).Mul(F[1])).Simplify()
	if !H.IsZero() {
		if d, _, ok := thetaDegree(H, cv.theta); !ok || d > 0 {
			return nil, 0
		}
	}
	h, ok := thetaValueAtInfinity(H, cv.theta, 0)
	if !ok {
		return nil, 0
	}
	w, zero, ok := cv.topWeight(G)
	if !ok || zero {
		return nil, 0
	}
	if w < 0 {
		w = 0
	}
	R := cv.baseField.DerivOp.DerivRationalFunc(b).Div(b).Add(h.Div(polynomial.NewRationalFuncFromInt(2))).Neg().Simplify()
	m, status := p.shell.logDerivativeCoefficient(R)
	if status == mixedExpCoefficientDeclined {
		p.gap("μ on the regular sheet at infinity was not decided")
	} else if status == mixedExpCoefficientDefined && m.IsInt() && m.Sign() > 0 {
		if j, ok := p.exceptionalOrder(m, "on the regular sheet at infinity"); ok && 2*j > w {
			w = 2 * j
		}
	}
	p.note("quadratic system (S): the pole has order %d, b = %v, H(∞) = %v. The regular-sheet equation bounds W(Z) by %d", r, b, h, w)
	return &mrSplitInfinity{r: r, b: b, c: c}, w
}

// thetaCoeff returns the coefficient of θ^J of c ∈ k[θ].
func thetaCoeff(c *polynomial.RationalFunc, theta string, J int) (*polynomial.RationalFunc, bool) {
	if c == nil || c.IsZero() {
		return polynomial.NewRationalZero(), true
	}
	num, den, ok := thetaFraction(c, theta)
	if !ok || den.Degree() != 0 {
		return nil, false
	}
	if J < 0 || J > num.Degree() {
		return polynomial.NewRationalZero(), true
	}
	d0 := coeffsFromPoly(den, 1)[0]
	if d0 == nil || d0.IsZero() {
		return nil, false
	}
	return coeffsFromPoly(num, J+1)[J].Div(d0).Simplify(), true
}

// thetaLaurentMinusOne returns the coefficient of θ^(−1) in the expansion at θ = ∞ of c ∈ k(θ)
// with deg_θ c ≤ 0.
func thetaLaurentMinusOne(c *polynomial.RationalFunc, theta string) (*polynomial.RationalFunc, bool) {
	if c == nil || c.IsZero() {
		return polynomial.NewRationalZero(), true
	}
	num, den, ok := thetaFraction(c, theta)
	if !ok || num.Degree() > den.Degree() {
		return nil, false
	}
	dd := den.Degree()
	if dd == 0 {
		return polynomial.NewRationalZero(), true
	}
	lcD := den.LeadingCoeff()
	if lcD == nil || lcD.IsZero() {
		return nil, false
	}
	rem := num
	if num.Degree() == dd {
		c0 := num.LeadingCoeff().Div(lcD).Simplify()
		rem = num.Sub(den.Mul(polynomial.NewPolyOverFieldConst(c0)))
	}
	return coeffsFromPoly(rem, dd)[dd-1].Div(lcD).Simplify(), true
}

// ---------------------------------------------------------------------------------------------
// Steps 4-6.

// For W(F)=0 a polynomial Z of weight w>max(0,W(G)) has a
// nonvanishing leading value X on at least one sheet (a polynomial
// of degree < n cannot vanish at all n leading roots). On that sheet
// DX/X = -(w/n)η' - F(∞). Taking normalized traces as at zero
// supplies a necessary candidate w via Prop 3.4(iii). The sign is
// reversed since the local parameter is 1/θ. Only multiples of
// gcd(n,d) occur as weights. A bound below the first tied weight
// leaves an ordinary triangular recursion even for nonsplit orbits.
func (p *mixedRischProblem) regularOrbitBound(F, G mrElem) (int, bool) {
	cv := p.cv
	if !cv.isExp {
		return 0, false
	}
	if w, zero, ok := cv.topWeight(F); !ok || zero || w != 0 {
		return 0, false
	}
	A, zero, ok := cv.topWeight(G)
	if !ok || zero {
		return 0, false
	}
	if A < 0 {
		A = 0
	}
	traces, ok := p.fibreTraces(cv.d, p.base.radicand.LeadingCoeff(), func(i int) (*polynomial.RationalFunc, bool) {
		return thetaValueAtInfinity(F[i], cv.theta, cv.d*i/cv.n)
	})
	if !ok {
		return 0, false
	}
	for _, tr := range traces {
		mu, status := p.shell.logDerivativeCoefficient(tr.Neg())
		if status == mixedExpCoefficientDeclined {
			return 0, false
		}
		if status != mixedExpCoefficientDefined || mu.Sign() <= 0 {
			continue
		}
		order := new(big.Rat).Mul(mu, big.NewRat(int64(cv.n), 1))
		if !order.IsInt() {
			continue
		}
		w, ok := p.exceptionalOrder(order, "above θ = ∞")
		if !ok {
			return 0, false
		}
		if w%mrIntGCD(cv.n, cv.d) == 0 && w > A {
			A = w
		}
	}
	p.note("Prop 3.4(iii): normalized traces on %d residue factors at θ = ∞ give W(Z) ≤ %d", len(traces), A)
	return A, true
}

// solveIntegralEquation solves (R_2) for the denominator E and returns the outcome.
func (p *mixedRischProblem) solveIntegralEquation(E *polynomial.PolyOverField) *MixedRischOutcome {
	cv := p.cv
	ERF, err := polyOverFieldToRationalFuncExact(E)
	if err != nil || ERF == nil || ERF.IsZero() {
		return &MixedRischOutcome{Declined: "the denominator E could not be formed"}
	}
	ERF = ERF.Simplify()
	F := append(mrElem{}, p.f...)
	F[0] = F[0].Sub(cv.D.DerivRationalFunc(ERF).Div(ERF)).Simplify()
	G := cv.scale(p.g, ERF)
	place := "the totally ramified place above θ = ∞"
	var split *mrSplitInfinity
	var A int
	var orbitBound bool
	if mrIntGCD(cv.n, cv.d) != 1 {
		place = "all places above θ = ∞"
		if cv.diagonalAtInfinity(F) {
			p.note("W(F) ≤ 0 and the non-scalar terms of F strictly lower weight. The top equations at equal weight are independent in the power basis")
		} else if split, A = p.splitInfinity(F, G); split == nil {
			if split, A = p.regularPairInfinity(F, G); split == nil {
				if A, orbitBound = p.regularOrbitBound(F, G); !orbitBound {
					return p.solveByInverseWeight(F, G, ERF)
				}
			}
		}
	}
	if split == nil && !orbitBound {
		var why string
		A, why = p.infinityBound(F, G)
		if why != "" {
			return &MixedRischOutcome{Declined: why}
		}
	}
	if A > mixedRischMaxTopWeight {
		return &MixedRischOutcome{Declined: fmt.Sprintf("the pole order bound %d of Z at infinity exceeds the work budget %d (a hang guard, not a verdict)", A, mixedRischMaxTopWeight)}
	}
	gens, complete, why := cv.eliminateRows(F, G, A, split)
	if why != "" {
		return &MixedRischOutcome{Declined: why}
	}
	if complete != "" {
		p.gap("%s", complete)
	}
	Z, found, why := cv.combine(gens, F, G)
	if why != "" {
		return &MixedRischOutcome{Declined: why}
	}
	if found {
		return p.checkedSolution(cv.scale(Z, ERF.Inv()))
	}
	if len(p.gaps) > 0 {
		return &MixedRischOutcome{Declined: "no solution was found, which is not a proof: " + strings.Join(p.gaps, "; ")}
	}
	checked := append([]string{}, p.checked...)
	checked = append(checked,
		fmt.Sprintf("E = %v: every solution z has E·z = Σ q_i·y^i with q_i ∈ k[θ]", E),
		fmt.Sprintf("the pole order of Z = E·z at θ = ∞ is at most %d", A),
		"every equation over k was solved as a parametric Risch equation with a complete solution space (Bronstein, Symbolic Integration I, §7.1)",
		"the family was substituted into (R_2) and no constants make the residual vanish (Lemma 3.8)",
	)
	return &MixedRischOutcome{Proof: &MixedRischCertificate{
		Proposition: "Bronstein 1990, Part 3: Props 3.3-3.5 and 3.7, Lemma 3.8, recursion of pp.164-170 with the substitution into (R_2)",
		Place:       place,
		Statement:   "the coefficients of Z = E·z are forced from the top weight down, and no member of the resulting family satisfies Z' + (f − E'/E)·Z = E·g",
		Checked:     checked,
	}}
}

// solveByInverseWeight implements the algebraic recursion of Case 1
// (Bronstein 1990, pp.164–168) simultaneously at all infinite places.
// W(u) = max_i(n deg u_i + d i) is subadditive on products by y^n=a.
// W(Du) <= W(u) since deg Dθ <= 1 and deg(Da/a) <= 0. Thus when
// W(1/F)<0, Z + (1/F) DZ = G/F forces *all* the highest coordinates
// of Z, even if several have equal weight or cancel on a single sheet.
// Subtract their contribution to the equation and repeat at strictly
// smaller integer weight. A polynomial coordinate cannot have negative
// leading degree. A failure there proves impossibility only if the
// finite-place denominator proof was complete.
func (p *mixedRischProblem) solveByInverseWeight(F, G mrElem, E *polynomial.RationalFunc) *MixedRischOutcome {
	cv := p.cv
	decline := func(why string) *MixedRischOutcome {
		return &MixedRischOutcome{Declined: "multiple infinite places: " + why}
	}
	if cv.isZero(F) {
		return decline("F vanishes, the general system (S) is needed")
	}
	inverse, err := p.function(F).Inv()
	if err != nil || inverse == nil {
		return decline("could not invert F")
	}
	inv, why := p.element(inverse)
	if why != "" || !cv.isZero(cv.sub(cv.mul(F, inv), cv.monomial(0, 0))) {
		return decline("could not verify the inverse of F")
	}
	shift, zero, ok := cv.topWeight(inv)
	if !ok || zero || shift >= 0 {
		return decline("W(1/F) is not strictly negative, the general system (S) is needed")
	}
	z, v := cv.zero(), cv.mul(inv, G)
	for !cv.isZero(v) {
		w, _, ok := cv.topWeight(v)
		if !ok {
			return decline("unknown weight of the residual")
		}
		lead := cv.zero()
		for i, c := range v {
			if c.IsZero() {
				continue
			}
			j, lc, ok := thetaDegree(c, cv.theta)
			if !ok || lc == nil {
				return decline("unknown leading coefficient")
			}
			if cv.n*j+cv.d*i != w {
				continue
			}
			if j < 0 {
				if len(p.gaps) > 0 {
					return decline(strings.Join(p.gaps, "; "))
				}
				return &MixedRischOutcome{Proof: &MixedRischCertificate{
					Proposition: "Bronstein 1990, Part 3, equation (R_2) and Case 1, pp.162–168",
					Place:       "all places over θ = ∞",
					Statement:   fmt.Sprintf("weight %d forces a nonzero term (%v) θ^%d y^%d in the polynomial coordinates of E·z", w, lc, j, i),
					Checked:     append(append([]string{}, p.checked...), fmt.Sprintf("E = %v clears all finite poles of the coordinates", E), fmt.Sprintf("W(1/F) = %d, so dividing by F makes the derivative term strictly lower in weight", shift)),
				}}
			}
			lead[i] = lc.Mul(thetaPower(cv.theta, j)).Simplify()
		}
		z = cv.add(z, lead)
		v = cv.sub(cv.sub(v, lead), cv.mul(inv, cv.deriv(lead)))
		if next, zero, ok := cv.topWeight(v); !ok || (!zero && next >= w) {
			return decline("weight failed to decrease")
		}
	}
	return p.checkedSolution(cv.scale(z, E.Inv()))
}

// infinityBound returns A (file comment). A μ that is not decided is recorded as a gap.
func (p *mixedRischProblem) infinityBound(F, G mrElem) (int, string) {
	cv := p.cv
	wG, gZero, ok := cv.topWeight(G)
	if !ok || gZero {
		return 0, "the order of E·g at infinity could not be read"
	}
	phi, fZero, ok := cv.topWeight(F)
	if !ok {
		return 0, "the order of f − E'/E at infinity could not be read"
	}
	if !fZero && phi > 0 {
		p.note("θ = ∞: f − E'/E has a pole of order %d, so the pole order of Z is weight(E·g) − %d = %d", phi, phi, wG-phi)
		return wG - phi, ""
	}
	n := cv.n
	if !cv.isExp {
		A := wG + n
		c1, ok := thetaLaurentMinusOne(F[0], cv.theta)
		if !ok {
			return 0, "the expansion of f − E'/E at infinity could not be read"
		}
		m, status := p.primitiveCoefficient(c1)
		switch status {
		case mixedExpCoefficientDeclined:
			p.gap("μ(%v) at θ = ∞ was not decided (Def 3.1)", c1)
		case mixedExpCoefficientDefined:
			w := new(big.Rat).Mul(m, big.NewRat(int64(-n), 1))
			if w.IsInt() && w.Sign() > 0 {
				if cand, ok := p.exceptionalOrder(w, "at θ = ∞"); ok && cand > A {
					A = cand
				}
			}
		}
		if A < 0 {
			A = 0 // Prop 3.5 bounds α only when α < 0
		}
		p.note("θ = ∞ (logarithmic): pole order of Z at most %d (Prop 3.5)", A)
		return A, ""
	}
	// The propositions bound α_p only when α_p < 0: Z may always have order 0 at infinity.
	A := wG
	if A < 0 {
		A = 0
	}
	f0, ok := thetaValueAtInfinity(F[0], cv.theta, 0)
	if !ok {
		return 0, "the value of f − E'/E at infinity could not be read"
	}
	lc := p.base.radicand.LeadingCoeff()
	if lc == nil || lc.IsZero() {
		return 0, "the leading coefficient of the radicand could not be read"
	}
	logLc := cv.baseField.DerivOp.DerivRationalFunc(lc).Div(lc).Simplify()
	for i := 0; i < n; i++ {
		R := f0.Neg().Sub(logLc.Mul(polynomial.NewRationalConst(big.NewRat(int64(i), int64(n))))).Simplify()
		m, status := p.shell.logDerivativeCoefficient(R)
		if status == mixedExpCoefficientDeclined {
			p.gap("μ at θ = ∞ was not decided for i = %d (Def 3.2)", i)
			continue
		}
		if status != mixedExpCoefficientDefined {
			continue
		}
		w := new(big.Rat).Mul(m, big.NewRat(int64(n), 1))
		if !w.IsInt() || w.Sign() <= 0 {
			continue
		}
		cand, ok := p.exceptionalOrder(w, "at θ = ∞")
		if !ok {
			continue
		}
		if ((cand-cv.d*i)%n+n)%n == 0 && cand > A {
			A = cand
		}
	}
	p.note("θ = ∞ (exponential): weight of Z at most %d (Prop 3.4, weights scaled by %d)", A, n)
	return A, ""
}

// primitiveCoefficient decides μ of Def 3.1 (p.160) for R ∈ Q(x): the c with R = v' + c·θ', v
// algebraic over Q(x). Write R = G' + S with G ∈ Q(x) and S proper with a squarefree denominator
// (Hermite; G comes from the integrator, and the shape of S is checked here). θ' = u'/u has the
// same shape, and a proper function with a squarefree denominator that is a derivative of an
// algebraic function is zero (it would have a zero residue at each simple pole). So c exists iff
// S = c·θ', and c is then unique because θ' ≠ 0.
func (p *mixedRischProblem) primitiveCoefficient(R *polynomial.RationalFunc) (*big.Rat, mixedExpCoefficientStatus) {
	sh := p.shell
	R = R.Simplify()
	if R.IsZero() {
		return new(big.Rat), mixedExpCoefficientDefined
	}
	if !sh.inBaseField(R) {
		return nil, mixedExpCoefficientDeclined
	}
	S := R
	if !sh.properWithSimplePoles(R) {
		num, errN := polynomial.PolyMVToPolyOverFieldSafe(R.Num, sh.x)
		den, errD := polynomial.PolyMVToPolyOverFieldSafe(R.Den, sh.x)
		if errN != nil || errD != nil || num == nil || den == nil {
			return nil, mixedExpCoefficientDeclined
		}
		res, err := polynomial.Integrate(num, den, sh.baseField, polynomial.NoOpTracer{})
		if err != nil || res == nil {
			return nil, mixedExpCoefficientDeclined
		}
		G := polynomial.NewRationalZero()
		if res.RationalPartNum != nil && !res.RationalPartNum.IsZero() {
			g, err := polyOverFieldFracToRationalFuncExact(res.RationalPartNum, res.RationalPartDen)
			if err != nil || g == nil {
				return nil, mixedExpCoefficientDeclined
			}
			G = g.Simplify()
		}
		S = R.Sub(sh.baseField.DerivOp.DerivRationalFunc(G)).Simplify()
		if !sh.properWithSimplePoles(S) {
			return nil, mixedExpCoefficientDeclined
		}
	}
	if S.IsZero() {
		return new(big.Rat), mixedExpCoefficientDefined
	}
	ratio := S.Div(p.cv.etaPrime).Simplify()
	if c, ok := mxRFRat(ratio); ok {
		return c, mixedExpCoefficientDefined
	}
	if !sh.inBaseField(ratio) || sh.baseField.DerivOp.DerivRationalFunc(ratio).Simplify().IsZero() {
		return nil, mixedExpCoefficientDeclined
	}
	return nil, mixedExpCoefficientUndefined
}

// mrGenerator is one element (Z, λ) of the family: Z = Σ X[w]·m_w satisfies the equations used so
// far for the right side λ·Q·G.
type mrGenerator struct {
	X      map[mrTerm]*polynomial.RationalFunc
	lambda *big.Rat
}

// eliminate runs the recursion from weight A down to 0 (file comment) and returns the family.
// incomplete is non-empty when a parametric Risch equation did not return its whole solution
// space; declined is non-empty when nothing can be said.
func (c *mrCurve) eliminate(F, G mrElem, A int) (gens []mrGenerator, incomplete, declined string) {
	return c.eliminateRows(F, G, A, nil)
}

func (c *mrCurve) eliminateRows(F, G mrElem, A int, split *mrSplitInfinity) (gens []mrGenerator, incomplete, declined string) {
	Q := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	dens := append(append(mrElem{}, F...), G...)
	if c.n > 1 {
		dens = append(dens, c.lam)
	}
	for _, r := range dens {
		if r == nil || r.IsZero() {
			continue
		}
		_, den, ok := thetaFraction(r, c.theta)
		if !ok {
			return nil, "", "a denominator in θ could not be read"
		}
		if Q, ok = mrLCM(Q, den); !ok {
			return nil, "", "a common denominator in θ could not be formed"
		}
	}
	if split != nil && split.r > 0 {
		_, den, ok := thetaFraction(split.c, c.theta)
		if !ok {
			return nil, "", "the quadratic row operation has an unknown denominator"
		}
		Q = Q.Mul(den)
	}
	QRF, err := polyOverFieldToRationalFuncExact(Q)
	if err != nil || QRF == nil || QRF.IsZero() {
		return nil, "", "the common denominator could not be formed"
	}
	QRF = QRF.Simplify()
	shift := Q.Degree()
	rows := func(u mrElem) mrElem {
		v := c.scale(u, QRF)
		if split != nil && split.r == 0 {
			for i := 0; i < c.n/2; i++ {
				v[i] = v[i].Add(split.c.Mul(v[i+c.n/2])).Simplify()
			}
		} else if split != nil {
			v[1] = v[1].Sub(split.c.Mul(v[0])).Simplify()
		}
		return v
	}
	QG := rows(G)
	phi, fZero, ok := c.topWeight(F)
	if !ok {
		return nil, "", "the order of F at infinity could not be read"
	}
	algebraic := !fZero && phi > 0

	var terms []mrTerm
	Tm := map[mrTerm]mrElem{}
	Qm := map[mrTerm]mrElem{}
	for w := A; w >= 0; w-- {
		for i := 0; i < c.n && c.d*i <= w; i++ {
			if (w-c.d*i)%c.n != 0 {
				continue
			}
			pos := mrTerm{i, (w - c.d*i) / c.n}
			m := c.monomial(pos.i, pos.j)
			if split != nil && i >= c.n/2 {
				m[i-c.n/2] = split.b.Neg().Mul(thetaPower(c.theta, pos.j+c.d/2)).Simplify()
			}
			terms = append(terms, pos)
			Tm[pos] = rows(c.add(c.deriv(m), c.mul(F, m)))
			Qm[pos] = rows(m)
		}
	}
	dx := c.baseField.DerivOp
	gens = []mrGenerator{{X: map[mrTerm]*polynomial.RationalFunc{}, lambda: big.NewRat(1, 1)}}
	for idx, term := range terms {
		w := c.n*term.j + c.d*term.i
		pos := mrTerm{term.i, term.j + shift}
		if split != nil {
			if pos.i == 0 {
				pos.j += split.r
			}
		} else if algebraic {
			top, zero, ok := c.topWeight(Tm[term])
			if !ok || zero || mrIntGCD(c.n, c.d) != 1 {
				return nil, "", "the leading term of T(m) could not be read uniquely"
			}
			for i := 0; i < c.n; i++ {
				if (top-c.d*i)%c.n == 0 {
					pos = mrTerm{i, (top - c.d*i) / c.n}
					break
				}
			}
		}
		t, okT := pos.coeffAt(c, Tm[term])
		qd, okQ := pos.coeffAt(c, Qm[term])
		rhs, okR := pos.coeffAt(c, QG)
		if !okT || !okQ || !okR {
			return nil, "", "a coefficient of the integral equation could not be read"
		}
		// No subsequent monomial (including a tie) may contribute at this position.
		for _, v := range terms[idx+1:] {
			tv, ok1 := pos.coeffAt(c, Tm[v])
			qv, ok2 := pos.coeffAt(c, Qm[v])
			if !ok1 || !ok2 || !tv.IsZero() || !qv.IsZero() {
				return nil, "", "the equations at infinity are not triangular, the general system (S) is needed"
			}
		}
		// Right sides, one per generator: λ·(Q·G)_pos − Σ_{v > w} (X_v·T(m_v)_pos + X_v'·(Q·m_v)_pos).
		R := make([]*polynomial.RationalFunc, len(gens))
		for k, gen := range gens {
			r := rhs.Mul(polynomial.NewRationalConst(gen.lambda))
			for _, v := range terms[:idx] {
				X := gen.X[v]
				if X == nil || X.IsZero() {
					continue
				}
				tv, ok1 := pos.coeffAt(c, Tm[v])
				qv, ok2 := pos.coeffAt(c, Qm[v])
				if !ok1 || !ok2 {
					return nil, "", "a coefficient of the integral equation could not be read"
				}
				r = r.Sub(X.Mul(tv)).Sub(dx.DerivRationalFunc(X).Mul(qv))
			}
			R[k] = r.Simplify()
		}
		if qd.IsZero() {
			if t.IsZero() {
				return nil, "", "the leading coefficient at infinity vanishes (internal inconsistency; nothing is decided)"
			}
			for k := range gens {
				gens[k].X[term] = R[k].Div(t).Simplify()
			}
			continue
		}
		gs := make([]*polynomial.RationalFunc, len(R))
		for k := range R {
			gs[k] = R[k].Div(qd).Simplify()
		}
		sols, complete, reason := polynomial.ParametricRischDEBasis(t.Div(qd).Simplify(), gs, dx, c.baseField, c.x)
		if !complete {
			incomplete = fmt.Sprintf("the parametric Risch equation over Q(%s) at weight %d was not decided completely: %s", c.x, w, reason)
		}
		next := make([]mrGenerator, 0, len(sols))
		for _, s := range sols {
			if len(s.C) != len(gens) || s.Y == nil {
				return nil, "", "a parametric Risch solution has the wrong shape"
			}
			ng := mrGenerator{X: map[mrTerm]*polynomial.RationalFunc{}, lambda: new(big.Rat)}
			for k, ck := range s.C {
				cr, ok := mxRFRat(ck)
				if !ok {
					return nil, "", "a constant of a parametric Risch solution is not rational"
				}
				if cr.Sign() == 0 {
					continue
				}
				ng.lambda.Add(ng.lambda, new(big.Rat).Mul(cr, gens[k].lambda))
				cRF := polynomial.NewRationalConst(cr)
				for v, X := range gens[k].X {
					prev := ng.X[v]
					if prev == nil {
						prev = polynomial.NewRationalZero()
					}
					ng.X[v] = prev.Add(X.Mul(cRF)).Simplify()
				}
			}
			ng.X[term] = s.Y.Simplify()
			next = append(next, ng)
		}
		if len(next) > mixedRischMaxGenerators {
			return nil, "", fmt.Sprintf("more than %d free constants (a hang guard, not a verdict)", mixedRischMaxGenerators)
		}
		gens = next
	}
	// Return power-basis coordinates for the independent residual check.
	if split != nil {
		for _, gen := range gens {
			for _, term := range terms {
				if term.i < c.n/2 || gen.X[term] == nil {
					continue
				}
				scalar := mrTerm{term.i - c.n/2, term.j + c.d/2}
				x := gen.X[scalar]
				if x == nil {
					x = polynomial.NewRationalZero()
				}
				gen.X[scalar] = x.Sub(split.b.Mul(gen.X[term])).Simplify()
			}
		}
	}
	return gens, incomplete, ""
}

// combine substitutes the family into Z' + F·Z = G and solves for the constants (file comment).
// found is false when no member of the family is a solution.
func (c *mrCurve) combine(gens []mrGenerator, F, G mrElem) (Z mrElem, found bool, declined string) {
	if len(gens) == 0 {
		return nil, false, ""
	}
	Zs := make([]mrElem, len(gens))
	res := make([]mrElem, len(gens))
	for k, gen := range gens {
		Zk := c.zero()
		for term, X := range gen.X {
			if X == nil || X.IsZero() {
				continue
			}
			I, J := term.i, term.j
			Zk[I] = Zk[I].Add(X.Mul(thetaPower(c.theta, J))).Simplify()
		}
		Zs[k] = Zk
		res[k] = c.sub(c.add(c.deriv(Zk), c.mul(F, Zk)), c.scale(G, polynomial.NewRationalConst(gen.lambda)))
	}
	// Rows of the constant system: one per monomial of each coordinate, plus Σ c_k·λ_k = 1.
	r := len(gens)
	var rows [][]*big.Rat
	for i := 0; i < c.n; i++ {
		common := polynomial.NewRationalOne()
		for k := range gens {
			den := polynomial.NewRationalFunc(res[k][i].Simplify().Den, polynomial.NewPolyConst(big.NewRat(1, 1)))
			if next := common.Div(den).Simplify(); !next.Den.IsZero() && next.Den.Var != "" {
				// den does not yet divide common.
				common = common.Mul(den).Simplify()
			}
		}
		table := map[string][]*big.Rat{}
		for k := range gens {
			cleared := res[k][i].Mul(common).Simplify()
			if cleared.Den == nil || cleared.Den.Var != "" || cleared.Den.Const == nil || cleared.Den.Const.Sign() == 0 {
				return nil, false, "a residual could not be cleared of denominators"
			}
			terms := map[string]*big.Rat{}
			mrCollectTerms(cleared.Num, map[string]int{}, terms)
			inv := new(big.Rat).Inv(cleared.Den.Const)
			for key, v := range terms {
				row := table[key]
				if row == nil {
					row = make([]*big.Rat, r+1)
					for j := range row {
						row[j] = new(big.Rat)
					}
					table[key] = row
				}
				row[k].Add(row[k], new(big.Rat).Mul(v, inv))
			}
		}
		keys := make([]string, 0, len(table))
		for key := range table {
			keys = append(keys, key)
		}
		sort.Strings(keys)
		for _, key := range keys {
			rows = append(rows, table[key])
		}
	}
	affine := make([]*big.Rat, r+1)
	for k, gen := range gens {
		affine[k] = new(big.Rat).Set(gen.lambda)
	}
	affine[r] = big.NewRat(1, 1)
	rows = append(rows, affine)
	cs, ok := mrSolveRational(rows, r)
	if !ok {
		return nil, false, ""
	}
	Z = c.zero()
	for k, ck := range cs {
		if ck.Sign() != 0 {
			Z = c.add(Z, c.scale(Zs[k], polynomial.NewRationalConst(ck)))
		}
	}
	return Z, true, ""
}

// mrCollectTerms adds the monomials of p, with their rational coefficients, to out. The key lists
// the variables in sorted order, so it does not depend on how p nests them.
func mrCollectTerms(p *polynomial.PolyMV, exps map[string]int, out map[string]*big.Rat) {
	if p == nil || p.IsZero() {
		return
	}
	if p.Var == "" {
		if p.Const == nil {
			return
		}
		names := make([]string, 0, len(exps))
		for v, e := range exps {
			if e != 0 {
				names = append(names, v)
			}
		}
		sort.Strings(names)
		var b strings.Builder
		for _, v := range names {
			fmt.Fprintf(&b, "%s^%d ", v, exps[v])
		}
		key := b.String()
		if out[key] == nil {
			out[key] = new(big.Rat)
		}
		out[key].Add(out[key], p.Const)
		return
	}
	for t := p.Head; t != nil; t = t.Next {
		exps[p.Var] += t.Exp
		mrCollectTerms(t.Coeff, exps, out)
		exps[p.Var] -= t.Exp
	}
}

// mrSolveRational solves the linear system rows·(c, −1) = 0 over Q, each row being r coefficients
// followed by the right side. ok is false when the system is inconsistent. Free unknowns are set
// to zero; any solution of the system is an exact solution.
func mrSolveRational(rows [][]*big.Rat, r int) ([]*big.Rat, bool) {
	m := make([][]*big.Rat, len(rows))
	for i, row := range rows {
		m[i] = make([]*big.Rat, r+1)
		for j := range m[i] {
			m[i][j] = new(big.Rat).Set(row[j])
		}
	}
	pivotCol := []int{}
	rank := 0
	for col := 0; col < r && rank < len(m); col++ {
		pr := -1
		for i := rank; i < len(m); i++ {
			if m[i][col].Sign() != 0 {
				pr = i
				break
			}
		}
		if pr < 0 {
			continue
		}
		m[rank], m[pr] = m[pr], m[rank]
		inv := new(big.Rat).Inv(m[rank][col])
		for j := col; j <= r; j++ {
			m[rank][j].Mul(m[rank][j], inv)
		}
		for i := range m {
			if i == rank || m[i][col].Sign() == 0 {
				continue
			}
			factor := new(big.Rat).Set(m[i][col])
			for j := col; j <= r; j++ {
				m[i][j].Sub(m[i][j], new(big.Rat).Mul(factor, m[rank][j]))
			}
		}
		pivotCol = append(pivotCol, col)
		rank++
	}
	for i := rank; i < len(m); i++ {
		if m[i][r].Sign() != 0 {
			return nil, false
		}
	}
	out := make([]*big.Rat, r)
	for j := range out {
		out[j] = new(big.Rat)
	}
	for i, col := range pivotCol {
		out[col].Set(m[i][r])
	}
	return out, true
}
