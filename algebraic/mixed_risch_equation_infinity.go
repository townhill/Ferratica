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
// when F has a pole on every branch. Otherwise use system (S) on all residue
// factors (mixed_risch_fibre.go and mixed_risch_principal_parts.go).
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

// ---------------------------------------------------------------------------------------------
// Steps 4-6.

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
	if mrIntGCD(cv.n, cv.d) != 1 {
		place = "all places above θ = ∞"
		if phi, zero, ok := cv.topWeight(F); ok && !zero && phi > 0 {
			if out := p.solveByInverseWeight(F, G, ERF); out.Declined == "" {
				return out
			}
		}
		p.note("system (S): simultaneous Puiseux principal parts, complete residue-field equations over Q(x), and polynomial coordinate constraints")
	}
	A, why := p.infinityBound(F, G)
	if why != "" {
		return &MixedRischOutcome{Declined: why}
	}
	if A > mixedRischMaxTopWeight {
		return &MixedRischOutcome{Declined: fmt.Sprintf("the pole order bound %d of Z at infinity exceeds the work budget %d (a hang guard, not a verdict)", A, mixedRischMaxTopWeight)}
	}
	gens, complete, why := cv.eliminate(F, G, A)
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
		fmt.Sprintf("the weight of Z = E·z at θ = ∞ is at most %d", A),
		"the parametric equations retained the full solution space over Q",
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
		return decline("F vanishes")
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
		return decline("W(1/F) is not strictly negative")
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

// infinityBound returns A (file comment). An undecided bound prevents a proof.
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
	if mrIntGCD(cv.n, cv.d) == 1 && !fZero && phi > 0 {
		p.note("θ = ∞: f − E'/E has a pole of order %d, so the pole order of Z is weight(E·g) − %d = %d", phi, phi, wG-phi)
		return wG - phi, ""
	}
	A, ok := p.regularOrbitBound(F, G)
	if !ok {
		return 0, "the residue-field pole bound at infinity was not decided"
	}
	return A, ""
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
	if mrIntGCD(c.n, c.d) != 1 {
		f, ok := c.fibre(false)
		if !ok {
			return nil, "", "could not certify the residue fields at infinity"
		}
		gens, why := f.principalParts(F, G, A)
		return gens, "", why
	}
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
	QRF, err := polyOverFieldToRationalFuncExact(Q)
	if err != nil || QRF == nil || QRF.IsZero() {
		return nil, "", "the common denominator could not be formed"
	}
	QRF = QRF.Simplify()
	shift := Q.Degree()
	QG := c.scale(G, QRF)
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
			terms = append(terms, pos)
			Tm[pos] = c.scale(c.add(c.deriv(m), c.mul(F, m)), QRF)
			Qm[pos] = c.scale(m, QRF)
		}
	}
	dx := c.baseField.DerivOp
	gens = []mrGenerator{{X: map[mrTerm]*polynomial.RationalFunc{}, lambda: big.NewRat(1, 1)}}
	for idx, term := range terms {
		w := c.n*term.j + c.d*term.i
		pos := mrTerm{term.i, term.j + shift}
		if algebraic {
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
				return nil, "", "unexpected lower-weight term in the totally ramified chart"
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
