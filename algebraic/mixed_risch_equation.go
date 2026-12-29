package algebraic

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/polynomial"
)

// The Risch differential equation z' + f·z = g on a radical curve K = k(θ)[y]/(y^n − a), k = Q(x),
// θ one exponential or logarithmic monomial over k, for a coefficient f that may CONTAIN y
// (Ferratica-a0n0w).
//
// SOURCE. M. Bronstein, Integration of Elementary Functions, J. Symbolic Computation 9 (1990),
// Part 3, pp.160-170 (read on the page images): Defs 3.1-3.2 (μ), Props 3.3-3.5 (order bounds at
// normal, special and infinite places), Lemma 3.6, the denominator D and the equation (R_2)
// (p.162), Prop 3.7, Lemma 3.8, and the recursion on the coefficients at the infinite places
// (pp.164-170). Lemmas 1.7 and 1.8 (p.123) give the order of a derivative. PART3_INVESTIGATION.md
// §6 records the print slips and the false "if and only if" of p.165; neither is relied on here.
//
// METHOD (Ferratica-a0n0w and Ferratica-4a55h).
//
//  1. Setup (newMixedRischProblem): the tower is exactly x, θ, y; θ is a certified monomial over
//     Q(x); y^n = a with a ∈ k[θ] and branch orders jointly prime to n, which
//     makes y^n − a irreducible over k̄(θ) and k the constant-field-preserving base
//     (Stichtenoth Prop 3.7.3 / Cor 3.7.4, pp.122-123); f, g and a involve x, θ, y only.
//  2. A local obstruction (localObstruction): Prop 3.3(ii) with Lemma 1.7 at an unramified
//     normal place where f is regular and g has a pole of order exactly one. This is a proof on
//     its own and needs nothing about the other places.
//     The pole is confirmed against the numerator of the coordinate
//     (genuineSimplePole), because a fraction can come back unreduced.
//  3. The denominator E of p.162 (denominatorBound): n_P from Prop 3.3 at the normal places, q
//     from Prop 3.4 at θ = 0 in the exponential case.
//  4. The equation (R_2), Z' + (f − E'/E)·Z = E·g, solved for Z = Σ q_i·y^i, q_i ∈ k[θ], by the
//     recursion at infinity (mixed_risch_equation_infinity.go). At multiple places
//     mixed_risch_principal_parts.go solves (S) by simultaneous Puiseux expansion and
//     CRT reconstruction. mixed_risch_fibre.go checks the leading equations at zero
//     and infinity in the residue fields. mixed_risch_rational_system.go solves the
//     parametric equations there in power-basis coordinates over Q(x).
//  5. The family is substituted into (R_2) and the constants are solved (the repair of p.165).
//  6. z = Z/E is verified by exact substitution with the field's own derivation.
//
// THE ORDER FUNCTION USED. Trager's radical basis w_i = y^i/d_i is an integral basis of K over
// k[θ] (p.128). For u = Σ b_i·w_i and a prime P of k[θ] put O_P(u) = min_i ν_P(b_i). Then u·P^m is
// integral at P iff m ≥ −O_P(u), and all places over P have the same index r, so
// O_P(u) = min_p ⌊ν_p(u)/r⌋ over the places p above P. Hence r·O_P(u) ≤ ν_p(u) for each p, and
// O_P(u) = −1 at an unramified P (r = 1) means that SOME place above P has ν_p(u) = −1 exactly.
// At a totally ramified P (gcd(n, ν_P(a)) = 1) there is one place and, in the power basis
// u = Σ c_i·y^i, ν_p(u) = min_i (n·ν_P(c_i) + i·ν_P(a)) exactly, the n terms being distinct
// modulo n.
//
// SOUNDNESS. A Solution is returned only after exact substitution. A Proof is returned only when
// every bound used is a proved bound and every equation over k returned its whole solution space
// with the decided flag; each step that could not be made rigorous is recorded in gaps, and a
// non-empty gaps turns "no solution found" into Declined.
//
// SCOPE (CLAUDE.md §7, Ferratica-a0n0w). Proofs are declined, never guessed, when:
//   - The primitive norm or its rational roots could not be certified.
//   - A residue factor, Puiseux coefficient or rational differential system bound
//     cannot be certified, or a parametric equation did not return its full family.
//   - The required degree range cannot be represented by the polynomial solver.
// In each case the complete version is Bronstein's algorithm with the oracles over every finite
// algebraic extension of k (his Theorem 2 induction).

// MixedRischOutcome is the answer of SolveMixedRischEquation: exactly one field is set.
type MixedRischOutcome struct {
	Solution *AlgebraicFunction     // z with z' + f·z = g, verified by exact substitution
	Proof    *MixedRischCertificate // no solution exists in K
	Declined string                 // nothing decided, with the reason
}

// MixedRischCertificate is a proof that z' + f·z = g has no solution in K.
type MixedRischCertificate struct {
	Proposition string   // the statement of Bronstein 1990 that turns the failed test into a proof
	Place       string   // where it failed
	Statement   string   // the failed test for this instance
	Checked     []string // the preconditions that were checked, in order
}

func (c *MixedRischCertificate) String() string {
	if c == nil {
		return ""
	}
	s := c.Statement + " [" + c.Proposition + "; " + c.Place + "]"
	if len(c.Checked) > 0 {
		s += "; checked: " + strings.Join(c.Checked, "; ")
	}
	return s
}

func init() {
	polynomial.RegisterMixedRadicalRischSolver(mixedRadicalRischHook)
}

// mixedRadicalRischHook adapts SolveMixedRischEquation to the polynomial package's hook.
func mixedRadicalRischHook(f, g, minPoly *polynomial.PolyOverField, fieldVar string, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField) (v *polynomial.MixedRadicalRischVerdict) {
	v = &polynomial.MixedRadicalRischVerdict{}
	defer func() {
		if r := recover(); r != nil {
			v = &polynomial.MixedRadicalRischVerdict{Declined: fmt.Sprintf("internal failure: %v", r)}
		}
	}()
	if field == nil || len(field.Extensions) != 2 || field.Extensions[0] == nil || minPoly == nil {
		v.Declined = "the tower is not x, θ, y"
		return v
	}
	ext := NewAlgebraicExtension(minPoly, field.Extensions[0].Var, fieldVar)
	out := SolveMixedRischEquation(NewAlgebraicFunction(f, ext), NewAlgebraicFunction(g, ext), D, field)
	switch {
	case out == nil:
		v.Declined = "no outcome"
	case out.Solution != nil:
		v.Solution = out.Solution.Rep
	case out.Proof != nil:
		v.NoSolution = true
		if !isRadicalMinimalPoly(ext) {
			v.Step = "RischDE on a mixed algebraic curve (Bronstein 1990 Part 3)"
		}
		v.Theorem = out.Proof.Proposition
		v.Statement = out.Proof.String()
	default:
		v.Declined = out.Declined
	}
	return v
}

// SolveMixedRischEquation solves z' + f·z = g in Q(x)(θ)[y]/(F). The radical
// route uses the place calculations above. Other curves use restriction
// of scalars and indicial bounds in mixed_risch_curve.go. A failure of the coefficient arithmetic
// (mxFieldFailure, which logShift also raises when it cannot decide) is a decline.
func SolveMixedRischEquation(f, g *AlgebraicFunction, D *polynomial.DiffOperator, field *polynomial.DifferentialField) *MixedRischOutcome {
	return guardMixedRisch(func() *MixedRischOutcome { return solveMixedRischEquation(f, g, D, field) })
}

func guardMixedRisch(solve func() *MixedRischOutcome) (out *MixedRischOutcome) {
	if err := mxFieldGuard(func() error { out = solve(); return nil }); err != nil {
		return &MixedRischOutcome{Declined: err.Error()}
	}
	return out
}

func solveMixedRischEquation(f, g *AlgebraicFunction, D *polynomial.DiffOperator, field *polynomial.DifferentialField) *MixedRischOutcome {
	p, why := newMixedRischProblem(f, g, D, field)
	if p == nil {
		if out := solveMixedCurve(f, g, D, field); out != nil {
			return out
		}
		return &MixedRischOutcome{Declined: why}
	}
	if p.cv.isZero(p.g) {
		return p.checkedSolution(p.cv.zero())
	}
	if cert := p.localObstruction(); cert != nil {
		return &MixedRischOutcome{Proof: cert}
	}
	E, why := p.denominatorBound()
	if E == nil {
		return &MixedRischOutcome{Declined: why}
	}
	return p.solveIntegralEquation(E)
}

// mixedRischProblem is one equation with its checked setting.
type mixedRischProblem struct {
	base     *globalAlgebraicPartProblem
	cv       *mrCurve
	fAF, gAF *AlgebraicFunction
	f, g     mrElem
	// gaps lists every step that is not a proved bound or a complete answer. Non-empty gaps
	// forbids a Proof.
	gaps []string
	// checked lists the preconditions verified on the way, for the certificate.
	checked []string
}

func (p *mixedRischProblem) gap(format string, args ...any) {
	p.gaps = append(p.gaps, fmt.Sprintf(format, args...))
}

// Both positive and negative orders are indexed in the expansion. The
// full interval [-w,w] needs a finite width in the polynomial RDE degree
// representation, where InfinityBound is reserved for an infinite bound.
const mrMaxExceptionalOrder = (polynomial.InfinityBound - 2) / 2

// exceptionalOrder converts the integer w, an exceptional order that a solution may have at a
// special or infinite place, to an int. An order outside ±mrMaxExceptionalOrder is NOT dropped:
// it is recorded as a gap, so the bound it belongs to is unknown and no proof is issued
// (z' + (−N + 1/y)·z = 1 on y² = e^x has a polynomial solution of degree 2N in y for every N).
func (p *mixedRischProblem) exceptionalOrder(w *big.Rat, where string) (int, bool) {
	limit := big.NewInt(mrMaxExceptionalOrder)
	if !w.IsInt() || new(big.Int).Abs(w.Num()).Cmp(limit) > 0 {
		p.gap("the exceptional order %v %s is outside the range the recursion covers, so the bound there is not known", w, where)
		return 0, false
	}
	return int(w.Num().Int64()), true
}

func (p *mixedRischProblem) note(format string, args ...any) {
	p.checked = append(p.checked, fmt.Sprintf(format, args...))
}

// newMixedRischProblem checks the setting (step 1 of the file comment).
func newMixedRischProblem(f, g *AlgebraicFunction, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (*mixedRischProblem, string) {
	if f == nil || g == nil || f.Extension == nil || g.Extension == nil || f.Rep == nil || g.Rep == nil || D == nil || field == nil {
		return nil, "missing input"
	}
	ext := g.Extension
	if f.Extension != ext && (f.Extension.MinimalPoly != ext.MinimalPoly || f.Extension.BaseVar != ext.BaseVar || f.Extension.ExtVar != ext.ExtVar) {
		return nil, "f and g are not elements of the same extension"
	}
	if len(field.Extensions) != 2 || field.Extensions[0] == nil || field.Extensions[0].Var != ext.BaseVar {
		return nil, "the tower is not x, θ, y with one monomial θ below the radical"
	}
	x := field.BaseVar
	kind := field.Extensions[0].Type
	var etaPrime *polynomial.RationalFunc
	switch kind {
	case polynomial.ExtensionExp:
		if !mixedExponentialBase(ext, D, field) {
			return nil, "θ is not a certified exponential monomial over Q(x)"
		}
		etaPrime = D.DerivRationalFunc(field.Extensions[0].Operand).Simplify()
	case polynomial.ExtensionLog:
		if !mixedRischLogBase(ext, D, field) {
			return nil, "θ is not a certified logarithmic monomial over Q(x)"
		}
		etaPrime = D.VarDeriv[ext.BaseVar].Simplify()
	default:
		return nil, "θ is neither an exponential nor a logarithm"
	}
	base, why := newRadicalMonomialProblem(g, D, field, kind)
	if base == nil {
		return nil, why
	}
	inputs := append([]*polynomial.RationalFunc{}, polyOverFieldCoefficients(base.radicand)...)
	inputs = append(inputs, polyOverFieldCoefficients(f.Rep)...)
	inputs = append(inputs, polyOverFieldCoefficients(g.Rep)...)
	vars, closed := splitFibreLowerFieldVars(inputs, base.theta, ext.ExtVar, D)
	if !closed || len(vars) > 1 || (len(vars) == 1 && vars[0] != x) {
		return nil, "the equation and the radicand are not over Q(x)(θ)"
	}
	baseField := polynomial.NewDifferentialField(x)
	if baseField == nil || baseField.DerivOp == nil {
		return nil, "the base field Q(x) could not be built"
	}
	aRF, err := polyOverFieldToRationalFuncExact(base.radicand)
	if err != nil || aRF == nil || aRF.IsZero() {
		return nil, "the radicand could not be read"
	}
	aRF = aRF.Simplify()
	p := &mixedRischProblem{base: base, fAF: f, gAF: g}
	p.cv = &mrCurve{
		n: base.n, d: base.radicand.Degree(), x: x, theta: base.theta, isExp: kind == polynomial.ExtensionExp,
		a: aRF, lam: D.DerivRationalFunc(aRF).Div(aRF.Mul(polynomial.NewRationalFuncFromInt(base.n))).Simplify(),
		etaPrime: etaPrime, D: D, baseField: baseField,
	}
	if p.f, why = p.element(f); why != "" {
		return nil, why
	}
	if p.g, why = p.element(g); why != "" {
		return nil, why
	}
	// The field's own D(y) must be the radical's: D(y) = (a'/(n·a))·y.
	yElem := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), 1), ext)
	dy, err := yElem.Deriv(D)
	if err != nil || dy == nil {
		return nil, "D(y) could not be computed"
	}
	dyElem, why := p.element(dy)
	if why != "" || !p.cv.isZero(p.cv.sub(dyElem, p.cv.deriv(p.cv.monomial(1, 0)))) {
		return nil, "the field's D(y) is not (a'/(n·a))·y"
	}
	if base.proofBlock != "" {
		p.gap("%s", base.proofBlock)
	}
	p.note("tower x, %s, %s with %s a monomial over Q(x)", base.theta, ext.ExtVar, base.theta)
	p.note("y^%d − a irreducible over k̄(θ) and K regular over k (branch orders jointly prime to %d, Capelli)", base.n, base.n)
	return p, ""
}

// mixedRischLogBase certifies θ = log(u), u ∈ Q(x) non-constant, as a monomial over Q(x) with
// D(x) = 1: D(θ) = u'/u has a simple pole with a nonzero residue at a zero or pole of u, so it is
// not the derivative of an element of Q(x) (Bronstein, Symbolic Integration I, Thm 5.1.1).
func mixedRischLogBase(ext *AlgebraicExtension, D *polynomial.DiffOperator, field *polynomial.DifferentialField) bool {
	if ext == nil || D == nil || field == nil || field.HasAlgebraicConstants() {
		return false
	}
	base := field.GetExtension(ext.BaseVar)
	x := field.BaseVar
	dx, dt := D.VarDeriv[x], D.VarDeriv[ext.BaseVar]
	if base == nil || base.Type != polynomial.ExtensionLog || base.Operand == nil || dx == nil || !dx.IsOne() || dt == nil {
		return false
	}
	vars, closed := splitFibreLowerFieldVars([]*polynomial.RationalFunc{base.Operand}, "", "", D)
	if !closed || len(vars) != 1 || vars[0] != x {
		return false
	}
	du := D.DerivRationalFunc(base.Operand).Simplify()
	return !du.IsZero() && dt.Sub(du.Div(base.Operand)).Simplify().IsZero()
}

// element reads the power-basis coordinates of g: g = Σ c_i·y^i, c_i ∈ k(θ).
func (p *mixedRischProblem) element(g *AlgebraicFunction) (mrElem, string) {
	if g == nil || g.Rep == nil || (g.Rep.Var != "" && g.Rep.Var != p.base.ext.ExtVar) {
		return nil, "an element is not a polynomial in the extension variable"
	}
	out := make(mrElem, p.base.n)
	for i, c := range coeffsFromPoly(g.Rep, p.base.n) {
		c = c.Simplify()
		if rationalFuncHasVar(c, p.base.ext.ExtVar) {
			return nil, "a coefficient involves the extension variable"
		}
		out[i] = c
	}
	return out, ""
}

// function converts power-basis coordinates back to an element of K.
func (p *mixedRischProblem) function(u mrElem) *AlgebraicFunction {
	rep := polynomial.NewPolyOverFieldZero()
	for i, c := range u {
		if c == nil || c.IsZero() {
			continue
		}
		if i == 0 {
			rep = rep.Add(polynomial.NewPolyOverFieldConst(c))
		} else {
			rep = rep.Add(polynomial.NewPolyOverFieldMonomial(p.base.ext.ExtVar, c, i))
		}
	}
	return NewAlgebraicFunction(rep, p.base.ext)
}

// checkedSolution returns z as a Solution after the exact substitution z' + f·z − g = 0 with the
// field's own derivation, and a decline when the substitution fails.
func (p *mixedRischProblem) checkedSolution(z mrElem) *MixedRischOutcome {
	zAF := p.function(z)
	dz, err := zAF.Deriv(p.cv.D)
	if err != nil || dz == nil {
		return &MixedRischOutcome{Declined: "the candidate could not be differentiated"}
	}
	res, why := p.element(dz.Add(p.fAF.Mul(zAF)).Add(p.gAF.Scale(polynomial.NewRationalFuncFromInt(-1))))
	if why != "" || !p.cv.isZero(res) {
		return &MixedRischOutcome{Declined: "a candidate failed the exact substitution (internal inconsistency; nothing is decided)"}
	}
	return &MixedRischOutcome{Solution: zAF}
}

// ---------------------------------------------------------------------------------------------
// Orders at the finite primes.

// basisDenominator returns the lcm in k[θ] of the θ-denominators of the coordinates of u in the
// radical basis w_i = y^i/d_i (coordinate c_i·d_i).
func (p *mixedRischProblem) basisDenominator(u mrElem) (*polynomial.PolyOverField, bool) {
	out := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	for i, c := range u {
		if c == nil || c.IsZero() {
			continue
		}
		_, den, ok := thetaFraction(c.Mul(p.base.dI[i]), p.cv.theta)
		if !ok {
			return nil, false
		}
		if out, ok = mrLCM(out, den); !ok {
			return nil, false
		}
	}
	return out, true
}

// mrGCD is the gcd in k[θ]; a constant gcd is returned as a polynomial of degree 0.
func mrGCD(a, b *polynomial.PolyOverField) (*polynomial.PolyOverField, bool) {
	if a == nil || b == nil {
		return nil, false
	}
	g, err := polynomial.PolyGCD(a, b)
	if err != nil || g == nil || g.IsZero() {
		return nil, false
	}
	return g, true
}

func mrLCM(a, b *polynomial.PolyOverField) (*polynomial.PolyOverField, bool) {
	g, ok := mrGCD(a, b)
	if !ok {
		return nil, false
	}
	if g.Degree() < 1 {
		return a.Mul(b), true
	}
	q, err := polynomial.PolyDivideExact(a.Mul(b), g)
	if err != nil || q == nil {
		return nil, false
	}
	return q, true
}

// mrRemoveCommon returns a/gcd(a, b) for squarefree a: the part of a coprime to b.
func mrRemoveCommon(a, b *polynomial.PolyOverField) (*polynomial.PolyOverField, bool) {
	g, ok := mrGCD(a, b)
	if !ok {
		return nil, false
	}
	if g.Degree() < 1 {
		return a, true
	}
	q, err := polynomial.PolyDivideExact(a, g)
	if err != nil || q == nil {
		return nil, false
	}
	return q, true
}

// mrStripTheta divides p by the highest power of θ dividing it and returns that power.
func mrStripTheta(p *polynomial.PolyOverField, theta string) (*polynomial.PolyOverField, int, bool) {
	e, _, ok := thetaLowTerm(p)
	if !ok {
		return nil, 0, false
	}
	if e == 0 {
		return p, 0, true
	}
	q, err := polynomial.PolyDivideExact(p, polynomial.NewPolyOverFieldMonomial(theta, polynomial.NewRationalOne(), e))
	if err != nil || q == nil {
		return nil, 0, false
	}
	return q, e, true
}

// mrLayers is the squarefree decomposition p = Π layers[k]^k (layers[0] unused); nil layers for a
// constant.
func mrLayers(p *polynomial.PolyOverField) ([]*polynomial.PolyOverField, bool) {
	if p == nil || p.Degree() < 1 {
		return nil, true
	}
	layers, err := polynomial.Squarefree(p)
	if err != nil {
		return nil, false
	}
	return layers, true
}

// mrMaxMultiplicity returns the largest multiplicity in den of an irreducible factor of piece.
func mrMaxMultiplicity(den, piece *polynomial.PolyOverField) (int, bool) {
	layers, ok := mrLayers(den)
	if !ok {
		return 0, false
	}
	for k := len(layers) - 1; k >= 1; k-- {
		if layers[k] == nil || layers[k].Degree() < 1 {
			continue
		}
		g, ok := mrGCD(layers[k], piece)
		if !ok {
			return 0, false
		}
		if g.Degree() >= 1 {
			return k, true
		}
	}
	return 0, true
}

// normalDenominator returns the basis denominator of u with the special factor θ removed in the
// exponential case: its irreducible factors are the normal primes where u is not integral.
func (p *mixedRischProblem) normalDenominator(u mrElem) (*polynomial.PolyOverField, bool) {
	den, ok := p.basisDenominator(u)
	if !ok {
		return nil, false
	}
	if p.cv.isExp {
		den, _, ok = mrStripTheta(den, p.cv.theta)
	}
	return den, ok
}

// ---------------------------------------------------------------------------------------------
// Step 2: the local obstruction.

// localObstruction looks for a normal prime Q of k[θ] with Q ∤ a, f integral at Q and O_Q(g) = −1.
//
// Then Q is unramified (r = 1), every place p above Q has β_p = ν_p(f) ≥ 0, and some place has
// γ_p = ν_p(g) = −1 (file comment). For a solution z put α = ν_p(z). If α < 0, Lemma 1.7 gives
// ν_p(z') = α − 1 < α + β_p ≤ ν_p(f·z), so ν_p(g) = α − 1 ≤ −2. If α ≥ 0, Lemma 1.7 gives
// ν_p(z') ≥ 0 and ν_p(f·z) ≥ 0, so ν_p(g) ≥ 0. Either way ν_p(g) ≠ −1: there is no solution.
// This is Prop 3.3(ii) (p.160): β_p > −r forces α ≥ min(0, γ_p + r) = 0.
func (p *mixedRischProblem) localObstruction() *MixedRischCertificate {
	if len(p.gaps) > 0 {
		return nil
	}
	denG, ok := p.normalDenominator(p.g)
	if !ok || denG.Degree() < 1 {
		return nil
	}
	layers, ok := mrLayers(denG)
	if !ok || len(layers) < 2 || layers[1] == nil || layers[1].Degree() < 1 {
		return nil
	}
	denF, ok := p.normalDenominator(p.f)
	if !ok {
		return nil
	}
	Q, ok := mrRemoveCommon(layers[1], p.base.radicand)
	if !ok {
		return nil
	}
	if Q, ok = mrRemoveCommon(Q, denF); !ok || Q.Degree() < 1 {
		return nil
	}
	// Re-check the three properties of Q on the result itself.
	for _, other := range []*polynomial.PolyOverField{p.base.radicand, denF} {
		if g, ok := mrGCD(Q, other); !ok || g.Degree() >= 1 {
			return nil
		}
	}
	if m, ok := mrMaxMultiplicity(denG, Q); !ok || m != 1 {
		return nil
	}
	// The denominators above come from RationalFunc.Simplify, which returns its input unreduced
	// when the multivariate gcd gives up. An unreduced denominator only over-counts poles, which
	// is harmless for "f is regular at Q" and for "order at most 1", but the pole of g itself
	// must be real: keep the part of Q that divides one coordinate's denominator and is coprime
	// to that coordinate's numerator, both tested with the exact gcd of k[θ].
	Q, ok = p.genuineSimplePole(p.g, Q)
	if !ok || Q.Degree() < 1 {
		return nil
	}
	checked := append([]string{}, p.checked...)
	checked = append(checked,
		fmt.Sprintf("Q = %v divides the basis denominator of g exactly once, and is coprime to the numerator of a coordinate whose denominator it divides", Q),
		"gcd(Q, a) = 1, so the places above Q are unramified and the radical basis is a local integral basis",
		"gcd(Q, basis denominator of f) = 1, so f is regular at every place above Q",
	)
	return &MixedRischCertificate{
		Proposition: "Bronstein 1990, Prop 3.3(ii) with Lemma 1.7 (pp.160, 123)",
		Place:       fmt.Sprintf("a normal unramified place above a factor of %v", Q),
		Statement: fmt.Sprintf("g has a pole of order exactly 1 at a place above %v where f is regular, but z' + f·z has order ≥ 0 or ≤ −2 there for every z",
			Q),
		Checked: checked,
	}
}

// genuineSimplePole returns a factor Q' of the squarefree Q such that some basis coordinate of u
// has Q' dividing its θ-denominator and coprime to its θ-numerator. With Q of multiplicity at most
// one in every coordinate denominator, that coordinate then has a pole of order exactly 1 at every
// irreducible factor of Q', whether or not its fraction was in lowest terms. ok is false when a gcd
// could not be computed; a constant result means no coordinate qualifies.
func (p *mixedRischProblem) genuineSimplePole(u mrElem, Q *polynomial.PolyOverField) (*polynomial.PolyOverField, bool) {
	for i, c := range u {
		if c == nil || c.IsZero() {
			continue
		}
		num, den, ok := thetaFraction(c.Mul(p.base.dI[i]), p.cv.theta)
		if !ok {
			return nil, false
		}
		inDen, ok := mrGCD(Q, den)
		if !ok {
			return nil, false
		}
		if inDen.Degree() < 1 {
			continue
		}
		part, ok := mrRemoveCommon(inDen, num)
		if !ok {
			return nil, false
		}
		if part.Degree() >= 1 {
			return part, true
		}
	}
	return polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()), true
}

// ---------------------------------------------------------------------------------------------
// Step 3: the denominator E.

// denominatorBound returns E ∈ k[θ] with E·z ∈ ⊕ k[θ]·y^i for every solution z, whenever gaps
// stays empty; with gaps it is a heuristic that only the final substitution can vindicate.
func (p *mixedRischProblem) denominatorBound() (*polynomial.PolyOverField, string) {
	one := polynomial.NewRationalOne()
	E := polynomial.NewPolyOverFieldConst(one)
	// Normal places, Prop 3.3 (p.160). In cases (i) and (ii), α_p ≥ min(0, γ_p + r); with
	// γ_p ≥ r·O_P(g) this is ⌊α_p/r⌋ ≥ min(0, O_P(g) + 1), so n_P = max(0, −O_P(g) − 1): each
	// irreducible factor of the basis denominator of g enters with its multiplicity less one.
	// Lemma 3.6 (p.162) covers the primes outside the denominators of f and g.
	denG, ok := p.normalDenominator(p.g)
	if !ok {
		return nil, "the denominator of g could not be read"
	}
	layers, ok := mrLayers(denG)
	if !ok {
		return nil, "squarefree decomposition of the denominator of g failed"
	}
	for k := 2; k < len(layers); k++ {
		if layers[k] != nil && layers[k].Degree() >= 1 {
			E = E.Mul(polynomial.PolyPow(layers[k], k-1))
		}
	}
	p.note("normal places: n_P = max(0, −O_P(g) − 1) (Prop 3.3(i),(ii), Lemma 3.6)")
	if why := p.normalExceptionExcluded(); why != "" {
		extra, ok := p.normalExceptionalDenominator()
		if !ok {
			p.gap("%s", why)
		} else if E, ok = mrLCM(E, extra); !ok {
			return nil, "failed to combine the normal pole bounds"
		}
	} else {
		p.note("no normal place has ν_p(f) ≤ −r, so Prop 3.3(iii) does not occur")
	}
	if p.cv.isExp {
		q, why := p.specialExponent()
		if why != "" {
			return nil, why
		}
		if q > 0 {
			E = E.Mul(polynomial.NewPolyOverFieldMonomial(p.cv.theta, one, q))
		}
	}
	// E·z has coordinates in k[θ] in the radical basis; d_i | d_(n−1), so E·d_(n−1)·z has them in
	// the power basis.
	dTop, den, ok := thetaFraction(p.base.dI[p.base.n-1], p.cv.theta)
	if !ok || den.Degree() != 0 {
		return nil, "the basis denominator d_(n−1) is not a polynomial in θ"
	}
	return E.Mul(dTop), ""
}

// normalExceptionExcluded proves that no normal place p has ν_p(f) ≤ −r, which is what case (iii)
// of Prop 3.3 needs (β_p = −r), or returns the reason it could not.
//
// A normal prime Q outside the basis denominator of f has ν_p(f) ≥ 0. A prime Q dividing a layer
// A_m of a with gcd(m, n) = 1 is totally ramified, r = n, and ν_p(f) = min_i (n·ν_Q(f_i) + i·m)
// in the power basis; with μ_i the largest multiplicity in den(f_i) of a factor of the piece this
// is > −n as soon as μ_i = 0 or i·m > n·(μ_i − 1) for every i. Any other prime of the basis
// denominator of f is not excluded.
func (p *mixedRischProblem) normalExceptionExcluded() string {
	denF, ok := p.normalDenominator(p.f)
	if !ok {
		return "the denominator of f could not be read"
	}
	if denF.Degree() < 1 {
		return ""
	}
	layersF, ok := mrLayers(denF)
	if !ok {
		return "squarefree decomposition of the denominator of f failed"
	}
	rest := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	for k := 1; k < len(layersF); k++ {
		if layersF[k] != nil && layersF[k].Degree() >= 1 {
			rest = rest.Mul(layersF[k])
		}
	}
	layersA, ok := mrLayers(p.base.radicand)
	if !ok {
		return "squarefree decomposition of the radicand failed"
	}
	n := p.base.n
	for m := 1; m < len(layersA); m++ {
		if layersA[m] == nil || layersA[m].Degree() < 1 || mrIntGCD(m, n) != 1 {
			continue
		}
		piece, ok := mrGCD(rest, layersA[m])
		if !ok {
			return "a gcd with a layer of the radicand failed"
		}
		if piece.Degree() < 1 {
			continue
		}
		for i, fi := range p.f {
			if fi == nil || fi.IsZero() {
				continue
			}
			_, den, ok := thetaFraction(fi, p.cv.theta)
			if !ok {
				return "a coordinate of f could not be read"
			}
			mu, ok := mrMaxMultiplicity(den, piece)
			if !ok {
				return "a multiplicity in the denominator of f could not be read"
			}
			if mu > 0 && i*m <= n*(mu-1) {
				return fmt.Sprintf("f may have order ≤ −r at a ramified normal place above %v; Prop 3.3(iii) needs the values τ_p(f), whose norm calculation failed", piece)
			}
		}
		if rest, ok = mrRemoveCommon(rest, piece); !ok {
			return "a division by a layer of the radicand failed"
		}
	}
	if rest.Degree() >= 1 {
		return fmt.Sprintf("f has a pole at a normal place above %v that is not shown to have order > −r; Prop 3.3(iii) needs the values τ_p(f), whose norm calculation failed", rest)
	}
	return ""
}

func mrIntGCD(a, b int) int {
	for b != 0 {
		a, b = b, a%b
	}
	if a < 0 {
		return -a
	}
	return a
}

// mrPrimitivePencil writes a polynomial in z over k(θ) as primitive coefficients
// in k[θ], up to a common factor in k(θ)*. Taking the numerator ONCE clears
// all denominators together, including when they differ between coefficients.
func mrPrimitivePencil(h *polynomial.RationalFunc, theta, x string) ([]mxPoly, bool) {
	if mxRFZero(h) || rationalFuncDenominatorHasVar(h, mixedResultantZVar) {
		return nil, false
	}
	coeff, err := mxFromPolyMV(h.Num, mixedResultantZVar)
	if err != nil || len(coeff) == 0 {
		return nil, false
	}
	a := make([]mxPoly, len(coeff))
	var content mxPoly
	for i, c := range coeff {
		a[i], err = mxPolyFromRF(c, theta)
		if err != nil {
			return nil, false
		}
		if !mxIsZero(a[i]) {
			content = mrThetaGCD(content, a[i], x)
		}
	}
	if mxIsZero(content) {
		return nil, false
	}
	for i := range a {
		var ok bool
		if a[i], ok = mxExactDiv(a[i], content); !ok {
			return nil, false
		}
	}
	return a, true
}

func mrAsPolynomial(a mxPoly, v string) *polynomial.PolyOverField {
	b := polynomial.NewPolyOverFieldConst(mxAt(a, 0))
	for i := 1; i < len(a); i++ {
		if !mxRFZero(a[i]) {
			b = b.Add(polynomial.NewPolyOverFieldMonomial(v, a[i], i))
		}
	}
	return b
}

// mrPencilRoots finds the positive rational z for which a(θ,z) vanishes at a root of
// T and returns the exact support gcd(T,a(θ,z)) for each. T is squarefree.
func mrPencilRoots(a []mxPoly, T *polynomial.PolyOverField, theta, x string) (map[*big.Rat]mxPoly, bool) {
	var h mxPoly
	for i, c := range a {
		h = mxAdd(h, mxMonomial(mxToRF(c, theta), i))
	}
	norm, ok := rationalFuncAsPolyInVar(mxToRF(h, mixedResultantZVar), theta)
	if !ok {
		return nil, false
	}
	leading, ok := mrPencilRootCandidates(norm, T, x)
	if !ok {
		return nil, false
	}
	support := map[*big.Rat]mxPoly{}
	if leading.Degree() == 0 {
		return support, true
	}
	roots, complete := rationalRootsCertified(leading, x, false)
	t, err := mxFromPolyOverField(T, theta)
	if !complete || err != nil {
		return nil, false
	}
	for _, root := range roots {
		if root.Sign() <= 0 {
			continue
		}
		var v mxPoly
		for i := len(a) - 1; i >= 0; i-- {
			v = mxAdd(mxScale(v, polynomial.NewRationalConst(root)), a[i])
		}
		if piece := mrThetaGCD(t, v, x); mxDeg(piece) > 0 {
			support[root] = piece
		}
	}
	return support, true
}

// mrPencilRootSamples are the values of x at which mrPencilRootCandidates specializes.
var mrPencilRootSamples = []*big.Rat{big.NewRat(3, 1), big.NewRat(-2, 1), big.NewRat(5, 1), big.NewRat(7, 3), big.NewRat(-11, 2)}

// mrPencilRootCandidates returns a nonzero polynomial in z over Q whose roots include every
// constant root of R(z) = res_θ(norm, T) in Q(x)[z], that is every z₀ in Q with R(z₀) = 0 in Q(x).
//
// It specializes x to a rational x₀ at which no coefficient denominator vanishes and neither
// θ-degree drops. The Sylvester matrix then specializes entry by entry, so
// R(z)(x₀) = res_θ(norm(x₀), T(x₀)) (Modern Computer Algebra, proof of Lemma 6.25), and R(z₀) = 0 in Q(x) gives
// R(x₀)(z₀) = 0. The resultant is taken over Q[z] rather than Q(x)[z]. Over Q(x)[z] the PRS took
// minutes on the cubic y³ − y − θ of TestMixedRischNonBinomial. A root that is not constant
// becomes an extra candidate. That is harmless, because mrPencilRoots keeps z₀ only when
// gcd(T, a(θ, z₀)) is nontrivial, and it computes that gcd exactly over Q(x). The leading
// x-coefficient of R that this replaces gave a superset in the same way.
//
// ok=false, a decline, when every sample point is bad or the specialized resultant vanishes there.
func mrPencilRootCandidates(norm, T *polynomial.PolyOverField, x string) (*polynomial.PolyOverField, bool) {
	if norm == nil || T == nil || norm.Degree() < 0 || T.Degree() < 0 {
		return nil, false
	}
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	usable := func(p *polynomial.PolyOverField, x0 *big.Rat) bool {
		for _, c := range coeffsFromPoly(p, p.Degree()+1) {
			if c != nil && !c.IsZero() && !paisDenominatorNonzeroAt(c, x, x0, one) {
				return false
			}
		}
		return true
	}
	for _, x0 := range mrPencilRootSamples {
		if !usable(norm, x0) || !usable(T, x0) {
			continue
		}
		n0, err := paisEvalPolyOverFieldAtX(norm, x, x0)
		if err != nil || n0.Degree() != norm.Degree() {
			continue
		}
		t0, err := paisEvalPolyOverFieldAtX(T, x, x0)
		if err != nil || t0.Degree() != T.Degree() {
			continue
		}
		r, why := mixedResultantStep(n0, t0)
		if why != "" || mxRFZero(r) || rationalFuncHasVar(r, x) {
			continue
		}
		R, ok := rationalFuncAsPolyInVar(r, mixedResultantZVar)
		if !ok || R.IsZero() {
			continue
		}
		for _, c := range coeffsFromPoly(R, R.Degree()+1) {
			if c != nil && !c.IsZero() && !polynomial.IsConstantRational(c) {
				return nil, false
			}
		}
		return R, true
	}
	return nil, false
}

// At a normal P | T = rad(den f), T/DT agrees with P/DP to first
// order. Take the primitive part in z of Norm(T f − z DT) BEFORE
// reduction modulo P (Def 2.3, Prop 2.6, Prop 3.3(iii)). Indeed over
// a splitting field with an extended P-adic valuation, Gauss's lemma
// lets us normalize each linear factor separately. Branches with
// β < −r reduce to nonzero constants, β > −r gives a multiple of z,
// and β = −r gives a multiple of z − τ_p(f)/r. Thus even a higher
// pole on another sheet cannot erase a simple-pole exception.
func (p *mixedRischProblem) normalExceptionalDenominator() (*polynomial.PolyOverField, bool) {
	cv := p.cv
	den, ok := p.normalDenominator(p.f)
	if !ok || den.Degree() < 1 || cv.x == mixedResultantZVar || cv.theta == mixedResultantZVar || p.base.ext.ExtVar == mixedResultantZVar {
		return nil, false
	}
	layers, ok := mrLayers(den)
	if !ok {
		return nil, false
	}
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	T := one
	for _, layer := range layers[1:] {
		if layer != nil && layer.Degree() > 0 {
			T = T.Mul(layer)
		}
	}
	in := &mixedResultantInput{t: cv.theta, y: p.base.ext.ExtVar, D: cv.D, exponential: cv.isExp}
	if in.setDenominator(T) != "" {
		return nil, false
	}
	t, err := polyOverFieldToRationalFuncExact(T)
	if err != nil || t == nil {
		return nil, false
	}
	dt, err := polyOverFieldToRationalFuncExact(in.TPrime)
	if err != nil || dt == nil {
		return nil, false
	}
	G := p.fAF.Scale(t).Rep.Sub(polynomial.NewPolyOverFieldConst(mxVarRF(mixedResultantZVar).Mul(dt)))
	h, _ := mixedResultantStep(p.base.ext.MinimalPoly, G)
	if h == nil || rationalFuncHasVar(h, in.y) {
		return nil, false
	}
	a, ok := mrPrimitivePencil(h.Simplify(), cv.theta, cv.x)
	if !ok || len(a) != cv.n+1 {
		return nil, false
	}
	roots, ok := mrPencilRoots(a, T, cv.theta, cv.x)
	if !ok {
		return nil, false
	}
	rad, ok := mrLayers(p.base.radicand)
	if !ok {
		return nil, false
	}
	E := one
	for root, piece := range roots {
		if root.Sign() <= 0 || !root.Denom().IsInt64() || int64(cv.n)%root.Denom().Int64() != 0 {
			continue
		}
		// At a factor of multiplicity m in a, r=n/gcd(n,m).
		// Only keep factors for which r·root is an integer.
		if !root.IsInt() {
			var ramified = mxOne()
			for m, layer := range rad {
				if m == 0 || layer == nil || layer.Degree() < 1 || int64(cv.n/mrIntGCD(cv.n, m))%root.Denom().Int64() != 0 {
					continue
				}
				l, err := mxFromPolyOverField(layer, cv.theta)
				if err != nil {
					return nil, false
				}
				ramified = mxMul(ramified, l)
			}
			piece = mxGCD(piece, ramified)
			if mxDeg(piece) < 1 {
				continue
			}
		}
		m, rem := new(big.Int).QuoRem(root.Num(), root.Denom(), new(big.Int))
		if rem.Sign() != 0 {
			m.Add(m, big.NewInt(1))
		}
		v, ok := p.exceptionalOrder(new(big.Rat).SetInt(m), "at a normal place")
		if !ok {
			return nil, false
		}
		E, ok = mrLCM(E, polynomial.PolyPow(mrAsPolynomial(piece, cv.theta), v))
		if !ok {
			return nil, false
		}
	}
	p.note("Prop 3.3(iii): primitive norm at normal poles over %v gives exceptional denominator %v", T, E)
	return E, true
}
