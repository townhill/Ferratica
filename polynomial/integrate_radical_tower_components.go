package polynomial

import (
	"fmt"
	"sort"
	"strings"
)

// Radicals over a transcendental tower, split into simple radical fields (Ferratica-uj1wd).
//
// THE PROBLEM. sqrt(x+6)/(x*sqrt(log(x)+5)) builds the tower Q(x)(y1)(t)(y2) with y1^2 = x+6, t = log(x)
// and y2^2 = t+5. The mixed algebraic case (Bronstein 1990) then meets the curve y2 over a coefficient
// field that contains y1, where most of its steps are not available. But y1*y2 is ONE radical over
// Q(x)(t): z^2 = (x+6)*(t+5), and over Q(x)(t)(z) the case decides the integral at once.
//
// THE SPLIT. Let F be a tower of transcendental monomials over C(x), and G = F(y_1, ..., y_k) with
// y_i^{n_i} = R_i in F*. Trager App. A.1 (printed p.289, Trager/images/Appendix/page_286.png) states for
// "any differential field" F that g = sum_e g_e*y^e, g_e in F, is integrable iff each term g_e*y^e is,
// and that a term lives in a simple radical extension of F. The splits already in the repo need F = K(x)
// (integrate_radical_compositum_isotypic.go) or one monomial (integrate_compositum_monomial_base.go).
//
// INDEPENDENCE. Trager assumes [G : F] = prod n_i. It is decided here by Kummer theory (Lang, Algebra,
// Ch. VI, Theorem 8.1, pp.294-295) over F' = F*C', C' the algebraic closure of the constants, which
// contains every root of unity. Write R_i = c_i * prod_b b^{m_ib} over a base of pairwise coprime
// squarefree polynomials b, none of them constant. A squarefree polynomial over C stays squarefree over
// C', so y^e has a power prod_b b^{sum_i e_i*m_ib/n_i} up to a constant, and
//
//	y^e in F'  iff  sum_i e_i*m_ib/n_i is an integer for every b.
//
// [G*C' : F'] = prod n_i exactly when that holds for e = 0 only, and every e is tested (at most 64).
//
// SOUNDNESS OF A NEGATIVE. With full degree over F', G*C'/F' is a Galois extension with group
// prod mu_{n_i}, and the group commutes with D, because an automorphism of an algebraic extension that
// fixes a differential field in characteristic 0 does. If f has an elementary integral, Liouville's
// theorem gives f = Dv + sum c_j*Du_j/u_j over G*C', and applying the projector
// (1/N)*sum_s chi_e(s)^-1 * s of the character e gives an expression of the same kind for g_e*y^e. So one
// term without an elementary integral proves that f has none. The term's own field is
// F(z) with z^L = Q' (below), a differential subfield of G containing the term, and by a trace from G to
// F(z) the term is elementary over G iff it is over F(z).
//
// SOUNDNESS OF AN ANSWER. The pieces are pushed back by z -> y^e/s, which satisfies z's relation
// identically in G, summed, and differentiated exactly in the original tower.
//
// SCOPE. handled = false, never a verdict, for everything else:
//   - at least one transcendental generator and two radicals, at least one of them below the top;
//   - no derivative or operand of a transcendental generator, and no radicand, involves a radical (a
//     nested radical, or exp(sqrt(x)) below a radical, is not split: F is then not a rational function
//     field over C, and the coprime base would have to be computed in another ring);
//   - no algebraic constants in the field, prod n_i <= 64;
//   - a proof only for constants that genericProofCoversBuilderConstants covers, because the
//     multiplicities above are those of indeterminate constants.

// radicalTowerSplit is a tower read as F(y_1, ..., y_k).
type radicalTowerSplit struct {
	field  *DifferentialField
	lower  []*Extension // the transcendental generators, in tower order
	gens   []radicalCompositumGenerator
	base   []*PolyMV // coprime, squarefree, each involving x or a transcendental generator
	mult   [][]int   // mult[i][b] is the exponent of base[b] in the radicand of gens[i]
	consts []*RationalFunc
}

const radicalTowerMaxDegree = 64

// newRadicalTowerSplit reads field as F(y_1, ..., y_k), F a tower with at least one transcendental
// generator, k >= 2, or returns nil.
func newRadicalTowerSplit(field *DifferentialField) *radicalTowerSplit {
	s := readRadicalSplit(field)
	if s == nil || len(s.lower) == 0 || len(s.gens) < 2 {
		return nil
	}
	return s
}

// readRadicalSplit reads field as F(y_1, ..., y_k) under the conditions of the file comment, F = K(x)
// itself included, with the radicals proved independent, or returns nil. Nothing in the independence
// test or in the soundness argument above uses a transcendental generator; the isotypic splits over
// K(x) use it for their verdicts (isotypic_independence_verdict.go).
func readRadicalSplit(field *DifferentialField) *radicalTowerSplit {
	if field == nil || field.DerivOp == nil || field.HasAlgebraicConstants() {
		return nil
	}
	s := &radicalTowerSplit{field: field}
	radical := map[string]bool{}
	degree := 1
	for _, ext := range field.Extensions {
		if ext == nil || ext.OpenDerivative || ext.Deriv == nil {
			return nil
		}
		if ext.Type != ExtensionAlgebraic {
			s.lower = append(s.lower, ext)
			continue
		}
		n, R, ok := pureRadicalGenerator(ext)
		if !ok || degree > radicalTowerMaxDegree/n {
			return nil
		}
		degree *= n
		radical[ext.Var] = true
		s.gens = append(s.gens, radicalCompositumGenerator{Var: ext.Var, N: n, R: R})
	}
	if len(s.gens) == 0 {
		return nil
	}
	for _, ext := range s.lower {
		if rationalFuncUsesAny(ext.Deriv, radical) || rationalFuncUsesAny(ext.Operand, radical) {
			return nil
		}
	}
	for _, g := range s.gens {
		if rationalFuncUsesAny(g.R, radical) {
			return nil
		}
	}
	if !s.factorRadicands() || !s.independent() {
		return nil
	}
	return s
}

// pureRadicalGenerator reports y^n = R for an algebraic generator y.
func pureRadicalGenerator(ext *Extension) (n int, R *RationalFunc, ok bool) {
	mp := ext.MinimalPoly
	if mp == nil || mp.Var != ext.Var || mp.Const == nil || mp.Const.IsZero() {
		return 0, nil, false
	}
	n = mp.Degree()
	if n < 2 || mp.Head == nil || mp.Head.Next != nil || mp.Head.Exp != n || mp.Head.Coeff == nil || !mp.Head.Coeff.Simplify().IsOne() {
		return 0, nil, false
	}
	return n, mp.Const.Neg().Simplify(), true
}

func rationalFuncUsesAny(r *RationalFunc, vars map[string]bool) bool {
	if r == nil {
		return false
	}
	for _, v := range collectRationalFuncVariables(r) {
		if vars[v] {
			return true
		}
	}
	return false
}

// isConstantPolynomial reports that p involves neither x nor a transcendental generator.
func (s *radicalTowerSplit) isConstantPolynomial(p *PolyMV) bool {
	for _, v := range collectPolyVariables(p) {
		if v == s.field.BaseVar || s.field.GetExtension(v) != nil {
			return false
		}
	}
	return true
}

// factorRadicands computes the coprime base and the multiplicities, and checks
// R_i = consts[i] * prod_b base[b]^mult[i][b] by exact division. false is a decline.
func (s *radicalTowerSplit) factorRadicands() bool {
	var base []*PolyMV
	for _, g := range s.gens {
		for _, p := range []*PolyMV{g.R.Num, g.R.Den} {
			if p.IsConstant() {
				continue
			}
			layers, decided, ok := squarefreeFactorsMVDecided(p)
			if !ok || !decided {
				return false
			}
			for _, q := range layers {
				if q == nil || q.IsConstant() {
					continue
				}
				if base, ok = addToSquareClassBase(base, q); !ok {
					return false
				}
			}
		}
	}
	// A base element in the parameters alone is a constant. One that involves x can still carry a
	// factor in the parameters; it only scales the constant below.
	for _, b := range base {
		if !s.isConstantPolynomial(b) {
			s.base = append(s.base, b)
		}
	}
	for _, g := range s.gens {
		num, den := g.R.Num, g.R.Den
		m := make([]int, len(s.base))
		for b, q := range s.base {
			var up, down int
			num, up = divideOutPolyMV(num, q)
			den, down = divideOutPolyMV(den, q)
			m[b] = up - down
		}
		if !s.isConstantPolynomial(num) || !s.isConstantPolynomial(den) {
			return false
		}
		s.mult = append(s.mult, m)
		s.consts = append(s.consts, NewRationalFunc(num, den).Simplify())
	}
	return true
}

// divideOutPolyMV removes every factor q from p.
func divideOutPolyMV(p, q *PolyMV) (*PolyMV, int) {
	count := 0
	for !p.IsConstant() {
		quo, err := PolyMVExactDiv(p, q)
		if err != nil || quo == nil || quo.IsZero() {
			break
		}
		p = quo
		count++
	}
	return p, count
}

// radicalOrder returns the least L with (y^e)^L in F.
func (s *radicalTowerSplit) radicalOrder(e []int) int {
	L := 1
	for i, g := range s.gens {
		L = intLCM(L, g.N/intGCD(e[i], g.N))
	}
	return L
}

// exponents returns the exponent of every base element in (y^e)^L.
func (s *radicalTowerSplit) exponents(e []int, L int) []int {
	out := make([]int, len(s.base))
	for i, g := range s.gens {
		for b := range s.base {
			out[b] += e[i] * L / g.N * s.mult[i][b]
		}
	}
	return out
}

// independent reports [G*C' : F'] = prod n_i.
func (s *radicalTowerSplit) independent() bool {
	moduli := s.moduli()
	total := 1
	for _, n := range moduli {
		total *= n
	}
	for idx := 1; idx < total; idx++ {
		e := expOfIndexRadical(idx, moduli)
		L := s.radicalOrder(e)
		constant := true
		for _, m := range s.exponents(e, L) {
			if m%L != 0 {
				constant = false
				break
			}
		}
		if constant {
			return false
		}
	}
	return true
}

func (s *radicalTowerSplit) moduli() []int {
	out := make([]int, len(s.gens))
	for i, g := range s.gens {
		out[i] = g.N
	}
	return out
}

// radicalTowerTerm is one term g_e*y^e in its own field.
type radicalTowerTerm struct {
	z        string
	L        int
	radicand *RationalFunc // z^L
	image    *RationalFunc // z in G
	integral *RationalFunc // the term over F(z)
}

// term writes g*y^e over F(z), z = y^e/prod_b b^{a_b} with 0 <= sum_i e_i*L*m_ib/n_i - L*a_b < L.
func (s *radicalTowerSplit) term(e []int, g *RationalFunc, z string) *radicalTowerTerm {
	L := s.radicalOrder(e)
	radicand, outside := rationalOne, rationalOne
	for i, gen := range s.gens {
		radicand = radicand.Mul(rationalFuncPow(s.consts[i], e[i]*L/gen.N))
	}
	for b, m := range s.exponents(e, L) {
		r := ((m % L) + L) % L
		a := (m - r) / L
		q := NewRationalFunc(s.base[b], polyOne)
		radicand = radicand.Mul(rationalFuncPow(q, r))
		if a >= 0 {
			outside = outside.Mul(rationalFuncPow(q, a))
		} else {
			outside = outside.Div(rationalFuncPow(q, -a))
		}
	}
	monomial := polyOne
	for i, gen := range s.gens {
		if e[i] > 0 {
			monomial = monomial.Mul(NewPolyMVTerm(gen.Var, e[i]))
		}
	}
	return &radicalTowerTerm{
		z: z, L: L, radicand: radicand.Simplify(),
		image:    NewRationalFunc(monomial, polyOne).Div(outside).Simplify(),
		integral: g.Mul(outside).Mul(NewRationalFunc(NewPolyVar(z), polyOne)).Simplify(),
	}
}

// componentField returns the tower that carries t alone: the transcendental generators the term
// needs, in their order, with z directly above the last one its radicand involves. A generator left out
// changes nothing: the smaller tower has the same constants and contains the term. t == nil asks
// for the tower of g alone.
func (s *radicalTowerSplit) componentField(t *radicalTowerTerm, g *RationalFunc) (*DifferentialField, error) {
	need := map[string]bool{}
	var mark func(r *RationalFunc)
	mark = func(r *RationalFunc) {
		if r == nil {
			return
		}
		for _, v := range collectRationalFuncVariables(r) {
			ext := s.field.GetExtension(v)
			if ext == nil || need[v] || ext.Type == ExtensionAlgebraic {
				continue
			}
			need[v] = true
			mark(ext.Deriv)
			mark(ext.Operand)
		}
	}
	mark(g)
	at := -1
	if t != nil {
		mark(t.radicand)
	}
	out := cloneDifferentialField(s.field)
	for _, ext := range s.field.Extensions {
		delete(out.DerivOp.VarDeriv, ext.Var)
	}
	out.Extensions = nil
	for _, ext := range s.lower {
		if !need[ext.Var] {
			continue
		}
		out.Extensions = append(out.Extensions, ext)
		out.DerivOp.VarDeriv[ext.Var] = ext.Deriv
		if t != nil && rationalFuncDependsOnVar(t.radicand, ext.Var) {
			at = len(out.Extensions) - 1
		}
	}
	if t == nil {
		return out, nil
	}
	Q, err := PolyMVToPolyOverFieldSafe(t.radicand.Num, s.field.BaseVar)
	if err != nil {
		return nil, err
	}
	if !t.radicand.Den.IsOne() {
		Q = scalePolyOverField(Q, NewRationalFunc(polyOne, t.radicand.Den))
	}
	minPoly := constructMinimalPolyNthRoot(t.z, Q, t.L)
	if minPoly == nil {
		return nil, fmt.Errorf("no minimal polynomial for %s", t.z)
	}
	if err := out.AddAlgebraicExtension(minPoly, t.z); err != nil {
		return nil, err
	}
	last := len(out.Extensions) - 1
	z := out.Extensions[last]
	exts := append([]*Extension{}, out.Extensions[:at+1]...)
	exts = append(exts, z)
	out.Extensions = append(exts, out.Extensions[at+1:last]...)
	return out, nil
}

// integrateIn integrates g over the tower F.
func integrateIn(g *RationalFunc, F *DifferentialField, tracer Tracer) *IntegrationResult {
	top := F.GetTopVariable()
	if top == "" {
		top = F.BaseVar
	}
	num, e1 := PolyMVToPolyOverFieldSafe(g.Num, top)
	den, e2 := PolyMVToPolyOverFieldSafe(g.Den, top)
	if e1 != nil || e2 != nil {
		return nil
	}
	res, err := Integrate(num, den, F, tracer)
	if err != nil {
		return nil
	}
	return res
}

// integrateRadicalTowerByComponents runs the split. handled is true only for an elementary integral
// that differentiates back exactly in the original tower, or for a proof.
func integrateRadicalTowerByComponents(fNum, fDen *PolyOverField, field *DifferentialField, tracer Tracer) (*IntegrationResult, bool) {
	if tracer == nil {
		tracer = NoOpTracer{}
	}
	s := newRadicalTowerSplit(field)
	if s == nil {
		return nil, false
	}
	f, err := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen)
	if err != nil || f == nil || f.IsZero() {
		return nil, false
	}
	coeffs, err := radicalAlgebraNormalForm(f.Num, f.Den, s.gens)
	if err != nil {
		return nil, false
	}
	support := make([]int, 0, len(coeffs))
	for idx, c := range coeffs {
		if c != nil && !c.IsZero() {
			support = append(support, idx)
		}
	}
	sort.Ints(support)
	if !s.splits(support) {
		return nil, false
	}
	inIntegrand, inDerivation, ok := residueCriterionBuilderConstants(fNum, fDen, field.DerivOp, field)
	provable := ok && genericProofCoversBuilderConstants(inIntegrand, inDerivation, field)

	tracer.PushSection("Radicals over a tower, one term at a time (Trager App. A.1)")
	defer tracer.PopSection()
	occupied := map[string]bool{}
	reserveFieldGeneratorNames(occupied, field)
	for _, v := range collectRationalFuncVariables(f) {
		occupied[v] = true
	}
	top := field.GetTopVariable()
	var pieces []*IntegrationResult
	undecided := false
	for _, idx := range support {
		e := expOfIndexRadical(idx, s.moduli())
		var t *radicalTowerTerm
		g, where := coeffs[idx], "the field below the radicals"
		if idx != 0 {
			t = s.term(e, g, nextIsotypicGeneratorName(len(field.Extensions), occupied))
			occupied[t.z] = true
			g, where = t.integral, fmt.Sprintf("%s^%d = %s", t.z, t.L, t.radicand)
		}
		F, err := s.componentField(t, g)
		if err != nil {
			return nil, false
		}
		tracer.AddStep("Term", fmt.Sprintf("exponents %v, %s", e, where), g.String())
		res := integrateIn(g, F, tracer)
		switch {
		case res == nil:
			undecided = true
		case res.IsElementary:
			piece := liftIntegrationResultAsConstant(res)
			if t != nil {
				if piece, err = pushForwardRadicalCompositumResult(res, t.z, t.image, top); err != nil {
					undecided = true
					continue
				}
			}
			pieces = append(pieces, piece)
		case strings.TrimSpace(res.NonElementaryReason) != "" && provable:
			return s.nonElementary(f, res, e, where), true
		default:
			undecided = true
		}
	}
	if undecided || len(pieces) == 0 {
		return nil, false
	}
	sum, err := sumIsotypicResults(pieces, top)
	if err != nil {
		return nil, false
	}
	ver := VerifyIntegrationResult(sum, fNum, fDen, field, &VerificationOptions{SkipNonElementary: true, SkipAlgebraic: false})
	if !ver.AcceptsUnskipped() {
		return nil, false
	}
	sum.CertifiedInFunctionField = true
	return sum, true
}

// splits reports that the split changes the problem. A single term in the top radical alone already
// lies in F(y_k), which is the tower itself with nothing merged; so does a constant term plus
// such terms when every other radical is unused.
func (s *radicalTowerSplit) splits(support []int) bool {
	moduli := s.moduli()
	used := 0
	for i := range s.gens {
		for _, idx := range support {
			if expOfIndexRadical(idx, moduli)[i] != 0 {
				used++
				break
			}
		}
	}
	return used >= 2
}

// nonElementary transfers the proof for one term to the integrand.
func (s *radicalTowerSplit) nonElementary(f *RationalFunc, res *IntegrationResult, e []int, where string) *IntegrationResult {
	return &IntegrationResult{
		RationalPartNum:   NewPolyOverFieldZero(),
		RationalPartDen:   NewPolyOverFieldConst(rationalOne),
		IsElementary:      false,
		NonElementaryPart: f,
		NonElementaryReason: fmt.Sprintf("Trager App. A.1: the radicals are independent over the tower below them (Lang, Ch. VI, Thm 8.1), "+
			"so the integral is elementary only if the integral of each term is; the term with exponents %v, over %s, has none: %s", e, where, res.NonElementaryReason),
		TrigArg:          res.TrigArg,
		VarSubstitutions: res.VarSubstitutions,
	}
}
