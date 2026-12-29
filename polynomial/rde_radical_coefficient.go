package polynomial

import "fmt"

// Ferratica-a4ra7: Risch differential equations whose coefficient field contains a
// RADICAL generator y, y^r = P with P in the field k0 below y.
//
// Step A (norm descent, refutation only). Bronstein, Symbolic Integration I, Thm 3.2.4(ii), p.85:
// for a finite separable extension E/K the trace commutes with D and Tr(Da/a) = DN(a)/N(a). If
// alpha, eta_1..eta_s lie in k0 and alpha = sum m_i*eta_i + Dz/z with m_i in Z and z in k(y)*,
// taking the trace gives r*alpha = sum (r*m_i)*eta_i + Dw/w with w = N(z) in k0*. So if k0
// REFUTES r*alpha = sum m'_i*eta_i + Dw/w (integers unrestricted), the question is refuted in
// k(y). A positive answer in k0 proves nothing about k(y) and falls through to the existing code.
//
// Step B (basis split). With y^r = P, eta_y = Dy/y = DP/(r*P) is in k0, 1, y, ..., y^(r-1) is a
// k0-basis of k0(y), and D(u*y^j) = (Du + j*eta_y*u)*y^j. For f in k0 and g = sum g_j*y^j,
// Dv + f*v = g with v = sum v_j*y^j holds iff Dv_j + (f + j*eta_y)*v_j = g_j in k0 for every j.
// So the equation has no solution iff some component has none, and is solved iff all are.
// Bronstein p.214 says no algorithm is known for an RDE over a general nonconstant algebraic
// extension; this is only the radical case with f free of y (p.200 for the exponential
// recursion that asks the questions of step A).
//
// Both steps need [k0(y):k0] = r, that is, Y^r - P irreducible over k0. It is certified in one of two ways:
//
//   - r = 2 over k0 = C(x), C the constants: P has a squarefree factor of odd multiplicity and positive
//     degree in x (radicandHasOddFactorInX), which holds over every algebraic extension of Q(params);
//   - any r over any tower k0 without algebraic constants: the radicals of k0(y) define a field
//     (RadicalTowerIsCertifiedField, Lang VI Theorems 8.1 and 9.1).
//
// The equation is linear with coefficients in k0(y), so a solution over a larger constant field gives one
// over the constants of k0(y), and "no solution" does not depend on the constants chosen.

// rdeRadical is a certified radical generator y with y^r = P over the field below it.
type rdeRadical struct {
	sub     *rdeCoeffField  // k0, the coefficient field below y
	removed map[string]bool // y and every generator above it
	y       string
	r       int
	P       *RationalFunc // y^r = P, P in k0
	eta     *RationalFunc // Dy/y = DP/(r*P), in k0
}

// rdeRadicalGenerator recognises y as a certified radical over the field below it.
func rdeRadicalGenerator(D *DiffOperator, field *DifferentialField, y string, depth int) (*rdeRadical, bool) {
	if D == nil || field == nil || y == "" {
		return nil, false
	}
	ext := field.GetExtension(y)
	if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil {
		return nil, false
	}
	if dy := D.VarDeriv[y]; dy == nil || dy.IsZero() {
		return nil, false
	}
	mp := normalizePolyOverFieldInput(ext.MinimalPoly)
	r := mp.Degree()
	if r < 2 {
		return nil, false
	}
	for t := mp.Head; t != nil; t = t.Next {
		if t.Coeff != nil && !t.Coeff.IsZero() && t.Exp != r {
			return nil, false
		}
	}
	lc := getCoeffAtDegree(mp, r)
	if lc == nil || lc.IsZero() || mp.Const == nil {
		return nil, false
	}
	P := mp.Const.Neg().Div(lc).Simplify()
	if P.IsZero() {
		return nil, false
	}
	sub, removed, err := newRDECoeffField(D, field, y, depth)
	if err != nil || sub == nil {
		return nil, false
	}
	for v := range removed {
		if rationalFuncDependsOnVar(P, v) {
			return nil, false
		}
	}
	// [k0(y):k0] = 2 iff P is not a square in k0 = C(x), C the constants. The test must hold for
	// the TRUE constant field, which can contain algebraic constants (i, sqrt(2), ...): there
	// -(x+1)^2 = (i*(x+1))^2 is a square although it is none in Q(x). radicandHasOddFactorInX is
	// a certificate that every algebraic extension of Q(params) keeps (see there); it needs P free
	// of algebraic constants.
	if !(r == 2 && sub.base && sub.pure(P) && radicandHasOddFactorInX(P, sub.top)) &&
		!RadicalTowerIsCertifiedField(fieldThroughGenerator(field, y)) {
		return nil, false
	}
	eta := D.DerivRationalFunc(P).Div(NewRationalFuncFromInt(r).Mul(P)).Simplify()
	yVar := NewRationalFunc(NewPolyVar(y), polyOne)
	diff := D.VarDeriv[y].Sub(eta.Mul(yVar)).Simplify()
	if !diff.IsZero() && !IsZeroInField(diff, field) {
		return nil, false
	}
	return &rdeRadical{sub: sub, removed: removed, y: y, r: r, P: P, eta: eta}, true
}

// fieldThroughGenerator is field without the generators above y. It shares everything else.
func fieldThroughGenerator(field *DifferentialField, y string) *DifferentialField {
	out := *field
	for i, ext := range field.Extensions {
		if ext != nil && ext.Var == y {
			out.Extensions = field.Extensions[: i+1 : i+1]
			break
		}
	}
	return &out
}

// radicandHasOddFactorInX reports, as a proof, that P in Q(params)(x) is not a square in C(x)
// for EVERY algebraic extension C of Q(params). Write P = S/Den^2 with S = Num*Den in
// Q[params, x]; P is a square iff S is. Let S = prod f_j^j be the multivariate squarefree
// decomposition (pairwise coprime, squarefree f_j). If some f_j with j odd has positive degree in
// x, it is squarefree and coprime to the other f_i in Q(params)[x] as well (Gauss's lemma: a
// repeated or common factor in Q(params)[x] gives one in Q[params][x] after taking primitive
// parts), and both properties survive the extension to C[x] (gcds do not depend on the field).
// So every irreducible factor of f_j in C[x] divides S exactly j times, an odd number, and S is
// not a square in C(x). The squarefree decomposition must be DECIDED (squarefreeFactorsMVDecided);
// a rational constant or a factor in the parameters alone proves nothing here (-1 = i^2 when
// i is in C; c = sqrt(c)^2 when sqrt(c) is).
func radicandHasOddFactorInX(P *RationalFunc, x string) bool {
	if P == nil || P.IsZero() || P.Num == nil || P.Den == nil || x == "" {
		return false
	}
	factors, decided, ok := squarefreeFactorsMVDecided(P.Num.Mul(P.Den))
	if !ok || !decided {
		return false
	}
	for j, f := range factors {
		if f != nil && (j+1)%2 == 1 && polyMVDegreeIn(f, x) > 0 {
			return true
		}
	}
	return false
}

// radicalTop returns the certified radical data when k's top generator is a radical over k0.
func (k *rdeCoeffField) radicalTop() (*rdeRadical, bool) {
	if k.constant || k.top == "" || k.field == nil {
		return nil, false
	}
	if !k.radTried {
		k.radTried = true
		if rad, ok := rdeRadicalGenerator(k.D, k.field, k.top, k.depth+1); ok {
			k.rad = rad
		}
	}
	return k.rad, k.rad != nil
}

// rdeSolveOverRadical solves Dv + f v = g over k0(y) by the basis split. handled=false means
// "not this case": the caller keeps its previous behaviour.
func rdeSolveOverRadical(f, g *RationalFunc, D *DiffOperator, field *DifferentialField, y string, depth int) (v *RationalFunc, dec rdeDecision, reason string, cert *NoSolutionCertificate, err error, handled bool) {
	rad, ok := rdeRadicalGenerator(D, field, y, depth)
	if !ok || f == nil || g == nil {
		return nil, rdeUndecided, "", nil, nil, false
	}
	for name := range rad.removed {
		if rationalFuncDependsOnVar(f, name) || (name != y && rationalFuncDependsOnVar(g, name)) {
			return nil, rdeUndecided, "", nil, nil, false
		}
	}
	comps, ok := rdeRadicalComponents(g, rad, field)
	if !ok {
		return nil, rdeUndecided, "", nil, nil, false
	}
	yVar := NewRationalFunc(NewPolyVar(y), polyOne)
	var firstReason string
	sol := rationalZero
	for j, gj := range comps {
		if gj.IsZero() {
			continue
		}
		fj := f.Add(NewRationalFuncFromInt(j).Mul(rad.eta)).Simplify()
		vj, d, rsn, inner, e := rad.sub.solveRDE(fj, gj)
		if e != nil {
			return nil, rdeUndecided, rsn, nil, e, true
		}
		switch d {
		case rdeDecidedNoSolution:
			c := newNoSolution("RischDE over a radical generator (basis split)",
				"D(u*y^j) = (Du + j*Dy/y*u)*y^j on the k0-basis 1, y, ..., y^(r-1) (Ferratica-a4ra7)",
				"%s^%d = %s; the coefficient of %s^%d forces Dv + (%s)v = %s, which has no solution in k0",
				y, rad.r, certValue(rad.P), y, j, certValue(fj), certValue(gj))
			return nil, rdeDecidedNoSolution, "", withInner(c, inner), nil, true
		case rdeUndecided:
			if firstReason == "" {
				firstReason = fmt.Sprintf("coefficient of %s^%d: Dv + (%v)v = %v in k0: %s", y, j, fj, gj, rsn)
			}
		default:
			term := vj
			for i := 0; i < j; i++ {
				term = term.Mul(yVar)
			}
			sol = sol.Add(term)
		}
	}
	if firstReason != "" {
		return nil, rdeUndecided, firstReason, nil, nil, true
	}
	sol = sol.Simplify()
	res := D.DerivRationalFunc(sol).Add(f.Mul(sol)).Sub(g).Simplify()
	if !res.IsZero() && !IsZeroInField(res, field) {
		return nil, rdeUndecided, "candidate from the basis split fails verification", nil, nil, true
	}
	return sol, rdeSolved, "", nil, nil, true
}

// rdeRadicalComponents writes g = sum g_j*y^j with g_j in k0, j < r. ok=false when g cannot be
// put in that form by the cheap rationalization of algebraic denominators.
func rdeRadicalComponents(g *RationalFunc, rad *rdeRadical, field *DifferentialField) ([]*RationalFunc, bool) {
	gr, ok := rationalizeAlgebraicDenominators(g, field)
	if !ok {
		// The canonical form: its denominator mentions no generator and its degree in y is below r.
		whole := &rdeCoeffField{D: field.DerivOp, field: field, rootField: field}
		if gr, ok = whole.canonicalOverFunctions(g); !ok {
			return nil, false
		}
	}
	gr, err := ReduceRationalFuncModuloField(gr, field)
	if err != nil || gr == nil {
		return nil, false
	}
	gr = gr.Simplify()
	if gr.Den != nil && polyMVDependsOnVar(gr.Den, rad.y) {
		return nil, false
	}
	num := convertPolyMVToPolyOverField(gr.Num, rad.y)
	if num.Degree() >= rad.r {
		return nil, false
	}
	den := NewRationalFunc(gr.Den, polyOne)
	yVar := NewRationalFunc(NewPolyVar(rad.y), polyOne)
	comps := make([]*RationalFunc, rad.r)
	check := rationalZero
	for j := 0; j < rad.r; j++ {
		cj := getCoeffAtDegree(num, j)
		if cj == nil || cj.IsZero() {
			comps[j] = rationalZero
			continue
		}
		gj := cj.Div(den).Simplify()
		if rationalFuncDependsOnVar(gj, rad.y) {
			return nil, false
		}
		comps[j] = gj
		term := gj
		for i := 0; i < j; i++ {
			term = term.Mul(yVar)
		}
		check = check.Add(term)
	}
	if d := check.Sub(g).Simplify(); !d.IsZero() && !IsZeroInField(d, field) {
		return nil, false
	}
	return comps, true
}
