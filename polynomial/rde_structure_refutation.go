package polynomial

import (
	"math/big"
	"sort"
	"strconv"
	"strings"
)

// Structure-theorem refutation of the parametric logarithmic derivative problem
// (Ferratica-jxnaf).
//
// Source: Bronstein, Symbolic Integration I (2nd ed.). Sect. 7.3, p.251: "the structure theorems
// of Chap. 9 provide a complete solution to this problem whenever they are applicable. In fact
// they provide the only known complete solution"; p.253: "it is preferable to use the structure
// theorems if Lemma 7.3.1 fails". Theorem 9.3.1 (Risch), p.283: let C be a field, x transcendental
// over C, and (K, D) an elementary extension of (C(x), d/dx) with Const(K) = C,
// K = C(x)(t_1, ..., t_n). If v in K and u in K* satisfy Dv = Du/u, then there are r_i in Q with
//
//	v + sum_{i in L} r_i t_i + sum_{i in E} r_i a_i  in  C,
//
// where L and E are the logarithms and the exponentials t_i = exp(a_i) of the tower ((9.6),
// (9.7), p.282).
//
// Use. Suppose alpha = sum_j m_j*eta_j + Dz/z with m_j in Z and z in K*, and alpha and every
// eta_j are derivatives of elements of K (alpha = D(v_0), eta_j = D(v_j)). Then
// v = v_0 - sum m_j v_j is in K with Dv = Dz/z, and differentiating the conclusion of the theorem
// gives
//
//	alpha  in  span_Q{ eta_j } + span_Q{ Dt_i (i in L), Dt_i/t_i (i in E) }.
//
// So alpha OUTSIDE that Q-span proves there is no solution. Alpha inside it decides nothing: the
// theorem yields rational r_i, and nothing here tests that the m_j are integers.
//
// "A derivative of an element of K" is established by the sufficient exact test
// f in span_C{ 1 = Dx, Dt_i (i in L), Dt_i/t_i = Da_i (i in E), ... }; a C-combination of derivatives is
// a derivative. The list also holds the derivatives of the arctangents, of the operands of the tangents, of
// the radicals, and of the operand of every exponential and tangent of the whole problem that lies in K:
// the exponential above K is where such an alpha comes from. When the test fails nothing is decided.
//
// Tangents and arctangents (Theorem 9.3.2(i), p.288): K a REAL elementary extension of C(x), that is, with
// tangents and arctangents among the t_i, and sqrt(-1) not in K. The conclusion is the same: the tangents
// and arctangents do not enter the sum.
//
// Radicals. "Elementary" allows algebraic t_i (Definition 5.1.3), and only the transcendental ones are
// in L and E. When the radicals are certified to generate a FIELD over K0 = Q(params)(x, the monomials)
// (RadicalTowerIsCertifiedField), the products of their powers below their indices are a K0-basis of K.
// Every element is written in that basis with denominators in K0 (canonicalOverFunctions), and an identity
// holds iff it holds for the coefficient of each basis product, exactly as for monomials in independent
// symbols. Const(K) can then be larger than C, algebraic over it (sqrt(2*x)/sqrt(x)); the theorem is
// applied with that field of constants, over which x and the t_i are still transcendental, and its
// conclusion is the same relation with rational r_i.
//
// Hypotheses, each checked here; any failure declines (returns false):
//
//   - every generator of K above x is a logarithm, an exponential, a tangent, an arctangent (arcsine, ...)
//     or a radical recorded as such in the tower, with the record re-verified by exact differentiation
//     (Dt = Da/a, Dt/t = Da, Dt/(t^2+1) = Da, ...) and its operand in the field below the generator.
//     Other primitives, other algebraic and nonlinear generators decline.
//   - with a tangent or an arctangent, sqrt(-1) is not in K (sqrtMinusOneExcluded).
//   - the problem has no algebraic constant.
//   - constants. The declared free parameters (ParameterRegistry, DifferentialField.FreeParameters)
//     are indeterminates, algebraically independent over Q. Every other constant symbol is a
//     number the builder named (log 2, log c, pi, exp(1), ...), and NOTHING is assumed about
//     those: log 6 = log 2 + log 3 makes log 3 = 1*log 2 + D(6^x/2^x)/(6^x/2^x) solvable although
//     the symbols look independent, and exp(log a + log 2) is 2*a, so a builder constant can even
//     be an algebraic function of a parameter. Writing kappa for those symbols:
//       * the Q-span refutation uses only equations free of kappa. Over the common denominator
//         the relation alpha = sum r_j b_j is an identity of polynomials in x and the t_i with
//         coefficients in Q[parameters, kappa], and x, t_i are transcendental over the constants,
//         so it holds monomial by monomial in x, t_i. An equation in which no kappa occurs is an
//         identity in Q[parameters] with rational r_j, so it splits again by monomial in the
//         parameters into linear equations over Q. An inconsistent set of those refutes,
//         whatever the kappa are.
//       * "nonzero" is claimed only for a polynomial that has, at some monomial in x and the
//         t_i, a nonzero coefficient free of kappa (a nonzero polynomial in the parameters).
//       * the "is a derivative" test is a formal identity target = sum c_i*basis_i; it specializes
//         to the true constants when no denominator vanishes there, so every denominator involved
//         (of the elements and of the c_i) must be nonzero in that sense.
//     With no parameter registry every constant is a kappa and the refuter can only decline more.
//   - the derivation of k has no non-constant symbol outside the tower.
//   - Const(K) = C and the transcendence of the t_i are the tower's own invariants (each
//     generator was adjoined as a monomial).
//
// Why. The RUBI 3.5 row log(c*x^n)^(-1+q)*(a*x^m+b*log(c*x^n)^q)^p/x asks, over
// K = C(x)(log x, x^n, log L, L^q) with L = log c + n*log x and eta = m/x:
// is -q*p*n/(x*L) = j*eta + Dz/z (RdeSpecialDenomExp), and is -p*m/x = j*eta + Dz/z
// (RdeBoundDegreeExp)? The descent of parametricLogDerivativeWitness ends in C(x)(log x) with the
// eta q*n/(x*L) of L^q, which is not a derivative there, and the residue test skips the pole both
// share. Both answers are no (the 1/(x*L) component needs -p*q in Q + Q*q; the 1/x component needs
// -(p+j)*m in Q + Q*n), and with them undecided the Chapter 6 driver fell through to the historic
// predicted-denominator search: 83-95 s in SPDE, against 3 s once they are decided.

// rdeStructureMaxTerms bounds the dense size of an element handed to the span tests. CLAUDE.md §7
// override: the tests are valid at any size, but they multiply every numerator by the other
// denominators; above the cap the refuter declines (never a verdict).
const rdeStructureMaxTerms = 1 << 12

// rdeStructureTower is the elementary tower K = C(x)(t_1..t_n) of a coefficient field, as Theorems
// 9.3.1 and 9.3.2 need it.
type rdeStructureTower struct {
	vars   map[string]bool // x and the generators
	params map[string]bool // the declared free parameters: independent over Q
	qBasis []*RationalFunc // Dt_i for the logarithms, Dt_i/t_i for the exponentials
	dBasis []*RationalFunc // 1 = Dx, qBasis and other known derivatives of elements of K
}

// structureForm is r in the form the span tests read: canonical over the radicals, when it has any.
func (k *rdeCoeffField) structureForm(r *RationalFunc) *RationalFunc {
	if c, ok := k.canonicalOverFunctions(r); ok {
		return c.Simplify()
	}
	return r.Simplify()
}

// structureGeneratorData checks the record of a generator t of an elementary tower against its derivative.
// q is its entry in the sum of Theorem 9.3.1 (Dt for a logarithm, Dt/t for an exponential), nil for a tangent
// or an arctangent, and d a derivative of an element of k(t).
func (k *rdeCoeffField) structureGeneratorData(ext *Extension, info *MonomialInfo, a, da, dt *RationalFunc) (q, d *RationalFunc, ok bool) {
	vanishes := func(r *RationalFunc) bool { return k.structureForm(r).IsZero() }
	t := NewRationalFunc(NewPolyVar(ext.Var), polyOne)
	switch ext.Type {
	case ExtensionLog: // Dt = Da/a
		if info.Type == MonomialTypePrimitive && vanishes(dt.Mul(a).Sub(da)) {
			q = k.structureForm(dt)
			return q, q, true
		}
	case ExtensionExp: // Dt/t = Da
		lambda := dt.Div(t).Simplify()
		if info.Type == MonomialTypeHyperexponential && vanishes(da.Sub(lambda)) {
			q = k.structureForm(lambda)
			return q, q, true
		}
	case ExtensionTan: // Dt/(t^2+1) = Da
		if rdeIsTangent(info) && k.sqrtMinusOneExcluded() && vanishes(dt.Sub(t.Mul(t).Add(rationalOne).Mul(da))) {
			return nil, k.structureForm(da), true
		}
	case ExtensionArctan, ExtensionArccot, ExtensionArcsin, ExtensionArccos, ExtensionArcsec, ExtensionArccsc:
		// +-Dt = Du/(u^2+1) with u in k: u = a for the arctangent and arccotangent. For the arcsine and
		// arccosine s = Da/Dt has s^2 = 1-a^2 and u = a/s; for the arcsecant and arccosecant
		// s = Da/(a*Dt) has s^2 = a^2-1 and u = s.
		if info.Type != MonomialTypePrimitive || !k.sqrtMinusOneExcluded() || da.IsZero() {
			return nil, nil, false
		}
		square, dt2, da2 := a.Mul(a), dt.Mul(dt), da.Mul(da)
		var residual *RationalFunc
		switch ext.Type {
		case ExtensionArcsin, ExtensionArccos:
			residual = dt2.Mul(rationalOne.Sub(square)).Sub(da2)
		case ExtensionArcsec, ExtensionArccsc:
			residual = dt2.Mul(square).Mul(square.Sub(rationalOne)).Sub(da2)
		default:
			residual = dt2.Mul(square.Add(rationalOne).Mul(square.Add(rationalOne))).Sub(da2)
		}
		if vanishes(residual) {
			return nil, k.structureForm(dt), true
		}
	}
	return nil, nil, false
}

func (k *rdeCoeffField) extensionRecord(v string) *Extension {
	for _, fld := range []*DifferentialField{k.field, k.rootField} {
		if fld == nil {
			continue
		}
		if ext := fld.GetExtension(v); ext != nil {
			return ext
		}
	}
	return nil
}

// structureTower returns the tower of k when every generator is a verified elementary generator over the
// ones below it, and nil otherwise.
func (k *rdeCoeffField) structureTower() *rdeStructureTower {
	if k.structTried {
		return k.structTower
	}
	k.structTried = true
	if k.constant || k.base || k.top == "" || k.D == nil || k.algebraicField() != nil {
		return nil
	}
	type generator struct {
		name    string
		operand *RationalFunc
	}
	var gens []generator
	var qBasis, dBasis []*RationalFunc
	hasRadical := false
	level := k
	for !level.base {
		if level.constant || level.top == "" || level.D == nil {
			return nil
		}
		ext := k.extensionRecord(level.top)
		dt := level.D.VarDeriv[level.top]
		if ext == nil || dt == nil || dt.IsZero() {
			return nil
		}
		if ext.Type == ExtensionAlgebraic {
			sub, _, err := newRDECoeffField(level.D, level.field, level.top, level.depth+1)
			if err != nil || sub == nil {
				return nil
			}
			hasRadical = true
			gens = append(gens, generator{name: level.top})
			dBasis = append(dBasis, k.structureForm(dt))
			level = sub
			continue
		}
		sub, info, ok := level.sub()
		if !ok || info == nil || ext.OpenDerivative || ext.Operand == nil || ext.Operand.IsZero() {
			return nil
		}
		da := level.D.DerivRationalFunc(ext.Operand)
		if da == nil {
			return nil
		}
		q, d, ok := k.structureGeneratorData(ext, info, ext.Operand, da, dt)
		if !ok {
			return nil
		}
		if q != nil {
			qBasis = append(qBasis, q)
		}
		dBasis = append(dBasis, d)
		gens = append(gens, generator{name: level.top, operand: ext.Operand})
		level = sub
	}
	if hasRadical && !RadicalTowerIsCertifiedField(k.towerThroughTop()) {
		return nil
	}
	x := level.top
	if x == "" || level.D == nil || level.D.VarDeriv[x] == nil || !level.D.VarDeriv[x].IsOne() {
		return nil
	}
	tw := &rdeStructureTower{vars: map[string]bool{x: true}}
	for _, g := range gens {
		tw.vars[g.name] = true
	}
	// The tower must be all of k: a non-constant symbol of k's derivation outside it would be a
	// generator the theorem's sums do not range over.
	for v, dv := range k.D.VarDeriv {
		if dv != nil && !dv.IsZero() && !tw.vars[v] {
			return nil
		}
	}
	tw.params = map[string]bool{}
	for _, fld := range []*DifferentialField{k.field, k.rootField} {
		if fld == nil {
			continue
		}
		for _, p := range fld.FreeParameters.Declared() {
			if !tw.vars[p] && k.structureSymbolIsConstant(p) {
				tw.params[p] = true
			}
		}
	}
	// Each operand lies in the field below its generator: its symbols are lower generators, x, or
	// transcendental constants. gens is ordered from the top down.
	above := map[string]bool{}
	for _, g := range gens {
		above[g.name] = true
		if g.operand == nil {
			continue // a radical: its radicand lies below it (collectNestedRadicalGens)
		}
		for _, v := range rdeSortedVariables(g.operand) {
			if above[v] {
				return nil
			}
		}
		if !k.structureElementInTower(tw, g.operand) {
			return nil
		}
	}
	for _, b := range qBasis {
		if !k.structureElementInTower(tw, b) || !rdeProvablyNonzero(b.Den, tw.vars, tw.params) {
			return nil
		}
	}
	tw.qBasis = qBasis
	tw.dBasis = []*RationalFunc{rationalOne}
	for _, b := range append(dBasis, k.operandDerivativesAbove(tw)...) {
		if k.structureElementInTower(tw, b) && rdeProvablyNonzero(b.Den, tw.vars, tw.params) {
			tw.dBasis = append(tw.dBasis, b)
		}
	}
	k.structTower = tw
	return tw
}

// operandDerivativesAbove lists Da for the operands a in K of the exponentials and tangents of the problem
// that are not generators of K.
func (k *rdeCoeffField) operandDerivativesAbove(tw *rdeStructureTower) []*RationalFunc {
	if k.rootField == nil {
		return nil
	}
	var out []*RationalFunc
	for _, ext := range k.rootField.Extensions {
		if ext == nil || tw.vars[ext.Var] || ext.Operand == nil || (ext.Type != ExtensionExp && ext.Type != ExtensionTan) {
			continue
		}
		inK := true
		for _, v := range rdeSortedVariables(ext.Operand) {
			inK = inK && (tw.vars[v] || k.structureSymbolIsConstant(v))
		}
		if !inK {
			continue
		}
		if da := k.structureForm(k.D.DerivRationalFunc(ext.Operand)); !da.IsZero() {
			out = append(out, da)
		}
	}
	return out
}

// structureElementInTower reports that r is an element of C(x)(t_1..t_n) written in symbols the
// span tests may read as independent: generators of the tower, x, and transcendental constants.
func (k *rdeCoeffField) structureElementInTower(tw *rdeStructureTower, r *RationalFunc) bool {
	if r == nil || r.Den == nil || r.Den.IsZero() {
		return false
	}
	for _, v := range rdeSortedVariables(r) {
		if tw.vars[v] {
			continue
		}
		if !k.varIsTranscendental(v) {
			return false
		}
		// Not a generator of k: it must be a constant of the whole problem. A generator above k
		// (nonzero derivative in the root derivation) is not an element of k.
		if !k.structureSymbolIsConstant(v) {
			return false
		}
	}
	return rdeStructureTermCount(r) <= rdeStructureMaxTerms
}

// structureSymbolIsConstant reports that v has zero derivative in k and in the whole problem.
func (k *rdeCoeffField) structureSymbolIsConstant(v string) bool {
	for _, D := range []*DiffOperator{k.rootD, k.D} {
		if D == nil {
			continue
		}
		if dv, ok := D.VarDeriv[v]; ok && dv != nil && !dv.IsZero() {
			return false
		}
	}
	return true
}

// rdePolyMVAsRat returns the rational number p is, when it is one.
func rdePolyMVAsRat(p *PolyMV) (*big.Rat, bool) {
	if p == nil || p.IsZero() {
		return new(big.Rat), true
	}
	if !p.IsConstant() || p.Const == nil {
		return nil, false
	}
	return p.Const, true
}

// rdePolyOnlyIn reports that every symbol of p is in set.
func rdePolyOnlyIn(p *PolyMV, set map[string]bool) bool {
	for _, v := range collectPolyVariables(p) {
		if !set[v] {
			return false
		}
	}
	return true
}

// rdeProvablyNonzero returns true only when p is nonzero whatever the builder constants are:
// regrouped by monomial in vars (x and the generators, transcendental over the constants), one
// coefficient is a nonzero polynomial in the declared parameters alone.
func rdeProvablyNonzero(p *PolyMV, vars, params map[string]bool) bool {
	if p == nil || p.IsZero() {
		return false
	}
	for _, c := range rdeCoefficientsByMonomial(p, vars) {
		if c != nil && !c.IsZero() && rdePolyOnlyIn(c, params) {
			return true
		}
	}
	return false
}

func rdeStructureTermCount(r *RationalFunc) int {
	return len(polyMVToDense(r.Num)) + len(polyMVToDense(r.Den))
}

// rdeStructureSpanWithinBudget bounds the work of the span tests, which put the elements over
// the PRODUCT of their denominators: the product of the denominators' term counts times the
// largest numerator must stay within rdeStructureMaxTerms^2 / 2^8 dense terms. Above it the
// refuter declines (same §7 override as rdeStructureMaxTerms).
func rdeStructureSpanWithinBudget(elems []*RationalFunc) bool {
	const budget = rdeStructureMaxTerms * rdeStructureMaxTerms >> 8
	product, maxNum := 1, 1
	for _, e := range elems {
		if n := len(polyMVToDense(e.Num)); n > maxNum {
			maxNum = n
		}
		if d := len(polyMVToDense(e.Den)); d > 1 {
			product *= d
		}
		if product > budget {
			return false
		}
	}
	return product*maxNum <= budget
}

// structureRefutesLogDerivative returns true only when Theorem 9.3.1 PROVES that
// alpha = sum_j m_j*eta_j + Dz/z has no solution with m_j in Z and z in k* (with no eta_j the
// question is alpha = Dz/z). false means "not decided here". See the file comment for the
// argument and the hypotheses.
func (k *rdeCoeffField) structureRefutesLogDerivative(alpha *RationalFunc, etas ...*RationalFunc) bool {
	if k == nil || alpha == nil {
		return false
	}
	tw := k.structureTower()
	if tw == nil {
		return false
	}
	alpha = k.structureForm(alpha)
	if alpha.IsZero() {
		return false
	}
	elems := []*RationalFunc{alpha}
	for _, e := range etas {
		if e == nil {
			continue
		}
		if e = k.structureForm(e); !e.IsZero() {
			elems = append(elems, e)
		}
	}
	for _, e := range elems {
		if !k.structureElementInTower(tw, e) || !rdeProvablyNonzero(e.Den, tw.vars, tw.params) {
			return false
		}
	}
	span := append(append([]*RationalFunc{}, elems[1:]...), tw.qBasis...)
	if !rdeStructureSpanWithinBudget(append([]*RationalFunc{alpha, rationalOne}, span...)) {
		return false
	}
	if !rdeQSpanRefutedOnRationalRows(alpha, span, tw.vars, tw.params) {
		return false
	}
	// The theorem needs v in K: alpha and every eta_j must be derivatives of elements of K.
	for _, e := range elems {
		if !rdeConstantSpanContains(e, tw.dBasis, tw.vars, tw.params) {
			return false
		}
	}
	return true
}

// rdeQSpanRefutedOnRationalRows returns true only when target = sum_j r_j*basis_j has no solution
// with r_j in Q, PROVED from the equations in which no builder constant occurs. Over the common
// denominator prod den_i the relation is an identity of polynomials in vars with constant
// coefficients, and holds monomial by monomial in vars. Where every coefficient of such an
// equation is a polynomial in the declared parameters alone, it is an identity in Q[params] with
// rational r_j and splits by monomial in params into linear equations over Q. Those equations may
// force some r_j to a value; the value is substituted into the remaining equations, which can
// free them of builder constants in turn (for the jxnaf row the top power of log x forces three
// r_j to 0 and only then is the deciding equation free of log c). An inconsistent set refutes; a
// consistent one decides nothing.
func rdeQSpanRefutedOnRationalRows(target *RationalFunc, basis []*RationalFunc, vars, params map[string]bool) bool {
	if target == nil {
		return false
	}
	elems := append(append([]*RationalFunc{}, basis...), target)
	for i, e := range elems {
		if e == nil || e.Den == nil || e.Den.IsZero() {
			return false
		}
		elems[i] = e.Simplify()
	}
	n := len(basis)
	if elems[n].IsZero() {
		return false
	}
	columns := make([]map[string]*PolyMV, len(elems))
	keySet := map[string]bool{}
	for i, e := range elems {
		num := e.Num
		for j, other := range elems {
			if j != i {
				num = num.Mul(other.Den)
			}
		}
		columns[i] = rdeCoefficientsByMonomial(num, vars)
		for key := range columns[i] {
			keySet[key] = true
		}
	}
	keys := make([]string, 0, len(keySet))
	for key := range keySet {
		keys = append(keys, key)
	}
	sort.Strings(keys)
	forced := map[int]*big.Rat{} // r_j proved to have this value in every solution
	for {
		var rows [][]*big.Rat
		for j, v := range forced {
			row := rdeZeroRatRow(n + 1)
			row[j].SetInt64(1)
			row[n].Set(v)
			rows = append(rows, row)
		}
		for _, key := range keys {
			rows = append(rows, rdeRationalRowsOfEquation(columns, key, n, forced, params)...)
		}
		inconsistent, nowForced := rdeReduceRationalSystem(rows, n)
		if inconsistent {
			return true
		}
		if len(nowForced) <= len(forced) {
			return false
		}
		forced = nowForced
	}
}

func rdeZeroRatRow(n int) []*big.Rat {
	row := make([]*big.Rat, n)
	for i := range row {
		row[i] = new(big.Rat)
	}
	return row
}

// rdeRationalRowsOfEquation returns the linear equations over Q that the equation at one monomial
// in vars yields: with the forced r_j substituted, it must contain declared parameters only, and
// is then split by monomial in them. nil when a builder constant remains. Each row is
// (coefficient of r_0, ..., r_{n-1} | right-hand side).
func rdeRationalRowsOfEquation(columns []map[string]*PolyMV, key string, n int, forced map[int]*big.Rat, params map[string]bool) [][]*big.Rat {
	coeffs := make([]*PolyMV, n+1)
	rhs := columns[n][key]
	if rhs == nil {
		rhs = NewPolyZero()
	}
	for j := 0; j < n; j++ {
		c := columns[j][key]
		if c == nil || c.IsZero() {
			continue
		}
		if v, ok := forced[j]; ok {
			rhs = rhs.Add(c.Mul(NewPolyConst(new(big.Rat).Neg(v))))
			continue
		}
		coeffs[j] = c
	}
	coeffs[n] = rhs
	split := make([]map[string]*PolyMV, n+1)
	subKeys := map[string]bool{}
	for i, c := range coeffs {
		if c == nil || c.IsZero() {
			continue
		}
		if !rdePolyOnlyIn(c, params) {
			return nil
		}
		split[i] = rdeCoefficientsByMonomial(c, params)
		for sk := range split[i] {
			subKeys[sk] = true
		}
	}
	ordered := make([]string, 0, len(subKeys))
	for sk := range subKeys {
		ordered = append(ordered, sk)
	}
	sort.Strings(ordered)
	var rows [][]*big.Rat
	for _, sk := range ordered {
		row := rdeZeroRatRow(n + 1)
		for i := range coeffs {
			q, ok := rdePolyMVAsRat(split[i][sk])
			if !ok {
				return nil
			}
			row[i].Set(q)
		}
		rows = append(rows, row)
	}
	return rows
}

// rdeReduceRationalSystem brings the augmented system (n unknowns) to reduced row echelon form.
// It reports an inconsistency (a row 0 = nonzero), and otherwise the unknowns that have the same
// value in every solution: the pivots whose row has no other unknown.
func rdeReduceRationalSystem(rows [][]*big.Rat, n int) (bool, map[int]*big.Rat) {
	rank := 0
	pivotCol := []int{}
	for c := 0; c < n && rank < len(rows); c++ {
		pivot := -1
		for i := rank; i < len(rows); i++ {
			if rows[i][c].Sign() != 0 {
				pivot = i
				break
			}
		}
		if pivot < 0 {
			continue
		}
		rows[rank], rows[pivot] = rows[pivot], rows[rank]
		inv := new(big.Rat).Inv(rows[rank][c])
		for j := c; j <= n; j++ {
			rows[rank][j] = new(big.Rat).Mul(rows[rank][j], inv)
		}
		for i := range rows {
			if i == rank || rows[i][c].Sign() == 0 {
				continue
			}
			factor := new(big.Rat).Set(rows[i][c])
			for j := c; j <= n; j++ {
				rows[i][j] = new(big.Rat).Sub(rows[i][j], new(big.Rat).Mul(factor, rows[rank][j]))
			}
		}
		pivotCol = append(pivotCol, c)
		rank++
	}
	for i := rank; i < len(rows); i++ {
		if rows[i][n].Sign() != 0 {
			return true, nil
		}
	}
	forced := map[int]*big.Rat{}
	for r, c := range pivotCol {
		alone := true
		for j := 0; j < n; j++ {
			if j != c && rows[r][j].Sign() != 0 {
				alone = false
				break
			}
		}
		if alone {
			forced[c] = new(big.Rat).Set(rows[r][n])
		}
	}
	return false, forced
}

// rdeConstantSpanContains returns true only when target = sum_i c_i*basis_i for some c_i in
// C = Q(constants), where vars are the symbols that are NOT constants (x and the tower
// generators), read as independent indeterminates over C. Over the common denominator every
// element is a polynomial in vars with coefficients in Q[constants], and the identity holds iff it
// holds coefficient by coefficient: a linear system over C. A solution is an identity of rational
// functions in ALL the symbols; it holds for the true constants when no denominator of a c_i
// vanishes there, which is required of each through rdeProvablyNonzero (the caller has checked
// the denominators of target and basis the same way). The free unknowns are set to 0.
func rdeConstantSpanContains(target *RationalFunc, basis []*RationalFunc, vars, params map[string]bool) bool {
	if target == nil || target.Den == nil || target.Den.IsZero() {
		return false
	}
	elems := append(append([]*RationalFunc{}, basis...), target)
	for i, e := range elems {
		if e == nil || e.Den == nil || e.Den.IsZero() {
			return false
		}
		elems[i] = e.Simplify()
	}
	n := len(basis)
	if elems[n].IsZero() {
		return true
	}
	// Numerators over the common denominator prod den_i, split by monomial in vars.
	columns := make([]map[string]*PolyMV, len(elems))
	keySet := map[string]bool{}
	for i, e := range elems {
		num := e.Num
		for j, other := range elems {
			if j != i {
				num = num.Mul(other.Den)
			}
		}
		columns[i] = rdeCoefficientsByMonomial(num, vars)
		for key := range columns[i] {
			keySet[key] = true
		}
	}
	keys := make([]string, 0, len(keySet))
	for key := range keySet {
		keys = append(keys, key)
	}
	sort.Strings(keys)
	// Row per monomial: sum_i c_i*[monomial]basis_i = [monomial]target.
	rows := make([][]*RationalFunc, len(keys))
	for r, key := range keys {
		row := make([]*RationalFunc, n+1)
		for i := range elems {
			row[i] = rationalZero
			if c := columns[i][key]; c != nil && !c.IsZero() {
				row[i] = NewRationalFunc(c, polyOne)
			}
		}
		rows[r] = row
	}
	rank := 0
	var pivotRows []int
	for c := 0; c < n && rank < len(rows); c++ {
		pivot := -1
		for i := rank; i < len(rows); i++ {
			if !rows[i][c].IsZero() {
				pivot = i
				break
			}
		}
		if pivot < 0 {
			continue
		}
		rows[rank], rows[pivot] = rows[pivot], rows[rank]
		inv := rows[rank][c].Inv()
		for j := c; j <= n; j++ {
			rows[rank][j] = rows[rank][j].Mul(inv).Simplify()
		}
		for i := range rows {
			if i == rank || rows[i][c].IsZero() {
				continue
			}
			factor := rows[i][c]
			for j := c; j <= n; j++ {
				rows[i][j] = rows[i][j].Sub(factor.Mul(rows[rank][j])).Simplify()
			}
		}
		pivotRows = append(pivotRows, rank)
		rank++
	}
	// Consistent iff no row reads 0 = nonzero. The rows from rank on have zero left-hand sides.
	for i := rank; i < len(rows); i++ {
		if !rows[i][n].IsZero() {
			return false
		}
	}
	// The solution: c_pivot = right-hand side of its (fully reduced) row.
	for _, r := range pivotRows {
		if c := rows[r][n]; !c.IsZero() && !rdeProvablyNonzero(c.Den, vars, params) {
			return false
		}
	}
	return true
}

// rdeCoefficientsByMonomial regroups p as a polynomial in the symbols of vars and returns its
// coefficients, polynomials in the remaining symbols, keyed by the monomial in vars (names sorted,
// so the key does not depend on the nesting order of p).
func rdeCoefficientsByMonomial(p *PolyMV, vars map[string]bool) map[string]*PolyMV {
	acc := map[string]*PolyMV{}
	exps := map[string]int{}
	keyOf := func() string {
		names := make([]string, 0, len(exps))
		for v, e := range exps {
			if e != 0 {
				names = append(names, v)
			}
		}
		sort.Strings(names)
		var b strings.Builder
		for _, v := range names {
			b.WriteString(v)
			b.WriteByte('^')
			b.WriteString(strconv.Itoa(exps[v]))
			b.WriteByte(';')
		}
		return b.String()
	}
	add := func(term *PolyMV) {
		if term == nil || term.IsZero() {
			return
		}
		key := keyOf()
		if prev, ok := acc[key]; ok {
			acc[key] = prev.Add(term)
			return
		}
		acc[key] = term
	}
	var walk func(q, kept *PolyMV)
	walk = func(q, kept *PolyMV) {
		if q == nil || q.IsZero() {
			return
		}
		if q.Var == "" {
			add(kept.Mul(q))
			return
		}
		if q.Const != nil && q.Const.Sign() != 0 {
			add(kept.Mul(NewPolyConst(q.Const)))
		}
		for t := q.Head; t != nil; t = t.Next {
			if t.Coeff == nil || t.Coeff.IsZero() {
				continue
			}
			if vars[q.Var] {
				exps[q.Var] += t.Exp
				walk(t.Coeff, kept)
				exps[q.Var] -= t.Exp
				continue
			}
			walk(t.Coeff, kept.Mul(newPolyVarExp(q.Var, t.Exp)))
		}
	}
	walk(p, polyOne)
	for key, c := range acc {
		if c == nil || c.IsZero() {
			delete(acc, key)
		}
	}
	return acc
}
