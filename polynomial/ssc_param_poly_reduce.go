package polynomial

import (
	"fmt"
	"math"
	"math/big"
)

// The polynomial half of Bronstein's section 7.1 parametric Risch DE, as ParametricRischDESystemFor
// consumes it after the normal and special denominators have been cleared.
//
// Source images: Bronstein/Chapter 7/page_N.png, printed page N - 16.
//
//	p. 222  "dividing (7.5) by gcd(a, b) if needed, we can assume ... gcd(a, b) = 1"
//	p. 223  LinearConstraints: any solution satisfies M*c = 0 and aDq + bq = sum c_i q_i
//	p. 225  ConstantSystem: M has entries in k; reduce to constant coefficients
//	p. 226  "produce a constant homogeneous linear system for the c_i's"
//	pp. 227-229  degree bounds (base, primitive, hyperexponential)
//	pp. 230-231  Theorem 7.1.2 and ParSPDE, and the loop around it:
//
//	    "If the coefficients a and b of the new equation have a nontrivial gcd, we divide it by
//	    that gcd, obtaining an equation of type (7.5) and reapply the linear constraints
//	    algorithm ... if deg(a) > 0, we can use Theorem 7.1.2 and Lemma 7.1.1 to reduce the
//	    degree of the unknown polynomial. We can repeat this until deg(a) = 0 i.e. a in k*, at
//	    which point we divide the equation by a and we get an equation of type (7.7) with a = 1."
//
// ParSPDE returns abar = a (p. 231), so a single application never reaches deg(a) = 0; the
// earlier assembly applied it once and then refused whenever deg(a) > 0, which was every case
// that needed it. The loop below is the repetition the book prescribes. Each pass lowers the
// degree bound by deg(a) >= 1, so it ends once the bound goes negative or deg(a) = 0.

type sscMonomialKindT int

const (
	sscMonomialUnsupported sscMonomialKindT = iota
	sscMonomialPrimitive
	sscMonomialHyperexponential
)

// sscMonomialKind classifies t by its derivative: Dt in k is primitive (eta = Dt), Dt/t in k is
// hyperexponential (eta = Dt/t). Anything else is not handled by this assembly.
func sscMonomialKind(D *DiffOperator, t string) (sscMonomialKindT, *RationalFunc) {
	if D == nil || D.VarDeriv == nil {
		return sscMonomialUnsupported, nil
	}
	Dt, ok := D.VarDeriv[t]
	if !ok || Dt == nil {
		return sscMonomialUnsupported, nil
	}
	Dt = Dt.Simplify()
	if Dt.IsZero() {
		return sscMonomialUnsupported, nil
	}
	if !rationalFuncDependsOnVar(Dt, t) {
		return sscMonomialPrimitive, Dt
	}
	tRF := NewRationalFunc(NewPolyVar(t), polyOne).Simplify()
	eta := Dt.Div(tRF).Simplify()
	if !rationalFuncDependsOnVar(eta, t) {
		return sscMonomialHyperexponential, eta
	}
	return sscMonomialUnsupported, nil
}

// sscHasSimpleNormalPole reports whether f has a simple pole at a normal irreducible of k[t]:
// the multiplicity-one part of the normal part of its denominator. With dN = prod p_i^e_i and
// g = gcd(dN, dN'), dN/g = prod p_i and g/gcd(g, g') = prod_{e_i >= 2} p_i, so their quotient is
// prod_{e_i = 1} p_i.
func sscHasSimpleNormalPole(f *RationalFunc, D *DiffOperator, t string) (bool, error) {
	f = f.Simplify()
	if f.IsZero() {
		return false, nil
	}
	den := normalizePolyOverFieldInput(convertPolyMVToPolyOverField(f.Den, t))
	if den.IsZero() {
		return false, fmt.Errorf("f has a zero denominator")
	}
	if den.Degree() <= 0 {
		return false, nil
	}
	dN, _, err := SplitFactor(den, D)
	if err != nil {
		return false, fmt.Errorf("SplitFactor(denominator(f)): %w", err)
	}
	dN = normalizePolyOverFieldInput(dN)
	if dN.Degree() <= 0 {
		return false, nil
	}
	rad, g, err := sscRadicalAndCofactor(dN)
	if err != nil {
		return false, err
	}
	repeated, _, err := sscRadicalAndCofactor(g)
	if err != nil {
		return false, err
	}
	simple, rem, err := PolyDivide(rad, repeated)
	if err != nil {
		return false, err
	}
	if !normalizePolyOverFieldInput(rem).IsZero() {
		return false, fmt.Errorf("the repeated part of the normal denominator does not divide its radical")
	}
	return normalizePolyOverFieldInput(simple).Degree() > 0, nil
}

// sscRadicalAndCofactor returns (p / gcd(p, p'), gcd(p, p')) with the formal derivative in t.
// For a constant p it returns (1, 1).
func sscRadicalAndCofactor(p *PolyOverField) (*PolyOverField, *PolyOverField, error) {
	one := NewPolyOverFieldConst(rationalOne)
	p = normalizePolyOverFieldInput(p)
	if p.IsZero() || p.Degree() <= 0 {
		return one, one, nil
	}
	dp, err := p.Differentiate()
	if err != nil {
		return nil, nil, err
	}
	g, err := PolyGCD(p, dp)
	if err != nil {
		return nil, nil, err
	}
	g = normalizePolyOverFieldInput(g)
	rad, rem, err := PolyDivide(p, g)
	if err != nil {
		return nil, nil, err
	}
	if !normalizePolyOverFieldInput(rem).IsZero() {
		return nil, nil, fmt.Errorf("gcd(p, p') does not divide p")
	}
	return rad, g, nil
}

// sscPolyParamSolution is Theorem A.1(b)'s (h, L) pair for the polynomial equation: every
// solution is r = sum_j y_j basis_j with (c_1..c_m, y_1..y_r) in the kernel of constraints.
type sscPolyParamSolution struct {
	basis       []*PolyOverField
	constraints *RFMatrix
}

// sscSolvePolynomialParamRDE solves aDr + br = sum c_i g_i for r in k[t] and constants c_i,
// with a, b in k[t] and g_i in k(t), following pp. 222-233.
//
// The ParSPDE substitutions compose: after passes with coefficients a_1, a_2, ..., the original
// unknown is r = mult*p + sum_i c_i rAcc_i with mult = a_1*a_2*... and rAcc_i accumulating the
// r_i of each pass (Theorem 7.1.2's converse, q = ap + r). The c_i-dependent part is carried
// as extra basis elements rAcc_i whose coefficients e_i are tied to the c_i by rows e_i = c_i,
// which keeps the output in the (h, L) shape Theorem A.1(b) states.
func sscSolvePolynomialParamRDE(
	a, b *PolyOverField,
	g []*RationalFunc,
	D *DiffOperator,
	t string,
	kind sscMonomialKindT,
	eta *RationalFunc,
	field *DifferentialField,
) (*sscPolyParamSolution, error) {
	m := len(g)
	mult := NewPolyOverFieldConst(rationalOne)
	rAcc := make([]*PolyOverField, m)
	for i := range rAcc {
		rAcc[i] = NewPolyOverFieldZero()
	}
	gCur := make([]*RationalFunc, m)
	for i, gi := range g {
		if gi == nil {
			gi = rationalZero
		}
		gCur[i] = gi.Simplify()
	}

	var cRows [][]*RationalFunc // constant rows over (c_1..c_m) only
	var H []*PolyOverField
	var A *RFMatrix
	n := 0

	for pass := 0; ; pass++ {
		a = normalizePolyOverFieldInput(a)
		b = normalizePolyOverFieldInput(b)
		if a.IsZero() {
			return nil, &ErrParametricRischDEUnsupported{Stage: "polynomial reduction", Detail: "a is zero"}
		}

		// gcd(a, b) = 1 (p. 222 on the first pass, p. 231 after each ParSPDE).
		gcdAB, err := PolyGCD(a, b)
		if err != nil {
			return nil, &ErrParametricRischDEUnsupported{Stage: "gcd normalization", Detail: err.Error()}
		}
		gcdAB = normalizePolyOverFieldInput(gcdAB)
		if gcdAB.Degree() > 0 {
			qa, ra, e1 := PolyDivide(a, gcdAB)
			qb, rb, e2 := PolyDivide(b, gcdAB)
			gcdRF, e3 := polyOverFieldToRF(gcdAB)
			if e1 != nil || e2 != nil || e3 != nil ||
				!normalizePolyOverFieldInput(ra).IsZero() || !normalizePolyOverFieldInput(rb).IsZero() {
				return nil, &ErrParametricRischDEUnsupported{
					Stage: "gcd normalization", Detail: "exact division by gcd(a, b) failed"}
			}
			a, b = normalizePolyOverFieldInput(qa), normalizePolyOverFieldInput(qb)
			for i := range gCur {
				gCur[i] = gCur[i].Div(gcdRF).Simplify()
			}
		}

		// LinearConstraints (p. 223), reduced to constant coefficients (p. 225).
		qList, rows, err := sscLinearConstraintRows(gCur, D, t, field)
		if err != nil {
			return nil, err
		}
		cRows = append(cRows, rows...)

		// Degree bound, once, on the first polynomial equation (pp. 227-229). Later passes
		// inherit ParSPDE's nbar = n - deg(a) (p. 231).
		if pass == 0 {
			n, err = sscParamRdeBoundDegree(a, b, qList, D, t, kind, eta)
			if err != nil {
				return nil, err
			}
		}

		if n < 0 {
			// No polynomial of negative degree but 0, so p = 0 and sum c_i q_i = 0.
			rows, err := sscCoefficientRows(qList, D, field)
			if err != nil {
				return nil, err
			}
			cRows = append(cRows, rows...)
			break
		}

		if a.Degree() > 0 {
			spde, err := ParSPDE(a, b, qList, D, t, n)
			if err != nil {
				return nil, &ErrParametricRischDEUnsupported{Stage: "ParSPDE", Detail: err.Error()}
			}
			for i := range rAcc {
				ri := spde.R[i]
				if ri == nil {
					continue
				}
				rAcc[i] = normalizePolyOverFieldInput(rAcc[i].Add(mult.Mul(ri)))
			}
			mult = normalizePolyOverFieldInput(mult.Mul(a))
			a, b, n = spde.ABar, spde.BBar, spde.NBar
			for i, q := range spde.QBar {
				gCur[i], err = polyOverFieldToRF(normalizePolyOverFieldInput(q))
				if err != nil {
					return nil, err
				}
			}
			continue
		}

		// deg(a) = 0: divide by a and solve Dp + bp = sum c_i q_i (p. 231, then pp. 232-).
		aConst, ok := polyOverFieldAsConstant(a)
		if !ok || aConst.IsZero() {
			return nil, &ErrParametricRischDEUnsupported{
				Stage:  "monic reduction",
				Detail: fmt.Sprintf("leading coefficient %s is not a nonzero element of k", a.String())}
		}
		bMonic, err := dividePolyOverFieldByRF(b, aConst, t)
		if err != nil {
			return nil, &ErrParametricRischDEUnsupported{Stage: "monic reduction", Detail: err.Error()}
		}
		scaled := make([]*PolyOverField, len(qList))
		for i, q := range qList {
			scaled[i], err = dividePolyOverFieldByRF(q, aConst, t)
			if err != nil {
				return nil, &ErrParametricRischDEUnsupported{Stage: "monic reduction", Detail: err.Error()}
			}
		}
		res, err := ParamPolyRischDE(bMonic, scaled, D, t, n, field)
		if err != nil {
			if IsParamPolyRDELimitation(err) {
				return nil, &ErrParametricRischDEUnsupported{Stage: "ParamPolyRischDE", Detail: err.Error()}
			}
			return nil, fmt.Errorf("ParametricRischDESystemFor: ParamPolyRischDE: %w", err)
		}
		if res == nil || !res.HasSolution {
			// ParamPolyRischDE reports HasSolution = true whenever it succeeds (c = 0, q = 0 always
			// solves the homogeneous system), so this is an unexpected state, not a negative.
			return nil, &ErrParametricRischDEUnsupported{
				Stage: "ParamPolyRischDE", Detail: "no result was returned"}
		}
		H, A = res.H, res.A
		break
	}

	return sscAssemblePolySolution(m, mult, H, A, rAcc, cRows, D)
}

// sscAssemblePolySolution lays the pieces out as Theorem A.1(b)'s (h, L):
//
//	basis   = mult*H_1, ..., mult*H_r, rAcc_i (nonzero ones only)
//	columns = c_1..c_m | d_1..d_r | e_1..e_k
//	rows    = ParamPolyRischDE's A over (c, d); the constant rows over c; e_k - c_i = 0.
//
// Every entry must be a constant; a non-constant entry is refused rather than solved over k.
func sscAssemblePolySolution(
	m int,
	mult *PolyOverField,
	H []*PolyOverField,
	A *RFMatrix,
	rAcc []*PolyOverField,
	cRows [][]*RationalFunc,
	D *DiffOperator,
) (*sscPolyParamSolution, error) {
	r := len(H)
	basis := make([]*PolyOverField, 0, r+len(rAcc))
	for _, h := range H {
		basis = append(basis, normalizePolyOverFieldInput(mult.Mul(normalizePolyOverFieldInput(h))))
	}
	type eCol struct{ param, col int }
	var eCols []eCol
	for i, ri := range rAcc {
		if normalizePolyOverFieldInput(ri).IsZero() {
			continue
		}
		eCols = append(eCols, eCol{param: i, col: m + len(basis)})
		basis = append(basis, ri)
	}
	cols := m + len(basis)

	var rows [][]*RationalFunc
	newRow := func() []*RationalFunc {
		row := make([]*RationalFunc, cols)
		for j := range row {
			row[j] = rationalZero
		}
		return row
	}
	if A != nil && A.Rows > 0 {
		if A.Cols != m+r {
			return nil, fmt.Errorf("ParametricRischDESystemFor: ParamPolyRischDE returned %d columns, want m+r = %d",
				A.Cols, m+r)
		}
		for i := 0; i < A.Rows; i++ {
			row := newRow()
			for j := 0; j < m+r; j++ {
				row[j] = A.Get(i, j).Simplify()
			}
			rows = append(rows, row)
		}
	}
	for _, cr := range cRows {
		row := newRow()
		copy(row[:m], cr)
		rows = append(rows, row)
	}
	for _, e := range eCols {
		row := newRow()
		row[e.param] = NewRationalConst(big.NewRat(-1, 1))
		row[e.col] = rationalOne
		rows = append(rows, row)
	}

	for _, row := range rows {
		for _, v := range row {
			if v == nil || v.IsZero() {
				continue
			}
			if !D.DerivRationalFunc(v).Simplify().IsZero() {
				return nil, &ErrParametricRischDEUnsupported{
					Stage:  "constraint assembly",
					Detail: fmt.Sprintf("constraint coefficient %s is not a constant", v.String())}
			}
		}
	}

	if len(rows) == 0 {
		return &sscPolyParamSolution{basis: basis, constraints: &RFMatrix{Rows: 0, Cols: cols}}, nil
	}
	L := NewRFMatrix(len(rows), cols)
	for i, row := range rows {
		for j, v := range row {
			L.Set(i, j, v)
		}
	}
	return &sscPolyParamSolution{basis: basis, constraints: L}, nil
}

// sscLinearConstraintRows runs LinearConstraints (p. 223) on the g_i and reduces its matrix to
// constant coefficients. It returns the polynomial parts q_i and the constant rows over c.
func sscLinearConstraintRows(
	g []*RationalFunc,
	D *DiffOperator,
	t string,
	field *DifferentialField,
) ([]*PolyOverField, [][]*RationalFunc, error) {
	gNums := make([]*PolyOverField, len(g))
	gDens := make([]*PolyOverField, len(g))
	for i, gi := range g {
		gi = gi.Simplify()
		gNums[i] = normalizePolyOverFieldInput(convertPolyMVToPolyOverField(gi.Num, t))
		gDens[i] = normalizePolyOverFieldInput(convertPolyMVToPolyOverField(gi.Den, t))
		if gDens[i].IsZero() {
			return nil, nil, fmt.Errorf("ParametricRischDESystemFor: g_%d has a zero denominator", i+1)
		}
	}
	lc, err := LinearConstraints(gNums, gDens)
	if err != nil {
		return nil, nil, &ErrParametricRischDEUnsupported{Stage: "linear constraints", Detail: err.Error()}
	}
	qList := make([]*PolyOverField, len(lc.Q))
	for i, q := range lc.Q {
		qList[i] = normalizePolyOverFieldInput(q)
	}
	rows, err := sscConstantRows(lc.M, D, field)
	if err != nil {
		return nil, nil, err
	}
	return qList, rows, nil
}

// sscCoefficientRows returns the constant rows equivalent to sum c_i q_i = 0 in k[t]: one row
// per power of t, reduced to constant coefficients.
func sscCoefficientRows(qList []*PolyOverField, D *DiffOperator, field *DifferentialField) ([][]*RationalFunc, error) {
	maxDeg := -1
	for _, q := range qList {
		q = normalizePolyOverFieldInput(q)
		if !q.IsZero() && q.Degree() > maxDeg {
			maxDeg = q.Degree()
		}
	}
	if maxDeg < 0 || len(qList) == 0 {
		return nil, nil
	}
	M := NewRFMatrix(maxDeg+1, len(qList))
	for row := 0; row <= maxDeg; row++ {
		for col, q := range qList {
			M.Set(row, col, getCoeffAtDegree(normalizePolyOverFieldInput(q), row))
		}
	}
	return sscConstantRows(M, D, field)
}

// sscConstantRows reduces M*c = 0 (entries in k) to an equivalent system with constant entries,
// for constant c (ConstantSystem, p. 225). A stalled reduction is refused, never read as "no
// constraint".
func sscConstantRows(M *RFMatrix, D *DiffOperator, field *DifferentialField) ([][]*RationalFunc, error) {
	if M == nil || M.Rows == 0 || M.Cols == 0 {
		return nil, nil
	}
	allZero := true
	for i := 0; i < M.Rows && allZero; i++ {
		for j := 0; j < M.Cols; j++ {
			if !M.Get(i, j).Simplify().IsZero() {
				allZero = false
				break
			}
		}
	}
	if allZero {
		return nil, nil
	}
	zeros := make([]*RationalFunc, M.Rows)
	for i := range zeros {
		zeros[i] = rationalZero
	}
	B, _, ok, err := ConstantSystem(M.Clone(), zeros, D, field)
	if err != nil || !ok || B == nil {
		detail := "the reduction stalled"
		if err != nil {
			detail = err.Error()
		}
		return nil, &ErrParametricRischDEUnsupported{Stage: "constant system", Detail: detail}
	}
	var rows [][]*RationalFunc
	for i := 0; i < B.Rows; i++ {
		row := make([]*RationalFunc, B.Cols)
		nonzero := false
		for j := 0; j < B.Cols; j++ {
			v := B.Get(i, j).Simplify()
			if !v.IsZero() {
				nonzero = true
				if !D.DerivRationalFunc(v).Simplify().IsZero() {
					return nil, &ErrParametricRischDEUnsupported{
						Stage: "constant system", Detail: fmt.Sprintf("entry %s is not a constant", v.String())}
				}
			}
			row[j] = v
		}
		if nonzero {
			rows = append(rows, row)
		}
	}
	return rows, nil
}

// sscParamRdeBoundDegree bounds deg(q) for q in k[t] solving aDq + bq = sum c_i q_i.
//
//   - Base case (p. 228, ParamRdeBoundDegreeBase): Dt a nonzero constant and every coefficient
//     constant, so D = c*d/dt on k[t]. Decided exactly: the cancellation test is s in Z.
//   - Primitive over a non-constant k (p. 228, ParamRdeBoundDegreePrim): without cancellation the
//     bound is immediate; the two cancellation cases need Risch-style tests over k that are not
//     implemented here, so they are REFUSED, never guessed.
//   - Hyperexponential (p. 229, ParamRdeBoundDegreeExp): the cancellation test
//     alpha = s*eta + Dz/z is decided by sscLogDerivativeShift; undecided is refused.
func sscParamRdeBoundDegree(
	a, b *PolyOverField,
	qList []*PolyOverField,
	D *DiffOperator,
	t string,
	kind sscMonomialKindT,
	eta *RationalFunc,
) (int, error) {
	const negInf = math.MinInt32 / 4
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)
	da := a.Degree()
	db := negInf
	if !b.IsZero() {
		db = b.Degree()
	}
	dc := negInf
	for _, q := range qList {
		q = normalizePolyOverFieldInput(q)
		if !q.IsZero() && q.Degree() > dc {
			dc = q.Degree()
		}
	}

	switch kind {
	case sscMonomialPrimitive:
		if sscIsBaseCase(D, eta, a, b, qList) {
			// a*Dq = (c*a)*dq/dt, so the book's a is c*a here.
			n := max(0, dc-max(db, da-1))
			if db == da-1 {
				s := rationalZero.Sub(b.LeadingCoeff()).Div(eta.Mul(a.LeadingCoeff())).Simplify()
				if sInt, ok := RationalFuncIsInteger(s); ok {
					n = max(0, max(sInt, dc-db))
				}
			}
			return n, nil
		}
		var n int
		if db > da {
			n = max(0, dc-db)
		} else {
			n = max(0, dc-da+1)
		}
		if db == da-1 || db == da {
			return 0, &ErrParametricRischDEUnsupported{
				Stage: "degree bound",
				Detail: fmt.Sprintf("possible cancellation for the primitive monomial %s over a non-constant "+
					"field (deg a = %d, deg b = %d) needs a limited-integration test that is not implemented", t, da, db)}
		}
		return n, nil

	case sscMonomialHyperexponential:
		n := max(0, dc-max(da, db))
		if da == db {
			alpha := rationalZero.Sub(b.LeadingCoeff()).Div(a.LeadingCoeff()).Simplify()
			s, found, decided := sscLogDerivativeShift(alpha, eta, D)
			if !decided {
				return 0, &ErrParametricRischDEUnsupported{
					Stage: "degree bound",
					Detail: fmt.Sprintf("could not decide whether %s = s*(%s) + Dz/z, so the degree bound is unknown",
						alpha.String(), eta.String())}
			}
			if found {
				n = max(n, s)
			}
		}
		return n, nil
	}
	return 0, &ErrParametricRischDEUnsupported{
		Stage: "degree bound", Detail: fmt.Sprintf("%s is neither primitive nor hyperexponential", t)}
}

// sscIsBaseCase reports whether D acts on k[t] as c*d/dt: Dt = eta is a nonzero constant and
// every coefficient of a, b and the q_i is a constant.
func sscIsBaseCase(D *DiffOperator, eta *RationalFunc, a, b *PolyOverField, qList []*PolyOverField) bool {
	if eta == nil || eta.IsZero() || !D.DerivRationalFunc(eta).Simplify().IsZero() {
		return false
	}
	constantCoeffs := func(p *PolyOverField) bool {
		p = normalizePolyOverFieldInput(p)
		if p.IsZero() {
			return true
		}
		for k := 0; k <= p.Degree(); k++ {
			c := getCoeffAtDegree(p, k)
			if c != nil && !c.IsZero() && !D.DerivRationalFunc(c).Simplify().IsZero() {
				return false
			}
		}
		return true
	}
	if !constantCoeffs(a) || !constantCoeffs(b) {
		return false
	}
	for _, q := range qList {
		if !constantCoeffs(q) {
			return false
		}
	}
	return true
}
