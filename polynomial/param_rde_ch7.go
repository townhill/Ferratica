package polynomial

import (
	"errors"
	"fmt"
)

// The parametric Risch differential equation of Bronstein, Symbolic Integration I (2nd ed.),
// Chapter 7 §7.1 (Ferratica-vut4j, review finding C1). Source pages, read from
// Bronstein/Images/Chapter 7/ (page_N.png is printed page N-16):
//
//	p.217-218  the problem: every c_1..c_m in Const(k) and y in k(t) with Dy + fy = Σ c_i g_i.
//	           The solutions form a Const(k)-vector space; Bronstein represents it by
//	           (h_1..h_r, A): y = Σ d_j h_j with A·(c, d)^T = 0, A over Const(k).
//	p.218-219  Theorem 7.1.1, Corollary 7.1.1 and ParamRdeNormalDenominator.
//	p.220-222  ParamRdeSpecialDenomExp / ParamRdeSpecialDenomTan (the cancellation tests are the
//	           Chapter 6 ones: alpha = s Dt/t + Dz/z; 2beta = Dv/v and
//	           alpha sqrt(-1) + beta = 2 s eta sqrt(-1) + Dz/z over k(sqrt(-1))).
//	p.223      Lemma 7.1.1 and LinearConstraints; p.224-225 Lemma 7.1.2 and ConstantSystem: the
//	           constants must be CONSTANT, so every system over k is reduced to one over Const(k).
//	p.227-230  degree bounds. ParamRdeBoundDegreePrim (p.228) tests alpha = s Dt + Dz, z in k (a
//	           limited integration problem), and for deg b = deg a, alpha = Dz/z and
//	           beta = -lc(aDz + bz)/(z lc(a)) = s Dt + Dw. These are the Chapter 6 tests, so the
//	           decided Chapter 6 bound (rdeDriver.degreeBound, rjcsr.3) is reused.
//	p.230-231  Theorem 7.1.2 and ParSPDE: q = a p + Σ c_i r_i, repeated (with the gcd step and
//	           LinearConstraints again) until deg(a) = 0.
//	p.233-234  ParamPolyRischDENoCancel1: b != 0 and (D = d/dt or deg b > max(0, delta-1)).
//	p.236-238  ParamPolyRischDENoCancel2: deg b < delta-1 and (D = d/dt, so b = 0, or
//	           delta >= 2). Its b in k branch solves the PARAMETRIC equation (7.20) IN k.
//	p.239-241  delta >= 2, deg b = delta-1: cancellation only at deg q = -lc(b)/lambda.
//	p.241-242  the Liouvillian cancellation case (delta <= 1, b in k, D != d/dt): at every degree
//	           n the coefficient y_n solves a PARAMETRIC Risch equation (7.22) Dy + by (primitive)
//	           or (7.23) Dy + (b + n Dt/t)y (hyperexponential) in k, and "the number of
//	           undetermined constants in the right side increases at each step".
//	p.242-245  the nonlinear and hypertangent cancellation cases, (7.25)-(7.29).
//
// REPRESENTATION. Every routine below returns a finite SPANNING SET {(c^(l), y^(l))} of the solution
// space V (a Const(k)-vector space, p.217). Bronstein's (h, A) is the image of that set under
// H = (y^(1), ..., y^(K)), A = [I_m | -C] with C the matrix whose columns are the c^(l); it is what
// ParamPolyRischDE returns. Each step reparametrizes the constants by the kernel of the constant
// system it produces, so the number of directions stays at most (number of constants) + 1 per
// level instead of doubling at every degree of (7.22)/(7.23).
//
// SOUNDNESS AND COMPLETENESS. Every transformation is an exact change of unknown. A step that is
// not decided (a cancellation test, a sub-problem in k) can only make the ansatz narrower, so the
// spanning set may miss solutions but never contains a false one; in addition every element is
// checked by substitution before it leaves paramRDEChapter7 or a public entry point, and the
// constants are checked to be constants (Dc = 0). Completeness is tracked by the rdeDriver's record
// of undecided steps: a space is COMPLETE only when no step was undecided, and only a complete
// space can support a "no solution" answer (CLAUDE.md: declining is not a proof).

// paramSol is one element (c, y) of the solution space of Dy + f y = Σ c_i g_i, y in the field.
type paramSol struct {
	c []*RationalFunc
	y *RationalFunc
}

// paramPolySol is one element (c, q) of the solution space of a polynomial parametric equation.
type paramPolySol struct {
	c []*RationalFunc
	y *PolyOverField
}

// paramRDEDriver is one monomial level k(t) of the parametric solver. It embeds the Chapter 6
// driver for the coefficient field k and its decisions (rde_coefficient_decisions.go), the
// WeakNormalizer, the decided degree bounds and the record of undecided steps.
type paramRDEDriver struct {
	*rdeDriver
}

// newParamRDEDriver builds the driver for t over its coefficient field, and returns the set of
// variables that are not in k(t) (the generators above t). Monomials that Chapter 7 does not treat
// are reported as ErrRischDEUndecided.
func newParamRDEDriver(D *DiffOperator, field *DifferentialField, t string, depth int) (*paramRDEDriver, map[string]bool, error) {
	if depth > maxRDEDriverDepth {
		return nil, nil, rdeUndecidedError("parametric Risch DE: tower deeper than the recursion bound")
	}
	if D == nil || t == "" {
		return nil, nil, rdeUndecidedError("parametric Risch DE: no derivation or no monomial")
	}
	if dt, ok := D.VarDeriv[t]; !ok || dt == nil || dt.IsZero() {
		return nil, nil, rdeUndecidedError("parametric Risch DE: %s is a constant of D, not a monomial", t)
	}
	var info *MonomialInfo
	var err error
	if field != nil {
		info, err = AnalyzeMonomialWithField(D, t, field)
	} else {
		info, err = AnalyzeMonomial(D, t)
	}
	if err != nil {
		return nil, nil, fmt.Errorf("%w: parametric Risch DE: %v", ErrRischDEUndecided, err)
	}
	if info.Type == MonomialTypeAlgebraic {
		return nil, nil, rdeUndecidedError("parametric Risch DE: %s is algebraic; Chapter 7 needs a monomial", t)
	}
	if info.Type == MonomialTypeNonlinear && info.Delta < 2 {
		return nil, nil, rdeUndecidedError("parametric Risch DE: D(%s) = %v is linear but not hyperexponential", t, D.VarDeriv[t])
	}
	k, removed, err := newRDECoeffField(D, field, t, depth)
	if err != nil {
		return nil, nil, fmt.Errorf("%w: parametric Risch DE: %v", ErrRischDEUndecided, err)
	}
	return &paramRDEDriver{&rdeDriver{D: D, field: field, t: t, info: info, k: k, depth: depth}}, removed, nil
}

// paramRDEOutsideField returns a variable of rs that is not in k(t), or "".
func paramRDEOutsideField(removed map[string]bool, t string, rs ...*RationalFunc) string {
	for _, r := range rs {
		if r == nil {
			continue
		}
		for _, v := range rdeSortedVariables(r) {
			if v != t && removed[v] {
				return v
			}
		}
	}
	return ""
}

// polyCoefficients lists the nonzero coefficients of p (elements of k).
func polyCoefficients(p *PolyOverField) []*RationalFunc {
	p = normalizePolyOverFieldInput(p)
	var out []*RationalFunc
	if p.Const != nil && !p.Const.IsZero() {
		out = append(out, p.Const)
	}
	for term := p.Head; term != nil; term = term.Next {
		if term.Coeff != nil && !term.Coeff.IsZero() {
			out = append(out, term.Coeff)
		}
	}
	return out
}

// delta is δ(t) as Lemma 6.5.1 uses it: 0 for a primitive, 1 for a hyperexponential monomial.
func (d *paramRDEDriver) delta() int {
	switch d.info.Type {
	case MonomialTypePrimitive:
		return 0
	case MonomialTypeHyperexponential:
		return 1
	}
	return d.info.Delta
}

// isDdt reports that D acts on k[t] as Dt·d/dt with Dt a constant: the coefficient field is a
// field of constants and Dt lies in it. This is Bronstein's "D = d/dt" (the base case) up to the
// constant factor Dt, which only rescales lambda(t) = lc(Dt).
func (d *paramRDEDriver) isDdt() bool {
	return d.k.constant && d.info.Type == MonomialTypePrimitive
}

func (d *paramRDEDriver) zero(r *RationalFunc) rdeDecision { return d.k.zeroStatus(r) }

func (d *paramRDEDriver) norm(r *RationalFunc) *RationalFunc { return d.k.norm(r) }

// norm simplifies r and reduces it modulo the algebraic constants of the problem.
//
// With algebraic constants the result is the NORMAL FORM of constant_tower_normal_form.go
// (Ferratica-r2v09): the denominator is free of the constants and minimal, so the gcds and
// lcms of ParamRdeNormalDenominator, SplitFactor and the linear systems (Bronstein §7.1, which
// computes in k[t] over the actual coefficient field k) see each element once instead of once per
// spelling. Reducing numerator and denominator separately, as below, is kept for the elements the
// normal form declines (those that mention an algebraic function generator).
func (k *rdeCoeffField) norm(r *RationalFunc) *RationalFunc {
	if r == nil {
		return rationalZero
	}
	if normal, ok := k.constantTower().normalize(r); ok {
		return normal
	}
	r = r.Simplify()
	if r.IsZero() {
		return rationalZero
	}
	if fld := k.algebraicField(); fld != nil {
		if red, err := ReduceRationalFuncModuloField(r, fld); err == nil && red != nil {
			r = red.Simplify()
		}
	}
	return r
}

// polyZero decides p = 0 coefficientwise.
func (d *paramRDEDriver) polyZero(p *PolyOverField) rdeDecision {
	status := rdeSolved
	for _, c := range polyCoefficients(p) {
		switch d.zero(c) {
		case rdeDecidedNoSolution:
			return rdeDecidedNoSolution
		case rdeUndecided:
			status = rdeUndecided
		}
	}
	return status
}

// L is the operator of the polynomial equation: L(p) = Dp + b·p.
func (d *paramRDEDriver) L(b, p *PolyOverField) (*PolyOverField, error) {
	dp, err := d.D.DerivPolyOverField(p)
	if err != nil {
		return nil, err
	}
	return d.reduce(dp.Add(b.Mul(p))), nil
}

func zeroVector(n int) []*RationalFunc {
	out := make([]*RationalFunc, n)
	for i := range out {
		out[i] = rationalZero
	}
	return out
}

func identityBasis(n int) [][]*RationalFunc {
	out := make([][]*RationalFunc, n)
	for i := range out {
		out[i] = zeroVector(n)
		out[i][i] = rationalOne
	}
	return out
}

// constCombination returns Σ_l coeffs[l]·vecs[l].
func constCombination(coeffs []*RationalFunc, vecs [][]*RationalFunc, n int, norm func(*RationalFunc) *RationalFunc) []*RationalFunc {
	out := zeroVector(n)
	for l, v := range vecs {
		if l >= len(coeffs) || coeffs[l] == nil || coeffs[l].IsZero() {
			continue
		}
		for i := 0; i < n && i < len(v); i++ {
			if v[i] == nil || v[i].IsZero() {
				continue
			}
			out[i] = out[i].Add(coeffs[l].Mul(v[i]))
		}
	}
	for i := range out {
		out[i] = norm(out[i])
	}
	return out
}

// constKernel returns a basis of {x in Const^ncols : B x = 0} for a matrix B whose entries are
// constants, together with the pivot columns of its reduced echelon form. Every pivot is a DECIDED
// nonzero; an undecided zero test is an ErrRischDEUndecided error.
func constKernel(rows [][]*RationalFunc, ncols int, zero func(*RationalFunc) rdeDecision, norm func(*RationalFunc) *RationalFunc) ([][]*RationalFunc, []int, error) {
	mat := make([][]*RationalFunc, 0, len(rows))
	for _, row := range rows {
		cp := zeroVector(ncols)
		for j := 0; j < ncols && j < len(row); j++ {
			if row[j] != nil {
				cp[j] = norm(row[j])
			}
		}
		mat = append(mat, cp)
	}
	var pivots []int
	r := 0
	for col := 0; col < ncols && r < len(mat); col++ {
		piv := -1
		for i := r; i < len(mat) && piv < 0; i++ {
			switch zero(mat[i][col]) {
			case rdeDecidedNoSolution:
				piv = i
			case rdeUndecided:
				return nil, nil, rdeUndecidedError("constant linear system: is %v zero?", mat[i][col])
			}
		}
		if piv < 0 {
			continue
		}
		mat[r], mat[piv] = mat[piv], mat[r]
		inv := mat[r][col].Inv()
		for j := col; j < ncols; j++ {
			mat[r][j] = norm(mat[r][j].Mul(inv))
		}
		for i := range mat {
			if i == r || mat[i][col].IsZero() {
				continue
			}
			factor := mat[i][col]
			for j := col; j < ncols; j++ {
				mat[i][j] = norm(mat[i][j].Sub(factor.Mul(mat[r][j])))
			}
		}
		pivots = append(pivots, col)
		r++
	}
	isPivot := make(map[int]int, len(pivots))
	for i, c := range pivots {
		isPivot[c] = i
	}
	var basis [][]*RationalFunc
	for f := 0; f < ncols; f++ {
		if _, ok := isPivot[f]; ok {
			continue
		}
		v := zeroVector(ncols)
		v[f] = rationalOne
		for i, c := range pivots {
			v[c] = norm(mat[i][f].Neg())
		}
		basis = append(basis, v)
	}
	return basis, pivots, nil
}

// constantRowsKernel returns a basis of the CONSTANT solutions x of M x = 0, M with entries in
// k(t): ConstantSystem (p.225, Lemma 7.1.2) produces an equivalent system with constant entries,
// whose kernel is then computed exactly.
func (d *paramRDEDriver) constantRowsKernel(rows [][]*RationalFunc, ncols int) ([][]*RationalFunc, error) {
	basis, _, err := d.constantRowsKernelPivots(rows, ncols)
	return basis, err
}

// constantRowsKernelPivots is constantRowsKernel also returning the pivot columns of the reduced
// constant system: a maximal set of columns that are linearly independent over Const(k).
func (d *paramRDEDriver) constantRowsKernelPivots(rows [][]*RationalFunc, ncols int) ([][]*RationalFunc, []int, error) {
	var nonzero [][]*RationalFunc
	for _, row := range rows {
		keep := false
		for _, v := range row {
			if v != nil && d.zero(v) != rdeSolved {
				keep = true
				break
			}
		}
		if keep {
			nonzero = append(nonzero, row)
		}
	}
	if len(nonzero) == 0 || ncols == 0 {
		return identityBasis(ncols), nil, nil
	}
	M := NewRFMatrix(len(nonzero), ncols)
	for i, row := range nonzero {
		for j := 0; j < ncols && j < len(row); j++ {
			M.Set(i, j, d.norm(row[j]))
		}
	}
	u := zeroVector(M.Rows)
	B, _, ok, err := ConstantSystem(M, u, d.D, d.field)
	if err != nil || !ok || B == nil {
		return nil, nil, rdeUndecidedError("ConstantSystem did not reduce the constraints on the constants to constant coefficients (%v)", err)
	}
	brows := make([][]*RationalFunc, B.Rows)
	for i := 0; i < B.Rows; i++ {
		brows[i] = make([]*RationalFunc, ncols)
		for j := 0; j < ncols; j++ {
			e := d.norm(B.Get(i, j))
			if d.zero(e) != rdeSolved {
				if d.zero(d.norm(d.D.DerivRationalFunc(e))) != rdeSolved {
					return nil, nil, rdeUndecidedError("ConstantSystem left the non-constant coefficient %v", e)
				}
			}
			brows[i][j] = e
		}
	}
	return constKernel(brows, ncols, d.zero, d.norm)
}

// coefficientKernel returns a basis of the constants x with Σ_l x_l ps[l] = 0 in k[t].
func (d *paramRDEDriver) coefficientKernel(ps []*PolyOverField) ([][]*RationalFunc, error) {
	basis, _, err := d.coefficientKernelPivots(ps)
	return basis, err
}

// coefficientKernelPivots is coefficientKernel also returning the indices of a maximal subset of
// the ps that is linearly independent over Const(k).
func (d *paramRDEDriver) coefficientKernelPivots(ps []*PolyOverField) ([][]*RationalFunc, []int, error) {
	maxDeg := -1
	for _, p := range ps {
		p = normalizePolyOverFieldInput(p)
		if p.Degree() > maxDeg {
			maxDeg = p.Degree()
		}
	}
	rows := make([][]*RationalFunc, 0, maxDeg+1)
	for j := 0; j <= maxDeg; j++ {
		row := make([]*RationalFunc, len(ps))
		for l, p := range ps {
			row[l] = getCoeffAtDegree(normalizePolyOverFieldInput(p), j)
		}
		rows = append(rows, row)
	}
	return d.constantRowsKernelPivots(rows, len(ps))
}

// canonical brings a spanning set to a canonical basis: reduced echelon form on the constants
// (the element with its pivot in column i has c_i = 1 and 0 in the other pivot columns), followed
// by a maximal independent set of the solutions with c = 0 (the homogeneous ones). The span is
// unchanged; an undecided zero test leaves the set as it is.
func (d *paramRDEDriver) canonical(sols []paramPolySol, m int) []paramPolySol {
	if len(sols) == 0 {
		return sols
	}
	rows := make([][]*RationalFunc, len(sols))
	ys := make([]*PolyOverField, len(sols))
	for l, s := range sols {
		rows[l] = make([]*RationalFunc, m)
		for j := 0; j < m; j++ {
			rows[l][j] = rationalZero
			if j < len(s.c) && s.c[j] != nil {
				rows[l][j] = d.norm(s.c[j])
			}
		}
		ys[l] = s.y
	}
	r := 0
	for col := 0; col < m && r < len(rows); col++ {
		piv := -1
		for i := r; i < len(rows) && piv < 0; i++ {
			switch d.zero(rows[i][col]) {
			case rdeDecidedNoSolution:
				piv = i
			case rdeUndecided:
				return sols
			}
		}
		if piv < 0 {
			continue
		}
		rows[r], rows[piv] = rows[piv], rows[r]
		ys[r], ys[piv] = ys[piv], ys[r]
		inv := rows[r][col].Inv()
		for j := range rows[r] {
			rows[r][j] = d.norm(rows[r][j].Mul(inv))
		}
		ys[r] = d.reduce(ys[r].Mul(NewPolyOverFieldConst(inv)))
		for i := range rows {
			if i == r || rows[i][col].IsZero() {
				continue
			}
			factor := rows[i][col]
			for j := range rows[i] {
				rows[i][j] = d.norm(rows[i][j].Sub(factor.Mul(rows[r][j])))
			}
			ys[i] = d.reduce(ys[i].Sub(ys[r].Mul(NewPolyOverFieldConst(factor))))
		}
		r++
	}
	out := make([]paramPolySol, 0, len(sols))
	for i := 0; i < r; i++ {
		out = append(out, paramPolySol{c: rows[i], y: ys[i]})
	}
	homogeneous := ys[r:]
	if len(homogeneous) == 0 {
		return out
	}
	_, pivots, err := d.coefficientKernelPivots(homogeneous)
	if err != nil {
		for i := r; i < len(rows); i++ {
			out = append(out, paramPolySol{c: rows[i], y: ys[i]})
		}
		return out
	}
	for _, p := range pivots {
		out = append(out, paramPolySol{c: zeroVector(m), y: homogeneous[p]})
	}
	return out
}

// ---------------------------------------------------------------------------------------------
// The parametric equation in a field.

// paramSolve solves Dy + f y = Σ c_i g_i for y IN k and c_i in Const(k). It returns a spanning set,
// whether it is complete, and the reason when it is not. err carries internal failures and the
// errRischDEAlgebraicCoefficientField sentinel; callers treat any err as "not decided".
func (k *rdeCoeffField) paramSolve(f *RationalFunc, gs []*RationalFunc) ([]paramSol, bool, string, error) {
	m := len(gs)
	if f == nil {
		f = rationalZero
	}
	f = k.norm(f)
	if k.constant {
		// D vanishes on k: the equation is f y = Σ c_i g_i with y and the g_i constants.
		switch k.zeroStatus(f) {
		case rdeUndecided:
			return nil, false, fmt.Sprintf("is %v = 0?", f), nil
		case rdeDecidedNoSolution:
			out := make([]paramSol, m)
			for i := range gs {
				c := zeroVector(m)
				c[i] = rationalOne
				g := gs[i]
				if g == nil {
					g = rationalZero
				}
				out[i] = paramSol{c: c, y: k.norm(g.Div(f))}
			}
			return out, true, "", nil
		}
		// f = 0: y is any constant and Σ c_i g_i = 0.
		row := make([]*RationalFunc, m)
		for i, g := range gs {
			if g == nil {
				g = rationalZero
			}
			row[i] = g
		}
		K, _, err := constKernel([][]*RationalFunc{row}, m, k.zeroStatus, k.norm)
		if err != nil {
			return nil, false, err.Error(), nil
		}
		out := make([]paramSol, 0, len(K)+1)
		for _, v := range K {
			out = append(out, paramSol{c: v, y: rationalZero})
		}
		out = append(out, paramSol{c: zeroVector(m), y: rationalOne})
		return out, true, "", nil
	}
	return paramRDEChapter7(f, gs, k.D, k.field, k.top, k.depth+1)
}

// paramRDEChapter7 solves Dy + f y = Σ c_i g_i for y in k(t) and c_i in Const(k), t a monomial
// over k (Bronstein §7.1). See paramSolve for the results.
func paramRDEChapter7(f *RationalFunc, gs []*RationalFunc, D *DiffOperator, field *DifferentialField, t string, depth int) ([]paramSol, bool, string, error) {
	if D != nil && functionGeneratorReachable(D, field, append([]*RationalFunc{f, D.VarDeriv[t]}, gs...)...) != "" {
		// A radical on top splits the equation over the field below it, which is cheaper than the solver
		// for a general algebraic coefficient field and needs none of its bounds.
		var split []paramSol
		var why string
		var isSplit bool
		if field != nil && isAlgebraicFunctionGenerator(t, D, field) && depth <= maxRDEDriverDepth {
			var complete bool
			if split, complete, why, isSplit = paramSolveOverRadical(f, gs, D, field, t, depth); isSplit && complete {
				return split, true, "", nil
			}
		}
		whole := &rdeCoeffField{D: D, field: field, rootD: D, rootField: field, top: t, depth: depth}
		if sols, ok := whole.paramSolveAlgebraic(f, gs); ok {
			return sols, true, "", nil
		}
		if isSplit {
			return split, false, why, nil
		}
	}
	d, removed, err := newParamRDEDriver(D, field, t, depth)
	if err != nil {
		return nil, false, err.Error(), nil
	}
	if f == nil {
		f = rationalZero
	}
	f = d.norm(f)
	g := make([]*RationalFunc, len(gs))
	for i, gi := range gs {
		if gi == nil {
			gi = rationalZero
		}
		g[i] = d.norm(gi)
	}
	if v := paramRDEOutsideField(removed, t, append([]*RationalFunc{f}, g...)...); v != "" {
		return nil, false, fmt.Sprintf("coefficient mentions %s, which is not in k(%s)", v, t), nil
	}
	sols, err := d.solveField(f, g)
	if err != nil {
		if errors.Is(err, errRischDEAlgebraicCoefficientField) {
			return nil, false, "", err
		}
		return nil, false, err.Error(), nil
	}
	kept := make([]paramSol, 0, len(sols))
	for _, s := range sols {
		if dec := d.verifyField(f, g, s); dec != rdeSolved {
			d.undecided("basis element (%v, %v) does not verify", s.c, s.y)
			continue
		}
		kept = append(kept, s)
	}
	return kept, d.decided(), d.reason(), nil
}

// verifyField checks Dy + f y = Σ c_i g_i and Dc_i = 0.
func (d *paramRDEDriver) verifyField(f *RationalFunc, g []*RationalFunc, s paramSol) rdeDecision {
	res := d.D.DerivRationalFunc(s.y).Add(f.Mul(s.y))
	for i, c := range s.c {
		if c == nil || c.IsZero() {
			continue
		}
		if d.zero(d.norm(d.D.DerivRationalFunc(c))) != rdeSolved {
			return rdeUndecided
		}
		res = res.Sub(c.Mul(g[i]))
	}
	return d.zero(d.norm(res))
}

// noteFunctionGenerators records the problem as undecided when its data, or the derivatives of the
// generators they are built from, mention an algebraic function generator. Chapter 7's gcds,
// LinearConstraints and ConstantSystem read such a generator as a free symbol, so the computed span
// can be a proper subspace (rde_function_relations.go, Ferratica-cwp38). CLAUDE.md §7
// override: the full version computes them over the actual coefficient field.
func (d *paramRDEDriver) noteFunctionGenerators(rs ...*RationalFunc) {
	if len(d.reasons) > 0 {
		return
	}
	all := append([]*RationalFunc{d.D.VarDeriv[d.t]}, rs...)
	d.noteInexact("parametric Risch DE", functionGeneratorReachable(d.D, d.field, all...))
}

// solveField runs the steps of §7.1 on Dy + f y = Σ c_i g_i over k(t).
func (d *paramRDEDriver) solveField(f *RationalFunc, g []*RationalFunc) ([]paramSol, error) {
	D, t := d.D, d.t
	one := NewPolyOverFieldConst(rationalOne)
	d.noteFunctionGenerators(append([]*RationalFunc{f}, g...)...)

	// Weak normalization (Theorem 6.1.1, WeakNormalizer p.183; Theorem 7.1.1 assumes f weakly
	// normalized): z = qw·y solves Dz + (f - Dqw/qw) z = Σ c_i (qw g_i).
	qw, err := d.weakNormalizer(f)
	if err != nil {
		return nil, err
	}
	qwRF, err := polyOverFieldToRF(qw)
	if err != nil {
		return nil, err
	}
	fBar := f
	gBar := g
	if qw.Degree() > 0 {
		dqw, err := D.DerivPolyOverField(qw)
		if err != nil {
			return nil, err
		}
		dqwRF, err := polyOverFieldToRF(dqw)
		if err != nil {
			return nil, err
		}
		fBar = d.norm(f.Sub(dqwRF.Div(qwRF)))
		gBar = make([]*RationalFunc, len(g))
		for i, gi := range g {
			gBar[i] = d.norm(gi.Mul(qwRF))
		}
	}

	// ParamRdeNormalDenominator (p.219): q = z·h solves a Dq + b q = Σ c_i G_i with
	// a = d_n h, b = d_n h f - d_n Dh, G_i = d_n h^2 g_i (Corollary 7.1.1).
	dN, hN, err := paramRdeNormalDenominatorFactors(fBar, rationalZero, gBar, D, t)
	if err != nil {
		return nil, err
	}
	dN, hN = d.reduce(dN), d.reduce(hN)
	a := d.reduce(dN.Mul(hN))
	dNRF, err := polyOverFieldToRF(dN)
	if err != nil {
		return nil, err
	}
	hNRF, err := polyOverFieldToRF(hN)
	if err != nil {
		return nil, err
	}
	DhN, err := D.DerivPolyOverField(hN)
	if err != nil {
		return nil, err
	}
	DhNRF, err := polyOverFieldToRF(DhN)
	if err != nil {
		return nil, err
	}
	b := d.norm(dNRF.Mul(hNRF).Mul(fBar).Sub(dNRF.Mul(DhNRF)))
	scale := dNRF.Mul(hNRF).Mul(hNRF)
	G := make([]*RationalFunc, len(gBar))
	for i, gi := range gBar {
		G[i] = d.norm(scale.Mul(gi))
	}

	// The special part of the denominator (pp.220-222): r = q·hs in k[t].
	A, B, Gs, hs, err := d.paramSpecialDenominator(a, b, G)
	if err != nil {
		return nil, err
	}

	// LinearConstraints, the degree bound, ParSPDE and the polynomial cases (pp.222-244).
	polySols, err := d.polySolve(A, B, Gs, 0, false)
	if err != nil {
		return nil, err
	}

	den := d.reduce(hs.Mul(hN).Mul(qw))
	if den.IsZero() {
		den = one
	}
	denRF, err := polyOverFieldToRF(den)
	if err != nil {
		return nil, err
	}
	out := make([]paramSol, 0, len(polySols))
	for _, s := range polySols {
		yRF, err := polyOverFieldToRF(s.y)
		if err != nil {
			return nil, err
		}
		out = append(out, paramSol{c: s.c, y: d.norm(yRF.Div(denRF))})
	}
	return out, nil
}

// paramSpecialDenominator is ParamRdeSpecialDenomExp / ParamRdeSpecialDenomTan (pp.221-222): it
// returns A, B in k[t], the G_i and hs = p^(-n) with r = q·hs in k[t] for every solution q in
// k<t> of a Dq + b q = Σ c_i g_i. For a primitive t, k<t> = k[t] (p.220).
func (d *paramRDEDriver) paramSpecialDenominator(a *PolyOverField, b *RationalFunc, g []*RationalFunc) (*PolyOverField, *PolyOverField, []*RationalFunc, *PolyOverField, error) {
	one := NewPolyOverFieldConst(rationalOne)
	t := d.t
	asPoly := func() (*PolyOverField, error) {
		bp, err := rationalToPolyOverFieldExact(b, t)
		if err != nil {
			return nil, rdeUndecidedError("b = %v is not in k[%s]: %v", b, t, err)
		}
		return d.reduce(bp), nil
	}
	tangent := rdeIsTangent(d.info)
	switch {
	case d.info.Type == MonomialTypePrimitive:
		bp, err := asPoly()
		if err != nil {
			return nil, nil, nil, nil, err
		}
		return a, bp, g, one, nil
	case d.info.Type == MonomialTypeHyperexponential || tangent:
		var p *PolyOverField
		if tangent {
			tp := NewPolyOverFieldVar(t)
			p = tp.Mul(tp).Add(one)
			if !d.k.sqrtMinusOneExcluded() {
				// With sqrt(-1) in k, t^2 + 1 splits and its factors are the special polynomials;
				// the computation below is still an exact change of unknown, but its bound is
				// not proved.
				d.undecided("ParamRdeSpecialDenomTan: sqrt(-1) may lie in k")
			}
		} else {
			p = NewPolyOverFieldVar(t)
		}
		if !specialDenomCoprime(a, p) {
			return nil, nil, nil, nil, rdeUndecidedError("special denominator: gcd(a, %v) != 1", p)
		}
		nb, nc, err := specialDenomValuationsParam(b, g, p, t)
		if err != nil {
			return nil, nil, nil, nil, err
		}
		n := specMinInt(0, nc-specMinInt(0, nb))
		if nb == 0 { // possible cancellation
			aRF, err := polyOverFieldToRF(a)
			if err != nil {
				return nil, nil, nil, nil, err
			}
			eta := d.info.Lambda
			if eta == nil || eta.IsZero() {
				return nil, nil, nil, nil, rdeUndecidedError("special denominator: no eta for %s", t)
			}
			if tangent {
				alpha, beta, err := specialDenomRemainderLinearParts(b.Neg().Div(aRF), p, t)
				if err != nil {
					return nil, nil, nil, nil, err
				}
				m, dec, err := d.k.tanSpecialIndex(alpha, beta, eta)
				if err != nil {
					return nil, nil, nil, nil, err
				}
				switch dec {
				case rdeSolved:
					n = specMinInt(n, m)
				case rdeUndecided:
					d.undecided("ParamRdeSpecialDenomTan: is %v*sqrt(-1) + %v = 2s(%v)sqrt(-1) + Dz/z?", alpha, beta, eta)
				}
			} else {
				alpha, err := specialDenomRemainderConstant(b.Neg().Div(aRF), p, t)
				if err != nil {
					return nil, nil, nil, nil, err
				}
				m, dec := d.k.parametricLogDerivative(alpha, eta)
				switch dec {
				case rdeSolved:
					n = specMinInt(n, m)
				case rdeUndecided:
					d.undecided("ParamRdeSpecialDenomExp: is %v = s(%v) + Dz/z?", alpha, eta)
					// A verified witness gives the true s (unique by Lemma 6.2.2).
					if mm, ok := specialDenomIntegerShift(alpha, eta, d.k.D); ok {
						n = specMinInt(n, mm)
					}
				}
			}
		}
		if -n > rdeMaxIndex {
			return nil, nil, nil, nil, rdeUndecidedError("special denominator order %d exceeds the index cap", -n)
		}
		N := specMaxInt(0, -nb)
		res, err := specialParamDenomFinalize(a, b, g, d.D, p, n, N, t)
		if err != nil {
			return nil, nil, nil, nil, err
		}
		gs := make([]*RationalFunc, len(res.G))
		for i, gi := range res.G {
			gs[i] = d.norm(gi)
		}
		return d.reduce(res.A), d.reduce(res.B), gs, d.reduce(res.H), nil
	default:
		// Sect. 7.1 treats the special part only for primitive, hyperexponential and hypertangent
		// monomials. Without it the solutions with special poles are not searched.
		d.undecided("the special part of the denominator is not computed for a %v monomial", d.info.Type)
		bp, err := asPoly()
		if err != nil {
			return nil, nil, nil, nil, err
		}
		return a, bp, g, one, nil
	}
}

// ---------------------------------------------------------------------------------------------
// Polynomial solutions.

// polySolve returns the solutions (c, q), q in k[t], of a Dq + b q = Σ c_i g_i with a, b in k[t],
// g_i in k(t): the gcd step and LinearConstraints (pp.222-226), the degree bound (pp.227-230; n is
// the caller's bound when boundKnown), ParSPDE repeated until deg(a) = 0 (pp.230-231), and the
// polynomial cases (pp.233-244).
func (d *paramRDEDriver) polySolve(a, b *PolyOverField, g []*RationalFunc, n int, boundKnown bool) ([]paramPolySol, error) {
	t := d.t
	m := len(g)
	d.noteFunctionGenerators(append(append(polyCoefficients(a), polyCoefficients(b)...), g...)...)
	a, b = d.reduce(a), d.reduce(b)
	if a.IsZero() {
		return nil, fmt.Errorf("parametric Risch DE: a = 0")
	}
	algField := d.k.algebraicField()

	// gcd(a, b) = 1 (p.222, and after every ParSPDE, p.231).
	gab, err := PolyGCDModuloField(a, b, algField)
	if err != nil {
		return nil, rdeUndecidedError("gcd(a, b): %v", err)
	}
	gab = normalizePolyOverFieldInput(gab)
	if gab.Degree() > 0 {
		qa, ra, err1 := PolyDivideModuloField(a, gab, algField)
		qb, rb, err2 := PolyDivideModuloField(b, gab, algField)
		gabRF, err3 := polyOverFieldToRF(gab)
		if err1 != nil || err2 != nil || err3 != nil ||
			!normalizePolyOverFieldInput(ra).IsZero() || !normalizePolyOverFieldInput(rb).IsZero() {
			return nil, rdeUndecidedError("exact division by gcd(a, b) failed")
		}
		a, b = d.reduce(qa), d.reduce(qb)
		gg := make([]*RationalFunc, m)
		for i, gi := range g {
			gg[i] = d.norm(gi.Div(gabRF))
		}
		g = gg
	}

	// LinearConstraints (p.223): Σ c_i r_i = 0 and a Dq + b q = Σ c_i q_i. The constraints are made
	// constant by ConstantSystem (p.225) and the constants are reparametrized by their kernel.
	gNums := make([]*PolyOverField, m)
	gDens := make([]*PolyOverField, m)
	for i, gi := range g {
		gi = gi.Simplify()
		gNums[i] = normalizePolyOverFieldInput(convertPolyMVToPolyOverField(gi.Num, t))
		gDens[i] = normalizePolyOverFieldInput(convertPolyMVToPolyOverField(gi.Den, t))
		if gDens[i].IsZero() {
			return nil, fmt.Errorf("parametric Risch DE: zero denominator")
		}
	}
	var qs []*PolyOverField
	var kern [][]*RationalFunc
	if m == 0 {
		kern = nil
	} else {
		lc, err := LinearConstraints(gNums, gDens)
		if err != nil {
			return nil, rdeUndecidedError("LinearConstraints: %v", err)
		}
		var rows [][]*RationalFunc
		if lc.M != nil {
			for i := 0; i < lc.M.Rows; i++ {
				row := make([]*RationalFunc, m)
				for j := 0; j < m; j++ {
					row[j] = lc.M.Get(i, j)
				}
				rows = append(rows, row)
			}
		}
		kern, err = d.constantRowsKernel(rows, m)
		if err != nil {
			return nil, err
		}
		for _, v := range kern {
			q := NewPolyOverFieldZero()
			for i := 0; i < m; i++ {
				if v[i].IsZero() {
					continue
				}
				q = q.Add(normalizePolyOverFieldInput(lc.Q[i]).Mul(NewPolyOverFieldConst(v[i])))
			}
			qs = append(qs, d.reduce(q))
		}
	}

	// Degree bound (pp.227-230), the decided Chapter 6 bounds with deg(c) = max deg(q_i).
	if !boundKnown {
		dc := -1
		for _, q := range qs {
			if q.Degree() > dc {
				dc = q.Degree()
			}
		}
		cSyn := NewPolyOverFieldZero()
		if dc >= 0 {
			cSyn = NewPolyOverFieldMonomial(t, rationalOne, dc)
		}
		n, err = d.degreeBound(a, b, cSyn)
		if err != nil {
			return nil, err
		}
		if n > rdeMaxIndex {
			return nil, rdeUndecidedError("degree bound %d exceeds the index cap", n)
		}
	}

	var sub []paramPolySol
	switch {
	case n < 0:
		sub, err = d.polyZeroOnly(qs)
	case a.Degree() > 0:
		// ParSPDE (Theorem 7.1.2, p.231): b r_i + a z_i = q_i with deg r_i < deg a; then
		// p = (q - Σ c_i r_i)/a solves a Dp + (b + Da) p = Σ c_i (z_i - D r_i), deg p <= n - deg a.
		Da, err := d.D.DerivPolyOverField(a)
		if err != nil {
			return nil, err
		}
		bBar := d.reduce(b.Add(Da))
		rs := make([]*PolyOverField, len(qs))
		qBar := make([]*RationalFunc, len(qs))
		for l, q := range qs {
			r, z, err := ExtendedEuclideanWithField(b, a, q, algField)
			if err != nil {
				return nil, rdeUndecidedError("ParSPDE: ExtendedEuclidean(b, a, q): %v", err)
			}
			Dr, err := d.D.DerivPolyOverField(r)
			if err != nil {
				return nil, err
			}
			rs[l] = d.reduce(r)
			qBar[l], err = polyOverFieldToRF(d.reduce(z.Sub(Dr)))
			if err != nil {
				return nil, err
			}
		}
		inner, err := d.polySolve(a, bBar, qBar, n-a.Degree(), true)
		if err != nil {
			return nil, err
		}
		sub = make([]paramPolySol, 0, len(inner))
		for _, s := range inner {
			y := a.Mul(s.y)
			for l, mu := range s.c {
				if mu.IsZero() {
					continue
				}
				y = y.Add(rs[l].Mul(NewPolyOverFieldConst(mu)))
			}
			sub = append(sub, paramPolySol{c: s.c, y: d.reduce(y)})
		}
	default:
		// deg(a) = 0: divide by a (p.231) and solve Dq + b q = Σ c_i q_i (pp.233-244).
		a0 := a.LeadingCoeff()
		if d.zero(a0) != rdeDecidedNoSolution {
			return nil, rdeUndecidedError("leading coefficient %v of a is not a proven unit", a0)
		}
		inv := NewPolyOverFieldConst(d.norm(a0.Inv()))
		bm := d.reduce(b.Mul(inv))
		qm := make([]*PolyOverField, len(qs))
		for l, q := range qs {
			qm[l] = d.reduce(q.Mul(inv))
		}
		sub, err = d.polyRDE(bm, qm, n)
	}
	if err != nil {
		return nil, err
	}
	if m == 0 {
		return d.canonical(sub, 0), nil
	}
	out := make([]paramPolySol, len(sub))
	for i, s := range sub {
		out[i] = paramPolySol{c: constCombination(s.c, kern, m, d.norm), y: s.y}
	}
	return d.canonical(out, m), nil
}

// polyZeroOnly: deg q < 0 forces q = 0 and Σ c_i q_i = 0 (p.234 with n < 0).
func (d *paramRDEDriver) polyZeroOnly(qs []*PolyOverField) ([]paramPolySol, error) {
	K, err := d.coefficientKernel(qs)
	if err != nil {
		return nil, err
	}
	out := make([]paramPolySol, len(K))
	for i, v := range K {
		out[i] = paramPolySol{c: v, y: NewPolyOverFieldZero()}
	}
	return out, nil
}

// polyRDE returns the solutions (c, q), q in k[t] with deg q <= n, of Dq + b q = Σ c_i q_i,
// dispatching per Bronstein pp.233-244 (Lemma 6.5.1 and the cancellation cases).
func (d *paramRDEDriver) polyRDE(b *PolyOverField, qs []*PolyOverField, n int) ([]paramPolySol, error) {
	sols, err := d.polyRDECases(b, qs, n)
	if err != nil {
		return nil, err
	}
	return d.canonical(sols, len(qs)), nil
}

func (d *paramRDEDriver) polyRDECases(b *PolyOverField, qs []*PolyOverField, n int) ([]paramPolySol, error) {
	b = d.reduce(b)
	work := make([]*PolyOverField, len(qs))
	for i, q := range qs {
		work[i] = d.reduce(q)
	}
	if n < 0 {
		return d.polyZeroOnly(work)
	}
	delta := d.delta()
	db := b.Degree()
	switch {
	case !b.IsZero() && (d.isDdt() || db > max(0, delta-1)):
		return d.noCancel1(b, work, n)
	case (d.isDdt() && b.IsZero()) || (delta >= 2 && db < delta-1):
		return d.noCancel2(b, work, n)
	case delta >= 2 && db == delta-1:
		return d.noCancel3(b, work, n)
	default:
		// delta <= 1, b in k and D != d/dt: the Liouvillian cancellation case (pp.241-242).
		return d.cancelLiouvillian(b, work, n)
	}
}

// combineSols maps solutions over directions (whose constants are the vectors dirs) back to the
// original constants: c = Σ_l κ_l dirs[l].
func (d *paramRDEDriver) solsFromKernel(K [][]*RationalFunc, cs [][]*RationalFunc, ys []*PolyOverField, m int) []paramPolySol {
	out := make([]paramPolySol, 0, len(K))
	for _, kappa := range K {
		y := NewPolyOverFieldZero()
		for l, kl := range kappa {
			if kl.IsZero() || ys[l] == nil {
				continue
			}
			y = y.Add(ys[l].Mul(NewPolyOverFieldConst(kl)))
		}
		out = append(out, paramPolySol{c: constCombination(kappa, cs, m, d.norm), y: d.reduce(y)})
	}
	return out
}

// noCancel1 is ParamPolyRischDENoCancel1 (p.234).
func (d *paramRDEDriver) noCancel1(b *PolyOverField, qs []*PolyOverField, n int) ([]paramPolySol, error) {
	if b.IsZero() {
		return nil, fmt.Errorf("ParamPolyRischDENoCancel1: b must be nonzero")
	}
	m := len(qs)
	work := append([]*PolyOverField(nil), qs...)
	h := make([]*PolyOverField, m)
	for i := range h {
		h[i] = NewPolyOverFieldZero()
	}
	db, bd := b.Degree(), b.LeadingCoeff()
	for N := n; N >= 0; N-- {
		for i := 0; i < m; i++ {
			s := d.norm(getCoeffAtDegree(work[i], N+db).Div(bd))
			if s.IsZero() {
				continue
			}
			term := NewPolyOverFieldMonomial(d.t, s, N)
			h[i] = h[i].Add(term)
			lt, err := d.L(b, term)
			if err != nil {
				return nil, err
			}
			work[i] = d.reduce(work[i].Sub(lt))
		}
	}
	// The remaining constraints Σ c_i q_i = 0.
	K, err := d.coefficientKernel(work)
	if err != nil {
		return nil, err
	}
	return d.solsFromKernel(K, identityBasis(m), h, m), nil
}

// noCancel2 is ParamPolyRischDENoCancel2 (p.238), including the b in k branch (7.20), which
// solves the PARAMETRIC equation Dy + b y = Σ c_i q_i(0) in k recursively.
func (d *paramRDEDriver) noCancel2(b *PolyOverField, qs []*PolyOverField, n int) ([]paramPolySol, error) {
	m := len(qs)
	lambda, err := rdeLeadingCoefficientOfDt(d.D, d.t)
	if err != nil {
		return nil, err
	}
	delta := d.delta()
	work := append([]*PolyOverField(nil), qs...)
	h := make([]*PolyOverField, m)
	for i := range h {
		h[i] = NewPolyOverFieldZero()
	}
	for N := n; N > 0; N-- {
		den := d.norm(NewRationalFuncFromInt(N).Mul(lambda))
		for i := 0; i < m; i++ {
			s := d.norm(getCoeffAtDegree(work[i], N+delta-1).Div(den))
			if s.IsZero() {
				continue
			}
			term := NewPolyOverFieldMonomial(d.t, s, N)
			h[i] = h[i].Add(term)
			lt, err := d.L(b, term)
			if err != nil {
				return nil, err
			}
			work[i] = d.reduce(work[i].Sub(lt))
		}
	}
	if b.Degree() > 0 {
		db, bd := b.Degree(), b.LeadingCoeff()
		for i := 0; i < m; i++ {
			s := d.norm(getCoeffAtDegree(work[i], db).Div(bd))
			if s.IsZero() {
				continue
			}
			term := NewPolyOverFieldConst(s)
			h[i] = h[i].Add(term)
			lt, err := d.L(b, term)
			if err != nil {
				return nil, err
			}
			work[i] = d.reduce(work[i].Sub(lt))
		}
		K, err := d.coefficientKernel(work)
		if err != nil {
			return nil, err
		}
		return d.solsFromKernel(K, identityBasis(m), h, m), nil
	}
	// b in k: (7.20) Dy0 + b y0 = Σ c_i q_i(0) in k.
	b0 := getCoeffAtDegree(b, 0)
	q0 := make([]*RationalFunc, m)
	for i := range work {
		q0[i] = getCoeffAtDegree(work[i], 0)
	}
	inK, err := d.solveInK(b0, q0)
	if err != nil {
		return nil, err
	}
	sub := make([]paramPolySol, len(inK))
	for l, s := range inK {
		sub[l] = paramPolySol{c: s.c, y: NewPolyOverFieldConst(s.y)}
	}
	return d.assembleLower(b, work, h, sub)
}

// assembleLower combines solutions (c, y_low) of the remaining low-degree problem with the
// accumulated high-degree parts h: the candidate q = y_low + Σ c_i h_i solves the original equation
// iff R = Σ c_i work_i - L(y_low) = 0 in k[t] (p.237, p.241); the kernel of the coefficients of R
// selects the solutions.
func (d *paramRDEDriver) assembleLower(b *PolyOverField, work, h []*PolyOverField, sub []paramPolySol) ([]paramPolySol, error) {
	m := len(work)
	R := make([]*PolyOverField, len(sub))
	ys := make([]*PolyOverField, len(sub))
	cs := make([][]*RationalFunc, len(sub))
	for l, s := range sub {
		r := NewPolyOverFieldZero()
		y := s.y
		for i := 0; i < m; i++ {
			ci := s.c[i]
			if ci.IsZero() {
				continue
			}
			r = r.Add(work[i].Mul(NewPolyOverFieldConst(ci)))
			y = y.Add(h[i].Mul(NewPolyOverFieldConst(ci)))
		}
		ly, err := d.L(b, s.y)
		if err != nil {
			return nil, err
		}
		R[l] = d.reduce(r.Sub(ly))
		ys[l] = d.reduce(y)
		cs[l] = s.c
	}
	K, err := d.coefficientKernel(R)
	if err != nil {
		return nil, err
	}
	return d.solsFromKernel(K, cs, ys, m), nil
}

// solveInK solves Dy + f y = Σ c_i g_i in k, recording an undecided sub-problem. A failure leaves
// the empty spanning set (the zero solution only), which is a sound but incomplete answer.
func (d *paramRDEDriver) solveInK(f *RationalFunc, g []*RationalFunc) ([]paramSol, error) {
	sols, complete, reason, err := d.k.paramSolve(f, g)
	if err != nil {
		if errors.Is(err, errRischDEAlgebraicCoefficientField) {
			return nil, err
		}
		d.undecided("parametric Risch DE in k: %v", err)
		return nil, nil
	}
	if !complete {
		if reason == "" {
			reason = "not decided"
		}
		d.undecided("parametric Risch DE Dy + (%v)y = Σ c_i g_i in k: %s", f, reason)
	}
	return sols, nil
}

// noCancel3 treats delta >= 2 and deg b = delta-1 (pp.239-241): the coefficient of t^(N+delta-1)
// gives (N lambda + lc(b)) y_N, so the loop of NoCancel2 runs with that divisor until
// N = -lc(b)/lambda, where the cancellation algorithms take over.
func (d *paramRDEDriver) noCancel3(b *PolyOverField, qs []*PolyOverField, n int) ([]paramPolySol, error) {
	m := len(qs)
	lambda, err := rdeLeadingCoefficientOfDt(d.D, d.t)
	if err != nil {
		return nil, err
	}
	delta := d.delta()
	lcb := b.LeadingCoeff()
	work := append([]*PolyOverField(nil), qs...)
	h := make([]*PolyOverField, m)
	for i := range h {
		h[i] = NewPolyOverFieldZero()
	}
	for N := n; N >= 0; N-- {
		den := d.norm(NewRationalFuncFromInt(N).Mul(lambda).Add(lcb))
		switch d.zero(den) {
		case rdeSolved:
			// N = -lc(b)/lambda > 0: the cancellation case (p.240).
			if rdeIsTangent(d.info) && delta == 2 {
				sub, err := d.tanCancel(b, work, N)
				if err != nil {
					return nil, err
				}
				return d.assembleLower(b, work, h, sub)
			}
			// Bronstein p.242: there is no general algorithm for a nonlinear monomial. Searching
			// with y_N = 0 below is an exact restriction of the ansatz.
			d.undecided("nonlinear cancellation at degree %d (Bronstein p.242 gives no general algorithm)", N)
			continue
		case rdeUndecided:
			d.undecided("is %d*(%v) + %v = 0?", N, lambda, lcb)
			continue
		}
		for i := 0; i < m; i++ {
			s := d.norm(getCoeffAtDegree(work[i], N+delta-1).Div(den))
			if s.IsZero() {
				continue
			}
			term := NewPolyOverFieldMonomial(d.t, s, N)
			h[i] = h[i].Add(term)
			lt, err := d.L(b, term)
			if err != nil {
				return nil, err
			}
			work[i] = d.reduce(work[i].Sub(lt))
		}
	}
	K, err := d.coefficientKernel(work)
	if err != nil {
		return nil, err
	}
	return d.solsFromKernel(K, identityBasis(m), h, m), nil
}

// tanCancel solves Dq + b q = Σ c_i q_i, deg q <= n, for a hypertangent t (Dt = eta(t^2+1)) and
// b = b0 - n·eta·t (the hypertangent cancellation case, pp.244-245). Projecting to
// k[t]/(t^2+1) ≅ k(sqrt(-1)) gives (7.28) D q* + (b0 - n eta sqrt(-1)) q* = Σ c_i q_i(sqrt(-1)),
// whose real and imaginary parts are the coupled system (7.29). With q* = Σ d_j h_j,
// r_j = h_j0 + h_j1 t, the quotient h = (q - Σ d_j r_j)/(t^2+1) solves
// Dh + (b0 - (n-2) eta t) h = Σ c_i q̄_i - Σ d_j r̄_j with deg h <= n - 2.
//
// Over a field of constants (D = 0 on k, sqrt(-1) not in k), (7.29) is the linear system
// [b0, n eta; -n eta, b0](u, v) = Σ c_i (q_i0, q_i1), whose determinant b0^2 + n^2 eta^2 is nonzero
// because sqrt(-1) is not in k; the case is then complete. Over a non-constant k (7.29) is a
// parametric coupled differential system, for which Bronstein gives no algorithm (p.245: "the
// algorithm of Chap. 8 can be generalized"). That case is a documented CLAUDE.md §7 gap: only the
// directions in which the non-parametric hypertangent cancellation solver (p.215) finds a solution
// are returned, and the step is recorded as undecided.
func (d *paramRDEDriver) tanCancel(b *PolyOverField, qs []*PolyOverField, n int) ([]paramPolySol, error) {
	m := len(qs)
	t := d.t
	eta := d.info.Lambda
	if eta == nil || eta.IsZero() {
		return nil, rdeUndecidedError("hypertangent cancellation: no eta")
	}
	b0 := getCoeffAtDegree(b, 0)
	one := NewPolyOverFieldConst(rationalOne)
	tp := NewPolyOverFieldVar(t)
	p := tp.Mul(tp).Add(one)

	if !d.k.constant || !d.k.sqrtMinusOneExcluded() {
		d.undecided("hypertangent cancellation at degree %d over a non-constant k: (7.29) is a parametric coupled system (Bronstein p.245)", n)
		var out []paramPolySol
		for i := 0; i < m; i++ {
			if d.polyZero(qs[i]) == rdeSolved {
				c := zeroVector(m)
				c[i] = rationalOne
				out = append(out, paramPolySol{c: c, y: NewPolyOverFieldZero()})
				continue
			}
			q, dec, err := polyRischDECancelTanDecide(b0, qs[i], d.D, t, n, d.field)
			if err != nil || dec != rdeSolved || q == nil {
				continue
			}
			c := zeroVector(m)
			c[i] = rationalOne
			out = append(out, paramPolySol{c: c, y: d.reduce(q)})
		}
		return out, nil
	}

	nEta := d.norm(NewRationalFuncFromInt(n).Mul(eta))
	det := d.norm(b0.Mul(b0).Add(nEta.Mul(nEta)))
	if d.zero(det) != rdeDecidedNoSolution {
		return nil, rdeUndecidedError("hypertangent cancellation: is b0^2 + (n eta)^2 = %v nonzero?", det)
	}
	rs := make([]*PolyOverField, m)
	qNext := make([]*PolyOverField, m)
	for i := 0; i < m; i++ {
		_, rem, err := PolyDivideModuloField(qs[i], p, d.k.algebraicField())
		if err != nil {
			return nil, err
		}
		q0, q1 := getCoeffAtDegree(rem, 0), getCoeffAtDegree(rem, 1)
		u := d.norm(b0.Mul(q0).Sub(nEta.Mul(q1)).Div(det))
		v := d.norm(nEta.Mul(q0).Add(b0.Mul(q1)).Div(det))
		r := d.reduce(NewPolyOverFieldConst(u).Add(NewPolyOverFieldMonomial(t, v, 1)))
		lr, err := d.L(b, r)
		if err != nil {
			return nil, err
		}
		quo, rem2, err := PolyDivideModuloField(d.reduce(qs[i].Sub(lr)), p, d.k.algebraicField())
		if err != nil {
			return nil, err
		}
		if d.polyZero(rem2) != rdeSolved {
			return nil, rdeUndecidedError("hypertangent cancellation: q_i - L(r_i) is not divisible by t^2+1")
		}
		rs[i] = r
		qNext[i] = d.reduce(quo)
	}
	bNext := d.reduce(NewPolyOverFieldConst(b0).Sub(NewPolyOverFieldMonomial(t, d.norm(NewRationalFuncFromInt(n-2).Mul(eta)), 1)))
	inner, err := d.polyRDE(bNext, qNext, n-2)
	if err != nil {
		return nil, err
	}
	out := make([]paramPolySol, 0, len(inner))
	for _, s := range inner {
		y := p.Mul(s.y)
		for i := 0; i < m; i++ {
			if s.c[i].IsZero() {
				continue
			}
			y = y.Add(rs[i].Mul(NewPolyOverFieldConst(s.c[i])))
		}
		out = append(out, paramPolySol{c: s.c, y: d.reduce(y)})
	}
	return out, nil
}

// cancelLiouvillian is the Liouvillian cancellation case (pp.241-242): delta <= 1, b in k and
// D != d/dt. For every degree N from n down to 0 the coefficient y_N solves the PARAMETRIC
// equation (7.22) Dy + b y = Σ (constants)·coefficient(·, t^N) (primitive t) or (7.23)
// Dy + (b + N Dt/t) y = ... (hyperexponential t) in k, whose constants are those of the previous
// levels. The directions are reparametrized by the solution space of each level, so they stay at
// most one more than before.
func (d *paramRDEDriver) cancelLiouvillian(b *PolyOverField, qs []*PolyOverField, n int) ([]paramPolySol, error) {
	m := len(qs)
	b0 := getCoeffAtDegree(b, 0)
	eta := d.info.Eta
	hyper := d.info.Type == MonomialTypeHyperexponential
	if hyper {
		eta = d.info.Lambda
		if eta == nil || eta.IsZero() {
			return nil, rdeUndecidedError("Liouvillian cancellation: no eta")
		}
	}
	// Directions: constants cs[l] (vectors in Const^m), accumulated solution part acc[l], and
	// remaining right-hand side R[l] = Σ_i cs[l]_i q_i - L(acc[l]).
	cs := identityBasis(m)
	acc := make([]*PolyOverField, m)
	R := make([]*PolyOverField, m)
	for i := 0; i < m; i++ {
		acc[i] = NewPolyOverFieldZero()
		R[i] = qs[i]
	}
	for N := n; N >= 0; N-- {
		beta := b0
		if hyper {
			beta = d.norm(b0.Add(NewRationalFuncFromInt(N).Mul(eta)))
		}
		gN := make([]*RationalFunc, len(R))
		for l := range R {
			gN[l] = getCoeffAtDegree(R[l], N)
		}
		inK, err := d.solveInK(beta, gN)
		if err != nil {
			return nil, err
		}
		nextCs := make([][]*RationalFunc, 0, len(inK))
		nextAcc := make([]*PolyOverField, 0, len(inK))
		nextR := make([]*PolyOverField, 0, len(inK))
		for _, s := range inK {
			term := NewPolyOverFieldMonomial(d.t, s.y, N)
			lt, err := d.L(b, term)
			if err != nil {
				return nil, err
			}
			a := term
			r := NewPolyOverFieldZero().Sub(lt)
			for l, mu := range s.c {
				if mu.IsZero() {
					continue
				}
				muP := NewPolyOverFieldConst(mu)
				a = a.Add(acc[l].Mul(muP))
				r = r.Add(R[l].Mul(muP))
			}
			nextCs = append(nextCs, constCombination(s.c, cs, m, d.norm))
			nextAcc = append(nextAcc, d.reduce(a))
			nextR = append(nextR, d.reduce(r))
		}
		cs, acc, R = nextCs, nextAcc, nextR
		if len(cs) == 0 {
			return nil, nil
		}
	}
	// What remains must vanish identically (the coefficients above n included).
	K, err := d.coefficientKernel(R)
	if err != nil {
		return nil, err
	}
	return d.solsFromKernel(K, cs, acc, m), nil
}

// ---------------------------------------------------------------------------------------------
// Public shapes.

// verifyPoly checks a Dq + b q = Σ c_i q_i (polynomials) and Dc_i = 0.
func (d *paramRDEDriver) verifyPoly(a, b *PolyOverField, qs []*PolyOverField, s paramPolySol) rdeDecision {
	dy, err := d.D.DerivPolyOverField(s.y)
	if err != nil {
		return rdeUndecided
	}
	res := a.Mul(dy).Add(b.Mul(s.y))
	for i, c := range s.c {
		if c == nil || c.IsZero() {
			continue
		}
		if d.zero(d.norm(d.D.DerivRationalFunc(c))) != rdeSolved {
			return rdeUndecided
		}
		res = res.Sub(qs[i].Mul(NewPolyOverFieldConst(c)))
	}
	return d.polyZero(d.reduce(res))
}

// paramPolyBronsteinForm writes a spanning set as Bronstein's (h_1..h_r, A): h_l = y^(l) and
// A = [I_m | -C] (rows c_i - Σ_l c_i^(l) d_l = 0), so that (c, q) is a solution iff
// q = Σ d_l h_l with A·(c, d)^T = 0.
func paramPolyBronsteinForm(sols []paramPolySol, m int) *ParamPolyRischDEResult {
	K := len(sols)
	H := make([]*PolyOverField, K)
	for l, s := range sols {
		H[l] = s.y
	}
	if m == 0 {
		return &ParamPolyRischDEResult{H: H, A: &RFMatrix{Rows: 0, Cols: K}, HasSolution: true}
	}
	A := NewRFMatrix(m, m+K)
	for i := 0; i < m; i++ {
		A.Set(i, i, rationalOne)
		for l, s := range sols {
			if s.c[i] != nil && !s.c[i].IsZero() {
				A.Set(i, m+l, s.c[i].Neg())
			}
		}
	}
	return &ParamPolyRischDEResult{H: H, A: A, HasSolution: true}
}

// paramPolyEntry builds the driver for a polynomial parametric equation over k[t] and checks that
// the coefficients lie in k(t).
func paramPolyEntry(D *DiffOperator, field *DifferentialField, t string, polys ...*PolyOverField) (*paramRDEDriver, error) {
	d, removed, err := newParamRDEDriver(D, field, t, 0)
	if err != nil {
		return nil, err
	}
	var coeffs []*RationalFunc
	for _, p := range polys {
		coeffs = append(coeffs, polyCoefficients(p)...)
	}
	if v := paramRDEOutsideField(removed, t, coeffs...); v != "" {
		return nil, rdeUndecidedError("parametric Risch DE: a coefficient mentions %s, which is not in k(%s)", v, t)
	}
	d.noteFunctionGenerators(coeffs...)
	return d, nil
}

// paramPolyResult finishes a public polynomial-level computation: every element is verified, and
// an incomplete space is an explicit limitation (never a complete answer).
func (d *paramRDEDriver) paramPolyResult(b *PolyOverField, qs []*PolyOverField, sols []paramPolySol, err error) (*ParamPolyRischDEResult, error) {
	if err != nil {
		if errors.Is(err, ErrRischDEUndecided) {
			return nil, &ParamPolyRDELimitationError{FieldVar: d.t, Delta: d.delta(), Kind: "undecided sub-problem", Details: err.Error()}
		}
		return nil, err
	}
	one := NewPolyOverFieldConst(rationalOne)
	for _, s := range sols {
		if d.verifyPoly(one, b, qs, s) != rdeSolved {
			return nil, &ParamPolyRDELimitationError{FieldVar: d.t, Delta: d.delta(), Kind: "unverified basis element",
				Details: fmt.Sprintf("(%v, %v) does not satisfy the equation", s.c, s.y)}
		}
	}
	if !d.decided() {
		return nil, &ParamPolyRDELimitationError{FieldVar: d.t, Delta: d.delta(), Kind: "undecided step", Details: d.reason()}
	}
	return paramPolyBronsteinForm(d.canonical(sols, len(qs)), len(qs)), nil
}

// rischDEParametricCh7 is RischDEParametric: a Dy + b y = g + Σ c_i w_i with y in k[t],
// deg y <= n, c_i in Const(k), and the forcing coefficient of g pinned to 1.
func rischDEParametricCh7(a, b, g *PolyOverField, ws []*PolyOverField, D *DiffOperator, t string, n int, field *DifferentialField) (*PolyOverField, []*RationalFunc, bool, error) {
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)
	g = normalizePolyOverFieldInput(g)
	w := make([]*PolyOverField, len(ws))
	for i, wi := range ws {
		w[i] = normalizePolyOverFieldInput(wi)
	}
	if a.IsZero() {
		return nil, nil, false, fmt.Errorf("RischDEParametric: a must be nonzero")
	}
	if g.IsZero() {
		// The forcing term is 0, so y = 0 with every c_i = 0 is a solution.
		return NewPolyOverFieldZero(), zeroVector(len(w)), true, nil
	}
	d, err := paramPolyEntry(D, field, t, append([]*PolyOverField{a, b, g}, w...)...)
	if err != nil {
		return nil, nil, false, fmt.Errorf("RischDEParametric: %w", err)
	}
	all := append([]*PolyOverField{g}, w...)
	gs := make([]*RationalFunc, len(all))
	for i, p := range all {
		if gs[i], err = polyOverFieldToRF(p); err != nil {
			return nil, nil, false, err
		}
	}
	sols, err := d.polySolve(a, b, gs, n, true)
	if err != nil {
		if errors.Is(err, ErrRischDEUndecided) || errors.Is(err, errRischDEAlgebraicCoefficientField) {
			return nil, nil, false, fmt.Errorf("RischDEParametric: %w", err)
		}
		return nil, nil, false, fmt.Errorf("%w: RischDEParametric: %v", ErrRischDEUndecided, err)
	}
	y, cs, found, err := d.pinForcing(sols, len(all))
	if err != nil {
		return nil, nil, false, fmt.Errorf("RischDEParametric: %w", err)
	}
	if !found {
		if d.decided() {
			return nil, nil, false, nil
		}
		return nil, nil, false, rdeUndecidedError("RischDEParametric: no solution found with the forcing coefficient 1, but %s", d.reason())
	}
	if d.verifyPoly(a, b, all, paramPolySol{c: cs, y: y}) != rdeSolved {
		return nil, nil, false, rdeUndecidedError("RischDEParametric: the particular solution %v does not verify", y)
	}
	return y, cs[1:], true, nil
}

// pinForcing returns an element of the span with c_0 = 1 (see pinForcingCoefficient).
func (d *paramRDEDriver) pinForcing(sols []paramPolySol, m int) (*PolyOverField, []*RationalFunc, bool, error) {
	return pinForcingCoefficient(sols, m, d.zero, d.norm, d.reduce)
}

// pinForcingCoefficient returns an element of the span of sols with c_0 = 1: the spanning set is
// brought to reduced echelon form on its constants, and the row with its pivot in column 0 has
// c_0 = 1 and 0 in every other pivot column (so the remaining constants are 0 wherever the span
// allows it). found = false means c_0 = 0 on the whole span.
func pinForcingCoefficient(sols []paramPolySol, m int, zero func(*RationalFunc) rdeDecision, norm func(*RationalFunc) *RationalFunc, reduce func(*PolyOverField) *PolyOverField) (*PolyOverField, []*RationalFunc, bool, error) {
	if len(sols) == 0 || m == 0 {
		return nil, nil, false, nil
	}
	rows := make([][]*RationalFunc, len(sols))
	ys := make([]*PolyOverField, len(sols))
	for l, s := range sols {
		rows[l] = make([]*RationalFunc, m)
		for j := 0; j < m; j++ {
			rows[l][j] = rationalZero
			if j < len(s.c) && s.c[j] != nil {
				rows[l][j] = norm(s.c[j])
			}
		}
		ys[l] = s.y
	}
	r := 0
	for col := 0; col < m && r < len(rows); col++ {
		piv := -1
		for i := r; i < len(rows) && piv < 0; i++ {
			switch zero(rows[i][col]) {
			case rdeDecidedNoSolution:
				piv = i
			case rdeUndecided:
				return nil, nil, false, rdeUndecidedError("is %v zero?", rows[i][col])
			}
		}
		if piv < 0 {
			if col == 0 {
				return nil, nil, false, nil
			}
			continue
		}
		rows[r], rows[piv] = rows[piv], rows[r]
		ys[r], ys[piv] = ys[piv], ys[r]
		inv := rows[r][col].Inv()
		for j := range rows[r] {
			rows[r][j] = norm(rows[r][j].Mul(inv))
		}
		ys[r] = reduce(ys[r].Mul(NewPolyOverFieldConst(inv)))
		for i := range rows {
			if i == r || rows[i][col].IsZero() {
				continue
			}
			factor := rows[i][col]
			for j := range rows[i] {
				rows[i][j] = norm(rows[i][j].Sub(factor.Mul(rows[r][j])))
			}
			ys[i] = reduce(ys[i].Sub(ys[r].Mul(NewPolyOverFieldConst(factor))))
		}
		r++
	}
	// Column 0 had a pivot, which is row 0.
	return ys[0], rows[0], true, nil
}

// limitedIntegrateInCoefficientField solves the limited integration problem a = Db + c·Dt
// (Bronstein §7.2, eq. (7.30) with one w) for b in k and c in Const(k), k the coefficient field of
// the monomial t. Bronstein p.245: "Equation (7.30) can be considered a parametric Risch
// differential equation for v and can be solved by the algorithm of Sect. 7.1": here
// Dy + 0·y = c_0·a + c_1·(-Dt) in k, with the forcing coefficient c_0 pinned to 1, so b = y and
// c = c_1. rdeDecidedNoSolution is a proof (the solution space was computed completely);
// rdeUndecided carries the reason. Every returned (b, c) satisfies Db + c·Dt = a and Dc = 0.
func limitedIntegrateInCoefficientField(a, Dt *RationalFunc, D *DiffOperator, field *DifferentialField, t string) (*RationalFunc, *RationalFunc, rdeDecision, string) {
	if D == nil || t == "" || Dt == nil || Dt.IsZero() {
		return nil, nil, rdeUndecided, "no derivation, monomial or Dt"
	}
	if a == nil {
		a = rationalZero
	}
	k, removed, err := newRDECoeffField(D, field, t, 0)
	if err != nil {
		return nil, nil, rdeUndecided, err.Error()
	}
	if v := paramRDEOutsideField(removed, "", a, Dt); v != "" {
		return nil, nil, rdeUndecided, fmt.Sprintf("the data mention %s, which is not in the coefficient field of %s", v, t)
	}
	a, Dt = k.norm(a), k.norm(Dt)
	sols, complete, reason, err := k.paramSolve(rationalZero, []*RationalFunc{a, Dt.Neg()})
	if err != nil {
		return nil, nil, rdeUndecided, err.Error()
	}
	polySols := make([]paramPolySol, len(sols))
	for l, s := range sols {
		polySols[l] = paramPolySol{c: s.c, y: NewPolyOverFieldConst(s.y)}
	}
	y, cs, found, err := pinForcingCoefficient(polySols, 2, k.zeroStatus, k.norm, normalizePolyOverFieldInput)
	if err != nil {
		return nil, nil, rdeUndecided, err.Error()
	}
	if !found {
		if complete {
			return nil, nil, rdeDecidedNoSolution, ""
		}
		if reason == "" {
			reason = "not decided"
		}
		return nil, nil, rdeUndecided, reason
	}
	b := k.norm(getCoeffAtDegree(y, 0))
	c := k.norm(cs[1])
	if k.zeroStatus(k.norm(D.DerivRationalFunc(c))) != rdeSolved {
		return nil, nil, rdeUndecided, fmt.Sprintf("c = %v is not a proven constant", c)
	}
	if k.zeroStatus(k.norm(D.DerivRationalFunc(b).Add(c.Mul(Dt)).Sub(a))) != rdeSolved {
		return nil, nil, rdeUndecided, fmt.Sprintf("(b, c) = (%v, %v) does not verify", b, c)
	}
	return b, c, rdeSolved, ""
}

// CoefficientFieldLimitedIntegration is the outcome of LimitedIntegrateInCoefficientField. Exactly
// one of Solved, ProvedNoSolution holds, or neither (undecided, with Reason).
type CoefficientFieldLimitedIntegration struct {
	// B and C satisfy a = D(B) + C·Dt with D(C) = 0, both checked exactly; set iff Solved.
	B, C *RationalFunc
	// Solved: a solution in the coefficient field k of t was found and verified.
	Solved bool
	// ProvedNoSolution: the parametric Risch DE computed the COMPLETE solution space of
	// Dy = c_0·a − c_1·Dt over k and no element has c_0 = 1, so no b ∈ k, c ∈ Const(k) exist.
	ProvedNoSolution bool
	// Reason explains an undecided outcome (neither flag set).
	Reason string
}

// LimitedIntegrateInCoefficientField is the exported form of limitedIntegrateInCoefficientField:
// it decides a = D(b) + c·Dt for b in k, the coefficient field below the monomial t (every generator
// at or above t removed, via the field tower when field lists t and via the derivation otherwise),
// and c in Const(k). ProvedNoSolution is a proof only in that sense: no b in k and c in Const(k);
// the caller is responsible for any descent from a larger field (e.g. a trace argument). Every
// failure of the Chapter 7 solver to decide, including an algebraic coefficient field, is
// undecided, never a negative answer.
func LimitedIntegrateInCoefficientField(a, Dt *RationalFunc, D *DiffOperator, field *DifferentialField, t string) CoefficientFieldLimitedIntegration {
	b, c, dec, why := limitedIntegrateInCoefficientField(a, Dt, D, field, t)
	switch dec {
	case rdeSolved:
		return CoefficientFieldLimitedIntegration{B: b, C: c, Solved: true}
	case rdeDecidedNoSolution:
		return CoefficientFieldLimitedIntegration{ProvedNoSolution: true}
	default:
		if why == "" {
			why = "not decided"
		}
		return CoefficientFieldLimitedIntegration{Reason: why}
	}
}
