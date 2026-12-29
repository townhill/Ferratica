package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// Solve the general (R₁) by restriction of scalars on the basis 1,...,y^(n−1).
// The derivative matrix is usually full. For each coordinate, first bound
// its denominator and numerator degree (mixed_risch_curve_bounds.go).
// Descend in θ, keeping the full family at each row as on pp.164–170.
// Finally impose the original system, including all compatibility equations
// lost by differentiating. Neither a cyclic vector nor a smooth plane model
// is a precondition. All scalar equations use the SAME constants.
func mrCurveBase(ext *AlgebraicExtension, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (*mrCurve, bool) {
	if ext == nil || ext.MinimalPoly == nil || D == nil || field == nil || len(field.Extensions) < 1 || len(field.Extensions) > 2 ||
		field.Extensions[0] == nil || field.Extensions[0].Var != ext.BaseVar || field.BaseVar == mixedResultantZVar || ext.BaseVar == mixedResultantZVar {
		return nil, false
	}
	if len(field.Extensions) == 2 {
		top := field.Extensions[1]
		if top == nil || top.Type != polynomial.ExtensionAlgebraic || top.Var != ext.ExtVar || top.MinimalPoly == nil || !top.MinimalPoly.Sub(ext.MinimalPoly).IsZero() {
			return nil, false
		}
	}
	F := ext.MinimalPoly
	if F.Degree() < 2 || F.Var != ext.ExtVar || F.LeadingCoeff().IsZero() {
		return nil, false
	}
	exp := mixedExponentialBase(ext, D, field)
	if !exp && !mixedRischLogBase(ext, D, field) {
		return nil, false
	}
	cv := &mrCurve{x: field.BaseVar, theta: ext.BaseVar, n: F.Degree(), isExp: exp, D: D, baseField: polynomial.NewDifferentialField(field.BaseVar)}
	cv.etaPrime = D.VarDeriv[cv.theta]
	if exp {
		cv.etaPrime = D.DerivRationalFunc(field.Extensions[0].Operand).Simplify()
	}
	return cv, cv.validCoefficients(F, ext.ExtVar)
}

func (cv *mrCurve) validCoefficients(p *polynomial.PolyOverField, y string) bool {
	if p == nil || p.Degree() > 0 && p.Var != y {
		return false
	}
	inputs := polyOverFieldCoefficients(p)
	for _, c := range inputs {
		if rationalFuncHasVar(c, y) {
			return false
		}
	}
	vars, closed := splitFibreLowerFieldVars(inputs, cv.theta, y, cv.D)
	for _, v := range vars {
		if v != cv.x && (cv.baseField == nil || cv.baseField.GetExtension(v) == nil) {
			return false
		}
	}
	return closed
}

// A monic factorization over Q(x,θ) specializes at every point where
// the coefficients are regular (the localized polynomial ring is
// integrally closed). One irreducible image certifies the field.
// Skip points where the leading coefficient vanishes. If these
// specializations fail, use the full polynomial in all variables.
func (cv *mrCurve) certifyField(F *polynomial.PolyOverField) bool {
	if cv.baseField != nil && len(cv.baseField.Extensions) > 0 {
		vars := []string{cv.x}
		for _, e := range cv.baseField.Extensions {
			vars = append(vars, e.Var)
		}
		return mixedCurveIrreducibleBySpecialization(F, cv.theta, F.Var, vars) != ""
	}
	coeff := coeffsFromPoly(F, cv.n+1)
	for _, u := range mxSpecializationCandidates {
		for _, v := range mxSpecializationCandidates {
			point := map[string]*big.Rat{cv.x: big.NewRat(u, 1), cv.theta: big.NewRat(v, 1)}
			h := make(hzPoly, len(coeff))
			for i, c := range coeff {
				r, why := parametricEvalRationalFunc(c, point)
				if why != "" {
					h = nil
					break
				}
				h[i] = r
			}
			if hzDeg(h) == cv.n && polyOverFieldIrreducibleOverQ(hzToPOF(h, F.Var)) {
				return true
			}
		}
	}
	return cv.certifyByEncoding(coeff)
}

func (cv *mrCurve) connection(f *AlgebraicFunction) ([]mxPoly, bool) {
	ext := f.Extension
	A := make([]mxPoly, cv.n)
	for i := range A {
		A[i] = make(mxPoly, cv.n)
	}
	for j := range A {
		b := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), j), ext)
		db, err := b.Deriv(cv.D)
		if err != nil {
			return nil, false
		}
		for i, c := range coeffsFromPoly(db.Add(f.Mul(b)).Rep, cv.n) {
			A[i][j] = c.Simplify()
		}
	}
	return A, true
}

func (cv *mrCurve) thetaDerivative(p mxPoly) mxPoly {
	q := make(mxPoly, len(p))
	for i, c := range p {
		q[i] = cv.baseField.DerivOp.DerivRationalFunc(c)
	}
	r := mxScale(mxDerivative(p), cv.etaPrime)
	if cv.isExp {
		r = mxMul(r, mxMonomial(polynomial.NewRationalOne(), 1))
	}
	return mxAdd(q, r)
}

func (cv *mrCurve) applyOperator(L mrOperator, p mxPoly) mxPoly {
	var out mxPoly
	for j, a := range L.a {
		out = mxAdd(out, mxMul(a, p))
		if j+1 < len(L.a) {
			p = cv.thetaDerivative(p)
		}
	}
	return out
}

// At θ-degree k, D acts on the top coefficient by D_x + k η'
// for an exponential, and by D_x for a logarithm.
func (cv *mrCurve) shiftedOperator(a mxPoly, k int) mxPoly {
	if !cv.isExp || k == 0 {
		return a
	}
	return mrShiftOperator(cv.baseField.DerivOp, a, cv.etaPrime.Mul(mxRatConst(int64(k))))
}

func mrShiftOperator(D *polynomial.DiffOperator, a mxPoly, shift *polynomial.RationalFunc) mxPoly {
	var out mxPoly
	power := mxOne()
	for _, v := range a {
		out = mxAdd(out, mxScale(power, v))
		next := mxMul(power, mxPoly{shift, polynomial.NewRationalOne()})
		for j, c := range power {
			next[j] = next[j].Add(D.DerivRationalFunc(c)).Simplify()
		}
		power = next
	}
	return out
}

// Complete parametric solution of a scalar differential operator over Q(x).
func (cv *mrCurve) solveScalarX(a, rhs mxPoly) ([]mrSystemSolution, bool) {
	row := append(append(mxPoly{}, a...), rhs...)
	p, ok := mrClearRow(row, cv.x)
	if !ok {
		return nil, false
	}
	den, deg, ok := mrRationalBounds(p[:len(a)], p[len(a):], cv.x)
	if !ok {
		return nil, false
	}
	eq := mxNeg(rhs)
	for len(eq) < len(rhs) {
		eq = append(eq, polynomial.NewRationalZero())
	}
	for k := 0; k <= deg; k++ {
		v := hzToRF(hzShiftUp(hzInt(1), k), den, cv.x)
		sum := polynomial.NewRationalZero()
		for j, c := range a {
			sum = sum.Add(c.Mul(v))
			if j+1 < len(a) {
				v = cv.baseField.DerivOp.DerivRationalFunc(v)
			}
		}
		eq = append(eq, sum.Simplify())
	}
	kernel, ok := mrConstantKernel([]mxPoly{eq}, len(eq), cv.x)
	if !ok {
		return nil, false
	}
	out := make([]mrSystemSolution, len(kernel))
	for i, s := range kernel {
		out[i] = mrSystemSolution{mxPoly{hzToRF(s[len(rhs):], den, cv.x)}, s[:len(rhs)]}
	}
	return out, true
}

func mrLinearCombination(gens []mrSystemSolution, v []*big.Rat) mrSystemSolution {
	g := mrSystemSolution{make(mxPoly, len(gens[0].y)), make([]*big.Rat, len(gens[0].c))}
	for j := range g.c {
		g.c[j] = new(big.Rat)
	}
	for k, r := range v {
		if r.Sign() == 0 {
			continue
		}
		t := polynomial.NewRationalConst(r)
		for j, c := range gens[k].c {
			g.c[j].Add(g.c[j], new(big.Rat).Mul(c, r))
		}
		for j := range g.y {
			g.y[j] = mxAt(g.y, j).Add(mxAt(gens[k].y, j).Mul(t)).Simplify()
		}
	}
	return g
}

func (cv *mrCurve) solveCoordinate(gens []mrSystemSolution, i int, L mrOperator, E mxPoly, degree int) ([]mrSystemSolution, bool) {
	shift, top, _ := L.edge(false)
	for k := degree; k >= 0; k-- {
		rhs := make(mxPoly, len(gens))
		for j, g := range gens {
			u, err := mxPolyFromRF(mxAt(g.y, i), cv.theta)
			if err != nil {
				return nil, false
			}
			t := mxAt(cv.applyOperator(L, u), k+shift).Neg()
			for l, c := range g.c {
				t = t.Add(mxAt(L.rhs[l], k+shift).Mul(polynomial.NewRationalConst(c)))
			}
			rhs[j] = t.Simplify()
		}
		basis, ok := cv.solveLower(cv.shiftedOperator(top, k), rhs)
		if !ok {
			return nil, false
		}
		next := make([]mrSystemSolution, len(basis))
		for j, s := range basis {
			g := mrLinearCombination(gens, s.c)
			g.y[i] = mxAt(g.y, i).Add(s.y[0].Mul(thetaPower(cv.theta, k))).Simplify()
			next[j] = g
		}
		gens = next
		if len(gens) == 0 {
			return nil, true
		}
	}
	den := mxToRF(E, cv.theta)
	for _, g := range gens {
		g.y[i] = g.y[i].Div(den).Simplify()
	}
	return gens, true
}

// Project the entire family onto the original rows over Q. Include the
// forcing parameters in the kernel so a homogeneous direction cannot be
// mistaken for a particular solution.
func (cv *mrCurve) restrictFamily(A, B []mxPoly, gens []mrSystemSolution) ([]mrSystemSolution, bool) {
	var rows []mxPoly
	for i, row := range A {
		residual := make(mxPoly, len(gens))
		for j, g := range gens {
			t := cv.D.DerivRationalFunc(mxAt(g.y, i))
			for k, c := range row {
				t = t.Add(c.Mul(mxAt(g.y, k)))
			}
			for k, c := range g.c {
				t = t.Sub(mxAt(B[k], i).Mul(polynomial.NewRationalConst(c)))
			}
			residual[j] = t.Simplify()
		}
		if len(cv.baseField.Extensions) > 0 {
			rows = append(rows, residual)
			continue
		}
		polys, ok := mrClearTheta(residual, cv.theta)
		if !ok {
			return nil, false
		}
		first := len(rows)
		for j, p := range polys {
			for k, c := range p {
				for len(rows) <= first+k {
					rows = append(rows, make(mxPoly, len(gens)))
				}
				rows[first+k][j] = c
			}
		}
	}
	var kernel [][]*big.Rat
	if len(cv.baseField.Extensions) > 0 {
		var coeffs [][]*big.Rat
		for _, r := range rows {
			coeffs = append(coeffs, mixedExpRows(r)...)
		}
		kernel = rationalNullspaceBasis(coeffs, len(gens))
	} else {
		var ok bool
		kernel, ok = mrConstantKernel(rows, len(gens), cv.x)
		if !ok {
			return nil, false
		}
	}
	out := make([]mrSystemSolution, len(kernel))
	for i, v := range kernel {
		out[i] = mrLinearCombination(gens, v)
	}
	return out, true
}

func (cv *mrCurve) curveSystem(A, B []mxPoly) ([]mrSystemSolution, []string, string) {
	var checked []string
	gens := make([]mrSystemSolution, len(B))
	for k := range B {
		c := make([]*big.Rat, len(B))
		for j := range c {
			c[j] = new(big.Rat)
		}
		c[k].SetInt64(1)
		gens[k] = mrSystemSolution{make(mxPoly, len(A)), c}
	}
	for i := range A {
		row, d, ok := mrScalarRelation(A, B, i, cv.D)
		if !ok {
			return nil, nil, "could not derive the coordinate equation"
		}
		L, E, degree, ok := cv.coordinateBounds(row, d)
		if !ok {
			return nil, nil, fmt.Sprintf("could not certify the bounds of coordinate %d", i)
		}
		checked = append(checked, fmt.Sprintf("coordinate %d has denominator dividing %v and numerator degree at most %d", i, mrAsPolynomial(E, cv.theta), degree))
		gens, ok = cv.solveCoordinate(gens, i, L, E, degree)
		if !ok {
			return nil, nil, fmt.Sprintf("could not solve the coefficient equations of coordinate %d", i)
		}
		if len(gens) == 0 {
			return nil, checked, ""
		}
	}
	gens, ok := cv.restrictFamily(A, B, gens)
	if !ok {
		return nil, nil, "could not verify compatibility of the coordinate equations"
	}
	return gens, checked, ""
}

func solveMixedCurve(f, g *AlgebraicFunction, D *polynomial.DiffOperator, field *polynomial.DifferentialField) *MixedRischOutcome {
	if f == nil || g == nil || f.Extension == nil || f.Extension != g.Extension {
		return nil
	}
	ext := f.Extension
	cv, ok := mrCurveBase(ext, D, field)
	if !ok || !cv.validCoefficients(f.Rep, ext.ExtVar) || !cv.validCoefficients(g.Rep, ext.ExtVar) {
		return nil
	}
	A, ok := cv.connection(f)
	if !ok {
		return nil
	}
	B := []mxPoly{coeffsFromPoly(g.Rep, cv.n)}
	if cv.ordinaryObstruction(A, B[0]) && cv.certifyField(ext.MinimalPoly) {
		return &MixedRischOutcome{Proof: &MixedRischCertificate{
			Proposition: "Bronstein 1990 Part 3, Prop 3.3(ii) in power-basis coordinates",
			Place:       "ordinary normal prime of the differential system",
			Statement:   "a regular connection cannot produce a right side of pole order one",
			Checked:     []string{"certified irreducibility of the defining polynomial over Q(x)(θ)", "simple normal factor of the vector denominator coprime to all connection denominators"},
		}}
	}
	gens, checked, why := cv.curveSystem(A, B)
	if why != "" {
		return &MixedRischOutcome{Declined: why}
	}
	for _, gen := range gens {
		if gen.c[0].Sign() == 0 {
			continue
		}
		z := NewAlgebraicFunction(mrAsPolynomial(mxScale(gen.y, polynomial.NewRationalConst(new(big.Rat).Inv(gen.c[0]))), ext.ExtVar), ext)
		dz, err := z.Deriv(D)
		if err != nil || !polyOverFieldVanishes(dz.Add(f.Mul(z)).Rep.Sub(g.Rep)) {
			return &MixedRischOutcome{Declined: "substitution in the original curve equation failed"}
		}
		return &MixedRischOutcome{Solution: z}
	}
	if !cv.certifyField(ext.MinimalPoly) {
		return &MixedRischOutcome{Declined: "irreducibility of the curve over Q(x)(θ) was not certified"}
	}
	return &MixedRischOutcome{Proof: &MixedRischCertificate{
		Proposition: "Bronstein 1990 Part 3, (R₁)–(R₂) and Lemma 3.8, by restriction of scalars",
		Place:       "all power-basis coordinates over Q(x)(θ)",
		Statement:   "the full solution family has zero multiplier of the right side",
		Checked:     append(checked, "certified irreducibility of the defining polynomial over Q(x)(θ)", "complete rational coefficient equations and compatibility in the original basis"),
	}}
}

// At an ordinary point of the connection a pole of order m>0 of
// the vector gives a pole of order m+1 of DY+AY. If Y is regular
// the result is regular. A simple pole of the forcing is impossible.
func (cv *mrCurve) ordinaryObstruction(A []mxPoly, b mxPoly) bool {
	den := func(row mxPoly) mxPoly {
		out := mxOne()
		for _, v := range row {
			if mxRFZero(v) {
				continue
			}
			n, d, err := mxFromRF(v, cv.theta)
			if err != nil {
				return nil
			}
			q, ok := mxExactDiv(d, mxGCD(n, d))
			if !ok {
				return nil
			}
			out = mxLCM(out, q)
		}
		return out
	}
	g := den(b)
	if mxDeg(g) < 1 {
		return false
	}
	h := mxGCD(g, mxDerivative(g))
	part, ok := mxExactDiv(g, h)
	if !ok {
		return false
	}
	part, ok = mxExactDiv(part, mxGCD(part, h))
	if !ok {
		return false
	}
	if cv.isExp && mxRFZero(mxAt(part, 0)) {
		part = part[1:]
	}
	for _, row := range A {
		if mxDeg(part) < 1 {
			return false
		}
		d := den(row)
		if mxIsZero(d) {
			return false
		}
		part, ok = mxExactDiv(part, mxGCD(part, d))
		if !ok {
			return false
		}
	}
	return mxDeg(part) > 0
}
