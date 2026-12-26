package algebraic

import (
	"math/big"
	"strings"

	"ferratica/polynomial"
)

// mixedExpLowerField certifies the entire prefix k below θ, including generators
// absent from η but present in f. Bronstein, Symbolic Integration I, Cor. 9.3.1
// (p.284), (9.8) and (9.9): adjoining log u or exp u is allowed precisely
// when Du/u or Du is independent over Q of all preceding columns. Full rank
// certifies every prefix by induction, starting at Q(x), D(x)=1. In particular
// a dependent lower generator must not become a new formal indeterminate.
func mixedExpLowerField(ext *AlgebraicExtension, D *polynomial.DiffOperator, field *polynomial.DifferentialField) *polynomial.DifferentialField {
	if ext == nil || field == nil || D == nil || field.DerivOp == nil || field.HasAlgebraicConstants() ||
		field.BaseVar == "" || D.VarDeriv[field.BaseVar] == nil || !D.VarDeriv[field.BaseVar].IsOne() ||
		field.DerivOp.VarDeriv[field.BaseVar] == nil || !field.DerivOp.VarDeriv[field.BaseVar].IsOne() {
		return nil
	}
	known := map[string]bool{field.BaseVar: true}
	var columns mxPoly
	for i, e := range field.Extensions {
		if e == nil || e.Var == "" || e.Var == ext.ExtVar || known[e.Var] || e.OpenDerivative ||
			!mixedExpVariablesIn(e.Operand, known) || D.VarDeriv[e.Var] == nil || field.DerivOp.VarDeriv[e.Var] == nil {
			return nil
		}
		d := D.DerivRationalFunc(e.Operand)
		if d == nil || d.IsZero() {
			return nil
		}
		var expected *polynomial.RationalFunc
		switch e.Type {
		case polynomial.ExtensionExp:
			expected = d.Mul(mxVarRF(e.Var))
		case polynomial.ExtensionLog:
			if e.Operand.IsZero() {
				return nil
			}
			d = d.Div(e.Operand).Simplify()
			expected = d
		default:
			return nil
		}
		if !expected.Sub(D.VarDeriv[e.Var]).Simplify().IsZero() ||
			!expected.Sub(field.DerivOp.VarDeriv[e.Var]).Simplify().IsZero() {
			return nil
		}
		columns = append(columns, d)
		if e.Var == ext.BaseVar {
			if e.Type != polynomial.ExtensionExp || mixedRatRank(mixedExpRows(columns)) != len(columns) {
				return nil
			}
			k := field
			for len(k.Extensions) > i {
				k = k.GetSubField()
			}
			return k
		}
		known[e.Var] = true
	}
	return nil
}

// mixedExpCoefficientField returns the certified field k of coefficients below
// θ: the whole lower tower when mixedExpLowerField certifies it, and otherwise
// Q(x) when η is rational, since Q(x)(θ) needs no independence from the other
// generators (mixedExponentialBase). Callers must check that their
// coefficients lie in the field returned.
func mixedExpCoefficientField(ext *AlgebraicExtension, D *polynomial.DiffOperator, field *polynomial.DifferentialField) *polynomial.DifferentialField {
	if k := mixedExpLowerField(ext, D, field); k != nil {
		return k
	}
	if mixedExponentialBase(ext, D, field) {
		return polynomial.NewDifferentialField(field.BaseVar)
	}
	return nil
}

func mixedExpVariablesIn(r *polynomial.RationalFunc, known map[string]bool) bool {
	if r == nil || r.Num == nil || r.Den == nil || r.Den.IsZero() {
		return false
	}
	vars := map[string]bool{}
	polyMVVariablesInto(r.Num, vars)
	polyMVVariablesInto(r.Den, vars)
	for v := range vars {
		if !known[v] {
			return false
		}
	}
	return true
}

func mixedExpElementOf(r *polynomial.RationalFunc, k *polynomial.DifferentialField) bool {
	if k == nil {
		return false
	}
	known := map[string]bool{k.BaseVar: true}
	for _, e := range k.Extensions {
		known[e.Var] = true
	}
	return mixedExpVariablesIn(r, known)
}

func mixedExpFieldName(k *polynomial.DifferentialField) string {
	vars := []string{k.BaseVar}
	for _, e := range k.Extensions {
		vars = append(vars, e.Var)
	}
	return "Q(" + strings.Join(vars, ")(") + ")"
}

// Clear denominators and compare monomials in the independent variables.
// All columns have rational coefficients. Extending the constants therefore
// changes neither rank nor consistency.
func mixedExpRows(cols mxPoly) [][]*big.Rat {
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	prefix := make([]*polynomial.PolyMV, len(cols)+1)
	prefix[0] = one
	for i, r := range cols {
		prefix[i+1] = prefix[i]
		if !mxRFZero(r) {
			prefix[i+1] = prefix[i].Mul(r.Den)
		}
	}
	table := map[string][]*big.Rat{}
	var rows [][]*big.Rat
	suffix := one
	for i := len(cols) - 1; i >= 0; i-- {
		r := cols[i]
		if mxRFZero(r) {
			continue
		}
		terms := map[string]*big.Rat{}
		mrCollectTerms(prefix[i].Mul(r.Num).Mul(suffix), map[string]int{}, terms)
		suffix = suffix.Mul(r.Den)
		for key, v := range terms {
			row := table[key]
			if row == nil {
				row = make([]*big.Rat, len(cols))
				for j := range row {
					row[j] = new(big.Rat)
				}
				table[key] = row
				rows = append(rows, row)
			}
			row[i].Set(v)
		}
	}
	return rows
}

// towerLogCoefficient decides Bronstein 1990, Def. 2.21 (p.153) over a
// log/exp tower: R = c Dη + Σ c_i Du_i/u_i. Tracing from an algebraic
// extension replaces the u_i by norms. At each level k0(s) a monic
// normal factor contributes a proper simple fraction with constant
// residues, plus deg(factor) Ds/s if s is exponential. Conversely such
// a fraction is the sum of its residues times Dlog(s-root), modulo
// that same Ds/s. The only finite special factor is s itself in the
// exponential case, so include every lower exponential's Ds/s as a
// free column. The constant polynomial part descends to k0. At x
// there is no lower logarithmic derivative except zero.
func (p *mixedExpProblem) towerLogCoefficient(R *polynomial.RationalFunc) (*big.Rat, mixedExpCoefficientStatus) {
	cols := mxPoly{p.etaPrime}
	for _, e := range p.baseField.Extensions {
		if e.Type == polynomial.ExtensionExp {
			cols = append(cols, p.baseField.DerivOp.DerivRationalFunc(e.Operand))
		}
	}
	cols = append(cols, R)
	var rows [][]*big.Rat
	for k := p.baseField; k != nil; k = k.GetSubField() {
		next, constraints, ok := mixedExpLogLevel(cols, k)
		if !ok {
			return nil, mixedExpCoefficientDeclined
		}
		for _, row := range constraints {
			rows = append(rows, mixedExpRows(row)...)
		}
		cols = next
	}
	// A solution with a non-unique first coordinate would invalidate
	// the special residue. Check uniqueness independently of the rank
	// certificate used when adjoining θ.
	kernel := rationalNullspaceBasis(rows, len(cols))
	var c *big.Rat
	for _, v := range kernel {
		last := v[len(v)-1]
		if last.Sign() == 0 {
			if v[0].Sign() != 0 {
				return nil, mixedExpCoefficientDeclined
			}
			continue
		}
		q := new(big.Rat).Quo(new(big.Rat).Neg(v[0]), last)
		if c != nil && c.Cmp(q) != 0 {
			return nil, mixedExpCoefficientDeclined
		}
		c = q
	}
	if c == nil {
		return nil, mixedExpCoefficientUndefined
	}
	return c, mixedExpCoefficientDefined
}

// mixedExpLogLevel returns the linear conditions for the combination
// of cols to be logarithmic modulo the lower field. Work over one
// common denominator B so higher poles can cancel between columns.
func mixedExpLogLevel(cols mxPoly, k *polynomial.DifferentialField) (mxPoly, []mxPoly, bool) {
	s := k.GetTopVariable()
	num, den := make([]mxPoly, len(cols)), make([]mxPoly, len(cols))
	B := mxOne()
	for i, r := range cols {
		var err error
		num[i], den[i], err = mxFromRF(r, s)
		if err != nil {
			return nil, nil, false
		}
		B = mxLCM(B, den[i])
	}
	// H is the product of the distinct normal factors of B. A/B is
	// simple and regular at special places iff B/H divides A.
	H, ok := mxExactDiv(B, mxGCD(B, mxDerivative(B)))
	if !ok {
		return nil, nil, false
	}
	if e := k.GetTopExtension(); e != nil && e.Type == polynomial.ExtensionExp && mxRFZero(mxAt(H, 0)) {
		H = H[1:]
	}
	excess, ok := mxExactDiv(B, H)
	if !ok {
		return nil, nil, false
	}
	D := k.DerivOp
	dCoeff := func(a mxPoly) mxPoly {
		out := make(mxPoly, len(a))
		for i, v := range a {
			out[i] = D.DerivRationalFunc(v)
		}
		return mxDense(out)
	}
	var inv, rootDeriv mxPoly
	if mxDeg(H) > 0 && k.GetTopExtension() != nil {
		// At H(α)=0 the residue is A(α)/DH(α) after cancellation.
		// Test its derivative in k0[α], where Dα=−(D_coeff H)/H_s,
		// not Ds evaluated at α. This works for all roots at once.
		hs, dh := mxDerivative(H), dCoeff(H)
		invHs, ok := mxInvMod(hs, H)
		if !ok {
			return nil, nil, false
		}
		rootDeriv = mxMod(mxMul(mxScale(dh, mxRatConst(-1)), invHs), H)
		ds, err := mxPolyFromRF(D.VarDeriv[s], s)
		if err != nil {
			return nil, nil, false
		}
		inv, ok = mxInvMod(mxAdd(dh, mxMul(hs, ds)), H)
		if !ok {
			return nil, nil, false
		}
	}
	next := make(mxPoly, len(cols))
	var rows []mxPoly
	add := func(i, offset int, a mxPoly) {
		for j, v := range a {
			if mxRFZero(v) {
				continue
			}
			for len(rows) <= offset+j {
				rows = append(rows, make(mxPoly, len(cols)))
			}
			rows[offset+j][i] = v
		}
	}
	for i := range cols {
		scale, ok := mxExactDiv(B, den[i])
		if !ok {
			return nil, nil, false
		}
		q, rem, err := mxDivMod(mxMul(num[i], scale), B)
		if err != nil {
			return nil, nil, false
		}
		next[i] = mxAt(q, 0)
		if k.GetTopExtension() != nil && len(q) > 0 {
			q = q[1:]
		}
		a, bad, err := mxDivMod(rem, excess)
		if err != nil {
			return nil, nil, false
		}
		add(i, 0, bad)
		if inv != nil {
			res := mxMod(mxMul(a, inv), H)
			dr := mxMod(mxAdd(dCoeff(res), mxMul(mxDerivative(res), rootDeriv)), H)
			add(i, mxDeg(excess), dr)
		}
		add(i, mxDeg(B), q)
	}
	return next, rows, true
}

// Integration (Part 2) can use an arbitrary certified log/exp prefix.
// Keep Part 3's Q(x) degree bounds on their original field.
func mixedIntegrationCurveBase(ext *AlgebraicExtension, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (*mrCurve, bool) {
	if cv, ok := mrCurveBase(ext, D, field); ok {
		return cv, true
	}
	k := mixedExpLowerField(ext, D, field)
	if k == nil || len(k.Extensions) == 0 || k.Contains(mixedResultantZVar) || ext.BaseVar == mixedResultantZVar || ext.MinimalPoly == nil {
		return nil, false
	}
	F := ext.MinimalPoly
	if F.Degree() < 2 || F.Var != ext.ExtVar || !F.LeadingCoeff().Simplify().IsOne() {
		return nil, false
	}
	p := &globalAlgebraicPartProblem{ext: ext, D: D, field: field, theta: ext.BaseVar, monomial: polynomial.ExtensionExp}
	if p.setLowerField() != "" || p.setDerivation() != "" {
		return nil, false
	}
	if top := field.GetTopExtension(); top.Type == polynomial.ExtensionAlgebraic && (top.MinimalPoly == nil || !top.MinimalPoly.Sub(F).IsZero()) {
		return nil, false
	}
	cv := &mrCurve{
		x: k.BaseVar, theta: ext.BaseVar, n: F.Degree(), D: D, isExp: true,
		baseField: k, etaPrime: D.DerivRationalFunc(field.GetExtension(ext.BaseVar).Operand),
	}
	return cv, cv.validCoefficients(F, ext.ExtVar)
}

// A solution of the local system must have all its coordinates in k.
// Verify the whole system before lifting it to the integral basis.
func (cv *mrCurve) mixedExpCoupledSolution(A []mxPoly, b mxPoly) (mxPoly, bool) {
	k := cv.baseField
	sys := CoupledODESystem{
		A: make([][]*polynomial.RationalFunc, len(A)), B: make(mxPoly, len(b)),
		D: k.DerivOp, Field: k, FieldVar: k.GetTopVariable(),
	}
	for i, row := range A {
		sys.A[i] = append(mxPoly{}, row...)
		sys.B[i] = mxAt(b, i)
	}
	v, err := sys.Solve()
	if err != nil || len(v) != len(b) || mxIsZero(v) {
		return nil, false
	}
	for i := range v {
		if v[i] == nil {
			v[i] = polynomial.NewRationalZero()
		}
		if !mixedExpElementOf(v[i], k) {
			return nil, false
		}
	}
	for i, row := range A {
		lhs := k.DerivOp.DerivRationalFunc(v[i])
		for j, c := range row {
			lhs = lhs.Add(c.Mul(v[j]))
		}
		if !lhs.Sub(mxAt(b, i)).Simplify().IsZero() {
			return nil, false
		}
	}
	return v, true
}

func mixedExpIntegrateRemainder(r *polynomial.RationalFunc, k *polynomial.DifferentialField, ext *AlgebraicExtension) (*IntegrationResult, string) {
	if !mixedExpElementOf(r, k) {
		return nil, "remainder is outside the certified lower field"
	}
	num, den, ok := thetaFraction(r, k.GetTopVariable())
	if !ok {
		return nil, "cannot read the lower-field remainder"
	}
	res, err := polynomial.Integrate(num, den, k, polynomial.NoOpTracer{})
	if err != nil || res == nil || !res.IsElementary {
		return nil, "the lower-field integral was not obtained"
	}
	return baseFieldResultOnExtension(res, ext, "remainder in k")
}
