package polynomial

import (
	"errors"
	"math/big"
)

// Exact derivative of a Rothstein-Trager log part whose argument is linear in the integration variable,
// without inverting the argument over K(x) (Ferratica-klwpd).
//
// THE TERM. sum_{q(alpha)=0} alpha * log(A1(alpha) x + A0(alpha)), q in K[z] squarefree of degree n, A0, A1
// in K(z) constants of the derivation (K = the constant field, here Q(i)(params)), D(x) = 1. Its derivative
// is sum_alpha alpha A1(alpha) / (A1(alpha) x + A0(alpha)) = sum_alpha alpha / (x - r(alpha)) with
// r = -A0/A1 computed in the algebra E = K[z]/(q) (A1 must be a unit of E, i.e. nonzero at every root).
//
// THE IDENTITY. q squarefree makes E a product of fields (Lang, Algebra, Ch. II Thm 2.1, Chinese remainder
// theorem), so over a splitting field the multiplication maps M_r, M_z of E are simultaneously diagonal
// with eigenvalues r(alpha), alpha. Hence
//
//	sum_alpha alpha / (x - r(alpha)) = Tr(M_z (x I - M_r)^(-1)) = Tr(M_z adj(x I - M_r)) / det(x I - M_r),
//
// and the Faddeev-LeVerrier recursion (B_0 = I, c_k = -Tr(M_r B_(k-1))/k, B_k = M_r B_(k-1) + c_k I) gives
// det(x I - M_r) = x^n + c_1 x^(n-1) + ... + c_n and adj(x I - M_r) = sum_(k<n) B_k x^(n-1-k) (valid in
// characteristic 0; B_n = 0 is checked). Every operation is in K on n x n matrices: the trace method of
// verification_trace.go instead inverts the argument modulo q with coefficients in K(x), which ran for
// minutes on parametric residue polynomials such as (c - i d)^13 z^3 + ... (RUBI 4.3.2 row 1135).
//
// SCOPE. Bare root coefficient (RootCoeffPoly nil), ArgPoly of degree 1 in the base variable of a field
// without extensions (so D(x) = 1 and the coefficients are constants), q of degree >= 2, and a parameter in
// q or the argument (with numeric coefficients the trace is cheap and keeps the job). Anything else, or
// a failed hypothesis (q not squarefree, A1 not a unit of E, B_n != 0), is an error and the caller falls
// back to the trace method.
func differentiateLinearArgLogPartByCharPoly(lp LogPart, zVar string, field *DifferentialField) (*logDerivContribution, error) {
	if field == nil || len(field.Extensions) > 0 || lp.CoeffPoly == nil || lp.ArgPoly == nil ||
		lp.IsArctan || (lp.RootCoeffPoly != nil && !lp.RootCoeffPoly.IsZero()) {
		return nil, errors.New("linear-argument log part: unsupported term")
	}
	x := lp.ArgPoly.Var
	if x == "" || x != field.BaseVar || lp.ArgPoly.Degree() != 1 || zVar == "" || zVar == x {
		return nil, errors.New("linear-argument log part: argument is not linear in the base variable")
	}
	// Only parametric terms: with numeric coefficients the trace method is cheap and stays in charge.
	allowed := constantFieldAlgebraicVariables(field)
	allowed[zVar], allowed[x] = true, true
	if !linearArgPolyHasForeignSymbol(lp.CoeffPoly, allowed) && !linearArgPolyHasForeignSymbol(lp.ArgPoly, allowed) {
		return nil, errors.New("linear-argument log part: numeric coefficients, left to the trace method")
	}
	af := NewDifferentialField(zVar)
	af.ConstField = field.ConstField
	k := &kArith{field: af, baseVar: zVar}

	q := lp.CoeffPoly
	if q.Var != zVar {
		q = clonePolyOverFieldWithVar(q, zVar)
	}
	q, err := k.canon(q)
	if err != nil || q.Degree() < 2 {
		return nil, errors.New("linear-argument log part: residue polynomial of degree < 2")
	}
	q, _, err = k.monic(q)
	if err != nil {
		return nil, err
	}
	dq, err := k.deriv(q)
	if err != nil {
		return nil, err
	}
	if g, gErr := k.gcd(q, dq); gErr != nil || g.Degree() != 0 {
		return nil, errors.New("linear-argument log part: residue polynomial is not certified squarefree")
	}
	n := q.Degree()

	c0, c1 := coeffAtPolyOverField(lp.ArgPoly, 0), coeffAtPolyOverField(lp.ArgPoly, 1)
	for _, c := range []*RationalFunc{c0, c1} {
		if c != nil && rationalFuncDependsOnVar(c, x) {
			return nil, errors.New("linear-argument log part: coefficient depends on the integration variable")
		}
	}
	// toE maps a coefficient of the argument (a rational function of z and the constants) into E.
	toE := func(c *RationalFunc) (*PolyOverField, error) {
		if c == nil || c.IsZero() {
			return NewPolyOverFieldZero(), nil
		}
		num, nErr := polyMVToPolyOverFieldByVar(c.Num, zVar)
		den, dErr := polyMVToPolyOverFieldByVar(c.Den, zVar)
		if nErr != nil || dErr != nil {
			return nil, errors.New("linear-argument log part: coefficient conversion failed")
		}
		if num, nErr = k.canon(num); nErr != nil {
			return nil, nErr
		}
		if den, dErr = k.canon(den); dErr != nil || den.IsZero() {
			return nil, errors.New("linear-argument log part: zero coefficient denominator")
		}
		denInv, iErr := k.invMod(den, q)
		if iErr != nil {
			return nil, iErr
		}
		prod, mErr := k.mul(num, denInv)
		if mErr != nil {
			return nil, mErr
		}
		_, rem, rErr := k.divmod(prod, q)
		return rem, rErr
	}
	a0, err := toE(c0)
	if err != nil {
		return nil, err
	}
	a1, err := toE(c1)
	if err != nil || a1.IsZero() {
		return nil, errors.New("linear-argument log part: leading coefficient is zero in E")
	}
	a1Inv, err := k.invMod(a1, q)
	if err != nil {
		return nil, errors.New("linear-argument log part: leading coefficient is not a unit of E")
	}
	r, err := k.mul(a0, a1Inv)
	if err != nil {
		return nil, err
	}
	if _, r, err = k.divmod(r.Neg(), q); err != nil {
		return nil, err
	}

	canonRF := func(c *RationalFunc) (*RationalFunc, error) {
		if c == nil {
			return NewRationalZero(), nil
		}
		return CanonicalizeRationalFuncInConstantField(c, af)
	}
	// Multiplication matrices of E in the basis 1, z, ..., z^(n-1): column j holds g * z^j mod q.
	mulMatrix := func(g *PolyOverField) ([][]*RationalFunc, error) {
		m := make([][]*RationalFunc, n)
		for i := range m {
			m[i] = make([]*RationalFunc, n)
		}
		col := g
		zPoly := NewPolyOverFieldVar(zVar)
		for j := 0; j < n; j++ {
			if j > 0 {
				prod, mErr := k.mul(col, zPoly)
				if mErr != nil {
					return nil, mErr
				}
				if _, col, mErr = k.divmod(prod, q); mErr != nil {
					return nil, mErr
				}
			}
			for i := 0; i < n; i++ {
				c := coeffAtPolyOverField(col, i)
				if c == nil {
					c = NewRationalZero()
				}
				m[i][j] = c
			}
		}
		return m, nil
	}
	mR, err := mulMatrix(r)
	if err != nil {
		return nil, err
	}
	mZ, err := mulMatrix(NewPolyOverFieldVar(zVar))
	if err != nil {
		return nil, err
	}
	matMul := func(a, b [][]*RationalFunc) ([][]*RationalFunc, error) {
		out := make([][]*RationalFunc, n)
		for i := 0; i < n; i++ {
			out[i] = make([]*RationalFunc, n)
			for j := 0; j < n; j++ {
				sum := NewRationalZero()
				for l := 0; l < n; l++ {
					if a[i][l].IsZero() || b[l][j].IsZero() {
						continue
					}
					sum = sum.Add(a[i][l].Mul(b[l][j]))
				}
				c, cErr := canonRF(sum)
				if cErr != nil {
					return nil, cErr
				}
				out[i][j] = c
			}
		}
		return out, nil
	}
	trace := func(a [][]*RationalFunc) (*RationalFunc, error) {
		sum := NewRationalZero()
		for i := 0; i < n; i++ {
			sum = sum.Add(a[i][i])
		}
		return canonRF(sum)
	}

	// Faddeev-LeVerrier: charCoeffs[k] = c_k, numCoeffs[k] = Tr(M_z B_k).
	b := make([][]*RationalFunc, n)
	for i := range b {
		b[i] = make([]*RationalFunc, n)
		for j := range b[i] {
			if i == j {
				b[i][j] = NewRationalOne()
			} else {
				b[i][j] = NewRationalZero()
			}
		}
	}
	charCoeffs := make([]*RationalFunc, n+1)
	charCoeffs[0] = NewRationalOne()
	numCoeffs := make([]*RationalFunc, n)
	for step := 1; step <= n; step++ {
		zb, mErr := matMul(mZ, b)
		if mErr != nil {
			return nil, mErr
		}
		if numCoeffs[step-1], err = trace(zb); err != nil {
			return nil, err
		}
		rb, mErr := matMul(mR, b)
		if mErr != nil {
			return nil, mErr
		}
		tr, tErr := trace(rb)
		if tErr != nil {
			return nil, tErr
		}
		ck, cErr := canonRF(tr.Mul(NewRationalConst(big.NewRat(-1, int64(step)))))
		if cErr != nil {
			return nil, cErr
		}
		charCoeffs[step] = ck
		for i := 0; i < n; i++ {
			if rb[i][i], cErr = canonRF(rb[i][i].Add(ck)); cErr != nil {
				return nil, cErr
			}
		}
		b = rb
	}
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			if !b[i][j].IsZero() {
				return nil, errors.New("linear-argument log part: Faddeev-LeVerrier remainder B_n is not zero")
			}
		}
	}
	// num(x) = sum_(k<n) Tr(M_z B_k) x^(n-1-k), den(x) = sum_k c_k x^(n-k).
	numByDeg := make([]*RationalFunc, n)
	for kk := 0; kk < n; kk++ {
		numByDeg[n-1-kk] = numCoeffs[kk]
	}
	denByDeg := make([]*RationalFunc, n+1)
	for kk := 0; kk <= n; kk++ {
		denByDeg[n-kk] = charCoeffs[kk]
	}
	return &logDerivContribution{
		num: polyOverFieldFromCoeffs(x, numByDeg),
		den: polyOverFieldFromCoeffs(x, denByDeg),
	}, nil
}

// linearArgPolyHasForeignSymbol reports whether a coefficient of p mentions a symbol outside allowed.
func linearArgPolyHasForeignSymbol(p *PolyOverField, allowed map[string]bool) bool {
	if p == nil {
		return false
	}
	check := func(c *RationalFunc) bool {
		return c != nil && (!polyMVVarsSubset(c.Num, allowed) || !polyMVVarsSubset(c.Den, allowed))
	}
	if check(p.Const) {
		return true
	}
	for t := p.Head; t != nil; t = t.Next {
		if check(t.Coeff) {
			return true
		}
	}
	return false
}
