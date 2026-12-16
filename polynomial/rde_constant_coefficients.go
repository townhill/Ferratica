package polynomial

// The equation A*Dq + B*q = C, deg_t(q) <= n, over a monomial t whose whole data is constant: A, B, C and Dt lie in
// K[t], with K = Q(params) a field of constants. Ferratica-c9mey.
//
// Write L(q) = A*Dt*dq/dt + B*q. L is K-linear on K[t] and is the operator of rde_base_coefficients.go with d = A*Dt,
// so L(q) = C, deg(q) <= n, is a linear system over K with n+1 unknowns.
//
// k A FIELD OF CONSTANTS. Then Dq = Dt*dq/dt for every q in k[t], the equation IS L(q) = C, and a linear system over
// K that is solvable over a larger field of constants is solvable over K.
//
// k = k0(x) WITH Dx = 1, k0 the constants (the base field under an exponential or a tangent). For q in k[t],
// Dq = dq/dx + Dt*dq/dt, so the equation is A*dq/dx + L(q) = C. If L is injective on the polynomials of degree <= n
// in t, every solution q in k[t] with deg_t(q) <= n lies in k0[t], and L(q) = C decides the equation:
//
//   - q has no pole in x. Let beta (algebraic over k0) be a pole of order m >= 1, the largest order over the
//     coefficients of q. dq/dx has order m+1 there. A is a nonzero element of K[t], free of x, and the leading
//     coefficient of dq/dx at beta is a nonzero polynomial in t, so A*dq/dx has order m+1 as well. L(q) has order at
//     most m and C has none: a contradiction.
//   - q has degree 0 in x. Let e = deg_x(q) >= 1 and q_e the coefficient of x^e, a nonzero polynomial in t of degree
//     <= n. A*dq/dx and C have degree < e in x, so L(q_e) = 0: a contradiction.
//
// Injectivity is certified by the rank of the columns at one rational parameter point
// (columnsIndependentBySpecialization); a rank over K is the rank over every extension of K. L is NOT injective when
// t itself supplies a solution of the homogeneous equation, and then a solution may depend on x: for t = tan(x) the
// equation Dq - 2*t*q = 1 + t^2 has L(1 + t^2) = 0 and the solution q = x*(1 + t^2). Those equations keep SPDE.
//
// Source: Bronstein, Symbolic Integration I, Chapter 6. The degree bounds n are those of Sect. 6.3 (RdeBoundDegree,
// pp.198-201); the equation is the one step 3 hands to SPDE (p.203). The argument above is a derivation from
// Lemma 3.2.2 (p.81: Dq = kappa_D(q) + Dt*dq/dt), not a statement of the book.
//
// WHY. For t = tan((e+f*x)/2), every tangent half-angle image has Dt = (f/2)*(1 + t^2) and coefficients in
// K[t]. The equation of (a+b*sin(e+f*x))^m/(c+d*sin(e+f*x))^3 has n = 4 < deg(A) = 6, and SPDE's one
// extended-Euclidean step, which inverts B modulo A over Q(a,b,c,d,f,m), took 37 s to reach "no solution" and ran
// four times (RUBI 4.1.2.1 line 806). The 5-column system takes milliseconds.

// constantCoefficientOperator returns d = A*Dt when the coefficient system of d*(dq/dt) + B*q = C decides
// A*Dq + B*q = C for deg(q) <= n (the header). ok = false sends the equation to SPDE.
func (d *rdeDriver) constantCoefficientOperator(A, B, C *PolyOverField, n int) (op *PolyOverField, ok bool) {
	// SPDE reduces the bound by deg(A) per step, so it is the cheaper method as soon as it can take one.
	if n < 0 || n >= A.Degree() || !(d.k.constant || d.k.base) {
		return nil, false
	}
	dt := d.D.VarDeriv[d.t]
	if dt == nil || dt.IsZero() {
		return nil, false
	}
	dtPoly, err := rationalToPolyOverFieldExact(dt, d.t)
	if err != nil {
		return nil, false // Dt is not in k[t]
	}
	// The certificates specialize the parameters, so they must be free: no algebraic constants.
	if !d.k.purePoly(A, B, C, dtPoly) {
		return nil, false
	}
	if d.k.base && !coefficientsFreeOf(d.k.top, A, B, C, dtPoly) {
		return nil, false
	}
	// Over Q there is no parameter swell to avoid: SPDE is cheap and its chain is the book's own derivation
	// (Example 6.4.1, p.203). The base case Dt = 1 over constants keeps the system (Ferratica-g797).
	if !(d.k.constant && dt.IsOne()) && rationalCoefficients(A, B, C, dtPoly) {
		return nil, false
	}
	op = normalizePolyOverFieldInput(A.Mul(dtPoly))
	if d.k.base && !baseRDEOperatorInjective(op, B, d.t, n) {
		return nil, false
	}
	return op, true
}

// coefficientsFreeOf reports whether no coefficient of the polynomials mentions v.
func coefficientsFreeOf(v string, ps ...*PolyOverField) bool {
	for _, p := range ps {
		p = normalizePolyOverFieldInput(p)
		if p.Const != nil && rationalFuncDependsOnVar(p.Const, v) {
			return false
		}
		for term := p.Head; term != nil; term = term.Next {
			if rationalFuncDependsOnVar(term.Coeff, v) {
				return false
			}
		}
	}
	return true
}

// rationalCoefficients reports whether every coefficient of the polynomials is a rational number.
func rationalCoefficients(ps ...*PolyOverField) bool {
	for _, p := range ps {
		p = normalizePolyOverFieldInput(p)
		if p.Const != nil {
			if _, ok := rationalFuncAsRat(p.Const.Simplify()); !ok {
				return false
			}
		}
		for term := p.Head; term != nil; term = term.Next {
			if _, ok := rationalFuncAsRat(term.Coeff.Simplify()); !ok {
				return false
			}
		}
	}
	return true
}

// baseRDEOperatorInjective reports that it has PROVED q -> d*(dq/dt) + a*q injective on the polynomials in t of
// degree <= n over K. false means "not proved".
func baseRDEOperatorInjective(d, a *PolyOverField, t string, n int) bool {
	cols := baseRDEColumns(d, a, t, n)
	degree := -1
	for _, col := range cols {
		if col.IsZero() {
			return false
		}
		degree = max(degree, col.Degree())
	}
	m := NewRFMatrix(degree+1, n+1)
	for i, col := range cols {
		for j := 0; j <= degree; j++ {
			m.Set(j, i, getCoeffAtDegree(col, j).Simplify())
		}
	}
	return columnsIndependentBySpecialization(m, t)
}
