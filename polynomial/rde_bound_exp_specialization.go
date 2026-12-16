package polynomial

import (
	"math/big"
	"sort"
)

// Refuting the hyperexponential cancellation index over a parametric constant field.
//
// Source: Bronstein, Symbolic Integration I, Sect. 6.3, printed p. 200
// (Bronstein/Chapter 6/page_216.png), RdeBoundDegreeExp:
//
//	if d_a = d_b then  alpha <- -lc(b)/lc(a)
//	    if alpha = m*Dt/t + Dz/z for z in k* and m in Z then n <- max(n, m)
//
// "Note that such an m is unique by Lemma 6.2.2." Only an m > n changes the bound, so proving
// that NO m >= 0 exists settles the bound at n = max(0, d_c - max(d_a, d_b)).
//
// primitiveCancellationIndex decides the question when the denominators of alpha and eta lie
// over Q, because its residue analysis factors them over Q. Over a parametric constant field
// K = Q(a, b, ...) it reports "undecidable", RdeBoundDegreeExp then returns an infinite bound,
// and RischDEPoly falls back to re-solving the whole equation at eight growing degree bounds.
// For (a+b*x^2)^p*(c+d*x^2)^q/x^2, where alpha and eta carry the symbolic residues q and p,
// that repetition was most of the non-termination (Ferratica-g797).
//
// SPECIALIZATION ARGUMENT. Suppose alpha - m*eta = Dz/z with z in K(x)*, and write
// alpha = N_a/D_a, eta = N_e/D_e with numerators and denominators in Q[params][x]. The zeros
// and poles of z are poles of Dz/z, hence divide lcm(D_a, D_e), so z = c * prod p_i^{n_i}
// with p_i in Q[params][x] primitive divisors of D_a*D_e. Clearing denominators turns
// alpha - m*eta = sum n_i p_i'/p_i into a polynomial identity in Q[params][x]. For any
// specialization sigma of the parameters to rationals with sigma(lc_x(D_a)) != 0 and
// sigma(lc_x(D_e)) != 0, every sigma(p_i) is nonzero (lc(p_i) divides lc(D_a*D_e)), so the
// identity specializes to sigma(alpha) - m*sigma(eta) = D(sigma z)/(sigma z) with
// sigma(z) in Q(x)*. Hence: if at one such sigma there is no m >= 0, there is none over K.
//
// THE SPECIALIZED TEST. Over Q(x) the refutation does not need the general index machinery: at
// a pole of sigma(alpha) where sigma(eta) has NO pole, the residue of sigma(alpha) - m*sigma(eta)
// does not depend on m. So if some Q-irreducible factor of den(sigma alpha) that does not
// divide den(sigma eta) divides den(sigma alpha) twice (a pole of order >= 2), or carries a
// residue that is not an integer, then no m works. Likewise a nonzero polynomial part of
// sigma(alpha) when sigma(eta) has none. These are exact residue computations in Q[x]/(p). The
// general routine is deliberately not used: its radical-log-derivative recognition raises
// candidates to the residue's denominator, and after specialization that denominator can be in
// the thousands (the Appell-family exponents are themselves rational in the parameters).
//
// The parameter values are non-integer rationals: a residue that is a free parameter (q above)
// then specializes to a non-integer, which refutes it.
//
// SCOPE. The book asks for z in k*, while the argument above takes z in K(x)*. The two agree
// when every generator of k is primitive (Dt_i free of t_i): Dz/z in K(x) forces z to be free of
// primitive monomials, since their irreducibles are all normal and give poles. A hyperexponential
// generator of k other than t itself (z = theta^j * w adds j*Dtheta/theta), or any other kind of
// generator, is outside this scope, and the refutation is not attempted.
//
// It never PROVES a positive, only refutes. When it cannot refute, the caller keeps its previous
// (undecidable) behaviour.
func hyperexpCancellationRefutedBySpecialization(alpha, eta *RationalFunc, D *DiffOperator, fieldVar string) bool {
	if alpha == nil || eta == nil || eta.IsZero() || D == nil || D.VarDeriv == nil {
		return false
	}
	baseVar := findBaseVar(D)
	if baseVar == "" {
		return false
	}
	if dx, ok := D.VarDeriv[baseVar]; !ok || dx == nil || !dx.IsOne() {
		return false
	}

	// Every generator of k other than t must be primitive (see SCOPE).
	for v, dv := range D.VarDeriv {
		if v == baseVar || v == fieldVar || dv == nil || dv.IsZero() {
			continue
		}
		if rationalFuncDependsOnVar(dv, v) {
			return false
		}
	}

	// alpha and eta must lie in K(x): every other variable a D-constant parameter.
	if !primitiveCancellationStaticCoeffVars(alpha, D, baseVar) ||
		!primitiveCancellationStaticCoeffVars(eta, D, baseVar) {
		return false
	}
	paramSet := map[string]bool{}
	for _, r := range []*RationalFunc{alpha, eta} {
		for _, p := range []*PolyMV{r.Num, r.Den} {
			for _, v := range collectPolyVariables(p) {
				if v != baseVar {
					paramSet[v] = true
				}
			}
		}
	}
	if len(paramSet) == 0 {
		// Already over Q(x): primitiveCancellationIndex's own analysis applies.
		return false
	}
	params := make([]string, 0, len(paramSet))
	for v := range paramSet {
		params = append(params, v)
	}
	sort.Strings(params)

	alpha = alpha.Simplify()
	eta = eta.Simplify()
	primes := rtSpecializationPrimes(2*len(params) + 8)

	for attempt := 0; attempt < 4; attempt++ {
		subs := hyperexpCancellationSubs(params, primes, attempt)
		sa, okA := specializeKeepingDenominatorDegree(alpha, subs, baseVar)
		se, okE := specializeKeepingDenominatorDegree(eta, subs, baseVar)
		if !okA || !okE || se.IsZero() {
			continue
		}
		if cancellationRefutedOverQx(sa, se, baseVar) {
			return true
		}
	}
	return false
}

// cancellationRefutedOverQx reports a PROOF that sigma(alpha) - m*sigma(eta) is not Dz/z for any
// integer m, with z in Q(x)*, using only the poles of sigma(alpha) that sigma(eta) lacks (see
// THE SPECIALIZED TEST). Both inputs have rational-number coefficients. False means "no proof",
// never "an m exists".
func cancellationRefutedOverQx(sa, se *RationalFunc, x string) bool {
	aNum := normalizePolyOverFieldInput(convertPolyMVToPolyOverField(sa.Num, x))
	aDen := normalizePolyOverFieldInput(convertPolyMVToPolyOverField(sa.Den, x))
	eNum := normalizePolyOverFieldInput(convertPolyMVToPolyOverField(se.Num, x))
	eDen := normalizePolyOverFieldInput(convertPolyMVToPolyOverField(se.Den, x))
	if aDen.IsZero() || eDen.IsZero() {
		return false
	}

	// Dz/z has no polynomial part; with sigma(eta) proper, m cannot cancel one in sigma(alpha).
	aPoly, _, errA := PolyDivide(aNum, aDen)
	ePoly, _, errE := PolyDivide(eNum, eDen)
	if errA == nil && errE == nil && normalizePolyOverFieldInput(ePoly).IsZero() &&
		!normalizePolyOverFieldInput(aPoly).IsZero() {
		return true
	}

	if aDen.Degree() <= 0 {
		return false
	}
	factors, err := FactorUnivariateQ(aDen)
	if err != nil {
		return false
	}
	seen := map[string]bool{}
	for _, p := range factors {
		p = normalizePolyOverFieldInput(p)
		if p.IsZero() || p.Degree() <= 0 || seen[p.String()] {
			continue
		}
		seen[p.String()] = true
		if _, rem, derr := PolyDivide(eDen, p); derr != nil || normalizePolyOverFieldInput(rem).IsZero() {
			continue // sigma(eta) has a pole here too, so m could matter: no conclusion
		}
		// A pole of order >= 2 of sigma(alpha) that sigma(eta) cannot touch.
		if q, rem, derr := PolyDivide(aDen, p); derr == nil && normalizePolyOverFieldInput(rem).IsZero() {
			if _, rem2, derr2 := PolyDivide(q, p); derr2 == nil && normalizePolyOverFieldInput(rem2).IsZero() {
				return true
			}
		}
		// Residue of sigma(alpha) at the roots of p, as an element of Q[x]/(p).
		rho, ok := primitiveCancellationResidueClassAtFactor(aNum, aDen, p)
		if !ok {
			continue
		}
		rho = normalizePolyOverFieldInput(rho)
		if rho.Degree() > 0 {
			return true // not even a rational number
		}
		c := getCoeffAtDegree(rho, 0)
		if c == nil || c.IsZero() {
			return true // p divides den(sigma alpha) but the residue is 0: not a simple pole of Dz/z
		}
		r, isRat := rationalFuncAsRat(c.Simplify())
		if !isRat {
			continue
		}
		if !r.IsInt() {
			return true
		}
	}
	return false
}

// hyperexpCancellationSubs assigns each parameter a non-integer rational p_i/p_j built from
// distinct primes, shifted per attempt so successive points are independent.
func hyperexpCancellationSubs(params []string, primes []int, attempt int) map[string]*RationalFunc {
	subs := make(map[string]*RationalFunc, len(params))
	for i, name := range params {
		num := primes[(i+attempt)%len(primes)]
		den := primes[(i+attempt+len(params)+1)%len(primes)]
		if num == den {
			den = primes[(i+attempt+len(params)+2)%len(primes)]
		}
		subs[name] = NewRationalConst(big.NewRat(int64(num), int64(den)))
	}
	return subs
}

// specializeKeepingDenominatorDegree substitutes the parameter values into r and reports
// whether the point is good for the specialization argument: the result is free of every
// parameter, and the x-degree of the denominator is unchanged (its leading coefficient in x
// does not vanish).
func specializeKeepingDenominatorDegree(r *RationalFunc, subs map[string]*RationalFunc, baseVar string) (*RationalFunc, bool) {
	denPoly := normalizePolyOverFieldInput(convertPolyMVToPolyOverField(r.Den, baseVar))
	if denPoly.IsZero() {
		return nil, false
	}
	wantDeg := denPoly.Degree()

	num := NewRationalFunc(r.Num, polyOne)
	den := NewRationalFunc(r.Den, polyOne)
	names := make([]string, 0, len(subs))
	for name := range subs {
		names = append(names, name)
	}
	sort.Strings(names)
	for _, name := range names {
		val := subs[name]
		if rationalFuncDependsOnVar(num, name) {
			num = substituteVarInRationalFunc(num, name, val)
		}
		if rationalFuncDependsOnVar(den, name) {
			den = substituteVarInRationalFunc(den, name, val)
		}
		if num == nil || den == nil {
			return nil, false
		}
	}
	num = num.Simplify()
	den = den.Simplify()
	if den.IsZero() {
		return nil, false
	}
	for name := range subs {
		if rationalFuncDependsOnVar(num, name) || rationalFuncDependsOnVar(den, name) {
			return nil, false
		}
	}
	// den came from a polynomial, so after substitution its denominator is a rational number.
	gotDen := normalizePolyOverFieldInput(convertPolyMVToPolyOverField(den.Num, baseVar))
	if gotDen.IsZero() || gotDen.Degree() != wantDeg {
		return nil, false
	}
	return num.Div(den).Simplify(), true
}
