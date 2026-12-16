package polynomial

import (
	"math/big"
	"sort"
)

// A normal form for the elements of K(X), where K is the field of constants generated over
// Q(params) by a tower of ALGEBRAIC constants and X are the remaining (algebraically
// independent) generators: the base variable, the transcendental monomials and the parameters
// (Ferratica-r2v09).
//
// THE DEFECT THIS REPAIRS. A RationalFunc is a quotient of two PolyMV, and Simplify cancels their
// gcd over Q with every symbol read as an indeterminate. An algebraic constant alpha is not an
// indeterminate, so two quotients that are EQUAL in K(X) can have numerators and denominators
// that are coprime as polynomials in (alpha, X). With y^2 = 2/c, c^2 = 2048:
//
//	4*y/(x^2 - 8*y*x + 32*y^2)  =  (4*y*c*x^2 - 64*x - 256*y)/((x^4 - 16*y*x^3 - 2)*c + 128*x^2)
//
// (the right side is the left side multiplied above and below by c*x^2 - 8*y*c*x - 64, a
// product that only collapses modulo the relations). Reduction modulo the relations
// (ReduceRationalFuncModuloField) reduces numerator and denominator separately and never
// cancels such a factor. Every sum of two spellings of one element then multiplies their
// denominators instead of sharing them. In the limited integration problem for
// int(V/x), V = int(dx/(x^4+2)), the denominators of the right-hand sides of the parametric
// Risch differential equation (Bronstein §7.1) reached degree 64 in x where their true lcm
// x*(x^4+2) has degree 5, and ParamRdeNormalDenominator (p.219) did not return.
//
// THE NORMAL FORM. Let alpha_1, ..., alpha_s be the constant generators, alpha_j with minimal
// polynomial m_j over K_{j-1} = Q(params)(alpha_1..alpha_{j-1}) of degree d_j, and let
// B = {alpha_1^{e_1} ... alpha_s^{e_s} : 0 <= e_j < d_j} be the power-product basis of K. Every
// r in K(X) is written
//
//	r = N / D,   D in Q[X] \ {0},   N = sum_{b in B} N_b * b with N_b in Q[X],
//	             gcd(D, N_b : b in B) = 1 in Q[X].                                   (*)
//
// EXISTENCE. K(X) is the fraction field of K[X], and K[X] = K (x) Q(params)[X] is free over
// Q(params)[X] with basis B. For a nonzero denominator d in K[X] multiplication by d is an
// injective Q(params)(X)-linear map of the finite-dimensional algebra L = K (x) Q(params)(X),
// hence bijective, so d has an inverse in L: r = n * d^{-1} lies in L, i.e. has a denominator
// free of the alpha_j. L is a field, not just an algebra, because each m_j stays irreducible
// over K_{j-1}(X): a factorization over K_{j-1}(X) gives, by Gauss's lemma, one over
// K_{j-1}[X] (Lang, Algebra, Ch. IV §2, Theorem 2.1 and Corollary 2.2, printed pp.181-182), and
// m_j has degree 0 in X, so the factors lie in K_{j-1}[alpha_j]. The inverse is computed
// generator by generator, from the top of the tower down (invertModMinimalPolynomialMetered:
// the linear system of the multiplication matrix).
//
// UNIQUENESS. If N/D = N'/D' with both sides as in (*), then N*D' = N'*D in K[X], and comparing
// coordinates in the basis B gives N_b*D' = N'_b*D for every b. So D divides D'*N_b for all b,
// hence D divides D'*gcd_b(N_b), hence D divides D' since gcd(D, N_b : b) = 1. By symmetry D and
// D' are associates, and then so are the N_b. The form is therefore canonical up to the unit
// normalization of Simplify, the zero test is "N = 0", and D is the SMALLEST denominator free
// of the constants: a sum of normal forms has the lcm of their D as a denominator.
//
// THE GCD IN (*) IS THE ORDINARY ONE. With D free of the alpha_j, a common divisor of N and D in
// Q[alpha, X] is free of the alpha_j and so divides every coordinate N_b; conversely a common
// divisor of D and all N_b divides N. So gcd(N, D) in Q[alpha, X] = gcd(D, N_b : b), which is
// what RationalFunc.Simplify cancels.
//
// WHICH GENERATORS. The algebraic constants of the field's ConstantFieldSpec, and every algebraic
// extension of the tower whose minimal polynomial has constant coefficients: an element
// algebraic over the constants is a constant (Bronstein, Symbolic Integration I, Lemma 3.3.2
// (ii); the field builder registers sqrt(2/sqrt(2048)) as such an extension over the constant
// sqrt(2048)).
//
// SCOPE. The form is declined (ok = false, the caller keeps its previous reduction) when r
// mentions an algebraic FUNCTION generator such as sqrt(x): there the remaining generators are
// not algebraically independent over K and the argument above does not apply as stated. It is
// also declined when an inversion fails. Declining never changes a value; every step that is
// performed multiplies numerator and denominator by the same nonzero element or reduces modulo
// a defining relation, so the result is the same element of the field.

// constantTowerGenerator is one algebraic constant generator: its variable and its minimal
// polynomial as a polynomial in that variable.
type constantTowerGenerator struct {
	name string
	mod  *PolyOverField
}

// constantTower is the list of algebraic constant generators of a field, top of the tower
// first, and the variables of its algebraic FUNCTION extensions.
type constantTower struct {
	generators   []constantTowerGenerator
	isGenerator  map[string]bool
	functionVars map[string]bool
}

// newConstantTower reads the algebraic constant generators of field. It returns nil when there
// are none.
func newConstantTower(field *DifferentialField) *constantTower {
	if field == nil {
		return nil
	}
	tower := &constantTower{isGenerator: map[string]bool{}, functionVars: map[string]bool{}}
	var bottomUp []constantTowerGenerator

	if field.ConstField != nil {
		for _, ac := range field.ConstField.AlgebraicConstants {
			if ac == nil || ac.MinimalPoly == nil || ac.MinimalPoly.IsZero() || ac.Rep == nil || ac.Rep.Var == "" {
				continue
			}
			mod, err := polyMVToPolyOverFieldByVar(ac.MinimalPoly, ac.Rep.Var)
			if err != nil || mod == nil || mod.Degree() < 1 {
				continue
			}
			bottomUp = append(bottomUp, constantTowerGenerator{name: ac.Rep.Var, mod: mod})
			tower.isGenerator[ac.Rep.Var] = true
		}
	}

	extensionVars := map[string]bool{}
	for _, ext := range field.Extensions {
		if ext != nil && ext.Var != "" {
			extensionVars[ext.Var] = true
		}
	}
	constantSymbol := func(v string) bool {
		if tower.isGenerator[v] {
			return true
		}
		if v == field.BaseVar || extensionVars[v] {
			return false
		}
		if field.DerivOp != nil {
			if dv := field.DerivOp.VarDeriv[v]; dv != nil && !dv.IsZero() {
				return false
			}
		}
		return true
	}
	for _, ext := range field.Extensions {
		if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil || ext.MinimalPoly.IsZero() {
			continue
		}
		mod := normalizePolyOverFieldInput(ext.MinimalPoly)
		name := ext.Var
		if name == "" {
			name = mod.Var
		}
		if name == "" {
			continue
		}
		constant := mod.Degree() >= 1 && mod.Var == name && (ext.Deriv == nil || ext.Deriv.IsZero())
		if constant {
			coeffVars := map[string]bool{}
			collectPolyOverFieldCoeffVars(mod, coeffVars)
			for v := range coeffVars {
				if v == name || !constantSymbol(v) {
					constant = false
					break
				}
			}
		}
		if !constant {
			tower.functionVars[name] = true
			continue
		}
		bottomUp = append(bottomUp, constantTowerGenerator{name: name, mod: mod})
		tower.isGenerator[name] = true
	}

	if len(bottomUp) == 0 {
		return nil
	}
	tower.generators = make([]constantTowerGenerator, 0, len(bottomUp))
	for i := len(bottomUp) - 1; i >= 0; i-- {
		tower.generators = append(tower.generators, bottomUp[i])
	}
	return tower
}

// normalize returns the normal form (*) of r, or ok = false when the form is declined (see
// SCOPE above). A declined call has no effect.
func (tower *constantTower) normalize(r *RationalFunc) (*RationalFunc, bool) {
	if tower == nil {
		return nil, false
	}
	if r == nil || r.IsZero() {
		return rationalZero, true
	}
	mentioned := false
	for _, v := range rdeSortedVariables(r) {
		if tower.functionVars[v] {
			return nil, false
		}
		if tower.isGenerator[v] {
			mentioned = true
		}
	}
	out := r.Simplify()
	if !mentioned {
		return out, true
	}
	for _, gen := range tower.generators {
		reduced, err := reduceRationalFuncModuloAlgebraic(out, gen.mod, gen.name, true, nil)
		if err != nil || reduced == nil {
			return nil, false
		}
		out = reduced.Simplify()
		if out.IsZero() {
			return rationalZero, true
		}
	}
	return out, true
}

// normalizePoly applies normalize to every coefficient of p. ok = false when some coefficient
// is declined; p is then to be reduced by the caller's previous method.
func (tower *constantTower) normalizePoly(p *PolyOverField) (*PolyOverField, bool) {
	if tower == nil {
		return nil, false
	}
	p = normalizePolyOverFieldInput(p)
	if p.IsZero() {
		return p, true
	}
	if tower.isGenerator[p.Var] || tower.functionVars[p.Var] {
		return nil, false
	}
	res := &PolyOverField{Var: p.Var, Const: NewRationalZero()}
	if p.Const != nil && !p.Const.IsZero() {
		c, ok := tower.normalize(p.Const)
		if !ok {
			return nil, false
		}
		res.Const = c
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		c, ok := tower.normalize(t.Coeff)
		if !ok {
			return nil, false
		}
		if c.IsZero() {
			continue
		}
		res = res.Add(NewPolyOverFieldMonomial(p.Var, c, t.Exp))
	}
	return normalizePolyOverFieldInput(res), true
}

// NormalizeRationalFuncOverConstantTower returns the normal form (*) of r over the algebraic
// constants of field: a denominator free of the algebraic constants and of least degree, and a
// numerator in the power-product basis. ok = false means the form does not apply (no algebraic
// constant generator, r mentions an algebraic function generator, or an inversion failed) and r
// is to be treated as before.
func NormalizeRationalFuncOverConstantTower(r *RationalFunc, field *DifferentialField) (*RationalFunc, bool) {
	return newConstantTower(field).normalize(r)
}

// constantTowerPointAttempts bounds the evaluation points derivativeNonzeroAtPoint tries. A
// point is skipped only when a denominator vanishes there, so the bound never affects a result.
const constantTowerPointAttempts = 3

// derivativeNonzeroAtPoint returns true only when it has PROVED D(f) != 0, by evaluating D(f)
// at a rational point of the generators with a nonzero derivative. false means "not decided
// here".
//
// With f = A/B and D(f) = sum_v (df/dv)*D(v) over the variables v of f,
//
//	B^2 * D(f) = sum_v (A_v*B - A*B_v) * D(v),   A_v = dA/dv, B_v = dB/dv.
//
// Let p assign rationals to the variables with a nonzero derivative (the base variable and the
// transcendental generators), leaving the algebraic constants and the parameters symbolic. p is
// a ring homomorphism from the subring of K(X) of the elements whose denominators do not vanish
// at p onto K, so if the right-hand side evaluates to a nonzero element of K, then D(f) != 0.
// Every quantity at the point is an element of K: no denominator involves a variable of X, and
// the normal form of the value costs inversions over Q(params) only. The exact test that
// follows it in IsConstantUnderFieldDerivation inverts over Q(params)(X), which for a ratio of
// two primitives' derivatives in a tower of several logarithms took seconds per call; nearly
// every such ratio is not constant.
func (tower *constantTower) derivativeNonzeroAtPoint(f *RationalFunc, D *DiffOperator) bool {
	if tower == nil || f == nil || f.IsZero() || D == nil {
		return false
	}
	moving := func(v string) bool {
		if tower.isGenerator[v] {
			return false
		}
		dv := D.VarDeriv[v]
		return dv != nil && !dv.IsZero()
	}
	var derivVars []string
	pointVars := map[string]bool{}
	for _, v := range rdeSortedVariables(f) {
		if tower.functionVars[v] {
			return false
		}
		if !moving(v) {
			continue
		}
		derivVars = append(derivVars, v)
		pointVars[v] = true
		for _, w := range rdeSortedVariables(D.VarDeriv[v]) {
			if tower.functionVars[w] {
				return false
			}
			if moving(w) {
				pointVars[w] = true
			}
		}
	}
	if len(derivVars) == 0 {
		return false
	}
	names := make([]string, 0, len(pointVars))
	for v := range pointVars {
		names = append(names, v)
	}
	sort.Strings(names)
	primes := rtSpecializationPrimes(constantTowerPointAttempts * len(names))

	nonzeroInK := func(p *PolyMV) bool {
		n, ok := tower.normalize(NewRationalFunc(p, polyOne))
		return ok && !n.IsZero()
	}
	for attempt := 0; attempt < constantTowerPointAttempts; attempt++ {
		assign := make(map[string]*big.Rat, len(names))
		for j, v := range names {
			assign[v] = big.NewRat(int64(primes[attempt*len(names)+j]), 1)
		}
		at := func(p *PolyMV) *PolyMV { return substituteRatAssignmentPolyMV(p, assign) }
		aP, bP := at(f.Num), at(f.Den)
		if !nonzeroInK(bP) {
			continue
		}
		sum := rationalZero
		usable := true
		for _, v := range derivVars {
			dv := D.VarDeriv[v]
			dvDen := at(dv.Den)
			if !nonzeroInK(dvDen) {
				usable = false
				break
			}
			wronskian := at(partialDerivative(f.Num, v)).Mul(bP).Sub(aP.Mul(at(partialDerivative(f.Den, v))))
			if wronskian.IsZero() {
				continue
			}
			sum = sum.Add(NewRationalFunc(wronskian.Mul(at(dv.Num)), dvDen))
		}
		if !usable {
			continue
		}
		value, ok := tower.normalize(sum)
		return ok && !value.IsZero()
	}
	return false
}
