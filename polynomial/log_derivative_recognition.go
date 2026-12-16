package polynomial

import (
	"math/big"
	"sort"
)

// rtResidueDecision is the outcome of baseFieldRothsteinTragerResidues.
type rtResidueDecision int

const (
	// rtResiduesUndecided means a precondition was not met, or some step in the
	// computation could not be completed exactly. Callers MUST fall back to their
	// legacy (integrateBaseCase-based) path in this case.
	rtResiduesUndecided rtResidueDecision = iota
	// rtResiduesNotRational is a PROOF that f is not Dv/v for any v in K(baseVar)*:
	// either f has a nonzero polynomial part, f is not simple (squarefree
	// denominator), or some root of the (monic) Rothstein-Trager resultant is not a
	// rational number. a, d and roots are meaningless in this case.
	rtResiduesNotRational
	// rtResiduesRational means every root of the monic Rothstein-Trager resultant is
	// a rational number; roots holds the DISTINCT residues. a and d are f's
	// numerator/denominator (as PolyOverField in baseVar) after removing the
	// polynomial part, which was verified to be zero.
	rtResiduesRational
)

// baseFieldRothsteinTragerResidues decides, for the base derivation D = d/dx acting on
// K(baseVar) with K = Q(params) (every variable other than baseVar required to be a
// D-constant), whether f = a/d (in lowest terms) can possibly equal Dv/v for some
// v in K(baseVar)*.
//
// Bronstein, Symbolic Integration I, Sect. 5.12 pp.176-177 ("Recognizing Logarithmic
// Derivatives" / "...of k(t)-radicals"; Bronstein/Chapter 5/page_192.png and
// page_193.png): if f = Dv/v then f is SIMPLE (squarefree denominator) and every root
// of the Rothstein-Trager resultant r(z) = res_x(d, a - z*Dd) is an INTEGER; only in
// that case does residue reduction go on to build g = sum alpha*Dg_alpha/g_alpha = Dv/v
// with v = prod g_alpha^alpha, g_alpha = gcd(d, a - alpha*Dd). For the radical question
// (does n*f = Dv/v for some positive integer n?) the roots need only be RATIONAL, with
// n the LCM of their denominators. This criterion is unchanged from the first version
// of this function; only the way the resultant's roots are determined has changed
// (Ferratica-ue6m, round 2).
//
// Specialized to t = x, D = d/dx, k = K = Q(params): every polynomial is normal
// (K has no poles), so "simple" reduces to "denominator squarefree"; x is primitive
// over K with D|K = 0, so the polynomial part p of f = p + a/d must be 0 (p = Dv/v
// for v in K forces p = 0, since D is zero on K), and a/d must equal Dv/v exactly.
//
// PERFORMANCE (round 2): computing the resultant res_x(d, a - z*Dd) directly over
// K(params)[z] -- one multivariate elimination in ALL of x, z and every parameter --
// does not scale: measured at 6.35s for a single degree-5 case with 6 parameters, and
// this function is called dozens of times per integral. The K-coefficient PolyGCD
// used for the squarefree ("simple") pre-check is worse: 1m50s for one call, and a
// second one hit the coefficient-work budget outright. Both are avoided below except
// as a last-resort fallback (see step 4). Instead:
//
//   - The characteristic polynomial chi(z) (the monic polynomial over K(params)[z]
//     whose roots are the residues of a/d) is never computed directly. Instead it is
//     evaluated at up to two DETERMINISTIC SPECIALIZATIONS of the parameters (small
//     distinct positive integers), each of which reduces the resultant to a cheap
//     computation over plain Q[z] (steps 4-5, "computeChiAtPoint" / "chi_sigma").
//   - Two independent specializations of a genuinely parameter-INDEPENDENT chi must
//     agree; a mismatch is itself a proof that some residue depends on the
//     parameters, i.e. is not a rational number (step 6, "chi_0 != chi_1").
//   - The residual risk of two specializations agreeing by coincidence when they
//     should not is closed by step 8: an EXACT symbolic certificate in K[x], using
//     only polynomial division (no K-coefficient GCD at all), that either proves
//     the candidate roots are exactly the residues of a/d, or fails and forces
//     rtResiduesNotRational. This certificate is checked directly against the true
//     symbolic a, d -- it does not trust the specializations, so it is sound
//     regardless of how the candidate roots were produced.
//
// Returns:
//   - rtResiduesUndecided: preconditions were not met, or some step could not be
//     completed exactly (a failed/errored intermediate computation). Callers MUST use
//     their legacy path in this case; this is never a mathematical claim.
//   - rtResiduesNotRational: f is PROVABLY not Dv/v for any v in K(baseVar)* (up to
//     the caller separately checking whether a rational -- as opposed to integer --
//     scale works, for the radical question).
//   - rtResiduesRational: a, d are the polynomial-part-free numerator/denominator of
//     f as PolyOverField in baseVar, and roots holds the distinct rational residues
//     of a/d.
func baseFieldRothsteinTragerResidues(f *RationalFunc, D *DiffOperator, baseVar string) (a, d *PolyOverField, roots []*big.Rat, decision rtResidueDecision) {
	if f == nil || f.IsZero() {
		return nil, nil, nil, rtResiduesUndecided
	}
	if D == nil || D.VarDeriv == nil || baseVar == "" {
		return nil, nil, nil, rtResiduesUndecided
	}
	baseDeriv, ok := D.VarDeriv[baseVar]
	if !ok || baseDeriv == nil || !baseDeriv.IsOne() {
		return nil, nil, nil, rtResiduesUndecided
	}

	// Every OTHER variable occurring in f must be a D-constant: the base case
	// derivation D = d/dx has K = Q(params) as its constant field, and this whole
	// construction (in particular "Differentiate()" standing in for D applied to
	// the denominator) is only valid when D vanishes on every variable but
	// baseVar. Collect them, sorted, as the parameter list P used below.
	paramSet := map[string]bool{}
	for _, v := range collectPolyVariables(f.Num) {
		paramSet[v] = true
	}
	for _, v := range collectPolyVariables(f.Den) {
		paramSet[v] = true
	}
	params := make([]string, 0, len(paramSet))
	for v := range paramSet {
		if v == baseVar {
			continue
		}
		if pdv, ok := D.VarDeriv[v]; ok && pdv != nil && !pdv.IsZero() {
			return nil, nil, nil, rtResiduesUndecided
		}
		params = append(params, v)
	}
	sort.Strings(params)

	if !rationalFuncDependsOnVar(f, baseVar) {
		// A nonzero constant is not a logarithmic derivative of anything in
		// K(baseVar)* (same conclusion as the existing callers reach directly).
		return nil, nil, nil, rtResiduesNotRational
	}

	f = f.Simplify()
	num := convertPolyMVToPolyOverField(f.Num, baseVar)
	den := convertPolyMVToPolyOverField(f.Den, baseVar)
	if num == nil || den == nil || den.IsZero() {
		return nil, nil, nil, rtResiduesUndecided
	}

	polyPart, rem, err := PolyDivide(num, den)
	if err != nil {
		return nil, nil, nil, rtResiduesUndecided
	}
	if polyPart != nil && !polyPart.IsZero() {
		// f = p + a/d with p != 0: since D is zero on K, Dv/v for v in K(baseVar)*
		// can never contain a nonzero polynomial part (Bronstein Sect. 5.12).
		return nil, nil, nil, rtResiduesNotRational
	}
	if den.Degree() == 0 {
		// den is a field constant; since f depends on baseVar and the polynomial
		// part above was zero, f is (up to that field constant) a nonzero
		// polynomial in baseVar with no logarithmic content available -- not a
		// logarithmic derivative. (Defensive: PolyDivide's degree-0 branch always
		// returns a zero remainder, so this case is normally caught by the
		// polyPart check above; kept as an explicit belt per Bronstein Sect. 5.12.)
		return nil, nil, nil, rtResiduesNotRational
	}
	if rem == nil || rem.IsZero() {
		// Defensive: cannot happen for f depending on baseVar with polyPart == 0.
		return nil, nil, nil, rtResiduesUndecided
	}

	dPrime, err := den.Differentiate()
	if err != nil {
		return nil, nil, nil, rtResiduesUndecided
	}
	zName := generateUniqueVarName(num, den, "z")

	// Steps 4-5: collect up to two chi_sigma at deterministic specializations of
	// the parameters (see computeChiAtPoint). When P is empty there ARE no
	// parameters, so sigma_0 is simply the identity -- den, rem already live in
	// Q[baseVar] and chi_0 is computed directly (no specialization risk at all).
	var points []*PolyOverField
	if len(params) == 0 {
		if chi, ok := computeChiAtPoint(den, rem, nil, zName); ok {
			points = append(points, chi)
		}
	} else {
		primes := rtSpecializationPrimes(16 * len(params))
		for k := 0; k < 16 && len(points) < 2; k++ {
			subs := rtSpecializationSubs(params, primes, k)
			if chi, ok := computeChiAtPoint(den, rem, subs, zName); ok {
				points = append(points, chi)
			}
		}
	}

	if len(points) == 0 {
		// No usable specialization was found among the 16 attempts (the P == 0
		// case always succeeds here, since there is nothing to substitute).
		// Fall back to the exact, possibly-expensive squarefree test over K --
		// the only place in this function a K-coefficient PolyGCD can run.
		gcdCheck, err := PolyGCD(den, dPrime)
		if err != nil {
			return nil, nil, nil, rtResiduesUndecided
		}
		if gcdCheck != nil && gcdCheck.Degree() > 0 {
			return nil, nil, nil, rtResiduesNotRational
		}
		return nil, nil, nil, rtResiduesUndecided
	}
	// A valid point was found: den is PROVABLY squarefree over K (a repeated
	// factor would survive any degree-preserving specialization, so a witnessed
	// squarefree specialization proves den's discriminant is not identically
	// zero as a rational function of the parameters). The K-gcd squarefree check
	// is therefore skipped entirely on this path.

	// Step 6: two independent specializations of a genuinely parameter-constant
	// chi must agree exactly (chi does not depend on the parameters at all in
	// that case, so every valid specialization reproduces it verbatim). A
	// mismatch proves some residue is not a rational number.
	if len(points) >= 2 && !polyOverFieldRationalEqual(points[0], points[1]) {
		return nil, nil, nil, rtResiduesNotRational
	}

	// Step 7: factor chi_0 (monic, pure-rational) over Q.
	roots0, decision0 := factorChiToRoots(points[0])
	if decision0 != rtResiduesRational {
		return nil, nil, nil, decision0
	}

	if len(params) == 0 {
		// chi_0 IS the exact characteristic polynomial (no specialization was
		// involved at all); its distinct rational roots are exactly the residues.
		return rem, den, roots0, rtResiduesRational
	}

	// Step 8: exact certificate in K[x] -- no K-coefficient GCDs. den is
	// squarefree, so Dd (== dPrime) is invertible modulo den, and for a root beta
	// of den the residue there is a(beta)/dPrime(beta). If den divides
	// prod_i (a - r_i*dPrime) then EVERY root beta of den makes some factor
	// vanish, i.e. has residue r_i for some i -- and since every r_i is
	// (genuinely, symbolically) rational, every residue is rational and chi
	// equals chi_0 (both monic with exactly the roots {r_i} that actually occur).
	// This check is against the TRUE symbolic a, den, dPrime, so it is sound no
	// matter how roots0 was produced -- it does not trust the specializations,
	// it verifies them. If the product is NOT divisible by den, some residue is
	// provably not among the r_i (in particular not rational: a rational residue
	// would, being a genuine constant, be a root of chi_0 by construction).
	acc := NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1)))
	for _, r := range roots0 {
		term := rem.Sub(dPrime.Mul(NewPolyOverFieldConst(NewRationalConst(r))))
		acc = acc.Mul(term)
		var perr error
		_, acc, perr = PolyDivide(acc, den)
		if perr != nil {
			return nil, nil, nil, rtResiduesUndecided
		}
	}
	if acc == nil || !acc.IsZero() {
		return nil, nil, nil, rtResiduesNotRational
	}

	return rem, den, roots0, rtResiduesRational
}

// computeChiAtPoint evaluates the Rothstein-Trager characteristic polynomial
// chi(z) -- the monic polynomial over K(params)[z] whose roots are the residues
// of a/den -- at a specialization sigma of the parameters given by subs
// (nil/empty = the identity, used directly when f has no parameters at all). It
// returns (chi_sigma, true) exactly when the point is VALID, else (nil, false).
//
// A point is valid iff: substitution succeeds and leaves den, rem with pure
// rational (Q) coefficients; deg(sigma(den)) == deg(den) (no leading-coefficient
// collapse); and sigma(den) is squarefree over Q.
//
// Justification (Ferratica-ue6m round 2, step A2): the Sylvester
// resultant res_x(A, B) is (up to sign) a determinant polynomial in the
// coefficients of A and B, so for ANY substitution sigma that preserves deg(A)
// (here A = den), sigma(res_x(A, B)) = res_x(sigma(A), sigma(B)) up to a nonzero
// power of lc(sigma(A)) -- a standard resultant-specialization fact (van der
// Waerden, Algebra; Bronstein Symbolic Integration I Ch.1's own subresultant
// theory relies on the same determinant structure). Applied to A = den,
// B = a - z*Dd: sigma(chi) = chi_sigma, where chi is the TRUE (symbolic, over
// K(params)) monic characteristic polynomial. This lets every chi_sigma be
// computed with a resultant over plain Q[z] -- cheap -- instead of the one
// expensive resultant over K(params)[z] the first version of this function used.
func computeChiAtPoint(den, rem *PolyOverField, subs map[string]*RationalFunc, zName string) (*PolyOverField, bool) {
	sDen := den
	sRem := rem
	if len(subs) > 0 {
		var err error
		sDen, err = substituteInPolyOverFieldCoeffs(den, subs)
		if err != nil || sDen == nil {
			return nil, false
		}
		sRem, err = substituteInPolyOverFieldCoeffs(rem, subs)
		if err != nil || sRem == nil {
			return nil, false
		}
	}
	if !polyOverFieldCoeffsArePureRationals(sDen) || !polyOverFieldCoeffsArePureRationals(sRem) {
		return nil, false
	}
	if sDen.Degree() != den.Degree() {
		return nil, false
	}

	sDenPrime, err := sDen.Differentiate()
	if err != nil {
		return nil, false
	}
	// Squarefree check over Q: sDen has pure rational coefficients at this
	// point, so this PolyGCD is the cheap Euclidean path, never the parametric
	// K-coefficient one this whole function exists to avoid.
	sqCheck, err := PolyGCD(sDen, sDenPrime)
	if err != nil || (sqCheck != nil && sqCheck.Degree() > 0) {
		return nil, false
	}

	zPoly := NewPolyOverFieldConst(NewRationalFunc(NewPolyVar(zName), polyOne))
	polyRT := sRem.Sub(sDenPrime.Mul(zPoly))
	resultant, err := Resultant(sDen, polyRT)
	if err != nil {
		return nil, false
	}
	rz, err := convertToZPoly(resultant, zName)
	if err != nil || rz == nil || rz.Degree() != den.Degree() {
		return nil, false
	}

	lc := rz.LeadingCoeff()
	lcRat, ok := rationalFuncAsRat(lc)
	if !ok || lcRat.Sign() == 0 {
		return nil, false
	}

	deg := rz.Degree()
	monic := NewPolyOverFieldZero()
	for i := 0; i <= deg; i++ {
		ci := getCoeffAtDegree(rz, i)
		qi := ci.Div(lc).Simplify()
		rat, ok := rationalFuncAsRat(qi)
		if !ok {
			// Cannot happen once sDen, sRem are pure-rational (the whole
			// resultant computation then lives entirely in Q[z]), but never
			// claim a monic polynomial that was not actually verified.
			return nil, false
		}
		if rat.Sign() == 0 {
			continue
		}
		monic = monic.Add(NewPolyOverFieldMonomial(zName, NewRationalConst(rat), i))
	}
	if monic.IsZero() || monic.Degree() != deg {
		return nil, false
	}
	return monic, true
}

// factorChiToRoots factors a monic, pure-rational chi(z) (as produced by
// computeChiAtPoint) into its distinct rational roots. This is Bronstein Sect.
// 5.12's "every root of the Rothstein-Trager resultant is rational" test,
// applied to an already-numeric polynomial: squarefree part, then
// FactorUnivariateQ over Q; an irreducible factor of degree > 1 proves some
// root is not rational.
func factorChiToRoots(chi *PolyOverField) ([]*big.Rat, rtResidueDecision) {
	sf, err := Squarefree(chi)
	if err != nil || len(sf) == 0 {
		return nil, rtResiduesUndecided
	}
	radical := NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1)))
	for i := 1; i < len(sf); i++ {
		if sf[i] == nil || sf[i].IsZero() {
			continue
		}
		radical = radical.Mul(sf[i])
	}
	if radical.IsZero() || radical.Degree() < 1 {
		return nil, rtResiduesUndecided
	}

	factors, err := FactorUnivariateQ(radical)
	if err != nil {
		return nil, rtResiduesUndecided
	}

	degSum := 0
	distinct := map[string]*big.Rat{}
	for _, factor := range factors {
		factor = normalizePolyOverFieldInput(factor)
		if factor == nil || factor.IsZero() {
			continue
		}
		fd := factor.Degree()
		if fd == 0 {
			continue // constant/unit factor: no roots.
		}
		degSum += fd
		if fd > 1 {
			// An irreducible factor of degree > 1 over Q proves some root is not
			// rational.
			return nil, rtResiduesNotRational
		}
		root, ok := linearPolyRootAsRat(factor)
		if !ok {
			return nil, rtResiduesUndecided
		}
		key := root.RatString()
		if _, seen := distinct[key]; !seen {
			distinct[key] = root
		}
	}
	if degSum != radical.Degree() {
		return nil, rtResiduesUndecided
	}

	out := make([]*big.Rat, 0, len(distinct))
	for _, root := range distinct {
		out = append(out, root)
	}
	return out, rtResiduesRational
}

// polyOverFieldRationalEqual compares two pure-rational-coefficient
// PolyOverField values (as produced by computeChiAtPoint, sharing the same
// main variable) for exact equality.
func polyOverFieldRationalEqual(a, b *PolyOverField) bool {
	if a == nil || b == nil {
		return a == b
	}
	if a.Degree() != b.Degree() {
		return false
	}
	for i := 0; i <= a.Degree(); i++ {
		ra, ok1 := rationalFuncAsRat(getCoeffAtDegree(a, i))
		rb, ok2 := rationalFuncAsRat(getCoeffAtDegree(b, i))
		if !ok1 || !ok2 {
			return false
		}
		if ra.Cmp(rb) != 0 {
			return false
		}
	}
	return true
}

// rtSpecializationPrimes returns the first n primes, used as a deterministic
// source of distinct small positive integers for parameter specializations.
func rtSpecializationPrimes(n int) []int {
	if n <= 0 {
		return nil
	}
	primes := make([]int, 0, n)
	for candidate := 2; len(primes) < n; candidate++ {
		if isPrime(candidate) {
			primes = append(primes, candidate)
		}
	}
	return primes
}

// rtSpecializationSubs builds the k-th (k = 0..15) deterministic specialization
// point for params (sorted by name, for determinism): each parameter gets a
// distinct small positive integer, different across every k, so that no two of
// the (up to) 16 points coincide on any single parameter.
func rtSpecializationSubs(params []string, primes []int, k int) map[string]*RationalFunc {
	n := len(params)
	subs := make(map[string]*RationalFunc, n)
	for i, name := range params {
		idx := i + k*n
		val := primes[idx] + k
		subs[name] = NewRationalConst(big.NewRat(int64(val), 1))
	}
	return subs
}
