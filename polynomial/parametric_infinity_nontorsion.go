package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
	"sync"
)

// Parametric decision of the torsion of [inf+ - inf-] on y^2 = Q (beads Ferratica-cqd6 and
// Ferratica-5fzl; the latter removed the fixed four-point sample of the former).
//
// Setting: a descended integrand term is C(x)*w dx with w^2 = Q(x), Q squarefree of even degree
// m = 2g+2 >= 4 in K[x], K = Q(params). The caller (integrate_sqrt_compositum_isotypic.go /
// integrate_radical_compositum_isotypic.go, via antiInvariantQuadraticIntegral and
// quadratic_zero_residue_certificate.go) has already PROVED that every finite residue of the
// term vanishes and its residue at the two places at infinity is nonzero. By Liouville, the
// integral is then elementary only if the divisor class D = [inf+ - inf-] is torsion in the
// Jacobian of y^2 = Q(x) over the algebraic closure of K.
//
// decideParametricInfinityTorsion DECIDES that question. It is Trager, "Integration of Algebraic
// Functions", Ch.6 Sec 6.1-6.3 (printed pp.281-284), with the Pell equation over K in place of
// the linear system of Sec 6.1:
//
//  1. TWIST. Replacing Q by Qt = Q/lc(Q) is an isomorphism over the algebraic closure that maps
//     {inf+, inf-} to itself, so it does not change the torsion question, and it makes the two
//     places at infinity rational modulo every prime (a precondition of the mod-p order).
//
//  2. GOOD SPECIALIZATION. Find integers sigma for the parameters at which every coefficient
//     denominator is nonzero, deg Qt_sigma = m and Qt_sigma is squarefree over Q. The grid
//     {1..T}^n is enumerated shell by shell (T = 1, 2, ..., lexicographic inside a shell). The bad
//     locus is a proper closed subset of parameter space, cut out by finitely many nonzero
//     polynomials, so by Schwartz-Zippel a good grid point exists as soon as T exceeds its degree:
//     the search terminates, with no cap and no fixed sample. (It needs Q squarefree over K, which
//     is checked first: otherwise no good point exists.)
//
//  3. CANDIDATE ORDER (Thm 6.4 / Cor 6.5). At sigma take the first two good primes p < q (p >= 5,
//     Qt_sigma keeps its degree and stays squarefree mod the prime, denominators invertible; the
//     composite reduction params -> sigma -> F_prime). The order of D in Jac(F_prime) is the degree
//     of the fundamental solution of the polynomial Pell equation over F_prime (Abel), found by the
//     mod-p continued fraction of sqrt(Qt) (algebraic.infinityDivisorOrderModP, registered through
//     RegisterInfinityDivisorOrderModP). A torsion class of order M has order M/prime^a at a good
//     prime (reduction is injective on prime-to-p torsion), so M = N with
//     N = (prime-to-p part of ord_p) * (p-part of ord_q). If ord_p or ord_q is not compatible with
//     N (N divisible by ord and N/ord a power of the prime), D is NON-TORSION: a PROVED verdict.
//     Ten further good primes are tested the same way as cheap extra evidence.
//
//  4. DECISION. Otherwise D is torsion iff N*D is principal over K (Sec 6.1), iff the polynomial
//     Pell equation A^2 - Qt*B^2 = c, c in K*, has a solution with deg A <= N (for monic Qt the
//     minimal deg A is the order of D). The continued fraction of sqrt(Qt) over K((1/x)) is run
//     exactly (searchPellOverField). Every Pell solution is a convergent (Legendre's theorem for
//     Laurent series: |A/B - sqrt Qt| < |B|^-2), and convergent degrees strictly increase, so the
//     first convergent with constant complete quotient Q_{n+1} either has deg <= N (TORSION, with
//     the exact certificate A, B, c) or the degrees pass N first (NON-TORSION).
//
// The only non-verdict is a RESOURCE decline: some Pell polynomial's coefficients exceed
// infinityPellMaxCoefficientBits bits, or the mod-p order cannot be computed at two primes. That
// is reported as decided=false and is never read as "torsion" or "non-torsion".

// InfinityDivisorOrderModP returns the order of [inf+ - inf-] in Jac(F_p) for y^2 = q(x), q monic
// with rational coefficients (low to high), or ok=false when p is a bad prime for q. Registered by
// package algebraic.
type InfinityDivisorOrderModP func(q []*big.Rat, p int64) (int64, bool)

var infinityDivisorOrderModPFunc InfinityDivisorOrderModP
var infinityDivisorOrderModPMu sync.RWMutex

// RegisterInfinityDivisorOrderModP wires the mod-p order computation (package algebraic) in.
// Called from an algebraic init(); avoids an import cycle (polynomial cannot import algebraic).
func RegisterInfinityDivisorOrderModP(f InfinityDivisorOrderModP) {
	infinityDivisorOrderModPMu.Lock()
	defer infinityDivisorOrderModPMu.Unlock()
	infinityDivisorOrderModPFunc = f
}

func getInfinityDivisorOrderModP() InfinityDivisorOrderModP {
	infinityDivisorOrderModPMu.RLock()
	defer infinityDivisorOrderModPMu.RUnlock()
	return infinityDivisorOrderModPFunc
}

const (
	// infinityPellMaxCoefficientBits bounds the coefficient bits of every polynomial of the Pell
	// continued fraction over K. Exceeding it is a RESOURCE decline (decided=false), never a
	// verdict: the mathematics is unchanged, only this run stops.
	infinityPellMaxCoefficientBits = 200000
	// infinityTorsionExtraPrimes is the number of good primes beyond the first two whose order is
	// also tested for compatibility with N.
	infinityTorsionExtraPrimes = 10
	// infinityTorsionPrimeLimit bounds the prime scan (every prime is good except finitely many:
	// those dividing a denominator, the leading coefficient or the discriminant).
	infinityTorsionPrimeLimit = 20000
	// infinityTorsionMaxSpecializations bounds the sigma search. A good sigma always exists
	// (Schwartz-Zippel: the bad locus is a proper hypersurface), and in practice the first few
	// grid points are good; the bound only stops a pathological run. Reaching it is a RESOURCE
	// decline (decided=false), never a verdict.
	infinityTorsionMaxSpecializations = 20000
)

// infinityTorsionDecision is the outcome of decideParametricInfinityTorsion.
type infinityTorsionDecision struct {
	decided bool // false: resource decline, no verdict
	torsion bool
	order   int // N (torsion case): the order of [inf+ - inf-]
	// pellA, pellB, pellC (torsion case): pellA^2 - (Q/lc Q)*pellB^2 = pellC, a nonzero constant
	// of K, with deg pellA = order.
	pellA, pellB *PolyOverField
	pellC        *RationalFunc
	description  string // human-readable certificate (sigma, primes, orders, N, and how decided)
}

// parametricInfinityDivisorNonTorsion reports whether [inf+ - inf-] on y^2 = Q(x) over
// K = Q(params)(x) is PROVED non-torsion. It is a thin wrapper over decideParametricInfinityTorsion:
// ("", false) means torsion or undecided, never a verdict.
func parametricInfinityDivisorNonTorsion(Q *PolyOverField) (string, bool) {
	d := decideParametricInfinityTorsion(Q)
	if d.decided && !d.torsion {
		return d.description, true
	}
	return "", false
}

// infinityTorsionParameters collects the parameter names of Q exactly as
// polyCoprimeCertifiedBySpecialization does (squarefree.go): every variable of a coefficient's
// Num and Den, sorted. ok=false when a coefficient mentions the main variable itself.
func infinityTorsionParameters(Q *PolyOverField) ([]string, bool) {
	paramSet := map[string]bool{}
	addRF := func(c *RationalFunc) {
		if c == nil {
			return
		}
		for _, v := range collectPolyVariables(c.Num) {
			paramSet[v] = true
		}
		for _, v := range collectPolyVariables(c.Den) {
			paramSet[v] = true
		}
	}
	addRF(Q.Const)
	for t := Q.Head; t != nil; t = t.Next {
		addRF(t.Coeff)
	}
	if paramSet[Q.Var] {
		return nil, false
	}
	params := make([]string, 0, len(paramSet))
	for v := range paramSet {
		params = append(params, v)
	}
	sort.Strings(params)
	return params, true
}

// polyOverFieldFromCoeffs builds sum c[i]*v^i.
func polyOverFieldFromCoeffs(v string, c []*RationalFunc) *PolyOverField {
	out := NewPolyOverFieldZero()
	for i, ci := range c {
		if ci == nil || ci.IsZero() {
			continue
		}
		out = out.Add(NewPolyOverFieldMonomial(v, ci, i))
	}
	return normalizePolyOverFieldInput(out)
}

// monicTwistOverField returns Q/lc(Q) with simplified coefficients and leading coefficient
// exactly 1.
func monicTwistOverField(Q *PolyOverField) (*PolyOverField, bool) {
	Q = normalizePolyOverFieldInput(Q)
	if Q.IsZero() {
		return nil, false
	}
	m := Q.Degree()
	lc := Q.LeadingCoeff()
	if lc == nil || lc.IsZero() {
		return nil, false
	}
	inv := lc.Inv()
	coeffs := make([]*RationalFunc, m+1)
	for i := 0; i < m; i++ {
		coeffs[i] = getCoeffAtDegree(Q, i).Mul(inv).Simplify()
	}
	coeffs[m] = rationalOne
	return polyOverFieldFromCoeffs(Q.Var, coeffs), true
}

// infinityTorsionForEachShellPoint calls visit on every point of {1..T}^n whose maximum
// coordinate is exactly T, in lexicographic order, until visit returns true (then true is
// returned). n = 0 has the single empty point in shell 1 only.
func infinityTorsionForEachShellPoint(n, T int, visit func(pt []int) bool) bool {
	pt := make([]int, n)
	var rec func(i int, hasT bool) bool
	rec = func(i int, hasT bool) bool {
		if i == n {
			if !hasT && n > 0 {
				return false
			}
			return visit(pt)
		}
		for v := 1; v <= T; v++ {
			pt[i] = v
			if rec(i+1, hasT || v == T) {
				return true
			}
		}
		return false
	}
	return rec(0, false)
}

// infinityTorsionSpecialize specializes the parameters of Q to subs and returns the rational
// coefficients (low to high) when sigma is good: all denominators nonzero, degree m kept,
// squarefree over Q.
func infinityTorsionSpecialize(Q *PolyOverField, params []string, subs map[string]*RationalFunc, m int) ([]*big.Rat, bool) {
	var sq *PolyOverField
	if len(params) == 0 {
		sq = Q
	} else {
		s, err := substituteInPolyOverFieldCoeffs(Q, subs)
		if err != nil || s == nil {
			return nil, false
		}
		sq = s
	}
	sq = normalizePolyOverFieldInput(sq)
	if sq == nil || sq.IsZero() || sq.Degree() != m || !polyOverFieldCoeffsArePureRationals(sq) {
		return nil, false
	}
	coeffs, err := polyOverFieldRatCoeffs(sq)
	if err != nil || len(coeffs) != m+1 {
		return nil, false
	}
	if coeffs[m] == nil || coeffs[m].Sign() == 0 {
		return nil, false
	}
	if !uIsSquarefree(uPoly(coeffs)) {
		return nil, false
	}
	return coeffs, true
}

// infinityTorsionPPart returns the largest power of p dividing n (n >= 1).
func infinityTorsionPPart(n, p int64) int64 {
	out := int64(1)
	for n%p == 0 {
		n /= p
		out *= p
	}
	return out
}

// infinityOrderCompatibleWithN reports whether a good prime r with order ord of the reduced class
// is compatible with a torsion order N of the class over K: ord divides N and N/ord is a power
// of r (r^0 = 1 allowed). A torsion class of order N has order N/r^a at a good prime r.
func infinityOrderCompatibleWithN(ord, r, N int64) bool {
	if ord <= 0 || N%ord != 0 {
		return false
	}
	q := N / ord
	for q%r == 0 {
		q /= r
	}
	return q == 1
}

// decideParametricInfinityTorsion decides whether [inf+ - inf-] is torsion on y^2 = Q over
// K = Q(params)(x); see the header comment for the procedure and its sources. Q must be
// squarefree of even degree >= 4 in the main variable. With no parameters sigma is empty and
// Qt_sigma = Qt.
func decideParametricInfinityTorsion(Q *PolyOverField) infinityTorsionDecision {
	return decideParametricInfinityTorsionWith(Q, getInfinityDivisorOrderModP())
}

// decideParametricInfinityTorsionWith is decideParametricInfinityTorsion with the mod-p order
// supplied explicitly (tests use it to reach the Pell branches with chosen candidate orders
// without touching the global registration).
func decideParametricInfinityTorsionWith(Q *PolyOverField, orderFn InfinityDivisorOrderModP) infinityTorsionDecision {
	decline := func(format string, args ...interface{}) infinityTorsionDecision {
		return infinityTorsionDecision{decided: false, description: fmt.Sprintf(format, args...)}
	}
	if orderFn == nil {
		return decline("the mod-p order of [inf+ - inf-] is not registered (package algebraic not linked)")
	}
	Q = normalizePolyOverFieldInput(Q)
	if Q == nil || Q.IsZero() {
		return decline("empty radicand")
	}
	m := Q.Degree()
	if m < 4 || m%2 != 0 {
		return decline("the radicand does not have even degree >= 4")
	}
	params, ok := infinityTorsionParameters(Q)
	if !ok {
		return decline("a coefficient of the radicand mentions the main variable")
	}

	// A good sigma exists only when Q is squarefree over K (then the search below terminates).
	Qp, err := Q.Differentiate()
	if err != nil {
		return decline("derivative of the radicand failed")
	}
	if g, gerr := PolyGCD(Q, Qp); gerr != nil || g == nil || g.IsZero() || normalizePolyOverFieldInput(g).Degree() > 0 {
		return decline("the radicand is not squarefree over K")
	}

	Qt, ok := monicTwistOverField(Q)
	if !ok || Qt.Degree() != m {
		return decline("could not form the monic twist Q/lc(Q)")
	}

	// Step 2: the first good sigma on the max-norm shells of {1..T}^n.
	var coeffs []*big.Rat
	var subs map[string]*RationalFunc
	found := false
	tried := 0
	for T := 1; !found && tried < infinityTorsionMaxSpecializations; T++ {
		if len(params) == 0 && T > 1 {
			break
		}
		infinityTorsionForEachShellPoint(len(params), T, func(pt []int) bool {
			if tried >= infinityTorsionMaxSpecializations {
				return true // stop the shell; found stays false
			}
			tried++
			s := make(map[string]*RationalFunc, len(params))
			for i, name := range params {
				s[name] = NewRationalConst(big.NewRat(int64(pt[i]), 1))
			}
			c, good := infinityTorsionSpecialize(Q, params, s, m)
			if !good {
				return false
			}
			coeffs, subs, found = c, s, true
			return true
		})
	}
	if !found {
		return decline("RESOURCE decline: none of the first %d specializations of the parameters is good (squarefree at the given degree)", tried)
	}
	sigma := renderNonTorsionSpecialization(params, subs)
	twisted := make([]*big.Rat, len(coeffs))
	for i, c := range coeffs {
		twisted[i] = new(big.Rat).Quo(c, coeffs[m])
	}

	// Step 3: the first two good primes give the only possible torsion order N.
	type primeOrder struct{ p, ord int64 }
	var good []primeOrder
	nextPrime := int64(5)
	scan := func() (primeOrder, bool) {
		for nextPrime < infinityTorsionPrimeLimit {
			p := nextPrime
			nextPrime += 2
			if !isPrime(int(p)) {
				continue
			}
			if ord, ok := orderFn(twisted, p); ok && ord > 0 {
				return primeOrder{p, ord}, true
			}
		}
		return primeOrder{}, false
	}
	for len(good) < 2 {
		po, ok := scan()
		if !ok {
			return decline("at the specialization %s fewer than two good primes were found below %d", sigma, infinityTorsionPrimeLimit)
		}
		good = append(good, po)
	}
	P, Qq := good[0], good[1]
	N := (P.ord / infinityTorsionPPart(P.ord, P.p)) * infinityTorsionPPart(Qq.ord, P.p)
	ordersText := fmt.Sprintf("at the specialization %s of the parameters, [∞₊−∞₋] has order %d in Jac(F_%d) and %d in Jac(F_%d), "+
		"so a torsion order can only be N = %d (Trager Thm 6.4 / Cor 6.5)", sigma, P.ord, P.p, Qq.ord, Qq.p, N)

	if !infinityOrderCompatibleWithN(P.ord, P.p, N) || !infinityOrderCompatibleWithN(Qq.ord, Qq.p, N) {
		return infinityTorsionDecision{
			decided: true, torsion: false,
			description: fmt.Sprintf("%s; the orders %d (mod %d) and %d (mod %d) are incompatible with any common torsion order, so the class is NON-torsion",
				ordersText, P.ord, P.p, Qq.ord, Qq.p),
		}
	}

	// Step 2 of the plan: extra evidence at up to ten further good primes.
	for extra := 0; extra < infinityTorsionExtraPrimes; extra++ {
		po, ok := scan()
		if !ok {
			break
		}
		if !infinityOrderCompatibleWithN(po.ord, po.p, N) {
			return infinityTorsionDecision{
				decided: true, torsion: false,
				description: fmt.Sprintf("%s; the order %d at the further good prime %d is incompatible with N = %d, so the class is NON-torsion",
					ordersText, po.ord, po.p, N),
			}
		}
	}

	// Step 4: N*D principal over K iff the Pell equation has a solution with deg A <= N.
	res := searchPellOverField(Qt, int(N))
	switch res.status {
	case pellSearchFound:
		note := ""
		if int64(res.A.Degree()) != N {
			note = fmt.Sprintf(" (NOTE: deg A = %d differs from the predicted N = %d)", res.A.Degree(), N)
		}
		return infinityTorsionDecision{
			decided: true, torsion: true,
			order: res.A.Degree(),
			pellA: res.A, pellB: res.B, pellC: res.C,
			description: fmt.Sprintf("%s; the polynomial Pell equation A^2 - (Q/lc Q)*B^2 = const over K has a solution of degree %d "+
				"(convergent %d of the continued fraction of sqrt(Q/lc Q) over K((1/x)); A^2 - (Q/lc Q)*B^2 = %s), so [∞₊−∞₋] is TORSION of order %d%s",
				ordersText, res.A.Degree(), res.index, res.C.String(), res.A.Degree(), note),
		}
	case pellSearchBeyondBound:
		return infinityTorsionDecision{
			decided: true, torsion: false,
			description: fmt.Sprintf("%s; the continued fraction of sqrt(Q/lc Q) over K((1/x)) has no convergent solving the Pell equation "+
				"with deg A <= %d (Legendre/Abel: every solution is a convergent and the degrees strictly increase; the convergents pass degree %d "+
				"first), so N*[∞₊−∞₋] is not principal and the class is NON-torsion", ordersText, N, N),
		}
	default:
		return infinityTorsionDecision{
			decided:     false,
			description: fmt.Sprintf("%s; RESOURCE decline of the Pell search over K, no verdict: %s", ordersText, res.note),
		}
	}
}

// rationalFuncExactSquareRoot returns s in K(x) with s^2 = r when r is a square there, else
// ok=false. r = Num/Den with Num*Den a square rho^2 gives s = rho/Den; the identity s^2 = r is
// re-checked exactly.
func rationalFuncExactSquareRoot(r *RationalFunc) (*RationalFunc, bool) {
	if r == nil || r.IsZero() {
		return nil, false
	}
	r = r.Simplify()
	rho, ok := exactEulerPolynomialSquareRoot(r.Num.Mul(r.Den))
	if !ok || rho == nil {
		return nil, false
	}
	s := NewRationalFunc(rho, r.Den).Simplify()
	if !s.Mul(s).Sub(r).Simplify().IsZero() {
		return nil, false
	}
	return s, true
}

// parametricInfinityTermResult resolves a descended term omega = C(x)*name dx, name^2 = Q, whose
// finite residues all vanish and whose residue at infinity does not (the caller has established
// both), by deciding the torsion of [inf+ - inf-] (decideParametricInfinityTorsion):
//   - non-torsion: a certified non-elementary result (Liouville);
//   - torsion: integrateTorsionInfinityTerm subtracts the residue-matched logarithmic
//     derivative and decides the remainder, giving a certified non-elementary result or an
//     elementary one;
//   - undecided (resource decline, or a step not constructed): nil, and the caller declines the
//     route exactly as before. Never a verdict.
//
// hasG0 reports a y^0 part of the term (it is folded into term but not into C): its integral is
// a rational function, which does not change a non-elementary verdict but is not added to an
// elementary result here, so that case declines.
func parametricInfinityTermResult(C *RationalFunc, Q *PolyOverField, baseVar, name string, term *RationalFunc, hasG0 bool, tracer Tracer) *IntegrationResult {
	dec := decideParametricInfinityTorsion(Q)
	if !dec.decided {
		tracer.AddStep("Zero-residue certificate",
			"Residue over infinity is nonzero with symbolic coefficients and the parametric torsion decision could not be completed: "+
				dec.description+"; declining.", "")
		return nil
	}
	if !dec.torsion {
		reason := "certified non-elementary: every finite residue of the descended term vanishes, its residue at infinity is nonzero, and [∞₊−∞₋] is non-torsion (Liouville; Trager Ch.6 Sec 6.2-6.3), " + dec.description
		tracer.AddStep("Infinity-divisor certificate", reason, "")
		return &IntegrationResult{IsElementary: false, NonElementaryReason: reason, NonElementaryPart: term}
	}
	res, decided, why := integrateTorsionInfinityTerm(C, Q, baseVar, name, term, dec)
	if !decided {
		tracer.AddStep("Infinity-divisor torsion",
			fmt.Sprintf("[∞₊−∞₋] is torsion of order %d (%s), but the term was not finished: %s; declining.", dec.order, dec.description, why), "")
		return nil
	}
	if !res.IsElementary {
		tracer.AddStep("Infinity-divisor certificate", res.NonElementaryReason, "")
		return res
	}
	if hasG0 {
		tracer.AddStep("Infinity-divisor torsion",
			"The anti-invariant part has an elementary integral, but the term also has a y^0 part whose rational integral is not added to it here; declining.", "")
		return nil
	}
	tracer.AddStep("Infinity-divisor torsion", why, "")
	return res
}

// integrateTorsionInfinityTerm finishes the descended term omega = C(x)*y dx, y^2 = Q(x) (y is
// the generator name), when every finite residue vanishes, the residue at infinity does not, and
// dec proves [inf+ - inf-] TORSION with the Pell certificate A^2 - (Q/lc Q)*B^2 = c (Trager Ch.6
// Sec 6.1: the class of order N is the divisor of the function f below).
//
// With s^2 = lc(Q), f = A + (B/s)*y has f*fbar = c, a constant, so its logarithmic derivative is
// ANTI-invariant and s cancels: d log f = (E/s)*y dx with
//
//	E = (A*B' - A'*B + A*B*Q'/(2Q)) / c  in K(x).
//
// (The invariant part (1/2)(A^2 - Qt*B^2)'/c vanishes because c is constant.) E has poles only at
// the roots of Q, which are ramified places of zero residue, and a nonzero residue at infinity
// (div f = N*(inf+ - inf-) up to sign). Choose r = T(C)/T(E), T the x^-1 coefficient of
// quadraticInfinityResidueCoefficient; then omega' = (C - r*E)*y dx has ALL residues zero, and
//
//	omega = omega' + (r*s) * d log f,   kappa = r*s a constant of K(s).
//
// omega is elementary iff omega' is (Liouville: subtracting a logarithmic derivative changes
// nothing), and with all residues zero omega' is elementary iff it is exact, d(B_rde*y), i.e. iff
// B_rde' + (Q'/(2Q))*B_rde = C - r*E has a solution in K(x): antiInvariantQuadraticIntegral decides
// exactly that. The result is then B_rde*y + r*s*log(A + (B/s)*y).
//
// Returns (res, decided, reason): a non-elementary res is CERTIFIED (reason unused); an
// elementary res comes with a description in reason; decided=false is "no verdict / not
// constructed", with the reason.
func integrateTorsionInfinityTerm(C *RationalFunc, Q *PolyOverField, baseVar, name string, term *RationalFunc, dec infinityTorsionDecision) (*IntegrationResult, bool, string) {
	fail := func(format string, args ...interface{}) (*IntegrationResult, bool, string) {
		return nil, false, fmt.Sprintf(format, args...)
	}
	if !dec.decided || !dec.torsion || dec.pellA == nil || dec.pellB == nil || dec.pellC == nil || dec.pellC.IsZero() {
		return fail("no torsion certificate")
	}
	if C == nil || C.IsZero() || Q == nil || baseVar == "" || name == "" {
		return fail("empty input")
	}
	Q = normalizePolyOverFieldInput(Q)
	if Q.Var != baseVar || Q.Degree() < 4 || Q.Degree()%2 != 0 {
		return fail("radicand is not an even-degree polynomial in the base variable")
	}
	A, B := dec.pellA, dec.pellB

	// E = (2Q(A*B' - A'*B) + A*B*Q') / (2*Q*c).
	Ap, err1 := A.Differentiate()
	Bp, err2 := B.Differentiate()
	Qp, err3 := Q.Differentiate()
	if err1 != nil || err2 != nil || err3 != nil {
		return fail("differentiation of the Pell solution failed")
	}
	two := NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1)))
	numE := normalizePolyOverFieldInput(
		two.Mul(Q).Mul(A.Mul(Bp).Sub(Ap.Mul(B))).Add(A.Mul(B).Mul(Qp)))
	denE := normalizePolyOverFieldInput(two.Mul(Q))
	numRF, err1 := polyOverFieldToRationalFuncMultivariate(numE)
	denRF, err2 := polyOverFieldToRationalFuncMultivariate(denE)
	if err1 != nil || err2 != nil {
		return fail("conversion of the logarithmic derivative failed")
	}
	Erf := numRF.Div(denRF.Mul(dec.pellC)).Simplify()
	if Erf.IsZero() {
		return fail("the logarithmic derivative of the Pell function vanishes")
	}

	// r = T(C)/T(E).
	residueCoeff := func(g *RationalFunc) (*RationalFunc, bool) {
		N, e1 := PolyMVToPolyOverFieldSafe(g.Num, baseVar)
		D, e2 := PolyMVToPolyOverFieldSafe(g.Den, baseVar)
		if e1 != nil || e2 != nil {
			return nil, false
		}
		N, D = normalizePolyOverFieldInput(N), normalizePolyOverFieldInput(D)
		if D.IsZero() {
			return nil, false
		}
		return quadraticInfinityResidueCoefficient(N, D, Q)
	}
	TC, ok1 := residueCoeff(C)
	TE, ok2 := residueCoeff(Erf)
	if !ok1 || !ok2 {
		return fail("could not expand at infinity")
	}
	if TE == nil || TE.IsZero() {
		return fail("the logarithmic derivative of the Pell function has no residue at infinity (inconsistent certificate)")
	}
	r := TC.Div(TE).Simplify()

	// Remainder omega' = (C - r*E)*y dx: every residue is zero.
	Cprime := C.Sub(r.Mul(Erf)).Simplify()
	var Brde *RationalFunc
	if Cprime.IsZero() {
		Brde = rationalZero
	} else {
		B0, elementary, decided, why := antiInvariantQuadraticIntegral(Cprime, Q, baseVar)
		if !decided {
			return fail("the residue-matched remainder (C - r*E)*y dx was not decided: %s", why)
		}
		if !elementary {
			reason := fmt.Sprintf("certified non-elementary: every finite residue of the descended term vanishes and [∞₊−∞₋] is TORSION of order %d "+
				"(Trager Ch.6 Sec 6.1-6.3; %s); subtracting the constant multiple r*s of the logarithmic derivative of f = A + (B/s)*y (f*fbar = c, A^2 - (Q/lc Q)*B^2 = c) "+
				"matched to the residue at infinity leaves a differential with all residues zero, which is not exact (Liouville): %s",
				dec.order, dec.description, why)
			return &IntegrationResult{IsElementary: false, NonElementaryReason: reason, NonElementaryPart: term}, true, ""
		}
		Brde = B0
	}

	// Elementary: B_rde*y + r*s*log(A + (B/s)*y), which needs s = sqrt(lc Q) in K.
	s, isSquare := rationalFuncExactSquareRoot(Q.LeadingCoeff())
	if !isSquare {
		return fail("torsion; elementary; the log term needs sqrt(lc) outside K (not constructed)")
	}
	Arf, err1 := polyOverFieldToRationalFuncMultivariate(A)
	Brf, err2 := polyOverFieldToRationalFuncMultivariate(B)
	if err1 != nil || err2 != nil {
		return fail("conversion of the Pell solution failed")
	}
	yRF := NewRationalFunc(NewPolyVar(name), polyOne)
	arg := Arf.Add(Brf.Div(s).Mul(yRF)).Simplify()
	kappa := r.Mul(s).Simplify()
	res := &IntegrationResult{
		RationalPartDen: NewPolyOverFieldConst(rationalOne),
		RealLogParts:    []*RealLogTerm{{Coeff: kappa, Arg: arg}},
		IsElementary:    true,
	}
	if Brde.IsZero() {
		res.RationalPartNum = NewPolyOverFieldZero()
	} else {
		res.RationalPartNum = NewPolyOverFieldMonomial(name, Brde, 1)
	}
	desc := fmt.Sprintf("[∞₊−∞₋] is torsion of order %d and the remainder after subtracting the residue-matched logarithmic derivative is exact: "+
		"the integral is (%s)*%s + (%s)*log(%s)", dec.order, Brde.String(), name, kappa.String(), arg.String())
	return res, true, desc
}

// ---- the Pell equation over K = Q(params) by the continued fraction of sqrt(Qt) ----

type pellSearchStatus int

const (
	// pellSearchFound: a convergent with constant complete quotient and deg A <= the bound.
	pellSearchFound pellSearchStatus = iota
	// pellSearchBeyondBound: the convergent degrees passed the bound with no Pell solution: none
	// exists with deg A <= the bound.
	pellSearchBeyondBound
	// pellSearchUndecided: a resource guardrail (coefficient bits) or an internal inconsistency
	// stopped the search. No verdict.
	pellSearchUndecided
)

type pellSearchResult struct {
	status pellSearchStatus
	A, B   *PolyOverField // found: A^2 - Qt*B^2 = C
	C      *RationalFunc  // found: a nonzero element of K
	index  int            // found: the convergent number n (0 = a0)
	note   string
}

// polyPartSqrtMonicOverField returns the polynomial part a0 of sqrt(Qt) in K((1/x)) for monic Qt
// of even degree 2h: the unique monic a0 of degree h with deg(Qt - a0^2) < h. The coefficient of
// x^(h+k) in a0^2 is 2*a0[k] + (products of higher coefficients), solved for k = h-1 .. 0.
func polyPartSqrtMonicOverField(Qt *PolyOverField) (*PolyOverField, bool) {
	m := Qt.Degree()
	if m < 2 || m%2 != 0 || !Qt.LeadingCoeff().IsOne() {
		return nil, false
	}
	h := m / 2
	half := NewRationalConst(ratHalf())
	a0 := make([]*RationalFunc, h+1)
	a0[h] = rationalOne
	for k := h - 1; k >= 0; k-- {
		acc := rationalZero
		for i := k + 1; i <= h-1; i++ {
			acc = acc.Add(a0[i].Mul(a0[h+k-i]))
		}
		a0[k] = getCoeffAtDegree(Qt, h+k).Sub(acc).Mul(half).Simplify()
	}
	return polyOverFieldFromCoeffs(Qt.Var, a0), true
}

// searchPellOverField runs the continued fraction of sqrt(Qt) over K((1/x)), Qt monic of even
// degree >= 2 in K[x], looking for the first convergent h/k whose complete quotient Q_{n+1} is
// constant, i.e. h^2 - Qt*k^2 = +-Q_{n+1} in K*. Every solution of A^2 - Qt*B^2 = c (c in K*) is
// a convergent (Legendre's theorem for Laurent series) and the convergent degrees strictly
// increase, so the first such convergent is the fundamental solution and its degree is the order
// of [inf+ - inf-].
//
// The state is exactly polynomialPellFundamental's (integrate_pseudo_elliptic.go), with
// polynomials in x over K: alpha_n = (sqrt(Qt) + P_n)/Q_n, a_n = floor(alpha_n),
// P_{n+1} = a_n*Q_n - P_n, Q_{n+1} = (Qt - P_{n+1}^2)/Q_n (exact), and
// a_{n+1} = floor((a0 + P_{n+1})/Q_{n+1}), which equals floor(alpha_{n+1}) because
// deg(sqrt(Qt) - a0) < 0.
func searchPellOverField(Qt *PolyOverField, maxDegA int) pellSearchResult {
	undecided := func(format string, args ...interface{}) pellSearchResult {
		return pellSearchResult{status: pellSearchUndecided, note: fmt.Sprintf(format, args...)}
	}
	Qt = normalizePolyOverFieldInput(Qt)
	a0, ok := polyPartSqrtMonicOverField(Qt)
	if !ok {
		return undecided("Qt is not monic of even degree >= 2")
	}
	simp := func(p *PolyOverField) *PolyOverField {
		return normalizePolyOverFieldInput(simplifyPolyOverFieldCoeffs(normalizePolyOverFieldInput(p)))
	}
	tooBig := func(ps ...*PolyOverField) bool {
		for _, p := range ps {
			if polyOverFieldCoefficientBits(p, infinityPellMaxCoefficientBits) > infinityPellMaxCoefficientBits {
				return true
			}
		}
		return false
	}

	zero := NewPolyOverFieldZero()
	one := NewPolyOverFieldConst(rationalOne)
	P, Q := zero, one
	a := a0
	hPrev, hPrev2 := one, zero
	kPrev, kPrev2 := zero, one
	prevDeg := -1
	for n := 0; ; n++ {
		h := simp(a.Mul(hPrev).Add(hPrev2))
		k := simp(a.Mul(kPrev).Add(kPrev2))
		if h.IsZero() || h.Degree() <= prevDeg {
			return undecided("convergent degrees did not strictly increase at step %d (internal inconsistency)", n)
		}
		prevDeg = h.Degree()
		if h.Degree() > maxDegA {
			return pellSearchResult{status: pellSearchBeyondBound, index: n}
		}
		if tooBig(h, k) {
			return undecided("coefficients of the convergents exceed %d bits at step %d", infinityPellMaxCoefficientBits, n)
		}

		Pn := simp(a.Mul(Q).Sub(P))
		numQ := simp(Qt.Sub(Pn.Mul(Pn)))
		Qn, rem, err := PolyDivide(numQ, Q)
		if err != nil || !normalizePolyOverFieldInput(rem).IsZero() {
			return undecided("(Qt - P^2)/Q was not exact at step %d (internal inconsistency)", n)
		}
		Qn = simp(Qn)
		if Qn.IsZero() {
			return undecided("complete quotient vanished at step %d (internal inconsistency)", n)
		}
		if tooBig(Pn, Qn) {
			return undecided("coefficients of the continued fraction exceed %d bits at step %d", infinityPellMaxCoefficientBits, n)
		}

		if Qn.Degree() == 0 {
			cc := simp(h.Mul(h).Sub(Qt.Mul(k.Mul(k))))
			if cc.IsZero() || cc.Degree() != 0 {
				return undecided("h^2 - Qt*k^2 is not a nonzero constant at the terminal step %d (internal inconsistency)", n)
			}
			return pellSearchResult{status: pellSearchFound, A: h, B: k, C: cc.Const, index: n}
		}

		hPrev2, hPrev = hPrev, h
		kPrev2, kPrev = kPrev, k
		P, Q = Pn, Qn
		quo, _, err := PolyDivide(simp(a0.Add(P)), Q)
		if err != nil {
			return undecided("floor((a0 + P)/Q) failed at step %d", n)
		}
		a = simp(quo)
		if a.IsZero() {
			return undecided("partial quotient vanished at step %d (internal inconsistency)", n)
		}
	}
}

// renderNonTorsionSpecialization deterministically renders a parameter specialization for the
// certificate description, e.g. "a=2, b=3", or "none" when there are no parameters.
func renderNonTorsionSpecialization(params []string, subs map[string]*RationalFunc) string {
	if len(params) == 0 {
		return "none"
	}
	parts := make([]string, 0, len(params))
	for _, name := range params {
		valStr := "?"
		if v := subs[name]; v != nil {
			valStr = v.String()
		}
		parts = append(parts, fmt.Sprintf("%s=%s", name, valStr))
	}
	return strings.Join(parts, ", ")
}
