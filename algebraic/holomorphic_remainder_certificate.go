package algebraic

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"ferratica/polynomial"
)

// Holomorphic-remainder non-elementarity certificate (Ferratica-c557, part b).
//
// THEOREM. Let h dx be the Hermite-reduced remainder of an algebraic integrand, let
// L = sum_j c_j log u_j be ANY finite sum of logarithms (constants c_j and algebraic functions
// u_j, over the algebraic closure of the constant field), and let
//
//	Delta = h - L'.
//
// If Delta dx is HOLOMORPHIC at every place of the curve, finite and infinite, and Delta != 0, then
// the integral of h dx is NOT elementary.
//
// PROOF. Suppose it is elementary. Liouville (Trager Ch.4, printed p.263) gives
//
//	h dx = dV + sum_i d_i dlog w_i
//
// with V an algebraic function and the d_i constants. Subtracting L' dx,
//
//	Delta dx - dV = sum_i d_i dlog w_i - sum_j c_j dlog u_j .
//
// The right side is a constant-coefficient combination of logarithmic differentials. The left side
// has NO residues: Delta dx is holomorphic by hypothesis, and dV has no residue anywhere (the
// derivative of an algebraic function). Choose a Q-basis of the span of the coefficients
// {d_i, c_j} and regroup the sum over that basis (Trager Ch.5 §1, printed p.273, eq. (3)): every
// basis element multiplies a dlog of a function u_k. The residue of dlog u_k at a place is the
// integer v_P(u_k); zero total residues and Q-independence of the basis force every such integer
// to vanish, so each u_k has order zero everywhere and is a constant, and the dlog sum is
// identically zero. Hence Delta dx = dV. If V had a pole at a place P, Lemma 4.4 (printed p.269)
// gives v_P(dV) = v_P(V) - 1 <= -2, a pole of Delta dx, contradicting holomorphy. So V has no
// poles, so V is a constant, so dV = 0 and Delta = 0, contradicting Delta != 0. QED.
//
// SOUNDNESS. It rests only on the exact checks of Delta below. L is a PROPOSAL: a wrong L yields a
// Delta with nonzero residues, which fails check (2), and no verdict is given. The one thing that
// is taken from the caller is that Delta really is h - L' for a genuine L: logPartRemainderAfterTerms
// computes L' through logTermDerivative, the same exact relative-trace derivative that the exact
// derivative gate uses to CERTIFY elementary answers. A RootSum term sum_{P(z)=0} c(z) log v(z)
// contributes the trace of c(z) v'/v, an element of K(x,y); the coefficients of Delta are required
// below to be free of every residue-field generator, which is what a completed trace looks like.
//
// THE CHECKS (Delta = sum_i c_i(x) y^i, F(X,Y) the minimal polynomial of y).
//
//	(1) Simple finite poles. F is monic in Y with coefficients in K[x], so y is integral over K[x]
//	    and regular at every finite place. Write Delta = g(x,y)/D(x) with g in K[x][y] and D in K[x],
//	    D the lcm of the denominators of the c_i, and require D SQUAREFREE. At a place P of branch
//	    index r over a root x0 of D, v_P(g) >= 0, v_P(D) = r (a simple root of D) and v_P(dx) = r-1
//	    (Trager Thm 5.1 proof, printed p.274, eq. (5)-(6)), so v_P(Delta dx) >= -1: at most a simple
//	    pole, which is the hypothesis of Trager Thm 5.2 (printed p.275). Over every other finite
//	    place Delta is regular and so is Delta dx.
//
//	(2) Zero residues at every finite place. Trager formula (7) (printed p.276, and §5.4),
//
//	        R(Z) = res_X( res_Y( Z D'(X) - g(X,Y), F(X,Y) ), D(X) ),
//
//	    has as roots the residues of Delta dx divided by the branch index, over ALL places above the
//	    roots of D, branch places included (Thm 5.2: the residue at a place of branch index r is
//	    r g/D' evaluated at the place). Every root of F(x0, Y) is the value of y at some place over
//	    x0, so R(Z) = c Z^k exactly when every residue vanishes. The elimination target is the FULL
//	    squarefree D: the reduced branch-free target that the log-part residue polynomial uses would
//	    drop precisely the branch primes, whose residues must be tested here. A simple pole with
//	    zero residue is no pole, so (1) and (2) give: Delta dx is holomorphic at every finite place.
//
//	(3) Holomorphic at infinity. Put t = 1/x and Y = y t^m with m = max_j ceil(deg a_j/(n-j)), so
//	    that G(t,Y) = t^{mn} F(1/t, Y/t^m) is monic in Y with G_j in K[t]. On each lower-hull segment
//	    of the Newton polygon of G at t = 0 (points (j, v_t G_j)) every root branch has the same
//	    v_t(Y) = s, the negated slope, so v_t(y) = s - m on that segment; only valuations enter, so
//	    K may carry symbolic parameters. Let q be the denominator of s - m in lowest terms. A place
//	    on that segment has ramification index e with v_P(y) = e (s - m) an integer, so q | e.
//	    By the ultrametric inequality v_t(Delta) >= beta = min_i ( v_t(c_i) + i v_t(y) ), with
//	    v_t(c_i) = deg den - deg num. At such a place v_P(dx) = -e - 1, so Delta dx is holomorphic
//	    iff e v_t(Delta) >= e + 1, i.e. v_t(Delta) >= 1 + 1/e. Since e >= q, beta >= 1 + 1/q is
//	    SUFFICIENT, and it is a lower bound, so this test can only decline, never mis-certify.
//
//	(4) Delta != 0, exactly.
//
// SCOPE (declines, never verdicts). The constant field must be Q(parameters): a field carrying
// algebraic constants or tower extensions declines. F must be monic with polynomial coefficients
// (a rational-coefficient model where y is not integral declines). The differentiation operator
// must be plain d/dx. R(Z) is computed by the interpolation of the log part's own residue core,
// against the full D, with a size cap (CLAUDE.md §7: a budget decline, never a verdict).
//
// Sources: Trager, Integration of Algebraic Functions, Ch.4 Liouville (printed p.263) and
// Lemma 4.4 (p.269); Ch.5 §1 eq. (2)-(3) (p.273), Thm 5.1 proof (p.274), Thm 5.2 and formula (7)
// (pp.275-276); Ch.5 §5.4 (the pure-monomial residue test).
type HolomorphicRemainderCertificate struct {
	// Remainder is Delta = h - sum dlog(terms), exactly as certified.
	Remainder *AlgebraicFunction
	// Numerator is g = Delta * D in K[x][y].
	Numerator *AlgebraicFunction
	// Denominator is D in K[x], squarefree.
	Denominator *polynomial.PolyOverField
	// ResiduePolynomial is R(Z) of Trager formula (7) against the full D (nil when D is constant,
	// i.e. Delta has no finite poles at all).
	ResiduePolynomial *polynomial.PolyOverField
	// ResidueDegree is k with R(Z) = c Z^k, equal to deg_y(F) * deg(D).
	ResidueDegree int
	// InfinityBounds holds one entry per lower-hull segment of the Newton polygon at infinity.
	InfinityBounds  []HolomorphicInfinityBound
	Description     string
	SourceCitations []string
}

// HolomorphicInfinityBound is the check-(3) data for one Newton-polygon segment at x = infinity.
type HolomorphicInfinityBound struct {
	// SegmentFrom and SegmentTo are the y-exponents j of the polygon segment's endpoints.
	SegmentFrom, SegmentTo int
	// ValuationY is v_t(y) = s - m on the segment (t = 1/x).
	ValuationY *big.Rat
	// Q is the denominator of ValuationY in lowest terms; every place on the segment has e >= Q.
	Q int
	// Beta is the lower bound min_i (v_t(c_i) + i v_t(y)) for v_t(Delta) on the segment.
	Beta *big.Rat
	// Threshold is 1 + 1/Q, the holomorphy threshold Beta must reach.
	Threshold *big.Rat
}

// maxHolomorphicResidueBound caps n*deg(D), the interpolation size of R(Z). CLAUDE.md §7: an
// implementation guardrail, a decline and never a verdict.
const maxHolomorphicResidueBound = 48

// CertifyHolomorphicRemainder attempts the holomorphic-remainder proof for omega = h - sum
// dlog(terms). ok=false is a typed decline (unsupported shape, a failed check, or a budget), never
// a verdict; ok=true PROVES that the integral of h dx is not elementary (see the type comment).
func CertifyHolomorphicRemainder(
	omega *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	fields ...*polynomial.DifferentialField,
) (*HolomorphicRemainderCertificate, bool, error) {
	cert, _ := certifyHolomorphicRemainderWithReason(omega, basis, D, fields...)
	return cert, cert != nil, nil
}

// certifyHolomorphicRemainderWithReason is CertifyHolomorphicRemainder plus the reason for a
// decline (empty on success), so that tests can pin WHICH check refused.
func certifyHolomorphicRemainderWithReason(
	omega *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	fields ...*polynomial.DifferentialField,
) (*HolomorphicRemainderCertificate, string) {
	if omega == nil || omega.Rep == nil || basis == nil || basis.Extension == nil ||
		basis.Extension.MinimalPoly == nil || D == nil {
		return nil, "scope: missing input"
	}
	ext := basis.Extension
	if omega.Extension != ext {
		return nil, "scope: remainder lives in a different extension object than the basis"
	}
	baseVar, extVar := ext.BaseVar, ext.ExtVar
	n := ext.MinimalPoly.Degree()
	if baseVar == "" || extVar == "" || n < 2 {
		return nil, "scope: not an algebraic extension of degree >= 2"
	}
	var callerField *polynomial.DifferentialField
	if len(fields) > 0 {
		callerField = fields[0]
	}

	// Scope: K = Q(parameters) and the plain derivation d/dx. The pipeline's field carries the
	// curve's own generator (y1 with y1^3 = x^3 + 1) as a tower extension; its relation involves
	// only y, never the coefficients c_i(x) of Delta, so it reduces nothing here. Any algebraic
	// constant, or any OTHER tower generator, could enter the coefficients and declines.
	if callerField != nil {
		if callerField.HasAlgebraicConstants() {
			return nil, "scope: the coefficient field carries algebraic constants"
		}
		for _, e := range callerField.Extensions {
			if e == nil || e.Type != polynomial.ExtensionAlgebraic || e.Var != extVar {
				return nil, "scope: the field carries a tower generator other than the curve's y"
			}
		}
	}
	if !holomorphicPlainBaseDerivation(D, baseVar, extVar) {
		return nil, "scope: the derivation is not plain d/dx"
	}
	// Every coefficient below lives in Q(params)(x): no field relation applies to it.
	var field *polynomial.DifferentialField
	allowed := map[string]bool{baseVar: true}
	for name, isConst := range D.ConstantVars {
		if isConst {
			allowed[name] = true
		}
	}

	// F: monic in Y with polynomial coefficients over K[x]; record deg_x a_j for check (3).
	aDeg, okF := holomorphicMinimalPolyDegrees(ext, allowed)
	if !okF {
		return nil, "scope: the minimal polynomial is not monic with polynomial coefficients over K[x]"
	}
	aPolys, okA := holomorphicMinimalPolyCoefficients(ext)
	if !okA {
		return nil, "scope: the minimal polynomial coefficients are not polynomials in x"
	}

	// Delta = sum_i c_i y^i, with the coefficients reduced and in lowest terms.
	coords, okC := holomorphicYCoefficients(omega.Rep, extVar, n)
	if !okC {
		return nil, "scope: the remainder is not a polynomial in y of degree < n"
	}
	for i, c := range coords {
		if c != nil && !c.IsZero() {
			coords[i] = c.Simplify()
		}
	}
	reduced, err := normalizeCoordinatesOverField(coords, baseVar, field)
	if err != nil {
		return nil, "scope: coordinate normalization failed"
	}
	// (4) Delta != 0, exactly (each coordinate is a canonical rational function over Q(params)).
	nonzero := false
	for _, c := range reduced {
		if c == nil || c.IsZero() {
			continue
		}
		switch polynomial.CertifyZeroInField(c, field).Status {
		case polynomial.ZeroInFieldNonZero:
			nonzero = true
		case polynomial.ZeroInFieldZero:
		default:
			return nil, "check 4: zero test of a coefficient undecided"
		}
	}
	if !nonzero {
		return nil, "check 4: Delta = 0"
	}
	// The coefficients must be free of every residue-field generator or other unknown variable.
	for _, c := range reduced {
		if !holomorphicRationalFuncUsesOnly(c, allowed) {
			return nil, "scope: Delta involves a variable that is neither x nor a declared parameter (unreduced residue-field generator)"
		}
	}

	// Delta = g/D with g in K[x][y] and D in K[x] the lcm of the denominators.
	Dpoly, numer, err := prepareHermiteData(reduced, baseVar, field)
	if err != nil || Dpoly == nil || Dpoly.IsZero() {
		return nil, "scope: could not write Delta = g/D over K[x]"
	}
	if Dpoly.Degree() > 0 && Dpoly.Var != baseVar {
		return nil, "scope: the denominator is not a polynomial in x"
	}
	gRep := polynomial.NewPolyOverFieldZero()
	numPolys := make([]*polynomial.PolyOverField, n)
	for i := range numPolys {
		numPolys[i] = polynomial.NewPolyOverFieldZero()
	}
	for i, a := range numer {
		if a == nil || a.IsZero() {
			continue
		}
		if !holomorphicRationalFuncIsPolynomialIn(a, baseVar) || !holomorphicRationalFuncUsesOnly(a, allowed) {
			return nil, "scope: the numerator is not a polynomial in x over K"
		}
		numPolys[i] = polynomial.RationalFuncToPolyOverField(a, baseVar)
		if i == 0 {
			gRep = gRep.Add(polynomial.NewPolyOverFieldConst(a))
		} else {
			gRep = gRep.Add(polynomial.NewPolyOverFieldMonomial(extVar, a, i))
		}
	}
	g := NewAlgebraicFunction(gRep, ext)
	if !holomorphicPolyOverFieldUsesOnly(Dpoly, allowed) {
		return nil, "scope: the denominator involves an unknown variable"
	}
	degD := Dpoly.Degree()

	var resPoly *polynomial.PolyOverField
	resDegree := 0
	if degD > 0 {
		// (1) D squarefree over K: gcd(D, D') is a constant.
		DPrime, derr := Dpoly.Differentiate()
		if derr != nil || DPrime == nil || DPrime.IsZero() {
			return nil, "check 1: derivative of the denominator unavailable"
		}
		gcd, gerr := polynomial.PolyGCD(Dpoly, DPrime)
		if gerr != nil || gcd == nil || gcd.IsZero() {
			return nil, "check 1: gcd(D, D') unavailable"
		}
		if gcd.Degree() > 0 {
			return nil, "check 1: the denominator is not squarefree (Delta may have higher-order poles)"
		}

		// (2) R(Z) = c Z^k, against the FULL squarefree D.
		if n*degD > maxHolomorphicResidueBound {
			return nil, "check 2: budget decline (n*deg D above the interpolation cap)"
		}
		Rz, rerr := residuePolynomialInterpolateCore(g, 1, DPrime, Dpoly, basis, ext, field)
		if rerr != nil || Rz == nil {
			return nil, "check 2: residue polynomial could not be computed"
		}
		k, okMono := holomorphicPureMonomialExponent(Rz, field)
		if !okMono || k != n*degD {
			return nil, "check 2: R(Z) is not a pure monomial, so Delta dx has a nonzero finite residue"
		}
		// Independent exact cross-check of the same fact: R(Z) = c Z^k iff g takes the value 0 at
		// every point of V(D, F), iff g is nilpotent in K[x,y]/(D, F). A disagreement declines.
		if !holomorphicNilpotentModulo(numPolys, aPolys, Dpoly, n) {
			return nil, "check 2: R(Z) is monomial but g is not certified nilpotent modulo (D, F) (inconsistent; declined)"
		}
		resPoly, resDegree = Rz, k
	}

	// (3) holomorphic at infinity.
	numDeg := make([]int, n) // deg_x of the numerator polynomial A_i, -1 when A_i = 0
	for i := 0; i < n; i++ {
		numDeg[i] = -1
		if i >= len(numer) || numer[i] == nil || numer[i].IsZero() {
			continue
		}
		d, okd := holomorphicRationalFuncDegree(numer[i], baseVar)
		if !okd {
			return nil, "check 3: degree of a numerator coefficient unavailable"
		}
		numDeg[i] = d
	}
	bounds, reason := holomorphicInfinityBounds(aDeg, numDeg, degD, n)
	if reason != "" {
		return nil, reason
	}

	cert := &HolomorphicRemainderCertificate{
		Remainder:         omega,
		Numerator:         g,
		Denominator:       Dpoly,
		ResiduePolynomial: resPoly,
		ResidueDegree:     resDegree,
		InfinityBounds:    bounds,
		SourceCitations: []string{
			"Trager, Integration of Algebraic Functions, Ch.4 Liouville (printed p.263), Lemma 4.4 (p.269)",
			"Trager Ch.5 §1 eq. (2)-(3): zero-residue dlog combinations vanish (printed p.273)",
			"Trager Ch.5 Thm 5.1 proof, eq. (5)-(6) (printed p.274), Thm 5.2 and formula (7) (pp.275-276)",
			"Trager Ch.5 §5.4: pure-monomial residue polynomial test",
		},
	}
	cert.Description = describeHolomorphicRemainder(cert)
	return cert, ""
}

func describeHolomorphicRemainder(c *HolomorphicRemainderCertificate) string {
	var b strings.Builder
	b.WriteString("h - sum dlog(candidate terms) = Delta with Delta dx holomorphic at every place and Delta != 0 ")
	b.WriteString("(Trager Liouville p.263 + Lemma 4.4 p.269 + p.273: dV = Delta dx forces V constant); ")
	fmt.Fprintf(&b, "Delta = (%s)/(%s)", holomorphicShort(c.Numerator.Rep.String()), holomorphicShort(c.Denominator.String()))
	if c.ResiduePolynomial != nil {
		fmt.Fprintf(&b, "; finite residues: formula (7) R(Z) = c*Z^%d against the squarefree denominator", c.ResidueDegree)
	} else {
		b.WriteString("; no finite poles")
	}
	for _, ib := range c.InfinityBounds {
		fmt.Fprintf(&b, "; infinity segment y^%d..y^%d: v_t(y)=%s, beta=%s >= %s",
			ib.SegmentFrom, ib.SegmentTo, ratDisplay(ib.ValuationY), ratDisplay(ib.Beta), ratDisplay(ib.Threshold))
	}
	return b.String()
}

func holomorphicShort(s string) string {
	s = strings.TrimSpace(s)
	if len(s) > 160 {
		return s[:160] + "..."
	}
	return s
}

// holomorphicPlainBaseDerivation reports whether D is exactly d/dx on the base variable: D(x) = 1
// and no variable other than the curve's own generator (whose derivative is determined by D(x) = 1
// and the minimal polynomial) has a nonzero derivative; parameters are constants.
func holomorphicPlainBaseDerivation(D *polynomial.DiffOperator, baseVar, extVar string) bool {
	if D == nil || D.VarDeriv == nil {
		return false
	}
	one, ok := D.VarDeriv[baseVar]
	if !ok || one == nil || !one.Simplify().IsOne() {
		return false
	}
	for name, rf := range D.VarDeriv {
		if name == baseVar || name == extVar {
			continue
		}
		if rf != nil && !rf.IsZero() {
			return false
		}
	}
	return true
}

// holomorphicYCoefficients returns the coefficients c_0..c_{n-1} of a representation in powers of
// the extension variable.
func holomorphicYCoefficients(rep *polynomial.PolyOverField, extVar string, n int) ([]*polynomial.RationalFunc, bool) {
	out := make([]*polynomial.RationalFunc, n)
	for i := range out {
		out[i] = polynomial.NewRationalZero()
	}
	if rep == nil {
		return out, true
	}
	if rep.Head != nil && rep.Var != extVar {
		return nil, false
	}
	if rep.Const != nil {
		out[0] = rep.Const
	}
	for t := rep.Head; t != nil; t = t.Next {
		if t.Exp < 0 || t.Exp >= n {
			return nil, false
		}
		out[t.Exp] = t.Coeff
	}
	return out, true
}

// holomorphicMinimalPolyDegrees checks that F is monic in Y with coefficients in K[x] over the
// allowed variables and returns deg_x a_j (-1 for a_j = 0, 0 for a_n = 1).
func holomorphicMinimalPolyDegrees(ext *AlgebraicExtension, allowed map[string]bool) ([]int, bool) {
	F := ext.MinimalPoly
	n := F.Degree()
	if F.Var != ext.ExtVar || n < 2 {
		return nil, false
	}
	coeffs := make([]*polynomial.RationalFunc, n+1)
	if F.Const != nil && !F.Const.IsZero() {
		coeffs[0] = F.Const
	}
	for t := F.Head; t != nil; t = t.Next {
		if t.Exp < 0 || t.Exp > n {
			return nil, false
		}
		if t.Coeff != nil && !t.Coeff.IsZero() {
			coeffs[t.Exp] = t.Coeff
		}
	}
	if coeffs[n] == nil || !coeffs[n].Simplify().IsOne() || coeffs[0] == nil {
		return nil, false
	}
	deg := make([]int, n+1)
	for j := 0; j <= n; j++ {
		deg[j] = -1
		if coeffs[j] == nil {
			continue
		}
		if !holomorphicRationalFuncUsesOnly(coeffs[j], allowed) {
			return nil, false
		}
		// Polynomial in x: a denominator free of the base variable is a K-constant.
		if coeffs[j].Den != nil && polyMVContainsVar(coeffs[j].Den, ext.BaseVar) {
			return nil, false
		}
		d, ok := holomorphicPolyMVDegree(coeffs[j].Num, ext.BaseVar)
		if !ok {
			return nil, false
		}
		deg[j] = d
	}
	return deg, true
}

// holomorphicMinimalPolyCoefficients returns a_0..a_{n-1} of F = y^n + sum a_j y^j as polynomials in
// the base variable over K. The caller has already checked F is monic with polynomial coefficients.
func holomorphicMinimalPolyCoefficients(ext *AlgebraicExtension) ([]*polynomial.PolyOverField, bool) {
	F := ext.MinimalPoly
	n := F.Degree()
	out := make([]*polynomial.PolyOverField, n)
	for j := range out {
		out[j] = polynomial.NewPolyOverFieldZero()
	}
	if F.Const != nil && !F.Const.IsZero() {
		out[0] = polynomial.RationalFuncToPolyOverField(F.Const, ext.BaseVar)
	}
	for t := F.Head; t != nil; t = t.Next {
		if t.Exp == n {
			continue
		}
		if t.Exp < 0 || t.Exp >= n {
			return nil, false
		}
		if t.Coeff != nil && !t.Coeff.IsZero() {
			out[t.Exp] = polynomial.RationalFuncToPolyOverField(t.Coeff, ext.BaseVar)
		}
	}
	return out, true
}

// holomorphicNilpotentModulo decides, in exact arithmetic over K, whether g = sum_i gPolys[i](x) y^i
// is NILPOTENT in the finite K-algebra S = K[x,y]/(D, F), F = y^n + sum_{j<n} aPolys[j](x) y^j.
// S has dimension n*deg(D), so a nilpotent g satisfies g^(n deg D) = 0, and conversely g^N = 0
// makes g vanish at every point of V(D, F) over the algebraic closure (Nullstellensatz). It is an
// independent check of "R(Z) is a pure monomial" (Trager formula (7)): the roots of R are the
// values g(x0, y0)/D'(x0) over exactly those points. true only when g^N reduces to a CERTIFIED
// zero; any arithmetic failure or undecided coefficient reports false.
func holomorphicNilpotentModulo(gPolys, aPolys []*polynomial.PolyOverField, Dpoly *polynomial.PolyOverField, n int) bool {
	if n < 2 || len(gPolys) != n || len(aPolys) != n || Dpoly == nil || Dpoly.Degree() < 1 {
		return false
	}
	zero := polynomial.NewPolyOverFieldZero()
	modD := func(p *polynomial.PolyOverField) (*polynomial.PolyOverField, bool) {
		if p == nil || p.IsZero() {
			return zero, true
		}
		_, r, err := polynomial.PolyDivide(p, Dpoly)
		if err != nil || r == nil {
			return nil, false
		}
		return r, true
	}
	mul := func(u, v []*polynomial.PolyOverField) ([]*polynomial.PolyOverField, bool) {
		w := make([]*polynomial.PolyOverField, 2*n-1)
		for k := range w {
			w[k] = zero
		}
		for i := 0; i < n; i++ {
			if u[i] == nil || u[i].IsZero() {
				continue
			}
			for j := 0; j < n; j++ {
				if v[j] == nil || v[j].IsZero() {
					continue
				}
				w[i+j] = w[i+j].Add(u[i].Mul(v[j]))
			}
		}
		for k := range w {
			r, ok := modD(w[k])
			if !ok {
				return nil, false
			}
			w[k] = r
		}
		// y^k = -sum_j a_j y^(k-n+j) for k >= n, from the top down.
		for k := 2*n - 2; k >= n; k-- {
			if w[k].IsZero() {
				continue
			}
			for j := 0; j < n; j++ {
				if aPolys[j] == nil || aPolys[j].IsZero() {
					continue
				}
				r, ok := modD(w[k].Mul(aPolys[j]))
				if !ok {
					return nil, false
				}
				w[k-n+j] = w[k-n+j].Add(r.Neg())
			}
			w[k] = zero
		}
		out := make([]*polynomial.PolyOverField, n)
		for k := 0; k < n; k++ {
			r, ok := modD(w[k])
			if !ok {
				return nil, false
			}
			out[k] = r
		}
		return out, true
	}

	cur := make([]*polynomial.PolyOverField, n)
	for i := range cur {
		r, ok := modD(gPolys[i])
		if !ok {
			return false
		}
		cur[i] = r
	}
	N := n * Dpoly.Degree()
	for e := 1; e < N; e *= 2 {
		next, ok := mul(cur, cur)
		if !ok {
			return false
		}
		cur = next
	}
	for _, c := range cur {
		if c == nil || c.IsZero() {
			continue
		}
		if c.Const != nil && polynomial.CertifyZeroInField(c.Const, nil).Status != polynomial.ZeroInFieldZero {
			return false
		}
		for t := c.Head; t != nil; t = t.Next {
			if polynomial.CertifyZeroInField(t.Coeff, nil).Status != polynomial.ZeroInFieldZero {
				return false
			}
		}
	}
	return true
}

// holomorphicPolyMVDegree is the degree of p in the variable v over the other variables.
func holomorphicPolyMVDegree(p *polynomial.PolyMV, v string) (int, bool) {
	if p == nil || p.IsZero() {
		return -1, true
	}
	q, err := polynomial.PolyMVToPolyOverFieldByVar(p, v)
	if err != nil || q == nil {
		return 0, false
	}
	return q.Degree(), true
}

// holomorphicRationalFuncDegree is deg_x of a rational function that is a polynomial in x over K.
func holomorphicRationalFuncDegree(r *polynomial.RationalFunc, baseVar string) (int, bool) {
	if r == nil || r.IsZero() {
		return -1, true
	}
	if !holomorphicRationalFuncIsPolynomialIn(r, baseVar) {
		return 0, false
	}
	return holomorphicPolyMVDegree(r.Num, baseVar)
}

// holomorphicRationalFuncIsPolynomialIn reports whether r has a denominator free of v.
func holomorphicRationalFuncIsPolynomialIn(r *polynomial.RationalFunc, v string) bool {
	if r == nil {
		return true
	}
	return r.Den == nil || !polyMVContainsVar(r.Den, v)
}

// holomorphicRationalFuncUsesOnly reports whether every variable of r is in allowed.
func holomorphicRationalFuncUsesOnly(r *polynomial.RationalFunc, allowed map[string]bool) bool {
	if r == nil {
		return true
	}
	for _, p := range []*polynomial.PolyMV{r.Num, r.Den} {
		for _, v := range collectPolyMVVars(p) {
			if !allowed[v] {
				return false
			}
		}
	}
	return true
}

func holomorphicPolyOverFieldUsesOnly(p *polynomial.PolyOverField, allowed map[string]bool) bool {
	if p == nil {
		return true
	}
	if p.Const != nil && !holomorphicRationalFuncUsesOnly(p.Const, allowed) {
		return false
	}
	for t := p.Head; t != nil; t = t.Next {
		if !holomorphicRationalFuncUsesOnly(t.Coeff, allowed) {
			return false
		}
	}
	return true
}

// holomorphicPureMonomialExponent reports whether R(Z) = c Z^k with c != 0 and returns k. Every
// other coefficient must be CERTIFIED zero and the top one CERTIFIED nonzero; an undecided
// coefficient declines.
func holomorphicPureMonomialExponent(Rz *polynomial.PolyOverField, field *polynomial.DifferentialField) (int, bool) {
	if Rz == nil || Rz.IsZero() {
		return 0, false
	}
	type termInfo struct {
		exp   int
		coeff *polynomial.RationalFunc
	}
	var terms []termInfo
	if Rz.Const != nil && !Rz.Const.IsZero() {
		terms = append(terms, termInfo{0, Rz.Const})
	}
	for t := Rz.Head; t != nil; t = t.Next {
		if t.Coeff != nil && !t.Coeff.IsZero() {
			terms = append(terms, termInfo{t.Exp, t.Coeff})
		}
	}
	if len(terms) == 0 {
		return 0, false
	}
	sort.Slice(terms, func(i, j int) bool { return terms[i].exp > terms[j].exp })
	top := terms[0]
	if polynomial.CertifyZeroInField(top.coeff, field).Status != polynomial.ZeroInFieldNonZero {
		return 0, false
	}
	for _, tm := range terms[1:] {
		if polynomial.CertifyZeroInField(tm.coeff, field).Status != polynomial.ZeroInFieldZero {
			return 0, false
		}
	}
	return top.exp, true
}

// holomorphicNewtonData returns the scaling exponent m = max_{j<n} ceil(deg a_j / (n-j)), which
// makes Y = y t^m integral at t = 0 (t = 1/x), and v_j = v_t(G_j) = m(n-j) - deg a_j for
// G = t^{mn} F(1/t, Y/t^m), with -1 marking G_j = 0. Only degrees enter: over K = Q(params) the
// t-adic valuation of a coefficient is minus its degree in x, and K carries the trivial valuation.
// It returns vals == nil when a valuation would be negative (which the choice of m rules out).
func holomorphicNewtonData(aDeg []int, n int) (int, []int) {
	m := 0
	for j := 0; j < n; j++ {
		if aDeg[j] < 0 {
			continue
		}
		if q := (aDeg[j] + (n - j) - 1) / (n - j); q > m {
			m = q
		}
	}
	vals := make([]int, n+1)
	for j := 0; j <= n; j++ {
		vals[j] = -1
		if aDeg[j] < 0 {
			continue
		}
		v := m*(n-j) - aDeg[j]
		if v < 0 {
			return m, nil
		}
		vals[j] = v
	}
	return m, vals
}

// holomorphicInfinityBounds runs check (3). aDeg[j] = deg_x a_j (-1 for 0) for F = sum a_j y^j
// with a_n = 1; numDeg[i] = deg_x A_i (-1 for 0) for Delta = sum (A_i/D) y^i and degD = deg D.
func holomorphicInfinityBounds(aDeg, numDeg []int, degD, n int) ([]HolomorphicInfinityBound, string) {
	if len(aDeg) != n+1 || len(numDeg) != n {
		return nil, "check 3: malformed Newton polygon data"
	}
	m, vals := holomorphicNewtonData(aDeg, n)
	if vals == nil {
		return nil, "check 3: malformed Newton polygon data"
	}
	// Newton polygon points (j, v_t G_j), and (n, 0).
	type npPoint struct{ j, v int }
	var pts []npPoint
	for j := 0; j <= n; j++ {
		if vals[j] < 0 {
			continue
		}
		pts = append(pts, npPoint{j, vals[j]})
	}
	if len(pts) < 2 || pts[0].j != 0 || pts[len(pts)-1].j != n || pts[len(pts)-1].v != 0 {
		return nil, "check 3: malformed Newton polygon data"
	}
	// Lower convex hull (Andrew's monotone chain); pts is sorted by j.
	hull := make([]npPoint, 0, len(pts))
	for _, p := range pts {
		for len(hull) >= 2 {
			o, b := hull[len(hull)-2], hull[len(hull)-1]
			cross := (b.j-o.j)*(p.v-o.v) - (b.v-o.v)*(p.j-o.j)
			if cross > 0 {
				break
			}
			hull = hull[:len(hull)-1]
		}
		hull = append(hull, p)
	}
	one := big.NewRat(1, 1)
	var out []HolomorphicInfinityBound
	for s := 0; s+1 < len(hull); s++ {
		start, end := hull[s], hull[s+1]
		dj := end.j - start.j
		dv := start.v - end.v
		if dj <= 0 || dv < 0 {
			return nil, "check 3: malformed Newton polygon data"
		}
		// v_t(y) = s - m with s = dv/dj on this segment.
		vy := new(big.Rat).SetFrac64(int64(dv-m*dj), int64(dj))
		q := int(vy.Denom().Int64())
		if q < 1 {
			return nil, "check 3: malformed Newton polygon data"
		}
		var beta *big.Rat
		for i := 0; i < n; i++ {
			if numDeg[i] < 0 {
				continue
			}
			vc := big.NewRat(int64(degD-numDeg[i]), 1)
			term := new(big.Rat).Add(vc, new(big.Rat).Mul(big.NewRat(int64(i), 1), vy))
			if beta == nil || term.Cmp(beta) < 0 {
				beta = term
			}
		}
		if beta == nil {
			return nil, "check 3: malformed Newton polygon data"
		}
		threshold := new(big.Rat).Add(one, big.NewRat(1, int64(q)))
		if beta.Cmp(threshold) < 0 {
			return nil, fmt.Sprintf("check 3: the lower bound beta = %s for v_t(Delta) is below the holomorphy threshold %s on the infinity segment y^%d..y^%d (v_t(y) = %s): Delta dx may have a pole at infinity",
				ratDisplay(beta), ratDisplay(threshold), start.j, end.j, ratDisplay(vy))
		}
		out = append(out, HolomorphicInfinityBound{
			SegmentFrom: start.j, SegmentTo: end.j, ValuationY: vy, Q: q, Beta: beta, Threshold: threshold,
		})
	}
	if len(out) == 0 {
		return nil, "check 3: malformed Newton polygon data"
	}
	return out, ""
}
