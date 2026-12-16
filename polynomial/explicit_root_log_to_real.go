package polynomial

// Real, interval-continuous explicit-root display of a rational log part (Ferratica-t9nj8).
//
// THE DEFECT. tryFormatLogPartWithExactRoots used to print Σ_{α: R(α)=0} α·log(S(α,x)) by
// substituting each Cardano/Ferrari root expression into the UNNORMALIZED argument
// S(α,x) = c1(α)·x + c0(α). For a non-real α the complex scale c1(α) rotates the line x ↦ S(α,x)
// so that it crosses the principal cut of log (the negative real axis, Corless-Jeffrey 1996, p.28)
// at a real x that is NOT a pole of the integrand. The printed formula then jumps by 2πi·α there,
// and its real part by -2π·Im(α): ∫_0^2 (x+2)/(x^3-x^2+1) dx came out -9.2652 instead of 4.4957
// (docs/reviews/2026-10-10-bronstein-trager/review.md §R1). Pointwise derivative checks cannot see
// this; only the value on an interval can.
//
// THE REPAIR is Bronstein's LogToReal (Symbolic Integration I, 2nd ed., §2.8, printed p.69,
// Bronstein/PDFs/2 Integration of Rational Functions.pdf PDF page 35), with LogToAtan (printed
// p.63, PDF page 29), applied to explicit roots:
//
//  1. Normalize the argument. S(z,x) is reduced modulo R(z) and divided by its leading coefficient
//     lc_x(S)(z), inverted exactly in Q[z]/(R) (R is squarefree, so lc is a unit whenever it is
//     coprime to R; otherwise we decline). For a linear argument this gives S̃ = x - β(z) with
//     β ∈ Q[z], deg β < deg R. Dividing a log argument by the CONSTANT lc(α) changes the
//     antiderivative by the constant Σ α·log(lc(α)) only (this is the base case Q(x): lc depends on
//     z alone, so its derivative is 0; in a differential tower that would not hold, which is why
//     this file only handles arguments whose main variable is the integration variable itself).
//     The identity S(z,x) ≡ lc(z)·S̃(z,x) (mod R) is re-checked exactly before anything is printed.
//  2. Split the roots into real roots and conjugate pairs (see "ROOT CHOICE" below).
//  3. A real root α contributes α·log(x - β(α)): β(α) is real, so this is a real logarithm up to
//     the locally constant iπα on x < β, and β is a real pole of the integrand.
//  4. A conjugate pair α = a + ib, ᾱ (b > 0, as in Bronstein's sum) with β(α) = c + id contributes,
//     by LogToReal with A = x - c, B = -d,
//
//     a·log(A² + B²) + b·LogToAtan(A, B) = a·log((x - c)² + d²) - 2b·arctan((x - c)/d),
//
//     because B is a nonzero constant, hence B | A and LogToAtan returns 2·arctan(A/B) (p.63).
//     d ≠ 0 always: if β(α) were real, α = Res_{x=β}(f) would be real, the integrand having real
//     coefficients. So the arctangent argument is a polynomial and the term is continuous on R.
//     c and d are Re and Im of β(a + ib), expanded exactly as polynomials in a and b.
//  5. A NONLINEAR normalized argument (several poles sharing one residue) is printed as
//     α·log(S̃(α,x)) only when every root is real (then S̃ has real coefficients and log S̃ jumps
//     only at its real zeros, which are poles). With a non-real root the general LogToAtan
//     recursion over the coefficient field Q(a,b) would be needed; we decline instead and the
//     caller keeps the implicit Σ (RootSum) form, which never introduces a jump.
//
// ROOT CHOICE. The root expressions are those of BuildExactRootExpressions (Cardano, Ferrari,
// binomial), read with the repository's convention: sqrt and every other fractional power are
// principal (Corless-Jeffrey p.28), EXCEPT cbrt of a negative real constant, which is the REAL cube
// root (realizeConstantCubeRoots, preexact_acceptance.go). Cardano's u + v is a root of its cubic
// only under that reading when Δ > 0, so it is not optional. Which expressions are complex
// conjugates of one another is decided by evaluating every root at 256 bits under exactly that
// convention: each root must satisfy R to working precision, and conj(r_j) must lie within 1e-6
// times the minimum root separation of exactly one root r_k (a numerically separated, not
// interval-certified, identification; anything ambiguous falls back to step 1's complex form
// α·log(x - β(α)), which is continuous on R as well). The real and imaginary parts a, b of a
// non-real root are printed in real radicals when BuildExactRootExpressions supplies them
// (RealPart/ImagPart: Cardano with Δ > 0 and the binomial cubic). Where it supplies none (Ferrari
// quartics, biquadratic and higher binomial roots) there is no real-radical split to print, and
// the pair keeps the monic complex form of step 1, which is continuous on R as well (see the
// comment at that branch for why a split through the complex expressions themselves is not used).

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"sort"
	"strings"

	"ferratica/parser"
)

// erpPoly is a dense univariate polynomial over Q: p[i] is the coefficient of z^i.
type erpPoly []*big.Rat

func erpTrim(p erpPoly) erpPoly {
	for len(p) > 0 && (p[len(p)-1] == nil || p[len(p)-1].Sign() == 0) {
		p = p[:len(p)-1]
	}
	return p
}

func erpDeg(p erpPoly) int { return len(erpTrim(p)) - 1 }

func erpCoeff(p erpPoly, i int) *big.Rat {
	if i < 0 || i >= len(p) || p[i] == nil {
		return new(big.Rat)
	}
	return p[i]
}

func erpAdd(a, b erpPoly) erpPoly {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make(erpPoly, n)
	for i := range out {
		out[i] = new(big.Rat).Add(erpCoeff(a, i), erpCoeff(b, i))
	}
	return erpTrim(out)
}

func erpNeg(a erpPoly) erpPoly {
	out := make(erpPoly, len(a))
	for i := range a {
		out[i] = new(big.Rat).Neg(erpCoeff(a, i))
	}
	return erpTrim(out)
}

func erpSub(a, b erpPoly) erpPoly { return erpAdd(a, erpNeg(b)) }

func erpMul(a, b erpPoly) erpPoly {
	a, b = erpTrim(a), erpTrim(b)
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	out := make(erpPoly, len(a)+len(b)-1)
	for i := range out {
		out[i] = new(big.Rat)
	}
	for i, ai := range a {
		for j, bj := range b {
			out[i+j].Add(out[i+j], new(big.Rat).Mul(ai, bj))
		}
	}
	return erpTrim(out)
}

// erpDivMod returns q, r with a = q·m + r and deg r < deg m (m nonzero).
func erpDivMod(a, m erpPoly) (erpPoly, erpPoly) {
	a, m = erpTrim(a), erpTrim(m)
	dm := len(m) - 1
	r := make(erpPoly, len(a))
	for i := range a {
		r[i] = new(big.Rat).Set(a[i])
	}
	if len(r)-1 < dm {
		return nil, r
	}
	q := make(erpPoly, len(r)-dm)
	for i := range q {
		q[i] = new(big.Rat)
	}
	lcInv := new(big.Rat).Inv(m[dm])
	for d := len(r) - 1; d >= dm; d-- {
		if r[d].Sign() == 0 {
			continue
		}
		f := new(big.Rat).Mul(r[d], lcInv)
		q[d-dm] = f
		for j := 0; j <= dm; j++ {
			r[d-dm+j].Sub(r[d-dm+j], new(big.Rat).Mul(f, m[j]))
		}
	}
	return erpTrim(q), erpTrim(r)
}

func erpMod(a, m erpPoly) erpPoly {
	_, r := erpDivMod(a, m)
	return r
}

// erpInvMod returns a^{-1} mod m; ok=false when gcd(a, m) != 1.
func erpInvMod(a, m erpPoly) (erpPoly, bool) {
	r0, r1 := erpTrim(m), erpMod(a, m)
	s0, s1 := erpPoly(nil), erpPoly{big.NewRat(1, 1)}
	for len(erpTrim(r1)) > 0 {
		q, r := erpDivMod(r0, r1)
		r0, r1 = r1, r
		s0, s1 = s1, erpSub(s0, erpMul(q, s1))
	}
	if erpDeg(r0) != 0 {
		return nil, false
	}
	inv := new(big.Rat).Inv(r0[0])
	out := make(erpPoly, len(s0))
	for i := range s0 {
		out[i] = new(big.Rat).Mul(erpCoeff(s0, i), inv)
	}
	return erpMod(out, m), true
}

func erpDerivative(p erpPoly) erpPoly {
	if len(p) <= 1 {
		return nil
	}
	out := make(erpPoly, len(p)-1)
	for i := 1; i < len(p); i++ {
		out[i-1] = new(big.Rat).Mul(erpCoeff(p, i), big.NewRat(int64(i), 1))
	}
	return erpTrim(out)
}

// erpCoprime reports gcd(a, b) = 1.
func erpCoprime(a, b erpPoly) bool {
	a, b = erpTrim(a), erpTrim(b)
	for len(b) > 0 {
		_, r := erpDivMod(a, b)
		a, b = b, r
	}
	return erpDeg(a) == 0
}

func erpEvalComplex(p erpPoly, z complex128) (val complex128, scale float64) {
	zAbs := cmplx.Abs(z)
	for i := len(p) - 1; i >= 0; i-- {
		f, _ := erpCoeff(p, i).Float64()
		val = val*z + complex(f, 0)
		scale = scale*zAbs + math.Abs(f)
	}
	return val, scale
}

// erpFromRationalFuncInZ reads a coefficient of the log argument as an element of Q[z]/(R): it must
// be a ratio of polynomials in zVar alone with rational coefficients, and its denominator must be a
// unit modulo R.
func erpFromRationalFuncInZ(rf *RationalFunc, zVar string, R erpPoly) (erpPoly, bool) {
	if rf == nil {
		return nil, true
	}
	if rf.Num == nil || rf.Den == nil {
		return nil, false
	}
	if (rf.Num.Var != "" && rf.Num.Var != zVar) || (rf.Den.Var != "" && rf.Den.Var != zVar) {
		return nil, false
	}
	num, ok := polyMVUnivariateRatCoeffs(rf.Num)
	if !ok {
		return nil, false
	}
	den, ok := polyMVUnivariateRatCoeffs(rf.Den)
	if !ok || erpDeg(den) < 0 {
		return nil, false
	}
	denInv, ok := erpInvMod(den, R)
	if !ok {
		return nil, false
	}
	return erpMod(erpMul(num, denInv), R), true
}

// explicitRootArgIsBaseRational reports whether the log argument is a polynomial in the integration
// variable whose coefficients are rational functions of zVar alone with rational coefficients: the
// base case Q(x) this file handles. Anything else (a tower monomial or algebraic generator as main
// variable, parameters, lower tower variables in the coefficients) is left to the caller.
func explicitRootArgIsBaseRational(argPoly *PolyOverField, zVar, variable string) bool {
	argPoly = normalizePolyOverFieldInput(argPoly)
	if argPoly == nil || argPoly.Var != variable || zVar == "" || zVar == variable {
		return false
	}
	ok := func(rf *RationalFunc) bool {
		if rf == nil {
			return true
		}
		for _, p := range []*PolyMV{rf.Num, rf.Den} {
			if p == nil || (p.Var != "" && p.Var != zVar) {
				return false
			}
			if _, isUni := polyMVUnivariateRatCoeffs(p); !isUni {
				return false
			}
		}
		return true
	}
	if !ok(argPoly.Const) {
		return false
	}
	for t := argPoly.Head; t != nil; t = t.Next {
		if !ok(t.Coeff) {
			return false
		}
	}
	return true
}

// erpFormatAtRoot prints p(root) through the shared symbolic-root substitution helper.
func erpFormatAtRoot(p erpPoly, zVar, rootExpr string) (string, bool) {
	p = erpTrim(p)
	if len(p) == 0 {
		return "0", true
	}
	coef := make([]*big.Rat, len(p))
	for i := range p {
		coef[i] = new(big.Rat).Set(erpCoeff(p, i))
	}
	return evaluatePolyOverFieldAtSymbolicRoot(ratCoeffsToPolyOverField(coef, zVar), zVar, "("+rootExpr+")")
}

// erBiv is a bivariate polynomial over Q in the real and imaginary parts (a, b) of a root.
type erBiv map[[2]int]*big.Rat

func (p erBiv) add(i, j int, c *big.Rat) {
	if c.Sign() == 0 {
		return
	}
	k := [2]int{i, j}
	if old, ok := p[k]; ok {
		old.Add(old, c)
		if old.Sign() == 0 {
			delete(p, k)
		}
		return
	}
	p[k] = new(big.Rat).Set(c)
}

// erReImOfPolyAt returns Re β(a+ib) and Im β(a+ib) as polynomials in a, b.
func erReImOfPolyAt(beta erpPoly) (erBiv, erBiv) {
	re, im := erBiv{}, erBiv{}
	// (a+ib)^j = pr + i·pi, starting from 1.
	pr, pi := erBiv{{0, 0}: big.NewRat(1, 1)}, erBiv{}
	for j := 0; j < len(beta); j++ {
		k := erpCoeff(beta, j)
		if k.Sign() != 0 {
			for m, c := range pr {
				re.add(m[0], m[1], new(big.Rat).Mul(k, c))
			}
			for m, c := range pi {
				im.add(m[0], m[1], new(big.Rat).Mul(k, c))
			}
		}
		// multiply by a + ib: (pr + i pi)(a + ib) = (a pr - b pi) + i (a pi + b pr)
		nr, ni := erBiv{}, erBiv{}
		for m, c := range pr {
			nr.add(m[0]+1, m[1], c)
			ni.add(m[0], m[1]+1, c)
		}
		for m, c := range pi {
			nr.add(m[0], m[1]+1, new(big.Rat).Neg(c))
			ni.add(m[0]+1, m[1], c)
		}
		pr, pi = nr, ni
	}
	return re, im
}

func erFormatBiv(p erBiv, aExpr, bExpr string) string {
	if len(p) == 0 {
		return "0"
	}
	keys := make([][2]int, 0, len(p))
	for k := range p {
		keys = append(keys, k)
	}
	sort.Slice(keys, func(x, y int) bool {
		dx, dy := keys[x][0]+keys[x][1], keys[y][0]+keys[y][1]
		if dx != dy {
			return dx > dy
		}
		return keys[x][0] > keys[y][0]
	})
	parts := make([]string, 0, len(keys))
	for _, k := range keys {
		factors := []string{"(" + ratExpr(p[k]) + ")"}
		for _, f := range []struct {
			expr string
			e    int
		}{{aExpr, k[0]}, {bExpr, k[1]}} {
			switch {
			case f.e == 1:
				factors = append(factors, "("+f.expr+")")
			case f.e > 1:
				factors = append(factors, fmt.Sprintf("(%s)^%d", f.expr, f.e))
			}
		}
		parts = append(parts, strings.Join(factors, "*"))
	}
	return strings.Join(parts, " + ")
}

// erTidy re-parses and re-prints an assembled sub-expression through the shared formatter.
func erTidy(s string) (string, bool) {
	e, errs := parser.Parse(s)
	if len(errs) > 0 || e == nil {
		return "", false
	}
	out := strings.TrimSpace(formatExpr(e))
	return out, out != ""
}

// erFinish joins the rendered terms and passes them through FinalizeOutput, the display
// normalization every public answer receives ("x^1", "+ (-c)*u", redundant parentheses), so that
// this rendering is already a fixed point of it. IntegrateExpr compares the exact-core rendering
// with the public string pipeline's and labels ANY difference a heuristic contribution
// (TestIntegrateExpr_RationalBaseCaseAvoidsDuplicateVerification); the pass rewrites the display
// only and is applied to the final answer regardless.
func erFinish(terms []string, variable string) (string, bool) {
	joined := joinSignedTerms(filterEmptyStrings(terms))
	if joined == "" {
		return "", false
	}
	out := strings.TrimSpace(FinalizeOutput(joined, OutputFinalizeOptions{Variable: variable, PreserveAdditiveConstants: true}))
	return out, out != ""
}

// erEvalConstantExpr evaluates a constant root expression at 256 bits under the repository's root
// convention (principal powers, real cube roots of negative real constants).
func erEvalConstantExpr(expr string) (complex128, bool) {
	e, errs := parser.Parse(expr)
	if len(errs) > 0 || e == nil {
		return 0, false
	}
	e = rsCubeRootsAsPowers(realizeConstantCubeRoots(e))
	env, ok := newRsBigEnv(nil)
	if !ok {
		return 0, false
	}
	d, ok := env.evalTop(e)
	if !ok {
		return 0, false
	}
	v, ok := d.v.c128()
	if !ok || cmplx.IsNaN(v) || cmplx.IsInf(v) {
		return 0, false
	}
	return v, true
}

// erConjugatePartners returns partner[j] = the index of the root that is the complex conjugate of
// root j (partner[j] == j for a real root). ok=false when the numerical identification is not
// clear-cut, or a root expression does not evaluate to a root of R.
func erConjugatePartners(R erpPoly, vals []complex128) ([]int, bool) {
	n := len(vals)
	if n == 0 {
		return nil, false
	}
	sep := math.Inf(1)
	for j := 0; j < n; j++ {
		for k := j + 1; k < n; k++ {
			if d := cmplx.Abs(vals[j] - vals[k]); d < sep {
				sep = d
			}
		}
	}
	if n > 1 && !(sep > 0) {
		return nil, false
	}
	if n == 1 {
		sep = 1 + cmplx.Abs(vals[0])
	}
	for _, v := range vals {
		res, scale := erpEvalComplex(R, v)
		if !(cmplx.Abs(res) <= 1e-12*scale) {
			return nil, false
		}
	}
	tol := 1e-6 * sep
	partner := make([]int, n)
	for j, v := range vals {
		target := cmplx.Conj(v)
		best, bestD := -1, math.Inf(1)
		for k, w := range vals {
			if d := cmplx.Abs(target - w); d < bestD {
				best, bestD = k, d
			}
		}
		if best < 0 || !(bestD <= tol) {
			return nil, false
		}
		partner[j] = best
	}
	for j := range partner {
		if partner[partner[j]] != j {
			return nil, false
		}
	}
	return partner, true
}

// formatExplicitRootLogPartReal renders Σ_{α: R(α)=0} α·log(S(α,x)) for a squarefree R over Q with
// explicit roots, as described in the file header. ok=false means "not handled here": the caller
// must then keep the implicit Σ form, never fall back to substituting roots into the unnormalized
// argument.
func formatExplicitRootLogPartReal(rPoly, argPoly *PolyOverField, zVar, variable string, roots []ExactRootExpression) (string, bool) {
	argPoly = normalizePolyOverFieldInput(argPoly)
	if argPoly == nil || argPoly.Var != variable || zVar == "" || zVar == variable {
		return "", false
	}
	rc, deg, ok, _ := monicConstantCoefficients(rPoly)
	if !ok || deg < 1 || deg != len(roots) {
		return "", false
	}
	R := make(erpPoly, deg+1)
	for i := range R {
		R[i] = coeffOrZero(rc, i)
	}
	if !erpCoprime(R, erpDerivative(R)) {
		return "", false
	}

	// S(z, x) = Σ_i s_i(z) x^i with s_i ∈ Q[z]/(R).
	s := map[int]erpPoly{}
	if argPoly.Const != nil {
		c, ok := erpFromRationalFuncInZ(argPoly.Const, zVar, R)
		if !ok {
			return "", false
		}
		s[0] = c
	}
	for t := argPoly.Head; t != nil; t = t.Next {
		c, ok := erpFromRationalFuncInZ(t.Coeff, zVar, R)
		if !ok || t.Exp < 0 {
			return "", false
		}
		s[t.Exp] = erpAdd(s[t.Exp], c)
	}
	m := -1
	for e, c := range s {
		if erpDeg(c) >= 0 && e > m {
			m = e
		}
	}
	if m < 1 {
		return "", false
	}
	lcInv, ok := erpInvMod(s[m], R)
	if !ok {
		return "", false
	}
	monic := make([]erpPoly, m+1) // monic[i] = s_i / s_m mod R
	for i := 0; i <= m; i++ {
		monic[i] = erpMod(erpMul(s[i], lcInv), R)
		// Exact certificate of the normalization: s_i ≡ s_m·monic_i (mod R).
		if erpDeg(erpMod(erpSub(s[i], erpMul(s[m], monic[i])), R)) >= 0 {
			return "", false
		}
	}
	if erpDeg(monic[m]) != 0 || monic[m][0].Cmp(big.NewRat(1, 1)) != 0 {
		return "", false
	}

	// Numerical identification of real roots and conjugate pairs.
	vals := make([]complex128, len(roots))
	numericOK := true
	for j, r := range roots {
		v, ok := erEvalConstantExpr(r.Expr)
		if !ok {
			numericOK = false
			break
		}
		vals[j] = v
	}
	var partner []int
	if numericOK {
		partner, numericOK = erConjugatePartners(R, vals)
	}

	normalizedArg := func(rootExpr string) (string, bool) {
		var b strings.Builder
		for i := m; i >= 0; i-- {
			if erpDeg(monic[i]) < 0 {
				continue
			}
			ci, ok := erpFormatAtRoot(monic[i], zVar, rootExpr)
			if !ok {
				return "", false
			}
			if b.Len() > 0 {
				b.WriteString(" + ")
			}
			switch i {
			case 0:
				b.WriteString("(" + ci + ")")
			case m:
				b.WriteString(fmt.Sprintf("%s^%d", variable, i))
			default:
				b.WriteString(fmt.Sprintf("(%s)*%s^%d", ci, variable, i))
			}
		}
		return erTidy(b.String())
	}
	logTerm := func(rootExpr string) (string, bool) {
		arg, ok := normalizedArg(rootExpr)
		if !ok {
			return "", false
		}
		coeff, ok := erTidy(rootExpr)
		if !ok {
			return "", false
		}
		return formatSymbolicCoeffLogTerm(coeff, arg), true
	}

	terms := make([]string, 0, len(roots))
	if m > 1 {
		// Several poles share each residue: only an all-real residue set has a continuous
		// α·log(S̃(α,x)) rendering without the general LogToAtan recursion.
		if !numericOK {
			return "", false
		}
		for j := range roots {
			if partner[j] != j {
				return "", false
			}
		}
		for _, r := range roots {
			term, ok := logTerm(r.Expr)
			if !ok {
				return "", false
			}
			terms = append(terms, term)
		}
		return erFinish(terms, variable)
	}

	// Linear: S̃ = x - β(z), β = -monic_0.
	beta := erpNeg(monic[0])
	if !numericOK {
		// Continuous complex form: log(x - β) never meets the principal cut on R for non-real β.
		for _, r := range roots {
			term, ok := logTerm(r.Expr)
			if !ok {
				return "", false
			}
			terms = append(terms, term)
		}
		return erFinish(terms, variable)
	}
	reBeta, imBeta := erReImOfPolyAt(beta)
	for j, r := range roots {
		k := partner[j]
		if k == j {
			term, ok := logTerm(r.Expr)
			if !ok {
				return "", false
			}
			terms = append(terms, term)
			continue
		}
		if k < j {
			continue // emitted with its partner
		}
		p, q := j, k
		if imag(vals[p]) < 0 {
			p, q = q, p
		}
		aExpr, bExpr, ok := explicitRootRealRadicalParts(roots[p], vals[p])
		if !ok {
			// No real-radical split of this root (Ferrari, casus-irreducibilis-type resolvents,
			// other binomials): print both members in the monic complex form α·log(x - β(α)),
			// which is continuous on R because β(α) is not real (step 1 of the file header).
			//
			// A "real" form written through the conjugate expressions themselves
			// (a = (r + r̄)/2, b = (r - r̄)/(2i), ...) was tried and rejected: it is no more real
			// than this form (its constants are complex radicals), it was 2-4x longer, and its
			// explicit sqrt(-1) made the radical-branch transport (radical_branch_transport.go)
			// decline on Euler-substituted images such as sqrt(x/(x+1))/(x^2+1): sqrt(-1) and
			// the Ferrari constant sqrt(-1/256) lie in one square class, so the transport's
			// generator set is Kummer-dependent (TestRadicalBranchTransportFamily).
			for _, idx := range []int{j, k} {
				term, ok := logTerm(roots[idx].Expr)
				if !ok {
					return "", false
				}
				terms = append(terms, term)
			}
			continue
		}
		// a, b in real radicals: c = Re β(a+ib), d = Im β(a+ib) expanded exactly in a, b.
		cExpr := erFormatBiv(reBeta, aExpr, bExpr)
		dExpr := erFormatBiv(imBeta, aExpr, bExpr)
		if dExpr == "0" {
			return "", false // impossible for a non-real residue (see the file header)
		}
		shifted := fmt.Sprintf("(%s - (%s))", variable, cExpr)
		raw := fmt.Sprintf("(%s)*log(%s^2 + (%s)^2) - 2*(%s)*arctan(%s/(%s))", aExpr, shifted, dExpr, bExpr, shifted, dExpr)
		term, ok := erTidy(raw)
		if !ok {
			return "", false
		}
		terms = append(terms, term)
	}
	return erFinish(terms, variable)
}

// explicitRootRealRadicalParts returns the real-radical expressions for Re(r) and Im(r) supplied
// by BuildExactRootExpressions, after checking that they evaluate to the parts of v under the same
// root convention. ok=false when none are supplied (or the check fails).
func explicitRootRealRadicalParts(r ExactRootExpression, v complex128) (string, string, bool) {
	if r.RealPart == "" || r.ImagPart == "" {
		return "", "", false
	}
	a, okA := erEvalConstantExpr(r.RealPart)
	b, okB := erEvalConstantExpr(r.ImagPart)
	tol := 1e-9 * (1 + cmplx.Abs(v))
	if okA && okB && cmplx.Abs(a-complex(real(v), 0)) <= tol && cmplx.Abs(b-complex(imag(v), 0)) <= tol {
		return r.RealPart, r.ImagPart, true
	}
	return "", "", false
}
