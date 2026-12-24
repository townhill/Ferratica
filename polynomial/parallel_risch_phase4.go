package polynomial

import (
	"math/big"
	"os"
	"sort"
	"strconv"
	"strings"
	"time"
)

// polyMVTotalDegree returns the maximum total degree (sum of exponents) among all monomials.
// Returns -1 if p is too large to analyze (size guard).
func polyMVTotalDegree(p *PolyMV) int {
	if p == nil || p.IsZero() {
		return 0
	}
	dp := polyMVToDense(p)
	if dp == nil {
		return -1
	}
	max := 0
	for key := range dp {
		exp := decodeMonomial(key)
		sum := 0
		for _, e := range exp {
			sum += e
		}
		if sum > max {
			max = sum
		}
	}
	return max
}

func orderedTowerVars(field *DifferentialField) []string {
	if field == nil {
		return nil
	}
	vars := make([]string, 0, 1+len(field.Extensions))
	vars = append(vars, field.BaseVar)
	for _, ext := range field.Extensions {
		if ext != nil && ext.Var != "" {
			vars = append(vars, ext.Var)
		}
	}
	return vars
}

func mainVarInTowerOrder(p *PolyMV, ordered []string) string {
	if p == nil || p.IsZero() {
		return ""
	}
	for i := len(ordered) - 1; i >= 0; i-- {
		v := ordered[i]
		if polyMVDegreeInVar(p, v) > 0 {
			return v
		}
	}
	return ""
}

func derivClearedPolyMV(field *DifferentialField, clearDen *PolyMV, p *PolyMV) (*PolyMV, bool) {
	if field == nil || field.DerivOp == nil || clearDen == nil || clearDen.IsZero() {
		return nil, false
	}
	r := field.DerivOp.DerivPolyMV(p)
	if r == nil {
		return nil, false
	}
	r = r.Mul(NewRationalFunc(clearDen, polyOne)).Simplify()
	if r.Den == nil || !r.Den.IsOne() {
		return nil, false
	}
	return r.Num, true
}

func polyOverFieldDivideByPolyMVExact(p *PolyOverField, c *PolyMV) (*PolyOverField, bool) {
	p = normalizePolyOverFieldInput(p)
	if p == nil {
		return nil, false
	}
	if c == nil || c.IsZero() {
		return nil, false
	}
	if c.IsOne() {
		return p, true
	}
	if p.IsZero() {
		return NewPolyOverFieldZero(), true
	}

	divCoeff := func(r *RationalFunc) (*RationalFunc, bool) {
		if r == nil || r.IsZero() {
			return rationalZero, true
		}
		if r.Den == nil || !r.Den.IsOne() {
			return nil, false
		}
		q, err := PolyMVExactDiv(r.Num, c)
		if err != nil {
			return nil, false
		}
		return NewRationalFunc(q, polyOne), true
	}

	out := &PolyOverField{Var: p.Var, Const: rationalZero}
	if p.Const != nil {
		cc, ok := divCoeff(p.Const)
		if !ok {
			return nil, false
		}
		out.Const = cc
	}
	for t := p.Head; t != nil; t = t.Next {
		cc, ok := divCoeff(t.Coeff)
		if !ok {
			return nil, false
		}
		out = out.Add(NewPolyOverFieldMonomial(p.Var, cc, t.Exp))
	}
	if out.IsZero() {
		return NewPolyOverFieldZero(), true
	}
	return out, true
}

// splitFactorMV implements Bronstein Chapter 10 "SplitFactor(p, D)" for p ∈ F[t1,...,tn]
// with respect to the cleared derivation D̄ = den_D(K)·D, returning (pn, ps) with p=pn·ps,
// ps special and each squarefree factor of pn normal.
//
// This implementation is intentionally conservative: if intermediate exactness checks fail,
// it returns (p, 1) so callers can fall back to other methods.
func splitFactorMV(p *PolyMV, field *DifferentialField, clearDen *PolyMV) (*PolyMV, *PolyMV, bool) {
	return splitFactorMVDepth(p, field, clearDen, 0)
}

func splitFactorMVDepth(p *PolyMV, field *DifferentialField, clearDen *PolyMV, depth int) (*PolyMV, *PolyMV, bool) {
	if p == nil {
		return nil, nil, false
	}
	if depth > 20 {
		return p, polyOne, true
	}
	if p.IsZero() {
		return polyZero, polyOne, true
	}

	ordered := orderedTowerVars(field)
	main := mainVarInTowerOrder(p, ordered)
	if main == "" {
		// p ∈ F
		return polyOne, p, true
	}

	pT, err := polyMVToPolyOverFieldByVar(p, main)
	if err != nil {
		return nil, nil, false
	}
	cRF := pT.Content()
	if cRF == nil || cRF.IsZero() || cRF.Den == nil || !cRF.Den.IsOne() {
		return nil, nil, false
	}
	c := cRF.Num

	qT, ok := polyOverFieldDivideByPolyMVExact(pT, c)
	if !ok {
		return nil, nil, false
	}
	q, ok := qT.ToPolyMVOK()
	if !ok {
		return nil, nil, false
	}

	hn, hs, ok := splitFactorMVDepth(c, field, clearDen, depth+1)
	if !ok {
		return nil, nil, false
	}

	DqBar, ok := derivClearedPolyMV(field, clearDen, q)
	if !ok {
		return p, polyOne, true
	}
	dqdtT, err := qT.Differentiate()
	if err != nil {
		return nil, nil, false
	}
	dqdt, ok := dqdtT.ToPolyMVOK()
	if !ok {
		return nil, nil, false
	}

	g1 := PolyMVGCD(q, DqBar)
	g2 := PolyMVGCD(q, dqdt)

	S := g1
	if g2 != nil && !g2.IsZero() && !g2.IsOne() {
		if div, err := PolyMVExactDiv(g1, g2); err == nil && div != nil && !div.IsZero() {
			S = div
		}
	}

	if polyMVDegreeInVar(S, main) == 0 {
		return q.Mul(hn), hs, true
	}

	qDivS, err := PolyMVExactDiv(q, S)
	if err != nil {
		return p, polyOne, true
	}
	qn, qs, ok := splitFactorMVDepth(qDivS, field, clearDen, depth+1)
	if !ok {
		return nil, nil, false
	}
	return qn.Mul(hn), S.Mul(hs).Mul(qs), true
}

func denDK(field *DifferentialField) *PolyMV {
	if field == nil || field.DerivOp == nil {
		return nil
	}
	h := polyOne
	for _, ext := range field.Extensions {
		if ext == nil || ext.Var == "" {
			continue
		}
		Dt := field.DerivOp.VarDeriv[ext.Var]
		if Dt == nil || Dt.IsZero() {
			continue
		}
		if Dt.Den != nil && !Dt.Den.IsOne() {
			h = polyMVLCM(h, Dt.Den)
		}
	}
	return h
}

func sirrKF(field *DifferentialField) ([]*PolyMV, bool) {
	if field == nil || field.DerivOp == nil {
		return nil, false
	}
	var out []*PolyMV
	for _, ext := range field.Extensions {
		if ext == nil || ext.Var == "" {
			continue
		}
		info, err := AnalyzeMonomial(field.DerivOp, ext.Var)
		if err != nil {
			return nil, false
		}
		switch info.Type {
		case MonomialTypePrimitive:
			// no new irreducible specials in theorem 10.2.2
		case MonomialTypeHyperexponential:
			out = append(out, NewPolyVar(ext.Var))
		case MonomialTypeHypertangent:
			// Theorem 10.2.2: include the factors of 1 ± t^2 for hypertangent monomials.
			t := NewPolyVar(ext.Var)
			t2 := polyMVPow(t, 2)
			if info != nil && info.IsHyperbolic {
				// tanh-like: 1 - t^2
				out = append(out, polyOne.Sub(t2))
			} else {
				// tan-like: 1 + t^2
				out = append(out, t2.Add(polyOne))
			}
		default:
			return nil, false
		}
	}
	return out, true
}

func polyMVIsTwoTermDiffOfSquares(p *PolyMV) (*PolyMV, *PolyMV, bool) {
	if p == nil || p.IsZero() {
		return nil, nil, false
	}
	dp := polyMVToDense(p)
	if dp == nil || len(dp) != 2 {
		return nil, nil, false
	}
	keys := make([]string, 0, 2)
	for k := range dp {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	c1 := dp[keys[0]]
	c2 := dp[keys[1]]
	if c1 == nil || c2 == nil {
		return nil, nil, false
	}
	// require c2 = -c1 (both non-zero)
	if c1.Sign() == 0 || c2.Sign() == 0 {
		return nil, nil, false
	}
	if new(big.Rat).Add(c1, c2).Sign() != 0 {
		return nil, nil, false
	}

	root := func(key string) (*PolyMV, bool) {
		exp := decodeMonomial(key)
		for _, e := range exp {
			if e%2 != 0 {
				return nil, false
			}
		}
		m := polyOne
		for v, e := range exp {
			if e == 0 {
				continue
			}
			m = m.Mul(polyMVPow(NewPolyVar(v), e/2))
		}
		return m, true
	}

	u, ok := root(keys[0])
	if !ok {
		return nil, nil, false
	}
	v, ok := root(keys[1])
	if !ok {
		return nil, nil, false
	}

	// Ensure we return u^2 - v^2 with matching signs: p = c*(u^2 - v^2)
	// If the negative coefficient is on keys[0], swap.
	if c1.Sign() < 0 {
		u, v = v, u
	}
	return u, v, true
}

func polyMVUnivariateVar(p *PolyMV, ordered []string) (string, bool) {
	if p == nil || p.IsZero() {
		return "", false
	}
	var seen string
	for _, v := range ordered {
		if polyMVDegreeInVar(p, v) > 0 {
			if seen != "" && seen != v {
				return "", false
			}
			seen = v
		}
	}
	return seen, seen != ""
}

func polyOverFieldCoeffsArePureRationals(p *PolyOverField) bool {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() {
		return true
	}
	check := func(r *RationalFunc) bool {
		if r == nil || r.IsZero() {
			return true
		}
		if !r.IsConstant() {
			return false
		}
		if r.Num == nil || r.Den == nil {
			return false
		}
		if !r.Num.IsConstant() || !r.Den.IsConstant() {
			return false
		}
		return true
	}
	if p.Const != nil && !check(p.Const) {
		return false
	}
	for t := p.Head; t != nil; t = t.Next {
		if !check(t.Coeff) {
			return false
		}
	}
	return true
}

func factorCandidatesMV(p *PolyMV, field *DifferentialField) []*PolyMV {
	if p == nil || p.IsZero() || p.IsOne() {
		return nil
	}
	seen := map[string]bool{}
	var out []*PolyMV
	add := func(q *PolyMV) {
		if q == nil || q.IsZero() || q.IsOne() || q.IsConstant() {
			return
		}
		k := q.String()
		if seen[k] {
			return
		}
		seen[k] = true
		out = append(out, q)
	}

	// Difference of squares: u^2 - v^2 = (u-v)(u+v).
	if u, v, ok := polyMVIsTwoTermDiffOfSquares(p); ok {
		add(u.Sub(v))
		add(u.Add(v))
		return out
	}

	// If univariate over Q, factor.
	ordered := orderedTowerVars(field)
	if v, ok := polyMVUnivariateVar(p, ordered); ok {
		pT, err := polyMVToPolyOverFieldByVar(p, v)
		if err == nil && polyOverFieldCoeffsArePureRationals(pT) {
			factors, err := FactorUnivariateQ(pT)
			if err == nil && len(factors) > 0 {
				for _, f := range factors {
					add(f.ToPolyMV())
				}
				if len(out) > 0 {
					return out
				}
			}
		}
	}

	// Exact bivariate factorization over Q covers the Ch.10 requirement to use
	// irreducible factors over F for normal-denominator log candidates in the
	// common two-variable tower case.
	if vars := collectPolyVariables(p); len(vars) == 2 && countPolyMVTerms(p) <= 300 {
		factors, err := FactorBivariateQ(p)
		if err == nil && len(factors) > 0 {
			for _, f := range factors {
				add(f)
			}
			if len(out) > 0 {
				return out
			}
		}
	}

	// Monomial common factor (catch x in x*(t+1) etc) without full factorization.
	dp := polyMVToDense(p)
	if dp != nil && len(dp) > 0 {
		varKeys := make(map[string]struct{})
		for monKey := range dp {
			exp := decodeMonomial(monKey)
			for v := range exp {
				varKeys[v] = struct{}{}
			}
		}
		minExp := make(map[string]int, len(varKeys))
		first := true
		for monKey := range dp {
			exp := decodeMonomial(monKey)
			if first {
				for v := range varKeys {
					minExp[v] = exp[v]
				}
				first = false
				continue
			}
			for v := range varKeys {
				if exp[v] < minExp[v] {
					minExp[v] = exp[v]
				}
			}
		}
		mono := polyOne
		has := false
		for v, e := range minExp {
			if e <= 0 {
				continue
			}
			has = true
			mono = mono.Mul(polyMVPow(NewPolyVar(v), e))
			add(NewPolyVar(v))
		}
		if has && !mono.IsOne() {
			if rest, err := PolyMVExactDiv(p, mono); err == nil && rest != nil && !rest.IsZero() && !rest.IsOne() {
				add(rest)
			}
		}
	}

	// Full polynomial as a final fallback.
	add(p)
	return out
}

func computeDelta(field *DifferentialField, h *PolyMV) (int, bool) {
	if field == nil || field.DerivOp == nil || h == nil || h.IsZero() {
		return 0, false
	}

	degH := polyMVTotalDegree(h)
	if degH < 0 {
		return 0, false
	}
	maxDegHDi := -1
	for _, ext := range field.Extensions {
		if ext == nil || ext.Var == "" {
			continue
		}
		Dt := field.DerivOp.VarDeriv[ext.Var]
		if Dt == nil || Dt.IsZero() {
			continue
		}
		hd := Dt.Mul(NewRationalFunc(h, polyOne)).Simplify()
		if hd.Den == nil || !hd.Den.IsOne() {
			return 0, false
		}
		d := polyMVTotalDegree(hd.Num)
		if d < 0 {
			return 0, false
		}
		if d > maxDegHDi {
			maxDegHDi = d
		}
	}
	if maxDegHDi < 0 {
		maxDegHDi = 0
	}
	extra := degH - maxDegHDi
	if extra < 0 {
		extra = 0
	}
	return 1 + extra, true
}

func squarefreeFactorsMV(p *PolyMV) ([]*PolyMV, bool) {
	factors, _, ok := squarefreeFactorsMVDecided(p)
	return factors, ok
}

// squarefreeFactorsMVDecided is squarefreeFactorsMV together with whether the decomposition is
// KNOWN to be the squarefree one (Ferratica-uosaz). The factors are exactly what
// squarefreeFactorsMV returns. decided=false means at least one gcd it used was undecided
// (polyMVGCDDecided), so the factors are a CANDIDATE only: a repeated factor may sit unsplit in
// a lower slot, or be missing from the list altogether. A caller that concludes "squarefree" or
// "odd multiplicity" from them must decline on decided=false.
func squarefreeFactorsMVDecided(p *PolyMV) (factors []*PolyMV, decided bool, ok bool) {
	if p == nil || p.IsZero() {
		return nil, false, false
	}
	if p.IsConstant() {
		return nil, true, true
	}

	decided = true
	g := p
	for _, v := range collectPolyVariables(p) {
		dp := partialDerivative(p, v)
		if dp == nil || dp.IsZero() {
			continue
		}
		var gDecided bool
		g, gDecided = polyMVGCDDecided(g, dp)
		if !gDecided {
			decided = false
		}
		if g == nil || g.IsZero() {
			return nil, false, false
		}
		if g.IsOne() {
			break
		}
	}
	if g == nil || g.IsZero() {
		return nil, false, false
	}
	if g.IsConstant() {
		g = polyOne
	}

	w, err := PolyMVExactDiv(p, g)
	if err != nil || w == nil || w.IsZero() {
		return nil, false, false
	}

	for !w.IsOne() {
		y, yDecided := polyMVGCDDecided(w, g)
		if !yDecided {
			decided = false
		}
		if y == nil || y.IsZero() {
			return nil, false, false
		}
		if y.IsConstant() {
			y = polyOne
		}
		z, err := PolyMVExactDiv(w, y)
		if err != nil || z == nil || z.IsZero() {
			return nil, false, false
		}
		factors = append(factors, z)
		w = y
		if g.IsOne() {
			continue
		}
		gNext, err := PolyMVExactDiv(g, y)
		if err != nil || gNext == nil || gNext.IsZero() {
			return nil, false, false
		}
		g = gNext
	}
	return factors, decided, true
}

func splitSquarefreeFactorMV(p *PolyMV, field *DifferentialField, clearDen *PolyMV) ([]*PolyMV, []*PolyMV, bool) {
	if p == nil || p.IsZero() {
		return nil, nil, false
	}
	factors, ok := squarefreeFactorsMV(p)
	if !ok {
		return nil, nil, false
	}
	normal := make([]*PolyMV, len(factors))
	special := make([]*PolyMV, len(factors))
	for i, pi := range factors {
		if pi == nil || pi.IsZero() {
			return nil, nil, false
		}
		if pi.IsOne() {
			normal[i] = polyOne
			special[i] = polyOne
			continue
		}

		main := mainVarInTowerOrder(pi, orderedTowerVars(field))
		if main == "" {
			n, s, ok := splitFactorMV(pi, field, clearDen)
			if !ok || n == nil || s == nil {
				return nil, nil, false
			}
			normal[i], special[i] = n, s
			continue
		}

		pT, err := polyMVToPolyOverFieldByVar(pi, main)
		if err != nil {
			return nil, nil, false
		}
		cRF := pT.Content()
		if cRF == nil || cRF.IsZero() || cRF.Den == nil || !cRF.Den.IsOne() {
			return nil, nil, false
		}
		c := cRF.Num
		qT, ok := polyOverFieldDivideByPolyMVExact(pT, c)
		if !ok {
			return nil, nil, false
		}
		q, ok := qT.ToPolyMVOK()
		if !ok {
			return nil, nil, false
		}

		M, T, ok := splitFactorMV(c, field, clearDen)
		if !ok || M == nil || T == nil {
			return nil, nil, false
		}
		DqBar, ok := derivClearedPolyMV(field, clearDen, q)
		if !ok {
			return nil, nil, false
		}
		S := PolyMVGCD(q, DqBar)
		if S == nil || S.IsZero() {
			return nil, nil, false
		}
		if S.IsConstant() {
			S = polyOne
		}
		N, err := PolyMVExactDiv(q, S)
		if err != nil || N == nil || N.IsZero() {
			return nil, nil, false
		}
		normal[i] = M.Mul(N)
		special[i] = T.Mul(S)
	}
	return normal, special, true
}

func splitSquarefreeNormalDataMV(p *PolyMV, field *DifferentialField, clearDen *PolyMV) (*PolyMV, *PolyMV, []*PolyMV, bool) {
	normalFactors, specialFactors, ok := splitSquarefreeFactorMV(p, field, clearDen)
	if !ok {
		return nil, nil, nil, false
	}
	denExtra := polyOne
	radical := polyOne
	for i, n := range normalFactors {
		if n == nil || n.IsZero() {
			return nil, nil, nil, false
		}
		if n.IsOne() {
			continue
		}
		multiplicity := i + 1
		radical = radical.Mul(n)
		if multiplicity > 1 {
			denExtra = denExtra.Mul(polyMVPow(n, multiplicity-1))
		}
	}
	var specials []*PolyMV
	for _, s := range specialFactors {
		if s == nil || s.IsZero() || s.IsOne() || s.IsConstant() {
			continue
		}
		specials = append(specials, s)
	}
	return denExtra, radical, specials, true
}

// repeatedPartAndRadical returns g and r such that p = g*r, where g is the repeated-factor
// part (squarefree multiplicity correction) and r is the squarefree radical used for
// normal-factor log candidates.
func repeatedPartAndRadical(p *PolyMV) (*PolyMV, *PolyMV, bool) {
	if p == nil || p.IsZero() {
		return nil, nil, false
	}
	repeated := polyOne
	radical := p

	vars := collectPolyVariables(p)
	g := p
	for _, v := range vars {
		dp := partialDerivative(p, v)
		if dp == nil || dp.IsZero() {
			continue
		}
		g = PolyMVGCD(g, dp)
		if g == nil || g.IsZero() {
			return nil, nil, false
		}
		if g.IsOne() {
			break
		}
	}
	if g != nil && !g.IsZero() && !g.IsOne() {
		// Units are irrelevant for multiplicity correction.
		if g.IsConstant() {
			g = polyOne
		}
	}
	if g != nil && !g.IsZero() && !g.IsOne() {
		if q, err := PolyMVExactDiv(p, g); err == nil && q != nil && !q.IsZero() {
			repeated = g
			radical = q
		}
	}
	// Canonicalize the unit/sign of the decomposition. GCD-based extraction may
	// differ by a unit (e.g. -1), which is irrelevant mathematically but hurts
	// deterministic comparisons and downstream structural checks.
	if repeated != nil && !repeated.IsZero() && repeated.Sign() < 0 {
		repeated = repeated.Neg()
		radical = radical.Neg()
	}
	return repeated, radical, true
}

func isSquarefreePolyMV(p *PolyMV) bool {
	if p == nil || p.IsZero() {
		return false
	}
	repeated, _, ok := repeatedPartAndRadical(p)
	return ok && repeated != nil && repeated.IsOne()
}

// isSimpleSquarefreePrimitiveTower approximates Theorem 10.4.1's class:
// nested primitive towers with squarefree den_D(K). In this class, Theorem 10.4.2
// refines ParallelIntegrate by using squarefree(d), factors of d_n, and factors of h_s.
func isSimpleSquarefreePrimitiveTower(field *DifferentialField, h *PolyMV) bool {
	if field == nil || field.DerivOp == nil || h == nil || h.IsZero() {
		return false
	}
	if !isSquarefreePolyMV(h) {
		return false
	}
	for _, ext := range field.Extensions {
		if ext == nil || ext.Var == "" {
			continue
		}
		// Theorem 10.4.1 applies to primitive monomial towers.
		if ext.Type == ExtensionAlgebraic {
			return false
		}
		mi, err := AnalyzeMonomial(field.DerivOp, ext.Var)
		if err != nil || mi == nil || mi.Type != MonomialTypePrimitive {
			return false
		}
	}
	return true
}

// isSimpleSquarefreeCh10Field recognizes source-backed simple differential fields
// from Bronstein Ch.10.4 for which Theorem 10.4.2 can safely shrink the Phase 4
// denominator/log-candidate shape. This deliberately remains conservative:
// unsupported fields fall back to the general Ch.10 heuristic, and every accepted
// Phase 4 antiderivative is still verified by exact differentiation.
func isSimpleSquarefreeCh10Field(field *DifferentialField, h *PolyMV) bool {
	if field == nil || field.DerivOp == nil || h == nil || h.IsZero() {
		return false
	}
	if !isSquarefreePolyMV(h) {
		return false
	}
	if isSimpleSquarefreePrimitiveTower(field, h) {
		return true
	}
	if isAffineAiryRiccatiNoSpecialTower(field, h) {
		return true
	}
	return false
}

func isAffineAiryRiccatiNoSpecialTower(field *DifferentialField, h *PolyMV) bool {
	// Bronstein Ch.10 Example 10.4.1 uses Dt = x - t^2 as a simple den_D=1
	// field with no nontrivial special polynomials. The affine-base, quadratic-
	// Riccati form below is the same Airy Riccati class up to affine/scalar
	// changes over the algebraic closure of the constant field.
	if field == nil || field.DerivOp == nil || h == nil || !h.IsOne() {
		return false
	}
	if len(field.Extensions) != 1 {
		return false
	}
	ext := field.Extensions[0]
	if ext == nil || ext.Var == "" || ext.Type == ExtensionAlgebraic {
		return false
	}
	Dt := field.DerivOp.VarDeriv[ext.Var]
	if Dt == nil || Dt.IsZero() || Dt.Den == nil || !Dt.Den.IsOne() {
		return false
	}
	p, err := polyMVToPolyOverFieldByVar(Dt.Num, ext.Var)
	if err != nil || p == nil || p.Degree() != 2 {
		return false
	}
	quadCoeff, ok := ratValueIfConstant(getCoeffAtDegree(p, 2))
	if !ok || quadCoeff == nil || quadCoeff.Sign() == 0 {
		return false
	}
	linearCoeff := getCoeffAtDegree(p, 1)
	if linearCoeff != nil && !linearCoeff.IsZero() {
		return false
	}
	return rationalFuncIsNonconstantAffineBase(getCoeffAtDegree(p, 0), field.BaseVar)
}

func rationalFuncIsNonconstantAffineBase(r *RationalFunc, baseVar string) bool {
	if r == nil || r.IsZero() || baseVar == "" {
		return false
	}
	r = r.Simplify()
	if r.Den == nil || !r.Den.IsOne() {
		return false
	}
	p, err := polyMVToPolyOverFieldByVar(r.Num, baseVar)
	if err != nil || p == nil || p.Degree() != 1 || !polyOverFieldCoeffsArePureRationals(p) {
		return false
	}
	linearCoeff, ok := ratValueIfConstant(getCoeffAtDegree(p, 1))
	return ok && linearCoeff != nil && linearCoeff.Sign() != 0
}

func buildMonomialBasis(ordered []string, perVarBounds map[string]int, totalBound int, maxTerms int) ([]string, bool) {
	// If totalBound >= 0, enforce Σ e_i <= totalBound; otherwise use full box.
	var basis []string
	var rec func(i int, sum int, exps map[string]int) bool
	rec = func(i int, sum int, exps map[string]int) bool {
		if len(basis) > maxTerms {
			return false
		}
		if i == len(ordered) {
			basis = append(basis, encodeMonomial(exps))
			return true
		}
		v := ordered[i]
		maxE := perVarBounds[v]
		for e := 0; e <= maxE; e++ {
			if totalBound >= 0 && sum+e > totalBound {
				break
			}
			next := exps
			if e != 0 {
				next = make(map[string]int, len(exps)+1)
				for k, val := range exps {
					next[k] = val
				}
				next[v] = e
			}
			if !rec(i+1, sum+e, next) {
				return false
			}
		}
		return true
	}
	if !rec(0, 0, map[string]int{}) {
		return nil, false
	}
	return basis, true
}

func polyMVFromMonomialKey(key string) *PolyMV {
	exp := decodeMonomial(key)
	m := polyOne
	for v, e := range exp {
		m = m.Mul(polyMVPow(NewPolyVar(v), e))
	}
	return m
}

// parallelRischFieldHasRadicalFunction reports whether the field contains an algebraic
// extension whose minimal polynomial depends on the base variable — a radical FUNCTION of x
// (algebraic constants like sqrt2, whose minimal polynomial is x-free, are exempt). Phase 4
// declines such fields entirely: its ansatz dense solve performs exact RationalFunc Gaussian
// elimination whose multivariate PolyMV-GCD work is unbounded over radical-function entries and
// hangs even on small inputs — measured 2026-06-10 on sqrt(x)/(x^5-1) (a single degree-2 radical;
// the blow-up sits inside one bivariate GCD pseudo-remainder chain, so no entry-size budget
// catches it) and on 1/(-x^(-1/3)+sqrt(x)) (degrees 3x2). Parallel integration (Bronstein
// Chapter 10) is the TRANSCENDENTAL-tower heuristic; radical functions are owned by the
// dedicated radical candidates and the exact algebraic core (Trager), which integrate these
// inputs correctly once Phase 4 steps aside — declining a heuristic is always sound.
func parallelRischFieldHasRadicalFunction(field *DifferentialField) bool {
	if field == nil {
		return false
	}
	for _, ext := range field.Extensions {
		if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil {
			continue
		}
		if ext.MinimalPoly.Degree() < 2 {
			continue
		}
		// Original scope: a polynomial-coefficient minimal poly depending on the base
		// variable is a radical function of x.
		if mpMV, ok := ext.MinimalPoly.ToPolyMVOK(); ok && mpMV != nil &&
			polyMVDegreeInVar(mpMV, field.BaseVar) >= 1 {
			return true
		}
		// ToPolyMVOK fails on a rational radicand. Over K = Q(c) the search for specials then reads the algebraic constant
		// c as one more transcendental: sqrt((x+sqrt(2))/(x-1)) ran in its Groebner basis without end, although the core had
		// the answer (Ferratica-g9bqr). Over Q such radicands stay with the heuristic.
		if field.HasAlgebraicConstants() && polyOverFieldContainsVar(ext.MinimalPoly, field.BaseVar) {
			return true
		}
	}
	// Additional scope (Ferratica-wdwa): radicals over an EARLIER TOWER VARIABLE.
	return parallelRischFieldHasRadicalOverTower(field)
}

// parallelRischFieldHasRadicalOverTower reports whether the field contains an algebraic
// extension whose minimal-poly coefficients depend on a CIRCULAR-TRIG (Tan) TOWER
// GENERATOR (e.g. y4² + (5u1⁴−6u1²+5)/(u1⁴+2u1²+1), the Weierstrass image of
// (-5+4·sin²x)^(5/2)). ToPolyMVOK fails on such rational-function coefficients, so the
// base-variable check in parallelRischFieldHasRadicalFunction never saw them, and the
// heuristic passes ground the Timofeev audit cases
// cos(x)cos(2x)sin(3x)/(-5+4sin²x)^(5/2) (Phase 4 per-piece Simplify GCDs, 16+ minutes)
// and (1+2·cos⁹x)^(5/6)·tan(x) (Step C candidate derivatives, 20+ minutes) —
// Ferratica-wdwa. Deliberately NOT flagged: base-variable radicals (sin(√x)-style
// towers), NESTED radicals (sqrt(1+sqrt(1+sqrt(x)))), and radicals over exp/log
// generators ((e^x+x)^(1/3)) — the heuristic passes legitimately rescue those shapes.
func parallelRischFieldHasRadicalOverTower(field *DifferentialField) bool {
	if field == nil {
		return false
	}
	for _, ext := range field.Extensions {
		if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil {
			continue
		}
		if ext.MinimalPoly.Degree() < 2 {
			continue
		}
		dependsOnTower := false
		checkVar := func(v string) {
			if dependsOnTower || v == "" || v == ext.Var || v == field.BaseVar {
				return
			}
			for c := ext.MinimalPoly.Head; c != nil; c = c.Next {
				if c.Coeff != nil && (polyMVContainsVar(c.Coeff.Num, v) || polyMVContainsVar(c.Coeff.Den, v)) {
					dependsOnTower = true
					return
				}
			}
			if k := ext.MinimalPoly.Const; k != nil &&
				(polyMVContainsVar(k.Num, v) || polyMVContainsVar(k.Den, v)) {
				dependsOnTower = true
			}
		}
		for _, other := range field.Extensions {
			if other != nil && other != ext && other.Type == ExtensionTan {
				checkVar(other.Var)
			}
		}
		if dependsOnTower {
			return true
		}
	}
	return false
}

func tryParallelIntegratePhase4(f *RationalFunc, field *DifferentialField, deadline time.Time) (*RationalFunc, []parallelLogTerm, bool) {
	meter := newFieldWorkMeter(parallelRischFieldSolveBudget())
	meter.deadline = deadline
	return tryParallelIntegratePhase4Metered(f, field, meter)
}

// parallelRischFieldSolveWorkBudget is the fieldWorkMeter limit of phase 4's linear solve over a
// constant field with algebraic constants (solveLinearSystemAugmentedWithFieldReduced), in the
// meter's units: coefficient weights and their product estimates (Ferratica-6kmsn).
//
// CLAUDE.md §7 override. Bronstein's parallel integration is a heuristic (Ch.10, p.298: "the
// nonexistence of a solution does not always imply that f does not have an elementary integral"),
// so a solve that is stopped declines exactly as an inconsistent system does and decides nothing.
// The reduced elimination keeps the entries small, but its cost still has no bound in the system's
// size, because every update cancels a multivariate gcd over the parameters. The correct version
// would bound that cost through the gcds themselves; until then the budget is a performance
// guardrail, not mathematics.
//
// Calibration, on the 141 RUBI batch-15 rows whose integration reaches this solve (304 solves):
// with the reduced elimination the largest SUCCESSFUL solve spends 476,284 units (6.1 row 466,
// csch(c+d*x)^2*sech(c+d*x)/(a+b*sinh(c+d*x)), 1.6 s), in a family whose cost doubles with each
// power of csch (rows 306, 437, 466: 117,690, 241,302, 476,284), and the largest failing one
// 2,064,952 (6.1 row 116, 1/((c+d*x)^2*(a+i*a*sinh(e+f*x))^2), 8 s on a loaded machine). The
// unreduced elimination spent 8.1 million units on the successful solves of 5.3.2 row 125 and did
// not finish row 116's or row 129's in minutes. The budget is about ten times the largest success.
const parallelRischFieldSolveWorkBudget = 5_000_000

// parallelRischFieldSolveBudget is parallelRischFieldSolveWorkBudget unless
// BL_PHASE4_FIELD_SOLVE_CAP (a calibration aid, like BL_RESIDUE_CANON_CAP) overrides it. A
// non-positive override leaves the meter accounting only.
func parallelRischFieldSolveBudget() int {
	if v := os.Getenv("BL_PHASE4_FIELD_SOLVE_CAP"); v != "" {
		if n, err := strconv.Atoi(v); err == nil {
			return n
		}
	}
	return parallelRischFieldSolveWorkBudget
}

// darbouxSearchWorkBudget limits each of the two searches of findSpecialsMV whose cost has no useful
// bound: the lex Groebner basis of the coefficient system for a special of degree 2
// (degreeTwoGroebnerDarbouxSpecialsMV) and the extactic determinants
// (degreeTwoExtacticDarbouxSpecialsMV). The unit is one coefficient operation, weighted by machine
// words (ratWorkWeight); a search does 0.4 to 5 million a second (Ferratica-vwik0).
//
// CLAUDE.md §7 override. Bronstein (Ch.10, p.308) looks for "special polynomials of low total degree"
// through the coefficients of a candidate and its cofactor and does not say how to solve the system.
// Buchberger's algorithm terminates only by the ascending chain condition, and for
// (sqrt(3)*x-2)/sqrt((sqrt(12)-2*sqrt(3))*x^2+exp(sqrt(3)*x)) it took about 400 s. A stopped
// search leaves out the specials it had not reached. S is "a finite, potentially empty, set" (p.308)
// and a smaller one only makes the ansatz of ParallelIntegrate smaller, whose "failed" leaves it
// "unknown whether f has an elementary integral" (p.309). So a stop decides nothing. The limit is for the
// whole search, so a dear coefficient system also leaves out the cheap ones after it. The correct
// version is a complete search with a cost bound; until then the budget is a performance guardrail, not
// mathematics.
//
// Calibration on 1057 RUBI rows, 455 of which run a search: the 398 ProductLog rows of batch 26, 145
// rows of the suites where a first sample saw one, and 539 rows with radicals or powers from the
// exponential, logarithmic, hyperbolic and inverse suites. The figures above the limit are of searches on
// an unlimited meter. At this limit no answer or verdict is lost, and three rows that took over 12 s are
// answered.
//   - Groebner: the dearest search that found a special the direct tests of findSpecialsMV do not find
//     spends 43,194 units (5.3.2, i^2+1). Dearer ones find nothing (up to 505,314), a bare generator (up to
//     8,881,946, 4 s, in 8.9) or u+1 and (u+1)^2 for a generator u (11,582,005, in 6.3), and those tests find
//     u and u+1 by one exact division each. So stopping them loses nothing.
//   - Extactic: none found a special the other searches had missed, at up to 2,073,298 units (5 s, in 7.6).
//
// The budget is more than twenty times the largest search that contributed anything. Two searches at
// their limit leave three fifths of parallelRischFieldSolveWorkBudget to the solve, whose largest
// success spends a tenth.
const darbouxSearchWorkBudget = 1_000_000

// darbouxSearchBudget is darbouxSearchWorkBudget unless BL_PHASE4_DARBOUX_CAP (a calibration aid, like
// BL_PHASE4_FIELD_SOLVE_CAP) overrides it. A non-positive override lifts this limit only: the searches still
// spend the phase-4 budget, so an unlimited search needs BL_PHASE4_FIELD_SOLVE_CAP=0 as well.
func darbouxSearchBudget() int {
	if v := os.Getenv("BL_PHASE4_DARBOUX_CAP"); v != "" {
		if n, err := strconv.Atoi(v); err == nil {
			return n
		}
	}
	return darbouxSearchWorkBudget
}

// tryParallelIntegratePhase4Metered is tryParallelIntegratePhase4 with the field-path linear solve
// charged to meter. The dense solve over Q is not metered.
func tryParallelIntegratePhase4Metered(f *RationalFunc, field *DifferentialField, meter *fieldWorkMeter) (*RationalFunc, []parallelLogTerm, bool) {
	if f == nil || field == nil || field.DerivOp == nil {
		return nil, nil, false
	}
	f = f.Simplify()
	if f.IsZero() {
		return rationalZero, nil, true
	}
	if f.Den == nil || f.Den.IsZero() {
		return nil, nil, false
	}
	// Guardrail: avoid expensive splitting-factor work on large multivariate denominators.
	// This heuristic is optional; it must not slow down hard cases.
	//
	// Relaxed: allow moderately larger denominators (still bounded) so Phase 4 applies to
	// more structured problems without pushing the full integrator too often.
	denTerms := countPolyMVTerms(f.Den)
	maxDenTerms := 350
	// Small expressions are common in user-facing integrals; allow a bit more room.
	// Hard cases are still protected by later matrix-size and common-denominator guards.
	switch {
	case denTerms <= 120:
		maxDenTerms = 650
	case denTerms <= 220:
		maxDenTerms = 450
	}
	if denTerms > maxDenTerms {
		return nil, nil, false
	}

	ordered := orderedTowerVars(field)
	if len(ordered) == 0 {
		return nil, nil, false
	}
	if len(ordered) > 8 { // base var + at most 7 extensions in this heuristic
		return nil, nil, false
	}

	// Radical-function hang guard: Phase 4's dense solve hangs on radical-function fields even
	// for small models (see parallelRischFieldHasRadicalFunction). Decline and fall through to
	// the dedicated radical candidates and the exact algebraic core, which own these inputs.
	if parallelRischFieldHasRadicalFunction(field) {
		return nil, nil, false
	}

	// Phase 4 can also apply in algebraic towers (non-monomial fields) as a heuristic:
	// we only accept results that verify exactly in the quotient field via reduction
	// modulo minimal polynomials.

	// Reject unprocessed function-call symbols like "sinh(x)" / "cosh(x)".
	for _, v := range collectPolyVariables(f.Num) {
		if strings.Contains(v, "(") {
			return nil, nil, false
		}
	}
	for _, v := range collectPolyVariables(f.Den) {
		if strings.Contains(v, "(") {
			return nil, nil, false
		}
	}

	// Field precomputation for D̄ on F[t1,...,tn].
	h := denDK(field)
	if h == nil || h.IsZero() {
		return nil, nil, false
	}
	useSimple1042 := isSimpleSquarefreeCh10Field(field, h)
	Delta, ok := computeDelta(field, h)
	if !ok {
		return nil, nil, false
	}

	// Step: compute S of special polynomials.
	// If the tower is a primitive/hyperexponential monomial tower (no hypertangent here),
	// use the explicit list S^irr_{K:F} (Theorem 10.2.2). Otherwise use FindSpecials(hD).
	S, monomialTower := sirrKF(field)
	if !monomialTower {
		S = findSpecialsMV(field, h, meter)
		if meter.timedOut() {
			return nil, nil, false
		}
	}

	// Step: include factors from h_s (special part of den_D(K)).
	hs := h
	if _, hsCand, ok := splitFactorMV(h, field, h); ok && hsCand != nil && !hsCand.IsZero() {
		hs = hsCand
	}
	if useSimple1042 {
		// Theorem 10.4.2: in simple squarefree fields, candidate special logs come
		// only from irreducible factors of h_s.
		S = nil
	}
	for _, s := range factorCandidatesMV(hs, field) {
		S = append(S, s)
	}

	// Step: (d_n, d_s) <- SplitFactor(denominator(f), D̄)
	dn, ds, ok := splitFactorMV(f.Den, field, h)
	if !ok {
		return nil, nil, false
	}
	if dn == nil || ds == nil || dn.IsZero() || ds.IsZero() {
		return nil, nil, false
	}

	// Multiplicity correction:
	// - General Ch.10.2/10.3 heuristic: use squarefree decomposition of d_n.
	// - Simple squarefree fields (Thm 10.4.2): use squarefree decomposition of full d.
	denSource := dn
	if useSimple1042 {
		denSource = f.Den
	}
	denExtra, radical, denSpecials, ok := splitSquarefreeNormalDataMV(denSource, field, h)
	if !ok || denExtra == nil || radical == nil {
		denExtra, radical, ok = repeatedPartAndRadical(denSource)
		if !ok || denExtra == nil || radical == nil {
			return nil, nil, false
		}
	}
	S = append(S, denSpecials...)

	// Step: v_s selection.
	// - General non-monomial heuristic: include d_s and extra specials.
	// - Simple squarefree fields (Thm 10.4.2): ignore v_s.
	vS := ds
	if useSimple1042 {
		vS = polyOne
	}
	if !monomialTower && len(S) > 0 {
		dividesUpToUnit := func(a, b *PolyMV) bool {
			if a == nil || a.IsZero() || b == nil || b.IsZero() {
				return false
			}
			if a.IsOne() {
				return true
			}
			if _, err := PolyMVExactDiv(b, a); err == nil {
				return true
			}
			g := PolyMVGCD(a, b)
			if g == nil || g.IsZero() {
				return false
			}
			q, err := PolyMVExactDiv(a, g)
			if err != nil || q == nil {
				return false
			}
			return q.IsConstant()
		}
		for _, p := range S {
			if p == nil || p.IsZero() || p.IsOne() {
				continue
			}
			if dividesUpToUnit(p, vS) {
				continue
			}
			vS = vS.Mul(p)
		}
	}

	vDen := vS.Mul(denExtra)
	if vDen.IsZero() {
		return nil, nil, false
	}

	// Candidate p_i from normal denominator structure (used for log terms).
	pCandidates := factorCandidatesMV(radical, field)
	pCandidates = append(pCandidates, factorCandidatesAlgebraicClosureMV(radical, field)...)

	perVarBounds := make(map[string]int, len(ordered))
	totalBound := -1
	if monomialTower {
		// Monomial tower bounds: per-variable bounds b_i as in (10.4)-(10.5).
		for _, v := range ordered {
			da := polyMVDegreeInVar(f.Num, v)
			dd := polyMVDegreeInVar(f.Den, v)
			bi := da
			if dd > bi {
				bi = dd
			}
			Dv := field.DerivOp.VarDeriv[v]
			if Dv == nil || !rationalFuncDependsOnVar(Dv, v) {
				bi++
			}
			if bi < 0 {
				bi = 0
			}
			perVarBounds[v] = bi
		}
	} else {
		// General-field bound: total degree δ = deg(a) + Δ.
		degA := polyMVTotalDegree(f.Num)
		if degA < 0 {
			return nil, nil, false
		}
		totalBound = degA + Delta
		if totalBound < 0 {
			totalBound = 0
		}
		// Guardrail: keep the search small (but allow a bit more when the tower is small).
		// The number of basis monomials grows as O(totalBound^n), so scale with n.
		maxTotal := 8
		if fieldHasExtensionType(field, ExtensionAlgebraic) {
			// Algebraic generators are reduced by the minimal polynomial, which keeps
			// the actual basis size smaller than the raw total-degree bound suggests.
			maxTotal += 2
		}
		switch {
		case len(ordered) <= 3:
			maxTotal = 14
		case len(ordered) == 4:
			maxTotal = 12
		case len(ordered) == 5:
			maxTotal = 10
		}
		if totalBound > maxTotal {
			return nil, nil, false
		}
		for _, v := range ordered {
			perVarBounds[v] = totalBound
		}
	}
	// Ensure the ansatz stays reduced in algebraic generators: exponent < deg(minPoly).
	for _, v := range ordered {
		if maxExp, ok := fieldAlgebraicVarMaxExp(field, v); ok && perVarBounds[v] > maxExp {
			perVarBounds[v] = maxExp
		}
	}

	// Monomial basis for b (box bounds with optional Σ e_i ≤ totalBound).
	maxBasisTerms := 1100
	if totalBound >= 0 && totalBound <= 12 && len(ordered) <= 4 {
		maxBasisTerms = 1600
	}
	basis, ok := buildMonomialBasis(ordered, perVarBounds, totalBound, maxBasisTerms)
	if !ok || len(basis) == 0 {
		return nil, nil, false
	}

	D := field.DerivOp
	vDenRF := NewRationalFunc(vDen, polyOne)
	vDenSq := vDenRF.Mul(vDenRF).Simplify()
	DvDen := D.DerivPolyMV(vDen).Simplify()

	// Derivatives for basis terms u*m/vDen.
	derivs := make([]*RationalFunc, len(basis))
	dens := make([]*PolyMV, 0, len(basis)+16)
	dens = append(dens, f.Den)
	for i, key := range basis {
		m := polyMVFromMonomialKey(key)
		Dm := D.DerivPolyMV(m).Simplify()

		term1 := Dm.Div(vDenRF).Simplify()
		term2 := NewRationalFunc(m, polyOne).Mul(DvDen).Div(vDenSq).Simplify()
		di := term1.Sub(term2).Simplify()
		derivs[i] = di
		if di.Den != nil && !di.Den.IsOne() {
			dens = append(dens, di.Den)
		}
	}

	// Log-derivative terms from S and pCandidates.
	var logArgs []*PolyMV
	seenLog := map[string]bool{}
	addLog := func(p *PolyMV) {
		if p == nil || p.IsZero() || p.IsOne() {
			return
		}
		k := p.String()
		if seenLog[k] {
			return
		}
		seenLog[k] = true
		logArgs = append(logArgs, p)
	}
	for _, s := range S {
		addLog(s)
	}
	for _, p := range pCandidates {
		addLog(p)
	}

	wTerms := make([]*RationalFunc, 0, len(logArgs))
	for _, q := range logArgs {
		Dq := D.DerivPolyMV(q).Simplify()
		if Dq == nil || Dq.IsZero() {
			continue
		}
		w := Dq.Div(NewRationalFunc(q, polyOne)).Simplify()
		if w.IsZero() {
			continue
		}
		wTerms = append(wTerms, w)
		if w.Den != nil && !w.Den.IsOne() {
			dens = append(dens, w.Den)
		}
	}

	// Common denominator.
	commonDen := polyOne
	maxCommonDenTerms := 4500
	if len(ordered) <= 4 && denTerms <= 120 {
		maxCommonDenTerms = 7000
	}
	for _, den := range dens {
		if den == nil || den.IsOne() {
			continue
		}
		commonDen = polyMVLCM(commonDen, den)
		// If the cleared denominator explodes, abort this heuristic.
		if countPolyMVTerms(commonDen) > maxCommonDenTerms {
			return nil, nil, false
		}
	}
	if commonDen == nil || commonDen.IsZero() {
		return nil, nil, false
	}

	scaleToDenseReduced := func(r *RationalFunc) (densePoly, bool) {
		return scaleRationalToPoly(r, commonDen, field)
	}

	// Scale all terms to polynomials.
	pf, ok := scaleToDenseReduced(f)
	if !ok {
		return nil, nil, false
	}
	scaledBasis := make([]densePoly, len(derivs))
	scaledW := make([]densePoly, len(wTerms))
	allKeys := make(map[string]int)
	for k := range pf {
		allKeys[k] = 0
	}
	for i, r := range derivs {
		p, ok := scaleToDenseReduced(r)
		if !ok {
			return nil, nil, false
		}
		scaledBasis[i] = p
		for k := range p {
			allKeys[k] = 0
		}
	}
	for i, w := range wTerms {
		p, ok := scaleToDenseReduced(w)
		if !ok {
			return nil, nil, false
		}
		scaledW[i] = p
		for k := range p {
			allKeys[k] = 0
		}
	}

	keys := make([]string, 0, len(allKeys))
	for k := range allKeys {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for i, k := range keys {
		allKeys[k] = i
	}

	m := len(keys)
	nPoly := len(basis)
	nLog := len(wTerms)
	n := nPoly + nLog
	if n == 0 || m == 0 {
		return nil, nil, false
	}
	// Additional guardrail: avoid allocating huge dense systems.
	// Phase 4 uses a dense Gauss–Jordan solve over ℚ, so memory/time scale badly.
	maxRows := 2600
	maxCols := 1100
	if len(ordered) <= 4 && denTerms <= 120 {
		maxRows = 3200
		maxCols = 1400
	}
	if m > maxRows || n > maxCols {
		return nil, nil, false
	}

	if field.HasAlgebraicConstants() {
		solution, ok := solveDenseLinearSystemOverField(pf, scaledBasis, scaledW, ordered, field, meter)
		if !ok || len(solution) != n {
			return nil, nil, false
		}

		v := buildRationalAnsatzFromFieldSolution(solution, basis, vDen, field)
		var logTerms []parallelLogTerm
		for i := 0; i < nLog; i++ {
			c := solution[nPoly+i]
			if parallelCoeffIsZero(c, field) {
				continue
			}
			if i >= len(logArgs) {
				return nil, nil, false
			}
			logTerms = append(logTerms, parallelLogTerm{Coeff: c, Arg: logArgs[i]})
		}

		sum := D.DerivRationalFunc(v).Simplify()
		for _, term := range logTerms {
			if parallelCoeffIsZero(term.Coeff, field) || term.Arg == nil {
				continue
			}
			Dq := D.DerivPolyMV(term.Arg)
			if Dq == nil || Dq.IsZero() {
				continue
			}
			w := Dq.Div(NewRationalFunc(term.Arg, polyOne)).Simplify()
			if w.IsZero() {
				continue
			}
			sum = sum.Add(w.Mul(term.Coeff)).Simplify()
		}
		if CertifyZeroInField(sum.Sub(f), field).Status != ZeroInFieldZero {
			return nil, nil, false
		}

		_ = Delta
		return v, logTerms, true
	}

	A := make([][]*big.Rat, m)
	bvec := make([]*big.Rat, m)
	for i := 0; i < m; i++ {
		A[i] = make([]*big.Rat, n)
		for j := 0; j < n; j++ {
			A[i][j] = new(big.Rat)
		}
		bvec[i] = new(big.Rat)
	}

	for k, coeff := range pf {
		row := allKeys[k]
		bvec[row].Set(coeff)
	}
	for j := 0; j < n; j++ {
		if j < nPoly {
			for k, coeff := range scaledBasis[j] {
				row := allKeys[k]
				A[row][j].Set(coeff)
			}
			continue
		}
		for k, coeff := range scaledW[j-nPoly] {
			row := allKeys[k]
			A[row][j].Set(coeff)
		}
	}

	solution, ok := solveRationalMatrix(A, bvec)
	if !ok || len(solution) != n {
		return nil, nil, false
	}

	bDense := make(densePoly)
	for i := 0; i < nPoly; i++ {
		c := solution[i]
		if c == nil || c.Sign() == 0 {
			continue
		}
		bDense = densePolyAddCoefficient(bDense, basis[i], c)
	}
	bPoly := densePolyToPolyMV(bDense)
	v := NewRationalFunc(bPoly, vDen).Simplify()

	var logTerms []parallelLogTerm
	for i := 0; i < nLog; i++ {
		c := solution[nPoly+i]
		if c == nil || c.Sign() == 0 {
			continue
		}
		if i >= len(logArgs) {
			return nil, nil, false
		}
		arg := logArgs[i]
		logTerms = append(logTerms, parallelLogTerm{Coeff: parallelCoeffFromRat(c), Arg: arg})
	}

	// Verify.
	sum := D.DerivRationalFunc(v).Simplify()
	for _, term := range logTerms {
		if parallelCoeffIsZero(term.Coeff, field) || term.Arg == nil {
			continue
		}
		Dq := D.DerivPolyMV(term.Arg)
		if Dq == nil || Dq.IsZero() {
			continue
		}
		w := Dq.Div(NewRationalFunc(term.Arg, polyOne)).Simplify()
		if w.IsZero() {
			continue
		}
		sum = sum.Add(w.Mul(term.Coeff)).Simplify()
	}
	if CertifyZeroInField(sum.Sub(f), field).Status != ZeroInFieldZero {
		return nil, nil, false
	}

	_ = Delta // kept for future general-field bounds
	return v, logTerms, true
}
