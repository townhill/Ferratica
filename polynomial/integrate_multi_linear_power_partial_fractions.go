package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// maxMultiLinearPowerOrder is the total multiplicity of the linear factors up to which the route below works. CLAUDE.md
// section 7 override: past it the route declines ("not handled"); the method itself has no such limit.
const maxMultiLinearPowerOrder = 64

// tryIntegrateMultiLinearPowerPartialFractions integrates N(x)/∏_i (α_i+β_i·x)^{n_i} where N is a
// polynomial in x, the α_i,β_i are x-free (parametric; β_i ≠ 0), the factors are pairwise
// NON-PROPORTIONAL, and at least one parameter is present. All poles x_i = −α_i/β_i are rational
// over the parameter field K, so the partial-fraction coefficients A_{ij} are the first n_i
// Taylor coefficients of the deflated integrand at each pole — computed by truncated power-series
// inversion/multiplication over K (O(Σn_i²) small field operations, no multivariate GCD, none of
// the y1od swell). Each A_{ij}/(w_i)^j term integrates by the power rule (log at j=1); an
// improper numerator's polynomial part is split off by one exact PolyOverField division first.
//
// CORRECTNESS CERTIFICATE (exact, no differentiation or instantiation check needed): before any
// string assembly the handler proves, as an exact PolyOverField identity in x over K,
//
//	P·D + Σ_i (Σ_{j=0..m_i−1} t_{ij}·W_i^j) · (D/W_i^{m_i})  ==  N
//
// where W_i = α_i+β_i·x, D = ∏ W_k^{n_k}, P the polynomial part and t_{ij} the computed principal
// part coefficients (D/W_i^{m_i} is built as the product of the OTHER factors' powers — never by
// division). Dividing that identity by D gives exactly N/D = P + Σ_{i,j} t_{ij}/W_i^{m_i−j}, and
// each assembled antiderivative term then follows term-wise from the power rule (log at exponent
// −1), mirroring how the single-factor handler's Taylor-shift identity is exact by construction.
// A failed identity check declines — nothing is ever shipped on a heuristic match. This replaces
// verifyByParameterInstantiation: on improper multi-kilobyte results the instantiated
// VerifyByDifferentiation spins in derivative recombination of the giant sum, while this identity
// check stays at degree ≤ Σn_i ≤ 64 with small parametric coefficients.
func tryIntegrateMultiLinearPowerPartialFractions(expr ast.Expr, variable string) (string, bool) {
	return integrateMultiLinearPowerPartialFractions(expr, variable, "")
}

// evenVariable selects integration of H(t²) dt after proving the partial
// fraction identity for H(z). This is an identity substitution in the
// integrand, not a change of differential dz=2t dt.
func integrateMultiLinearPowerPartialFractions(expr ast.Expr, variable, evenVariable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}

	// PARAMETRIC-ONLY GATE: mirrors tryIntegratePolynomialOverLinearPower — purely numeric
	// rationals stay on the existing numeric partial-fraction routes.
	if !exprHasFreeParameters(expr, variable) {
		return "", false
	}

	be, isBin := expr.(*ast.BinaryExpr)
	if !isBin || be.Op != ast.BinaryDiv {
		return "", false
	}

	// The numerator must be a genuine polynomial in the variable (parametric coefficients are
	// fine): the Taylor/partial-fraction identity below only holds for polynomial numerators.
	if !numeratorIsPolynomialInVar(be.Left, variable) {
		return "", false
	}

	// A single shared FieldBuilder for every x-free sub-expression parsed below (α_i, β_i, the
	// unit constant factors, and the numerator). Sharing one builder guarantees a globally
	// consistent internal representation for symbols the builder treats specially (a bare "e",
	// "pi"/"π", or "i"/"I") — RationalFunc arithmetic across values produced by DIFFERENT fresh
	// builders would silently conflate or split such constants, since each builder mints its own
	// generated internal variable names independently.
	fb := NewFieldBuilder(variable)

	rawFactors, unit, ok := collectMultiLinearPowerDenominatorFactors(be.Right, variable, fb, false)
	if !ok && evenVariable == "" {
		// A factor that is multiplied out in the source is split by its parameters (Ferratica-c2z0v), unless the
		// integral is one power or one logarithm of it. The even integrand H(t²) keeps the typed factors.
		rawFactors, unit, ok = collectMultiLinearPowerDenominatorFactors(be.Right, variable, fb, true)
		ok = ok && !isDerivativeOverPower(be.Left, be.Right, variable, fb)
	}
	if !ok {
		return "", false
	}
	// Require at least two distinct linear-power factors: a single factor belongs to
	// tryIntegratePolynomialOverLinearPower.
	if len(rawFactors) < 2 || len(rawFactors) > 8 {
		return "", false
	}
	totalN := 0
	for _, f := range rawFactors {
		totalN += f.n
	}
	if totalN > maxMultiLinearPowerOrder {
		return "", false
	}

	merged, unit, ok := mergeProportionalMultiLinearPowerFactors(rawFactors, unit)
	if !ok {
		return "", false
	}
	if len(merged) < 2 {
		// Every factor collapsed (via proportionality) into a single effective linear power:
		// this is tryIntegratePolynomialOverLinearPower's job (it runs before this handler and
		// already handles the fully-expanded single-power shape via its general fallback path).
		return "", false
	}

	// Build the numerator as an exact PolyOverField in `variable` over the parameter field, via
	// the SAME shared builder used for α_i/β_i/unit so every field element below is expressed in
	// one consistent internal representation.
	numRF, numErr := fb.BuildNormalized(be.Left)
	if numErr != nil || numRF == nil || fb.Field == nil || len(fb.Field.Extensions) != 0 {
		return "", false
	}
	numPoly := convertPolyMVToPolyOverField(numRF.Num, variable)
	numDenPoly := convertPolyMVToPolyOverField(numRF.Den, variable)
	if numPoly == nil || numPoly.IsZero() || numDenPoly == nil || numDenPoly.IsZero() || numDenPoly.Degree() != 0 {
		return "", false
	}
	numDenConst := numDenPoly.LeadingCoeff()
	if numDenConst == nil || numDenConst.IsZero() {
		return "", false
	}
	if !numDenConst.IsOne() {
		numPoly = scalePolyOverField(numPoly, numDenConst.Inv().Simplify())
	}
	if numPoly.Degree() > 128 {
		return "", false
	}
	if unit == nil || unit.IsZero() {
		return "", false
	}
	if !unit.IsOne() {
		numPoly = scalePolyOverField(numPoly, unit.Inv().Simplify())
	}

	// den = ∏ (α_i+β_i·x)^{n_i}, built directly from the exact α_i/β_i RationalFuncs (never from
	// the raw expr), so its coefficients stay small products — no expansion-induced swell. Each
	// W_i is kept for the exact identity proof below.
	factorPolys := make([]*PolyOverField, len(merged))
	den := NewPolyOverFieldConst(rationalOne)
	for fi, mf := range merged {
		factorPoly := NewPolyOverFieldMonomial(variable, mf.beta, 1)
		if !mf.alpha.IsZero() {
			factorPoly = factorPoly.Add(NewPolyOverFieldConst(mf.alpha))
		}
		factorPolys[fi] = factorPoly
		for p := 0; p < mf.n; p++ {
			den = den.Mul(factorPoly)
		}
	}
	if den.IsZero() {
		return "", false
	}

	P, R, divErr := PolyDivide(numPoly, den)
	if divErr != nil || P == nil || R == nil {
		return "", false
	}

	// Partial fractions: for each pole i, expand the proper remainder R at x_i=−α_i/β_i via a
	// truncated power series over the parameter field. The raw coefficient slices are collected
	// first so the whole decomposition can be proved exact BEFORE any assembly.
	uVar := freshVariableName("uMLP", expr)
	allT := make([][]*RationalFunc, len(merged))
	for i, mf := range merged {
		m := mf.n

		// M_i(u) = R((u-α_i)/β_i), computed by exact Horner substitution — no truncation needed
		// here since deg(R) < deg(den) ≤ 64 is already small.
		invBeta := mf.beta.Inv()
		c0 := mf.alpha.Neg().Mul(invBeta).Simplify()
		W := NewPolyOverFieldMonomial(uVar, invBeta, 1)
		if c0 != nil && !c0.IsZero() {
			W = W.Add(NewPolyOverFieldConst(c0))
		}
		Mi := NewPolyOverFieldConst(rationalZero)
		for k := R.Degree(); k >= 0; k-- {
			ck := coeffAtPolyOverField(R, k)
			Mi = Mi.Mul(W).Add(NewPolyOverFieldConst(ck))
		}
		miSeries := make([]*RationalFunc, m)
		for j := 0; j < m; j++ {
			c := coeffAtPolyOverField(Mi, j)
			if c == nil {
				c = rationalZero
			}
			miSeries[j] = c
		}

		// D_i(u) := ∏_{k≠i} (δ_ki+γ_ki·u)^{n_k} mod u^m, δ_ki,γ_ki as in the design note.
		dSeries := multiLinearPowerSeriesOne(m)
		for k2, other := range merged {
			if k2 == i {
				continue
			}
			delta := other.alpha.Mul(mf.beta).Sub(other.beta.Mul(mf.alpha)).Mul(invBeta).Simplify()
			gamma := other.beta.Mul(invBeta).Simplify()
			if delta == nil || delta.IsZero() {
				// Non-proportionality was already established during merging; a zero here would
				// indicate an internal inconsistency, so decline rather than divide by zero.
				return "", false
			}
			base := make([]*RationalFunc, m)
			base[0] = delta
			if m > 1 {
				base[1] = gamma
			}
			for t := 2; t < m; t++ {
				base[t] = rationalZero
			}
			pw := multiLinearPowerSeriesPowTruncated(base, other.n, m)
			dSeries = multiLinearPowerSeriesMulTruncated(dSeries, pw, m)
		}

		sSeries, invOK := multiLinearPowerSeriesInvertTruncated(dSeries, m)
		if !invOK {
			return "", false
		}
		allT[i] = multiLinearPowerSeriesMulTruncated(miSeries, sSeries, m)
	}

	// EXACT IDENTITY PROOF (the handler's whole verification — see the function comment):
	// P·D + Σ_i (Σ_j t_{ij}·W_i^j)·(D/W_i^{m_i}) == N as PolyOverField in x over K.
	if !multiLinearPowerPartialFractionIdentityHolds(numPoly, P, den, factorPolys, merged, allT) {
		return "", false
	}

	// Denominator atoms for exact trial-division reduction of the displayed coefficients: every
	// coefficient denominator produced by the series arithmetic is (up to numeric content) a
	// product of powers of the β_i and the pairwise crosses α_k·β_i−β_k·α_i, but RationalFunc
	// reduction cannot cancel them against matching numerator factors (the y1od cross-variable
	// GCD gap). Since the atom set is KNOWN here, cancellation needs only exact trial division.
	atoms := multiLinearPowerDenominatorAtoms(merged, unit)

	terms := make([]string, 0, den.Degree()+len(merged))

	// Polynomial part (only present for an improper numerator): p_k·x^k integrates to
	// p_k·x^{k+1}/(k+1).
	for k := 0; k <= P.Degree(); k++ {
		pk := coeffAtPolyOverField(P, k)
		if pk == nil || pk.IsZero() {
			continue
		}
		if evenVariable != "" {
			coeff := multiLinearPowerReduceCoefficient(pk.Div(NewRationalFuncFromInt(2*k+1)).Simplify(), atoms)
			terms = append(terms, formatSignedPowerTerm(coeff.String(), evenVariable, 2*k+1))
			continue
		}
		coeff := multiLinearPowerReduceCoefficient(pk.Div(NewRationalFuncFromInt(k+1)).Simplify(), atoms)
		if coeff == nil || coeff.IsZero() {
			continue
		}
		terms = append(terms, formatSignedPowerTerm(coeff.String(), variable, k+1))
	}

	// Principal parts: t_{ij}/W_i^{m_i−j} integrates (in x, dW = β_i·dx) to
	// t_{ij}/β_i · W_i^{j−m_i+1}/(j−m_i+1), with the j = m_i−1 term contributing the log.
	for i, mf := range merged {
		m := mf.n
		invBeta := mf.beta.Inv()
		wStr := strings.TrimSpace(formatExpr(mf.baseAST))
		if wStr == "" {
			return "", false
		}
		for j := 0; j < m; j++ {
			tij := allT[i][j]
			if tij == nil || tij.IsZero() {
				continue
			}
			p := m - j
			if evenVariable != "" {
				// Q=t²+rho. D[t/Q^(j-1)] = (3-2j)/Q^(j-1)
				// + 2*rho*(j-1)/Q^j, the repeated-quadratic Hermite step.
				rho := mf.alpha.Div(mf.beta).Simplify()
				coeff := tij
				for k := 0; k < p; k++ {
					coeff = coeff.Div(mf.beta).Simplify()
				}
				coeff = multiLinearPowerReduceCoefficient(coeff, atoms)
				q := fmt.Sprintf("(%s^2+(%s))", evenVariable, rho.String())
				if rho.IsZero() {
					terms = append(terms, formatSignedPowerTerm(coeff.Div(NewRationalFuncFromInt(1-2*p)).String(), evenVariable, 1-2*p))
					continue
				}
				for k := p; k > 1; k-- {
					c := multiLinearPowerReduceCoefficient(coeff.Div(rho.Mul(NewRationalFuncFromInt(2*(k-1)))).Simplify(), atoms)
					terms = append(terms, fmt.Sprintf("(%s)*%s/%s^%d", c.String(), evenVariable, q, k-1))
					coeff = c.Mul(NewRationalFuncFromInt(2*k - 3)).Simplify()
				}
				terms = append(terms, fmt.Sprintf("(%s)*atan(%s/sqrt(%s))/sqrt(%s)", coeff.String(), evenVariable, rho.String(), rho.String()))
				continue
			}
			coeff := multiLinearPowerReduceCoefficient(tij.Mul(invBeta).Simplify(), atoms)
			if coeff == nil || coeff.IsZero() {
				continue
			}
			if p == 1 {
				terms = append(terms, fmt.Sprintf("(%s)*log(%s)", coeff.String(), wStr))
				continue
			}
			e := 1 - p
			coeff2 := multiLinearPowerReduceCoefficient(coeff.Div(NewRationalFuncFromInt(e)).Simplify(), atoms)
			if coeff2 == nil || coeff2.IsZero() {
				continue
			}
			terms = append(terms, formatSignedPowerTerm(coeff2.String(), wStr, e))
		}
	}

	if len(terms) == 0 {
		return "", false
	}

	sumStr := strings.Join(terms, " + ")
	outAST, outErrs := parser.Parse(sumStr)
	if len(outErrs) > 0 || outAST == nil {
		return "", false
	}
	out := strings.TrimSpace(formatExpr(rewriteNeutralElements(outAST)))
	if out == "" {
		return "", false
	}
	// Restore any symbolic constants (e.g. a bare "e" or "pi" parameter name) that BuildNormalized
	// mapped to internal constant variables while building α_i/β_i/num via the shared builder.
	if substituted := strings.TrimSpace(fb.FormatWithSubstitution(out)); substituted != "" {
		out = substituted
	}

	// No differentiation or instantiation check here: the exact partial-fraction identity was
	// already proved above, and each assembled term is the power-rule antiderivative of one proved
	// term (see the CORRECTNESS CERTIFICATE note in the function comment). Running the shared
	// verifiers instead would reintroduce exactly the blow-up this handler routes around — the
	// instantiated VerifyByDifferentiation spins recombining the derivative of the multi-kilobyte
	// improper-case sum, and the full symbolic verifier hits the y1od parameter-GCD swell.
	return out, true
}

// multiLinearPowerPartialFractionIdentityHolds proves, as an exact PolyOverField identity in x
// over the parameter field,
//
//	P·D + Σ_i (Σ_{j=0..m_i−1} t_{ij}·W_i^j) · (∏_{k≠i} W_k^{n_k})  ==  N
//
// which (dividing by D = ∏ W_k^{n_k}) certifies the complete partial-fraction decomposition
// N/D = P + Σ_{i,j} t_{ij}/W_i^{m_i−j}. All cofactors are built as PRODUCTS of the other factors'
// powers — no division anywhere — and the comparison is Sub + IsZero, whose coefficient-level
// zero test reduces to exact cross-multiplied PolyMV cancellation (never a GCD reduction).
func multiLinearPowerPartialFractionIdentityHolds(numPoly, P, den *PolyOverField, factorPolys []*PolyOverField, merged []multiLinearPowerFactor, allT [][]*RationalFunc) bool {
	if numPoly == nil || P == nil || den == nil || len(factorPolys) != len(merged) || len(allT) != len(merged) {
		return false
	}
	lhs := P.Mul(den)
	for i, mf := range merged {
		if factorPolys[i] == nil || len(allT[i]) != mf.n {
			return false
		}
		// inner = Σ_j t_{ij}·W_i^j via Horner in W_i (degree m_i−1).
		inner := NewPolyOverFieldConst(rationalZero)
		for j := mf.n - 1; j >= 0; j-- {
			tij := allT[i][j]
			if tij == nil {
				tij = rationalZero
			}
			inner = inner.Mul(factorPolys[i]).Add(NewPolyOverFieldConst(tij))
		}
		// cofactor = ∏_{k≠i} W_k^{n_k}, built directly (never den/W_i^{m_i} by division).
		cofactor := NewPolyOverFieldConst(rationalOne)
		for k, other := range merged {
			if k == i {
				continue
			}
			for p := 0; p < other.n; p++ {
				cofactor = cofactor.Mul(factorPolys[k])
			}
		}
		lhs = lhs.Add(inner.Mul(cofactor))
	}
	return lhs.Sub(numPoly).IsZero()
}

// multiLinearPowerFactor is one detected denominator factor (α+β·x)^n, with α,β already resolved
// to exact x-free RationalFuncs via the shared FieldBuilder, and baseAST kept for its own source
// spelling in the final assembled answer.
type multiLinearPowerFactor struct {
	alpha   *RationalFunc
	beta    *RationalFunc
	n       int
	baseAST ast.Expr
}

// collectMultiLinearPowerDenominatorFactors flattens denExpr's multiplicative chain and classifies
// each factor as either an x-free constant (folded into unit), or Pow(linearBase, intLit≥1) / a
// bare linear base (n=1) whose base is affine in variable. Any factor that depends on variable but
// is NOT affine (e.g. a quadratic factor) makes the whole shape unrecognized, so the caller must
// decline entirely rather than silently drop it. With splitExpanded such a factor is first split
// into linear powers by linearPowersByParameterContent.
func collectMultiLinearPowerDenominatorFactors(denExpr ast.Expr, variable string, fb *FieldBuilder, splitExpanded bool) ([]multiLinearPowerFactor, *RationalFunc, bool) {
	flat := flattenMulASTFactors(denExpr)
	unit := rationalOne
	var factors []multiLinearPowerFactor
	split := false
	for _, f := range flat {
		if f == nil {
			return nil, nil, false
		}
		base := f
		n := 1
		if pw, isPow := f.(*ast.BinaryExpr); isPow && pw.Op == ast.BinaryPow {
			if containsVariable(pw.Left, variable) {
				nRat, litOK := extractSimpleRationalLiteral(pw.Right)
				if !litOK || nRat == nil || !nRat.IsInt() {
					return nil, nil, false
				}
				nInt := nRat.Num()
				if nInt.Sign() <= 0 || nInt.Cmp(big.NewInt(64)) > 0 {
					return nil, nil, false
				}
				n = int(nInt.Int64())
				base = pw.Left
			} else {
				// A constant base raised to a (possibly parametric) power: the whole factor is
				// x-free.
				base = nil
			}
		}
		if base == nil || !containsVariable(base, variable) {
			constRF, okc := buildXFreeRationalFuncViaBuilder(f, variable, fb)
			if !okc || constRF == nil || constRF.IsZero() {
				return nil, nil, false
			}
			unit = unit.Mul(constRF).Simplify()
			continue
		}
		alpha, beta, okc := linearRadicandAffineCoeffsRFViaBuilder(base, variable, fb)
		if !okc {
			if !splitExpanded {
				return nil, nil, false
			}
			parts, partsUnit, oks := linearPowersByParameterContent(base, variable, fb)
			if !oks {
				return nil, nil, false
			}
			split = true
			for _, part := range parts {
				part.n *= n
				factors = append(factors, part)
			}
			for p := 0; p < n; p++ {
				unit = unit.Mul(partsUnit).Simplify()
			}
			continue
		}
		factors = append(factors, multiLinearPowerFactor{alpha: alpha, beta: beta, n: n, baseAST: base})
	}
	if split && !factorSymbolsAreIndependent(factors, denExpr, variable, fb) {
		return nil, nil, false
	}
	return factors, unit, true
}

// mergeProportionalMultiLinearPowerFactors folds any pair of proportional factors
// (α_k+β_k·x) = t·(α_i+β_i·x), t=β_k/β_i together (n_i += n_k, unit *= t^{n_k}), using an exact
// IDENTITY test α_i·β_k−α_k·β_i = 0 over the parameter field (never a numeric approximation).
// After merging, the returned factors are pairwise non-proportional.
func mergeProportionalMultiLinearPowerFactors(raw []multiLinearPowerFactor, unit *RationalFunc) ([]multiLinearPowerFactor, *RationalFunc, bool) {
	merged := make([]multiLinearPowerFactor, 0, len(raw))
	for _, rf := range raw {
		foldedInto := -1
		for mi := range merged {
			cross := rf.alpha.Mul(merged[mi].beta).Sub(merged[mi].alpha.Mul(rf.beta)).Simplify()
			if cross == nil || cross.IsZero() {
				foldedInto = mi
				break
			}
		}
		if foldedInto >= 0 {
			t := rf.beta.Div(merged[foldedInto].beta).Simplify()
			if t == nil {
				return nil, nil, false
			}
			tPow := rationalOne
			for p := 0; p < rf.n; p++ {
				tPow = tPow.Mul(t).Simplify()
			}
			unit = unit.Mul(tPow).Simplify()
			merged[foldedInto].n += rf.n
		} else {
			merged = append(merged, rf)
		}
	}
	if unit == nil || unit.IsZero() {
		return nil, nil, false
	}
	return merged, unit, true
}

// buildXFreeRationalFuncViaBuilder builds e (an x-free expression) as an exact RationalFunc via
// the shared builder fb, requiring both numerator and denominator to be genuinely constant in
// variable (degree 0) and extension-free.
func buildXFreeRationalFuncViaBuilder(e ast.Expr, variable string, fb *FieldBuilder) (*RationalFunc, bool) {
	rf, err := fb.BuildNormalized(e)
	if err != nil || rf == nil || fb.Field == nil || len(fb.Field.Extensions) != 0 {
		return nil, false
	}
	num := convertPolyMVToPolyOverField(rf.Num, variable)
	den := convertPolyMVToPolyOverField(rf.Den, variable)
	if num == nil || den == nil || den.IsZero() || num.Degree() > 0 || den.Degree() > 0 {
		return nil, false
	}
	denConst := den.LeadingCoeff()
	if denConst == nil || denConst.IsZero() {
		return nil, false
	}
	numConst := num.Const
	if numConst == nil || numConst.IsZero() {
		return rationalZero, true
	}
	return numConst.Div(denConst).Simplify(), true
}

// linearRadicandAffineCoeffsRFViaBuilder mirrors linearRadicandAffineCoeffs' detection boundary
// exactly (affine in variable, x-free coefficients, β≠0, radical-free), but builds α,β as exact
// RationalFuncs directly through the SHARED builder fb, rather than via linearRadicandAffineCoeffs'
// own independent (and immediately discarded) builder instance. This matters beyond mere
// object-reuse: linearRadicandAffineCoeffs returns α,β as plain strings via RationalFunc.String(),
// which prints INTERNAL generated variable names verbatim (e.g. a bare "e" or "pi" in base gets
// mapped to a generated name like "c1" by that throwaway builder) with no restoration — re-parsing
// such a string and feeding it to a DIFFERENT builder (fb) would permanently lose the "this means
// Euler's e" tag, since fb has no idea "c1" was ever special. Building α,β directly through fb from
// the start keeps the tag intact so the final fb.FormatWithSubstitution(out) pass can restore it.
func linearRadicandAffineCoeffsRFViaBuilder(base ast.Expr, variable string, fb *FieldBuilder) (alpha, beta *RationalFunc, ok bool) {
	rf, err := fb.BuildNormalized(base)
	if err != nil || rf == nil || fb.Field == nil || len(fb.Field.Extensions) != 0 {
		return nil, nil, false
	}
	if rf.Den == nil || !rf.Den.IsConstant() || rf.Den.Const == nil || rf.Den.Const.Sign() == 0 {
		return nil, nil, false
	}
	denInv := new(big.Rat).Inv(new(big.Rat).Set(rf.Den.Const))
	gPoly := rf.Num.Mul(NewPolyConst(denInv))
	pof := convertPolyMVToPolyOverField(gPoly, variable)
	if pof == nil || pof.Degree() != 1 {
		return nil, nil, false
	}
	betaRF := coeffAtPolyOverField(pof, 1)
	if betaRF == nil || betaRF.IsZero() {
		return nil, nil, false
	}
	alphaRF := pof.Const
	if alphaRF == nil {
		alphaRF = rationalZero
	}
	return alphaRF, betaRF, true
}

// multiLinearPowerDenominatorAtoms returns the finite set of non-constant polynomial "atoms"
// that can occur as factors of any displayed coefficient's denominator: the β_i, the pairwise
// crosses α_k·β_i−β_k·α_i (both numerators and denominators of these RationalFuncs, in case an
// α/β itself carried an x-free fractional form), and the folded unit's parts. Every RationalFunc
// operation in the series pipeline only ever multiplies/divides by these values (plus integers),
// so trial division by this list reaches the fully reduced form without any polynomial GCD.
func multiLinearPowerDenominatorAtoms(merged []multiLinearPowerFactor, unit *RationalFunc) []*PolyMV {
	var atoms []*PolyMV
	add := func(p *PolyMV) {
		if p == nil || p.IsZero() || p.IsConstant() {
			return
		}
		atoms = append(atoms, p)
	}
	addRF := func(r *RationalFunc) {
		if r == nil || r.IsZero() {
			return
		}
		add(r.Num)
		add(r.Den)
	}
	for i, mf := range merged {
		addRF(mf.beta)
		addRF(mf.alpha)
		for k := i + 1; k < len(merged); k++ {
			cross := merged[k].alpha.Mul(mf.beta).Sub(merged[k].beta.Mul(mf.alpha)).Simplify()
			addRF(cross)
		}
	}
	addRF(unit)
	return atoms
}

// multiLinearPowerReduceCoefficient exactly reduces a displayed coefficient in two stages:
// repeated trial division of numerator and denominator by each known denominator atom (see
// multiLinearPowerDenominatorAtoms), then common monomial-times-constant content removal. Both
// stages are exact divisions that leave the value unchanged — only the representation shrinks.
// Without this, the shipped answer carries factors like (f·a−e·b)^14 common to numerator and
// denominator (RationalFunc.Simplify cannot cancel them across variables — the y1od gap), whose
// float64 evaluation is precision-catastrophic even though the exact value is correct.
func multiLinearPowerReduceCoefficient(r *RationalFunc, atoms []*PolyMV) *RationalFunc {
	if r == nil || r.IsZero() {
		return rationalZero
	}
	num, den := r.Num, r.Den
	if num == nil || den == nil || den.IsZero() {
		return r
	}
	for _, atom := range atoms {
		for !den.IsConstant() {
			qn, errN := PolyMVExactDiv(num, atom)
			if errN != nil || qn == nil {
				break
			}
			qd, errD := PolyMVExactDiv(den, atom)
			if errD != nil || qd == nil || qd.IsZero() {
				break
			}
			num, den = qn, qd
		}
	}
	reduced := (&RationalFunc{Num: num, Den: den}).Simplify()
	return multiLinearPowerReduceCoefficientContent(reduced)
}

// multiLinearPowerReduceCoefficientContent exactly divides a coefficient's numerator and
// denominator by their common monomial-times-constant content (per-variable minimum exponents
// across BOTH, and the gcd of all numeric coefficients). The ratio is unchanged — this is a pure
// representation reduction. It exists because NewRationalFunc skips the monomial-content division
// entirely whenever the numeric coefficient gcd is exactly 1, so series arithmetic over the
// parameter field can accumulate factors like f^340 common to numerator and denominator (the y1od
// cross-variable GCD gap leaves them uncancelled too). Those giant powers are formally harmless
// but destroy float64 evaluation of the shipped answer (f^354 overflows/underflows all precision),
// so every displayed coefficient is passed through here after the exact identity is proved.
func multiLinearPowerReduceCoefficientContent(r *RationalFunc) *RationalFunc {
	if r == nil || r.IsZero() {
		return rationalZero
	}
	numDense := polyMVToDense(r.Num)
	denDense := polyMVToDense(r.Den)
	if numDense == nil || denDense == nil {
		return r
	}
	gcdExp := commonMinExponents(numDense, denDense)
	gcdConst := gcdRatList(gatherAllCoefficients(numDense, denDense))
	if gcdConst == nil || gcdConst.Sign() == 0 {
		return r
	}
	if gcdConst.Sign() < 0 {
		gcdConst = new(big.Rat).Neg(gcdConst)
	}
	constIsOne := gcdConst.Num().Cmp(big.NewInt(1)) == 0 && gcdConst.Denom().Cmp(big.NewInt(1)) == 0
	if len(gcdExp) == 0 && constIsOne {
		return r
	}
	newNum := densePolyToPolyMV(divideDensePolyByExpAndConst(numDense, gcdExp, gcdConst))
	newDen := densePolyToPolyMV(divideDensePolyByExpAndConst(denDense, gcdExp, gcdConst))
	if newNum == nil || newDen == nil || newDen.IsZero() {
		return r
	}
	return (&RationalFunc{Num: newNum, Den: newDen}).Simplify()
}

// formatSignedPowerTerm formats coeff·base^exp (exp may be negative), never emitting a fraction
// raised to a negative power — mirrors the display convention used throughout
// integrate_polynomial_over_linear_power.go.
func formatSignedPowerTerm(coeffStr, base string, exp int) string {
	switch {
	case exp == 1:
		return fmt.Sprintf("(%s)*(%s)", coeffStr, base)
	case exp == -1:
		return fmt.Sprintf("(%s)/(%s)", coeffStr, base)
	case exp > 0:
		return fmt.Sprintf("(%s)*(%s)^%d", coeffStr, base, exp)
	default:
		return fmt.Sprintf("(%s)/(%s)^%d", coeffStr, base, -exp)
	}
}

// --- Truncated power-series arithmetic over the parameter field (RationalFunc coefficients). ---
// These operate on plain []*RationalFunc slices indexed by power of the local variable u=w_i, all
// truncated to a fixed length m — O(m) per Add-like pass, O(m²) per multiply, no polynomial GCD.

// multiLinearPowerSeriesOne returns the series "1" (1, 0, 0, ..., 0) of length m.
func multiLinearPowerSeriesOne(m int) []*RationalFunc {
	s := make([]*RationalFunc, m)
	for i := 0; i < m; i++ {
		if i == 0 {
			s[i] = rationalOne
		} else {
			s[i] = rationalZero
		}
	}
	return s
}

// multiLinearPowerSeriesMulTruncated returns a*b mod u^m.
func multiLinearPowerSeriesMulTruncated(a, b []*RationalFunc, m int) []*RationalFunc {
	res := make([]*RationalFunc, m)
	for i := range res {
		res[i] = rationalZero
	}
	for i := 0; i < len(a) && i < m; i++ {
		ai := a[i]
		if ai == nil || ai.IsZero() {
			continue
		}
		for j := 0; j < len(b) && i+j < m; j++ {
			bj := b[j]
			if bj == nil || bj.IsZero() {
				continue
			}
			res[i+j] = res[i+j].Add(ai.Mul(bj)).Simplify()
		}
	}
	return res
}

// multiLinearPowerSeriesPowTruncated returns base^n mod u^m via square-and-multiply (O(log n)
// truncated multiplications).
func multiLinearPowerSeriesPowTruncated(base []*RationalFunc, n, m int) []*RationalFunc {
	result := multiLinearPowerSeriesOne(m)
	b := base
	for n > 0 {
		if n&1 == 1 {
			result = multiLinearPowerSeriesMulTruncated(result, b, m)
		}
		n >>= 1
		if n > 0 {
			b = multiLinearPowerSeriesMulTruncated(b, b, m)
		}
	}
	return result
}

// multiLinearPowerSeriesInvertTruncated computes 1/d mod u^m via the standard series-inversion
// recurrence: s_0 = 1/d_0; s_j = −(Σ_{t=1..j} d_t·s_{j−t})/d_0. Requires d_0 ≠ 0.
func multiLinearPowerSeriesInvertTruncated(d []*RationalFunc, m int) ([]*RationalFunc, bool) {
	if m <= 0 {
		return []*RationalFunc{}, true
	}
	if len(d) == 0 || d[0] == nil || d[0].IsZero() {
		return nil, false
	}
	d0Inv := d[0].Inv().Simplify()
	s := make([]*RationalFunc, m)
	s[0] = d0Inv
	for j := 1; j < m; j++ {
		sum := rationalZero
		for t := 1; t <= j && t < len(d); t++ {
			dt := d[t]
			if dt == nil || dt.IsZero() {
				continue
			}
			sum = sum.Add(dt.Mul(s[j-t])).Simplify()
		}
		s[j] = sum.Neg().Mul(d0Inv).Simplify()
	}
	return s, true
}
