package polynomial

// Constant compression of rational images over K = Q(i)(params) (Ferratica-9x6lw).
//
// THE GAP. The two-branch-point Mobius route (tryIntegrateTwoAffinePowerMobius) and the other
// rationalizing routes hand integrateRationalImageWholeOverConstantField a rational function of v
// over K = Q(i)(params), with i an algebraic constant. The exact core integrates it in K and
// VerifyIntegrationResult certifies it in K, and both run parametric gcds modulo i^2+1 at every
// coefficient operation. RUBI 4.3.2.1 (a+i*a*tan(e+f*x))^(5/2)*(c+d*tan(e+f*x))^(5/2) has the image
//
//	C * v^6 / (v^2 * (v^2 - A)^5 * (v^2 - B)),  A = i*a/d,  B = 2*a*(c+i*d)/(c^2+d^2),
//
// over Q(i)(a, c, d, Delta). It took 24 s to integrate and 28 s to verify on an idle machine, and
// more than four minutes inside the batch run. The same rational function with A and B
// INDETERMINATES integrates and verifies over Q(A, B)(v) in about a second.
//
// THE MATHEMATICS. Let N/D be the image over K with D monic (not necessarily in lowest terms).
//
//  1. Squarefree layers over K (Yun with every gcd in K[v], kArith.squarefreeLayers; Bronstein,
//     Symbolic Integration I, section 1.7, p.32): D = prod_k D_k^k, the D_k monic, squarefree and
//     pairwise coprime in K[v]. The proper part S of N (N = P*D + S) is written S = c*S0 with S0
//     monic and c in K.
//  2. Compression. Every coefficient of S0 and of the D_k that is not a rational number is written
//     q*K_j, with q rational and K_j a fresh constant symbol whose VALUE f_j in K is that coefficient
//     divided by q (values that are rational multiples of one another share one symbol). This gives
//     S0_c and D_kc in Q(K_1, ..., K_m)[v] and the map phi: K_j -> f_j with phi(S0_c) = S0 and
//     phi(D_kc) = D_k.
//  3. phi is a field embedding. If f_1, ..., f_m are algebraically independent over Q(i), the
//     kernel of the Q(i)-algebra map Q(i)[K_1, ..., K_m] -> K is the ideal of algebraic relations,
//     which is zero, so phi extends to an injective homomorphism Q(i)(K_1, ..., K_m) -> K fixing
//     Q(i). Extended by v -> v it commutes with d/dv, because the K_j and the parameters are all
//     constants (Bronstein section 3.2). Independence is proved by the Jacobian criterion. Write
//     K = Q(i)(p_1, ..., p_n): it is separably generated over Q(i) (characteristic 0) and its
//     derivations over Q(i) are spanned by the d/dp_l. If the m x n matrix (df_j/dp_l) has rank m,
//     then df_1, ..., df_m are linearly independent in the dual of that space and can be completed
//     to a basis by some dp_l. Lang, Algebra (GTM 211), VIII section 5, Proposition 5.5 (printed
//     p.372) then makes f_1, ..., f_m part of a separating transcendence base of K over Q(i), so
//     they are algebraically independent. The rank is shown by evaluating the matrix EXACTLY at a
//     rational point, with i -> sqrt(-1) in Q(i). Evaluation is a ring homomorphism on the entries,
//     so a nonzero m x m minor at the point is the image of a nonzero minor over K. A point of lower
//     rank proves nothing, and the route then declines.
//  4. Integration in the compressed field. The pieces of the partial fraction decomposition of
//     S0_c / prod D_kc^k by the layers (Bronstein section 2.2, PartialFraction) are integrated by
//     the exact core over Q(K)(v), and each answer G is certified there by exact differentiation
//     (VerifyIntegrationResult). The identity G' = g holds in Q(K)(v), a subfield of
//     Q(i)(K)(v). A root sum in G runs over a squarefree R in Q(K)[z], and R stays squarefree under
//     the embedding: the Bezout identity s*R + t*R' = 1 maps to one for phi(R). phi, extended to the
//     algebraic closures, maps the roots of R bijectively to those of phi(R), so phi(G)' = phi(g)
//     in K(v). With linearity, int N/D = int P + c * sum of the phi(G).
//  5. phi is applied to the formatted answer by identifier substitution, K_j -> (f_j), root sums
//     included (substituteFreshPrimitiveVariable).
//
// SCOPE AND SAFETY.
//   - Only the imaginary unit may be an algebraic constant of the field (it is evaluated as
//     sqrt(-1) in step 3). Any other algebraic constant declines.
//   - A compressed answer that prints a radical (sqrt or a fractional power) declines. The
//     substitution maps each printed radical to the PRINCIPAL root of its image, and two radicals
//     related by a product identity could then sit on inconsistent branches. Step 4 needs no root of
//     a coefficient.
//   - If the numerator's coefficients make the values dependent (more values than parameters, or a
//     relation), the numerator is split into monomials, whose coefficients multiply the integrals
//     of v^e / prod D_kc^k (linearity), and only the denominator layers are compressed. If those
//     are dependent too, the route declines and the caller integrates in K as before.
//   - ok = false is "not handled", never a verdict about elementarity.
//   - CLAUDE.md section 7 override: images of degree above imaginaryCancelMaxDegree and
//     compressions needing more than compressionMaxSymbols symbols decline. The correct version has
//     neither cap; the caps bound the K[v] Euclidean algorithm and the compressed field's parameter
//     count, which drive the cost this file exists to avoid.

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// compressionMaxSymbols caps the number of fresh constants of one compression (see SCOPE AND
// SAFETY: section 7 override).
const compressionMaxSymbols = 8

// compressedConstant is one fresh symbol K_j with its value f_j in K.
type compressedConstant struct {
	name  string
	value *RationalFunc
}

// constantCompressor assigns fresh symbols to the non-rational coefficients of an image (step 2).
type constantCompressor struct {
	k      *kArith
	consts []compressedConstant
	taken  map[string]bool
}

func newConstantCompressor(k *kArith, taken map[string]bool) *constantCompressor {
	t := make(map[string]bool, len(taken))
	for name := range taken {
		t[name] = true
	}
	return &constantCompressor{k: k, taken: t}
}

// coeff returns the compressed form of the K-coefficient c: a rational number unchanged, otherwise
// q*K_j with c = q*f_j. ok = false when the symbol cap is reached or c cannot be canonicalized.
func (cc *constantCompressor) coeff(c *RationalFunc) (*RationalFunc, bool) {
	if c == nil || c.IsZero() {
		return NewRationalZero(), true
	}
	c, err := CanonicalizeRationalFuncInConstantField(c, cc.k.field)
	if err != nil || c == nil {
		return nil, false
	}
	if c.IsZero() {
		return NewRationalZero(), true
	}
	if q, ok := rationalFuncAsRat(c); ok {
		return NewRationalConst(q), true
	}
	for _, kc := range cc.consts {
		ratio, rerr := CanonicalizeRationalFuncInConstantField(c.Mul(kc.value.Inv()), cc.k.field)
		if rerr != nil || ratio == nil {
			continue
		}
		if q, ok := rationalFuncAsRat(ratio); ok && q.Sign() != 0 {
			return compressedSymbolTimes(kc.name, q), true
		}
	}
	if len(cc.consts) >= compressionMaxSymbols {
		return nil, false
	}
	name := freshAffineDescentSymbol(cc.taken)
	cc.consts = append(cc.consts, compressedConstant{name: name, value: c})
	return compressedSymbolTimes(name, big.NewRat(1, 1)), true
}

func compressedSymbolTimes(name string, q *big.Rat) *RationalFunc {
	return NewRationalFunc(NewPolyVar(name).Mul(NewPolyConst(q)), NewPolyConst(big.NewRat(1, 1)))
}

// poly compresses every coefficient of p.
func (cc *constantCompressor) poly(p *PolyOverField, uVar string) (*PolyOverField, bool) {
	out := NewPolyOverFieldZero()
	for e := p.Degree(); e >= 0; e-- {
		c := coeffAtPolyOverField(p, e)
		if c == nil || c.IsZero() {
			continue
		}
		cc2, ok := cc.coeff(c)
		if !ok {
			return nil, false
		}
		out = out.Add(NewPolyOverFieldMonomial(uVar, cc2, e))
	}
	return out, true
}

// independent reports whether the values f_j are PROVED algebraically independent over Q(i)
// (step 3): the Jacobian with respect to the parameters has rank m at an exact rational point.
// false means "not proved".
func (cc *constantCompressor) independent(iVars map[string]bool) bool {
	m := len(cc.consts)
	if m == 0 {
		return true
	}
	paramSet := map[string]bool{}
	for _, kc := range cc.consts {
		for _, p := range []*PolyMV{kc.value.Num, kc.value.Den} {
			for _, v := range collectPolyVariables(p) {
				if !iVars[v] {
					paramSet[v] = true
				}
			}
		}
	}
	params := make([]string, 0, len(paramSet))
	for v := range paramSet {
		params = append(params, v)
	}
	sort.Strings(params)
	if len(params) < m {
		return false
	}
	for try := 0; try < 3; try++ {
		point := compressionSamplePoint(params, try)
		rows := make([][]gaussRat, 0, m)
		for _, kc := range cc.consts {
			row, ok := jacobianRowAt(kc.value, params, point, iVars)
			if !ok {
				rows = nil
				break
			}
			rows = append(rows, row)
		}
		if rows != nil && gaussRatRank(rows) == m {
			return true
		}
	}
	return false
}

// compressionSamplePoint is a deterministic rational point, different for each try.
func compressionSamplePoint(params []string, try int) map[string]*big.Rat {
	primes := []int64{3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97}
	point := make(map[string]*big.Rat, len(params))
	for l, name := range params {
		num := primes[(l+5*try)%len(primes)]
		den := primes[(l+5*try+11)%len(primes)]
		point[name] = big.NewRat(num, den)
	}
	return point
}

// jacobianRowAt evaluates (d f/d p_l)_l at point, f = N/D: (N_l*D - N*D_l)/D^2.
func jacobianRowAt(f *RationalFunc, params []string, point map[string]*big.Rat, iVars map[string]bool) ([]gaussRat, bool) {
	nv, ok := polyMVEvalGaussian(f.Num, point, iVars)
	if !ok {
		return nil, false
	}
	dv, ok := polyMVEvalGaussian(f.Den, point, iVars)
	if !ok || gaussRatIsZero(dv) {
		return nil, false
	}
	d2 := gaussRatMul(dv, dv)
	row := make([]gaussRat, len(params))
	for l, p := range params {
		dn, okN := polyMVEvalGaussian(partialDerivative(f.Num, p), point, iVars)
		dd, okD := polyMVEvalGaussian(partialDerivative(f.Den, p), point, iVars)
		if !okN || !okD {
			return nil, false
		}
		entry, okQ := gaussRatDiv(gaussRatSub(gaussRatMul(dn, dv), gaussRatMul(nv, dd)), d2)
		if !okQ {
			return nil, false
		}
		row[l] = entry
	}
	return row, true
}

// polyMVEvalGaussian evaluates p with every variable of iVars set to sqrt(-1) and every other
// variable to its value in point. ok = false when a variable has no value.
func polyMVEvalGaussian(p *PolyMV, point map[string]*big.Rat, iVars map[string]bool) (gaussRat, bool) {
	zero := gaussRat{new(big.Rat), new(big.Rat)}
	if p == nil || p.IsZero() {
		return zero, true
	}
	if p.Var == "" {
		if p.Const == nil {
			return zero, true
		}
		return gaussRat{new(big.Rat).Set(p.Const), new(big.Rat)}, true
	}
	var x gaussRat
	if iVars[p.Var] {
		x = gaussRat{new(big.Rat), big.NewRat(1, 1)}
	} else if val, ok := point[p.Var]; ok {
		x = gaussRat{new(big.Rat).Set(val), new(big.Rat)}
	} else {
		return gaussRat{}, false
	}
	sum := zero
	for t := p.Head; t != nil; t = t.Next {
		c, ok := polyMVEvalGaussian(t.Coeff, point, iVars)
		if !ok {
			return gaussRat{}, false
		}
		pw, ok := gaussRatPowInt(x, int64(t.Exp))
		if !ok {
			return gaussRat{}, false
		}
		sum = gaussRatAdd(sum, gaussRatMul(c, pw))
	}
	return sum, true
}

// gaussRatRank is the rank of a matrix over Q(i) (Gaussian elimination; the rows are modified).
func gaussRatRank(rows [][]gaussRat) int {
	if len(rows) == 0 {
		return 0
	}
	cols := len(rows[0])
	rank := 0
	for col := 0; col < cols && rank < len(rows); col++ {
		pivot := -1
		for r := rank; r < len(rows); r++ {
			if !gaussRatIsZero(rows[r][col]) {
				pivot = r
				break
			}
		}
		if pivot < 0 {
			continue
		}
		rows[rank], rows[pivot] = rows[pivot], rows[rank]
		for r := rank + 1; r < len(rows); r++ {
			if gaussRatIsZero(rows[r][col]) {
				continue
			}
			factor, _ := gaussRatDiv(rows[r][col], rows[rank][col])
			for c := col; c < cols; c++ {
				rows[r][c] = gaussRatSub(rows[r][c], gaussRatMul(factor, rows[rank][c]))
			}
		}
		rank++
	}
	return rank
}

// imaginaryUnitConstantNames returns the names under which the field's only algebraic constant,
// sqrt(-1), appears; ok = false when the field has another algebraic constant (or none).
func imaginaryUnitConstantNames(field *DifferentialField) (map[string]bool, bool) {
	if field == nil || field.ConstField == nil || len(field.ConstField.AlgebraicConstants) == 0 {
		return nil, false
	}
	for _, ac := range field.ConstField.AlgebraicConstants {
		if ac == nil || ac.MinimalPoly == nil || !polyMVIsXSquaredPlusOne(ac.MinimalPoly) {
			return nil, false
		}
	}
	return constantFieldAlgebraicVariables(field), true
}

// integrateRationalImageByConstantCompression integrates fNum/fDen (polynomials in uVar over the
// field's K = Q(i)(params)) by steps 1-5 of the header. The answer is printed with the field's
// internal constant names (the caller applies its display substitutions). ok = false is "not
// handled".
func integrateRationalImageByConstantCompression(fNum, fDen *PolyOverField, field *DifferentialField, uVar string) (string, bool) {
	if field == nil || uVar == "" || fNum == nil || fDen == nil || fNum.IsZero() || fDen.Degree() < 1 ||
		fDen.Var != uVar || (fNum.Var != "" && fNum.Var != uVar) ||
		fDen.Degree() > imaginaryCancelMaxDegree || fNum.Degree() > imaginaryCancelMaxDegree {
		return "", false
	}
	iVars, ok := imaginaryUnitConstantNames(field)
	if !ok {
		return "", false
	}
	k := newKArith(field, uVar)
	if k == nil {
		return "", false
	}
	num, err := k.canon(fNum)
	if err != nil {
		return "", false
	}
	den, err := k.canon(fDen)
	if err != nil || den.Degree() < 1 {
		return "", false
	}
	// Step 1: monic denominator, proper part, squarefree layers. Lowest terms are NOT taken in K: a gcd
	// in K[v] over Q(i)(a, c) took 10 s on (v^5+1)/((v-i*a)^2*(v+c)). A gcd is unchanged by a field
	// extension, so the gcd of the compressed numerator and denominator in Q(K)[v] is mapped by phi to
	// the gcd in K[v], and the exact core cancels it in the compressed field, where it is cheap.
	num, den, ok = k.monicFraction(num, den)
	if !ok || den.Degree() < 1 {
		return "", false
	}
	quo, rem, err := k.divmod(num, den)
	if err != nil || rem.IsZero() {
		return "", false
	}
	layers, err := k.squarefreeLayers(den)
	if err != nil || len(layers) == 0 {
		return "", false
	}
	s0, c, err := k.monic(rem)
	if err != nil {
		return "", false
	}

	taken := map[string]bool{uVar: true}
	for _, p := range []*PolyOverField{num, den} {
		for e := p.Degree(); e >= 0; e-- {
			if co := coeffAtPolyOverField(p, e); co != nil {
				for _, part := range []*PolyMV{co.Num, co.Den} {
					for _, v := range collectPolyVariables(part) {
						taken[v] = true
						taken[strings.ToLower(v)] = true
					}
				}
			}
		}
	}

	var proper string
	// Steps 2-3 with the numerator compressed too.
	cc := newConstantCompressor(k, taken)
	if bases, bOK := compressLayerBases(cc, layers, uVar); bOK {
		if s0c, sOK := cc.poly(s0, uVar); sOK && cc.independent(iVars) {
			text, tOK := integrateCompressedLayers(s0c, bases, layers, cc, uVar)
			if !tOK {
				return "", false
			}
			proper = "(" + c.String() + ")*(" + text + ")"
		}
	}
	if proper == "" {
		// The numerator's monomials as multipliers; only the layers compressed.
		cc = newConstantCompressor(k, taken)
		bases, bOK := compressLayerBases(cc, layers, uVar)
		if !bOK || !cc.independent(iVars) {
			return "", false
		}
		var parts []string
		for e := rem.Degree(); e >= 0; e-- {
			ce := coeffAtPolyOverField(rem, e)
			if ce == nil || ce.IsZero() {
				continue
			}
			text, tOK := integrateCompressedLayers(NewPolyOverFieldMonomial(uVar, NewRationalOne(), e), bases, layers, cc, uVar)
			if !tOK {
				return "", false
			}
			parts = append(parts, "("+ce.String()+")*("+text+")")
		}
		if len(parts) == 0 {
			return "", false
		}
		proper = strings.Join(parts, " + ")
	}
	terms := []string{proper}
	for e := quo.Degree(); e >= 0; e-- {
		qe := coeffAtPolyOverField(quo, e)
		if qe == nil || qe.IsZero() {
			continue
		}
		terms = append(terms, fmt.Sprintf("(%s)*%s^%d/%d", qe.String(), uVar, e+1, e+1))
	}
	return strings.Join(terms, " + "), true
}

// compressLayerBases compresses the monic layer bases D_k.
func compressLayerBases(cc *constantCompressor, layers []kSquarefreeLayer, uVar string) ([]*PolyOverField, bool) {
	bases := make([]*PolyOverField, len(layers))
	for idx, l := range layers {
		b, ok := cc.poly(l.base, uVar)
		if !ok {
			return nil, false
		}
		bases[idx] = b
	}
	return bases, true
}

// integrateCompressedLayers integrates numC / prod bases[k]^mult_k over Q(K)(v) piece by piece
// (step 4), certifies every piece there, and applies phi to the printed sum (step 5).
func integrateCompressedLayers(numC *PolyOverField, bases []*PolyOverField, layers []kSquarefreeLayer, cc *constantCompressor, uVar string) (string, bool) {
	names := make([]string, len(cc.consts))
	for j, kc := range cc.consts {
		names[j] = kc.name
	}
	builder := NewFieldBuilderWithParams(uVar, names)
	if builder == nil || builder.Field == nil {
		return "", false
	}
	field := builder.Field
	mults := make([]int, len(layers))
	for idx, l := range layers {
		mults[idx] = l.mult
	}
	type piece struct{ num, den *PolyOverField }
	var pieces []piece
	if len(bases) == 1 {
		den, err := polyPow(bases[0], mults[0])
		if err != nil {
			return "", false
		}
		pieces = append(pieces, piece{num: numC, den: den})
	} else {
		pf, err := PartialFraction(numC, bases, mults)
		if err != nil || pf == nil || (pf.PolynomialPart != nil && !pf.PolynomialPart.IsZero()) || len(pf.Terms) != len(bases) {
			return "", false
		}
		for idx, term := range pf.Terms {
			// a_k = sum_j N_j * D_k^(k-j), so that sum_j N_j / D_k^j = a_k / D_k^k.
			ak := NewPolyOverFieldZero()
			for j, nj := range term.Numerators {
				if nj == nil || nj.IsZero() {
					continue
				}
				pw, err := polyPow(bases[idx], mults[idx]-(j+1))
				if err != nil {
					return "", false
				}
				ak = ak.Add(nj.Mul(pw))
			}
			if ak.IsZero() {
				continue
			}
			den, err := polyPow(bases[idx], mults[idx])
			if err != nil {
				return "", false
			}
			pieces = append(pieces, piece{num: ak, den: den})
		}
	}
	if len(pieces) == 0 {
		return "", false
	}
	texts := make([]string, 0, len(pieces))
	for _, p := range pieces {
		res, err := Integrate(p.num, p.den, field)
		if err != nil || res == nil || !res.IsElementary ||
			(res.NonElementaryPart != nil && !res.NonElementaryPart.IsZero()) {
			return "", false
		}
		vNum, vDen, vField := verificationInputsFor(res, p.num, p.den, field) // Ferratica-4u8xt
		if vr := VerifyIntegrationResult(res, vNum, vDen, vField, nil); vr == nil || !vr.Certifies() {
			return "", false
		}
		out := strings.TrimSpace(FormatIntegrationResult(res, uVar))
		if out == "" || isNonElementaryOutputString(out) || strings.Contains(out, "sqrt") || strings.Contains(out, "^(") {
			return "", false
		}
		texts = append(texts, "("+out+")")
	}
	text := strings.Join(texts, " + ")
	for _, kc := range cc.consts {
		var ok bool
		if text, ok = substituteFreshPrimitiveVariable(text, kc.name, kc.value.String()); !ok {
			return "", false
		}
	}
	return text, true
}
