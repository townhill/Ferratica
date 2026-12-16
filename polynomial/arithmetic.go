package polynomial

import (
	"fmt"
	"math/big"
)

// ---
// Part 4: Public-to-Dense Converters
// ---

// polyMVToDense converts a public, recursive PolyMV back into the internal densePoly
// representation. Generic arithmetic is exact: nil denotes the zero polynomial only,
// never an unrelated GCD timeout.
func polyMVToDense(p *PolyMV) densePoly {
	dense, _ := polyMVToDenseWithGCDContext(nil, p)
	return dense
}

// polyMVToDenseWithGCDContext is the explicitly bounded conversion used only by one
// owning primitive remainder sequence. The bool distinguishes budget exhaustion from
// the exact zero polynomial, so callers cannot accidentally turn a timeout into zero.
func polyMVToDenseWithGCDContext(ctx *polyMVGCDContext, p *PolyMV) (densePoly, bool) {
	if ctx == nil {
		return polyMVToDenseDirect(p), true
	}
	res := make(densePoly)
	exponents := make(map[string]int)
	if !flattenPolyMVIntoDenseWithGCDContext(ctx, p, exponents, res) {
		return nil, false
	}
	// Charge the materialized output once. The former implementation charged and
	// allocated a multiply-plus-clone sequence at every recursive term; after the
	// single-pass conversion those temporary operations no longer exist, so retaining
	// their quadratic charge would no longer measure performed work.
	if !ctx.charge(len(res)) {
		return nil, false
	}
	if len(res) == 0 {
		return nil, true
	}
	return res, true
}

func flattenPolyMVIntoDenseWithGCDContext(ctx *polyMVGCDContext, p *PolyMV, exponents map[string]int, dst densePoly) bool {
	if !ctx.charge(1) {
		return false
	}
	if p == nil || p.IsZero() {
		return true
	}
	if p.Const != nil {
		if !ratWithinGCDCoefficientHeight(p.Const) {
			return false
		}
		key := encodeMonomial(exponents)
		densePolyAddCoefficient(dst, key, p.Const)
		return len(dst) <= maxBoundedDenseTerms && ratWithinGCDCoefficientHeight(dst[key])
	}
	if p.Var == "" || p.Head == nil {
		return true
	}

	previous, hadPrevious := exponents[p.Var]
	termsProcessed := 0
	const maxBoundedTerms = 20000
	for term := p.Head; term != nil; term = term.Next {
		termsProcessed++
		if termsProcessed > maxBoundedTerms || !ctx.charge(1) {
			return false
		}
		power := previous + term.Exp
		if power == 0 {
			delete(exponents, p.Var)
		} else {
			exponents[p.Var] = power
		}
		if !flattenPolyMVIntoDenseWithGCDContext(ctx, term.Coeff, exponents, dst) {
			return false
		}
	}
	if hadPrevious {
		exponents[p.Var] = previous
	} else {
		delete(exponents, p.Var)
	}
	return true
}

// polyMVToDenseDirect flattens a recursive PolyMV into one dense coefficient map in a
// single traversal. The older conversion assembled a temporary dense polynomial for every
// recursive coefficient, multiplied it by a one-term monomial, and then cloned the whole
// accumulated result before adding that term. Apart from being unnecessary, that made a
// conversion allocate quadratically in the number of terms.
//
// Keep the context-aware conversion above on its existing, explicitly charged path: its
// intermediate operation counts are part of the structural GCD budget. Generic arithmetic has
// no such budget contract and can use the direct exact conversion.
func polyMVToDenseDirect(p *PolyMV) densePoly {
	if p == nil || p.IsZero() {
		return nil
	}

	res := make(densePoly)
	exponents := make(map[string]int)
	flattenPolyMVIntoDense(p, exponents, res)
	if len(res) == 0 {
		return nil
	}
	return res
}

func flattenPolyMVIntoDense(p *PolyMV, exponents map[string]int, dst densePoly) {
	if p == nil || p.IsZero() {
		return
	}
	if p.Const != nil {
		key := encodeMonomial(exponents)
		densePolyAddCoefficient(dst, key, p.Const)
		return
	}
	if p.Var == "" || p.Head == nil {
		return
	}

	previous, hadPrevious := exponents[p.Var]
	for term := p.Head; term != nil; term = term.Next {
		power := previous + term.Exp
		if power == 0 {
			delete(exponents, p.Var)
		} else {
			exponents[p.Var] = power
		}
		flattenPolyMVIntoDense(term.Coeff, exponents, dst)
	}
	if hadPrevious {
		exponents[p.Var] = previous
	} else {
		delete(exponents, p.Var)
	}
}

// rationalFuncToDense converts a public RationalFunc back into the
// internal denseRational representation.
func rationalFuncToDense(r *RationalFunc) denseRational {
	if r.IsZero() {
		return denseRationalZero()
	}
	num := polyMVToDense(r.Num)
	den := polyMVToDense(r.Den)
	return normalizeDenseRational(num, den)
}

// toDenseInternal converts a public PolyOverField back into the
// internal fieldPoly representation.
func (p *PolyOverField) toDenseInternal() *fieldPoly {
	if p.IsZero() {
		return fieldPolyZero()
	}

	fp := newFieldPoly()
	if p.Const != nil && !p.Const.IsZero() {
		fp.terms[0] = rationalFuncToDense(p.Const)
	}

	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff.IsZero() {
			continue
		}
		fp.terms[t.Exp] = rationalFuncToDense(t.Coeff)
	}
	return fp
}

// ---
// Part 5: Public Arithmetic Methods
// ---

// --- PolyMV Arithmetic ---

// Neg returns -p.
func (p *PolyMV) Neg() *PolyMV {
	pDense := polyMVToDense(p)
	negDense := densePolyNeg(pDense)
	return densePolyToPolyMV(negDense)
}

// Add returns p + q.
func (p *PolyMV) Add(q *PolyMV) *PolyMV {
	pDense := polyMVToDense(p)
	qDense := polyMVToDense(q)
	sumDense := densePolyAdd(pDense, qDense)
	return densePolyToPolyMV(sumDense)
}

// Sub returns p - q.
func (p *PolyMV) Sub(q *PolyMV) *PolyMV {
	pDense := polyMVToDense(p)
	qDense := polyMVToDense(q)
	subDense := densePolySub(pDense, qDense)
	return densePolyToPolyMV(subDense)
}

// Mul returns p * q.
func (p *PolyMV) Mul(q *PolyMV) *PolyMV {
	// Constant times constant is by far the most common shape on the integration
	// paths, and the dense round trip below costs four map allocations plus monomial
	// key encoding to multiply two rationals. Measured with the 13lz cost profiler on
	// (x^3+2*x)/(x^2+1)^2: of 2595 densePolyMul calls the total Cartesian work was
	// 2958, i.e. nearly every call multiplied one term by one term, and the three
	// most-repeated argument pairs were 1*1, 1*2 and 1*(-1).
	//
	// Var == "" with Const set is exactly the constant representation (see PolyMV),
	// and the product of two constants is a constant, so this is the same value by a
	// shorter route, not an approximation.
	if p != nil && q != nil && p.Const != nil && q.Const != nil {
		return NewPolyConst(new(big.Rat).Mul(p.Const, q.Const))
	}

	pDense := polyMVToDense(p)
	qDense := polyMVToDense(q)
	mulDense := densePolyMul(pDense, qDense)
	return densePolyToPolyMV(mulDense)
}

func polyMVAddWithGCDContext(ctx *polyMVGCDContext, p, q *PolyMV) (*PolyMV, bool) {
	pDense, ok := polyMVToDenseWithGCDContext(ctx, p)
	if !ok {
		return nil, false
	}
	qDense, ok := polyMVToDenseWithGCDContext(ctx, q)
	if !ok {
		return nil, false
	}
	sumDense, ok := densePolyAddWithGCDContext(ctx, pDense, qDense)
	if !ok {
		return nil, false
	}
	return densePolyToPolyMV(sumDense), true
}

func polyMVSubWithGCDContext(ctx *polyMVGCDContext, p, q *PolyMV) (*PolyMV, bool) {
	pDense, ok := polyMVToDenseWithGCDContext(ctx, p)
	if !ok {
		return nil, false
	}
	qDense, ok := polyMVToDenseWithGCDContext(ctx, q)
	if !ok {
		return nil, false
	}
	negDense, ok := densePolyNegWithGCDContext(ctx, qDense)
	if !ok {
		return nil, false
	}
	diffDense, ok := densePolyAddWithGCDContext(ctx, pDense, negDense)
	if !ok {
		return nil, false
	}
	return densePolyToPolyMV(diffDense), true
}

func polyMVMulWithGCDContext(ctx *polyMVGCDContext, p, q *PolyMV) (*PolyMV, bool) {
	if ctx == nil {
		return p.Mul(q), true
	}
	pDense, ok := polyMVToDenseWithGCDContext(ctx, p)
	if !ok {
		return nil, false
	}
	qDense, ok := polyMVToDenseWithGCDContext(ctx, q)
	if !ok {
		return nil, false
	}
	mulDense, ok := densePolyMulWithGCDContext(ctx, pDense, qDense)
	if !ok {
		return nil, false
	}
	if ctx.exhausted() || !ctx.charge(len(mulDense)) {
		return nil, false
	}
	return densePolyToPolyMV(mulDense), true
}

func densePolyAddWithGCDContext(ctx *polyMVGCDContext, a, b densePoly) (densePoly, bool) {
	if ctx == nil {
		return densePolyAdd(a, b), true
	}
	if len(a) > maxBoundedDenseTerms || len(b) > maxBoundedDenseTerms ||
		!densePolyWithinGCDCoefficientHeight(a) || !densePolyWithinGCDCoefficientHeight(b) ||
		!ctx.charge(len(a)+len(b)) {
		return nil, false
	}
	if len(a) == 0 {
		return densePolyClone(b), true
	}
	if len(b) == 0 {
		return densePolyClone(a), true
	}
	res := densePolyClone(a)
	for key, coeff := range b {
		res = densePolyAddCoefficient(res, key, coeff)
		if !ratWithinGCDCoefficientHeight(res[key]) {
			return nil, false
		}
	}
	if len(res) > maxBoundedDenseTerms {
		return nil, false
	}
	return res, true
}

func densePolyNegWithGCDContext(ctx *polyMVGCDContext, p densePoly) (densePoly, bool) {
	if ctx == nil {
		return densePolyNeg(p), true
	}
	if len(p) > maxBoundedDenseTerms || !densePolyWithinGCDCoefficientHeight(p) || !ctx.charge(len(p)) {
		return nil, false
	}
	if len(p) == 0 {
		return nil, true
	}
	res := make(densePoly, len(p))
	for key, coeff := range p {
		res[key] = new(big.Rat).Neg(new(big.Rat).Set(coeff))
	}
	return res, true
}

func densePolyMulWithGCDContext(ctx *polyMVGCDContext, a, b densePoly) (densePoly, bool) {
	if ctx == nil {
		return densePolyMul(a, b), true
	}
	if len(a) == 0 || len(b) == 0 {
		return nil, true
	}
	// Charge the exact Cartesian product before entering it. This replaces the old
	// elapsed-time checks with a deterministic bound on the multiplication itself.
	if len(a) > maxBoundedDenseTerms || len(b) > maxBoundedDenseTerms ||
		!densePolyWithinGCDCoefficientHeight(a) || !densePolyWithinGCDCoefficientHeight(b) ||
		len(a) > maxGCDTotalWork/len(b) || !ctx.charge(len(a)*len(b)) {
		return nil, false
	}

	costProfileDenseMul("densePolyMulWithGCDContext", a, b)

	res := make(densePoly)
	for keyA, coeffA := range a {
		for keyB, coeffB := range b {
			encoded := multiplyMonomialKeys(keyA, keyB)
			prod := new(big.Rat).Mul(coeffA, coeffB)
			if !ratWithinGCDCoefficientHeight(prod) {
				return nil, false
			}
			res = densePolyAddCoefficient(res, encoded, prod)
			if len(res) > maxBoundedDenseTerms || !ratWithinGCDCoefficientHeight(res[encoded]) {
				return nil, false
			}
		}
	}
	return res, true
}

func ratWithinGCDCoefficientHeight(r *big.Rat) bool {
	return r == nil || (r.Num().BitLen() <= maxGCDCoefficientBits && r.Denom().BitLen() <= maxGCDCoefficientBits)
}

func densePolyWithinGCDCoefficientHeight(p densePoly) bool {
	for _, coeff := range p {
		if !ratWithinGCDCoefficientHeight(coeff) {
			return false
		}
	}
	return true
}

func densePolySub(a, b densePoly) densePoly {
	if len(b) == 0 {
		return densePolyClone(a)
	}
	return densePolyAdd(a, densePolyNeg(b))
}

// --- RationalFunc Arithmetic ---

// Neg returns -r.
func (r *RationalFunc) Neg() *RationalFunc {
	if r == nil || r.IsZero() {
		return rationalZero
	}
	return NewRationalFunc(r.Num.Neg(), r.Den)
}

// Add returns r + s.
func (r *RationalFunc) Add(s *RationalFunc) *RationalFunc {
	if r == nil || r.IsZero() {
		return s
	}
	if s == nil || s.IsZero() {
		return r
	}
	// Preserve an existing common denominator instead of cross multiplying it.
	//
	// This is not merely a display optimization: coefficients in algebraic-function
	// arithmetic frequently share the same norm denominator. Replacing
	//
	//	a/d + b/d
	//
	// by (ad+bd)/d² creates a removable factor d that basic arithmetic does not cancel.
	// Repeated polynomial multiplication then squares that denominator at every addition.
	// The canonical PolyMV representation makes this exact structural comparison cheap.
	if polyMVEqual(r.Den, s.Den) {
		return NewRationalFunc(r.Num.Add(s.Num), r.Den)
	}
	// Henrici's rule (Knuth, TAOCP 4.5.1): with g = gcd(r.Den, s.Den) the sum is
	// (r.Num·(s.Den/g) + s.Num·(r.Den/g)) / ((r.Den/g)·s.Den), whose only possible common factor
	// divides g. The plain cross multiplication below carries the whole g² into the denominator
	// and leaves the gcd of the enlarged pair to NewRationalFunc.
	if !r.Den.IsConstant() && !s.Den.IsConstant() {
		if g := PolyMVGCD(r.Den, s.Den); g != nil && !g.IsZero() && !g.IsConstant() {
			rdq, errR := PolyMVExactDiv(r.Den, g)
			sdq, errS := PolyMVExactDiv(s.Den, g)
			if errR == nil && errS == nil && rdq != nil && sdq != nil {
				num := r.Num.Mul(sdq).Add(s.Num.Mul(rdq))
				den := rdq.Mul(s.Den)
				return NewRationalFunc(num, den)
			}
		}
	}
	left := r.Num.Mul(s.Den)
	right := s.Num.Mul(r.Den)
	num := left.Add(right)
	den := r.Den.Mul(s.Den)
	return NewRationalFunc(num, den)
}

// Sub returns r - s.
func (r *RationalFunc) Sub(s *RationalFunc) *RationalFunc {
	if s == nil || s.IsZero() {
		return r
	}
	return r.Add(s.Neg())
}

// Mul returns r * s.
func (r *RationalFunc) Mul(s *RationalFunc) *RationalFunc {
	if r == nil || r.IsZero() || s == nil || s.IsZero() {
		return rationalZero
	}
	rn, rd, sn, sd := r.Num, r.Den, s.Num, s.Den
	if (rd != nil && !rd.IsConstant()) || (sd != nil && !sd.IsConstant()) {
		// Henrici's rule: cancel gcd(rn, sd) and gcd(sn, rd) on the small operands first, so the
		// gcd NewRationalFunc still takes on the product is (for reduced inputs) a coprime check
		// rather than a reduction of doubled degrees. See denseRationalCrossCancel.
		rn, sd = polyMVCrossCancel(rn, sd)
		sn, rd = polyMVCrossCancel(sn, rd)
	}
	num := rn.Mul(sn)
	den := rd.Mul(sd)
	return NewRationalFunc(num, den)
}

// polyMVCrossCancel returns (n/g, d/g) for g = gcd(n, d), or (n, d) when nothing cancels.
func polyMVCrossCancel(n, d *PolyMV) (*PolyMV, *PolyMV) {
	if n == nil || d == nil || n.IsZero() || n.IsConstant() || d.IsConstant() {
		return n, d
	}
	g := PolyMVGCD(n, d)
	if g == nil || g.IsZero() || g.IsConstant() {
		return n, d
	}
	nq, errN := PolyMVExactDiv(n, g)
	dq, errD := PolyMVExactDiv(d, g)
	if errN != nil || errD != nil || nq == nil || dq == nil {
		return n, d
	}
	return nq, dq
}

// Inv returns 1/r.
func (r *RationalFunc) Inv() *RationalFunc {
	if r == nil || r.IsZero() {
		panic("rational: inverse of zero")
	}
	return NewRationalFunc(r.Den, r.Num)
}

// Div returns r / s.
func (r *RationalFunc) Div(s *RationalFunc) *RationalFunc {
	if s == nil || s.IsZero() {
		panic("rational: division by zero")
	}
	return r.Mul(s.Inv())
}

// InvSafe returns 1/r, or an error if r is zero.
// Use this at entry points where zero-division may result from user input.
func (r *RationalFunc) InvSafe() (*RationalFunc, error) {
	if r == nil || r.IsZero() {
		return nil, fmt.Errorf("rational: inverse of zero")
	}
	return NewRationalFunc(r.Den, r.Num), nil
}

// DivSafe returns r / s, or an error if s is zero.
// Use this at entry points where zero-division may result from user input.
func (r *RationalFunc) DivSafe(s *RationalFunc) (*RationalFunc, error) {
	if s == nil || s.IsZero() {
		return nil, fmt.Errorf("rational: division by zero")
	}
	return r.Mul(s.Inv()), nil
}

// --- PolyOverField Arithmetic ---

// Neg returns -p.
func (p *PolyOverField) Neg() *PolyOverField {
	p = normalizePolyOverFieldInput(p)
	pDense := p.toDense()
	negDense := fieldPolyScale(pDense, denseRationalNegOne())
	// Error is impossible for Neg
	res, _ := negDense.toPolyOverField(p.Var)
	return res
}

// Add returns p + q. It panics if p and q are non-constant polynomials in different
// variables (see resolveFieldVar).
func (p *PolyOverField) Add(q *PolyOverField) *PolyOverField {
	p = normalizePolyOverFieldInput(p)
	q = normalizePolyOverFieldInput(q)
	if p.IsZero() {
		return q
	}
	if q.IsZero() {
		return p
	}
	varName := resolveFieldVar(p, q)
	pDense := p.toDense()
	qDense := q.toDense()
	sumDense := fieldPolyAdd(pDense, qDense)
	res, _ := sumDense.toPolyOverField(varName)
	return res
}

// Sub returns p - q. It panics if p and q are non-constant polynomials in different
// variables (see resolveFieldVar).
func (p *PolyOverField) Sub(q *PolyOverField) *PolyOverField {
	p = normalizePolyOverFieldInput(p)
	q = normalizePolyOverFieldInput(q)
	if q.IsZero() {
		return p
	}
	varName := resolveFieldVar(p, q)
	pDense := p.toDense()
	qDense := q.toDense()
	subDense := fieldPolySub(pDense, qDense)
	res, _ := subDense.toPolyOverField(varName)
	return res
}

// Mul returns p * q. It panics if p and q are non-constant polynomials in different
// variables (see resolveFieldVar).
func (p *PolyOverField) Mul(q *PolyOverField) *PolyOverField {
	p = normalizePolyOverFieldInput(p)
	q = normalizePolyOverFieldInput(q)
	if p.IsZero() || q.IsZero() {
		return polyOverFieldZero
	}
	varName := resolveFieldVar(p, q)
	pDense := p.toDense()
	qDense := q.toDense()
	mulDense := fieldPolyMul(pDense, qDense)
	res, _ := mulDense.toPolyOverField(varName)
	return res
}

func normalizePolyOverFieldInput(p *PolyOverField) *PolyOverField {
	if p == nil || p.IsZero() {
		return polyOverFieldZero
	}
	// Canonicalize constant polynomials: if there are no positive-degree terms,
	// the variable name must be empty and the value must live in Const.
	if p.Head == nil {
		if p.Const == nil || p.Const.IsZero() {
			return polyOverFieldZero
		}
		if p.Var != "" {
			return NewPolyOverFieldConst(p.Const)
		}
	}
	return p
}

// resolveFieldVarErr resolves the field variable when combining two polynomials,
// returning an error if they have incompatible variables.
func resolveFieldVarErr(p, q *PolyOverField) (string, error) {
	if p.Var == "" {
		return q.Var, nil
	}
	if q.Var == "" || q.Var == p.Var {
		return p.Var, nil
	}
	return "", fmt.Errorf("polynomial: incompatible field variables %q and %q", p.Var, q.Var)
}

// resolveFieldVar resolves the field variable when combining two polynomials.
// It panics with a descriptive error if the variables are incompatible.
// For error-returning functions, use resolveFieldVarErr instead.
//
// Add, Sub and Mul normalize both operands first, so a constant carries Var "" and always
// resolves; a mismatch here means two genuine polynomials in different variables. The sum,
// difference or product of x and y is not a polynomial in either, and answering as if y were x
// (x+y = 2x, x-y = 0, x*y = x^2) is a wrong value that no caller can detect, so it is refused
// loudly rather than papered over (Ferratica-suq03).
func resolveFieldVar(p, q *PolyOverField) string {
	v, err := resolveFieldVarErr(p, q)
	if err != nil {
		panic(err.Error())
	}
	return v
}

// PolyLCM computes the least common multiple of two polynomials over the field.
// It uses the identity: lcm(a, b) = (a * b) / gcd(a, b).
// If both a and b are zero, returns zero.
// If one is zero, returns the other (lcm(0, b) = b by convention for monic normalization).
func PolyLCM(a, b *PolyOverField) (*PolyOverField, error) {
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)

	// Handle zero cases
	if a.IsZero() && b.IsZero() {
		return NewPolyOverFieldZero(), nil
	}
	if a.IsZero() {
		return b, nil
	}
	if b.IsZero() {
		return a, nil
	}

	// Compute gcd(a, b)
	g, err := PolyGCD(a, b)
	if err != nil {
		return nil, err
	}

	// If gcd is zero (shouldn't happen with non-zero inputs), return a * b
	if g.IsZero() {
		return a.Mul(b), nil
	}

	// lcm = (a * b) / gcd
	// To avoid large intermediate results, compute (a / gcd) * b
	quotient, rem, err := PolyDivide(a, g)
	if err != nil {
		return nil, err
	}
	if !rem.IsZero() {
		// This shouldn't happen if gcd divides a
		return nil, fmt.Errorf("PolyLCM: gcd does not divide a")
	}

	return quotient.Mul(b), nil
}

// PolyLCMList computes the LCM of a list of polynomials.
// Returns 1 (constant polynomial) for an empty list.
func PolyLCMList(polys []*PolyOverField) (*PolyOverField, error) {
	if len(polys) == 0 {
		return NewPolyOverFieldConst(NewRationalOne()), nil
	}

	result := polys[0]
	for i := 1; i < len(polys); i++ {
		var err error
		result, err = PolyLCM(result, polys[i])
		if err != nil {
			return nil, err
		}
	}
	return result, nil
}
