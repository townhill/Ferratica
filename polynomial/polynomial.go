package polynomial

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"sort"
	"strconv"
	"strings"
	"sync"

	"ferratica/ast"
)

// ---
// PART 1: The Base Polynomial (PolyMV)
// This represents a standard multivariate polynomial, P(x, y, ...).
// It is the building block for numerators and denominators.
// ---

// PolyMV represents a multivariate polynomial in a recursive, canonical form.
//
// Invariants:
//   - Canonical Zero: Var == "", Head == nil, Const == nil.
//     (This is the *only* representation for zero).
//   - Constant: Var == "", Head == nil, Const != nil.
//     (Guaranteed by constructor that Const.Sign() != 0).
//   - Non-constant: Var != "", Const == nil, Head != nil.
//   - Terms in Head are strictly sorted by Exp descending.
//   - Coefficients (TermMV.Coeff) are themselves canonical PolyMV values.
//   - No TermMV has a zero coefficient (Coeff must not be the Canonical Zero).
//   - No two terms share the same Exp.
type PolyMV struct {
	Var   string   // The main variable (e.g., "x"); empty means this is a constant
	Head  *TermMV  // Linked list of terms (nil for constants)
	Const *big.Rat // If non-nil and Var == "", represents a constant rational
}

// TermMV represents a single monomial for PolyMV: Coeff * Var^Exp.
type TermMV struct {
	Coeff *PolyMV // The coefficient, which is another PolyMV
	Exp   int
	Next  *TermMV
}

// ---
// PART 2: The Rational Function (Coefficient Type)
// This represents a single coefficient as a ratio P/Q.
// ---

// RationalFunc represents a rational function P/Q, where P (Num)
// and Q (Den) are polynomials (PolyMV).
//
// Invariants:
//   - Den is never the zero polynomial.
//   - Canonical Zero: Num is the canonical zero PolyMV and Den is the
//     canonical "one" PolyMV.
//   - Canonical One: Num and Den are both the canonical "one" PolyMV.
//   - Optionally: Den is normalised and Num/Den are reduced by gcd.
//     (This is NOT implemented by the basic constructor).
type RationalFunc struct {
	Num *PolyMV // Numerator
	Den *PolyMV // Denominator (invariant: must not be the zero polynomial)

	// reduced marks a result of NewRationalFunc whose gcd was decided: Simplify returns it as it is, because
	// another gcd could only find 1 again (Ferratica-ugvx). Num and Den are never changed after
	// construction. A fraction assembled by hand is not marked, not even by Simplify: numeric content can be
	// left that only NewRationalFunc or a second Simplify clears.
	reduced bool
}

// ---
// PART 3: The Top-Level Polynomial
// This represents a polynomial in one variable (e.g., "t") whose
// coefficients are RationalFuncs.
// ---

// PolyOverField represents a polynomial in one variable (Var, e.g., "t")
// whose coefficients are rational functions.
//
// Invariants:
// - Var is the main variable (e.g., "t"). If empty, it's a constant.
// - Const *always* holds the coefficient for Exp == 0.
// - Head contains terms with Exp > 0, strictly sorted by Exp descending.
// - No TermOverField has a zero coefficient.
// - Canonical Zero: Var == "", Head == nil, Const is Canonical Zero RationalFunc.
type PolyOverField struct {
	Var   string
	Head  *TermOverField
	Const *RationalFunc // The constant term (t^0)
}

// TermOverField represents a single monomial: Coeff * Var^Exp.
type TermOverField struct {
	Coeff *RationalFunc // The coefficient is a P/Q rational function
	Exp   int
	Next  *TermOverField
}

// toDense converts a PolyOverField to its internal fieldPoly representation.
// This is a thin wrapper around the unexported method used for testing helpers.
func (p *PolyOverField) toDense() *fieldPoly {
	return p.toDenseInternal()
}

// ToPolyMVOK converts a PolyOverField to a PolyMV without panicking.
//
// It returns (poly, true) when every coefficient — the constant term and each
// term in the field variable — is a genuine polynomial (constant denominator),
// in which case denominators are preserved exactly via coefficient scaling. It
// returns (nil, false) when any coefficient is a non-polynomial rational function
// (non-constant denominator): a PolyMV cannot represent rational-function
// coefficients, so the conversion is impossible.
//
// Unlike ToPolyMV it never panics and never silently drops a denominator. Callers
// that may receive parametric/rational-function coefficients should use this and
// decline gracefully on false, or — when a rational result is acceptable — use
// PolyOverFieldToRationalFuncMultivariate, which clears coefficient denominators.
func (p *PolyOverField) ToPolyMVOK() (*PolyMV, bool) {
	if p == nil || p.IsZero() {
		return NewPolyZero(), true
	}

	res := NewPolyZero()

	// Add constant term.
	if p.Const != nil && !p.Const.IsZero() {
		constPoly, ok := rationalFuncAsPolyMVForToPolyMV(p.Const)
		if !ok {
			return nil, false
		}
		res = res.Add(constPoly)
	}

	// If there are no non-constant terms, we're done.
	if p.Head == nil {
		return res, true
	}

	// Only create the variable if we have non-constant terms and a valid name.
	if p.Var == "" {
		// This shouldn't happen for well-formed non-constant polynomials,
		// but handle it gracefully by returning just the constant part.
		return res, true
	}

	// Add terms.
	x := NewPolyVar(p.Var)
	for t := p.Head; t != nil; t = t.Next {
		// Term: coeff * x^exp
		termPoly := NewPolyConst(big.NewRat(1, 1))
		for k := 0; k < t.Exp; k++ {
			termPoly = termPoly.Mul(x)
		}

		coeffPoly, ok := rationalFuncAsPolyMVForToPolyMV(t.Coeff)
		if !ok {
			return nil, false
		}
		termPoly = termPoly.Mul(coeffPoly)
		res = res.Add(termPoly)
	}
	return res, true
}

// ToPolyMV converts a PolyOverField to a PolyMV.
//
// Exact conversion is only possible when every coefficient denominator is
// constant; in that case denominators are preserved via coefficient scaling.
// A non-constant coefficient denominator cannot be represented as a PolyMV, and
// ToPolyMV panics in that case (it is the caller's invariant that the input is a
// genuine polynomial). Callers that may legitimately receive rational-function
// coefficients must use ToPolyMVOK (and decline on false) or
// PolyOverFieldToRationalFuncMultivariate (for an exact rational result).
func (p *PolyOverField) ToPolyMV() *PolyMV {
	res, ok := p.ToPolyMVOK()
	if ok {
		return res
	}
	// Surface the offending coefficient in the diagnostic, matching the historical
	// panic message so existing expectations and telemetry still line up.
	varName := ""
	offending := "<unknown>"
	if p != nil {
		varName = p.Var
		if p.Const != nil && !p.Const.IsZero() {
			if _, ok := rationalFuncAsPolyMVForToPolyMV(p.Const); !ok {
				offending = p.Const.String()
			}
		}
		if offending == "<unknown>" {
			for t := p.Head; t != nil; t = t.Next {
				if _, ok := rationalFuncAsPolyMVForToPolyMV(t.Coeff); !ok {
					offending = t.Coeff.String()
					break
				}
			}
		}
	}
	panic(fmt.Sprintf("ToPolyMV: non-polynomial coefficient encountered in variable %q (coeff=%s)", varName, offending))
}

func rationalFuncAsPolyMVForToPolyMV(r *RationalFunc) (*PolyMV, bool) {
	if r == nil {
		return polyZero, true
	}
	if r.IsZero() {
		return polyZero, true
	}
	if r.IsConstant() {
		return NewPolyConst(r.Num.Const), true
	}

	// A non-constant coefficient can still be a polynomial if its denominator is constant.
	if !r.Den.IsConstant() || r.Den.Const == nil || r.Den.Const.Sign() == 0 {
		// The representation r arrived in may simply be unsimplified: e.g. a
		// coefficient literally stored as -b^3*a / b^2 is polynomial (= -a*b)
		// once the common factor of b^2 is cancelled exactly. Whether a
		// coefficient is "polynomial" must be decided by exact division, not
		// by the shape of the numerator/denominator it happened to be built
		// from.
		//
		// NOTE: this deliberately calls PolyMVExactDiv(r.Num, r.Den) directly
		// rather than routing through NewRationalFunc/Simplify (which reduces
		// via PolyMVGCD). PolyMVGCD's cross-main-variable reduction has a
		// latent bug (verified independently: for operands with different
		// main variables it takes Content() of the wrong operand), so
		// PolyMVGCD(-a*b^3, b^2) incorrectly returns 1 instead of b^2 and
		// Simplify would fail to cancel this exact case. PolyMVExactDiv's
		// differing-main-variable branch (dividing each coefficient by the
		// other operand, treated as constant w.r.t. the main variable) does
		// not depend on PolyMVGCD and computes -a*b^3 / b^2 = -a*b correctly.
		// If exact division fails (non-zero remainder / error), the
		// coefficient is genuinely non-polynomial.
		if quot, err := PolyMVExactDiv(r.Num, r.Den); err == nil && quot != nil {
			return quot, true
		}
		return nil, false
	}
	denInv := new(big.Rat).Inv(new(big.Rat).Set(r.Den.Const))
	return r.Num.Mul(NewPolyConst(denInv)), true
}

// ---
// Canonical & Helper Values
// ---

var (
	// ratZero is a convenience value for NewPolyConst
	ratZero = big.NewRat(0, 1)

	// polyZero is the canonical zero polynomial.
	// Var="", Head=nil, Const=nil
	polyZero = &PolyMV{}

	// polyOne is the canonical constant polynomial "1".
	// Var="", Head=nil, Const=1/1
	polyOne = newPolyOneDetached()

	// rationalZero is the canonical zero rational function (0/1).
	rationalZero = &RationalFunc{Num: polyZero, Den: newPolyOneDetached()}

	// rationalOne is the canonical one rational function (1/1).
	rationalOne = &RationalFunc{Num: newPolyOneDetached(), Den: newPolyOneDetached()}

	// polyOverFieldZero is the canonical zero PolyOverField.
	// Var="", Head=nil, Const=rationalZero
	polyOverFieldZero = &PolyOverField{Const: nil}
)

func newPolyOneDetached() *PolyMV {
	return &PolyMV{Const: big.NewRat(1, 1)}
}

// ---
// Part 1: PolyMV Constructors & Helpers
// ---

// NewPolyZero returns the canonical zero polynomial.
func NewPolyZero() *PolyMV {
	return polyZero
}

// NewPolyConst creates a new constant polynomial.
// If r is zero, this returns the canonical zero polynomial.
func NewPolyConst(r *big.Rat) *PolyMV {
	if r.Cmp(ratZero) == 0 {
		return polyZero
	}
	// Create a copy of the rational to ensure immutability.
	rCopy := new(big.Rat).Set(r)
	return &PolyMV{Const: rCopy}
}

// NewPolyVar creates a simple polynomial representing 1*v^1 (e.g., "x").
func NewPolyVar(v string) *PolyMV {
	if v == "" {
		panic("polynomial: variable name cannot be empty")
	}
	return &PolyMV{
		Var:  v,
		Head: newTermMV(newPolyOneDetached(), 1, nil),
		// Const is nil, per invariant
	}
}

// IsZero checks if p is the canonical zero polynomial.
func (p *PolyMV) IsZero() bool {
	// Pointers can be nil in recursive calls.
	if p == nil {
		return true
	}
	// Check for the canonical zero struct.
	return p.Var == "" && p.Head == nil && p.Const == nil
}

// IsOne checks if p is the canonical "1" polynomial.
func (p *PolyMV) IsOne() bool {
	if p == nil {
		return false
	}
	return p.Var == "" && p.Head == nil && p.Const != nil && p.Const.Cmp(polyOne.Const) == 0
}

// ---
// Part 2: RationalFunc Constructors & Helpers
// ---

// NewRationalZero returns the canonical zero rational function (0/1).
func NewRationalZero() *RationalFunc {
	return rationalZero
}

// NewRationalOne returns the canonical "one" rational function (1/1).
func NewRationalOne() *RationalFunc {
	return rationalOne
}

// NewRationalConst creates a constant rational function (r/1).
// If r is zero, this returns the canonical zero rational function.
func NewRationalConst(r *big.Rat) *RationalFunc {
	num := NewPolyConst(r) // This correctly handles r=0 and returns polyZero
	if num.IsZero() {      // Check if NewPolyConst returned the zero singleton
		return rationalZero // Return the canonical zero *RationalFunc*
	}
	return &RationalFunc{
		Num: num,
		Den: newPolyOneDetached(),
	}
}

// NewRationalFunc creates a new rational function P/Q.
// This is the primary constructor that enforces invariants.
func NewRationalFunc(num, den *PolyMV) *RationalFunc {
	r, _ := newRationalFuncDecided(num, den)
	return r
}

// newRationalFuncDecided is NewRationalFunc together with whether the result is known to be in lowest terms
// (polyMVGCDDecided).
func newRationalFuncDecided(num, den *PolyMV) (r *RationalFunc, decided bool) {
	// Invariant: Denominator cannot be zero.
	if den == nil || den.IsZero() {
		panic("rational: zero denominator")
	}

	// Canonical zero form.
	if num == nil || num.IsZero() {
		return rationalZero, true
	}

	// If both numerator and denominator are constant polynomials, reduce via big.Rat.
	if num.Var == "" && num.Head == nil && den.Var == "" && den.Head == nil {
		q := new(big.Rat).Quo(num.Const, den.Const)
		return NewRationalConst(q), true
	}

	// If denominator is a non-zero constant polynomial, scale numerator so denominator becomes 1.
	if den.Var == "" && den.Head == nil {
		inv := new(big.Rat).Inv(den.Const)
		scaledNum := num.Mul(NewPolyConst(inv))
		// Note: We still check Simplify() at the end in case scaling created opportunities,
		// but usually returning here is safe. To be absolutely robust, you could fall through,
		// but the existing logic returning early is fine for constants.
		return &RationalFunc{Num: scaledNum, Den: newPolyOneDetached()}, true
	}

	// Full polynomial GCD reduction for non-constant denominators.
	// Convert numerator and denominator to dense representation to compute
	// common monomial and constant factors.
	numDense := polyMVToDense(num)
	denDense := polyMVToDense(den)
	// Compute minimal exponents for each variable across numerator and denominator.
	gcdExp := commonMinExponents(numDense, denDense)
	// Gather all coefficients from numerator and denominator to compute gcd constant factor.
	coeffs := gatherAllCoefficients(numDense, denDense)
	gcdConst := gcdRatList(coeffs)
	// If a non-trivial gcd exists, divide both numerator and denominator by it.
	if gcdConst != nil && gcdConst.Sign() != 0 {
		// Use absolute value to normalise the sign of the gcd constant.
		if gcdConst.Sign() < 0 {
			gcdConst = new(big.Rat).Neg(gcdConst)
		}
		// Skip division if gcdConst is exactly 1.
		if !(gcdConst.Num().Cmp(big.NewInt(1)) == 0 && gcdConst.Denom().Cmp(big.NewInt(1)) == 0) {
			numDense = divideDensePolyByExpAndConst(numDense, gcdExp, gcdConst)
			denDense = divideDensePolyByExpAndConst(denDense, gcdExp, gcdConst)
			num = densePolyToPolyMV(numDense)
			den = densePolyToPolyMV(denDense)
		}
	}

	s, decided := (&RationalFunc{Num: num, Den: den}).simplifyDecided()
	return &RationalFunc{Num: s.Num, Den: s.Den, reduced: decided}, decided
}

// IsZero checks if r represents the zero rational function.
// A rational function is zero whenever its numerator is zero,
// regardless of the denominator (e.g. 0/x is still zero).
func (r *RationalFunc) IsZero() bool {
	if r == nil {
		return true
	}
	return r.Num.IsZero()
}

// IsOne checks if r is the canonical "one" rational function.
func (r *RationalFunc) IsOne() bool {
	if r == nil {
		return false
	}
	// Check for canonical one form (Num=1, Den=1)
	return r.Num.IsOne() && r.Den.IsOne()
}

// IsConstant reports whether the rational function has no symbolic variables
// (both numerator and denominator are constant polynomials).
func (r *RationalFunc) IsConstant() bool {
	if r == nil {
		return true
	}
	return r.Num.IsConstant() && r.Den.IsConstant()
}

// ---
// Part 3: PolyOverField Constructors & Helpers
// ---

// NewPolyOverFieldZero returns the canonical zero polynomial over the field.
func NewPolyOverFieldZero() *PolyOverField {
	return polyOverFieldZero
}

// NewPolyOverFieldConst creates a new constant polynomial.
// If c is the zero rational function, this returns the canonical zero.
func NewPolyOverFieldConst(c *RationalFunc) *PolyOverField {
	if c.IsZero() {
		return polyOverFieldZero
	}
	return &PolyOverField{
		Const: c, // Var="" and Head=nil by default
	}
}

// NewPolyOverFieldVar creates a simple polynomial 1*v^1 (e.g., "t").
// The constant t^0 term is set to the canonical zero.
func NewPolyOverFieldVar(v string) *PolyOverField {
	if v == "" {
		panic("polynomial: variable name cannot be empty")
	}
	return &PolyOverField{
		Var: v,
		Head: &TermOverField{
			Coeff: rationalOne, // Coefficient is 1/1
			Exp:   1,
		},
		Const: rationalZero, // t^0 term is 0/1
	}
}

// NewPolyOverFieldMonomial creates coeff * v^exp (with exp >= 0).
func NewPolyOverFieldMonomial(v string, coeff *RationalFunc, exp int) *PolyOverField {
	if coeff == nil || coeff.IsZero() {
		return polyOverFieldZero
	}
	if exp < 0 {
		panic("polynomial: monomial exponent must be non-negative")
	}
	if exp == 0 {
		return NewPolyOverFieldConst(coeff)
	}
	if v == "" {
		panic("polynomial: variable name cannot be empty for non-constant monomial")
	}
	return &PolyOverField{
		Var: v,
		Head: &TermOverField{
			Coeff: coeff,
			Exp:   exp,
		},
		Const: rationalZero,
	}
}

// IsZero checks if p is the canonical zero polynomial over the field.
func (p *PolyOverField) IsZero() bool {
	if p == nil {
		return true
	}
	// Relaxed check: If Head is nil and Const is zero, it is zero regardless of Var.
	return p.Head == nil && (p.Const == nil || p.Const.IsZero())
}

// ---
// Internal dense polynomial helpers
// ---

type densePoly map[string]*big.Rat

func densePolyIsZero(p densePoly) bool {
	return len(p) == 0
}

func densePolyClone(p densePoly) densePoly {
	if len(p) == 0 {
		return nil
	}
	clone := make(densePoly, len(p))
	for k, v := range p {
		clone[k] = new(big.Rat).Set(v)
	}
	return clone
}

func densePolyAdd(a, b densePoly) densePoly {
	if len(a) == 0 {
		return densePolyClone(b)
	}
	if len(b) == 0 {
		return densePolyClone(a)
	}
	res := densePolyClone(a)
	for key, coeff := range b {
		res = densePolyAddCoefficient(res, key, coeff)
	}
	return res
}

func densePolyNeg(p densePoly) densePoly {
	if len(p) == 0 {
		return nil
	}
	res := make(densePoly, len(p))
	for key, coeff := range p {
		res[key] = new(big.Rat).Neg(new(big.Rat).Set(coeff))
	}
	return res
}

// densePolyContent returns the GCD of all coefficients in p.
func densePolyContent(p densePoly) *big.Rat {
	if len(p) == 0 {
		return nil
	}
	var g *big.Rat
	for _, c := range p {
		if c == nil || c.Sign() == 0 {
			continue
		}
		if g == nil {
			g = new(big.Rat).Abs(c)
		} else {
			g = ratGCD(g, new(big.Rat).Abs(c))
		}
	}
	return g
}

// ratGCD computes a "GCD" for two positive rationals a/b and c/d as
// gcd(a,c) / lcm(b,d), which is the largest rational dividing both.
func ratGCD(x, y *big.Rat) *big.Rat {
	numGCD := new(big.Int).GCD(nil, nil, x.Num(), y.Num())
	denLCM := new(big.Int).Mul(x.Denom(), y.Denom())
	denLCM.Div(denLCM, new(big.Int).GCD(nil, nil, x.Denom(), y.Denom()))
	return new(big.Rat).SetFrac(numGCD, denLCM)
}

func densePolyScaleRat(p densePoly, s *big.Rat) densePoly {
	if len(p) == 0 || s == nil {
		return nil
	}
	res := make(densePoly, len(p))
	for key, c := range p {
		v := new(big.Rat).Mul(c, s)
		if v.Sign() != 0 {
			res[key] = v
		}
	}
	return res
}

// densePolyLeadCoeff returns the coefficient of the greatest monomial of p under the graded
// lexicographic order of sortedMonomialKeysByDegree (total degree, then the exponent vector over
// the variables in sorted name order). It returns nil when p has no nonzero term.
//
// The monomial chosen must depend only on the SUPPORT of p (Ferratica-wk3x3): p and c*p
// then pick the same monomial, so dividing each by its lead coefficient gives the same
// polynomial. denseAssociateKey and normalizePolyMVAssociateForSquareRoot rely on exactly that.
// The first entry of a map range does not have this property, because Go randomizes map
// iteration: two associates were normalized by different coefficients about one call in four.
func densePolyLeadCoeff(p densePoly) *big.Rat {
	keys := make([]string, 0, len(p))
	for key, c := range p {
		if c == nil || c.Sign() == 0 {
			continue
		}
		keys = append(keys, key)
	}
	if len(keys) == 0 {
		return nil
	}
	return p[sortedMonomialKeysByDegree(keys, nil)[0]]
}

func densePolyMul(a, b densePoly) densePoly {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}

	costProfileDenseMul("densePolyMul", a, b)

	res := make(densePoly)
	for keyA, coeffA := range a {
		for keyB, coeffB := range b {
			encoded := multiplyMonomialKeys(keyA, keyB)
			prod := new(big.Rat).Mul(coeffA, coeffB)
			res = densePolyAddCoefficient(res, encoded, prod)
		}
	}
	return res
}

func densePolyAddCoefficient(p densePoly, key string, coeff *big.Rat) densePoly {
	if coeff == nil || coeff.Sign() == 0 {
		return p
	}

	if p == nil {
		p = make(densePoly)
	}
	if existing, ok := p[key]; ok {
		existing.Add(existing, coeff)
		if existing.Sign() == 0 {
			delete(p, key)
		}
	} else {
		p[key] = new(big.Rat).Set(coeff)
	}
	if len(p) == 0 {
		return nil
	}
	return p
}

func densePolyFromRat(r *big.Rat) densePoly {
	if r == nil || r.Sign() == 0 {
		return nil
	}
	res := make(densePoly, 1)
	res[""] = new(big.Rat).Set(r)
	return res
}

func densePolyOne() densePoly {
	return densePolyFromRat(big.NewRat(1, 1))
}

func densePolyIsOne(p densePoly) bool {
	if len(p) != 1 {
		return false
	}
	c, ok := p[""]
	return ok && c != nil && c.Cmp(big.NewRat(1, 1)) == 0
}

func densePolyFromSymbol(name string) densePoly {
	if name == "" {
		return nil
	}
	exp := map[string]int{name: 1}
	res := make(densePoly, 1)
	res[encodeMonomial(exp)] = big.NewRat(1, 1)
	return res
}

func mergeExponentMaps(a, b map[string]int) map[string]int {
	if len(a) == 0 && len(b) == 0 {
		return map[string]int{}
	}
	merged := make(map[string]int, len(a)+len(b))
	for k, v := range a {
		if v != 0 {
			merged[k] = v
		}
	}
	for k, v := range b {
		if v == 0 {
			continue
		}
		merged[k] += v
		if merged[k] == 0 {
			delete(merged, k)
		}
	}
	return merged
}

// encodeMonomial packs an exponent vector into the densePoly key format
// name\x00power\x00name\x00power..., sorted by variable name.
//
// Zero exponents are dropped, so a monomial has exactly one key whichever producer
// built it. multiplyMonomialKeys drops them too; were this function to keep them, x^0
// and the constant monomial would hash to different densePoly entries and identical
// terms would fail to combine — a polynomial could then hold an uncancelled p + (-p).
// Every exponent-map helper in the package (expMapQuotient, addExponents,
// doubleExponents) already strips zeros before calling here, so this makes an existing
// convention structural instead of merely conventional.
func encodeMonomial(exp map[string]int) string {
	if len(exp) == 0 {
		return ""
	}
	vars := make([]string, 0, len(exp))
	for name, power := range exp {
		if power == 0 {
			continue
		}
		vars = append(vars, name)
	}
	if len(vars) == 0 {
		return ""
	}
	sort.Strings(vars)
	var b strings.Builder
	for i, name := range vars {
		if i > 0 {
			b.WriteByte('\x00')
		}
		b.WriteString(name)
		b.WriteByte('\x00')
		b.WriteString(strconv.Itoa(exp[name]))
	}
	return b.String()
}

// multiplyMonomialKeys multiplies two monomials in the packed densePoly key format.
// Both inputs are already sorted by variable name, so their exponent vectors can be
// merged directly. Decoding each key into a map and then sorting it again accounted for
// a substantial fraction of integration allocations despite doing no mathematical work.
func multiplyMonomialKeys(a, b string) string {
	if a == "" {
		return b
	}
	if b == "" {
		return a
	}

	var out strings.Builder
	out.Grow(len(a) + len(b) + 1)
	posA, posB := 0, 0
	nameA, powerA, okA := nextMonomialKeyTerm(a, &posA)
	nameB, powerB, okB := nextMonomialKeyTerm(b, &posB)
	first := true
	write := func(name string, power int) {
		if power == 0 {
			return
		}
		if !first {
			out.WriteByte('\x00')
		}
		first = false
		out.WriteString(name)
		out.WriteByte('\x00')
		out.WriteString(strconv.Itoa(power))
	}

	for okA || okB {
		switch {
		case !okB || (okA && nameA < nameB):
			write(nameA, powerA)
			nameA, powerA, okA = nextMonomialKeyTerm(a, &posA)
		case !okA || nameB < nameA:
			write(nameB, powerB)
			nameB, powerB, okB = nextMonomialKeyTerm(b, &posB)
		default:
			write(nameA, powerA+powerB)
			nameA, powerA, okA = nextMonomialKeyTerm(a, &posA)
			nameB, powerB, okB = nextMonomialKeyTerm(b, &posB)
		}
	}
	return out.String()
}

// nextMonomialKeyTerm reads one name/power pair from a packed monomial key, advancing
// pos. It rejects the same malformed keys decodeMonomial rejects, and by the same means:
// keys are produced only by encodeMonomial and multiplyMonomialKeys, so a malformed key
// is a programming error in this package rather than bad input, and panicking is the
// contract TestDecodeMonomial_PanicsOnMalformedInput pins. Keeping the two decoders in
// agreement matters because they are applied to the same keys.
func nextMonomialKeyTerm(key string, pos *int) (string, int, bool) {
	if *pos >= len(key) {
		return "", 0, false
	}
	nameStart := *pos
	nameEnd := strings.IndexByte(key[nameStart:], '\x00')
	if nameEnd < 0 {
		panic(fmt.Sprintf("monomial key %q has no exponent separator", key))
	}
	nameEnd += nameStart
	if nameEnd == nameStart {
		panic(fmt.Sprintf("monomial key %q contains an empty variable name", key))
	}
	powerStart := nameEnd + 1
	powerEndRel := strings.IndexByte(key[powerStart:], '\x00')
	powerEnd := len(key)
	if powerEndRel >= 0 {
		powerEnd = powerStart + powerEndRel
	}
	power, err := strconv.Atoi(key[powerStart:powerEnd])
	if err != nil {
		panic(fmt.Sprintf("monomial key %q has invalid exponent %q: %v", key, key[powerStart:powerEnd], err))
	}
	*pos = powerEnd
	if *pos < len(key) {
		// A separator must be followed by another name/power pair. decodeMonomial
		// rejects a trailing separator as an odd field count; without this check the
		// two decoders would disagree on exactly one shape of malformed key.
		*pos++
		if *pos >= len(key) {
			panic(fmt.Sprintf("monomial key %q has a trailing separator", key))
		}
	}
	return key[nameStart:nameEnd], power, true
}

func decodeMonomialCached(key string, cache map[string]map[string]int) map[string]int {
	if key == "" {
		return map[string]int{}
	}
	if cached, ok := cache[key]; ok {
		return cached
	}
	decoded := decodeMonomial(key)
	cache[key] = decoded
	return decoded
}

func decodeMonomial(key string) map[string]int {
	if key == "" {
		return map[string]int{}
	}
	parts := strings.Split(key, "\x00")
	if len(parts)%2 != 0 {
		panic(fmt.Sprintf("decodeMonomial: odd number of fields (%d) in key", len(parts)))
	}
	exp := make(map[string]int, len(parts)/2)
	for i := 0; i < len(parts); i += 2 {
		name := parts[i]
		if name == "" {
			panic(fmt.Sprintf("decodeMonomial: empty variable name at position %d", i))
		}
		power, err := strconv.Atoi(parts[i+1])
		if err != nil {
			panic(fmt.Sprintf("decodeMonomial: non-integer exponent %q for variable %q: %v", parts[i+1], name, err))
		}
		exp[name] = power
	}
	return exp
}

func densePolyVars(p densePoly) []string {
	vars := make(map[string]struct{})
	for key := range p {
		pos := 0
		for {
			name, _, ok := nextMonomialKeyTerm(key, &pos)
			if !ok {
				break
			}
			vars[name] = struct{}{}
		}
	}
	if len(vars) == 0 {
		return nil
	}
	res := make([]string, 0, len(vars))
	for name := range vars {
		res = append(res, name)
	}
	sort.Strings(res)
	return res
}

func densePolyToPolyMV(p densePoly) *PolyMV {
	if len(p) == 0 {
		return polyZero
	}
	if len(p) == 1 {
		if coeff, ok := p[""]; ok {
			return NewPolyConst(coeff)
		}
	}
	vars := densePolyVars(p)
	if len(vars) == 0 {
		coeff := p[""]
		if coeff == nil || coeff.Sign() == 0 {
			return polyZero
		}
		return NewPolyConst(coeff)
	}
	return buildPolyFromDense(p, vars)
}

// --- TermMV Pooling ---

var termMVPool = sync.Pool{
	New: func() interface{} {
		return &TermMV{}
	},
}

// newTermMV allocates a TermMV from the pool.
func newTermMV(coeff *PolyMV, exp int, next *TermMV) *TermMV {
	t := termMVPool.Get().(*TermMV)
	t.Coeff = coeff
	t.Exp = exp
	t.Next = next
	return t
}

// Free releases the TermMV nodes associated with this polynomial back to the pool.
// CAUTION: Only call this if you are sure the polynomial is no longer used.
// It does NOT recursively free coefficients, as they might be shared.
func (p *PolyMV) Free() {
	if p == nil {
		return
	}
	t := p.Head
	for t != nil {
		next := t.Next
		t.Coeff = nil // Clear reference to avoid leak
		t.Next = nil
		termMVPool.Put(t)
		t = next
	}
	p.Head = nil
}

type decodedDenseTerm struct {
	exponents []int
	coeff     *big.Rat
}

func buildPolyFromDense(p densePoly, vars []string) *PolyMV {
	if len(p) == 0 {
		return polyZero
	}
	if len(vars) == 0 {
		coeff := p[""]
		if coeff == nil || coeff.Sign() == 0 {
			return polyZero
		}
		return NewPolyConst(coeff)
	}

	varIndex := make(map[string]int, len(vars))
	for i, name := range vars {
		varIndex[name] = i
	}
	terms := make([]decodedDenseTerm, 0, len(p))
	for key, coeff := range p {
		exponents := make([]int, len(vars))
		pos := 0
		for {
			name, power, ok := nextMonomialKeyTerm(key, &pos)
			if !ok {
				break
			}
			if i, exists := varIndex[name]; exists {
				exponents[i] = power
			}
		}
		terms = append(terms, decodedDenseTerm{exponents: exponents, coeff: coeff})
	}
	return buildPolyFromDecodedDenseTerms(terms, vars, 0)
}

func buildPolyFromDecodedDenseTerms(terms []decodedDenseTerm, vars []string, varIndex int) *PolyMV {
	if len(terms) == 0 {
		return polyZero
	}
	if varIndex >= len(vars) {
		if len(terms) == 1 {
			return NewPolyConst(terms[0].coeff)
		}
		// A valid dense map has one entry per exponent vector. Retain exactness for
		// defensive non-canonical inputs by combining any duplicate leaf values.
		coeff := new(big.Rat)
		for _, term := range terms {
			coeff.Add(coeff, term.coeff)
		}
		return NewPolyConst(coeff)
	}

	buckets := make(map[int][]decodedDenseTerm)
	hasPositive := false
	for _, term := range terms {
		exp := term.exponents[varIndex]
		buckets[exp] = append(buckets[exp], term)
		if exp > 0 {
			hasPositive = true
		}
	}
	if !hasPositive {
		return buildPolyFromDecodedDenseTerms(buckets[0], vars, varIndex+1)
	}
	exps := make([]int, 0, len(buckets))
	for exp, bucket := range buckets {
		if len(bucket) == 0 {
			continue
		}
		exps = append(exps, exp)
	}
	sort.Sort(sort.Reverse(sort.IntSlice(exps)))
	var head *TermMV
	var tail *TermMV
	for _, exp := range exps {
		bucket := buckets[exp]
		if len(bucket) == 0 {
			continue
		}
		coeffPoly := buildPolyFromDecodedDenseTerms(bucket, vars, varIndex+1)
		if coeffPoly.IsZero() {
			continue
		}
		// Use pool
		term := newTermMV(coeffPoly, exp, nil)
		if head == nil {
			head = term
			tail = term
		} else {
			tail.Next = term
			tail = term
		}
	}
	return &PolyMV{Var: vars[varIndex], Head: head}
}

// ---
// Rational functions built on dense polynomials
// ---

type denseRational struct {
	num densePoly
	den densePoly
}

func normalizeDenseRational(num, den densePoly) denseRational {
	if densePolyIsZero(den) {
		panic("polynomial: zero denominator in dense rational")
	}
	if densePolyIsZero(num) {
		return denseRational{num: nil, den: densePolyOne()}
	}
	// When denominator is 1, skip reduction (common fast path).
	if densePolyIsOne(den) {
		return denseRational{num: num, den: den}
	}
	// Reduce coefficient bloat by cancelling the common rational content
	// between numerator and denominator. This is analogous to reducing
	// (6x + 4) / (9x + 6) by dividing both by gcd(content(num), content(den)).
	numContent := densePolyContent(num)
	denContent := densePolyContent(den)
	if numContent != nil && denContent != nil && numContent.Sign() != 0 && denContent.Sign() != 0 {
		g := ratGCD(numContent, denContent)
		if g.Sign() != 0 && g.Cmp(new(big.Rat).SetInt64(1)) != 0 {
			inv := new(big.Rat).Inv(g)
			num = densePolyScaleRat(num, inv)
			den = densePolyScaleRat(den, inv)
		}
	}
	return denseRational{num: num, den: den}
}

func denseRationalZero() denseRational {
	return denseRational{num: nil, den: densePolyOne()}
}

func denseRationalOne() denseRational {
	return normalizeDenseRational(densePolyOne(), densePolyOne())
}

func denseRationalFromRat(r *big.Rat) denseRational {
	return normalizeDenseRational(densePolyFromRat(r), densePolyOne())
}

func denseRationalFromSymbol(name string) denseRational {
	return normalizeDenseRational(densePolyFromSymbol(name), densePolyOne())
}

func denseRationalClone(r denseRational) denseRational {
	return denseRational{num: densePolyClone(r.num), den: densePolyClone(r.den)}
}

func denseRationalIsZero(r denseRational) bool {
	return densePolyIsZero(r.num)
}

func denseRationalAdd(a, b denseRational) denseRational {
	if densePolyIsZero(a.num) {
		return denseRationalClone(b)
	}
	if densePolyIsZero(b.num) {
		return denseRationalClone(a)
	}
	// Keep a shared denominator shared. fieldPoly arithmetic uses denseRational values,
	// so without this branch every coefficient sum turns a/d+b/d into (ad+bd)/d² and
	// introduces a removable factor that normalizeDenseRational intentionally does not
	// polynomial-GCD away. Exact map equality is sufficient because dense polynomials are
	// canonical coefficient maps.
	if densePolyEqualRat(a.den, b.den) {
		return normalizeDenseRational(densePolyAdd(a.num, b.num), densePolyClone(a.den))
	}
	if out, ok := denseRationalAddNestedDenominators(a, b); ok {
		return out
	}
	if !densePolyIsOne(a.den) && !densePolyIsOne(b.den) {
		if out, ok := denseRationalAddHenrici(a, b); ok {
			return out
		}
	}
	numLeft := densePolyMul(a.num, b.den)
	numRight := densePolyMul(b.num, a.den)
	den := densePolyMul(a.den, b.den)
	num := densePolyAdd(numLeft, numRight)
	return normalizeDenseRational(num, den)
}

// minNestedDenominatorTermProduct is the denominator size (term product) from which
// denseRationalAdd tries the nested-denominator branch. Below it the cross product is tiny and
// the extra exact-division attempt would cost more than it saves.
const minNestedDenominatorTermProduct = 64

// denseRationalAddNestedDenominators handles a/p + c/q when one denominator divides the other:
// for p | q, a/p + c/q = (a*(q/p) + c)/q. It is the same element as the cross product
// (a*q + c*p)/(p*q); the smaller denominator is just never multiplied in. normalizeDenseRational
// cancels only rational content, never a polynomial gcd, so without this every such sum carries
// the whole smaller denominator as a spurious common factor from then on.
//
// This is exactly the shape of a Hermite reduction remainder f - D(g): in the descended as7d
// integrand (Ferratica-vibh), D(g) = c' + c*Z'/(2Z) with denominators a*P*R1^2 and
// 2*a*P*R1^2*R2*R3, and the cross product left a^2*P^2*R1^4 in both parts. The remainder then
// reached the residue computation as a 4557/7406-character fraction whose true form is
// 35/226, and cancelling it afterwards took Brown's gcd ~10s.
func denseRationalAddNestedDenominators(a, b denseRational) (denseRational, bool) {
	na, nb := len(a.den), len(b.den)
	if na <= 1 || nb <= 1 || na*nb < minNestedDenominatorTermProduct {
		return denseRational{}, false
	}
	small, large := a, b
	if na > nb {
		small, large = b, a
	}
	q, err := PolyMVExactDiv(densePolyToPolyMV(large.den), densePolyToPolyMV(small.den))
	if err != nil || q == nil || q.IsZero() {
		return denseRational{}, false
	}
	num := densePolyAdd(densePolyMul(small.num, polyMVToDense(q)), large.num)
	return normalizeDenseRational(num, densePolyClone(large.den)), true
}

func denseRationalMul(a, b denseRational) denseRational {
	if denseRationalIsZero(a) || denseRationalIsZero(b) {
		return denseRationalZero()
	}
	// Short-circuit the multiplicative identity, as denseRationalAdd does for the
	// additive one. fieldPolyScale applies a scale term by term, and a unit scale is
	// common on the division paths, where the general route below costs two dense
	// multiplications plus a normalizing GCD per term to reproduce the input.
	// Every denseRational is built through normalizeDenseRational, so a clone of the
	// other operand is already in normal form.
	if denseRationalIsOne(a) {
		return denseRationalClone(b)
	}
	if denseRationalIsOne(b) {
		return denseRationalClone(a)
	}
	an, ad, bn, bd := a.num, a.den, b.num, b.den
	if !densePolyIsOne(ad) || !densePolyIsOne(bd) {
		an, ad, bn, bd = denseRationalCrossCancel(an, ad, bn, bd)
	}
	num := densePolyMul(an, bn)
	den := densePolyMul(ad, bd)
	return normalizeDenseRational(num, den)
}

// denseRationalCrossCancel applies Henrici's rule for the product (an/ad)·(bn/bd): with
// g1 = gcd(an, bd) and g2 = gcd(bn, ad) it returns (an/g1, ad/g2, bn/g2, bd/g1). When both
// inputs are reduced the product of the returned parts is reduced, so no gcd of the PRODUCT is
// ever needed; the gcds run on the small operands instead (Knuth, TAOCP 4.5.1). Over
// K = Q(a,b,c,d,e) this is the difference between a few thousand and a few hundred thousand
// modular images per normalization: the parametric Hermite reduction of
// ∫1/((d+e·x)(a+b·x+c·x²)⁵)dx doubled every parameter degree at each product and then ran a
// gcd on the result (Ferratica-47d15).
func denseRationalCrossCancel(an, ad, bn, bd densePoly) (densePoly, densePoly, densePoly, densePoly) {
	cancel := func(n, d densePoly) (densePoly, densePoly) {
		if densePolyIsZero(n) || densePolyIsOne(d) {
			return n, d
		}
		np := densePolyToPolyMV(n)
		dp := densePolyToPolyMV(d)
		if np.IsConstant() || dp.IsConstant() {
			return n, d
		}
		g := PolyMVGCD(np, dp)
		if g == nil || g.IsZero() || g.IsConstant() {
			return n, d
		}
		nq, errN := PolyMVExactDiv(np, g)
		dq, errD := PolyMVExactDiv(dp, g)
		if errN != nil || errD != nil || nq == nil || dq == nil {
			return n, d
		}
		return polyMVToDense(nq), polyMVToDense(dq)
	}
	an, bd = cancel(an, bd)
	bn, ad = cancel(bn, ad)
	return an, ad, bn, bd
}

// denseRationalAddHenrici adds a and b by Henrici's rule (Knuth, TAOCP 4.5.1): with
// g = gcd(a.den, b.den), t = a.num·(b.den/g) + b.num·(a.den/g) and h = gcd(t, g), the sum is
// (t/h) / ((a.den/g)·(b.den/h)), reduced whenever a and b are. ok=false when the denominators
// are coprime (the plain cross multiplication is then already reduced) or a division declines.
func denseRationalAddHenrici(a, b denseRational) (denseRational, bool) {
	ad := densePolyToPolyMV(a.den)
	bd := densePolyToPolyMV(b.den)
	if ad.IsConstant() || bd.IsConstant() {
		return denseRational{}, false
	}
	g := PolyMVGCD(ad, bd)
	if g == nil || g.IsZero() || g.IsConstant() {
		return denseRational{}, false
	}
	adq, errA := PolyMVExactDiv(ad, g)
	bdq, errB := PolyMVExactDiv(bd, g)
	if errA != nil || errB != nil || adq == nil || bdq == nil {
		return denseRational{}, false
	}
	t := densePolyAdd(densePolyMul(a.num, polyMVToDense(bdq)), densePolyMul(b.num, polyMVToDense(adq)))
	if densePolyIsZero(t) {
		return denseRational{num: nil, den: densePolyOne()}, true
	}
	tp := densePolyToPolyMV(t)
	h := PolyMVGCD(tp, g)
	num := t
	bdh := bd
	if h != nil && !h.IsZero() && !h.IsConstant() {
		tq, errT := PolyMVExactDiv(tp, h)
		bq, errH := PolyMVExactDiv(bd, h)
		if errT != nil || errH != nil || tq == nil || bq == nil {
			return denseRational{}, false
		}
		num = polyMVToDense(tq)
		bdh = bq
	}
	den := densePolyMul(polyMVToDense(adq), polyMVToDense(bdh))
	return normalizeDenseRational(num, den), true
}

func denseRationalIsOne(r denseRational) bool {
	return densePolyIsOne(r.num) && densePolyIsOne(r.den)
}

func denseRationalInv(r denseRational) (denseRational, error) {
	if denseRationalIsZero(r) {
		return denseRational{}, errors.New("division by zero in coefficient")
	}
	return normalizeDenseRational(densePolyClone(r.den), densePolyClone(r.num)), nil
}

func denseRationalPowInt(r denseRational, exp int) (denseRational, error) {
	if exp == 0 {
		return denseRationalOne(), nil
	}
	if denseRationalIsZero(r) {
		if exp < 0 {
			return denseRational{}, errors.New("division by zero in exponentiation")
		}
		return denseRationalZero(), nil
	}
	baseNum := densePolyClone(r.num)
	baseDen := densePolyClone(r.den)
	exponent := exp
	if exponent < 0 {
		baseNum, baseDen = baseDen, baseNum
		exponent = -exponent
	}
	resultNum := densePolyOne()
	resultDen := densePolyOne()
	for exponent > 0 {
		if exponent%2 == 1 {
			resultNum = densePolyMul(resultNum, baseNum)
			resultDen = densePolyMul(resultDen, baseDen)
		}
		exponent /= 2
		if exponent > 0 {
			baseNum = densePolyMul(baseNum, baseNum)
			baseDen = densePolyMul(baseDen, baseDen)
		}
	}
	return normalizeDenseRational(resultNum, resultDen), nil
}

func denseRationalToRationalFunc(r denseRational) *RationalFunc {
	if denseRationalIsZero(r) {
		return rationalZero
	}
	num := densePolyToPolyMV(r.num)
	den := densePolyToPolyMV(r.den)
	return NewRationalFunc(num, den)
}

func densePolyAsRat(p densePoly) (*big.Rat, bool) {
	if len(p) == 0 {
		return big.NewRat(0, 1), true
	}
	if len(p) == 1 {
		if coeff, ok := p[""]; ok {
			return new(big.Rat).Set(coeff), true
		}
	}
	return nil, false
}

func denseRationalAsRat(r denseRational) (*big.Rat, bool) {
	num, ok := densePolyAsRat(r.num)
	if !ok {
		return nil, false
	}
	den, ok := densePolyAsRat(r.den)
	if !ok {
		return nil, false
	}
	if den.Sign() == 0 {
		return nil, false
	}
	return new(big.Rat).Quo(num, den), true
}

// ---
// Polynomials over the field variable (t)
// ---

type fieldPoly struct {
	terms map[int]denseRational
}

func newFieldPoly() *fieldPoly {
	return &fieldPoly{terms: make(map[int]denseRational)}
}

func fieldPolyZero() *fieldPoly {
	return &fieldPoly{}
}

func fieldPolyConst(r denseRational) *fieldPoly {
	if denseRationalIsZero(r) {
		return fieldPolyZero()
	}
	fp := newFieldPoly()
	fp.terms[0] = denseRationalClone(r)
	return fp
}

func fieldPolyVar() *fieldPoly {
	fp := newFieldPoly()
	fp.terms[1] = denseRationalOne()
	return fp
}

func (fp *fieldPoly) clone() *fieldPoly {
	if fp == nil || len(fp.terms) == 0 {
		return fieldPolyZero()
	}
	clone := newFieldPoly()
	for exp, coeff := range fp.terms {
		clone.terms[exp] = denseRationalClone(coeff)
	}
	return clone
}

func (fp *fieldPoly) dependsOnVar() bool {
	if fp == nil {
		return false
	}
	for exp := range fp.terms {
		if exp > 0 {
			return true
		}
	}
	return false
}

func (fp *fieldPoly) addTerm(exp int, coeff denseRational) {
	if denseRationalIsZero(coeff) {
		return
	}
	if fp.terms == nil {
		fp.terms = make(map[int]denseRational)
	}
	if existing, ok := fp.terms[exp]; ok {
		sum := denseRationalAdd(existing, coeff)
		if denseRationalIsZero(sum) {
			delete(fp.terms, exp)
			if len(fp.terms) == 0 {
				fp.terms = nil
			}
		} else {
			fp.terms[exp] = sum
		}
	} else {
		fp.terms[exp] = denseRationalClone(coeff)
	}
}

func fieldPolyAdd(a, b *fieldPoly) *fieldPoly {
	if a == nil || len(a.terms) == 0 {
		if b == nil {
			return fieldPolyZero()
		}
		return b.clone()
	}
	if b == nil || len(b.terms) == 0 {
		return a.clone()
	}
	res := a.clone()
	for exp, coeff := range b.terms {
		res.addTerm(exp, coeff)
	}
	return res
}

func fieldPolySub(a, b *fieldPoly) *fieldPoly {
	if b == nil || len(b.terms) == 0 {
		return a.clone()
	}
	scaled := fieldPolyScale(b, denseRationalNegOne())
	return fieldPolyAdd(a, scaled)
}

func fieldPolyMul(a, b *fieldPoly) *fieldPoly {
	if a == nil || len(a.terms) == 0 || b == nil || len(b.terms) == 0 {
		return fieldPolyZero()
	}

	res := newFieldPoly()
	for expA, coeffA := range a.terms {
		for expB, coeffB := range b.terms {
			prod := denseRationalMul(coeffA, coeffB)
			res.addTerm(expA+expB, prod)
		}
	}
	return res
}

func fieldPolyScale(p *fieldPoly, coeff denseRational) *fieldPoly {
	if p == nil || len(p.terms) == 0 || denseRationalIsZero(coeff) {
		return fieldPolyZero()
	}
	scaled := newFieldPoly()
	for exp, term := range p.terms {
		scaled.terms[exp] = denseRationalMul(term, coeff)
	}
	return scaled
}

func fieldPolyPow(p *fieldPoly, exp int) (*fieldPoly, error) {
	if exp < 0 {
		return nil, errors.New("negative exponent for polynomial over field")
	}
	if exp == 0 {
		return fieldPolyConst(denseRationalOne()), nil
	}
	result := fieldPolyConst(denseRationalOne())
	base := p.clone()
	n := exp
	for n > 0 {
		if n%2 == 1 {
			result = fieldPolyMul(result, base)
		}
		n /= 2
		if n > 0 {
			base = fieldPolyMul(base, base)
		}
	}
	return result, nil
}

func (fp *fieldPoly) asConstant() (denseRational, bool) {
	if fp == nil || len(fp.terms) == 0 {
		return denseRationalZero(), true
	}
	if len(fp.terms) == 1 {
		if coeff, ok := fp.terms[0]; ok {
			return denseRationalClone(coeff), true
		}
	}
	return denseRational{}, false
}

func (fp *fieldPoly) toPolyOverField(fieldVar string) (*PolyOverField, error) {
	if fp == nil || len(fp.terms) == 0 {
		return NewPolyOverFieldZero(), nil
	}
	constCoeff := rationalZero
	if coeff, ok := fp.terms[0]; ok {
		constCoeff = denseRationalToRationalFunc(coeff)
	}
	exps := make([]int, 0, len(fp.terms))
	for exp := range fp.terms {
		if exp > 0 {
			exps = append(exps, exp)
		}
	}
	sort.Sort(sort.Reverse(sort.IntSlice(exps)))
	var head *TermOverField
	var tail *TermOverField
	for _, exp := range exps {
		coeff := fp.terms[exp]
		rf := denseRationalToRationalFunc(coeff)
		if rf.IsZero() {
			continue
		}
		term := &TermOverField{Coeff: rf, Exp: exp}
		if head == nil {
			head = term
			tail = term
		} else {
			tail.Next = term
			tail = term
		}
	}
	if head == nil {
		return NewPolyOverFieldConst(constCoeff), nil
	}
	return &PolyOverField{Var: fieldVar, Head: head, Const: constCoeff}, nil
}

func denseRationalNegOne() denseRational {
	return denseRationalFromRat(big.NewRat(-1, 1))
}

// ---
// AST conversion entry point
// ---

// BuildPolyOverField converts an AST expression into a PolyOverField whose
// coefficients are rational functions over the remaining symbols. The returned
// polynomial is guaranteed to satisfy the canonical invariants of this package.
func BuildPolyOverField(expr ast.Expr, fieldVar string) (*PolyOverField, error) {
	if expr == nil {
		return nil, errors.New("expression cannot be nil")
	}
	if fieldVar == "" {
		return nil, errors.New("fieldVar cannot be empty")
	}
	fp, err := buildFieldPoly(expr, fieldVar)
	if err != nil {
		return nil, err
	}
	return fp.toPolyOverField(fieldVar)
}

func buildFieldPoly(expr ast.Expr, fieldVar string) (*fieldPoly, error) {
	switch node := expr.(type) {
	case *ast.NumberLiteral:
		return fieldPolyConst(numberLiteralToDenseRational(node)), nil
	case *ast.Symbol:
		if node.Name == fieldVar {
			return fieldPolyVar(), nil
		}
		if node.Name == "" {
			return fieldPolyZero(), nil
		}
		return fieldPolyConst(denseRationalFromSymbol(node.Name)), nil
	case *ast.UnaryExpr:
		inner, err := buildFieldPoly(node.Expr, fieldVar)
		if err != nil {
			return nil, err
		}
		if node.Op == ast.UnaryMinus {
			return fieldPolyScale(inner, denseRationalNegOne()), nil
		}
		return inner, nil
	case *ast.BinaryExpr:
		return buildBinaryFieldPoly(node, fieldVar)
	case *ast.CallExpr:
		name := ""
		if node.Callee != nil {
			name = node.Callee.Name
		}
		return nil, fmt.Errorf("function call %s is not supported in polynomial conversion", name)
	case *ast.ComplexLiteral:
		return nil, errors.New("complex literals are not supported in polynomial conversion")
	default:
		return nil, fmt.Errorf("unsupported expression type %T", expr)
	}
}

func buildBinaryFieldPoly(expr *ast.BinaryExpr, fieldVar string) (*fieldPoly, error) {
	left, err := buildFieldPoly(expr.Left, fieldVar)
	if err != nil {
		return nil, err
	}
	right, err := buildFieldPoly(expr.Right, fieldVar)
	if err != nil {
		return nil, err
	}
	switch expr.Op {
	case ast.BinaryAdd:
		return fieldPolyAdd(left, right), nil
	case ast.BinarySub:
		return fieldPolySub(left, right), nil
	case ast.BinaryMul:
		return fieldPolyMul(left, right), nil
	case ast.BinaryDiv:
		coeff, ok := right.asConstant()
		if !ok {
			return nil, fmt.Errorf("division introduces %s into the denominator", fieldVar)
		}
		inv, err := denseRationalInv(coeff)
		if err != nil {
			return nil, err
		}
		return fieldPolyScale(left, inv), nil
	case ast.BinaryPow:
		exp, err := extractIntegerExponent(expr.Right, fieldVar)
		if err != nil {
			return nil, err
		}
		if exp < 0 {
			if left.dependsOnVar() {
				return nil, fmt.Errorf("negative exponent would introduce %s in the denominator", fieldVar)
			}
			coeff, ok := left.asConstant()
			if !ok {
				return nil, errors.New("negative exponent requires constant base")
			}
			powCoeff, err := denseRationalPowInt(coeff, exp)
			if err != nil {
				return nil, err
			}
			return fieldPolyConst(powCoeff), nil
		}
		return fieldPolyPow(left, exp)
	default:
		return nil, fmt.Errorf("unsupported binary operator %s", expr.Op)
	}
}

func numberLiteralToDenseRational(lit *ast.NumberLiteral) denseRational {
	if lit == nil || lit.Value == nil {
		return denseRationalZero()
	}
	return denseRationalFromRat(lit.Value)
}

func extractIntegerExponent(expr ast.Expr, fieldVar string) (int, error) {
	poly, err := buildFieldPoly(expr, fieldVar)
	if err != nil {
		return 0, err
	}
	coeff, ok := poly.asConstant()
	if !ok {
		return 0, fmt.Errorf("exponent must be constant with respect to %s", fieldVar)
	}
	rat, ok := denseRationalAsRat(coeff)
	if !ok {
		return 0, errors.New("exponent must be a rational number")
	}
	if !rat.IsInt() {
		return 0, errors.New("exponent must be an integer")
	}
	value := new(big.Int).Set(rat.Num())
	value.Quo(value, rat.Denom())
	if !value.IsInt64() {
		return 0, errors.New("exponent magnitude is too large")
	}
	i64 := value.Int64()
	if int64(int(i64)) != i64 {
		return 0, errors.New("exponent is out of range for int")
	}
	return int(i64), nil
}

// ---
// NEW: Part 4: String Formatters
// ---

// formatCoeff is a helper to decide if a coefficient string needs parentheses.
func formatCoeff(s string) string {
	// Use parens if it's a sum/diff (with spaces) or a rational function.
	if strings.Contains(s, " + ") || strings.Contains(s, " - ") || strings.Contains(s, "/") {
		return "(" + s + ")"
	}
	return s
}

// String provides a human-readable representation of a multivariate polynomial.
func (p *PolyMV) String() string {
	if p.IsZero() {
		return "0"
	}
	if p.Const != nil {
		return p.Const.RatString()
	}
	if p.Var == "" || p.Head == nil {
		// Should be covered by IsZero or Const, but as a fallback:
		return "0"
	}

	var terms []string
	for t := p.Head; t != nil; t = t.Next {
		terms = append(terms, t.String(p.Var))
	}
	// Join, but handle negative signs gracefully
	// (e.g., "x^2 + -y" becomes "x^2 - y")
	if len(terms) == 0 {
		return "0"
	}

	// Improved joining to handle negatives: "x + -y" -> "x - y"
	var b strings.Builder
	for i, term := range terms {
		isNegative := strings.HasPrefix(term, "-")
		if i == 0 {
			b.WriteString(term)
		} else if isNegative {
			b.WriteString(" - ")
			b.WriteString(term[1:])
		} else {
			b.WriteString(" + ")
			b.WriteString(term)
		}
	}
	return b.String()
}

// String provides a human-readable representation of a single term.
func (t *TermMV) String(varName string) string {
	coeffStr := t.Coeff.String()
	if t.Exp == 0 {
		// This is the constant term in the polynomial.
		return coeffStr
	}

	var b strings.Builder
	isCoeffOne := t.Coeff.IsOne()
	isCoeffNegOne := (t.Coeff.Const != nil && t.Coeff.Const.Cmp(big.NewRat(-1, 1)) == 0)

	// Coeff part
	if isCoeffOne {
		// Print nothing for "1*x"
	} else if isCoeffNegOne {
		b.WriteString("-")
	} else {
		b.WriteString(formatCoeff(coeffStr))
		b.WriteString("*")
	}

	// Var part
	b.WriteString(varName)
	if t.Exp > 1 {
		fmt.Fprintf(&b, "^%d", t.Exp)
	}
	return b.String()
}

// String provides a human-readable representation of a rational function.
func (r *RationalFunc) String() string {
	if r.IsZero() {
		return "0"
	}
	if r.Den.IsOne() {
		return r.Num.String()
	}

	numStr := r.Num.String()
	denStr := r.Den.String()

	// Add parens if numerator is a sum
	if strings.Contains(numStr, " + ") || strings.Contains(numStr, " - ") {
		numStr = "(" + numStr + ")"
	}
	// Add parens if denominator is not an atom. Without this, strings like
	// "a / 2*x" parse as "(a/2)*x" rather than "a/(2*x)".
	if strings.Contains(denStr, " + ") || strings.Contains(denStr, " - ") ||
		strings.Contains(denStr, "*") || strings.Contains(denStr, "/") {
		denStr = "(" + denStr + ")"
	}

	return fmt.Sprintf("%s / %s", numStr, denStr)
}

// String provides a human-readable representation of a polynomial over a field.
func (p *PolyOverField) String() string {
	if p.IsZero() {
		return "0"
	}

	var terms []string
	varName := "t" // Default
	if p.Var != "" {
		varName = p.Var
	}

	// 1. Add all terms from the linked list (Exp > 0)
	for t := p.Head; t != nil; t = t.Next {
		terms = append(terms, t.String(varName))
	}

	// 2. Add the constant term (Exp == 0)
	if p.Const != nil && !p.Const.IsZero() {
		terms = append(terms, p.Const.String())
	}

	if len(terms) == 0 {
		return "0"
	}

	// Improved joining to handle negatives: "t + -x" -> "t - x"
	var b strings.Builder
	// Sort terms by exponent, descending (Head is already sorted)
	// We just need to find where the const term goes.
	// Since all head terms are Exp > 0, const term is always last.
	for i, term := range terms {
		isNegative := strings.HasPrefix(term, "-")
		if i == 0 {
			b.WriteString(term)
		} else if isNegative {
			b.WriteString(" - ")
			b.WriteString(term[1:])
		} else {
			b.WriteString(" + ")
			b.WriteString(term)
		}
	}
	return b.String()
}

// String provides a human-readable representation of a single term.
func (t *TermOverField) String(varName string) string {
	coeffStr := t.Coeff.String()
	// By invariant, Exp is always > 0 for TermOverField
	var b strings.Builder

	isCoeffOne := t.Coeff.IsOne()
	// Check for -1
	isCoeffNegOne := t.Coeff.Num.Const != nil &&
		t.Coeff.Num.Const.Cmp(big.NewRat(-1, 1)) == 0 &&
		t.Coeff.Den.IsOne()

	// Coeff part
	if isCoeffOne {
		// Print nothing for "1*t"
	} else if isCoeffNegOne {
		b.WriteString("-")
	} else {
		b.WriteString(formatCoeff(coeffStr))
		b.WriteString("*")
	}

	// Var part
	b.WriteString(varName)
	if t.Exp > 1 {
		fmt.Fprintf(&b, "^%d", t.Exp)
	}
	return b.String()
}

// IsOne is a new helper for PolyOverField
func (p *PolyOverField) IsOne() bool {
	if p == nil {
		return false
	}
	// A PolyOverField is "1" if it's constant, has no terms,
	// and its constant coefficient is the rational "1".
	return p.Var == "" && p.Head == nil && (p.Const != nil && p.Const.IsOne())
}

// --- Helper functions for full GCD reduction ---
// commonMinExponents computes the common minimal exponents of variables in two dense polynomials.
// For each variable present in both polynomials, it returns the minimum exponent across the polynomials.
func commonMinExponents(a, b densePoly) map[string]int {
	minA := minExponentsDense(a)
	minB := minExponentsDense(b)
	res := make(map[string]int)
	for v, expA := range minA {
		if expB, ok := minB[v]; ok {
			if expA < expB {
				res[v] = expA
			} else {
				res[v] = expB
			}
		}
	}
	return res
}

// minExponentsDense returns the minimal exponent for each variable in a dense polynomial.
func minExponentsDense(p densePoly) map[string]int {
	if len(p) == 0 {
		return nil
	}
	vars := make(map[string]struct{})
	for key := range p {
		if key == "" {
			continue
		}
		exps := decodeMonomial(key)
		for name := range exps {
			vars[name] = struct{}{}
		}
	}
	if len(vars) == 0 {
		return nil
	}
	res := make(map[string]int, len(vars))
	for name := range vars {
		res[name] = math.MaxInt
	}
	for key := range p {
		exps := decodeMonomial(key)
		for name := range vars {
			exp := exps[name]
			if exp < res[name] {
				res[name] = exp
			}
		}
	}
	for name, exp := range res {
		if exp == math.MaxInt {
			delete(res, name)
		}
	}
	return res
}

// gatherAllCoefficients collects all coefficient values from two dense polynomials.
func gatherAllCoefficients(a, b densePoly) []*big.Rat {
	coeffs := make([]*big.Rat, 0, len(a)+len(b))
	for _, coeff := range a {
		if coeff != nil {
			coeffs = append(coeffs, coeff)
		}
	}
	for _, coeff := range b {
		if coeff != nil {
			coeffs = append(coeffs, coeff)
		}
	}
	return coeffs
}

// gcdRatList computes the greatest common divisor of a list of rational numbers.
// The result is the rational number g such that each input can be written as k*g for some rational k.
// If the list is empty, nil is returned.
func gcdRatList(rs []*big.Rat) *big.Rat {
	if len(rs) == 0 {
		return nil
	}
	var gcdNum *big.Int
	var lcmDen *big.Int
	for _, r := range rs {
		if r == nil {
			continue
		}
		// Take absolute values for numerators.
		n := new(big.Int).Set(r.Num())
		n.Abs(n)
		d := new(big.Int).Set(r.Denom())
		if gcdNum == nil {
			gcdNum = new(big.Int).Set(n)
		} else {
			gcdNum = gcdBigInt(gcdNum, n)
		}
		if lcmDen == nil {
			lcmDen = new(big.Int).Set(d)
		} else {
			lcmDen = lcmBigInt(lcmDen, d)
		}
	}
	if gcdNum == nil || lcmDen == nil {
		return nil
	}
	// If gcdNum is zero then all coefficients are zero; return zero.
	if gcdNum.Sign() == 0 {
		return new(big.Rat)
	}
	// gcd = gcdNum / lcmDen
	return new(big.Rat).SetFrac(gcdNum, lcmDen)
}

// gcdBigInt returns the greatest common divisor of two integers.
func gcdBigInt(a, b *big.Int) *big.Int {
	if a == nil {
		return new(big.Int).Set(b)
	}
	if b == nil {
		return new(big.Int).Set(a)
	}
	var u big.Int
	u.GCD(nil, nil, a, b)
	return &u
}

// lcmBigInt returns the least common multiple of two integers.
func lcmBigInt(a, b *big.Int) *big.Int {
	if a == nil {
		return b
	}
	if b == nil {
		return a
	}
	if a.Sign() == 0 || b.Sign() == 0 {
		return big.NewInt(0)
	}
	g := gcdBigInt(a, b)
	// lcm = |a * b| / g
	var ab big.Int
	ab.Mul(a, b)
	ab.Abs(&ab)
	var res big.Int
	res.Div(&ab, g)
	return &res
}

// divideDensePolyByExpAndConst divides a dense polynomial by a monomial specified by expMap and a constant factor.
// The expMap maps variable names to exponents to subtract from each term.
// The c parameter is the gcd constant; each coefficient is multiplied by 1/c.
func divideDensePolyByExpAndConst(p densePoly, expMap map[string]int, c *big.Rat) densePoly {
	if len(p) == 0 {
		return nil
	}
	if c == nil || c.Sign() == 0 {
		return p
	}
	inv := new(big.Rat).Inv(c)
	res := make(densePoly)
	for key, coeff := range p {
		// Copy the exponent map for this monomial.
		exps := decodeMonomial(key)
		// Reduce exponents by expMap.
		for name, expG := range expMap {
			if e, ok := exps[name]; ok {
				newExp := e - expG
				if newExp > 0 {
					exps[name] = newExp
				} else {
					delete(exps, name)
				}
			}
		}
		newKey := encodeMonomial(exps)
		// Multiply coefficient by inv (i.e., divide by gcd constant).
		newCoeff := new(big.Rat).Mul(coeff, inv)
		if existing, ok := res[newKey]; ok {
			existing.Add(existing, newCoeff)
		} else {
			res[newKey] = new(big.Rat).Set(newCoeff)
		}
	}
	// Remove zero coefficients.
	for key, coeff := range res {
		if coeff.Sign() == 0 {
			delete(res, key)
		}
	}
	return res
}

// InterpolatePolyOverField computes the Lagrange interpolation polynomial
// given points (x_i, y_i).
// It assumes x_i are distinct constants (Rational).
// Returns a PolyOverField in variable "z" (or specified).
func InterpolatePolyOverField(points map[*big.Rat]*big.Rat, variable string) (*PolyOverField, error) {
	normalized, err := normalizeRatInterpolationPoints(points)
	if err != nil {
		return nil, err
	}
	if len(normalized) == 0 {
		return NewPolyOverFieldZero(), nil
	}
	if len(normalized) >= subproductInterpolationThreshold {
		return interpolateRatPointsSubproduct(normalized, variable)
	}
	return interpolateRatPointsLagrange(normalized, variable)
}

// InterpolatePolyOverFieldRational computes Lagrange interpolation for RationalFunc values.
// points maps x_i (const Rational) -> y_i (RationalFunc).
// Returns a PolyOverField in `variable` with RationalFunc coefficients.
func InterpolatePolyOverFieldRational(points map[*big.Rat]*RationalFunc, variable string) (*PolyOverField, error) {
	normalized, err := normalizeRFInterpolationPoints(points)
	if err != nil {
		return nil, err
	}
	if len(normalized) == 0 {
		return NewPolyOverFieldZero(), nil
	}
	if len(normalized) >= subproductInterpolationThreshold {
		return interpolateRFPointsSubproduct(normalized, variable)
	}
	return interpolateRFPointsLagrange(normalized, variable)
}
