// algebraic/mixed_divisor_field.go
//
// The constant field of the mixed-case divisor machinery (mixed_divisor_*.go).
//
// A nil *mxField is k = Q(params), the field the machinery was written for: every coefficient is
// a *polynomial.RationalFunc and the arithmetic is RationalFunc arithmetic.
//
// A non-nil *mxField is k_E = E(params) with E = Q[z]/(P) a NUMBER FIELD, P irreducible over Q.
// It is the field an algebraic residue lives in: Bronstein 1990, Prop 2.13 (pp.141-142) takes the
// generators w_i in C̄k(θ, y), and a divisor D_i built from residues that are roots of P is
// defined over k_E, not over k (Trager Ch.5 §5.2, printed p.276: "to actually compute the log
// terms we will have to work in a coefficient field that contains all the roots of R").
//
// REPRESENTATION. An element of k_E is a RationalFunc in the parameters and the reserved variable
// z, in CANONICAL form: the numerator has z-degree < deg P and the denominator does not mention
// z. Since E(params) = Q(params)[z]/(P) (E is algebraic over Q), every element has exactly one
// such form. Hence, on canonical elements:
//
//   - sum, difference, negation and integer multiples are those of RationalFunc, and stay canonical;
//   - an element is zero iff its RationalFunc is zero, and two are equal iff their difference is;
//   - only products and inverses need the reduction modulo P, done by kArith (k_ladder.go:
//     polynomial.MultiplyInK and InvertInK, exact arithmetic in Q(params)[z]/(P)).
//
// So the polynomial layer (mixed_divisor_poly.go) needs the field only where it multiplies or
// inverts coefficients; everything else is shared.
//
// P MUST be irreducible over Q, or Q[z]/(P) is a product of fields (Lang, Algebra, Ch.II Cor 2.2,
// p.95) and a nonzero element need not be invertible. newMxField certifies it with the certified
// factorization and declines otherwise. An inversion that still fails (which irreducibility rules
// out) panics with mxFieldFailure; the entry points that compute over a number field recover it
// as an error, never as a verdict.
//
// TORSION BOUNDS (Trager Ch.6 §§6.2-6.3, printed pp.283-284). "Reduction modulo p" is reduction
// by a discrete valuation of the constant field that extends the p-adic valuation of Q (p.283),
// and for a constant field that is algebraic over Q(params) the factors of its defining
// polynomial modulo p "correspond to different choices of discrete valuations we can make"
// (p.284). primeHasDegreeOneValuation picks the primes p at which P has a SIMPLE root modulo p
// and p does not divide the leading coefficient of the primitive integer form of P: by Hensel's
// lemma that root lifts to a root of P in Z_p, so E embeds in Q_p and the p-adic valuation
// restricts to a valuation of E with residue field F_p. At such a prime the reduced curve is the
// reduction of the curve over Q(params), whose Jacobian order over F_p the rational route already
// computes, and Thm 6.4 / Cor 6.5 (p.283) bound the order of every torsion class over k_E by it.
package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// mxField is the constant field of the mixed divisor layer; nil is Q(params). See the file comment.
type mxField struct {
	k *kArith
	// pInt holds the primitive integer coefficients of P, index = power of z.
	pInt []*big.Int
	// pMonic holds the coefficients of P/lc(P) below the leading one, index = power of z.
	pMonic []*big.Rat
	// work meters the products and inverses that involve z, and all of them when reduce is set
	// (mxFieldWorkLimit).
	work int
	// reduce, when set, makes this the coefficient field of mixed_exponential_tower_equation.go: Q(x)
	// with algebraic FUNCTIONS (and logarithms or exponentials) adjoined, whose normal form reduce
	// computes. k, pInt and pMonic are then unset, and only the arithmetic of mixed_divisor_poly.go
	// (canon, cmul, cinv) is available.
	reduce func(*polynomial.RationalFunc) (*polynomial.RationalFunc, bool)
}

// mxFieldFailure is the panic value of an arithmetic step that could not be carried out exactly
// in a number field (an inversion that failed). It is recovered by mxFieldGuard.
type mxFieldFailure struct{ err error }

// mxFieldGuard runs fn and turns an mxFieldFailure panic into an error. Any other panic is
// re-raised.
func mxFieldGuard(fn func() error) (err error) {
	defer func() {
		if r := recover(); r != nil {
			failure, ok := r.(mxFieldFailure)
			if !ok {
				panic(r)
			}
			err = fmt.Errorf("%w: number-field arithmetic: %v", ErrMixedDivisorUnsupported, failure.err)
		}
	}()
	return fn()
}

// newMxField builds E = Q[z]/(P) for P ∈ Q[z] of degree >= 2 in the variable P.Var, certified
// irreducible over Q. It declines (error) when the coefficients are not rational numbers or the
// factorization is not certified.
func newMxField(P *polynomial.PolyOverField) (*mxField, error) {
	if P == nil || P.Var == "" || P.Degree() < 2 {
		return nil, fmt.Errorf("mixed divisor field: the defining polynomial must have degree >= 2")
	}
	d := P.Degree()
	rats := make([]*big.Rat, d+1)
	lcm := big.NewInt(1)
	for i, c := range coeffsFromPoly(P, d+1) {
		rats[i] = new(big.Rat)
		if c == nil || c.IsZero() {
			continue
		}
		v, ok := mxRFRat(c.Simplify())
		if !ok {
			return nil, fmt.Errorf("mixed divisor field: a coefficient of the defining polynomial is not a rational number")
		}
		rats[i] = v
		den := v.Denom()
		lcm.Mul(lcm, new(big.Int).Quo(den, new(big.Int).GCD(nil, nil, lcm, den)))
	}
	if rats[d].Sign() == 0 {
		return nil, fmt.Errorf("mixed divisor field: zero leading coefficient")
	}
	if !polyOverFieldIrreducibleOverQ(P) {
		return nil, fmt.Errorf("mixed divisor field: %v is not certified irreducible over Q", P)
	}
	ints := make([]*big.Int, d+1)
	content := new(big.Int)
	for i, v := range rats {
		scaled := new(big.Rat).Mul(v, new(big.Rat).SetInt(lcm))
		ints[i] = new(big.Int).Set(scaled.Num())
		content.GCD(nil, nil, content, new(big.Int).Abs(ints[i]))
	}
	if content.Sign() > 0 {
		for i := range ints {
			ints[i].Quo(ints[i], content)
		}
	}
	monic := make([]*big.Rat, d)
	for i := range monic {
		monic[i] = new(big.Rat).Quo(rats[i], rats[d])
	}
	return &mxField{k: &kArith{P: P, zVar: P.Var}, pInt: ints, pMonic: monic}, nil
}

// zVar is the reserved variable of the field ("" over Q(params)).
func (F *mxField) zVar() string {
	if F == nil {
		return ""
	}
	return F.k.zVar
}

// degree is [E : Q] (1 over Q(params)).
func (F *mxField) degree() int {
	if F == nil {
		return 1
	}
	return F.k.P.Degree()
}

// gen returns the generator z of the field.
func (F *mxField) gen() *polynomial.RationalFunc {
	return mxVarRF(F.k.zVar)
}

// canon puts an element given as any RationalFunc in z and the parameters into canonical form.
func (F *mxField) canon(a *polynomial.RationalFunc) *polynomial.RationalFunc {
	if F == nil || a == nil {
		return a
	}
	if F.reduce != nil {
		return F.normalForm(a)
	}
	if r, ok := F.canonFractionFree(a); ok {
		return r
	}
	r := F.k.red(a)
	if r == nil {
		panic(mxFieldFailure{fmt.Errorf("the denominator of %v is not invertible modulo %v", a, F.k.P)})
	}
	return r
}

// mxFieldWorkLimit caps the arithmetic one field may do, in units of kEntryTerms(a)·kEntryTerms(b)
// per product or inverse that involves z (CLAUDE.md §7 guardrail: a cost limit, never a verdict;
// past it the caller declines). The Euclidean gcds over k_E[θ] that find the places of an orbit
// (mixedPlaceData.cut) let the coefficients grow in x, and nothing else bounds them.
//
// MEASURED on y² = x² + log(x) unless noted, for the residues named (units, seconds in the gcds):
//
//	z^4 − 2z^2 − 1                         1.8e3     < 0.1
//	degree 6, genus 1, non-elementary      1.5e3     < 0.1
//	z^4 − 2z^2 − 1 on y² = x² + log(x)^3   6.0e3     < 0.1
//	z^4 + z − 1                            4.6e5     2.1
//	z^3 − z − 1 on y² = x² + log(x)^3      3.2e5     1.1
//	z^5 − z − 1                            3.2e6    21.7
//	reduce, s² = x²+1, five poles over log(x)  1.0e6     8.5 (TestMixedTowerLevelSolve's largest: 2e4)
//
// The limit is about five times the largest of these, some two minutes. The correct version
// needs no cap: it takes those gcds by evaluation and interpolation in x and certifies them by
// exact division (Brown 1971, Algorithm P), which keeps the coefficients small.
const mxFieldWorkLimit = 1 << 24

// charge meters one operation on a and b, and gives up past mxFieldWorkLimit.
func (F *mxField) charge(a, b *polynomial.RationalFunc) {
	F.work += kEntryTerms(a) * kEntryTerms(b)
	if F.work > mxFieldWorkLimit {
		if F.reduce != nil {
			panic(mxFieldFailure{fmt.Errorf("the arithmetic modulo the relations of the field exceeded its work limit")})
		}
		panic(mxFieldFailure{fmt.Errorf("the arithmetic modulo %v exceeded its work limit", F.k.P)})
	}
}

// normalForm applies reduce, and gives up when it declines.
func (F *mxField) normalForm(a *polynomial.RationalFunc) *polynomial.RationalFunc {
	r, ok := F.reduce(a)
	if !ok {
		panic(mxFieldFailure{fmt.Errorf("no normal form of a coefficient modulo the relations of the field")})
	}
	return r
}

// cmul multiplies two coefficients.
func (F *mxField) cmul(a, b *polynomial.RationalFunc) *polynomial.RationalFunc {
	if F == nil {
		return a.Mul(b)
	}
	if F.reduce != nil {
		F.charge(a, b)
		return F.normalForm(a.Mul(b))
	}
	// A factor free of z needs no reduction: the product keeps z-degree < deg P over a z-free
	// denominator.
	if !mxRFContainsVar(a, F.k.zVar) || !mxRFContainsVar(b, F.k.zVar) {
		return a.Mul(b)
	}
	F.charge(a, b)
	if r, ok := F.mulCanonical(a, b); ok {
		return r
	}
	r := F.k.mul(a, b)
	if r == nil {
		panic(mxFieldFailure{fmt.Errorf("product modulo %v failed", F.k.P)})
	}
	return r
}

// cinv inverts a nonzero coefficient.
func (F *mxField) cinv(a *polynomial.RationalFunc) *polynomial.RationalFunc {
	if F != nil && F.reduce != nil {
		F.charge(a, a)
		return F.normalForm(a.Inv())
	}
	if F == nil || !mxRFContainsVar(a, F.k.zVar) {
		return a.Inv()
	}
	F.charge(a, a)
	if r, ok := F.invFractionFree(a); ok {
		return r
	}
	r, err := F.k.inv(a)
	if err != nil || r == nil {
		panic(mxFieldFailure{fmt.Errorf("inverse of %v modulo %v: %v", a, F.k.P, err)})
	}
	return r
}

// primeHasDegreeOneValuation reports whether E has a discrete valuation over the prime p with
// residue field F_p, certified by a simple root of P modulo p (see the file comment). Over
// Q(params) every prime qualifies.
func (F *mxField) primeHasDegreeOneValuation(p int64) bool {
	if F == nil {
		return true
	}
	if p < 2 {
		return false
	}
	bp := big.NewInt(p)
	d := len(F.pInt) - 1
	coef := make([]int64, d+1)
	for i, c := range F.pInt {
		coef[i] = new(big.Int).Mod(c, bp).Int64()
	}
	if coef[d] == 0 {
		return false
	}
	for a := int64(0); a < p; a++ {
		val, der := int64(0), int64(0)
		for i := d; i >= 0; i-- {
			der = (der*a + val) % p
			val = (val*a + coef[i]) % p
		}
		if val == 0 && der != 0 {
			return true
		}
	}
	return false
}

// canonPoly puts every coefficient of a into canonical form.
func (F *mxField) canonPoly(a mxPoly) mxPoly {
	if F == nil {
		return a
	}
	out := make(mxPoly, len(a))
	for i := range a {
		out[i] = F.canon(mxAt(a, i))
	}
	return mxDense(out)
}

// The functions below are the polynomial layer over Q(params): the arithmetic of a nil *mxField
// under the names every caller outside the curve layer uses.

var mxRationals *mxField

func mxScale(a mxPoly, c *polynomial.RationalFunc) mxPoly { return mxRationals.scale(a, c) }
func mxMul(a, b mxPoly) mxPoly                            { return mxRationals.mul(a, b) }
func mxDivMod(a, b mxPoly) (mxPoly, mxPoly, error)        { return mxRationals.divMod(a, b) }
func mxMod(a, m mxPoly) mxPoly                            { return mxRationals.mod(a, m) }
func mxExactDiv(a, b mxPoly) (mxPoly, bool)               { return mxRationals.exactDiv(a, b) }
func mxMonic(a mxPoly) mxPoly                             { return mxRationals.monic(a) }
func mxGCD(a, b mxPoly) mxPoly                            { return mxRationals.gcd(a, b) }
func mxCoprime(a, b mxPoly) bool                          { return mxRationals.coprime(a, b) }
func mxInvMod(a, m mxPoly) (mxPoly, bool)                 { return mxRationals.invMod(a, m) }
func mxPow(a mxPoly, e int) mxPoly                        { return mxRationals.pow(a, e) }

func mxRefineByMultiplicity(p, b mxPoly) []mxPiece { return mxRationals.refineByMultiplicity(p, b) }

func mxFromRF(r *polynomial.RationalFunc, v string) (mxPoly, mxPoly, error) {
	return mxRationals.fromRF(r, v)
}

func mxPolyFromRF(r *polynomial.RationalFunc, v string) (mxPoly, error) {
	return mxRationals.polyFromRF(r, v)
}

func mxNullspace(rows [][]*polynomial.RationalFunc, ncols int) [][]*polynomial.RationalFunc {
	return mxRationals.nullspace(rows, ncols)
}

func mxYDivMonic(a, b mxYPoly, M mxPoly) (mxYPoly, mxYPoly, error) {
	return mxRationals.yDivMonic(a, b, M)
}

func mxYReduceCoeffs(a mxYPoly, M mxPoly) mxYPoly { return mxRationals.yReduceCoeffs(a, M) }

func mxLCM(a, b mxPoly) mxPoly { return mxRationals.lcm(a, b) }

// reductionNote is the sentence a torsion certificate adds when the constants are a number
// field: which valuations the two primes stand for.
func (F *mxField) reductionNote() string {
	if F == nil {
		return ""
	}
	return fmt.Sprintf(" (the constants are Q[%s]/(%v); each prime is taken with a valuation of residue degree one, given by a simple root of that polynomial modulo the prime: Trager Ch.6 §6.3, p.284)", F.k.zVar, F.k.P)
}
