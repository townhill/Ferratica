// algebraic/cyclotomic_field.go
//
// Exact arithmetic in the cyclotomic field Q(zeta_m) = Q[t]/(Phi_m(t)) — plan R3.1 of
// implementation_plan_research_grade_certificates_knapsack_cyclotomic.md.
//
// Elements are represented canonically as dense big.Rat coefficient vectors of length
// phi(m) = deg(Phi_m), reduced modulo the (monic, irreducible over Q) cyclotomic polynomial.
// All operations are exact: addition/multiplication with reduction by long division,
// inversion by the extended Euclidean algorithm in Q[t] (always invertible for nonzero
// elements since Phi_m is irreducible), conjugations sigma_a: zeta -> zeta^a for
// gcd(a, m) = 1 (precomputed power tables), and norms/traces as products/sums over the full
// Galois orbit. NO floating-point arithmetic appears anywhere (plan invariant 5): complex
// embeddings, if ever needed, are display-only and live elsewhere.
//
// Purpose: the residue fields of the Rothstein-Trager log part on radical curves y^D = M(x)
// with D >= 3 contain zeta_D (the R1.0 corpus confirmed every in-budget declined piece has
// D = 3); this layer supplies the exact constant arithmetic those residues require (R3.2).

package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// CyclotomicField is Q(zeta_m) with precomputed reduction and conjugation data.
type CyclotomicField struct {
	M   int
	deg int        // phi(m) = deg(Phi_m)
	phi []*big.Rat // monic Phi_m coefficients, phi[i] is the t^i coefficient, len = deg+1
	// powers[j] = t^j reduced mod Phi_m for 0 <= j < m (so conjugations are table lookups).
	powers [][]*big.Rat
}

// CyclotomicElement is an element of F, canonically reduced: coeffs[i] multiplies zeta^i,
// len(coeffs) == F.deg.
type CyclotomicElement struct {
	F      *CyclotomicField
	coeffs []*big.Rat
}

// NewCyclotomicField constructs Q(zeta_m) for m >= 2 from the exact cyclotomic polynomial.
func NewCyclotomicField(m int) (*CyclotomicField, error) {
	if m < 2 {
		return nil, fmt.Errorf("NewCyclotomicField: need m >= 2, got %d", m)
	}
	pof, err := polynomial.CyclotomicPolynomial(m, "t")
	if err != nil {
		return nil, fmt.Errorf("NewCyclotomicField: %w", err)
	}
	deg := pof.Degree()
	if deg < 1 {
		return nil, fmt.Errorf("NewCyclotomicField: degenerate Phi_%d", m)
	}
	phi := make([]*big.Rat, deg+1)
	for i := range phi {
		phi[i] = new(big.Rat)
	}
	if pof.Const != nil {
		c, ok := ratFuncConstValue(pof.Const)
		if !ok {
			return nil, fmt.Errorf("NewCyclotomicField: non-constant Phi coefficient")
		}
		phi[0] = c
	}
	for term := pof.Head; term != nil; term = term.Next {
		c, ok := ratFuncConstValue(term.Coeff)
		if !ok {
			return nil, fmt.Errorf("NewCyclotomicField: non-constant Phi coefficient")
		}
		if term.Exp < 0 || term.Exp > deg {
			return nil, fmt.Errorf("NewCyclotomicField: bad Phi exponent %d", term.Exp)
		}
		phi[term.Exp] = c
	}
	if phi[deg].Cmp(big.NewRat(1, 1)) != 0 {
		return nil, fmt.Errorf("NewCyclotomicField: Phi_%d is not monic", m)
	}
	f := &CyclotomicField{M: m, deg: deg, phi: phi}

	// Precompute t^j mod Phi for j = 0..m-1 (enough for any conjugation target a*i mod m).
	f.powers = make([][]*big.Rat, m)
	cur := make([]*big.Rat, deg)
	for i := range cur {
		cur[i] = new(big.Rat)
	}
	cur[0] = big.NewRat(1, 1)
	f.powers[0] = cloneRatVec(cur)
	for j := 1; j < m; j++ {
		cur = f.mulByT(cur)
		f.powers[j] = cloneRatVec(cur)
	}
	return f, nil
}

// Degree returns phi(m).
func (f *CyclotomicField) Degree() int { return f.deg }

func ratFuncConstValue(rf *polynomial.RationalFunc) (*big.Rat, bool) {
	if rf == nil || rf.Num == nil || !rf.Num.IsConstant() || rf.Num.Const == nil {
		return nil, false
	}
	if rf.Den != nil && !rf.Den.IsOne() {
		return nil, false
	}
	return new(big.Rat).Set(rf.Num.Const), true
}

func cloneRatVec(v []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(v))
	for i := range v {
		out[i] = new(big.Rat).Set(v[i])
	}
	return out
}

// mulByT multiplies a reduced coefficient vector by t and reduces mod Phi (monic).
func (f *CyclotomicField) mulByT(c []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, f.deg)
	for i := range out {
		out[i] = new(big.Rat)
	}
	carry := new(big.Rat).Set(c[f.deg-1]) // coefficient of t^deg after the shift
	for i := f.deg - 1; i >= 1; i-- {
		out[i].Set(c[i-1])
	}
	// t^deg = -(phi[0] + phi[1] t + ... + phi[deg-1] t^(deg-1)) since Phi is monic.
	if carry.Sign() != 0 {
		for i := 0; i < f.deg; i++ {
			out[i].Sub(out[i], new(big.Rat).Mul(carry, f.phi[i]))
		}
	}
	return out
}

// Zero, One, FromRat, Zeta construct canonical elements.
func (f *CyclotomicField) Zero() *CyclotomicElement {
	c := make([]*big.Rat, f.deg)
	for i := range c {
		c[i] = new(big.Rat)
	}
	return &CyclotomicElement{F: f, coeffs: c}
}

func (f *CyclotomicField) One() *CyclotomicElement { return f.FromRat(big.NewRat(1, 1)) }

func (f *CyclotomicField) FromRat(r *big.Rat) *CyclotomicElement {
	e := f.Zero()
	e.coeffs[0] = new(big.Rat).Set(r)
	return e
}

// Zeta returns the generator zeta_m.
func (f *CyclotomicField) Zeta() *CyclotomicElement {
	return &CyclotomicElement{F: f, coeffs: cloneRatVec(f.powers[1%f.M])}
}

// ZetaPow returns zeta_m^j for any integer j (reduced mod m).
func (f *CyclotomicField) ZetaPow(j int) *CyclotomicElement {
	jm := ((j % f.M) + f.M) % f.M
	return &CyclotomicElement{F: f, coeffs: cloneRatVec(f.powers[jm])}
}

func (e *CyclotomicElement) Clone() *CyclotomicElement {
	return &CyclotomicElement{F: e.F, coeffs: cloneRatVec(e.coeffs)}
}

func (e *CyclotomicElement) IsZero() bool {
	for _, c := range e.coeffs {
		if c.Sign() != 0 {
			return false
		}
	}
	return true
}

// Equal is canonical-form equality (the representation is reduced by construction).
func (e *CyclotomicElement) Equal(o *CyclotomicElement) bool {
	if e == nil || o == nil || e.F != o.F {
		return false
	}
	for i := range e.coeffs {
		if e.coeffs[i].Cmp(o.coeffs[i]) != 0 {
			return false
		}
	}
	return true
}

func (e *CyclotomicElement) Add(o *CyclotomicElement) *CyclotomicElement {
	out := e.F.Zero()
	for i := range out.coeffs {
		out.coeffs[i].Add(e.coeffs[i], o.coeffs[i])
	}
	return out
}

func (e *CyclotomicElement) Sub(o *CyclotomicElement) *CyclotomicElement {
	out := e.F.Zero()
	for i := range out.coeffs {
		out.coeffs[i].Sub(e.coeffs[i], o.coeffs[i])
	}
	return out
}

func (e *CyclotomicElement) Neg() *CyclotomicElement {
	out := e.F.Zero()
	for i := range out.coeffs {
		out.coeffs[i].Neg(e.coeffs[i])
	}
	return out
}

// Mul multiplies exactly: full convolution then reduction mod Phi via repeated mulByT.
func (e *CyclotomicElement) Mul(o *CyclotomicElement) *CyclotomicElement {
	f := e.F
	// acc holds the running reduction of e * t^i.
	acc := cloneRatVec(e.coeffs)
	out := f.Zero()
	for i := 0; i < f.deg; i++ {
		ci := o.coeffs[i]
		if ci.Sign() != 0 {
			for k := 0; k < f.deg; k++ {
				out.coeffs[k].Add(out.coeffs[k], new(big.Rat).Mul(ci, acc[k]))
			}
		}
		if i+1 < f.deg {
			acc = f.mulByT(acc)
		}
	}
	return out
}

// Inv inverts a nonzero element by the extended Euclidean algorithm in Q[t] against Phi_m
// (irreducible over Q, so the gcd is a nonzero constant).
func (e *CyclotomicElement) Inv() (*CyclotomicElement, error) {
	if e.IsZero() {
		return nil, fmt.Errorf("CyclotomicElement.Inv: zero element")
	}
	f := e.F
	// r0 = Phi (degree deg), r1 = e (degree < deg); track s only for r1's cofactor:
	// s0 = 0, s1 = 1 with invariant r_i = s_i * e (mod Phi).
	r0 := append(cloneRatVec(f.phi[:f.deg]), new(big.Rat).Set(f.phi[f.deg]))
	r1 := trimRatPoly(cloneRatVec(e.coeffs))
	s0 := []*big.Rat{}
	s1 := []*big.Rat{big.NewRat(1, 1)}
	for len(r1) > 0 {
		q, r := ratPolyDivMod(r0, r1)
		r0, r1 = r1, r
		s0, s1 = s1, ratPolySub(s0, ratPolyMul(q, s1))
	}
	if len(r0) != 1 {
		return nil, fmt.Errorf("CyclotomicElement.Inv: gcd with Phi_%d is non-constant (element not invertible?)", f.M)
	}
	invConst := new(big.Rat).Inv(r0[0])
	s0 = ratPolyScale(s0, invConst)
	// Reduce s0 mod Phi into the canonical basis.
	out := f.Zero()
	if len(s0) > 0 {
		acc := f.Zero().coeffs
		acc[0] = big.NewRat(1, 1) // t^0
		cur := acc
		for i := 0; i < len(s0); i++ {
			if s0[i].Sign() != 0 {
				for k := 0; k < f.deg; k++ {
					out.coeffs[k].Add(out.coeffs[k], new(big.Rat).Mul(s0[i], cur[k]))
				}
			}
			if i+1 < len(s0) {
				cur = f.mulByT(cur)
			}
		}
	}
	return out, nil
}

// Conj applies sigma_a: zeta -> zeta^a, which is a field automorphism iff gcd(a, m) = 1.
func (e *CyclotomicElement) Conj(a int) (*CyclotomicElement, error) {
	f := e.F
	am := ((a % f.M) + f.M) % f.M
	if gcdIntCyc(am, f.M) != 1 {
		return nil, fmt.Errorf("CyclotomicElement.Conj: gcd(%d, %d) != 1", a, f.M)
	}
	out := f.Zero()
	for i := 0; i < f.deg; i++ {
		ci := e.coeffs[i]
		if ci.Sign() == 0 {
			continue
		}
		target := f.powers[(am*i)%f.M]
		for k := 0; k < f.deg; k++ {
			out.coeffs[k].Add(out.coeffs[k], new(big.Rat).Mul(ci, target[k]))
		}
	}
	return out, nil
}

// GaloisGroup returns the residues a (1 <= a < m, gcd(a, m) = 1) indexing the automorphisms.
func (f *CyclotomicField) GaloisGroup() []int {
	var out []int
	for a := 1; a < f.M; a++ {
		if gcdIntCyc(a, f.M) == 1 {
			out = append(out, a)
		}
	}
	return out
}

// Norm is the product over the full Galois orbit; the result is rational and is returned as
// a *big.Rat (with an internal consistency check that all non-constant coordinates vanish).
func (e *CyclotomicElement) Norm() (*big.Rat, error) {
	prod := e.F.One()
	for _, a := range e.F.GaloisGroup() {
		conj, err := e.Conj(a)
		if err != nil {
			return nil, err
		}
		prod = prod.Mul(conj)
	}
	for i := 1; i < e.F.deg; i++ {
		if prod.coeffs[i].Sign() != 0 {
			return nil, fmt.Errorf("CyclotomicElement.Norm: non-rational norm (internal error)")
		}
	}
	return new(big.Rat).Set(prod.coeffs[0]), nil
}

// Trace is the sum over the full Galois orbit (rational, consistency-checked).
func (e *CyclotomicElement) Trace() (*big.Rat, error) {
	sum := e.F.Zero()
	for _, a := range e.F.GaloisGroup() {
		conj, err := e.Conj(a)
		if err != nil {
			return nil, err
		}
		sum = sum.Add(conj)
	}
	for i := 1; i < e.F.deg; i++ {
		if sum.coeffs[i].Sign() != 0 {
			return nil, fmt.Errorf("CyclotomicElement.Trace: non-rational trace (internal error)")
		}
	}
	return new(big.Rat).Set(sum.coeffs[0]), nil
}

// String renders the canonical form (display only).
func (e *CyclotomicElement) String() string {
	s := ""
	for i := e.F.deg - 1; i >= 0; i-- {
		c := e.coeffs[i]
		if c.Sign() == 0 {
			continue
		}
		term := c.RatString()
		switch i {
		case 0:
		case 1:
			term += "*z"
		default:
			term += fmt.Sprintf("*z^%d", i)
		}
		if s == "" {
			s = term
		} else if c.Sign() >= 0 {
			s += " + " + term
		} else {
			s += " " + term // RatString carries the minus sign
		}
	}
	if s == "" {
		return "0"
	}
	return s
}

// --- dense Q[t] helpers (local; trimmed, little-endian coefficient slices) ---

func trimRatPoly(p []*big.Rat) []*big.Rat {
	n := len(p)
	for n > 0 && p[n-1].Sign() == 0 {
		n--
	}
	return p[:n]
}

func ratPolyDivMod(a, b []*big.Rat) (q, r []*big.Rat) {
	a = trimRatPoly(cloneRatVec(a))
	b = trimRatPoly(b)
	if len(b) == 0 {
		panic("ratPolyDivMod: division by zero polynomial")
	}
	if len(a) < len(b) {
		return []*big.Rat{}, a
	}
	q = make([]*big.Rat, len(a)-len(b)+1)
	for i := range q {
		q[i] = new(big.Rat)
	}
	lcInv := new(big.Rat).Inv(b[len(b)-1])
	r = a
	for len(r) >= len(b) && len(r) > 0 {
		shift := len(r) - len(b)
		coef := new(big.Rat).Mul(r[len(r)-1], lcInv)
		q[shift].Set(coef)
		for i := 0; i < len(b); i++ {
			r[shift+i].Sub(r[shift+i], new(big.Rat).Mul(coef, b[i]))
		}
		r = trimRatPoly(r)
	}
	return q, r
}

func ratPolyMul(a, b []*big.Rat) []*big.Rat {
	a, b = trimRatPoly(a), trimRatPoly(b)
	if len(a) == 0 || len(b) == 0 {
		return []*big.Rat{}
	}
	out := make([]*big.Rat, len(a)+len(b)-1)
	for i := range out {
		out[i] = new(big.Rat)
	}
	for i := range a {
		if a[i].Sign() == 0 {
			continue
		}
		for j := range b {
			out[i+j].Add(out[i+j], new(big.Rat).Mul(a[i], b[j]))
		}
	}
	return trimRatPoly(out)
}

func ratPolySub(a, b []*big.Rat) []*big.Rat {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make([]*big.Rat, n)
	for i := range out {
		out[i] = new(big.Rat)
		if i < len(a) {
			out[i].Add(out[i], a[i])
		}
		if i < len(b) {
			out[i].Sub(out[i], b[i])
		}
	}
	return trimRatPoly(out)
}

func ratPolyScale(a []*big.Rat, s *big.Rat) []*big.Rat {
	out := cloneRatVec(a)
	for i := range out {
		out[i].Mul(out[i], s)
	}
	return trimRatPoly(out)
}

func gcdIntCyc(a, b int) int {
	for b != 0 {
		a, b = b, a%b
	}
	if a < 0 {
		return -a
	}
	return a
}
