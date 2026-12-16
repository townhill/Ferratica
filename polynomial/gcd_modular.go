package polynomial

import (
	"fmt"
	"math/big"
	"os"
	"strings"
	"sync/atomic"
)

// PolyGCDBackend controls which backend PolyGCDTuned uses.
type PolyGCDBackend int32

const (
	PolyGCDBackendAuto PolyGCDBackend = iota
	PolyGCDBackendEuclidean
	PolyGCDBackendModular
)

var polyGCDBackendMode atomic.Int32

// SetPolyGCDBackend sets the global GCD backend used by PolyGCDTuned.
// Intended for tests and benchmarking.
func SetPolyGCDBackend(backend PolyGCDBackend) {
	switch backend {
	case PolyGCDBackendAuto, PolyGCDBackendEuclidean, PolyGCDBackendModular:
		polyGCDBackendMode.Store(int32(backend))
	default:
		polyGCDBackendMode.Store(int32(PolyGCDBackendAuto))
	}
}

func currentPolyGCDBackend() PolyGCDBackend {
	// Environment override for CLI/session-level selection.
	// Supported values: auto, euclid, modular.
	env := strings.TrimSpace(strings.ToLower(os.Getenv("BRONSTEIN_GCD_BACKEND")))
	switch env {
	case "", "auto":
		// Use configured backend below.
	case "euclid", "euclidean":
		return PolyGCDBackendEuclidean
	case "mod", "modular":
		return PolyGCDBackendModular
	}

	switch PolyGCDBackend(polyGCDBackendMode.Load()) {
	case PolyGCDBackendEuclidean:
		return PolyGCDBackendEuclidean
	case PolyGCDBackendModular:
		return PolyGCDBackendModular
	default:
		return PolyGCDBackendAuto
	}
}

// PolyGCDTuned computes gcd(a,b) with an auto-tuned backend.
//
// In modular mode it attempts a lucky-prime modular reconstruction for
// large constant-coefficient univariate inputs, then verifies exact divisibility
// over Q[x]. If reconstruction is inconclusive, it falls back to Euclidean GCD.
func PolyGCDTuned(a, b *PolyOverField) (*PolyOverField, error) {
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)
	if a.IsZero() || b.IsZero() {
		return PolyGCD(a, b)
	}
	if _, err := resolveFieldVarErr(b, a); err != nil {
		return nil, err
	}

	backend := currentPolyGCDBackend()
	if backend == PolyGCDBackendEuclidean {
		return PolyGCD(a, b)
	}

	modularWanted := backend == PolyGCDBackendModular
	if !modularWanted {
		modularWanted = shouldUseModularGCDHeuristic(a, b)
	}
	if modularWanted {
		g, ok, err := polyGCDModularReconstruct(a, b)
		if err != nil && backend == PolyGCDBackendModular {
			// In forced modular mode, preserve diagnostics but still keep correctness fallback.
			_ = err
		}
		if ok && g != nil {
			return g, nil
		}
		if canUseBivariateModularGCD(a, b) {
			if gb, berr := PolyGCDBivariateModularSmallPrimes(a, b); berr == nil && gb != nil && !gb.IsZero() {
				return gb, nil
			}
		}
	}
	return PolyGCD(a, b)
}

func shouldUseModularGCDHeuristic(a, b *PolyOverField) bool {
	// Keep this conservative: only trigger for larger constant-coefficient polynomials.
	intA, _, errA := toIntPoly(a)
	intB, _, errB := toIntPoly(b)
	if errA != nil || errB != nil {
		return false
	}
	if intA == nil || intB == nil {
		return false
	}
	if intA.Degree() < 8 || intB.Degree() < 8 {
		return false
	}
	return maxCoeffBitLenPolyInt(intA) >= 80 || maxCoeffBitLenPolyInt(intB) >= 80
}

// Modular gcd parameters. The primes are taken downward from the Mersenne prime 2^61-1, the
// word-size choice of Brown 1971 (43), p.492: a prime of that size is almost never unlucky, and
// each one adds 60 bits to the reconstruction modulus.
const (
	modularGCDFirstPrimeBits = 61
	modularGCDBitsPerPrime   = 60
	// modularGCDSpareTrials is the allowance, beyond the primes the coefficient bound asks for,
	// for primes that divide a leading coefficient or turn out unlucky. It is a hang guard, not
	// a mathematical bound: exhausting it declines (ok = false) and the caller computes the gcd
	// exactly.
	modularGCDSpareTrials = 96
)

// polyGCDModularReconstruct computes gcd(a, b) for a, b in Q[x] from images modulo primes,
// following Algorithm M of Brown 1971 (pp.490-491) in its univariate case. It returns the monic
// gcd and ok = true, or ok = false when it does not decide. ok = false is never a verdict: the
// caller must then compute the gcd exactly.
//
// What makes an ok = true result exact:
//   - A prime that divides neither leading coefficient gives an image gcd of degree at least
//     deg gcd(a, b) (p.490). So an image of degree 0 proves the gcd constant (step (9)), and an
//     image of higher degree than one already seen is unlucky and dropped.
//   - Each image is scaled to the leading coefficient gbar = gcd(lc(a), lc(b)) (steps (3), (7),
//     (8)), which the leading coefficient of the true gcd divides. The images then agree with
//     one integer polynomial whose primitive part is the gcd, also when the monic gcd has
//     non-integer coefficients.
//   - A candidate is returned only after it divides both inputs exactly (steps (12)-(13)). A
//     common divisor whose degree is the least image degree is the gcd.
func polyGCDModularReconstruct(a, b *PolyOverField) (*PolyOverField, bool, error) {
	intA, _, err := toIntPoly(a)
	if err != nil {
		return nil, false, nil
	}
	intB, _, err := toIntPoly(b)
	if err != nil {
		return nil, false, nil
	}
	intA = primitiveNormalizedPolyInt(intA)
	intB = primitiveNormalizedPolyInt(intB)
	if intA == nil || intB == nil {
		return nil, false, nil
	}
	varName := a.Var
	if varName == "" {
		varName = b.Var
	}
	if varName == "" {
		return nil, false, nil
	}

	images := &modularGCDImages{
		gbar:      new(big.Int).GCD(nil, nil, intA.LeadingCoeff(), intB.LeadingCoeff()),
		targetDeg: -1,
	}
	worstBound := modularGCDBound(intA, intB, min(intA.Degree(), intB.Degree()))
	maxTrials := modularGCDSpareTrials + worstBound.BitLen()/modularGCDBitsPerPrime
	p := new(big.Int).Lsh(big.NewInt(1), modularGCDFirstPrimeBits) // previousPrime gives 2^61-1 first

	for trial := 0; trial < maxTrials; trial++ {
		p = previousPrime(p)
		// Brown step (6): the prime may divide neither leading coefficient.
		if new(big.Int).Mod(intA.LeadingCoeff(), p).Sign() == 0 ||
			new(big.Int).Mod(intB.LeadingCoeff(), p).Sign() == 0 {
			continue
		}
		gp, err := toModP(intA, p).GCD(toModP(intB, p))
		if err != nil || gp.Degree() < 0 {
			continue
		}
		if gp.Degree() == 0 {
			return NewPolyOverFieldConst(rationalOne), true, nil
		}
		if !images.absorb(gp, p) {
			continue
		}
		pastBound := images.modulus.Cmp(modularGCDBound(intA, intB, images.targetDeg)) > 0
		if !images.stable && !pastBound {
			continue
		}
		if g := images.certifiedCandidate(intA, intB, varName); g != nil {
			return g, true, nil
		}
		if pastBound {
			// The modulus exceeds the coefficient bound of the scaled gcd and the candidate
			// still does not divide: the images of this degree come from unlucky primes (Brown
			// p.491, step (12): "unless e > d"). Only a lower degree can be the gcd's.
			images.refuteDegree()
		}
	}
	return nil, false, nil
}

// modularGCDImages is the Chinese-remainder state of polyGCDModularReconstruct: the images of
// least degree seen so far, combined coefficient by coefficient.
type modularGCDImages struct {
	gbar      *big.Int   // gcd of the two leading coefficients
	targetDeg int        // least image degree seen; -1 before the first image
	refuted   bool       // targetDeg is known to exceed deg gcd; only a lower degree is kept
	residues  []*big.Int // coefficients x^0..x^targetDeg modulo modulus
	modulus   *big.Int
	stable    bool // the last prime did not change the balanced candidate
}

// absorb adds the image gcd gp modulo p and reports whether the state changed. An image of
// higher degree than the least one seen is unlucky and ignored (Brown step (9)).
func (m *modularGCDImages) absorb(gp *PolyModP, p *big.Int) bool {
	deg := gp.Degree()
	if m.targetDeg >= 0 && (deg > m.targetDeg || (deg == m.targetDeg && m.refuted)) {
		return false
	}
	lcInv := new(big.Int).ModInverse(gp.Coeffs[deg], p)
	if lcInv == nil {
		return false
	}
	scale := new(big.Int).Mul(m.gbar, lcInv)
	image := make([]*big.Int, deg+1)
	for i := range image {
		c := new(big.Int).Mul(gp.Coeffs[i], scale)
		image[i] = c.Mod(c, p)
	}
	if m.targetDeg < 0 || deg < m.targetDeg {
		m.targetDeg, m.refuted = deg, false
		m.residues, m.modulus, m.stable = image, new(big.Int).Set(p), false
		return true
	}
	before := m.balanced()
	combined := make([]*big.Int, deg+1)
	for i := range image {
		next, err := crtCombine(m.residues[i], m.modulus, image[i], p)
		if err != nil {
			return false
		}
		combined[i] = next
	}
	m.residues = combined
	m.modulus = new(big.Int).Mul(m.modulus, p)
	m.stable = equalBigIntSlices(before, m.balanced())
	return true
}

// refuteDegree discards the images of the current degree, which came from unlucky primes.
func (m *modularGCDImages) refuteDegree() {
	m.refuted, m.residues, m.modulus, m.stable = true, nil, nil, false
}

// balanced returns the combined coefficients as integers of least absolute value.
func (m *modularGCDImages) balanced() []*big.Int {
	out := make([]*big.Int, len(m.residues))
	for i, r := range m.residues {
		out[i] = balancedResidue(r, m.modulus)
	}
	return out
}

// certifiedCandidate returns the monic polynomial read off the current images if it divides both
// inputs exactly, and nil otherwise.
func (m *modularGCDImages) certifiedCandidate(intA, intB *PolyInt, varName string) *PolyOverField {
	coeffs := m.balanced()
	if len(coeffs) != m.targetDeg+1 || coeffs[m.targetDeg].Sign() == 0 {
		return nil
	}
	primitive := primitiveNormalizedPolyInt(&PolyInt{Coeffs: coeffs})
	if primitive.Degree() != m.targetDeg || !polyIntDivides(intA, primitive) || !polyIntDivides(intB, primitive) {
		return nil
	}
	candidate := intPolyToRational(primitive, varName)
	return candidate.Mul(NewPolyOverFieldConst(rationalOne.Div(candidate.LeadingCoeff())))
}

// polyIntDivides reports whether d divides a in Z[x], by long division that stops at the first
// leading coefficient lc(d) does not divide. For a primitive d this is divisibility in Q[x]
// (Gauss's lemma), and it is the exact check of Brown's step (13) without rational arithmetic:
// dividing by the monic form of d over Q instead cost 6 s on a degree-44 input with 1500-bit
// coefficients, all of it in fraction normalization.
func polyIntDivides(a, d *PolyInt) bool {
	dDeg := d.Degree()
	if dDeg < 0 || d.LeadingCoeff().Sign() == 0 {
		return false
	}
	rem := make([]*big.Int, len(a.Coeffs))
	for i, c := range a.Coeffs {
		rem[i] = new(big.Int).Set(c)
	}
	q, r, t := new(big.Int), new(big.Int), new(big.Int)
	for i := len(rem) - 1; i >= dDeg; i-- {
		if rem[i].Sign() == 0 {
			continue
		}
		if q.QuoRem(rem[i], d.LeadingCoeff(), r); r.Sign() != 0 {
			return false
		}
		for j, dc := range d.Coeffs {
			rem[i-dDeg+j].Sub(rem[i-dDeg+j], t.Mul(q, dc))
		}
	}
	for i := 0; i < dDeg && i < len(rem); i++ {
		if rem[i].Sign() != 0 {
			return false
		}
	}
	return true
}

// previousPrime returns the largest prime below n, for 3 <= n <= 2^62. ProbablyPrime is exact
// below 2^64, so the result is a proven prime.
func previousPrime(n *big.Int) *big.Int {
	p := new(big.Int).Sub(n, big.NewInt(1))
	for !p.ProbablyPrime(0) {
		p.Sub(p, big.NewInt(1))
	}
	return p
}

func equalBigIntSlices(a, b []*big.Int) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i].Cmp(b[i]) != 0 {
			return false
		}
	}
	return true
}

func primitiveNormalizedPolyInt(p *PolyInt) *PolyInt {
	if p == nil {
		return nil
	}
	coeffs := make([]*big.Int, len(p.Coeffs))
	for i, c := range p.Coeffs {
		coeffs[i] = new(big.Int).Set(c)
	}
	for len(coeffs) > 1 && coeffs[len(coeffs)-1].Sign() == 0 {
		coeffs = coeffs[:len(coeffs)-1]
	}
	out := &PolyInt{Coeffs: coeffs}
	if len(out.Coeffs) == 0 {
		return &PolyInt{Coeffs: []*big.Int{big.NewInt(0)}}
	}
	content := out.Content()
	if content != nil && content.Sign() != 0 && content.Cmp(big.NewInt(1)) != 0 {
		out = out.DivByConst(content)
	}
	if out.LeadingCoeff().Sign() < 0 {
		for i := range out.Coeffs {
			out.Coeffs[i] = new(big.Int).Neg(out.Coeffs[i])
		}
	}
	return out
}

func maxCoeffBitLenPolyInt(p *PolyInt) int {
	maxBits := 0
	for _, c := range p.Coeffs {
		if c == nil {
			continue
		}
		b := c.BitLen()
		if b > maxBits {
			maxBits = b
		}
	}
	return maxBits
}

func crtCombine(a, m, b, p *big.Int) (*big.Int, error) {
	if m == nil || p == nil || m.Sign() <= 0 || p.Sign() <= 0 {
		return nil, fmt.Errorf("invalid CRT modulus")
	}
	am := new(big.Int).Mod(new(big.Int).Set(a), m)
	bp := new(big.Int).Mod(new(big.Int).Set(b), p)
	mModP := new(big.Int).Mod(new(big.Int).Set(m), p)
	inv := new(big.Int).ModInverse(mModP, p)
	if inv == nil {
		return nil, fmt.Errorf("CRT modular inverse does not exist")
	}
	delta := new(big.Int).Sub(bp, new(big.Int).Mod(am, p))
	delta.Mod(delta, p)
	t := new(big.Int).Mul(delta, inv)
	t.Mod(t, p)

	res := new(big.Int).Mul(t, m)
	res.Add(res, am)
	res.Mod(res, new(big.Int).Mul(m, p))
	return res, nil
}

func balancedResidue(c, mod *big.Int) *big.Int {
	v := new(big.Int).Mod(new(big.Int).Set(c), mod)
	half := new(big.Int).Rsh(new(big.Int).Set(mod), 1)
	if v.Cmp(half) > 0 {
		v.Sub(v, mod)
	}
	return v
}

// modularGCDBound is a coefficient bound for the gcd of a and b scaled to the leading
// coefficient gcd(lc(a), lc(b)), doubled for balanced reconstruction:
// 2 * (n+1) * 2^deg * min(||a||_inf, ||b||_inf). It is a Landau-Mignotte-style bound, with (n+1)
// standing in for the factor sqrt(n+1) between the 2-norm and the max-norm.
//
// No verdict rests on it. A candidate is accepted only by exact division, and a modulus past the
// bound only makes polyGCDModularReconstruct discard images it takes for unlucky. Were the bound
// too small, the cost would be a decline and the exact gcd, never a wrong answer.
func modularGCDBound(a, b *PolyInt, deg int) *big.Int {
	m := maxAbsCoeffPolyInt(a)
	if mb := maxAbsCoeffPolyInt(b); mb.Cmp(m) < 0 {
		m = mb
	}
	if m.Sign() == 0 {
		return big.NewInt(2)
	}
	bound := new(big.Int).Lsh(m, uint(max(1, deg)+1))
	return bound.Mul(bound, big.NewInt(int64(max(a.Degree(), b.Degree())+1)))
}

func maxAbsCoeffPolyInt(p *PolyInt) *big.Int {
	maxAbs := big.NewInt(0)
	for _, c := range p.Coeffs {
		if abs := new(big.Int).Abs(c); abs.Cmp(maxAbs) > 0 {
			maxAbs = abs
		}
	}
	return maxAbs
}
