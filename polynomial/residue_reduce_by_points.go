package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"math/rand"
	"sync/atomic"
)

// The residue criterion without a resultant over k(z) (Ferratica-zm7jq).
//
// ResidueReduce (Bronstein, box p.153) takes h = a/d, d normal, and the polynomial
// r(z) = resultant_t(a - z*Dd, d), whose roots are the residues of h. The box computes r by a remainder
// sequence over k(z). For D(atan(u*v)) = D(u*v)/(1 + u^2*v^2), with u and v from different generators, that
// sequence leaves its work budget although d is quadratic: r has coefficients in all the generators below t
// before its squarefree part turns out to be 4*z^2 + 1.
//
// By Theorem 5.6.1(ii) (p.149) only one thing is asked of r: are its roots constants? The residues are the
// eigenvalues of multiplication by a/Dd in k[t]/(d), a free k-module of rank n = deg(d), and
//
//	chi(z) = its characteristic polynomial, monic of degree n, coefficients in k,
//
// equals r up to a unit of k. All residues are constants iff chi has constant coefficients. (If the roots are
// constants, so are the symmetric functions of them; a root of a polynomial with constant coefficients is
// algebraic over Const(k), hence a constant.)
//
// 1. A CANDIDATE FROM POINTS. Give the generators below t values at which a, d and Dd are defined, lc(d) != 0
// and Dd is invertible modulo d. That is a ring homomorphism from the subring of k whose denominators do not
// vanish there, and it maps chi to the characteristic polynomial of the images. A constant of k = C(x)(t_1..)
// is an element of C, so it is mapped to itself. Hence:
//
//   - if chi has constant coefficients, every point gives chi itself;
//   - if two points give different polynomials, chi does not have constant coefficients: a proof that f + h
//     has no elementary integral over k(t) for any reduced h. This also proves that d is normal (Dd is
//     invertible modulo d at a point, so gcd(d, Dd) = 1).
//
// With radicals in k the values are taken in GF(p), p = 3 (mod 4) with p - 1 prime to the odd parts of the
// indices, at points where every radicand is a square when the index is even; the coefficients of chi are
// recovered by the Chinese remainder theorem and rational reconstruction (Modern Computer Algebra, Sect. 5.4
// and 5.10). A constant c of k is then algebraic over Q, of degree at most N = the product of the indices (k
// is a regular extension of its field of constants inside an extension of degree N of a purely transcendental
// one), so its image is a root of a nonzero polynomial of degree at most N: more than N different values of
// one coefficient at points modulo the same p prove that it is not a constant.
//
// 2. THE PROOF. Let q be the squarefree part of the candidate, m its degree. All residues are roots of q iff
// q(a/Dd) = 0 in k[t]/(d), that is, d divides sum_i q_i*a^i*Dd^(m-i): one division, with no z and no
// resultant. Then for each irreducible factor of q and a root alpha, the log argument is gcd(a - alpha*Dd, d)
// over k(alpha), and the degrees of the arguments over all the roots must add up to deg(d). (The arguments of
// different roots are coprime divisors of d, so this alone proves that the list of residues is complete.)
//
// A step that cannot be done here declines, and the caller uses the remainder sequence.

const (
	residuePointsMax      = 200 // evaluation points tried before declining
	residuePrimesMax      = 6   // primes combined for the coefficients of the candidate
	residueProofIndexMax  = 48  // largest N for which non-constancy is proved with N+1 values
	residuePointsMaxTerms = 1 << 16
)

// errResiduesByPoints is a decline of this file.
var errResiduesByPoints = errors.New("the residues were not determined from evaluation points")

// residueReduceAtPoints is ResidueReduce for the fraction num/den over the coefficient field of t in field. nil
// is a decline. It runs where the remainder sequence over k(z) is the wrong tool: radicals in k, or
// coefficients in two or more generators.
func residueReduceAtPoints(num, den *PolyOverField, D *DiffOperator, field *DifferentialField, t string) *functionResidues {
	if D == nil || field == nil || num == nil || den == nil || num.IsZero() || field.HasAlgebraicConstants() || recordingField(field) != nil {
		return nil
	}
	data := append(polyCoefficients(num), polyCoefficients(den)...)
	k, err := functionFieldArith(D, field, t, data...)
	if err != nil {
		return nil
	}
	if k == nil {
		if functionGeneratorReachable(D, field, append([]*RationalFunc{D.VarDeriv[t]}, data...)...) != "" {
			return nil // an algebraic function without a usable relation
		}
		generators := 0
		for v := range reachableVariables(D, data...) {
			if dv := D.VarDeriv[v]; v != t && dv != nil && !dv.IsZero() {
				generators++
			}
		}
		if generators < 2 {
			return nil
		}
		k = &algebraicFieldArith{}
	}
	one := NewPolyOverFieldConst(rationalOne)
	out := &functionResidues{gNum: NewPolyOverFieldZero(), gDen: one, k: k}
	if out.den, err = k.monic(den); err != nil {
		return nil
	}
	inv, err := k.canon(den.LeadingCoeff().Inv())
	if err != nil {
		return nil
	}
	if out.num, err = k.canonPoly(num.Mul(NewPolyOverFieldConst(inv))); err != nil {
		return nil
	}
	z := generateUniqueVarName(num, den, "z")
	out.parts, out.elementary, out.cert, err = k.residuesByPoints(out.num, out.den, D, field, z, len(k.relations) == 0)
	if err != nil {
		return nil
	}
	if !out.elementary && len(k.relations) > 0 && !RadicalTowerIsCertifiedField(field) {
		return nil // the relations are not proved to define a field
	}
	residueAtPointsDecisions.Add(1)
	return out
}

// residueAtPointsDecisions counts the fractions decided here, for tests that must show the route was taken.
var residueAtPointsDecisions atomic.Int64

// residuesByPoints decides the residue criterion for a/d, d monic, deg(a) < deg(d). k holds the relations of the
// radicals the data mention (none for a purely transcendental coefficient field). elementary = false is a
// proof; parts then holds the terms of the constant residues when partial is set.
func (k *algebraicFieldArith) residuesByPoints(a, d *PolyOverField, D *DiffOperator, field *DifferentialField, z string, partial bool) (parts []LogPart, elementary bool, cert *NoSolutionCertificate, err error) {
	dd, err := D.DerivPolyOverField(d)
	if err != nil {
		return nil, false, nil, err
	}
	pts, err := k.newResiduePoints(a, d, dd, D)
	if err != nil {
		return nil, false, nil, err
	}
	char, varies, common, err := pts.candidate(z)
	if err != nil {
		return nil, false, nil, err
	}
	if varies != "" {
		cert = newNoSolution("ResidueReduce (Bronstein p.153), characteristic polynomial at evaluation points", "Theorem 5.6.1(ii), p.149 (proof pp.149-151)",
			"the residues are the eigenvalues of multiplication by a/Dd modulo d; %s, so they are not all constants, and f + h has no elementary integral over k(t) for any reduced h", varies)
		if partial && common == nil {
			if _, _, common, err = pts.candidateOverConstants(z); err != nil {
				return nil, false, nil, err
			}
		}
		if partial && common != nil && common.Degree() > 0 {
			parts, err = k.residuePartsAt(a, d, dd, common, field, z, false)
			if err != nil {
				return nil, false, nil, err
			}
		}
		return parts, false, cert, nil
	}
	parts, err = k.residuePartsAt(a, d, dd, char, field, z, true)
	return parts, err == nil, nil, err
}

// residuePartsAt returns the log parts of the roots of char, a monic polynomial with constant coefficients.
// With all set, it also proves that they are all the residues of a/d; otherwise factors of char that are not
// residue polynomials are left out.
func (k *algebraicFieldArith) residuePartsAt(a, d, dd, char *PolyOverField, field *DifferentialField, z string, all bool) ([]LogPart, error) {
	plain := &algebraicFieldArith{}
	prime, err := char.Differentiate()
	if err != nil {
		return nil, err
	}
	repeated, err := plain.gcd(char, prime)
	if err != nil {
		return nil, err
	}
	q, err := plain.divideExact(char, repeated)
	if err != nil {
		return nil, err
	}
	if q, err = plain.monic(q); err != nil {
		return nil, err
	}
	if all {
		if zero, err := k.vanishesAtResidues(q, a, dd, d); err != nil {
			return nil, err
		} else if !zero {
			return nil, fmt.Errorf("%w: the candidate %v is not the residue polynomial", errResiduesByPoints, q)
		}
	}
	zeroMultiplicity := 0 // of the residue 0: the common part of a and d
	for getCoeffAtDegree(char, zeroMultiplicity) == nil || getCoeffAtDegree(char, zeroMultiplicity).IsZero() {
		zeroMultiplicity++
	}
	if zeroMultiplicity > 0 {
		if q, err = plain.divideExact(q, NewPolyOverFieldMonomial(z, rationalOne, 1)); err != nil {
			return nil, err
		}
	}
	if q.Degree() < 1 {
		return nil, nil
	}
	factors, err := factorResiduePolynomial(q, field)
	if err != nil {
		return nil, err
	}
	var parts []LogPart
	degree := zeroMultiplicity
	for _, f := range factors {
		if f == nil || f.Degree() < 1 {
			continue
		}
		if !all {
			image, err := k.residueNorm(f, a, dd, d)
			if err != nil {
				return nil, err
			}
			if common, err := k.gcd(image, d); err != nil {
				return nil, err
			} else if common.Degree() < 1 {
				continue
			}
		}
		part, err := k.residueLogPart(a, d, dd, f, z)
		if err != nil {
			return nil, err
		}
		degree += f.Degree() * part.ArgPoly.Degree()
		parts = append(parts, part)
	}
	if all && degree != d.Degree() {
		return nil, fmt.Errorf("%w: the log arguments do not account for every pole", errResiduesByPoints)
	}
	return parts, nil
}

// residueNorm is sum_i q_i*a^i*dd^(m-i) modulo d, m = deg(q), d monic: the image of dd^m*q(a/dd).
func (k *algebraicFieldArith) residueNorm(q, a, dd, d *PolyOverField) (*PolyOverField, error) {
	mod := func(p *PolyOverField) (*PolyOverField, error) {
		_, r, err := k.divide(p, d)
		return r, err
	}
	rdd, err := mod(dd)
	if err != nil {
		return nil, err
	}
	m := q.Degree()
	acc := NewPolyOverFieldConst(getCoeffAtDegree(q, m))
	power := NewPolyOverFieldConst(rationalOne) // dd^(m-i)
	for i := m - 1; i >= 0; i-- {
		if power, err = mod(power.Mul(rdd)); err != nil {
			return nil, err
		}
		if acc, err = mod(acc.Mul(a)); err != nil {
			return nil, err
		}
		if c := getCoeffAtDegree(q, i); c != nil && !c.IsZero() {
			acc = acc.Add(power.Mul(NewPolyOverFieldConst(c)))
		}
	}
	return k.canonPoly(acc)
}

// vanishesAtResidues proves or refutes q(a/dd) = 0 in k[t]/(d).
func (k *algebraicFieldArith) vanishesAtResidues(q, a, dd, d *PolyOverField) (bool, error) {
	r, err := k.residueNorm(q, a, dd, d)
	return err == nil && r.IsZero(), err
}

// residuePoints evaluates the characteristic polynomial of a/Dd modulo d at points of the coefficient field.
type residuePoints struct {
	a, d, dd  *PolyOverField
	free      []string // the nonconstant symbols that are not radicals
	constants []string // the constant symbols
	relations []towerRelation
	indices   []int
	degree    int // the product of the indices
	rng       *rand.Rand
}

func (k *algebraicFieldArith) newResiduePoints(a, d, dd *PolyOverField, D *DiffOperator) (*residuePoints, error) {
	s := &residuePoints{a: a, d: d, dd: dd, degree: 1, relations: k.relations, rng: rand.New(rand.NewSource(1))}
	if d.Degree() < 1 || a.IsZero() || a.Degree() >= d.Degree() {
		return nil, fmt.Errorf("%w: the fraction is not proper", errResiduesByPoints)
	}
	radical := map[string]bool{}
	symbols := map[string]bool{}
	note := func(f *PolyOverField) int {
		terms := 0
		for _, c := range polyCoefficients(f) {
			for _, v := range rdeSortedVariables(c) {
				symbols[v] = true
			}
			terms += rdeStructureTermCount(c)
		}
		return terms
	}
	if note(a)+note(d)+note(dd) > residuePointsMaxTerms {
		return nil, fmt.Errorf("%w: the data are too large", errResiduesByPoints)
	}
	for _, rel := range k.relations {
		radical[rel.v] = true
		for term := rel.m.Head; term != nil; term = term.Next {
			if term.Exp != rel.m.Degree() {
				return nil, fmt.Errorf("%w: %s is not a radical", errResiduesByPoints, rel.v)
			}
		}
		note(rel.m)
		s.indices = append(s.indices, rel.m.Degree())
		s.degree *= rel.m.Degree()
	}
	for _, v := range sortedStringKeys(symbols) {
		if radical[v] {
			continue
		}
		if dv := D.VarDeriv[v]; dv != nil && !dv.IsZero() {
			s.free = append(s.free, v)
		} else {
			s.constants = append(s.constants, v)
		}
	}
	return s, nil
}

// candidate returns the common value char of the characteristic polynomial at the points, or a description of
// a coefficient that is proved to be nonconstant, with a polynomial that all constant residues satisfy.
func (s *residuePoints) candidate(z string) (char *PolyOverField, varies string, common *PolyOverField, err error) {
	if len(s.constants) > 0 && len(s.relations) == 0 {
		return s.candidateOverConstants(z)
	}
	return s.candidateModPrimes(z)
}

// candidateOverConstants substitutes integers for the generators and keeps the constants as symbols.
func (s *residuePoints) candidateOverConstants(z string) (char *PolyOverField, varies string, common *PolyOverField, err error) {
	plain := &algebraicFieldArith{}
	at := func() (*PolyOverField, error) {
		for tries := 0; tries < residuePointsMax; tries++ {
			subs := map[string]*RationalFunc{}
			for _, v := range s.free {
				subs[v] = NewRationalFuncFromInt(s.rng.Intn(8*(tries+4)) + 2)
			}
			var image [3]*PolyOverField
			good := true
			for i, f := range []*PolyOverField{s.a, s.d, s.dd} {
				image[i], good = substituteInCoefficients(f, subs)
				if !good {
					break
				}
			}
			if !good || image[1].Degree() != s.d.Degree() {
				continue
			}
			r, err := plain.solveCongruence(image[2], image[0], image[1])
			if err != nil {
				continue // Dd is not invertible modulo d at this point
			}
			monic, err := plain.monic(image[1])
			if err != nil {
				return nil, err
			}
			return plain.characteristicPolynomial(r, monic, z)
		}
		return nil, fmt.Errorf("%w: no point is good", errResiduesByPoints)
	}
	first, err := at()
	if err != nil {
		return nil, "", nil, err
	}
	common = first
	for i := 0; i < 2; i++ {
		next, err := at()
		if err != nil {
			return nil, "", nil, err
		}
		if j := differingCoefficient(first, next); j >= 0 {
			varies = fmt.Sprintf("the coefficient of %s^%d in their characteristic polynomial is %v at one point and %v at another", z, j, getCoeffAtDegree(first, j), getCoeffAtDegree(next, j))
			if common, err = plain.gcd(common, next); err != nil {
				return nil, "", nil, err
			}
		}
	}
	return first, varies, common, nil
}

func substituteInCoefficients(f *PolyOverField, subs map[string]*RationalFunc) (*PolyOverField, bool) {
	f = normalizePolyOverFieldInput(f)
	out := NewPolyOverFieldZero()
	for e := 0; e <= f.Degree(); e++ {
		c := getCoeffAtDegree(f, e)
		if c == nil || c.IsZero() {
			continue
		}
		num, errN := substitutePolyMV(c.Num, subs)
		den, errD := substitutePolyMV(c.Den, subs)
		if errN != nil || errD != nil || den.IsZero() {
			return nil, false
		}
		value := num.Div(den).Simplify()
		if e == 0 {
			out = out.Add(NewPolyOverFieldConst(value))
		} else if !value.IsZero() {
			out = out.Add(NewPolyOverFieldMonomial(f.Var, value, e))
		}
	}
	return normalizePolyOverFieldInput(out), true
}

// differingCoefficient is the largest degree at which f and g differ, or -1.
func differingCoefficient(f, g *PolyOverField) int {
	for j := max(f.Degree(), g.Degree()); j >= 0; j-- {
		a, b := getCoeffAtDegree(f, j), getCoeffAtDegree(g, j)
		if a == nil {
			a = rationalZero
		}
		if b == nil {
			b = rationalZero
		}
		if !a.Sub(b).Simplify().IsZero() {
			return j
		}
	}
	return -1
}

// atPointModP is the characteristic polynomial at a random point of GF(p); the constants take the values
// given.
func (s *residuePoints) atPointModP(p uint64, constants map[string]uint64) ([]uint64, bool) {
	for tries := 0; tries < residuePointsMax; tries++ {
		values := map[string]uint64{}
		for v, c := range constants {
			values[v] = c
		}
		for _, v := range s.free {
			values[v] = s.rng.Uint64()%(p-2) + 2
		}
		good := true
		for _, rel := range s.relations {
			c, ok := evalRationalFuncModWord(rel.m.Const, values, p) // monic: v^n + c = 0
			if ok {
				values[rel.v], ok = rootOfModWord(subModWord(0, c, p), rel.m.Degree(), p)
			}
			if good = ok; !good {
				break
			}
		}
		if !good {
			continue
		}
		a, okA := evalPolyOverFieldModWord(s.a, values, p)
		d, okD := evalPolyOverFieldModWord(s.d, values, p)
		dd, okDD := evalPolyOverFieldModWord(s.dd, values, p)
		if !okA || !okD || !okDD || len(d) != s.d.Degree()+1 {
			continue
		}
		if char, ok := residueCharPolyModWord(a, dd, d, p); ok {
			return char, true
		}
	}
	return nil, false
}

func (s *residuePoints) candidateModPrimes(z string) (char *PolyOverField, varies string, common *PolyOverField, err error) {
	n := s.d.Degree()
	modulus := big.NewInt(1)
	combined := make([]*big.Int, n+1)
	for i := range combined {
		combined[i] = new(big.Int)
	}
	var last []*big.Rat
	for _, p := range residuePrimes(s.indices, residuePrimesMax) {
		first, ok := s.atPointModP(p, s.constantValues(p))
		if !ok {
			return nil, "", nil, fmt.Errorf("%w: no point is good", errResiduesByPoints)
		}
		second, ok := s.atPointModP(p, s.constantValues(p))
		if !ok {
			return nil, "", nil, fmt.Errorf("%w: no point is good", errResiduesByPoints)
		}
		for i := range first {
			if first[i] != second[i] {
				varies, err := s.proveNonconstant(p, z)
				return nil, varies, nil, err
			}
		}
		for i, c := range first {
			combined[i] = crtWord(combined[i], modulus, c, p)
		}
		modulus = new(big.Int).Mul(modulus, new(big.Int).SetUint64(p))
		now := make([]*big.Rat, n+1)
		stable := last != nil
		for i, c := range combined {
			if now[i] = rationalFromResidue(c, modulus); now[i] == nil || (last != nil && (last[i] == nil || last[i].Cmp(now[i]) != 0)) {
				stable = false
			}
		}
		last = now
		if stable {
			char = NewPolyOverFieldMonomial(z, rationalOne, n)
			for i := 0; i < n; i++ {
				if now[i].Sign() == 0 {
					continue
				}
				if i == 0 {
					char = char.Add(NewPolyOverFieldConst(NewRationalConst(now[i])))
				} else {
					char = char.Add(NewPolyOverFieldMonomial(z, NewRationalConst(now[i]), i))
				}
			}
			return char, "", nil, nil
		}
	}
	return nil, "", nil, fmt.Errorf("%w: the coefficients have large height or are not rational", errResiduesByPoints)
}

func (s *residuePoints) constantValues(p uint64) map[string]uint64 {
	out := map[string]uint64{}
	for _, c := range s.constants {
		out[c] = s.rng.Uint64()%(p-2) + 2
	}
	return out
}

// proveNonconstant finds a coefficient of the characteristic polynomial with more values in GF(p) than a
// constant of the field can have.
func (s *residuePoints) proveNonconstant(p uint64, z string) (string, error) {
	if len(s.constants) > 0 || s.degree > residueProofIndexMax {
		return "", fmt.Errorf("%w: the residues differ between points", errResiduesByPoints)
	}
	values := make([]map[uint64]bool, s.d.Degree())
	for i := range values {
		values[i] = map[uint64]bool{}
	}
	for tries := 0; tries < 2*(s.degree+2); tries++ {
		char, ok := s.atPointModP(p, nil)
		if !ok {
			break
		}
		for i := range values {
			if values[i][char[i]] = true; len(values[i]) > s.degree {
				return fmt.Sprintf("the coefficient of %s^%d in their characteristic polynomial takes %d values modulo %d, and a constant takes at most %d", z, i, len(values[i]), p, s.degree), nil
			}
		}
	}
	return "", fmt.Errorf("%w: the residues differ between points", errResiduesByPoints)
}

// crtWord is the residue modulo m*p that is a modulo m and c modulo p.
func crtWord(a, m *big.Int, c, p uint64) *big.Int {
	bp := new(big.Int).SetUint64(p)
	delta := new(big.Int).Sub(new(big.Int).SetUint64(c), a)
	delta.Mul(delta, new(big.Int).ModInverse(m, bp)).Mod(delta, bp)
	return delta.Mul(delta, m).Add(delta, a)
}
