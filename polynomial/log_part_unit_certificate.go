package polynomial

import (
	"fmt"
	"math/big"
	"sort"
)

// certifyUnitModuloResiduePolynomial reports whether lcZ is a unit of K[z]/(s), i.e. whether
// gcd(lcZ, s) = 1 in K[z], where s is monic and K = Q(symbols) is the coefficient field with the
// symbols other than zVar (parameters, the base variable, lower generators) read as free, which
// is how PolyXGCD reads them too. A nil error certifies the unit; an error says it is not one.
//
// The extended Euclidean algorithm over K[z] (PolyModInverse) decides this, but over Q(a,b) it
// normalizes a parametric fraction at every step: on RUBI 6.1.7 1/(a+b*sinh(x)^8) the check of a
// degree-7 leading coefficient modulo the degree-8 residue polynomial took 9.7 s, twice, of a
// 21 s integration, and its inverse was discarded. Specialization certifies the unit exactly:
//
// Let R = Q[symbols] (a UFD), L = d1·lcZ ∈ R[z] and S = d2·s ∈ R[z] with d1, d2 ∈ R the common
// denominators, so lc(S) = d2. If g = gcd_K(lcZ, s) has degree ≥ 1, then by Gauss's lemma g is
// (up to a unit of K) a primitive g_R ∈ R[z] with lc(g_R) | d2 that divides both L and S in R[z].
// A ring homomorphism φ: R → Q, i.e. rational values for the symbols, with φ(d1) ≠ 0 and
// φ(d2) ≠ 0 keeps deg φ(g_R) = deg g, so φ(g_R) is a common factor of degree ≥ 1 of φ(L) and
// φ(S). Hence gcd(φ(L), φ(S)) = 1 over Q at ONE point where no coefficient denominator vanishes
// proves gcd_K(lcZ, s) = 1. (Gauss's lemma: Lang, Algebra, GTM 211, Ch. IV §2, Thm 2.1 and
// Cor. 2.2, p.181, PDF p.197; gcd = 1 iff the resultant is nonzero: Bronstein Cor. 1.4.2,
// p.19.) The converse fails: a common factor at a point
// may be an accident of the point, so a nontrivial gcd there decides nothing, and the exact
// Euclidean algorithm is run instead.
func certifyUnitModuloResiduePolynomial(lcZ, sMonic *PolyOverField, zVar string) error {
	lcZ = normalizePolyOverFieldInput(lcZ)
	sMonic = normalizePolyOverFieldInput(sMonic)
	if lcZ.IsZero() {
		return fmt.Errorf("leading coefficient of the log argument vanishes at every root")
	}
	symbols := unitCertificateSymbols(lcZ, sMonic, zVar)
	for attempt := 0; attempt < unitCertificateAttempts && len(symbols) > 0; attempt++ {
		point := unitCertificatePoint(symbols, attempt)
		lcSpec, ok := specializePolyOverFieldCoeffs(lcZ, point)
		if !ok {
			continue
		}
		sSpec, ok := specializePolyOverFieldCoeffs(sMonic, point)
		if !ok || sSpec.Degree() != sMonic.Degree() {
			continue
		}
		if lcSpec.IsZero() {
			continue
		}
		g, err := PolyGCD(lcSpec, sSpec)
		if err != nil {
			continue
		}
		if g != nil && !g.IsZero() && g.Degree() == 0 {
			return nil
		}
	}
	if _, err := PolyModInverse(lcZ, sMonic); err != nil {
		return err
	}
	return nil
}

// unitCertificateAttempts bounds the specialization points tried before the exact Euclidean
// algorithm runs. Points are deterministic (unitCertificatePoint).
const unitCertificateAttempts = 3

// unitCertificateSymbols lists, sorted, the symbols of lcZ and s other than zVar.
func unitCertificateSymbols(lcZ, sMonic *PolyOverField, zVar string) []string {
	vars := collectVariables(lcZ, sMonic)
	delete(vars, zVar)
	symbols := make([]string, 0, len(vars))
	for v := range vars {
		symbols = append(symbols, v)
	}
	sort.Strings(symbols)
	return symbols
}

// unitCertificatePoint assigns the symbols distinct small integers, different for each attempt:
// symbol i gets the i-th prime plus 10·attempt, so no coordinate repeats across attempts.
func unitCertificatePoint(symbols []string, attempt int) map[string]*big.Rat {
	primes := rtSpecializationPrimes(len(symbols))
	point := make(map[string]*big.Rat, len(symbols))
	for i, v := range symbols {
		point[v] = big.NewRat(int64(primes[i]+10*attempt), 1)
	}
	return point
}
