package algebraic

// Certified factorizations for the code that turns factors into PLACES (Ferratica-peu9).
//
// A factor of the defining polynomial modulo a prime is a residue field, i.e. a place; a factor
// of a Newton-polygon characteristic polynomial at infinity is a place at infinity; a prime with
// one factor is a single place. If the factorizer under-factors, several places silently merge
// into one of the summed residue degree, and every local condition, weighted degree and
// Riemann-Roch space built on it is wrong while its self-checks stay consistent.
// polynomial.FactorUnivariateQ does under-factor (unit binomials of degree >= 32, its bounded LLL
// tier), and polynomial.FactorOverNumberField inherits that through the norm and adds gaps of its
// own (its shift fallback runs only when nothing split). The place-defining code therefore uses
// the CERTIFIED factorizations and DECLINES with factorizationNotCertifiedReason when a
// factorization cannot be certified complete:
//
//   - polynomial.FactorUnivariateQCertified: unit binomials split completely into cyclotomic
//     polynomials (Lang, Algebra, VI §3 Thm 3.1, p.278-279), every other factor proven
//     irreducible or the flag is false;
//   - polynomial.FactorOverNumberFieldCertified: Trager's squarefree-norm algorithm with a
//     squarefree norm, a certified rational factorization of it and exact degree accounting.
//
// Users: Hess's Riemann-Roch spaces (riemann_roch_hess.go: residue factors over linear and
// nonlinear primes, prime irreducibility), the certified place degrees behind IsPrincipal
// (certifiedDivisorDegree), the places at infinity (infinite_places.go),
// polyOverFieldIrreducibleOverQ (riemann_roch_hyperelliptic.go) and the rational roots of the
// Puiseux enumeration (rationalRootsCertified, puiseux.go), whose collection reports itself
// incomplete when a root factorization cannot be certified.

import (
	"fmt"

	"ferratica/polynomial"
)

// factorizationNotCertifiedReason is the decline reason of every place computation whose
// factorization could not be certified complete.
const factorizationNotCertifiedReason = "factorization not certified complete"

// The certified factorizers behind variables, so a test can force an uncertified result
// (riemann_roch_hess_certified_test.go). Production code never reassigns them.
// factorUnivariateQWithCertificateFn is the historic factorization with its completeness flag,
// read first by the Puiseux root extraction (rationalRootsCertified, puiseux.go) to keep the
// historic factor order.
var (
	factorUnivariateQCertifiedFn       = polynomial.FactorUnivariateQCertified
	factorOverNumberFieldCertifiedFn   = polynomial.FactorOverNumberFieldCertified
	factorUnivariateQWithCertificateFn = polynomial.FactorUnivariateQWithCertificate
)

// finitePrimeBranchesFromResidueFieldCertified is finitePrimeBranchesFromResidueField with a
// completeness certificate. It returns the SAME branch list, in the same order -- the order IS the
// repo's BranchIdx convention for a nonlinear prime (sorted printed monic factors over
// K_p = Q[x]/(p)), shared with residueDivisorWithPuiseux, valuationAtPlace and the log-part code --
// and certified = true only when that list is provably the complete factorization of the defining
// polynomial modulo p into irreducibles over K_p:
//
//   - polynomial.FactorOverNumberFieldCertified factors F mod p over K_p with a certificate;
//   - every branch factor equals (in K_p, after reduction modulo p) exactly one certified factor,
//     with the same multiplicity, and every certified factor is matched.
//
// certified = false (err == nil) means the historic list may merge places (e.g. it under-factored
// through a norm containing an unfactored unit binomial); place-defining callers must decline.
func finitePrimeBranchesFromResidueFieldCertified(
	ext *AlgebraicExtension,
	prime *polynomial.PolyOverField,
) ([]finitePrimeBranch, bool, error) {
	branches, err := finitePrimeBranchesFromResidueField(ext, prime)
	if err != nil {
		return nil, false, err
	}
	minPolyMod, err := reducePolyOverFieldCoeffModPrime(ext.MinimalPoly, prime)
	if err != nil {
		return nil, false, err
	}
	certFactors, cert, err := factorOverNumberFieldCertifiedFn(minPolyMod, prime, prime.Var, ext.ExtVar)
	if err != nil {
		return nil, false, fmt.Errorf("finitePrimeBranchesFromResidueFieldCertified: %w", err)
	}
	if !cert {
		return branches, false, nil
	}

	// Distinct certified factors with multiplicities (the certified list repeats each factor).
	type counted struct {
		f       *polynomial.PolyOverField
		mult    int
		matched bool
	}
	var distinct []*counted
	for _, f := range certFactors {
		if f == nil || f.Degree() < 1 {
			continue
		}
		found := false
		for _, c := range distinct {
			if sameModPrime(c.f, f, prime) {
				c.mult++
				found = true
				break
			}
		}
		if !found {
			distinct = append(distinct, &counted{f: f, mult: 1})
		}
	}
	if len(distinct) != len(branches) {
		return branches, false, nil
	}
	for _, br := range branches {
		if br.Factor == nil {
			return branches, false, nil
		}
		monic, err := polynomial.MakeMonicInK(br.Factor, prime, prime.Var, ext.ExtVar)
		if err != nil || monic == nil {
			return branches, false, nil
		}
		hit := 0
		for _, c := range distinct {
			if !c.matched && c.f.Degree() == monic.Degree() && sameModPrime(c.f, monic, prime) {
				if c.mult != br.Ramification {
					return branches, false, nil
				}
				c.matched = true
				hit++
				break
			}
		}
		if hit != 1 {
			return branches, false, nil
		}
	}
	return branches, true, nil
}

// sameModPrime reports whether a and b (polynomials in the extension variable with coefficients
// in Q(x)) are equal after reducing their coefficients modulo the prime p(x).
func sameModPrime(a, b, prime *polynomial.PolyOverField) bool {
	d, err := reducePolyOverFieldCoeffModPrime(a.Sub(b), prime)
	return err == nil && d != nil && d.IsZero()
}
