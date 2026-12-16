package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// FiniteResiduePolynomialCertificate records a finite-support case where Trager's residue
// polynomial has been checked against independently certified local residue data.
//
// Source: Trager/images/Chapter 5/page_274.png and page_275.png. For a simple-pole differential
// A/D dx, page 274 computes each finite-place residue locally, and page 275 constructs the
// residue polynomial R(Z) by eliminating the curve and support variables. This certificate
// requires the two exact constructions to give the same monic polynomial.
type FiniteResiduePolynomialCertificate struct {
	// Residues are the TRUE local place residues for rational linear support (from Puiseux
	// expansion). At a place with ramification index e the residue polynomial carries the root
	// residue/e with multiplicity e (formula (7) sees each of the e coincident y-branches once),
	// so Residues[i] pairs with RationalRamifications[i] in the reconstruction below.
	Residues []*big.Rat
	// RationalRamifications[i] is the ramification index of the place contributing Residues[i]
	// (1 for the unramified places of the original scope).
	RationalRamifications []int
	Branches              []FiniteResidueBranchPolynomialCertificate
	ResiduePolynomial     *polynomial.PolyOverField
	LocalPolynomial       *polynomial.PolyOverField
}

// FiniteResidueBranchPolynomialCertificate records one certified nonlinear-support branch
// contribution to a finite residue polynomial. For a denominator prime p(x) and a certified
// branch factor b(y) of F mod p, BranchPolynomial is
//
//	Norm_{Q[x,y]/(p,b)/Q}(Z - A/D')
//
// represented as the equivalent monic resultant polynomial in Z. The product of these branch
// polynomials is compared against Trager's formula (7).
type FiniteResidueBranchPolynomialCertificate struct {
	Prime             *polynomial.PolyOverField
	BranchFactor      *polynomial.PolyOverField
	Ramification      int
	BranchCertificate *ResidueFieldBranchCertificate
	BranchPolynomial  *polynomial.PolyOverField
}

// CertifyFiniteResiduePolynomial verifies Trager's finite-place residue polynomial against
// certified local data. Rational linear support is checked by Puiseux residues; irreducible
// nonlinear support is checked by residue-field branch factors in (Q[x]/p)[y].
//
// Ramified support (Phase 4F): at a place with ramification index e, formula (7) sees the e
// coincident y-branches once each, so the residue polynomial carries the root (A/D')(place) =
// (true residue)/e with multiplicity e. Rational linear support cross-checks that law against
// the independent Puiseux residue (Residues holds the TRUE residue; the reconstruction uses
// (Z − residue/e)^e). Nonlinear support raises the branch norm to the e-th power
// (Norm(Z − A/D')^e). Scope remains simple finite poles.
func CertifyFiniteResiduePolynomial(
	A *AlgebraicFunction,
	denom *polynomial.PolyOverField,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (*FiniteResiduePolynomialCertificate, error) {
	if A == nil || A.Rep == nil || denom == nil || denom.IsZero() || basis == nil || basis.Extension == nil {
		return nil, fmt.Errorf("CertifyFiniteResiduePolynomial: missing inputs")
	}
	if denom.Degree() < 1 {
		return nil, fmt.Errorf("CertifyFiniteResiduePolynomial: denominator has no finite support")
	}
	DPrime, Rz, err := computeResiduePolynomialFromNormInterpolation(A, denom, basis, D, field)
	if err != nil {
		return nil, fmt.Errorf("CertifyFiniteResiduePolynomial: residue polynomial failed: %w", err)
	}

	localPoly, residues, rams, branches, err := finiteCertifiedLocalResiduePolynomial(A, DPrime, denom, basis, D, Rz.Var)
	if err != nil {
		return nil, err
	}
	if !monicPolyOverFieldEqual(Rz, localPoly) {
		return nil, fmt.Errorf("CertifyFiniteResiduePolynomial: residue polynomial mismatch: Trager=%v local=%v", Rz, localPoly)
	}
	return &FiniteResiduePolynomialCertificate{
		Residues:              residues,
		RationalRamifications: rams,
		Branches:              branches,
		ResiduePolynomial:     Rz,
		LocalPolynomial:       localPoly,
	}, nil
}

// CertifyFiniteRationalResiduePolynomial verifies Trager's finite-place residue polynomial
// against Puiseux-local residues for the currently supported rational-support case.
//
// Scope is deliberately conservative: every support factor of denom must be a distinct rational
// linear factor, every local residue must be rational, and R(Z) must match the polynomial built
// from those local residues. Unsupported nonlinear/algebraic support belongs to the residue-field
// branch certificate path; this helper declines rather than treating it as certified.
func CertifyFiniteRationalResiduePolynomial(
	A *AlgebraicFunction,
	denom *polynomial.PolyOverField,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (*FiniteResiduePolynomialCertificate, error) {
	if A == nil || A.Rep == nil || denom == nil || denom.IsZero() || basis == nil || basis.Extension == nil {
		return nil, fmt.Errorf("CertifyFiniteRationalResiduePolynomial: missing inputs")
	}
	if denom.Degree() < 1 {
		return nil, fmt.Errorf("CertifyFiniteRationalResiduePolynomial: denominator has no finite support")
	}
	_, Rz, err := computeResiduePolynomialFromNormInterpolation(A, denom, basis, D, field)
	if err != nil {
		return nil, fmt.Errorf("CertifyFiniteRationalResiduePolynomial: residue polynomial failed: %w", err)
	}

	residues, err := finiteRationalPuiseuxResidues(A, denom, basis, D)
	if err != nil {
		return nil, err
	}
	localPoly := residuePolynomialFromRationalResidues(Rz.Var, residues)
	if !monicPolyOverFieldEqual(Rz, localPoly) {
		return nil, fmt.Errorf("CertifyFiniteRationalResiduePolynomial: residue polynomial mismatch: Trager=%v local=%v", Rz, localPoly)
	}
	return &FiniteResiduePolynomialCertificate{
		Residues:          residues,
		ResiduePolynomial: Rz,
		LocalPolynomial:   localPoly,
	}, nil
}

func finiteRationalPuiseuxResidues(
	A *AlgebraicFunction,
	denom *polynomial.PolyOverField,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
) ([]*big.Rat, error) {
	ext := basis.Extension
	factors, err := polynomial.FactorUnivariateQ(denom)
	if err != nil {
		return nil, fmt.Errorf("CertifyFiniteRationalResiduePolynomial: factor support: %w", err)
	}
	seen := map[string]bool{}
	var residues []*big.Rat
	invDen := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), denom.ToPolyMV())
	h := NewAlgebraicFunction(A.Rep.Mul(polynomial.NewPolyOverFieldConst(invDen)), ext)
	for _, factor := range factors {
		if factor == nil || factor.Degree() < 1 {
			continue
		}
		if factor.Degree() != 1 {
			return nil, fmt.Errorf("CertifyFiniteRationalResiduePolynomial: unsupported nonlinear support factor %v", factor)
		}
		roots, err := extractRootsOfFactor(factor)
		if err != nil {
			return nil, err
		}
		if len(roots) != 1 {
			return nil, fmt.Errorf("CertifyFiniteRationalResiduePolynomial: expected one root for %v", factor)
		}
		alpha, ok := ratFromConstRationalFunc(roots[0])
		if !ok {
			return nil, fmt.Errorf("CertifyFiniteRationalResiduePolynomial: non-rational support root for %v", factor)
		}
		key := alpha.RatString()
		if seen[key] {
			return nil, fmt.Errorf("CertifyFiniteRationalResiduePolynomial: repeated support root %s", key)
		}
		seen[key] = true
		places, err := ComputePuiseuxPlacesAbove(ext, polynomial.NewRationalConst(alpha))
		if err != nil {
			return nil, fmt.Errorf("CertifyFiniteRationalResiduePolynomial: Puiseux places above %s: %w", key, err)
		}
		if places == nil || len(places.Places) == 0 {
			return nil, fmt.Errorf("CertifyFiniteRationalResiduePolynomial: no Puiseux places above %s", key)
		}
		// A residue list over a partial place set is not the residue list (Ferratica-0y53q.7).
		if err := places.RequireComplete(); err != nil {
			return nil, fmt.Errorf("CertifyFiniteRationalResiduePolynomial: %w", err)
		}
		for _, place := range places.Places {
			res, err := computePuiseuxResidue(h, place, D)
			if err != nil {
				return nil, fmt.Errorf("CertifyFiniteRationalResiduePolynomial: residue above %s: %w", key, err)
			}
			rat, ok := ratFromConstRationalFunc(res)
			if !ok {
				return nil, fmt.Errorf("CertifyFiniteRationalResiduePolynomial: non-rational local residue %v above %s", res, key)
			}
			residues = append(residues, rat)
		}
	}
	if len(residues) == 0 {
		return nil, fmt.Errorf("CertifyFiniteRationalResiduePolynomial: no finite residues")
	}
	return residues, nil
}

func finiteCertifiedLocalResiduePolynomial(
	A *AlgebraicFunction,
	DPrime *polynomial.PolyOverField,
	denom *polynomial.PolyOverField,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	zVar string,
) (*polynomial.PolyOverField, []*big.Rat, []int, []FiniteResidueBranchPolynomialCertificate, error) {
	if zVar == "" {
		zVar = "z"
	}
	ext := basis.Extension
	factors, err := polynomial.FactorUnivariateQ(denom)
	if err != nil {
		return nil, nil, nil, nil, fmt.Errorf("CertifyFiniteResiduePolynomial: factor support: %w", err)
	}

	localPoly := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	var residues []*big.Rat
	var rams []int
	var branchCerts []FiniteResidueBranchPolynomialCertificate

	seenLinear := map[string]bool{}
	invDen := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), denom.ToPolyMV())
	h := NewAlgebraicFunction(A.Rep.Mul(polynomial.NewPolyOverFieldConst(invDen)), ext)

	for _, factor := range factors {
		if factor == nil || factor.Degree() < 1 {
			continue
		}
		if factor.Degree() == 1 {
			rs, es, err := rationalResiduesForLinearSupportFactor(h, factor, ext, D, seenLinear)
			if err != nil {
				return nil, nil, nil, nil, err
			}
			residues = append(residues, rs...)
			rams = append(rams, es...)
			localPoly = localPoly.Mul(residuePolynomialFromRamifiedRationalResidues(zVar, rs, es))
			continue
		}

		branches, err := finitePrimeBranchesFromResidueField(ext, factor)
		if err != nil {
			return nil, nil, nil, nil, fmt.Errorf("CertifyFiniteResiduePolynomial: branch support for %v: %w", factor, err)
		}
		aMod, err := reducePolyOverFieldCoeffModPrime(A.Rep, factor)
		if err != nil {
			return nil, nil, nil, nil, fmt.Errorf("CertifyFiniteResiduePolynomial: reduce A mod %v: %w", factor, err)
		}
		dPrimeMod, err := reducePolyOverFieldCoeffModPrime(DPrime, factor)
		if err != nil {
			return nil, nil, nil, nil, fmt.Errorf("CertifyFiniteResiduePolynomial: reduce D' mod %v: %w", factor, err)
		}
		for _, br := range branches {
			if br.Certificate == nil || br.Factor == nil || br.Factor.IsZero() {
				return nil, nil, nil, nil, fmt.Errorf("CertifyFiniteResiduePolynomial: missing branch certificate above %v", factor)
			}
			if br.Ramification < 1 {
				return nil, nil, nil, nil, fmt.Errorf("CertifyFiniteResiduePolynomial: invalid ramification %d above %v", br.Ramification, factor)
			}
			branchPoly, err := residuePolynomialForResidueFieldBranch(aMod, dPrimeMod, factor, br.Factor, ext.ExtVar, zVar)
			if err != nil {
				return nil, nil, nil, nil, err
			}
			// Ramified branch (Phase 4F): formula (7) sees the e coincident y-branches once each,
			// so the branch contributes Norm(Z - A/D')^e — the same norm polynomial raised to the
			// ramification index (root value (A/D')(branch) = true place residue / e).
			contribution := branchPoly
			for i := 1; i < br.Ramification; i++ {
				contribution = contribution.Mul(branchPoly)
			}
			localPoly = localPoly.Mul(contribution)
			branchCerts = append(branchCerts, FiniteResidueBranchPolynomialCertificate{
				Prime:             factor,
				BranchFactor:      br.Factor,
				Ramification:      br.Ramification,
				BranchCertificate: br.Certificate,
				BranchPolynomial:  branchPoly,
			})
		}
	}

	if len(residues) == 0 && len(branchCerts) == 0 {
		return nil, nil, nil, nil, fmt.Errorf("CertifyFiniteResiduePolynomial: no finite residues")
	}
	return simplifyPolyOverFieldCoeffs(localPoly), residues, rams, branchCerts, nil
}

func rationalResiduesForLinearSupportFactor(
	h *AlgebraicFunction,
	factor *polynomial.PolyOverField,
	ext *AlgebraicExtension,
	D *polynomial.DiffOperator,
	seen map[string]bool,
) ([]*big.Rat, []int, error) {
	roots, err := extractRootsOfFactor(factor)
	if err != nil {
		return nil, nil, err
	}
	if len(roots) != 1 {
		return nil, nil, fmt.Errorf("CertifyFiniteResiduePolynomial: expected one root for %v", factor)
	}
	alpha, ok := ratFromConstRationalFunc(roots[0])
	if !ok {
		return nil, nil, fmt.Errorf("CertifyFiniteResiduePolynomial: non-rational support root for %v", factor)
	}
	key := alpha.RatString()
	if seen[key] {
		return nil, nil, fmt.Errorf("CertifyFiniteResiduePolynomial: repeated support root %s", key)
	}
	seen[key] = true
	places, err := ComputePuiseuxPlacesAbove(ext, polynomial.NewRationalConst(alpha))
	if err != nil {
		return nil, nil, fmt.Errorf("CertifyFiniteResiduePolynomial: Puiseux places above %s: %w", key, err)
	}
	if places == nil || len(places.Places) == 0 {
		return nil, nil, fmt.Errorf("CertifyFiniteResiduePolynomial: no Puiseux places above %s", key)
	}
	// A residue list over a partial place set is not the residue list (Ferratica-0y53q.7).
	if err := places.RequireComplete(); err != nil {
		return nil, nil, fmt.Errorf("CertifyFiniteResiduePolynomial: %w", err)
	}
	var residues []*big.Rat
	var rams []int
	for _, place := range places.Places {
		res, err := computePuiseuxResidue(h, place, D)
		if err != nil {
			return nil, nil, fmt.Errorf("CertifyFiniteResiduePolynomial: residue above %s: %w", key, err)
		}
		rat, ok := ratFromConstRationalFunc(res)
		if !ok {
			return nil, nil, fmt.Errorf("CertifyFiniteResiduePolynomial: non-rational local residue %v above %s", res, key)
		}
		e := place.Ramification
		if e < 1 {
			return nil, nil, fmt.Errorf("CertifyFiniteResiduePolynomial: invalid ramification %d above %s", e, key)
		}
		residues = append(residues, rat)
		rams = append(rams, e)
	}
	return residues, rams, nil
}

func residuePolynomialForResidueFieldBranch(
	aMod *polynomial.PolyOverField,
	dPrimeMod *polynomial.PolyOverField,
	prime *polynomial.PolyOverField,
	branchFactor *polynomial.PolyOverField,
	extVar string,
	zVar string,
) (*polynomial.PolyOverField, error) {
	if aMod == nil || dPrimeMod == nil || prime == nil || prime.IsZero() || branchFactor == nil || branchFactor.IsZero() {
		return nil, fmt.Errorf("CertifyFiniteResiduePolynomial: missing residue-field branch inputs")
	}
	if prime.Var == "" || extVar == "" || zVar == "" {
		return nil, fmt.Errorf("CertifyFiniteResiduePolynomial: missing residue-field branch variable names")
	}
	dPrimeRF, err := polynomial.PolyOverFieldToRationalFuncMultivariate(dPrimeMod)
	if err != nil {
		return nil, fmt.Errorf("CertifyFiniteResiduePolynomial: D' conversion above %v: %w", prime, err)
	}
	if dPrimeRF == nil || dPrimeRF.IsZero() {
		return nil, fmt.Errorf("CertifyFiniteResiduePolynomial: D' vanishes above %v; simple-pole residue formula does not apply", prime)
	}

	zRF := polynomial.NewRationalFunc(polynomial.NewPolyVar(zVar), polynomial.NewPolyConst(big.NewRat(1, 1)))
	zDPrime := zRF.Mul(dPrimeRF).Simplify()
	zTerm := polynomial.NewPolyOverFieldConst(zDPrime)
	zTerm = &polynomial.PolyOverField{Var: extVar, Head: zTerm.Head, Const: zTerm.Const}
	diff := zTerm.Sub(aMod)

	branchNorm, err := polynomial.ResultantWithField(diff, branchFactor, nil)
	if err != nil {
		return nil, fmt.Errorf("CertifyFiniteResiduePolynomial: branch resultant over %v failed: %w", prime, err)
	}
	branchRF, err := polynomial.PolyOverFieldToRationalFuncMultivariate(branchNorm)
	if err != nil {
		return nil, fmt.Errorf("CertifyFiniteResiduePolynomial: branch resultant conversion over %v failed: %w", prime, err)
	}
	if branchRF == nil || branchRF.IsZero() {
		return nil, fmt.Errorf("CertifyFiniteResiduePolynomial: zero branch resultant above %v", prime)
	}
	if branchRF.Den != nil && !branchRF.Den.IsOne() {
		return nil, fmt.Errorf("CertifyFiniteResiduePolynomial: non-polynomial branch resultant denominator above %v: %v", prime, branchRF.Den)
	}
	normInX, err := polynomial.PolyMVToPolyOverFieldByVar(branchRF.Num, prime.Var)
	if err != nil {
		return nil, fmt.Errorf("CertifyFiniteResiduePolynomial: branch resultant x-view above %v failed: %w", prime, err)
	}
	normInX = simplifyPolyOverFieldCoeffs(normInX)

	overQ, err := polynomial.ResultantWithField(normInX, prime, nil)
	if err != nil {
		return nil, fmt.Errorf("CertifyFiniteResiduePolynomial: prime resultant over %v failed: %w", prime, err)
	}
	overQRF, err := polynomial.PolyOverFieldToRationalFuncMultivariate(overQ)
	if err != nil {
		return nil, fmt.Errorf("CertifyFiniteResiduePolynomial: prime resultant conversion over %v failed: %w", prime, err)
	}
	if overQRF == nil || overQRF.IsZero() {
		return nil, fmt.Errorf("CertifyFiniteResiduePolynomial: zero prime resultant above %v", prime)
	}
	if overQRF.Den != nil && !overQRF.Den.IsOne() {
		return nil, fmt.Errorf("CertifyFiniteResiduePolynomial: non-polynomial prime resultant denominator above %v: %v", prime, overQRF.Den)
	}
	branchPoly, err := polynomial.PolyMVToPolyOverFieldByVar(overQRF.Num, zVar)
	if err != nil {
		return nil, fmt.Errorf("CertifyFiniteResiduePolynomial: branch z-view above %v failed: %w", prime, err)
	}
	monic, ok := monicPolyOverField(branchPoly)
	if !ok {
		return nil, fmt.Errorf("CertifyFiniteResiduePolynomial: branch polynomial above %v is not monic-normalizable: %v", prime, branchPoly)
	}
	return monic, nil
}

func residuePolynomialFromRationalResidues(varName string, residues []*big.Rat) *polynomial.PolyOverField {
	if varName == "" {
		varName = "z"
	}
	out := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	z := polynomial.NewPolyOverFieldVar(varName)
	for _, r := range residues {
		if r == nil {
			r = big.NewRat(0, 1)
		}
		factor := z.Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(r)))
		out = out.Mul(factor)
	}
	return simplifyPolyOverFieldCoeffs(out)
}

func monicPolyOverFieldEqual(a, b *polynomial.PolyOverField) bool {
	ma, ok := monicPolyOverField(a)
	if !ok {
		return false
	}
	mb, ok := monicPolyOverField(b)
	if !ok {
		return false
	}
	diff := simplifyPolyOverFieldCoeffs(ma.Sub(mb))
	return diff != nil && diff.IsZero()
}

func monicPolyOverField(p *polynomial.PolyOverField) (*polynomial.PolyOverField, bool) {
	if p == nil || p.IsZero() {
		return nil, false
	}
	q := simplifyPolyOverFieldCoeffs(p)
	lc := q.LeadingCoeff()
	if lc == nil || lc.IsZero() {
		return nil, false
	}
	return simplifyPolyOverFieldCoeffs(q.Mul(polynomial.NewPolyOverFieldConst(lc.Inv()))), true
}

// residuePolynomialFromRamifiedRationalResidues reconstructs the formula-(7) contribution of
// rational-support places from TRUE local residues and ramification indices:
// Π_i (Z − residues[i]/rams[i])^rams[i]. For e=1 this is the original unramified product.
func residuePolynomialFromRamifiedRationalResidues(varName string, residues []*big.Rat, rams []int) *polynomial.PolyOverField {
	out := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	for i, r := range residues {
		e := 1
		if i < len(rams) && rams[i] > 0 {
			e = rams[i]
		}
		root := new(big.Rat).Quo(r, big.NewRat(int64(e), 1))
		lin := polynomial.NewPolyOverFieldMonomial(varName, polynomial.NewRationalOne(), 1).
			Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(root)))
		for j := 0; j < e; j++ {
			out = out.Mul(lin)
		}
	}
	return out
}
