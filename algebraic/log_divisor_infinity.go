package algebraic

import (
	"math/big"

	"ferratica/polynomial"
)

// Trager's residue divisor over ALL places, the ones over x = ∞ included (Ferratica-tyluj).
//
// Trager Ch.5 §5.2-5.3 (printed pp.275-278, Trager/images/Chapter 5/page_274.png-page_277.png)
// takes a Q-basis of the residues of the integrand at every place and attaches to each basis
// element the divisor of the places where the integrand has that residue; Schultz eq. (4.11)
// (p.15) is the equation for the residues at the places over infinity, which join the finite
// ones. When every residue is rational the Q-span is one-dimensional, the basis element can be
// taken as 1/m with m clearing the denominators, and the divisor is
//
//	Δ = Σ_P m·res_P(ω)·P      (finite AND infinite places),
//
// which has degree zero by the residue theorem (Stichtenoth Cor 4.3.3, printed p.171). If l·Δ is
// principal for a minimal l (Trager p.276; Ch.6) with generator u, then (1/(l·m))·log(u) has the
// residue res_P(ω) at every place, and ω - d(that) has no residues at all.
//
// The finite-only constructions of log_divisor.go (logTermFromResidueDivisor and
// logTermFromResidueWeightedDivisor) leave out the infinite places; the per-residue search then
// balances its divisor by a multiple of ONE infinite place (principalDivisorGeneratorExact). That is
// Trager's divisor only when the residues at infinity vanish (or infinity is a single place of
// degree one). With nonzero residues at two or more places over ∞ the balanced divisor differs
// from Δ by a degree-zero divisor supported at infinity, so its generator — when one exists — has
// the wrong divisor at infinity, and when it does not the search can return an uncertified
// candidate with the wrong FINITE divisor as well (observed: 2·log(y^2 + x·y + 1) on
// y^3 = x^3 + x + 1 came back as 2·log of a polynomial in x).
//
// This route is that construction with the infinite places put back. It runs only when the exact
// residues at the places over ∞ are available, rational and not all zero
// (rationalResiduesAtInfinitePlaces, infinity_unit_completion.go), every finite residue is rational,
// and there is no irrational residue orbit; the term is returned only after the exact derivative
// verification reproduces f, so a wrong place assignment or an uncertified generator declines.

// logTermFromFullResidueDivisor builds the single log term of the all-rational residue case from
// Trager's divisor over all places. ok=false is a decline.
func logTermFromFullResidueDivisor(
	f *AlgebraicFunction,
	A *AlgebraicFunction,
	DPrime *polynomial.PolyOverField,
	denom *polynomial.PolyOverField,
	basis *IntegralBasis,
	roots []*big.Rat,
	infResidues []*big.Rat,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (LogTerm, bool) {
	if f == nil || A == nil || basis == nil || basis.Extension == nil || D == nil ||
		denom == nil || denom.Degree() == 0 || len(roots) == 0 || len(infResidues) == 0 {
		return LogTerm{}, false
	}
	ext := basis.Extension

	// m = lcm of every residue denominator, finite and infinite.
	m := big.NewInt(1)
	lcmIn := func(r *big.Rat) {
		g := new(big.Int).GCD(nil, nil, m, r.Denom())
		m.Div(m, g).Mul(m, r.Denom())
	}
	for _, c := range roots {
		if c == nil {
			return LogTerm{}, false
		}
		lcmIn(c)
	}
	for _, r := range infResidues {
		if r == nil {
			return LogTerm{}, false
		}
		lcmIn(r)
	}
	if !m.IsInt64() {
		return LogTerm{}, false
	}
	weight := func(r *big.Rat) (int, bool) {
		w := new(big.Rat).Mul(new(big.Rat).SetInt(m), r)
		if !w.IsInt() || !w.Num().IsInt64() {
			return 0, false
		}
		return int(w.Num().Int64()), true
	}

	full := NewDivisor(ext)
	for _, c := range roots {
		if c.Sign() == 0 {
			continue
		}
		div, err := residueDivisorByRamification(A, DPrime, denom, basis, polynomial.NewRationalConst(c), D)
		if err != nil || div == nil || div.IsZero() {
			return LogTerm{}, false
		}
		w, ok := weight(c)
		if !ok {
			return LogTerm{}, false
		}
		for pl, k := range div.Coeffs {
			if !pl.IsFinite() {
				return LogTerm{}, false
			}
			full.AddPlace(pl, k*w)
		}
	}
	anyInfinite := false
	for i, r := range infResidues {
		w, ok := weight(r)
		if !ok {
			return LogTerm{}, false
		}
		if w != 0 {
			anyInfinite = true
			full.AddPlace(Place{Kind: PlaceInfinite, BranchIdx: i}, w)
		}
	}
	if !anyInfinite || full.IsZero() {
		return LogTerm{}, false
	}
	// Degree zero, CERTIFIED with the true degree of every place (a place of residue degree f
	// counts f times). A residue divisor that misses or double-counts a place shows up here.
	if deg, ok := certifiedDivisorDegree(full, basis); !ok || deg != 0 {
		mrlDebugf("full residue divisor: degree not certified zero (deg=%d ok=%v): %s", deg, ok, full.String())
		return LogTerm{}, false
	}
	// Every residue is rational and the curve and the integrand are defined over Q, so the
	// divisor is Galois stable and its class lies in J(Q) (as in logTermFromResidueWeightedDivisor).
	if field == nil || ambientFieldIsRationalOverQ(field) {
		markDivisorDescentQ(full)
	}

	gen, order, ok, err := principalDivisorGeneratorWithOrder(basis, full)
	if err != nil || !ok || gen == nil || order < 1 {
		// A non-torsion certificate here would be about Trager's own divisor, but this route
		// never issues verdicts: it declines and the finite-only routes run as before.
		mrlDebugf("full residue divisor: no generator (ok=%v err=%v)", ok, err)
		return LogTerm{}, false
	}
	scale := new(big.Int).Mul(big.NewInt(int64(order)), m)
	if !scale.IsInt64() {
		return LogTerm{}, false
	}
	for _, sign := range []int64{1, -1} {
		term := LogTerm{
			Coeff:    polynomial.NewRationalConst(new(big.Rat).SetFrac(big.NewInt(sign), scale)),
			Argument: gen,
		}
		if verified, _, verr := verifyLogPartDerivative(f, []LogTerm{term}, basis, D, field); verr == nil && verified {
			return term, true
		}
	}
	return LogTerm{}, false
}

// anyNonzeroRat reports whether some entry is a nonzero rational.
func anyNonzeroRat(rs []*big.Rat) bool {
	for _, r := range rs {
		if r != nil && r.Sign() != 0 {
			return true
		}
	}
	return false
}
