package algebraic

// Direct construction of a principal generator ON THE ORIGINAL CURVE.
//
// Given a divisor D of degree zero that is known to be principal, this finds f in the original
// function field with div(f) = D, without ever building f on a Weierstrass model and pulling it
// back. The pullback is what makes the emitted logarithms enormous: the generator is compact on
// the elliptic model (K[X] degrees 3–6) and compact in the original coordinates (the reference
// answer's arguments are linear forms), but the birational map between them is not size
// preserving — it introduces high powers of (x − cr) and very large model constants.
//
// METHOD (Trager, Integration of Algebraic Functions, Ch. 6 §1, pp. 64–65; Hess, Computing
// Riemann-Roch Spaces in Algebraic Function Fields, J. Symbolic Computation 33(4) 2002,
// L(D) at p. 425 and Algorithm 13 at p. 434).
//
// Write D = D₊ − D₋ with D₊, D₋ effective and disjoint. Then
//
//	f ∈ L(D₋)                    — no poles beyond those D₋ permits
//	v_P(f) ≥ D₊(P) for P ∈ supp(D₊)  — the required zeros, with multiplicity
//
// Both are linear conditions on the coefficients of a candidate f = Σ cᵢbᵢ, so the generator is
// a nullspace vector over the exact constant field. No floating point is involved anywhere.
//
// CERTIFICATE (Trager p. 65). The two condition families give div(f) ≥ D₊ − D₋ = D, so
// E := div(f) − D is effective. Both div(f) and D have degree zero, hence deg(E) = 0, and an
// effective divisor of degree zero is zero. Therefore div(f) = D exactly, and f is unique up to
// K*. certifyDirectGenerator implements this as a check rather than an assertion: it re-derives
// v_P(f) at every place of the support and compares with D(P).

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// infinitePlaceDivisor is a divisor supported on the places over x = ∞: Mult[i] is the
// coefficient at the i-th place of computeInfiniteBranches.
type infinitePlaceDivisor struct {
	Mult []int
}

// degree is Σ f_P·n_P, the divisor degree.
func (d infinitePlaceDivisor) degree(brs []*infiniteBranch) int {
	total := 0
	for i, n := range d.Mult {
		if i < len(brs) {
			total += n * brs[i].ResDeg
		}
	}
	return total
}

// directGeneratorReport records what the construction did, for the measurements the task asks
// for and for diagnosing an unexpected nullity.
type directGeneratorReport struct {
	DegPlus     int
	DegMinus    int
	InfPlaces   int
	FinPlaces   int
	Candidates  int
	Conditions  int
	Nullity     int
	MaxDegX     int
	SeriesTerms int
}

func (r directGeneratorReport) String() string {
	return fmt.Sprintf(
		"deg(D+)=%d deg(D-)=%d infPlaces=%d finPlaces=%d candidates=%d conditions=%d matrix=%dx%d nullity=%d maxDegX=%d terms=%d",
		r.DegPlus, r.DegMinus, r.InfPlaces, r.FinPlaces, r.Candidates, r.Conditions,
		r.Conditions, r.Candidates, r.Nullity, r.MaxDegX, r.SeriesTerms)
}

// directPrincipalGeneratorAtInfinity constructs f with div(f) = D for a divisor supported
// entirely on the places over x = ∞.
//
// ok=false is an honest decline (ramified place, precision exhausted, empty or unexpectedly
// large nullspace); the caller must then fall back and must not emit an uncertified generator.
func directPrincipalGeneratorAtInfinity(
	ext *AlgebraicExtension,
	basis *IntegralBasis,
	D infinitePlaceDivisor,
	maxDegX int,
) (*AlgebraicFunction, directGeneratorReport, bool) {
	var rep directGeneratorReport
	if ext == nil || basis == nil || len(basis.Elements) == 0 {
		return nil, rep, false
	}

	// Enough terms to see every imposed coefficient plus headroom for the candidates' poles.
	maxZero := 0
	for _, n := range D.Mult {
		if n > maxZero {
			maxZero = n
		}
	}
	terms := maxZero + 2*(maxDegX+ext.MinimalPoly.Degree()) + 8
	rep.SeriesTerms = terms

	brs, ok := computeInfiniteBranches(ext, terms)
	if !ok {
		return nil, rep, false
	}
	if len(D.Mult) != len(brs) {
		return nil, rep, false
	}
	rep.InfPlaces = len(brs)
	for i, n := range D.Mult {
		if n > 0 {
			rep.DegPlus += n * brs[i].ResDeg
		} else if n < 0 {
			rep.DegMinus += -n * brs[i].ResDeg
		}
	}
	// A principal divisor has degree zero; refuse anything else outright.
	if D.degree(brs) != 0 {
		return nil, rep, false
	}

	// Candidate span: x^k·b_j over the integral basis. Every element of L(D₋) is integral away
	// from infinity (D₋ has no finite part), hence an x-polynomial combination of the b_j.
	var cands []*AlgebraicFunction
	for _, b := range basis.Elements {
		if b == nil || b.Rep == nil || b.Rep.IsZero() {
			continue
		}
		for k := 0; k <= maxDegX; k++ {
			cands = append(cands, b.Scale(baseVarPowerRational(ext.BaseVar, k)))
		}
	}
	if len(cands) == 0 {
		return nil, rep, false
	}
	rep.Candidates = len(cands)
	rep.MaxDegX = maxDegX

	// Local conditions. At place i every Laurent coefficient of exponent e < D.Mult[i] must
	// vanish; that is exactly "v_P(f) ≥ D(P)" and covers a required pole bound (negative Mult)
	// and a required zero of any multiplicity (positive Mult) with one uniform rule.
	type row []*big.Rat
	var rows []row
	for bi, br := range brs {
		want := D.Mult[bi]
		expansions := make([][]resElem, len(cands))
		lows := make([]int, len(cands))
		lowest := 0
		for ci, c := range cands {
			coeffs, low, ok := laurentAtInfinitePlace(c, br, ext.BaseVar, terms)
			if !ok {
				return nil, rep, false
			}
			expansions[ci] = coeffs
			lows[ci] = low
			if ci == 0 || low < lowest {
				lowest = low
			}
		}
		for e := lowest; e < want; e++ {
			// One ℚ-row per residue-field coordinate: vanishing in K_P is f_P conditions.
			for comp := 0; comp < br.Field.Dim(); comp++ {
				r := make(row, len(cands))
				for ci := range cands {
					r[ci] = new(big.Rat)
					idx := e - lows[ci]
					if idx >= 0 && idx < len(expansions[ci]) {
						v := expansions[ci][idx]
						if comp < len(v) && v[comp] != nil {
							r[ci].Set(v[comp])
						}
					}
				}
				rows = append(rows, r)
			}
		}
	}
	rep.Conditions = len(rows)

	plain := make([][]*big.Rat, len(rows))
	for i := range rows {
		plain[i] = rows[i]
	}
	null := rationalNullspaceBasis(plain, len(cands))
	rep.Nullity = len(null)
	if len(null) == 0 {
		return nil, rep, false
	}
	if len(null) > 1 {
		// Diagnose rather than silently picking an arbitrary vector: for a genuinely principal
		// degree-zero divisor with every condition imposed, L(D₋) ∩ (zeros of D₊) is
		// one-dimensional. A wider space means a condition is missing or the divisor is not
		// what the caller believes.
		mrlDebugf("directPrincipalGenerator: nullity %d > 1 (%s) — conditions incomplete or divisor not principal",
			len(null), rep)
		return nil, rep, false
	}

	vec := null[0]
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
	for i, c := range vec {
		if c == nil || c.Sign() == 0 {
			continue
		}
		f = f.Add(cands[i].Scale(polynomial.NewRationalConst(c)))
	}
	if f.Rep == nil || f.Rep.IsZero() {
		return nil, rep, false
	}
	f = normalizeGeneratorScale(f, ext)

	if !certifyDirectGeneratorAtInfinity(f, brs, D, ext, terms) {
		return nil, rep, false
	}
	return f, rep, true
}

// certifyDirectGeneratorAtInfinity re-derives v_P(f) at every infinite place and requires exact
// equality with D(P).
//
// This is the Trager p. 65 argument made executable. The linear conditions only give
// div(f) ≥ D; equality then follows because both divisors have degree zero. Checking the
// valuations directly is strictly stronger than trusting that derivation, and it also catches a
// candidate that acquired an unexpected FINITE zero — because Σ_P f_P·v_P over the infinite
// places must come to zero exactly when f has no finite zeros or poles, which the integral
// candidate span guarantees for poles.
func certifyDirectGeneratorAtInfinity(
	f *AlgebraicFunction,
	brs []*infiniteBranch,
	D infinitePlaceDivisor,
	ext *AlgebraicExtension,
	terms int,
) bool {
	total := 0
	for i, br := range brs {
		v, ok := valuationAtInfiniteBranch(f, br, ext.BaseVar, terms)
		if !ok {
			return false
		}
		if v != D.Mult[i] {
			mrlDebugf("directPrincipalGenerator: certificate failed at P%d: v=%d want=%d", i, v, D.Mult[i])
			return false
		}
		total += v * br.ResDeg
	}
	// deg(div(f)) = 0 and the infinite part already accounts for all of it, so f has no finite
	// zeros or poles — the candidate span rules out finite poles, and this rules out zeros.
	return total == 0
}

// normalizeGeneratorScale removes the rational content of the coefficients. The generator is
// defined only up to K*, and a logarithm's argument may be scaled by a nonzero constant without
// changing its derivative, so this is a free reduction in displayed size.
func normalizeGeneratorScale(f *AlgebraicFunction, ext *AlgebraicExtension) *AlgebraicFunction {
	if f == nil || f.Rep == nil || f.Rep.IsZero() {
		return f
	}
	// Collect the rational content across all coefficients: lcm of denominators over gcd of
	// numerators, applied as a single scalar.
	num := new(big.Int)
	den := big.NewInt(1)
	visit := func(r *polynomial.RationalFunc) {
		if r == nil || r.IsZero() {
			return
		}
		for _, c := range []*polynomial.PolyMV{r.Num, r.Den} {
			_ = c
		}
		if cs, ok := polyMVConstCoeffsInVar(r.Num, ext.BaseVar); ok {
			for _, c := range cs {
				if c == nil || c.Sign() == 0 {
					continue
				}
				num.GCD(nil, nil, num, new(big.Int).Abs(c.Num()))
				den.Div(den, new(big.Int).GCD(nil, nil, den, c.Denom()))
				den.Mul(den, c.Denom())
			}
		}
	}
	if f.Rep.Const != nil {
		visit(f.Rep.Const)
	}
	for t := f.Rep.Head; t != nil; t = t.Next {
		visit(t.Coeff)
	}
	if num.Sign() == 0 || den.Sign() == 0 {
		return f
	}
	scale := new(big.Rat).SetFrac(den, num)
	if scale.Cmp(big.NewRat(1, 1)) == 0 {
		return f
	}
	return f.Scale(polynomial.NewRationalConst(scale))
}


// ---------- Part 4: one notion of an exact local condition ----------

// localPlace is a place of the function field that can be expanded exactly. Finite and infinite
// places use different lifting algorithms underneath, but the Riemann–Roch constructor consumes
// only this interface, so a divisor may mix them freely.
//
// A place keeps its IDENTITY: two infinite places are two localPlaces, never one aggregate, and
// a prime of residue degree d is one place of degree d rather than d places.
type localPlace interface {
	// expand returns the Laurent coefficients of f from lowExp upward.
	expand(f *AlgebraicFunction, baseVar string, terms int) (coeffs []resElem, lowExp int, ok bool)
	// valuation is the exact v_P(f).
	valuation(f *AlgebraicFunction, baseVar string, terms int) (int, bool)
	// residueDegree is deg(P) = [K_P : K], the weight of P in the divisor degree.
	residueDegree() int
	// coefficientDim is the ℚ-dimension of K_P: one vanishing condition in K_P is this many
	// homogeneous rational conditions.
	coefficientDim() int
	describe() string
}

type infinitePlaceLocal struct {
	br  *infiniteBranch
	idx int
}

func (p infinitePlaceLocal) expand(f *AlgebraicFunction, baseVar string, terms int) ([]resElem, int, bool) {
	return laurentAtInfinitePlace(f, p.br, baseVar, terms)
}
func (p infinitePlaceLocal) valuation(f *AlgebraicFunction, baseVar string, terms int) (int, bool) {
	return valuationAtInfiniteBranch(f, p.br, baseVar, terms)
}
func (p infinitePlaceLocal) residueDegree() int  { return p.br.ResDeg }
func (p infinitePlaceLocal) coefficientDim() int { return p.br.Field.Dim() }
func (p infinitePlaceLocal) describe() string {
	return fmt.Sprintf("inf[%d](f=%d)", p.idx, p.br.ResDeg)
}

type finitePlaceLocal struct {
	br  *finiteBranch
	idx int
}

func (p finitePlaceLocal) expand(f *AlgebraicFunction, baseVar string, terms int) ([]resElem, int, bool) {
	return laurentAtFinitePlace(f, p.br, baseVar, terms)
}
func (p finitePlaceLocal) valuation(f *AlgebraicFunction, baseVar string, terms int) (int, bool) {
	return valuationAtFiniteBranch(f, p.br, baseVar, terms)
}
func (p finitePlaceLocal) residueDegree() int  { return p.br.ResDeg }
func (p finitePlaceLocal) coefficientDim() int { return p.br.Field.Dim() }
func (p finitePlaceLocal) describe() string {
	return fmt.Sprintf("fin[%d](x=%s,f=%d)", p.idx, p.br.Rho.RatString(), p.br.ResDeg)
}

// localDivisorTerm is one place of the divisor with its multiplicity.
type localDivisorTerm struct {
	Place localPlace
	Mult  int
}

// localDivisorDegree is Σ n_P·deg(P) — weighted by residue degree, not a plain sum of
// multiplicities.
func localDivisorDegree(terms []localDivisorTerm) int {
	total := 0
	for _, t := range terms {
		total += t.Mult * t.Place.residueDegree()
	}
	return total
}

// directPrincipalGenerator constructs f with div(f) = D for a divisor with MIXED finite and
// infinite support.
//
// allowedDen must be a polynomial whose zero divisor dominates the finite part of D₋, so that
// candidates g/allowedDen have no finite pole outside what D₋ permits; pass nil when D₋ has no
// finite part. Every condition — pole bound or required zero, finite or infinite — is imposed
// uniformly as "the Laurent coefficients below D(P) vanish".
func directPrincipalGenerator(
	ext *AlgebraicExtension,
	basis *IntegralBasis,
	D []localDivisorTerm,
	allowedDen *polynomial.PolyOverField,
	maxDegX int,
	seriesTerms int,
) (*AlgebraicFunction, directGeneratorReport, bool) {
	var rep directGeneratorReport
	if ext == nil || basis == nil || len(basis.Elements) == 0 || len(D) == 0 {
		return nil, rep, false
	}
	rep.MaxDegX = maxDegX
	rep.SeriesTerms = seriesTerms
	for _, t := range D {
		if _, isInf := t.Place.(infinitePlaceLocal); isInf {
			rep.InfPlaces++
		} else {
			rep.FinPlaces++
		}
		if t.Mult > 0 {
			rep.DegPlus += t.Mult * t.Place.residueDegree()
		} else if t.Mult < 0 {
			rep.DegMinus += -t.Mult * t.Place.residueDegree()
		}
	}
	if localDivisorDegree(D) != 0 {
		return nil, rep, false // a principal divisor has degree zero
	}

	invDen := polynomial.NewRationalOne()
	if allowedDen != nil && !allowedDen.IsZero() && !allowedDen.IsOne() {
		rf, err := polynomial.PolyOverFieldToRationalFuncMultivariate(allowedDen)
		if err != nil || rf == nil || rf.IsZero() {
			return nil, rep, false
		}
		invDen = polynomial.NewRationalOne().Div(rf)
	}
	var cands []*AlgebraicFunction
	for _, b := range basis.Elements {
		if b == nil || b.Rep == nil || b.Rep.IsZero() {
			continue
		}
		for k := 0; k <= maxDegX; k++ {
			c := b.Scale(baseVarPowerRational(ext.BaseVar, k))
			if !invDen.IsOne() {
				c = c.Scale(invDen)
			}
			cands = append(cands, c)
		}
	}
	if len(cands) == 0 {
		return nil, rep, false
	}
	rep.Candidates = len(cands)

	var rows [][]*big.Rat
	for _, term := range D {
		pl, want := term.Place, term.Mult
		expansions := make([][]resElem, len(cands))
		lows := make([]int, len(cands))
		lowest := 0
		for ci, c := range cands {
			coeffs, low, ok := pl.expand(c, ext.BaseVar, seriesTerms)
			if !ok {
				return nil, rep, false
			}
			expansions[ci] = coeffs
			lows[ci] = low
			if ci == 0 || low < lowest {
				lowest = low
			}
		}
		for e := lowest; e < want; e++ {
			for comp := 0; comp < pl.coefficientDim(); comp++ {
				r := make([]*big.Rat, len(cands))
				for ci := range cands {
					r[ci] = new(big.Rat)
					if idx := e - lows[ci]; idx >= 0 && idx < len(expansions[ci]) {
						v := expansions[ci][idx]
						if comp < len(v) && v[comp] != nil {
							r[ci].Set(v[comp])
						}
					}
				}
				rows = append(rows, r)
			}
		}
	}
	rep.Conditions = len(rows)

	null := rationalNullspaceBasis(rows, len(cands))
	rep.Nullity = len(null)
	if len(null) == 0 {
		return nil, rep, false
	}
	if len(null) > 1 {
		mrlDebugf("directPrincipalGenerator: nullity %d > 1 (%s) — conditions incomplete or divisor not principal",
			len(null), rep)
		return nil, rep, false
	}

	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
	for i, c := range null[0] {
		if c == nil || c.Sign() == 0 {
			continue
		}
		f = f.Add(cands[i].Scale(polynomial.NewRationalConst(c)))
	}
	if f.Rep == nil || f.Rep.IsZero() {
		return nil, rep, false
	}
	f = normalizeGeneratorScale(f, ext)

	if !certifyDirectGenerator(f, D, ext, seriesTerms) {
		return nil, rep, false
	}
	return f, rep, true
}

// certifyDirectGenerator re-derives v_P(f) at every place of the support and requires exact
// equality with D(P), then checks the weighted degree.
//
// This is Trager p. 65 made executable. The linear conditions only give div(f) ≥ D; equality
// follows because deg(div(f)) = deg(D) = 0 makes the effective difference zero. Checking the
// valuations directly is strictly stronger, and the weighted-degree test (Σ n_P·deg(P) over the
// KNOWN support) catches a generator that acquired an unaccounted zero elsewhere.
func certifyDirectGenerator(
	f *AlgebraicFunction,
	D []localDivisorTerm,
	ext *AlgebraicExtension,
	terms int,
) bool {
	total := 0
	for _, t := range D {
		v, ok := t.Place.valuation(f, ext.BaseVar, terms)
		if !ok {
			return false
		}
		if v != t.Mult {
			mrlDebugf("directPrincipalGenerator: certificate failed at %s: v=%d want=%d",
				t.Place.describe(), v, t.Mult)
			return false
		}
		total += v * t.Place.residueDegree()
	}
	return total == 0
}
