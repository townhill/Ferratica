package algebraic

// Stage B: the GPE6 principal divisors D_j = n_j·C_j, constructed directly on the ORIGINAL
// curve over the common residue field K.
//
// Stage A worked over ℚ. GPE6 needs the same construction over K = the common residue field
// (an existing SplitField, dimension 6 for ∫(1-x³)^(1/3)/(1-x+x²)dx), because the residue places
// carry coordinates in K. Three things change and nothing else:
//
//   - the finite places are lifted from the KNOWN point (ρ_k, r_k) ∈ K² that
//     residuePlacePointOverK already derives, rather than by factoring F(ρ, Y);
//   - the infinite places are lifted from roots of χ found IN K, since over K the degree-2
//     place of the rational model splits (K contains ω, hence ζ₆);
//   - the nullspace is taken over K rather than ℚ.
//
// Nothing here touches emission. It measures.

import (
	"fmt"
	"math/big"
	"time"

	"ferratica/polynomial"
)

// branchOverK is a local branch whose coefficients live in a base field K, for a place that is
// K-rational (residue degree 1). GPE6's residue places are all of this shape.
type branchOverK struct {
	K     exactField
	Rho   []*big.Rat // x(P) ∈ K; nil for an infinite place
	Y     fSeries    // y_P(t) over K
	Scale int        // infinite places only: y = Y/t^Scale
	Terms int
	AtInf bool
	Label string
}

func (b *branchOverK) residueDegree() int { return 1 }
func (b *branchOverK) describe() string   { return b.Label }

// liftFiniteBranchOverK Hensel-lifts y_P(t) at the known K-rational point (ρ, r) of the curve
// F(x, y) = 0, with t = x − ρ. The starting point is given, so no factorization over K is
// needed — F(ρ, r) = 0 is the input contract and is verified before lifting.
func liftFiniteBranchOverK(
	ext *AlgebraicExtension,
	K exactField,
	rho, r []*big.Rat,
	terms int,
) (*branchOverK, bool) {
	n := ext.MinimalPoly.Degree()
	if n < 1 || terms < 2 {
		return nil, false
	}
	// a_j(x) coefficients, embedded into K, then shifted to ρ.
	a := make([][]*big.Rat, n+1)
	cs, ok := rationalFuncPolyCoeffs(ext.MinimalPoly.Const, ext.BaseVar)
	if !ok {
		return nil, false
	}
	a[0] = cs
	for t := ext.MinimalPoly.Head; t != nil; t = t.Next {
		cs, ok := rationalFuncPolyCoeffs(t.Coeff, ext.BaseVar)
		if !ok || t.Exp < 0 || t.Exp > n {
			return nil, false
		}
		a[t.Exp] = cs
	}
	// a_j(ρ + t) by binomial expansion with K arithmetic.
	gs := make([]fSeries, n+1)
	for j := 0; j <= n; j++ {
		s := seriesZeroF(K, terms)
		for k, c := range a[j] {
			if c == nil || c.Sign() == 0 {
				continue
			}
			for i := 0; i <= k && i < terms; i++ {
				rp, ok := kPowOverField(K, rho, k-i)
				if !ok {
					return nil, false
				}
				coef := new(big.Rat).SetInt(binomialInt(k, i))
				coef.Mul(coef, c)
				v, ok := K.Mul(rp, K.FromRat(coef))
				if !ok {
					return nil, false
				}
				s[i] = K.Add(s[i], v)
			}
		}
		gs[j] = s
	}
	evalAt := func(Y fSeries, m int, deriv bool) (fSeries, bool) {
		acc := seriesZeroF(K, m)
		lo := 0
		if deriv {
			lo = 1
		}
		for j := n; j >= lo; j-- {
			p, ok := seriesMulF(K, acc, Y, m)
			if !ok {
				return nil, false
			}
			term := gs[j]
			if deriv {
				term, ok = seriesScaleF(K, gs[j], K.FromRat(big.NewRat(int64(j), 1)), m)
				if !ok {
					return nil, false
				}
			}
			acc = seriesAddF(K, p, term, m)
		}
		return acc, true
	}

	Y := seriesZeroF(K, terms)
	Y[0] = append([]*big.Rat(nil), r...)
	// Contract check: F(ρ, r) = 0 exactly.
	if chk, ok := evalAt(Y, 1, false); !ok || !K.IsZero(chk[0]) {
		return nil, false
	}
	for prec := 1; prec < terms; prec++ {
		m := prec + 1
		fv, ok1 := evalAt(Y, m, false)
		fy, ok2 := evalAt(Y, m, true)
		if !ok1 || !ok2 || K.IsZero(fy[0]) {
			return nil, false // ramified at this point
		}
		fyInv, ok := seriesInvF(K, fy, m)
		if !ok {
			return nil, false
		}
		corr, ok := seriesMulF(K, fv, fyInv, m)
		if !ok {
			return nil, false
		}
		for i := 0; i < m; i++ {
			Y[i] = K.Sub(Y[i], corr[i])
		}
	}
	chk, ok := evalAt(Y, terms, false)
	if !ok {
		return nil, false
	}
	for i := 0; i < terms; i++ {
		if !K.IsZero(chk[i]) {
			return nil, false
		}
	}
	return &branchOverK{K: K, Rho: rho, Y: Y, Terms: terms}, true
}

// liftInfiniteBranchesOverK lifts one branch per place over x = ∞, working in K. It requires the
// characteristic polynomial to SPLIT over K (all places K-rational), which is the GPE6 situation
// and is checked rather than assumed.
func liftInfiniteBranchesOverK(
	ext *AlgebraicExtension,
	sf *polynomial.SplitField,
	terms int,
) ([]*branchOverK, bool) {
	K := splitFieldAdapter{sf: sf}
	model, ok := buildScaledReciprocalModel(ext)
	if !ok {
		return nil, false
	}
	// χ(c) = G(0, c) over ℚ; its roots are sought in K.
	chi := polynomial.NewPolyOverFieldZero()
	for j := 0; j <= model.Degree; j++ {
		row := model.Coeffs[j]
		if len(row) == 0 || row[0] == nil || row[0].Sign() == 0 {
			continue
		}
		chi = chi.Add(polynomial.NewPolyOverFieldMonomial("c", polynomial.NewRationalConst(row[0]), j))
	}
	if chi.Degree() != model.Degree {
		return nil, false
	}
	roots, ok, err := sf.RootsOfPolynomialInField(chi, "c")
	if err != nil || !ok || len(roots) != model.Degree {
		return nil, false // does not split over K: out of scope, declined
	}

	gs := make([]fSeries, model.Degree+1)
	for j := 0; j <= model.Degree; j++ {
		s := seriesZeroF(K, terms)
		for e := 0; e < len(model.Coeffs[j]) && e < terms; e++ {
			if model.Coeffs[j][e] == nil || model.Coeffs[j][e].Sign() == 0 {
				continue
			}
			s[e] = K.FromRat(model.Coeffs[j][e])
		}
		gs[j] = s
	}
	evalAt := func(Y fSeries, m int, deriv bool) (fSeries, bool) {
		acc := seriesZeroF(K, m)
		lo := 0
		if deriv {
			lo = 1
		}
		for j := model.Degree; j >= lo; j-- {
			p, ok := seriesMulF(K, acc, Y, m)
			if !ok {
				return nil, false
			}
			term := gs[j]
			if deriv {
				term, ok = seriesScaleF(K, gs[j], K.FromRat(big.NewRat(int64(j), 1)), m)
				if !ok {
					return nil, false
				}
			}
			acc = seriesAddF(K, p, term, m)
		}
		return acc, true
	}

	var out []*branchOverK
	for ri, root := range roots {
		Y := seriesZeroF(K, terms)
		Y[0] = append([]*big.Rat(nil), root...)
		bad := false
		for prec := 1; prec < terms; prec++ {
			m := prec + 1
			fv, ok1 := evalAt(Y, m, false)
			fy, ok2 := evalAt(Y, m, true)
			if !ok1 || !ok2 || K.IsZero(fy[0]) {
				bad = true
				break
			}
			fyInv, ok := seriesInvF(K, fy, m)
			if !ok {
				bad = true
				break
			}
			corr, ok := seriesMulF(K, fv, fyInv, m)
			if !ok {
				bad = true
				break
			}
			for i := 0; i < m; i++ {
				Y[i] = K.Sub(Y[i], corr[i])
			}
		}
		if bad {
			return nil, false
		}
		chk, ok := evalAt(Y, terms, false)
		if !ok {
			return nil, false
		}
		for i := 0; i < terms; i++ {
			if !K.IsZero(chk[i]) {
				return nil, false
			}
		}
		out = append(out, &branchOverK{
			K: K, Y: Y, Scale: model.Scale, Terms: terms, AtInf: true,
			Label: fmt.Sprintf("inf[%d]", ri),
		})
	}
	return out, true
}

func kPowOverField(K exactField, a []*big.Rat, k int) ([]*big.Rat, bool) {
	out := K.One()
	for i := 0; i < k; i++ {
		v, ok := K.Mul(out, a)
		if !ok {
			return nil, false
		}
		out = v
	}
	return out, true
}

// expandOverK gives the Laurent coefficients of f along the branch, over K.
func (b *branchOverK) expand(f *AlgebraicFunction, baseVar string, terms int) ([][]*big.Rat, int, bool) {
	if f == nil || f.Rep == nil || terms < 1 {
		return nil, 0, false
	}
	K := b.K
	if terms > b.Terms {
		terms = b.Terms
	}
	type ls struct {
		shift int
		s     fSeries
	}
	mulL := func(p, q ls) (ls, bool) {
		m, ok := seriesMulF(K, p.s, q.s, terms)
		if !ok {
			return ls{}, false
		}
		return ls{shift: p.shift + q.shift, s: m}, true
	}
	addL := func(p, q ls) ls {
		sh := p.shift
		if q.shift > sh {
			sh = q.shift
		}
		align := func(x ls) fSeries {
			o := seriesZeroF(K, terms)
			for i := 0; i < terms; i++ {
				if j := i - (sh - x.shift); j >= 0 && j < len(x.s) {
					o[i] = x.s[j]
				}
			}
			return o
		}
		return ls{shift: sh, s: seriesAddF(K, align(p), align(q), terms)}
	}
	polyToLS := func(p *polynomial.PolyMV) (ls, bool) {
		cs, ok := polyMVConstCoeffsInVar(p, baseVar)
		if !ok {
			return ls{}, false
		}
		d := ratSliceDegree(cs)
		if d < 0 {
			return ls{shift: 0, s: seriesZeroF(K, terms)}, true
		}
		s := seriesZeroF(K, terms)
		if b.AtInf {
			// x = 1/t: Σ c_k x^k = t^{-d}·Σ c_k t^{d-k}
			for k := 0; k <= d; k++ {
				if cs[k] == nil || cs[k].Sign() == 0 {
					continue
				}
				if e := d - k; e < terms {
					s[e] = K.Add(s[e], K.FromRat(cs[k]))
				}
			}
			return ls{shift: d, s: s}, true
		}
		// x = ρ + t: binomial expansion.
		for k := 0; k <= d; k++ {
			if cs[k] == nil || cs[k].Sign() == 0 {
				continue
			}
			for i := 0; i <= k && i < terms; i++ {
				rp, ok := kPowOverField(K, b.Rho, k-i)
				if !ok {
					return ls{}, false
				}
				coef := new(big.Rat).SetInt(binomialInt(k, i))
				coef.Mul(coef, cs[k])
				v, ok := K.Mul(rp, K.FromRat(coef))
				if !ok {
					return ls{}, false
				}
				s[i] = K.Add(s[i], v)
			}
		}
		return ls{shift: 0, s: s}, true
	}
	ratToLS := func(r *polynomial.RationalFunc) (ls, bool) {
		if r == nil || r.IsZero() {
			return ls{shift: 0, s: seriesZeroF(K, terms)}, true
		}
		num, ok1 := polyToLS(r.Num)
		den, ok2 := polyToLS(r.Den)
		if !ok1 || !ok2 {
			return ls{}, false
		}
		lead := -1
		for i := 0; i < len(den.s); i++ {
			if !K.IsZero(den.s[i]) {
				lead = i
				break
			}
		}
		if lead < 0 {
			return ls{}, false
		}
		sh := seriesZeroF(K, terms)
		for i := 0; i+lead < len(den.s) && i < terms; i++ {
			sh[i] = den.s[i+lead]
		}
		inv, ok := seriesInvF(K, sh, terms)
		if !ok {
			return ls{}, false
		}
		return mulL(num, ls{shift: -(den.shift - lead), s: inv})
	}

	yL := ls{shift: b.Scale, s: b.Y}
	acc := ls{shift: 0, s: seriesZeroF(K, terms)}
	add := func(coeff *polynomial.RationalFunc, exp int) bool {
		term, ok := ratToLS(coeff)
		if !ok {
			return false
		}
		for i := 0; i < exp; i++ {
			term, ok = mulL(term, yL)
			if !ok {
				return false
			}
		}
		acc = addL(acc, term)
		return true
	}
	if f.Rep.Const != nil && !f.Rep.Const.IsZero() {
		if !add(f.Rep.Const, 0) {
			return nil, 0, false
		}
	}
	for t := f.Rep.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		if !add(t.Coeff, t.Exp) {
			return nil, 0, false
		}
	}
	return acc.s, -acc.shift, true
}

func (b *branchOverK) valuation(f *AlgebraicFunction, baseVar string, terms int) (int, bool) {
	cs, low, ok := b.expand(f, baseVar, terms)
	if !ok {
		return 0, false
	}
	for i, c := range cs {
		if !b.K.IsZero(c) {
			return low + i, true
		}
	}
	return 0, false
}

// gpe6DivisorTerm pairs a K-branch with its multiplicity in D_j.
type gpe6DivisorTerm struct {
	Branch *branchOverK
	Mult   int
}

// gpe6GeneratorReport is the Stage B measurement record.
type gpe6GeneratorReport struct {
	J            int
	Order        int
	BaseDim      int
	FinPlaces    int
	InfPlaces    int
	DegPlus      int
	DegMinus     int
	Candidates   int
	Conditions   int
	Nullity      int
	MaxDegX      int
	SeriesTerms  int
	Elapsed      time.Duration
	DegreeInX    int
	DegreeInY    int
	RenderedSize int
}

func (r gpe6GeneratorReport) String() string {
	return fmt.Sprintf(
		"j=%d n=%d dimK=%d places(fin=%d,inf=%d) deg(D+)=%d deg(D-)=%d "+
			"cands=%d conds=%d matrix=%dx%d nullity=%d maxDegX=%d terms=%d "+
			"degx=%d degy=%d chars=%d time=%s",
		r.J, r.Order, r.BaseDim, r.FinPlaces, r.InfPlaces, r.DegPlus, r.DegMinus,
		r.Candidates, r.Conditions, r.Conditions, r.Candidates, r.Nullity,
		r.MaxDegX, r.SeriesTerms, r.DegreeInX, r.DegreeInY, r.RenderedSize, r.Elapsed)
}

type gpe6CandidateExpansion struct {
	coeffs [][]*big.Rat
	low    int
}

type gpe6CandidateExpansionKey struct {
	branch    *branchOverK
	basisElem int
}

// gpe6GeneratorWorkspace is scoped to one divisor-generator search.  The candidate spaces tried
// by directGeneratorsForEmission are nested (degrees 2, 4, ..., 12), so rebuilding b*x^k/den and
// converting it through the full multivariate polynomial representation at every retry repeats
// exactly the same local expansions.  This workspace expands b/den once per branch and basis
// element, then obtains successive x-powers directly in K[[t]] (or K((t)) at infinity).
//
// The cache carries exact series only, is never package-global, and is discarded after the one
// generator has either been certified or declined.
type gpe6GeneratorWorkspace struct {
	allowedDen *polynomial.PolyOverField
	terms      int
	bases      map[int]*AlgebraicFunction
	expansions map[gpe6CandidateExpansionKey][]gpe6CandidateExpansion

	baseExpansionHits   int
	baseExpansionMisses int
}

func (w *gpe6GeneratorWorkspace) prepare(allowedDen *polynomial.PolyOverField, terms int) {
	if w.allowedDen == allowedDen && w.terms == terms && w.expansions != nil {
		return
	}
	w.allowedDen = allowedDen
	w.terms = terms
	w.bases = make(map[int]*AlgebraicFunction)
	w.expansions = make(map[gpe6CandidateExpansionKey][]gpe6CandidateExpansion)
	w.baseExpansionHits = 0
	w.baseExpansionMisses = 0
}

func (w *gpe6GeneratorWorkspace) candidatePowers(
	branch *branchOverK,
	basisElem int,
	basisFunction *AlgebraicFunction,
	invDen *polynomial.RationalFunc,
	baseVar string,
	maxDegX int,
	terms int,
) ([]gpe6CandidateExpansion, bool) {
	if w == nil || branch == nil || basisFunction == nil || maxDegX < 0 || terms < 1 {
		return nil, false
	}
	key := gpe6CandidateExpansionKey{branch: branch, basisElem: basisElem}
	powers := w.expansions[key]
	if len(powers) == 0 {
		base := w.bases[basisElem]
		if base == nil {
			base = basisFunction
			if invDen != nil && !invDen.IsOne() {
				base = base.Scale(invDen)
			}
			w.bases[basisElem] = base
		}
		cs, low, ok := branch.expand(base, baseVar, terms)
		if !ok {
			return nil, false
		}
		powers = append(powers, gpe6CandidateExpansion{coeffs: cs, low: low})
		w.baseExpansionMisses++
	} else {
		w.baseExpansionHits++
	}

	var xSeries fSeries
	if !branch.AtInf && len(powers) <= maxDegX {
		if branch.Rho == nil {
			return nil, false
		}
		xSeries = seriesZeroF(branch.K, terms)
		xSeries[0] = append([]*big.Rat(nil), branch.Rho...)
		if terms > 1 {
			xSeries[1] = branch.K.One()
		}
	}
	for len(powers) <= maxDegX {
		prev := powers[len(powers)-1]
		if branch.AtInf {
			// The reciprocal local coordinate is t=1/x, hence multiplication by x is the
			// exact Laurent shift t^-1 and does not alter the coefficient series.
			powers = append(powers, gpe6CandidateExpansion{coeffs: prev.coeffs, low: prev.low - 1})
			continue
		}
		next, ok := seriesMulF(branch.K, prev.coeffs, xSeries, terms)
		if !ok {
			return nil, false
		}
		powers = append(powers, gpe6CandidateExpansion{coeffs: next, low: prev.low})
	}
	w.expansions[key] = powers
	return powers[:maxDegX+1], true
}

// directGeneratorOverK is the Stage A construction with every field operation taken in K.
func directGeneratorOverK(
	ext *AlgebraicExtension,
	basis *IntegralBasis,
	K exactField,
	D []gpe6DivisorTerm,
	allowedDen *polynomial.PolyOverField,
	maxDegX int,
	terms int,
	rep *gpe6GeneratorReport,
) ([]candidateIndex, [][]*big.Rat, bool) {
	return directGeneratorOverKWithWorkspace(
		ext, basis, K, D, allowedDen, maxDegX, terms, rep, &gpe6GeneratorWorkspace{})
}

func directGeneratorOverKWithWorkspace(
	ext *AlgebraicExtension,
	basis *IntegralBasis,
	K exactField,
	D []gpe6DivisorTerm,
	allowedDen *polynomial.PolyOverField,
	maxDegX int,
	terms int,
	rep *gpe6GeneratorReport,
	workspace *gpe6GeneratorWorkspace,
) ([]candidateIndex, [][]*big.Rat, bool) {
	if ext == nil || basis == nil || len(basis.Elements) == 0 || len(D) == 0 {
		return nil, nil, false
	}
	if workspace == nil {
		workspace = &gpe6GeneratorWorkspace{}
	}
	workspace.prepare(allowedDen, terms)
	rep.BaseDim = K.Dim()
	rep.MaxDegX = maxDegX
	rep.SeriesTerms = terms
	degree := 0
	for _, t := range D {
		if t.Branch.AtInf {
			rep.InfPlaces++
		} else {
			rep.FinPlaces++
		}
		if t.Mult > 0 {
			rep.DegPlus += t.Mult * t.Branch.residueDegree()
		} else if t.Mult < 0 {
			rep.DegMinus += -t.Mult * t.Branch.residueDegree()
		}
		degree += t.Mult * t.Branch.residueDegree()
	}
	if degree != 0 {
		mrlDebugf("gpe6: divisor degree %d != 0", degree)
		return nil, nil, false
	}

	invDen := polynomial.NewRationalOne()
	if allowedDen != nil && !allowedDen.IsZero() && !allowedDen.IsOne() {
		rf, err := polynomial.PolyOverFieldToRationalFuncMultivariate(allowedDen)
		if err != nil || rf == nil || rf.IsZero() {
			return nil, nil, false
		}
		invDen = polynomial.NewRationalOne().Div(rf)
	}
	var cols []candidateIndex
	for bi, b := range basis.Elements {
		if b == nil || b.Rep == nil || b.Rep.IsZero() {
			continue
		}
		for k := 0; k <= maxDegX; k++ {
			// The column→basis mapping is recorded structurally; reconstruction never
			// re-derives or parses it.
			cols = append(cols, candidateIndex{BasisElem: bi, XPower: k})
		}
	}
	rep.Candidates = len(cols)
	if len(cols) == 0 {
		return nil, nil, false
	}

	var rows [][][]*big.Rat
	for _, term := range D {
		pl, want := term.Branch, term.Mult
		exps := make([][][]*big.Rat, len(cols))
		lows := make([]int, len(cols))
		lowest := 0
		ci := 0
		for bi, b := range basis.Elements {
			if b == nil || b.Rep == nil || b.Rep.IsZero() {
				continue
			}
			powers, ok := workspace.candidatePowers(
				pl, bi, b, invDen, ext.BaseVar, maxDegX, terms)
			if !ok {
				return nil, nil, false
			}
			for k := 0; k <= maxDegX; k++ {
				exps[ci] = powers[k].coeffs
				lows[ci] = powers[k].low
				if ci == 0 || powers[k].low < lowest {
					lowest = powers[k].low
				}
				ci++
			}
		}
		for e := lowest; e < want; e++ {
			row := make([][]*big.Rat, len(cols))
			for ci := range cols {
				row[ci] = K.Zero()
				if idx := e - lows[ci]; idx >= 0 && idx < len(exps[ci]) {
					row[ci] = exps[ci][idx]
				}
			}
			rows = append(rows, row)
		}
	}
	rep.Conditions = len(rows)

	null, ok := nullspaceOverField(K, rows, len(cols))
	if !ok {
		return nil, nil, false
	}
	rep.Nullity = len(null)
	if len(null) != 1 {
		mrlDebugf("gpe6: nullity %d (want 1)", len(null))
		return nil, nil, false
	}
	return cols, null[0], true
}

// ---------- emission: direct original-curve log arguments ----------

// kFuncToModelArgument converts a kFunc into the LogTerm argument representation: a polynomial
// in the extension variable whose coefficients are rational functions of x, with the K-elements
// carried into the RootSum parameter by toPoly.
//
// This is the whole point of the direct route: the argument is assembled from the numerator
// coefficients the nullspace already produced, over the candidate space's own denominator. No
// Weierstrass map, no adjugate, no norm — the three operations that made the pulled-back
// arguments explode.
func kFuncToModelArgument(
	f *kFunc,
	ext *AlgebraicExtension,
	toPoly func([]*big.Rat) (*polynomial.PolyMV, bool),
) (*polynomial.PolyOverField, bool) {
	if f == nil || toPoly == nil {
		return nil, false
	}
	denMV := polynomial.NewPolyConst(big.NewRat(1, 1))
	if d := ratSliceDeg(f.Den); d > 0 {
		acc := polynomial.NewPolyZero()
		for k := 0; k <= d; k++ {
			if f.Den[k] == nil || f.Den[k].Sign() == 0 {
				continue
			}
			term := polynomial.NewPolyConst(f.Den[k])
			for i := 0; i < k; i++ {
				term = term.Mul(polynomial.NewPolyVar(ext.BaseVar))
			}
			acc = acc.Add(term)
		}
		denMV = acc
	}
	out := polynomial.NewPolyOverFieldZero()
	for r := range f.N {
		numMV := polynomial.NewPolyZero()
		any := false
		for k := range f.N[r] {
			c := f.N[r][k]
			if c == nil || f.K.IsZero(c) {
				continue
			}
			zp, ok := toPoly(c)
			if !ok {
				return nil, false
			}
			term := zp
			for i := 0; i < k; i++ {
				term = term.Mul(polynomial.NewPolyVar(ext.BaseVar))
			}
			numMV = numMV.Add(term)
			any = true
		}
		if !any {
			continue
		}
		coeff := polynomial.NewRationalFunc(numMV, denMV)
		out = out.Add(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, coeff, r))
	}
	if out.IsZero() {
		return nil, false
	}
	return out, true
}

// directGeneratorsForEmission constructs one direct original-curve generator per certified
// elementary generator, certifying each divisor exactly at every place of its support.
//
// ok=false is an honest decline — a ramified place, a non-splitting characteristic polynomial,
// a nullity other than 1, or a failed valuation certificate — and the caller must then fall
// back rather than emit an uncertified argument.
func directGeneratorsForEmission(
	latticeBundle *CommonResidueLatticeCertification,
	elementaryBundle *ElementaryGeneratorCertification,
	sys *CombinationDivisorSystem,
	basis *IntegralBasis,
	model *genus1WeierstrassModel,
	poleDen *polynomial.PolyOverField,
) ([]*kFunc, bool) {
	if latticeBundle == nil || latticeBundle.Field == nil || latticeBundle.Field.SF == nil ||
		elementaryBundle == nil || basis == nil || basis.Extension == nil || model == nil {
		return nil, false
	}
	crf := latticeBundle.Field
	sf := crf.SF
	K := splitFieldAdapter{sf: sf}
	ext := basis.Extension
	if sys == nil {
		return nil, false
	}
	const terms = 40

	// Finite residue places on the ORIGINAL curve: the (ρ_k, r_k) in K that the pipeline
	// already derives, taken before any Weierstrass mapping.
	finite := make([]*branchOverK, len(crf.Roots))
	for k, root := range crf.Roots {
		var pd *OrbitPlaceData
		for i := range sys.Places {
			if sys.Places[i].OrbitIndex == root.OrbitIndex {
				pd = &sys.Places[i]
			}
		}
		if pd == nil || !pd.Built || pd.Rho == nil || pd.R == nil {
			return nil, false
		}
		rhoK, ok1 := sf.EvalUnivariateRationalFuncAtRoot(pd.Rho, root.Coords)
		rK, ok2 := sf.EvalUnivariateRationalFuncAtRoot(pd.R, root.Coords)
		if !ok1 || !ok2 {
			return nil, false
		}
		br, ok := liftFiniteBranchOverK(ext, K, rhoK, rK, terms)
		if !ok {
			return nil, false // ramified or otherwise unliftable: declined, never approximated
		}
		br.Label = fmt.Sprintf("fin%d", k)
		finite[k] = br
	}

	brs, ok := liftInfiniteBranchesOverK(ext, sf, terms)
	if !ok {
		return nil, false
	}
	// Order the lifted branches to match sys.InfinityPlaces. The model records X = 4C·μ where
	// y = s·μ·x + O(1), so the branch has Y(0) = s·μ.
	if model.cC == nil || model.cC.Sign() == 0 {
		return nil, false
	}
	fourCInv := new(big.Rat).Inv(new(big.Rat).Mul(big.NewRat(4, 1), model.cC))
	sVal, okS := radicalLeadingCubeRoot(ext)
	if !okS {
		return nil, false
	}
	infinite := make([]*branchOverK, len(sys.InfinityPlaces))
	for i, ip := range sys.InfinityPlaces {
		want := kVecScale(sVal, kVecScale(fourCInv, ip.Point.X))
		for _, b := range brs {
			if K.IsZero(K.Sub(b.Y[0], want)) {
				infinite[i] = b
				break
			}
		}
		if infinite[i] == nil {
			return nil, false
		}
		infinite[i].Label = fmt.Sprintf("inf%d", i)
	}

	out := make([]*kFunc, len(elementaryBundle.Generators))
	for j, gen := range elementaryBundle.Generators {
		if gen.Direction < 0 || gen.Direction >= len(sys.Combinations) {
			return nil, false
		}
		cd := sys.Combinations[gen.Direction]
		n := gen.Order

		// Every place carries a condition, including the multiplicity-zero ones: the candidate
		// space permits poles along the whole ℚ-prime under the residue places, so a place with
		// coefficient 0 must still be told "no pole here".
		var D []gpe6DivisorTerm
		maxPole := 0
		for k := range finite {
			m := 0
			if k < len(cd.Coeffs) {
				v := new(big.Int).Mul(n, cd.Coeffs[k])
				if !v.IsInt64() {
					return nil, false
				}
				m = int(v.Int64())
			}
			if -m > maxPole {
				maxPole = -m
			}
			D = append(D, gpe6DivisorTerm{Branch: finite[k], Mult: m})
		}
		for i := range infinite {
			m := 0
			if i < len(cd.InfinityCoeffs) {
				v := new(big.Int).Mul(n, cd.InfinityCoeffs[i])
				if !v.IsInt64() {
					return nil, false
				}
				m = int(v.Int64())
			}
			D = append(D, gpe6DivisorTerm{Branch: infinite[i], Mult: m})
		}
		allowedDen := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
		for i := 0; i < maxPole; i++ {
			if poleDen == nil {
				return nil, false
			}
			allowedDen = allowedDen.Mul(poleDen)
		}

		var solved *kFunc
		workspace := &gpe6GeneratorWorkspace{}
		for _, maxDegX := range []int{2, 4, 6, 8, 10, 12} {
			var rep gpe6GeneratorReport
			cols, vec, ok := directGeneratorOverKWithWorkspace(
				ext, basis, K, D, allowedDen, maxDegX, terms, &rep, workspace)
			if !ok || vec == nil {
				continue
			}
			raw, ok := reconstructKFunc(K, ext, basis, cols, vec, allowedDen)
			if !ok {
				continue
			}
			norm, ok := normalizeByKStar(raw)
			if !ok {
				continue
			}
			// Exact divisor certificate at every place of the support.
			weighted, good := 0, true
			for _, term := range D {
				v, ok := term.Branch.valuationKFunc(norm, terms)
				if !ok || v != term.Mult {
					good = false
					break
				}
				weighted += v * term.Branch.residueDegree()
			}
			if !good || weighted != 0 {
				continue
			}
			solved = norm
			mrlDebugf("direct generator j=%d: certified, maxDegX=%d, chars=%d",
				j, maxDegX, len(renderKFunc(norm, sf)))
			break
		}
		if solved == nil {
			return nil, false
		}
		out[j] = solved
	}
	return out, true
}

// radicalLeadingCubeRoot returns s with s^n = leading coefficient of M, for y^n = M(x), as a
// K-element. Only an exact rational root is accepted.
func radicalLeadingCubeRoot(ext *AlgebraicExtension) (*big.Rat, bool) {
	M, ok := extensionRadicand(ext)
	if !ok || M == nil {
		return nil, false
	}
	cs, ok := polyMVConstCoeffsInVar(M, ext.BaseVar)
	if !ok {
		return nil, false
	}
	d := ratSliceDegree(cs)
	n := ext.MinimalPoly.Degree()
	if d < 0 || d != n {
		return nil, false // y^n = M with deg M = n is the shape this matching assumes
	}
	lead := cs[d]
	// s^n = lead with s rational: try the obvious candidates.
	for _, cand := range []*big.Rat{big.NewRat(1, 1), big.NewRat(-1, 1)} {
		p := big.NewRat(1, 1)
		for i := 0; i < n; i++ {
			p.Mul(p, cand)
		}
		if p.Cmp(lead) == 0 {
			return cand, true
		}
	}
	return nil, false
}
