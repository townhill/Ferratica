package polynomial

import (
	"fmt"
	"math/big"
	"os"
	"sort"
	"time"
)

// splitFieldNormDegreeBudget caps the degree of the ℚ-norm factored at any tower-extension step
// (= factorDegree·towerDim). A single such factorization can run for minutes, so the builder
// declines UP FRONT when the exact degree bound is exceeded. Measured
// values place the threshold cleanly: the mixed-corpus deg-6 orbit (ℚ-dim 24 splitting field)
// peaks at norm degree 48 and builds; the full deg-12 residue polynomial's next step needs ≥72
// (the deg-6/deg-3 compositum, ℚ-dim ~144) and declines in <1s instead of running >10 minutes.
var splitFieldNormDegreeBudget = 60

// splitFieldWorkBudget bounds the TOTAL tower-norm work one BuildSplitFieldComplete call may
// spend, in coefficient bits (NestedAlgebraicExtension.WorkBudget). It is the never-hang bound on
// the axis the degree budgets above cannot see.
//
// WHY A DEGREE BUDGET IS NOT ENOUGH (Ferratica-qb8s). splitFieldNormDegreeBudget,
// shiftedNormDegreeCeiling and the maxShift band all bound DEGREE, and degree does not bound
// work. Measured on a product of five quadratics — identical shape, identical degree 10,
// identical tower in every row, varying ONLY the constants' bit size:
//
//	 1-bit constants   0.56s        24-bit constants  38.27s
//	 8-bit constants  20.70s        32-bit constants  49.13s
//	16-bit constants  29.41s
//
// The norm degree is 32 throughout, comfortably inside the degree budget of 60, and every one of
// those runs declined at the end anyway. The growth is pure coefficient swell and nothing bounded
// it, which is what let a single call run without end.
//
// THE VALUE IS MEASURED, like the degree budgets beside it. Worst spend across the corpus that
// actually builds splitting fields: 4,261 bits (the k6eu cross-generator field, polynomial) and
// 3,373 bits (the mixed 2x3 residue corpus, algebraic). The runaway band starts around 48,000
// bits and climbs without limit. 200,000 sits ~47x above everything the corpus needs and still
// caps the runaway; TestSplitFieldWorkBudget_CorpusHeadroom pins that margin so it cannot drift.
// Declining is always sound here — BuildSplitField's documented contract is a typed ok=false.
//
// WHAT THIS ACTUALLY BUYS, measured by scaling one input family clean past the budget:
//
//	constant ~   44 bits   41.84s   spent  83,307   (under budget: runs to completion)
//	constant ~  200 bits  235.62s   spent 219,963   (declines -- the worst case, see below)
//	constant ~  800 bits   15.75s   spent 287,414
//	constant ~ 3000 bits    0.81s   spent 626,987
//	constant ~12000 bits    8.08s   spent 867,180
//
// Past the budget the time COLLAPSES instead of growing: the cost stops tracking the input and
// starts tracking the budget. That is the property the bug report was missing.
//
// RESIDUAL, stated rather than papered over (CLAUDE.md §7). The budget bounds the NUMBER of
// expensive steps, not the duration of any single one: it is checked before each shift and before
// each refactor, and the subresultant PRS inside a norm is separately limited by
// splitFieldNormPRSWorkLimit, but ONE FactorUnivariateQ call on a large norm still has no work
// limit of its own (5-6s per call on the five-quadratic case). So the worst case is not the budget
// divided by a rate -- it is the budget plus one unmetered factorization, and the row above shows
// it at 235s for inputs sitting right on the boundary. Bounded, but not fast.
//
// NOT "exponential in the number of modular factors", which is what this comment used to say and
// what Ferratica-t5xp originally claimed. That mechanism is DISPROVEN for this codebase:
// factorization.go caps exhaustive subset recombination at 18 factors, routes 19-26 through
// trace-pruned Zassenhaus under a 40,000,000-subset budget, and sends the rest to an LLL path
// guarded at lllRecombinationMaxBits=100,000 and lllBoundedMaxIterations=2000. Classical
// Berlekamp-Zassenhaus does have the exponential-subset problem; this implementation has put
// ceilings around it.
//
// The axis that is actually unbounded is COEFFICIENT BITS, the same one this budget measures.
// FactorUnivariateQ's Hensel precision follows landauBound = 2^deg*max|a_i| (factorization.go:1975)
// through targetModulus = 2*bound*|lc|, and the lift advances one p-adic digit per iteration
// (factorization.go:955), so the number of lifting stages grows linearly in coefficient bit length
// while each stage manipulates wider integers. Tightening that needs a metered work limit inside
// the general rational factorizer, which is used far beyond this path; tracked as
// Ferratica-t5xp.
//
// The value is chosen for CAPABILITY over speed, per CLAUDE.md §3/§5: a budget low enough to make
// the worst case quick would also start declining fields that are merely expensive rather than
// runaway, and a wrong decline loses an answer the pipeline could have had.
var splitFieldWorkBudget = 200_000

// splitFieldFactorizationWorkBudget is the per-call allowance handed to FactorUnivariateQ from a
// budgeted splitting-field build (Ferratica-t5xp). Bit-OPERATIONS, a different currency
// from splitFieldWorkBudget's coefficient bits -- see NestedAlgebraicExtension.factorizationOptions.
//
// CALIBRATED, not guessed, and the calibration caught a real error: the first value tried here was
// 1<<34, which is BELOW the worst spend the corpus actually incurs (2.16e10) and would have clipped
// a live case. Measured max single-call spend per corpus splitting field:
//
//	(z^3-2)(z^2-3)            7.50e4     k6eu (z^4-4/27z^2-1/8748)(z^2-3)   4.28e5
//	5 quads 1-bit             2.64e6     (z^3-2)(z^2-3)(z^2-5)              3.71e6
//	4 quads 16-bit            1.15e7  <- worst field that actually BUILDS
//	5/6 quads 32-bit          2.16e10 <- fields that decline anyway on the coefficient-bit budget
//
// 1<<38 clears the worst builder by ~2.4e4x and the overall worst by ~12.7x, so no current
// behaviour changes. TestSplitFieldFactorizationBudgetHeadroom pins that margin.
//
// Exceeding it is a conservative under-factorization at the caller, never a wrong answer:
// factorOverTower returns the unfactored polynomial and the next workExhausted check produces the
// documented ok=false. The degradation is graceful enough that corpus OUTCOMES are unchanged even
// at a budget of 1 -- which is why this constant must be calibrated on measured SPEND rather than
// by checking whether the corpus still builds.
var splitFieldFactorizationWorkBudget uint64 = 1 << 38

// splitFieldNormPRSWorkLimit bounds ONE resultant inside a budgeted tower norm, in the sparse
// term-count currency subresultantPRSWithCoefficientWorkLimit uses. This is the guard on a
// single unbounded SubresultantPRS; splitFieldWorkBudget is the guard on the sequence of them.
// The two measure different axes and neither implies the other.
const splitFieldNormPRSWorkLimit = 20_000_000

var splitFieldDebug = os.Getenv("BL_SPLIT_DEBUG") != ""

// Exact splitting-field construction for a squarefree polynomial over ℚ, used by the
// mixed-piece residue-lattice certificate (algebraic/, plan
// implementation_plan_mixed_piece_residue_lattice_certificate.md, Phase B). All roots are
// represented exactly as elements of one common field K = ℚ(a_1,…,a_n) (a tower of simple
// extensions), as ℚ-coordinate vectors in the tower monomial basis, so ℚ-linear relations
// among residues can be tested by exact coordinate arithmetic — never by modular labels.
//
// Soundness: the construction is exact (factorization over number fields + triangular
// reduction); every returned root is verified to satisfy the input polynomial in K. On any
// budget overrun (field dimension or factorization) it returns ok=false (a typed decline),
// never a guess.

// RenameMainVarPolyOverField returns a copy of g with its MAIN variable relabeled to newVar,
// WITHOUT evaluating it. This is the correct way to turn a computed factor (a polynomial in
// the current main variable, with coefficients in the lower tower variables) into the minimal
// polynomial of a freshly adjoined root: safeSubstituteVarInPolyOverField would instead
// SUBSTITUTE the variable and collapse the polynomial to a constant (Var==""), which the
// nested-extension factorizer then rejects. Relabeling preserves the degree/term structure;
// the coefficients (in lower variables) are unchanged.
func RenameMainVarPolyOverField(g *PolyOverField, newVar string) *PolyOverField {
	if g == nil {
		return nil
	}
	out := &PolyOverField{Var: newVar, Const: g.Const}
	tail := &out.Head
	for t := g.Head; t != nil; t = t.Next {
		nt := &TermOverField{Coeff: t.Coeff, Exp: t.Exp}
		*tail = nt
		tail = &nt.Next
	}
	return out
}

// SplitField is the exact splitting field K = ℚ(a_1,…,a_n) of a polynomial, with every root
// expressed as a ℚ-coordinate vector in the tower monomial basis.
type SplitField struct {
	Vars  []string     // tower variables a_1,…,a_n (in adjunction order)
	Degs  []int        // per-level degree [K_i : K_{i-1}]
	Dim   int          // [K:ℚ] = ∏ Degs
	Monos [][]int      // basis monomials; Monos[m][i] = exponent of Vars[i] (0 ≤ exp < Degs[i])
	Roots [][]*big.Rat // each input root as a coordinate vector of length Dim over Monos
	ext   *NestedAlgebraicExtension
}

// BuildSplitField builds the splitting field of the squarefree polynomial f (main variable
// mainVar) and returns all of its roots as exact ℚ-coordinate vectors in the common field.
// Returns ok=false (typed budget decline) when the field dimension would exceed dimBudget or
// a step is unsupported (e.g. a non-rational leading coefficient on a linear factor).
func BuildSplitField(f *PolyOverField, mainVar string, dimBudget int) (*SplitField, bool, error) {
	return buildSplitFieldOpt(f, mainVar, dimBudget, false)
}

// BuildSplitFieldComplete is BuildSplitField with Trager's shifted-norm factorization enabled,
// for callers that need every factor split rather than the coarse factorization the plain norm
// yields. It costs an extra tower norm per shift attempt, so it is a separate entry point rather
// than the default — see NestedAlgebraicExtension.AllowShiftedFactorization.
func BuildSplitFieldComplete(f *PolyOverField, mainVar string, dimBudget int) (*SplitField, bool, error) {
	return buildSplitFieldOpt(f, mainVar, dimBudget, true)
}

func buildSplitFieldOpt(f *PolyOverField, mainVar string, dimBudget int, allowShift bool) (*SplitField, bool, error) {
	ext := NewNestedAlgebraicExtension()
	ext.AllowShiftedFactorization = allowShift
	// The work budget is carried on ext, alongside AllowShiftedFactorization, so no exported
	// signature changes and every caller that builds its own extension stays unbudgeted.
	ext.WorkBudget = splitFieldWorkBudget
	sf, ok, err := buildSplitFieldInto(f, mainVar, dimBudget, ext)
	if err != nil || ok || allowShift || !ext.fieldRefuted() {
		return sf, ok, err
	}
	// The unshifted build was REFUTED by the field certificate: it adjoined a level whose root
	// was already in the tower (√30 beside √2, √3, √5; √−3 beside ω), which the plain norm cannot
	// see (tower_field_certificate.go). Trager's shifted factorization does see such roots, so the
	// build is repeated once with it, on a fresh extension and budget, and certified again. A
	// decline that was NOT a refutation (budget, cap, an uncertified factorization) is returned
	// as it is: the shift cannot help there and would only spend the budget twice.
	if splitFieldDebug {
		fmt.Printf("[BuildSplitField] the unshifted tower is a product of fields — rebuilding with the shifted factorization\n")
	}
	ext = NewNestedAlgebraicExtension()
	ext.AllowShiftedFactorization = true
	ext.WorkBudget = splitFieldWorkBudget
	return buildSplitFieldInto(f, mainVar, dimBudget, ext)
}

// buildSplitFieldInto is buildSplitFieldOpt with the extension supplied by the caller, so the
// work actually accounted for a build is observable (ext.WorkSpent) instead of being discarded
// with the local. The regression tests measure spend through this seam rather than timing the
// call; see split_field_work_budget_test.go.
func buildSplitFieldInto(f *PolyOverField, mainVar string, dimBudget int, ext *NestedAlgebraicExtension) (*SplitField, bool, error) {
	if f == nil || f.Degree() < 1 {
		return nil, false, fmt.Errorf("BuildSplitField: need a degree ≥ 1 polynomial")
	}
	dim := 1
	maxNorm := 0
	defer func() {
		if splitFieldDebug {
			fmt.Printf("[BuildSplitField] f deg=%d final dim=%d maxNormDeg=%d levels=%d workSpent=%d/%d\n",
				f.Degree(), dim, maxNorm, len(ext.Levels), ext.workSpent, ext.WorkBudget)
		}
	}()
	const maxLevels = 24
	letters := "abcdefghijklmnopqrstuvwxyz"

	// Adjoin roots of non-linear factors until f splits completely. Optimization: keep a
	// worklist of UNSPLIT factors and only re-factor those (degrees shrink as roots split
	// off), instead of re-factoring all of f each pass — re-splitting siblings when the
	// tower grows captures cross-orbit field overlaps cheaply.
	work, err := FactorOverNestedExtension(f, ext, mainVar)
	if err != nil {
		return nil, false, fmt.Errorf("BuildSplitField: initial factor: %w", err)
	}
	for {
		// Typed budget decline, same contract as the dimension and norm-degree budgets below:
		// ok=false, no error, never a partial field presented as a complete one.
		if ext.workExhausted() {
			if splitFieldDebug {
				fmt.Printf("[BuildSplitField] work budget exhausted (%d/%d bits) — declining\n",
					ext.workSpent, ext.WorkBudget)
			}
			return nil, false, nil
		}
		var nonlinear *PolyOverField
		for _, fa := range work {
			if fa != nil && fa.Degree() >= 2 {
				nonlinear = fa
				break
			}
		}
		if nonlinear == nil {
			break // every worklist factor is linear: f splits over the current tower
		}
		if len(ext.Levels) >= maxLevels {
			return nil, false, nil
		}
		nv := string(letters[len(ext.Levels)])
		dim *= nonlinear.Degree()
		if dim > dimBudget {
			return nil, false, nil
		}
		ext.Levels = append(ext.Levels, &AlgebraicExtensionLevel{
			Var:     nv,
			MinPoly: RenameMainVarPolyOverField(nonlinear, nv),
			Degree:  nonlinear.Degree(),
		})
		// Re-factor every still-non-linear worklist factor over the extended tower
		// (a sibling factor may split further once the field grows; linear factors are
		// already roots and are kept as-is).
		var next []*PolyOverField
		for _, fa := range work {
			if fa == nil || fa.Degree() < 1 {
				continue
			}
			if fa.Degree() == 1 {
				next = append(next, fa)
				continue
			}
			// Bound the cost of the next factorization: factoring fa over a dimension-dim
			// tower produces a norm of degree fa.Degree()·dim to factor over ℚ. A single
			// such factorization can have prohibitive exact arithmetic, so decline UP FRONT
			// when the norm degree exceeds the structural budget. This is
			// the hard never-hang bound; declining is always sound.
			nd := fa.Degree() * dim
			if nd > splitFieldNormDegreeBudget {
				// Past the budget, a binomial whose root was just adjoined still splits WITHOUT a
				// norm when the tower holds μ_n (Lang VI §6 Thm 6.2(ii)); see
				// splitBinomialByRootsOfUnity. Only that verified exact factorization is accepted
				// here, and only in place of the decline, so builds within budget are unchanged.
				known := append(append([]*PolyOverField(nil), next...), work...)
				if lin, ok := splitBinomialByRootsOfUnity(fa, f, ext, known); ok {
					if splitFieldDebug {
						fmt.Printf("[BuildSplitField]   binomial fa.deg=%d dim=%d split by its known root times mu_%d (norm degree %d not needed)\n",
							fa.Degree(), dim, fa.Degree(), nd)
					}
					next = append(next, lin...)
					continue
				}
				return nil, false, nil
			}
			if ext.workExhausted() {
				return nil, false, nil
			}
			if nd > maxNorm {
				maxNorm = nd
			}
			var fstart time.Time
			if splitFieldDebug {
				fstart = time.Now()
			}
			sub, ferr := FactorOverNestedExtension(fa, ext, mainVar)
			if splitFieldDebug {
				fmt.Printf("[BuildSplitField]   refactor fa.deg=%d dim=%d normDeg=%d took %.2fs -> %d factors\n",
					fa.Degree(), dim, nd, time.Since(fstart).Seconds(), len(sub))
			}
			if ferr != nil {
				return nil, false, fmt.Errorf("BuildSplitField: refactor: %w", ferr)
			}
			next = append(next, sub...)
		}
		work = next
	}

	// FIELD CERTIFICATE. A level is adjoined above whenever the (unshifted) tower factorization
	// leaves a factor unsplit, and that factorization cannot split a factor whose root is already
	// in the tower unless the root is a generator or a pairwise product of generators. So the
	// tower can be a product of fields: (z^2-2)(z^2-3)(z^2-5)(z^2-30) built "dim 16" (true degree
	// 8) with √30 = √2·√3·√5 adjoined again, and the review of the binomial split above found
	// (z^2-2)(z^2-3)(z^2-5)(z^2-7)(z^2-210) built "dim 32" (true degree 16). ok = true promises a
	// FIELD to the residue lattice, so the finished tower is certified one (a primitive element's
	// characteristic polynomial irreducible over Q, tower_field_certificate.go) and anything not
	// certified declines, exactly like the budgets above.
	if !ext.certifiedField() {
		if splitFieldDebug {
			fmt.Printf("[BuildSplitField] dim=%d levels=%d: the tower is not certified a field — declining\n",
				dim, len(ext.Levels))
		}
		return nil, false, nil
	}

	// The budget bounds the BUILD, and the build is over. ext is about to be handed to the
	// SplitField and stays reachable through sf.Extension(), so every later factorization
	// against this field — RootsOfPolynomialInField, the tower-gcd callers — would otherwise
	// keep billing the same accumulator and could eventually trip a decline for no reason of
	// their own. Release it, so post-build use has exactly the behaviour it had before the
	// budget existed. workSpent is left intact: it is the build's measurement.
	ext.WorkBudget = 0

	vars := make([]string, len(ext.Levels))
	degs := make([]int, len(ext.Levels))
	for i, lv := range ext.Levels {
		vars[i] = lv.Var
		degs[i] = lv.Degree
	}
	monos := enumerateTowerMonomials(degs)
	sf := &SplitField{Vars: vars, Degs: degs, Dim: len(monos), Monos: monos, ext: ext}

	// Collect each distinct root (the worklist now holds only linear factors) as a reduced
	// coordinate vector.
	seen := map[string]bool{}
	for _, fa := range work {
		if fa == nil || fa.Degree() != 1 {
			if fa != nil && fa.Degree() >= 2 {
				return nil, false, nil // did not fully split within scope
			}
			continue
		}
		// A linear factor from the shifted factorization is a gcd over the tower and carries a
		// tower-valued leading coefficient; linearFactorRootCoords inverts it in the field
		// (Ferratica-k6eu), where the monic-only extraction declined the whole build.
		coords, ok := sf.linearFactorRootCoords(fa)
		if !ok {
			return nil, false, nil
		}
		if val, vok := sf.EvalRationalPolyAtRoot(f, coords); !vok || !sf.IsZeroVec(val) {
			return nil, false, fmt.Errorf("BuildSplitField: a root fails f in K (construction bug)")
		}
		key := coordKey(coords)
		if seen[key] {
			continue
		}
		seen[key] = true
		sf.Roots = append(sf.Roots, coords)
	}
	if len(sf.Roots) != f.Degree() {
		// squarefree f must have exactly deg distinct roots in its splitting field
		return nil, false, nil
	}
	return sf, true, nil
}

// BuildSplitFieldWithDeadline is retained for source compatibility. Scheduler
// time no longer affects the exact tower; deterministic dimension, level, and
// norm-degree bounds decide whether construction is attempted.
func BuildSplitFieldWithDeadline(
	f *PolyOverField,
	mainVar string,
	dimBudget int,
	deadline time.Time,
) (*SplitField, bool, error) {
	_ = deadline
	return BuildSplitField(f, mainVar, dimBudget)
}

// linearFactorRootMV extracts the root of a linear factor `lead·x + c0` as the tower element
// −c0/lead, requiring lead to be a rational constant (so no field inversion is needed). The
// result is reduced to canonical form modulo the tower.
func linearFactorRootMV(lin *PolyOverField, ext *NestedAlgebraicExtension, vars []string) (*PolyMV, bool) {
	lead := lin.LeadingCoeff()
	if lead == nil || !lead.IsConstant() || lead.Num == nil || !lead.Num.IsConstant() ||
		lead.Den == nil || !lead.Den.IsConstant() || lead.Num.Const == nil || lead.Den.Const == nil {
		return nil, false
	}
	leadRat := new(big.Rat).Quo(lead.Num.Const, lead.Den.Const)
	if leadRat.Sign() == 0 {
		return nil, false
	}
	c0 := getConstantTerm(lin) // RationalFunc in tower vars
	if c0 == nil || c0.Den == nil || !c0.Den.IsConstant() || c0.Den.Const == nil || c0.Den.Const.Sign() == 0 {
		return nil, false
	}
	// root = −c0/lead = (c0.Num) · (−1/(leadRat·c0.Den))
	scale := new(big.Rat).Neg(new(big.Rat).Inv(new(big.Rat).Mul(leadRat, c0.Den.Const)))
	root := c0.Num.Mul(NewPolyConst(scale))
	return reduceModTower(root, ext), true
}

// reduceModTower reduces a tower element to canonical form (each variable's exponent below its
// level degree) by triangular reduction: repeatedly reduce modulo each level's minimal
// polynomial, top variable first, until stable.
func reduceModTower(e *PolyMV, ext *NestedAlgebraicExtension) *PolyMV {
	if e == nil || len(ext.Levels) == 0 {
		return e
	}
	for pass := 0; pass < len(ext.Levels)+2; pass++ {
		changed := false
		for i := len(ext.Levels) - 1; i >= 0; i-- {
			lv := ext.Levels[i]
			pof, err := PolyMVToPolyOverFieldByVar(e, lv.Var)
			if err != nil || pof == nil {
				continue
			}
			if pof.Degree() < lv.Degree {
				continue
			}
			reduced := reduceModMinPoly(pof, lv.MinPoly, lv.Var)
			e = reduced.ToPolyMV()
			changed = true
		}
		if !changed {
			break
		}
	}
	return e
}

// enumerateTowerMonomials lists the basis monomials of the tower: exponent vectors with
// 0 ≤ e_i < degs[i]. Order is deterministic (lexicographic on exponent vectors).
func enumerateTowerMonomials(degs []int) [][]int {
	out := [][]int{{}}
	for _, d := range degs {
		var next [][]int
		for _, prefix := range out {
			for e := 0; e < d; e++ {
				nv := append(append([]int{}, prefix...), e)
				next = append(next, nv)
			}
		}
		out = next
	}
	if len(degs) == 0 {
		return [][]int{{}}
	}
	sort.Slice(out, func(i, j int) bool {
		for k := range out[i] {
			if out[i][k] != out[j][k] {
				return out[i][k] < out[j][k]
			}
		}
		return false
	})
	return out
}

// polyMVToTowerCoords expresses a (canonically reduced) tower element as a ℚ-coordinate vector
// over sf.Monos. Returns ok=false if any monomial exponent is out of range (not reduced) or a
// coefficient is non-rational.
func polyMVToTowerCoords(e *PolyMV, sf *SplitField) ([]*big.Rat, bool) {
	coords := make([]*big.Rat, sf.Dim)
	for i := range coords {
		coords[i] = new(big.Rat)
	}
	idx := map[string]int{}
	for m, mono := range sf.Monos {
		idx[monoKey(mono)] = m
	}
	terms, ok := polyMVMonomialTerms(e, sf.Vars)
	if !ok {
		return nil, false
	}
	for _, t := range terms {
		m, found := idx[monoKey(t.exps)]
		if !found {
			return nil, false // not reduced into the basis
		}
		coords[m].Add(coords[m], t.coeff)
	}
	return coords, true
}

type mvTerm struct {
	exps  []int
	coeff *big.Rat
}

// polyMVMonomialTerms decomposes a PolyMV over the given tower variables into (exponent-vector,
// rational-coefficient) terms. Returns ok=false if the polynomial mentions a non-tower variable
// or carries a non-rational coefficient.
func polyMVMonomialTerms(e *PolyMV, vars []string) ([]mvTerm, bool) {
	varIdx := map[string]int{}
	for i, v := range vars {
		varIdx[v] = i
	}
	var out []mvTerm
	var rec func(p *PolyMV, exps []int) bool
	rec = func(p *PolyMV, exps []int) bool {
		if p == nil {
			return true
		}
		if p.IsConstant() {
			if p.Const == nil || p.Const.Sign() == 0 {
				return true
			}
			out = append(out, mvTerm{exps: append([]int{}, exps...), coeff: new(big.Rat).Set(p.Const)})
			return true
		}
		vi, ok := varIdx[p.Var]
		if !ok {
			return false // mentions a non-tower variable
		}
		for term := p.Head; term != nil; term = term.Next {
			ne := append([]int{}, exps...)
			ne[vi] += term.Exp
			if !rec(term.Coeff, ne) {
				return false
			}
		}
		return true
	}
	if !rec(e, make([]int, len(vars))) {
		return nil, false
	}
	return out, true
}

// coordsToPolyMV reconstructs a tower element (PolyMV in the tower variables) from a
// coordinate vector over sf.Monos.
func (sf *SplitField) coordsToPolyMV(coords []*big.Rat) *PolyMV {
	acc := NewPolyZero()
	for m, c := range coords {
		if c.Sign() == 0 {
			continue
		}
		term := NewPolyConst(new(big.Rat).Set(c))
		for i, e := range sf.Monos[m] {
			for k := 0; k < e; k++ {
				term = term.Mul(NewPolyVar(sf.Vars[i]))
			}
		}
		acc = acc.Add(term)
	}
	return acc
}

// EvalUnivariateRationalFuncAtRoot evaluates a RationalFunc whose numerator and denominator are
// univariate PolyMVs (in the residue variable) with rational coefficients, at the field element
// `root`, returning the value as a coordinate vector in K. Used to place a residue z_k onto the
// curve by evaluating the residue-place functions ρ(z), r(z) at z = z_k.
func (sf *SplitField) EvalUnivariateRationalFuncAtRoot(rf *RationalFunc, root []*big.Rat) ([]*big.Rat, bool) {
	if rf == nil {
		return sf.scalarVec(new(big.Rat)), true
	}
	numC, ok := polyMVUnivariateRatCoeffs(rf.Num)
	if !ok {
		return nil, false
	}
	denC, ok := polyMVUnivariateRatCoeffs(rf.Den)
	if !ok {
		return nil, false
	}
	numK := sf.hornerRatCoeffs(numC, root)
	denK := sf.hornerRatCoeffs(denC, root)
	denInv, ok := sf.Inv(denK)
	if !ok {
		return nil, false
	}
	return sf.Mul(numK, denInv)
}

// hornerRatCoeffs evaluates Σ coeffs[i]·root^i in K via Horner.
func (sf *SplitField) hornerRatCoeffs(coeffs []*big.Rat, root []*big.Rat) []*big.Rat {
	acc := make([]*big.Rat, sf.Dim)
	for i := range acc {
		acc[i] = new(big.Rat)
	}
	for i := len(coeffs) - 1; i >= 0; i-- {
		prod, ok := sf.Mul(acc, root)
		if !ok {
			return acc
		}
		acc = prod
		if coeffs[i] != nil && coeffs[i].Sign() != 0 {
			acc[0].Add(acc[0], coeffs[i]) // + coeffs[i]·1  (index 0 is the constant monomial)
		}
	}
	return acc
}

// Mul returns the product a·b in K as a coordinate vector.
func (sf *SplitField) Mul(a, b []*big.Rat) ([]*big.Rat, bool) {
	prod := sf.coordsToPolyMV(a).Mul(sf.coordsToPolyMV(b))
	prod = reduceModTower(prod, sf.ext)
	return polyMVToTowerCoords(prod, sf)
}

// scalarVec returns the element c·1 of K (c rational) as a coordinate vector.
func (sf *SplitField) scalarVec(c *big.Rat) []*big.Rat {
	v := make([]*big.Rat, sf.Dim)
	for i := range v {
		v[i] = new(big.Rat)
	}
	for m, mono := range sf.Monos {
		allZero := true
		for _, e := range mono {
			if e != 0 {
				allZero = false
				break
			}
		}
		if allZero {
			v[m] = new(big.Rat).Set(c)
			break
		}
	}
	return v
}

func (sf *SplitField) addVecInto(dst, src []*big.Rat, scale *big.Rat) {
	for i := range dst {
		dst[i].Add(dst[i], new(big.Rat).Mul(src[i], scale))
	}
}

// EvalRationalPolyAtRoot evaluates a polynomial f with rational coefficients (a
// PolyOverField in mainVar whose coefficients are rational constants) at the element `root`
// of K, returning the value as a coordinate vector. Used to verify that each computed root
// actually satisfies its residue factor in K (f(root) == 0). Returns ok=false if f has a
// non-rational coefficient.
func (sf *SplitField) EvalRationalPolyAtRoot(f *PolyOverField, root []*big.Rat) ([]*big.Rat, bool) {
	coeffs, deg, ok := rationalCoeffsByDegree(f)
	if !ok {
		return nil, false
	}
	acc := make([]*big.Rat, sf.Dim) // Horner accumulator, starts at 0
	for i := range acc {
		acc[i] = new(big.Rat)
	}
	for d := deg; d >= 0; d-- {
		if d < deg {
			prod, mok := sf.Mul(acc, root)
			if !mok {
				return nil, false
			}
			acc = prod
		}
		if coeffs[d] != nil && coeffs[d].Sign() != 0 {
			sf.addVecInto(acc, sf.scalarVec(coeffs[d]), big.NewRat(1, 1))
		}
	}
	return acc, true
}

// rationalCoeffsByDegree extracts the rational coefficients of a PolyOverField (indexed by
// degree); ok=false if any coefficient is non-constant or non-rational.
func rationalCoeffsByDegree(f *PolyOverField) ([]*big.Rat, int, bool) {
	deg := f.Degree()
	out := make([]*big.Rat, deg+1)
	for i := range out {
		out[i] = new(big.Rat)
	}
	getRat := func(rf *RationalFunc) (*big.Rat, bool) {
		if rf == nil {
			return new(big.Rat), true
		}
		if !rf.IsConstant() {
			return nil, false
		}
		// A constant RationalFunc: extract numerator/denominator values, treating a nil/absent
		// constant (the zero polynomial's representation) as 0 for the numerator and 1 for the
		// denominator — e.g. the constant term of a bare monomial like "t".
		num := new(big.Rat)
		if rf.Num != nil {
			if !rf.Num.IsConstant() {
				return nil, false
			}
			if rf.Num.Const != nil {
				num.Set(rf.Num.Const)
			}
		}
		den := big.NewRat(1, 1)
		if rf.Den != nil {
			if !rf.Den.IsConstant() {
				return nil, false
			}
			if rf.Den.Const != nil {
				den.Set(rf.Den.Const)
			}
		}
		if den.Sign() == 0 {
			return nil, false
		}
		return new(big.Rat).Quo(num, den), true
	}
	if v, ok := getRat(f.Const); ok {
		out[0] = v
	} else {
		return nil, 0, false
	}
	for t := f.Head; t != nil; t = t.Next {
		if t.Exp < 0 || t.Exp > deg {
			return nil, 0, false
		}
		v, ok := getRat(t.Coeff)
		if !ok {
			return nil, 0, false
		}
		out[t.Exp] = v
	}
	return out, deg, true
}

// Extension returns the underlying nested algebraic extension (the tower). Used by the residue
// certificate to reduce the common field through a compatible prime ideal (Phase E).
func (sf *SplitField) Extension() *NestedAlgebraicExtension { return sf.ext }

// RootsOfPolynomialInField returns every root of f that already lies in sf.
// It factors f over the exact nested presentation of sf and accepts the result
// only when all factors are linear. The roots are returned in sf's canonical
// rational coordinate basis and are verified by exact evaluation.
//
// It factors with Trager's SHIFTED norm whatever the flags of sf's extension say
// (factorOverNestedExtensionOpt with forceShift), because without the shift the contract above
// cannot be met. The norm method recovers factors only when N(f) is squarefree, and for
// f in Q[x] over a tower L of degree > 1 that never holds: N(f) = f^[L:Q]. So an unshifted
// call reports every f that splits over L as unsplit (Ferratica-qb3t: x^2 - x + 1 and
// 2*x^3 + 1 over the tower a^3 = 2/27, b^2 + a*b + a^2 = 0). The shift is applied for this call
// only; sf.ext is not modified, so the builders, which keep the shift opt-in because forcing it
// across a whole build is costly, are unaffected. The shift's norms are billed to sf.ext's work
// budget like any other, and a spent budget declines (ok=false) rather than guessing.
//
// When that factorization is past the builder's norm-degree budget, the roots are first sought in
// a cheap prefix subfield of the tower (rootsInPrefixSubfield); the whole tower is factored only
// when no such prefix splits f.
func (sf *SplitField) RootsOfPolynomialInField(f *PolyOverField, mainVar string) ([][]*big.Rat, bool, error) {
	if sf == nil || sf.ext == nil || f == nil || f.Degree() < 1 || mainVar == "" {
		return nil, false, nil
	}
	// Normalize to monic first. Scaling by a nonzero constant does not change the roots, but a
	// non-monic input produces linear factors a*z+b with a non-unit leading coefficient over the
	// extension, and linearFactorRootMV extracts a root only from a MONIC linear factor — so the
	// whole call would return ok=false with zero roots even though the factorization succeeded.
	//
	// This is not a corner case: any polynomial arriving from FactorUnivariateQ of a computed
	// norm typically has a fractional leading coefficient. The residue polynomial's Q-norm for
	// int(x/((10+x^3+6*sqrt(3))*sqrt(1+x^3))) factors as (1/76527504)*(z^4-(4/27)z^2-1/8748),
	// and searching for its roots in its OWN splitting field failed for exactly this reason
	// (Ferratica-k6eu).
	if lead := f.LeadingCoeff(); lead != nil && !lead.IsZero() && lead.IsConstant() && !lead.IsOne() {
		f = f.Mul(NewPolyOverFieldConst(lead.Inv()))
	}
	if roots, ok, err := sf.rootsInPrefixSubfield(f, mainVar); err != nil || ok {
		return roots, ok, err
	}
	return sf.rootsByTowerFactorization(f, mainVar)
}

// rootsInPrefixSubfield looks for every root of f in a proper prefix K_i = Q(a_1, …, a_i) of the
// tower, and is tried only when factoring over the whole tower is past the builder's norm-degree
// budget (deg f · Dim > splitFieldNormDegreeBudget). Below that, RootsOfPolynomialInField is
// exactly what it was.
//
// WHY IT IS COMPLETE. K_i is a subfield of K (each level is irreducible over its own prefix, the
// same assumption the whole tower rests on). A polynomial of degree d has at most d roots in the
// field K, so when f splits into d linear factors over K_i those d roots are ALL of f's roots in K.
// Their K_i coordinates carry over to K unchanged, because K_i's basis monomials are K's with zero
// exponents on the higher levels; remapTowerCoords re-expresses them, and the caller's exact
// substitution check runs again in K.
//
// WHY IT IS NEEDED. On the 3x3 corpus field Q(β1, ω, β2) of dimension 36, the residue lattice asks
// for μ_3 (the cubic model's places at infinity) and for the roots of the Hermite denominator
// x^2+x+2. Over all three levels each is a forced-shift norm of degree 108 or 72 followed by tower
// gcds, which ran for minutes. Both already split low in the tower: √−7 ∈ Q(β1), so x^2+x+2 splits
// over the first level (norm degree 12), and ω ∈ Q(β1, ω) (norm degree 36).
//
// Only prefixes inside the budget are tried, so a miss costs a few cheap norms and then the full
// factorization runs as before. ok=false means "not found in a cheap prefix", never "no roots".
func (sf *SplitField) rootsInPrefixSubfield(f *PolyOverField, mainVar string) ([][]*big.Rat, bool, error) {
	if len(sf.ext.Levels) < 2 || f.Degree()*sf.Dim <= splitFieldNormDegreeBudget {
		return nil, false, nil
	}
	for i := 1; i < len(sf.ext.Levels); i++ {
		sub := splitFieldShellFromExt(&NestedAlgebraicExtension{
			Levels: append([]*AlgebraicExtensionLevel(nil), sf.ext.Levels[:i]...),
		})
		if f.Degree()*sub.Dim > splitFieldNormDegreeBudget {
			break
		}
		subRoots, ok, err := sub.rootsByTowerFactorization(f, mainVar)
		if err != nil {
			return nil, false, err
		}
		if !ok {
			continue
		}
		roots := make([][]*big.Rat, 0, len(subRoots))
		for _, r := range subRoots {
			coords, cok := remapTowerCoords(r, sub, sf)
			if !cok {
				return nil, false, nil
			}
			value, vok := sf.EvalRationalPolyAtRoot(f, coords)
			if !vok || !sf.IsZeroVec(value) {
				return nil, false, fmt.Errorf("RootsOfPolynomialInField: a root from the prefix subfield failed exact substitution in K")
			}
			roots = append(roots, coords)
		}
		return roots, true, nil
	}
	return nil, false, nil
}

// rootsByTowerFactorization is RootsOfPolynomialInField's factorization over the whole tower of sf,
// for a monic f.
func (sf *SplitField) rootsByTowerFactorization(f *PolyOverField, mainVar string) ([][]*big.Rat, bool, error) {
	baseFactors := []*PolyOverField{f}
	if rationalFactors, err := FactorUnivariateQ(f); err == nil && len(rationalFactors) > 1 {
		baseFactors = rationalFactors
	}
	factors := make([]*PolyOverField, 0, f.Degree())
	for _, baseFactor := range baseFactors {
		extensionFactors, err := factorOverNestedExtensionOpt(baseFactor, sf.ext, mainVar, true)
		if err != nil {
			return nil, false, err
		}
		factors = append(factors, extensionFactors...)
	}
	seen := make(map[string]bool)
	roots := make([][]*big.Rat, 0, f.Degree())
	for _, factor := range factors {
		if factor == nil || factor.Degree() != 1 {
			return nil, false, nil
		}
		coords, ok := sf.linearFactorRootCoords(factor)
		if !ok {
			return nil, false, nil
		}
		value, ok := sf.EvalRationalPolyAtRoot(f, coords)
		if !ok || !sf.IsZeroVec(value) {
			return nil, false, fmt.Errorf("RootsOfPolynomialInField: extracted root failed exact substitution")
		}
		key := coordKey(coords)
		if seen[key] {
			continue
		}
		seen[key] = true
		roots = append(roots, coords)
	}
	if len(roots) != f.Degree() {
		return nil, false, nil
	}
	return roots, true, nil
}

// One returns the coordinate vector of the field element 1.
func (sf *SplitField) One() []*big.Rat {
	v := make([]*big.Rat, sf.Dim)
	for i := range v {
		v[i] = new(big.Rat)
	}
	for m, mono := range sf.Monos {
		allZero := true
		for _, e := range mono {
			if e != 0 {
				allZero = false
				break
			}
		}
		if allZero {
			v[m] = big.NewRat(1, 1)
			break
		}
	}
	return v
}

// Inv returns the multiplicative inverse of a nonzero field element a (coordinate vector), by
// inverting the matrix of multiplication-by-a in the monomial basis and applying it to 1. Returns
// ok=false if a is zero or the field structure is degenerate. Exact rational arithmetic.
func (sf *SplitField) Inv(a []*big.Rat) ([]*big.Rat, bool) {
	if sf.IsZeroVec(a) {
		return nil, false
	}
	D := sf.Dim
	// Column j of M is a·(basis_j); solving M·w = 1 gives w = a^{-1}.
	M := make([][]*big.Rat, D)
	for r := 0; r < D; r++ {
		M[r] = make([]*big.Rat, D)
	}
	for j := 0; j < D; j++ {
		ej := make([]*big.Rat, D)
		for i := range ej {
			ej[i] = new(big.Rat)
		}
		ej[j] = big.NewRat(1, 1)
		col, ok := sf.Mul(a, ej)
		if !ok {
			return nil, false
		}
		for r := 0; r < D; r++ {
			M[r][j] = col[r]
		}
	}
	Minv, ok := ratMatInverse(M)
	if !ok {
		return nil, false
	}
	return ratMatVec(Minv, sf.One()), true
}

// IsZeroVec reports whether a coordinate vector is the zero element of K.
func (sf *SplitField) IsZeroVec(a []*big.Rat) bool {
	for _, v := range a {
		if v.Sign() != 0 {
			return false
		}
	}
	return true
}

func monoKey(exps []int) string {
	s := ""
	for _, e := range exps {
		s += fmt.Sprintf("%d,", e)
	}
	return s
}

func coordKey(c []*big.Rat) string {
	s := ""
	for _, v := range c {
		s += v.RatString() + ";"
	}
	return s
}

// ParseStandalonePolyForTest exposes the internal parser for cross-package tests.
func ParseStandalonePolyForTest(s, v string) (*PolyOverField, error) {
	return parseStandalonePoly(s, v)
}

// Scalar returns the rational constant c as an element of the field, i.e. c·1 as a coordinate
// vector. Exported so that callers outside this package (e.g. a constant-field embedding) can
// build field elements without depending on the internal monomial layout.
func (sf *SplitField) Scalar(c *big.Rat) []*big.Rat {
	return sf.scalarVec(c)
}

// EvalEmbeddedPolyAtRoot evaluates a polynomial whose coefficients are already FIELD ELEMENTS
// (coordinate vectors, indexed by degree: coeffs[d] is the coefficient of z^d) at the field
// element root, by Horner's rule.
//
// This is the generalization of EvalRationalPolyAtRoot needed when the polynomial's
// coefficients live in a nontrivial coefficient field K rather than in Q — Trager Ch. 5 p.275,
// "the coefficients of R will come from some finitely generated extension of Q ... when the
// integrand contains ... algebraic numbers". EvalRationalPolyAtRoot is the special case where
// every coefficient is Scalar(q).
//
// The intended use is deciding, for a root r of the descended norm, whether r is a root of the
// ORIGINAL residue polynomial under a fixed embedding of K — which is what separates our
// residues from the conjugate integrand's. A nil coefficient is treated as zero.
func (sf *SplitField) EvalEmbeddedPolyAtRoot(coeffs [][]*big.Rat, root []*big.Rat) ([]*big.Rat, bool) {
	if len(coeffs) == 0 {
		return sf.Scalar(new(big.Rat)), true
	}
	if root == nil || len(root) != sf.Dim {
		return nil, false
	}
	deg := len(coeffs) - 1
	acc := make([]*big.Rat, sf.Dim)
	for i := range acc {
		acc[i] = new(big.Rat)
	}
	one := big.NewRat(1, 1)
	for d := deg; d >= 0; d-- {
		if d < deg {
			prod, ok := sf.Mul(acc, root)
			if !ok {
				return nil, false
			}
			acc = prod
		}
		c := coeffs[d]
		if c == nil {
			continue
		}
		if len(c) != sf.Dim {
			return nil, false
		}
		sf.addVecInto(acc, c, one)
	}
	return acc, true
}

// linearFactorRootCoords extracts the root of a linear factor a*x + b as an element of the
// field. It first tries the monic path (root = -b), then falls back to computing -b*a^{-1} with
// the field's own exact arithmetic.
//
// The fallback is required, not cosmetic: linear factors recovered as GCDs over the tower carry
// tower-valued leading coefficients and are not monic, so the monic-only extraction rejected
// them and RootsOfPolynomialInField returned no roots at all even though the factorization had
// completely split the polynomial (Ferratica-k6eu).
func (sf *SplitField) linearFactorRootCoords(factor *PolyOverField) ([]*big.Rat, bool) {
	if rootMV, ok := linearFactorRootMV(factor, sf.ext, sf.Vars); ok {
		if coords, cok := polyMVToTowerCoords(rootMV, sf); cok {
			return coords, true
		}
	}
	lead := factor.LeadingCoeff()
	if lead == nil || lead.IsZero() {
		return nil, false
	}
	constPart := factor.Const
	if constPart == nil {
		constPart = NewRationalZero()
	}
	aVec, ok := sf.coeffToCoords(lead)
	if !ok {
		return nil, false
	}
	bVec, ok := sf.coeffToCoords(constPart)
	if !ok {
		return nil, false
	}
	negB := make([]*big.Rat, len(bVec))
	for i := range bVec {
		negB[i] = new(big.Rat).Neg(bVec[i])
	}
	return sf.quotient(negB, aVec)
}

// quotient returns num/den in the field (coordinate vectors), the unique w with den·w = num, or
// ok = false for den = 0 or a degenerate field structure. It is the value Mul(num, Inv(den)) has,
// reached by ONE fraction-free solve of the multiplication matrix of den instead of the inverse of
// that matrix followed by a product (ratSolveFractionFree explains the gain).
//
// Both operands are first divided by their common rational content: the quotient is unchanged by a
// common nonzero rational factor, and the linear factors recovered by a gcd over the tower carry
// coordinates thousands of bits wide, most of it such a factor.
func (sf *SplitField) quotient(num, den []*big.Rat) ([]*big.Rat, bool) {
	D := sf.Dim
	if len(num) != D || len(den) != D || sf.IsZeroVec(den) {
		return nil, false
	}
	var content *big.Rat
	for _, vec := range [][]*big.Rat{num, den} {
		for _, v := range vec {
			if v.Sign() == 0 {
				continue
			}
			if content == nil {
				content = new(big.Rat).Abs(v)
			} else {
				content = ratGCD(content, new(big.Rat).Abs(v))
			}
		}
	}
	scaled := func(vec []*big.Rat) []*big.Rat {
		out := make([]*big.Rat, len(vec))
		for i, v := range vec {
			out[i] = new(big.Rat).Quo(v, content)
		}
		return out
	}
	num, den = scaled(num), scaled(den)
	// Column j of M is den·(basis_j), so M·w is the coordinate vector of den·(Σ w_j basis_j).
	M := make([][]*big.Rat, D)
	for r := range M {
		M[r] = make([]*big.Rat, D)
	}
	for j := 0; j < D; j++ {
		ej := make([]*big.Rat, D)
		for i := range ej {
			ej[i] = new(big.Rat)
		}
		ej[j] = big.NewRat(1, 1)
		col, ok := sf.Mul(den, ej)
		if !ok {
			return nil, false
		}
		for r := 0; r < D; r++ {
			M[r][j] = col[r]
		}
	}
	return ratSolveFractionFree(M, num)
}

// coeffToCoords maps a coefficient (a rational function in the tower variables with a rational
// denominator) to its coordinate vector in the field.
func (sf *SplitField) coeffToCoords(rf *RationalFunc) ([]*big.Rat, bool) {
	if rf == nil || rf.IsZero() {
		return sf.Scalar(new(big.Rat)), true
	}
	num, ok := polyMVToTowerCoords(reduceModTower(rf.Num, sf.ext), sf)
	if !ok {
		return nil, false
	}
	if rf.Den == nil || rf.Den.IsOne() {
		return num, true
	}
	den, ok := polyMVToTowerCoords(reduceModTower(rf.Den, sf.ext), sf)
	if !ok {
		return nil, false
	}
	inv, ok := sf.Inv(den)
	if !ok {
		return nil, false
	}
	return sf.Mul(num, inv)
}

// CoordsToPolyMVExported renders a coordinate vector as a polynomial in the tower variables,
// i.e. the element's power-basis form. Exported so callers outside this package can display a
// field element algebraically instead of as a raw coordinate vector.
func (sf *SplitField) CoordsToPolyMVExported(coords []*big.Rat) *PolyMV {
	return sf.coordsToPolyMV(coords)
}
