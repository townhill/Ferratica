package polynomial

// Exact square-class arithmetic over F = Q(params)(x) (Ferratica-34h2).
//
// Kummer theory, exponent 2 (Lang, Algebra, GTM 211, Ch. VI Section 8; not in the repo's image
// sources): sqrt(M) lies in F(sqrt(P_1),...,sqrt(P_k)) iff M = c^2 * prod P_i^{e_i} for some c in
// F and e in {0,1}^k, and every element of that field whose square lies in F has that shape. So a
// COMPLETE search over e in {0,1}^k, backed by an EXACT test for "is this element of F a square",
// decides square-class membership outright: "no e works" PROVES M is a new, independent
// generator, not merely "none was found". radical_branch_transport.go relies on that completeness
// to tell a genuinely new radical (kept as written) apart from one that must be rewritten in the
// existing basis (Ferratica-d0i8 defect 2: sqrtTransportCandidates only tried 1- and
// 2-radical products, so a 3-radical product like sqrt(x*(x+1)*(x+2)) had no candidate at all).
//
// F = Q(params)(x) is the fraction field of Q[params, x], a UFD (Gauss's lemma) whose units are
// Q*. So F*/F*^2 is an F_2-vector space with basis {-1, primes of Z} (the rational constant) plus
// one coordinate per irreducible of Q[params, x] (an odd or even exponent). The squarefree
// decomposition of a polynomial (squarefreeFactorsMV, parallel_risch_phase4.go:525, which
// differentiates in EVERY variable, parameters included) gives its class up to that rational
// constant. The GF(2) linear algebra below decides only the polynomial coordinates, over a
// coprime base, so no factorization is needed. The constant is then resolved exactly by
// exactSquareRootRF on each candidate the linear algebra leaves.
//
// All of this is a proof only while every gcd underneath is DECIDED (Ferratica-uosaz).
// PolyMVGCD's budgeted PRS can give up and return a mere common divisor (usually 1), and a
// squarefree decomposition built on that reports a perfect square as one factor of multiplicity
// 1. So everything below runs on polyMVGCDDecided / squarefreeFactorsMVDecided /
// exactSquareRootRFDecided and answers ok=false (undecided, the caller declines) instead of a
// verdict whenever one of them gave up: an unfinished computation is never "not a square".

import (
	"math/big"
)

// exactSquareRootRF reports whether r is PROVED to be a perfect square in F = Q(params)(x): it
// returns (root, true) with root*root == r exactly, and (nil, false) otherwise. A false result is
// NOT by itself a proof that r is not a square: the squarefree decomposition the test rests on
// may be undecided (a budgeted gcd gave up, see polyMVGCDDecided). Callers that act on the
// positive only may use this wrapper; a caller that concludes anything from the negative, as the
// square-class solver below does, must use exactSquareRootRFDecided.
func exactSquareRootRF(r *RationalFunc) (*RationalFunc, bool) {
	root, isSquare, _ := exactSquareRootRFDecided(r)
	return root, isSquare
}

// exactSquareRootRFDecided is the EXACT test for whether r is a perfect square in
// F = Q(params)(x), with its verdict made explicit (Ferratica-uosaz):
//
//   - (root, true, true): root*root == r exactly. A positive is always decided, because the
//     root is squared back against r before it is returned.
//   - (nil, false, true): r is PROVED not to be a square. That holds only when the squarefree
//     decomposition of S below is decided (squarefreeFactorsMVDecided) and either has a
//     non-constant factor of odd multiplicity, or leaves a rational constant that is not a
//     positive rational square.
//   - (nil, false, false): UNDECIDED. The decomposition could not be computed or rests on a gcd
//     that gave up, or one of the exact divisions or the squaring-back check failed. The caller
//     must decline; it must never read this as "not a square".
//
// r = Num/Den, so writing S := Num*Den gives r = S/Den^2 -- a denominator that is ALREADY a
// perfect square, reducing the problem to "is S a square up to the rational content that
// squarefreeFactorsMV drops". S is squarefree-factored; every ODD-multiplicity factor must be
// constant (an even-multiplicity factor is automatically fine, half of it goes into the root). T
// collects the "already-paired" part of S (each factor to the floor of half its multiplicity); the
// residual c = S/T^2 is then a pure rational number (the paired-off odd-multiplicity factors AND
// the content squarefreeFactorsMV stripped) that must itself be a positive rational perfect square
// (checked exactly via big.Int.Sqrt on numerator and denominator of the reduced fraction: a
// rational is a square of a rational iff both are integer squares, since big.Rat is always in
// lowest terms). The candidate is squared back against r before being trusted, per CLAUDE.md
// Section 4: this function must never assert a wrong square root, only decline.
func exactSquareRootRFDecided(r *RationalFunc) (root *RationalFunc, isSquare bool, decided bool) {
	if r == nil || r.IsZero() {
		return NewRationalZero(), true, true
	}
	S := r.Num.Mul(r.Den)

	// sqfDecided: the multiplicities read off below are those of the true squarefree
	// decomposition of S. A constant S has nothing to decompose.
	sqfDecided := true
	var T *PolyMV
	if S.IsConstant() {
		T = polyOne
	} else {
		factors, factorsDecided, ok := squarefreeFactorsMVDecided(S)
		if !ok {
			return nil, false, false
		}
		sqfDecided = factorsDecided
		T = polyOne
		for j, f := range factors {
			if f == nil {
				continue
			}
			mult := j + 1
			if mult%2 == 1 && !f.IsConstant() {
				// An odd-multiplicity NON-constant factor has no square root in F: it
				// contributes an irreducible-content factor to any candidate root's square
				// that r does not have. That is a proof only for the true decomposition: when
				// a gcd gave up, a perfect square can sit here whole with "multiplicity 1".
				return nil, false, sqfDecided
			}
			for k := 0; k < mult/2; k++ {
				T = T.Mul(f)
			}
		}
	}

	TT := T.Mul(T)
	c, err := PolyMVExactDiv(S, TT)
	if err != nil || c == nil || !c.IsConstant() || c.IsZero() {
		return nil, false, false
	}
	cVal := c.Const
	if cVal == nil {
		// The canonical "1" constant (c.IsOne()) carries Const == big.NewRat(1,1) via
		// newPolyOneDetached, so a nil Const here would only occur for the zero singleton,
		// already excluded by c.IsZero() above; guard anyway rather than dereference nil.
		return nil, false, false
	}
	// S = c*T^2 with c in Q*, so S is a square in F iff c is a square in Q (Q is algebraically
	// closed in F), i.e. iff c is a positive rational square. Like the odd-multiplicity verdict
	// above, the negative is reported as decided only for a decided decomposition.
	if cVal.Sign() <= 0 {
		return nil, false, sqfDecided
	}
	numSqrt := intSqrtIfPerfectSquare(cVal.Num())
	denSqrt := intSqrtIfPerfectSquare(cVal.Denom())
	if numSqrt == nil || denSqrt == nil {
		return nil, false, sqfDecided
	}
	sqrtC := new(big.Rat).SetFrac(numSqrt, denSqrt)

	root = NewRationalFunc(NewPolyConst(sqrtC), polyOne).Mul(NewRationalFunc(T, polyOne)).Div(NewRationalFunc(r.Den, polyOne))
	root = root.Simplify()

	// Mandatory soundness gate (CLAUDE.md Section 4): certify by squaring back rather than
	// trust the bookkeeping above, which trusts squarefreeFactorsMV's content/factor split
	// (a split that has drifted before -- see the y1od/8ic4 comment in builder.go).
	check := root.Mul(root).Sub(r)
	if check == nil || !check.Simplify().IsZero() {
		return nil, false, false
	}
	return root, true, true
}

// squareClassOddPart returns the product of the non-constant squarefree factors of r's Num*Den
// that occur with ODD multiplicity (polyOne if there are none). This is r's square-class
// representative: r and r' have the same class in F*/F*^2 modulo their rational constant iff
// their odd parts are equal (associate up to a unit), and exactSquareRootRF resolves the constant
// exactly. squarefreeFactorsMV already reports S constant (nil, true) when S has none of its own
// variables left, so no separate case is needed here.
//
// ok=false when the squarefree decomposition could not be computed OR is undecided
// (squarefreeFactorsMVDecided): an odd part read off a candidate decomposition would put wrong
// parities into the GF(2) system, so the caller must decline.
func squareClassOddPart(r *RationalFunc) (*PolyMV, bool) {
	if r == nil || r.IsZero() {
		return polyOne, true
	}
	S := r.Num.Mul(r.Den)
	if S.IsConstant() {
		return polyOne, true
	}
	factors, decided, ok := squarefreeFactorsMVDecided(S)
	if !ok || !decided {
		return nil, false
	}
	product := polyOne
	for j, f := range factors {
		if f == nil {
			continue
		}
		mult := j + 1
		if mult%2 == 1 && !f.IsConstant() {
			product = product.Mul(f)
		}
	}
	return product, true
}

// addToSquareClassBase inserts squarefree q into a list of pairwise-coprime squarefree base
// elements, refining the base so every element stays coprime to every other. For each existing
// base element b, g := gcd(q,b) may expose a shared factor; when it is non-constant, b splits into
// g and b/g (constants dropped -- irrelevant here, exactSquareRootRF resolves them exactly) and q
// is reduced by g so later base elements see only what q has left. Whatever of q survives the
// whole pass is a new, independent base element. Squarefree, pairwise-coprime inputs keep the
// invariant: every piece produced (g, b/g, or the q leftover) divides a squarefree polynomial and
// so is itself squarefree, and pieces of coprime elements stay coprime.
//
// ok=false on any failed or UNDECIDED GCD (polyMVGCDDecided: a gcd that gave up reports a common
// divisor, usually 1, which would leave two base elements sharing a factor) or failed exact
// division. The caller MUST then decline: a base that lost a factor would give wrong parities,
// and express() would turn that into a false "independent" verdict, which is exactly the
// completeness claim this file exists to make.
func addToSquareClassBase(base []*PolyMV, q *PolyMV) ([]*PolyMV, bool) {
	if q == nil {
		return nil, false
	}
	if q.IsZero() || q.IsConstant() {
		return base, true
	}
	next := make([]*PolyMV, 0, len(base)+1)
	for _, b := range base {
		if b == nil {
			return nil, false
		}
		if b.IsConstant() {
			continue
		}
		g, decided := polyMVGCDDecided(q, b)
		if !decided || g == nil || g.IsZero() {
			return nil, false
		}
		if g.IsConstant() {
			next = append(next, b)
			continue
		}
		bOverG, err := PolyMVExactDiv(b, g)
		if err != nil || bOverG == nil || bOverG.IsZero() {
			return nil, false
		}
		if !bOverG.IsConstant() {
			next = append(next, bOverG)
		}
		next = append(next, g)
		qNext, err := PolyMVExactDiv(q, g)
		if err != nil || qNext == nil || qNext.IsZero() {
			return nil, false
		}
		q = qNext
	}
	if !q.IsConstant() {
		next = append(next, q)
	}
	return next, true
}

// squareClassParity returns the parity vector of odd (assumed squarefree) against base: bit k is
// 1 iff odd and base[k] share a non-constant factor, i.e. base[k] divides odd (base is coprime and
// squarefree, so "shares a factor" and "divides" coincide here). ok=false on a failed or
// undecided GCD (polyMVGCDDecided): a gcd that gave up would read as "no shared factor".
func squareClassParity(odd *PolyMV, base []*PolyMV) ([]bool, bool) {
	v := make([]bool, len(base))
	if odd == nil {
		return nil, false
	}
	if odd.IsConstant() {
		return v, true
	}
	for k, b := range base {
		if b == nil || b.IsConstant() {
			continue
		}
		g, decided := polyMVGCDDecided(odd, b)
		if !decided || g == nil || g.IsZero() {
			return nil, false
		}
		v[k] = !g.IsConstant()
	}
	return v, true
}

// squareClassBaseAndColumns builds the coprime base of the given odd parts and the parity
// column of each; ok=false propagates any failed or undecided GCD and any division failure.
func squareClassBaseAndColumns(oddParts []*PolyMV) (base []*PolyMV, cols [][]bool, ok bool) {
	for _, op := range oddParts {
		if base, ok = addToSquareClassBase(base, op); !ok {
			return nil, nil, false
		}
	}
	cols = make([][]bool, len(oddParts))
	for i, op := range oddParts {
		if cols[i], ok = squareClassParity(op, base); !ok {
			return nil, nil, false
		}
	}
	return base, cols, true
}

// squareClassSolver decides Kummer square-class membership for a fixed list of generators
// (radicands, as RationalFunc over F). independent() asks whether the generators are themselves
// multiplicatively independent modulo squares; express() asks whether a further M lies in the
// square class generated by them, and if so exhibits the witness.
type squareClassSolver struct {
	gens []*RationalFunc
}

// squareClassGuardrailMaxKernelDim caps the GF(2) kernel dimension this solver will fully
// enumerate. CLAUDE.md Section 7 guardrail: the complete algorithm enumerates the WHOLE coset
// particular+span(kernel), which is 2^dim candidates; a kernel this large occurs only for
// generators with many constant-ratio relations (x, 2x, 3x, 4x, ... all collapsing to the same
// base slot), never from genuine algebraic structure, so capping it can only cause a decline
// (independent()/express() return ok=false), never a wrong answer.
const squareClassGuardrailMaxKernelDim = 12

// squareClassOddParts computes the odd part of every generator, failing (ok=false) if any of
// them cannot be computed.
func (s *squareClassSolver) squareClassOddParts() ([]*PolyMV, bool) {
	out := make([]*PolyMV, len(s.gens))
	for i, g := range s.gens {
		op, ok := squareClassOddPart(g)
		if !ok {
			return nil, false
		}
		out[i] = op
	}
	return out, true
}

// independent reports whether the generators are Kummer-independent: no nonempty subset's
// product is a square in F. (false, true) is a PROOF of dependence: some subset product has an
// exact square root. (true, true) is a PROOF of independence: every subset product the GF(2)
// kernel leaves was decided "not a square" (exactSquareRootRFDecided). ok=false means undecided
// -- a squarefree decomposition or gcd that gave up anywhere (odd parts, base, parities, or one
// of the subset tests), or the kernel-size guardrail; the caller must then decline rather than
// assume either answer.
func (s *squareClassSolver) independent() (indep bool, ok bool) {
	n := len(s.gens)
	if n == 0 {
		return true, true
	}
	oddParts, ok := s.squareClassOddParts()
	if !ok {
		return false, false
	}
	base, cols, ok := squareClassBaseAndColumns(oddParts)
	if !ok {
		return false, false
	}
	kernel := gf2Kernel(cols, n, len(base))
	if len(kernel) > squareClassGuardrailMaxKernelDim {
		return false, false
	}
	dim := len(kernel)
	undecided := false
	for mask := 1; mask < (1 << dim); mask++ {
		e := make([]bool, n)
		for b := 0; b < dim; b++ {
			if mask&(1<<b) != 0 {
				gf2XorInto(e, kernel[b])
			}
		}
		P := NewRationalOne()
		any := false
		for i, bit := range e {
			if bit {
				P = P.Mul(s.gens[i])
				any = true
			}
		}
		if !any {
			continue
		}
		_, sq, decided := exactSquareRootRFDecided(P)
		if sq {
			return false, true // a nonempty subset's product is an exact square: dependent
		}
		if !decided {
			undecided = true
		}
	}
	if undecided {
		// No subset product was proved a square, but at least one was not proved a non-square
		// either: neither verdict is available.
		return false, false
	}
	return true, true
}

// express looks for e in {0,1}^n and c in F with M = c^2 * prod gens[i]^{e_i}. found=false
// (ok=true) means the search is complete and M is independent of the generators -- a NEW basis
// element, not a failure: every candidate was decided "not a square" (exactSquareRootRFDecided),
// or the parities already exclude all of them. ok=false means undecided -- an odd part, base or
// parity resting on a squarefree decomposition or gcd that gave up, a candidate whose square test
// was undecided when no candidate worked, or the kernel-size guardrail: the caller must then
// decline, not treat M as independent.
func (s *squareClassSolver) express(M *RationalFunc) (e []bool, c *RationalFunc, found bool, ok bool) {
	n := len(s.gens)
	oddParts, ok := s.squareClassOddParts()
	if !ok {
		return nil, nil, false, false
	}
	mOdd, ok := squareClassOddPart(M)
	if !ok {
		return nil, nil, false, false
	}
	// M's odd part goes into the base too, so its parity is expressed over the same blocks.
	base, cols, ok := squareClassBaseAndColumns(append(append([]*PolyMV{}, oddParts...), mOdd))
	if !ok {
		return nil, nil, false, false
	}
	target := cols[n]
	cols = cols[:n]

	e0, consistent := gf2ParticularSolution(cols, target, n, len(base))
	if !consistent {
		return nil, nil, false, true // no e can possibly work: M is a new, independent generator
	}
	kernel := gf2Kernel(cols, n, len(base))
	if len(kernel) > squareClassGuardrailMaxKernelDim {
		return nil, nil, false, false
	}
	dim := len(kernel)
	undecided := false
	for mask := 0; mask < (1 << dim); mask++ {
		cand := make([]bool, n)
		copy(cand, e0)
		for b := 0; b < dim; b++ {
			if mask&(1<<b) != 0 {
				gf2XorInto(cand, kernel[b])
			}
		}
		P := NewRationalOne()
		any := false
		for i, bit := range cand {
			if bit {
				P = P.Mul(s.gens[i])
				any = true
			}
		}
		cPrime, sq, decided := exactSquareRootRFDecided(M.Mul(P))
		if !sq {
			if !decided {
				undecided = true
			}
			continue
		}
		result := cPrime
		if any {
			result = cPrime.Div(P)
		}
		return cand, result.Simplify(), true, true
	}
	if undecided {
		// No candidate worked, but at least one was not proved a non-square: M may still lie in
		// the square class, so this is a decline, not "independent".
		return nil, nil, false, false
	}
	// Every e whose parity satisfies the necessary condition (the coset just enumerated) has
	// been checked exactly and PROVED not to work: by Kummer completeness M cannot be expressed,
	// full stop.
	return nil, nil, false, true
}

// --- GF(2) linear algebra -------------------------------------------------------------------
//
// Plain Gaussian elimination on []bool rows. n = number of generators (unknowns / columns of the
// original system), k = number of base elements (equations / rows of the original system).

func gf2XorInto(dst, src []bool) {
	for i := range dst {
		dst[i] = dst[i] != src[i]
	}
}

// gf2Kernel returns a basis of {e in {0,1}^n : sum_i e_i*cols[i] = 0} by row-reducing the
// augmented [cols | I_n] system (rows = generators, so each row is cols[i] followed by the i-th
// standard basis vector): once a row's data part (length k) reduces to all zero, its identity
// tail names a combination of generators whose columns cancel exactly.
func gf2Kernel(cols [][]bool, n, k int) [][]bool {
	rows := make([][]bool, n)
	for i := 0; i < n; i++ {
		row := make([]bool, k+n)
		copy(row, cols[i])
		row[k+i] = true
		rows[i] = row
	}
	pivotRow := 0
	for col := 0; col < k && pivotRow < n; col++ {
		sel := -1
		for r := pivotRow; r < n; r++ {
			if rows[r][col] {
				sel = r
				break
			}
		}
		if sel == -1 {
			continue
		}
		rows[pivotRow], rows[sel] = rows[sel], rows[pivotRow]
		for r := 0; r < n; r++ {
			if r != pivotRow && rows[r][col] {
				gf2XorInto(rows[r], rows[pivotRow])
			}
		}
		pivotRow++
	}
	var kernel [][]bool
	for r := pivotRow; r < n; r++ {
		allZero := true
		for c := 0; c < k; c++ {
			if rows[r][c] {
				allZero = false
				break
			}
		}
		if allZero {
			e := make([]bool, n)
			copy(e, rows[r][k:])
			kernel = append(kernel, e)
		}
	}
	return kernel
}

// gf2ParticularSolution solves sum_i e_i*cols[i] = target for one e (free variables set to 0),
// reporting consistent=false when target is not in the column span. Row-reduces the k x n system
// (rows = base elements/equations, columns = generators/unknowns, augmented with target as the
// right-hand side).
func gf2ParticularSolution(cols [][]bool, target []bool, n, k int) (e []bool, consistent bool) {
	rows := make([][]bool, k)
	for r := 0; r < k; r++ {
		row := make([]bool, n+1)
		for i := 0; i < n; i++ {
			row[i] = cols[i][r]
		}
		row[n] = target[r]
		rows[r] = row
	}
	pivotCols := make([]int, 0, n)
	pivotRow := 0
	for col := 0; col < n && pivotRow < k; col++ {
		sel := -1
		for r := pivotRow; r < k; r++ {
			if rows[r][col] {
				sel = r
				break
			}
		}
		if sel == -1 {
			continue
		}
		rows[pivotRow], rows[sel] = rows[sel], rows[pivotRow]
		for r := 0; r < k; r++ {
			if r != pivotRow && rows[r][col] {
				gf2XorInto(rows[r], rows[pivotRow])
			}
		}
		pivotCols = append(pivotCols, col)
		pivotRow++
	}
	for r := pivotRow; r < k; r++ {
		allZero := true
		for c := 0; c < n; c++ {
			if rows[r][c] {
				allZero = false
				break
			}
		}
		if allZero && rows[r][n] {
			return nil, false
		}
	}
	e = make([]bool, n)
	for idx, col := range pivotCols {
		e[col] = rows[idx][n]
	}
	return e, true
}
