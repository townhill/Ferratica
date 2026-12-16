package polynomial

// Ferratica-uosaz: an UNDECIDED gcd must never become a square-class verdict.
//
// PolyMVGCD runs a budgeted PRS and, when that gives up, Brown's modular gcd; when Brown declines
// too it returns a mere common divisor (normally 1), which its callers could not tell from a
// computed gcd = 1. The squarefree decomposition then reported a perfect square as ONE factor of
// multiplicity 1, exactSquareRootRF answered "not a square", and squareClassSolver.independent()
// turned that into a PROOF of Kummer independence. polyMVGCDDecided / squarefreeFactorsMVDecided /
// exactSquareRootRFDecided carry the missing bit, and the solver declines (ok=false) on it.

import (
	"math/big"
	"testing"
)

func reviewUosazInt(n int64) *PolyMV {
	return NewPolyConst(big.NewRat(n, 1))
}

func reviewUosazPow(p *PolyMV, n int) *PolyMV {
	out := reviewUosazInt(1)
	for i := 0; i < n; i++ {
		out = out.Mul(p)
	}
	return out
}

// reviewUosazSparse builds ca*a^15 + cb*b^15 + cc*c^15 + cx*x^15 + c0.
func reviewUosazSparse(ca, cb, cc, cx, c0 int64) *PolyMV {
	out := reviewUosazInt(c0)
	for _, term := range []struct {
		name  string
		coeff int64
	}{{"a", ca}, {"b", cb}, {"c", cc}, {"x", cx}} {
		out = out.Add(reviewUosazInt(term.coeff).Mul(reviewUosazPow(NewPolyVar(term.name), 15)))
	}
	return out
}

// reviewUosazSparseSquare returns the sparse perfect square P = (g*p*q)^2 and its root g*p*q.
// P has 4 variables of degree 90, far past the PRS term bound and Brown's default budget.
func reviewUosazSparseSquare() (square, root *PolyMV) {
	g := reviewUosazSparse(1, 1, 1, 1, 1)
	p := reviewUosazSparse(1, 2, 3, 4, 5)
	q := reviewUosazSparse(1, -1, 1, -1, 7)
	root = g.Mul(p).Mul(q)
	return root.Mul(root), root
}

func reviewUosazRF(p *PolyMV) *RationalFunc {
	return NewRationalFunc(p, polyOne)
}

// reviewUosazLinear returns x + n.
func reviewUosazLinear(n int64) *PolyMV {
	return NewPolyVar("x").Add(reviewUosazInt(n))
}

func reviewUosazSameRF(a, b *RationalFunc) bool {
	return a != nil && b != nil && a.Sub(b).Simplify().IsZero()
}

func TestReviewUosazPolyMVGCDDecided(t *testing.T) {
	t.Run("sparse-square-is-undecided", func(t *testing.T) {
		P, root := reviewUosazSparseSquare()
		dP := partialDerivative(P, "a")
		// Ground truth: root = g*p*q divides both operands, so the gcd is NOT a unit.
		if _, err := PolyMVExactDiv(P, root); err != nil {
			t.Fatalf("root does not divide P: %v", err)
		}
		if _, err := PolyMVExactDiv(dP, root); err != nil {
			t.Fatalf("root does not divide dP/da: %v", err)
		}
		g, decided := polyMVGCDDecided(P, dP)
		if decided {
			t.Fatalf("polyMVGCDDecided(P, dP/da): decided=true with g of %d term(s); this test needs an input "+
				"on which both the PRS and Brown's fallback give up -- if the gcd got stronger, pick a larger one",
				countPolyMVTerms(g))
		}
		if legacy := PolyMVGCD(P, dP); !legacy.Sub(g).IsZero() {
			t.Fatalf("PolyMVGCD = %s differs from polyMVGCDDecided's g = %s", legacy, g)
		}
		// Whatever g is, it must be a common divisor: undecided means "not known greatest".
		if _, err := PolyMVExactDiv(P, g); err != nil {
			t.Fatalf("undecided g does not divide P: %v", err)
		}
		if _, err := PolyMVExactDiv(dP, g); err != nil {
			t.Fatalf("undecided g does not divide dP/da: %v", err)
		}
	})

	t.Run("unit-operand-is-decided", func(t *testing.T) {
		// gcd(P, 1) trips the term-size bailout before the unit base case, and Brown declines a
		// constant operand; the gcd is a unit all the same.
		P, _ := reviewUosazSparseSquare()
		for _, unit := range []*PolyMV{polyOne, reviewUosazInt(6)} {
			g, decided := polyMVGCDDecided(P, unit)
			if !decided || g == nil || !g.IsConstant() || g.IsZero() {
				t.Fatalf("polyMVGCDDecided(P, %s) = (%v, decided=%v), want a nonzero constant, decided", unit, g, decided)
			}
			g, decided = polyMVGCDDecided(unit, P)
			if !decided || g == nil || !g.IsConstant() || g.IsZero() {
				t.Fatalf("polyMVGCDDecided(%s, P) = (%v, decided=%v), want a nonzero constant, decided", unit, g, decided)
			}
		}
	})

	t.Run("small-pairs-are-decided", func(t *testing.T) {
		a, b, x := NewPolyVar("a"), NewPolyVar("b"), NewPolyVar("x")
		axb := a.Mul(x).Add(b)
		for _, tc := range []struct {
			name    string
			p, q    *PolyMV
			coprime bool
			divisor *PolyMV // a known common divisor of maximal degree, nil when coprime
		}{
			{"coprime-linear", reviewUosazLinear(1), reviewUosazLinear(2), true, nil},
			{"coprime-parametric", axb, a.Mul(x).Sub(b), true, nil},
			{"shared-linear", reviewUosazLinear(1).Mul(reviewUosazLinear(2)), reviewUosazLinear(1).Mul(reviewUosazLinear(3)), false, reviewUosazLinear(1)},
			{"shared-parametric", axb.Mul(reviewUosazLinear(1)), axb.Mul(reviewUosazLinear(-1)), false, axb},
			{"shared-square", reviewUosazPow(axb, 2).Mul(reviewUosazLinear(1)), reviewUosazPow(axb, 3), false, reviewUosazPow(axb, 2)},
		} {
			g, decided := polyMVGCDDecided(tc.p, tc.q)
			if !decided {
				t.Fatalf("%s: decided=false on a small pair", tc.name)
			}
			if legacy := PolyMVGCD(tc.p, tc.q); !legacy.Sub(g).IsZero() {
				t.Fatalf("%s: PolyMVGCD = %s differs from polyMVGCDDecided's g = %s", tc.name, legacy, g)
			}
			if tc.coprime {
				if !g.IsConstant() || g.IsZero() {
					t.Fatalf("%s: g = %s, want a unit", tc.name, g)
				}
				continue
			}
			// g and the known divisor divide each other: associates.
			if _, err := PolyMVExactDiv(g, tc.divisor); err != nil {
				t.Fatalf("%s: g = %s is not a multiple of %s: %v", tc.name, g, tc.divisor, err)
			}
			if _, err := PolyMVExactDiv(tc.divisor, g); err != nil {
				t.Fatalf("%s: g = %s does not divide %s: %v", tc.name, g, tc.divisor, err)
			}
		}
	})
}

func TestReviewUosazSquarefreeFactorsDecided(t *testing.T) {
	t.Run("sparse-square-is-undecided", func(t *testing.T) {
		P, _ := reviewUosazSparseSquare()
		factors, decided, ok := squarefreeFactorsMVDecided(P)
		if ok && decided {
			t.Fatalf("squarefreeFactorsMVDecided(P): decided=true with %d slot(s); the gcd underneath is undecided", len(factors))
		}
		// The wrapper keeps the old two-value contract and the same factors.
		legacy, legacyOK := squarefreeFactorsMV(P)
		if legacyOK != ok || len(legacy) != len(factors) {
			t.Fatalf("squarefreeFactorsMV = (%d slots, %v), squarefreeFactorsMVDecided = (%d slots, %v)",
				len(legacy), legacyOK, len(factors), ok)
		}
		for i := range factors {
			if !legacy[i].Sub(factors[i]).IsZero() {
				t.Fatalf("slot %d differs between squarefreeFactorsMV and squarefreeFactorsMVDecided", i)
			}
		}
		// The square-class odd part must not be read off a candidate decomposition.
		if odd, oddOK := squareClassOddPart(reviewUosazRF(P)); oddOK {
			t.Fatalf("squareClassOddPart(P) = (%d terms, ok=true), want ok=false on an undecided decomposition", countPolyMVTerms(odd))
		}
	})

	t.Run("small-decomposition-is-decided", func(t *testing.T) {
		// (x+1) * (x+2)^2 * (a*x+b)^3
		a, b, x := NewPolyVar("a"), NewPolyVar("b"), NewPolyVar("x")
		axb := a.Mul(x).Add(b)
		p := reviewUosazLinear(1).Mul(reviewUosazPow(reviewUosazLinear(2), 2)).Mul(reviewUosazPow(axb, 3))
		factors, decided, ok := squarefreeFactorsMVDecided(p)
		if !ok || !decided {
			t.Fatalf("squarefreeFactorsMVDecided: ok=%v decided=%v, want both true", ok, decided)
		}
		if len(factors) != 3 {
			t.Fatalf("got %d multiplicity slots, want 3", len(factors))
		}
		for i, want := range []*PolyMV{reviewUosazLinear(1), reviewUosazLinear(2), axb} {
			if _, err := PolyMVExactDiv(factors[i], want); err != nil {
				t.Fatalf("slot %d = %s is not a multiple of %s: %v", i+1, factors[i], want, err)
			}
			if _, err := PolyMVExactDiv(want, factors[i]); err != nil {
				t.Fatalf("slot %d = %s does not divide %s: %v", i+1, factors[i], want, err)
			}
		}
		if factors, decided, ok := squarefreeFactorsMVDecided(reviewUosazInt(7)); factors != nil || !decided || !ok {
			t.Fatalf("constant: got (%v, decided=%v, ok=%v), want (nil, true, true)", factors, decided, ok)
		}
	})

	t.Run("base-and-parity-decline-on-an-undecided-gcd", func(t *testing.T) {
		P, _ := reviewUosazSparseSquare()
		dP := partialDerivative(P, "a")
		if base, ok := addToSquareClassBase([]*PolyMV{dP}, P); ok {
			t.Fatalf("addToSquareClassBase: ok=true (%d elements) although gcd(P, dP/da) is undecided", len(base))
		}
		if v, ok := squareClassParity(P, []*PolyMV{dP}); ok {
			t.Fatalf("squareClassParity: ok=true (%v) although gcd(P, dP/da) is undecided", v)
		}
	})
}

func TestReviewUosazExactSquareRootDecided(t *testing.T) {
	t.Run("sparse-square-is-undecided-not-a-non-square", func(t *testing.T) {
		P, _ := reviewUosazSparseSquare()
		root, isSquare, decided := exactSquareRootRFDecided(reviewUosazRF(P))
		if isSquare {
			// A proved positive would be a correct answer, but then this input no longer
			// exercises the undecided path.
			if !reviewUosazSameRF(root.Mul(root), reviewUosazRF(P)) {
				t.Fatalf("isSquare=true with a root that does not square back")
			}
			t.Fatalf("exactSquareRootRFDecided(P) now proves the square; this test needs an undecided input")
		}
		if decided {
			t.Fatalf("exactSquareRootRFDecided(P) = (isSquare=false, decided=true): a perfect square was PROVED a non-square")
		}
		if root != nil {
			t.Fatalf("exactSquareRootRFDecided(P): root = %s on a negative result, want nil", root)
		}
		// The legacy wrapper is unchanged: false, to be read as "not proved", never as a proof.
		if _, ok := exactSquareRootRF(reviewUosazRF(P)); ok {
			t.Fatalf("exactSquareRootRF(P) = true, want the unchanged (undecided) false")
		}
	})

	t.Run("decided-positives", func(t *testing.T) {
		x := NewPolyVar("x")
		a := NewPolyVar("a")
		xPlus1 := reviewUosazLinear(1)
		for _, tc := range []struct {
			name string
			r    *RationalFunc
			root *RationalFunc // expected up to sign
		}{
			{"x^2+2x+1", reviewUosazRF(x.Mul(x).Add(reviewUosazInt(2).Mul(x)).Add(reviewUosazInt(1))), reviewUosazRF(xPlus1)},
			{"9/4", NewRationalFunc(reviewUosazInt(9), reviewUosazInt(4)), NewRationalConst(big.NewRat(3, 2))},
			{"4a^2x^2/(x+1)^2", NewRationalFunc(reviewUosazInt(4).Mul(a).Mul(a).Mul(x).Mul(x), xPlus1.Mul(xPlus1)), NewRationalFunc(reviewUosazInt(2).Mul(a).Mul(x), xPlus1)},
			{"zero", NewRationalZero(), NewRationalZero()},
		} {
			root, isSquare, decided := exactSquareRootRFDecided(tc.r)
			if !isSquare || !decided || root == nil {
				t.Fatalf("%s: got (isSquare=%v, decided=%v), want a decided square", tc.name, isSquare, decided)
			}
			if !reviewUosazSameRF(root.Mul(root), tc.r) {
				t.Fatalf("%s: root = %s does not square back", tc.name, root)
			}
			if !reviewUosazSameRF(root, tc.root) && !reviewUosazSameRF(root.Neg(), tc.root) {
				t.Fatalf("%s: root = %s, want +-%s", tc.name, root, tc.root)
			}
		}
	})

	t.Run("decided-negatives", func(t *testing.T) {
		x := NewPolyVar("x")
		a := NewPolyVar("a")
		xPlus1 := reviewUosazLinear(1)
		for _, tc := range []struct {
			name string
			r    *RationalFunc
		}{
			{"x^2+1", reviewUosazRF(x.Mul(x).Add(reviewUosazInt(1)))},               // odd-multiplicity factor
			{"x", reviewUosazRF(x)},                                                 // odd-multiplicity factor
			{"(x+1)^3", reviewUosazRF(reviewUosazPow(xPlus1, 3))},                   // odd-multiplicity factor
			{"a*x^2", reviewUosazRF(a.Mul(x).Mul(x))},                               // odd-multiplicity parameter
			{"2", reviewUosazRF(reviewUosazInt(2))},                                 // constant, not a square
			{"-4", reviewUosazRF(reviewUosazInt(-4))},                               // constant, negative
			{"2*(x+1)^2", reviewUosazRF(reviewUosazInt(2).Mul(xPlus1).Mul(xPlus1))}, // leftover constant 2
			{"-(x+1)^2", reviewUosazRF(reviewUosazInt(-1).Mul(xPlus1).Mul(xPlus1))}, // leftover constant -1
			{"(x+1)^2/3", NewRationalFunc(xPlus1.Mul(xPlus1), reviewUosazInt(3))},   // leftover constant 1/3
		} {
			root, isSquare, decided := exactSquareRootRFDecided(tc.r)
			if isSquare || root != nil {
				t.Fatalf("%s: got isSquare=%v root=%v, want a non-square", tc.name, isSquare, root)
			}
			if !decided {
				t.Fatalf("%s: decided=false, want a PROVED non-square", tc.name)
			}
			if _, ok := exactSquareRootRF(tc.r); ok {
				t.Fatalf("%s: exactSquareRootRF = true", tc.name)
			}
		}
	})
}

func TestReviewUosazSquareClassSolverDeclinesWhenUndecided(t *testing.T) {
	a, b, c, d, e, x := NewPolyVar("a"), NewPolyVar("b"), NewPolyVar("c"), NewPolyVar("d"), NewPolyVar("e"), NewPolyVar("x")
	u := a.Add(b.Mul(x)).Add(c.Mul(x).Mul(x))
	v := d.Add(e.Mul(x)).Add(a.Mul(x).Mul(x))
	gensWithExponent := func(n int) []*RationalFunc {
		U, V := reviewUosazPow(u, n), reviewUosazPow(v, n)
		return []*RationalFunc{reviewUosazRF(U), reviewUosazRF(V), reviewUosazRF(U.Mul(V))}
	}

	t.Run("cubed-generators-are-not-proved-independent", func(t *testing.T) {
		// U * V * (U*V) = (u*v)^6 is a perfect square, so {U, V, U*V} is Kummer-DEPENDENT. The
		// square test of that degree-12 product rests on a gcd that gives up; the only sound
		// answers are the proof of dependence (false, true) or a decline (_, false).
		gens := gensWithExponent(3)
		indep, ok := (&squareClassSolver{gens: gens}).independent()
		t.Logf("independent() = (indep=%v, ok=%v)", indep, ok)
		if indep && ok {
			t.Fatalf("independent() = (true, true) for {U, V, U*V} with U = u^3, V = v^3: a false PROOF of independence")
		}
		if !ok && indep {
			t.Fatalf("independent() = (true, false): a decline must not carry indep=true")
		}
		// The subset product itself: a perfect square must never be a PROVED non-square.
		product := gens[0].Mul(gens[1]).Mul(gens[2])
		root, isSquare, decided := exactSquareRootRFDecided(product)
		t.Logf("exactSquareRootRFDecided((u*v)^6) = (isSquare=%v, decided=%v)", isSquare, decided)
		if !isSquare && decided {
			t.Fatalf("exactSquareRootRFDecided((u*v)^6) = (false, decided=true): a perfect square PROVED a non-square")
		}
		if isSquare && !reviewUosazSameRF(root.Mul(root), product) {
			t.Fatalf("exactSquareRootRFDecided((u*v)^6): the root does not square back")
		}
	})

	t.Run("first-power-generators-are-proved-dependent", func(t *testing.T) {
		indep, ok := (&squareClassSolver{gens: gensWithExponent(1)}).independent()
		if !ok || indep {
			t.Fatalf("independent() = (%v, %v) for {u, v, u*v}, want (false, true)", indep, ok)
		}
	})

	t.Run("express-does-not-prove-a-new-generator-when-undecided", func(t *testing.T) {
		// M = (u*v)^3 lies in the square class of {U, V} = {u^3, v^3}: M*U*V = (u*v)^6. The only
		// sound answers are found (with a verified witness) or a decline.
		gens := gensWithExponent(3)
		M := gens[2]
		eVec, cRF, found, ok := (&squareClassSolver{gens: gens[:2]}).express(M)
		t.Logf("express() = (found=%v, ok=%v)", found, ok)
		if ok && !found {
			t.Fatalf("express() = (found=false, ok=true): M = (u*v)^3 PROVED independent of {u^3, v^3}")
		}
		if found {
			if !ok {
				t.Fatalf("express() = (found=true, ok=false)")
			}
			prod := cRF.Mul(cRF)
			for i, bit := range eVec {
				if bit {
					prod = prod.Mul(gens[i])
				}
			}
			if !reviewUosazSameRF(prod, M) {
				t.Fatalf("express(): witness does not multiply back to M")
			}
		}
	})
}

func TestReviewUosazSquareClassSolverDecidedControls(t *testing.T) {
	lin := func(n int64) *PolyMV { return reviewUosazLinear(n) }

	t.Run("independent", func(t *testing.T) {
		for _, tc := range []struct {
			name  string
			gens  []*PolyMV
			indep bool
		}{
			{"pairwise-products", []*PolyMV{lin(1).Mul(lin(2)), lin(1).Mul(lin(3)), lin(2).Mul(lin(3))}, false},
			{"two-linears", []*PolyMV{lin(1), lin(2)}, true},
			{"three-linears", []*PolyMV{lin(0), lin(1), lin(2)}, true},
			{"x-and-4x", []*PolyMV{lin(0), reviewUosazInt(4).Mul(lin(0))}, false},
			{"x-and-2x", []*PolyMV{lin(0), reviewUosazInt(2).Mul(lin(0))}, true},
		} {
			gens := make([]*RationalFunc, len(tc.gens))
			for i, g := range tc.gens {
				gens[i] = reviewUosazRF(g)
			}
			indep, ok := (&squareClassSolver{gens: gens}).independent()
			if !ok {
				t.Fatalf("%s: independent() declined (ok=false) on a small decided input", tc.name)
			}
			if indep != tc.indep {
				t.Fatalf("%s: independent() = %v, want %v", tc.name, indep, tc.indep)
			}
		}
	})

	t.Run("express-found", func(t *testing.T) {
		// M = (x+1)*(x+2)^2 = (x+2)^2 * (x+1)
		gens := []*RationalFunc{reviewUosazRF(lin(1))}
		M := reviewUosazRF(lin(1).Mul(lin(2)).Mul(lin(2)))
		eVec, cRF, found, ok := (&squareClassSolver{gens: gens}).express(M)
		if !ok || !found {
			t.Fatalf("express: found=%v ok=%v, want both true", found, ok)
		}
		if len(eVec) != 1 || !eVec[0] {
			t.Fatalf("express: e = %v, want (1)", eVec)
		}
		if !reviewUosazSameRF(cRF.Mul(cRF).Mul(gens[0]), M) {
			t.Fatalf("express: c = %s does not satisfy c^2*(x+1) = M", cRF)
		}
	})

	t.Run("express-proved-not-found", func(t *testing.T) {
		gens := []*RationalFunc{reviewUosazRF(lin(1))}
		for _, m := range []*PolyMV{
			lin(3),                        // parity already inconsistent
			reviewUosazInt(2).Mul(lin(1)), // parity consistent, constant 2 is not a square
		} {
			_, _, found, ok := (&squareClassSolver{gens: gens}).express(reviewUosazRF(m))
			if !ok {
				t.Fatalf("express(%s): ok=false, want a decided found=false", m)
			}
			if found {
				t.Fatalf("express(%s): found=true, want false", m)
			}
		}
	})
}
