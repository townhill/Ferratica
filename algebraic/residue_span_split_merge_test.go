package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Unit tests for mergeEqualRootSumBlocks (residue_span_split.go, Ferratica-nxwwc).
//
// The identity under test is  Σ_{P(z)=0} c1(z)·log v(z) + Σ_{P(z)=0} c2(z)·log v(z) =
// Σ_{P(z)=0} (c1 + c2)(z)·log v(z),  with c1 + c2 reduced modulo P. Every case is built by hand
// from the polynomial constructors, so nothing here depends on the integrator.

func mergeRat(num, den int64) *polynomial.RationalFunc {
	return polynomial.NewRationalConst(big.NewRat(num, den))
}

// mergeMono is coeff·v^exp over the rationals.
func mergeMono(v string, num, den int64, exp int) *polynomial.PolyOverField {
	return polynomial.NewPolyOverFieldMonomial(v, mergeRat(num, den), exp)
}

// mergeUnity is v^3 - 1.
func mergeUnity(v string) *polynomial.PolyOverField {
	return mergeMono(v, 1, 1, 3).Sub(polynomial.NewPolyOverFieldConst(mergeRat(1, 1)))
}

// mergeArg is  (z^2)·y + c·x, a log argument of the shape of the infinity block's (a polynomial in
// y whose coefficients are rational functions of z and x). Different c give different arguments;
// two calls with the same c give two distinct but equal objects.
func mergeArg(zVar string, c int64) *polynomial.PolyOverField {
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	zSq := polynomial.NewRationalFunc(polynomial.NewPolyVar(zVar).Mul(polynomial.NewPolyVar(zVar)), one)
	xc := polynomial.NewRationalFunc(polynomial.NewPolyVar("x").Mul(polynomial.NewPolyConst(big.NewRat(c, 1))), one)
	return polynomial.NewPolyOverFieldMonomial("y", zSq, 1).Add(polynomial.NewPolyOverFieldConst(xc))
}

func mergeBlock(P, arg, coeff *polynomial.PolyOverField) LogTerm {
	return LogTerm{CoeffPoly: P, AlgArgument: arg, RootCoeffPoly: coeff}
}

// mergeSnapshot records everything about a term list that a mutation could change: the slice
// itself (length and the identity of every pointer field) and the printed form of every polynomial.
type mergeSnapshot struct {
	terms []LogTerm
	text  []string
}

func takeMergeSnapshot(terms []LogTerm) mergeSnapshot {
	s := mergeSnapshot{terms: append([]LogTerm(nil), terms...)}
	for _, t := range terms {
		line := ""
		for _, p := range []*polynomial.PolyOverField{t.CoeffPoly, t.AlgArgument, t.RootCoeffPoly} {
			if p == nil {
				line += "<nil>|"
			} else {
				line += p.String() + "|"
			}
		}
		s.text = append(s.text, line)
	}
	return s
}

func (s mergeSnapshot) unchanged(t *testing.T, terms []LogTerm) {
	t.Helper()
	if len(terms) != len(s.terms) {
		t.Fatalf("the input slice changed length: %d -> %d", len(s.terms), len(terms))
	}
	now := takeMergeSnapshot(terms)
	for i := range terms {
		a, b := s.terms[i], terms[i]
		if a.Coeff != b.Coeff || a.Argument != b.Argument || a.CoeffPoly != b.CoeffPoly ||
			a.AlgArgument != b.AlgArgument || a.RootCoeffPoly != b.RootCoeffPoly ||
			a.ResidueScale != b.ResidueScale || len(a.VerifyAs) != len(b.VerifyAs) ||
			a.IsArcsin != b.IsArcsin || a.IsArctan != b.IsArctan {
			t.Fatalf("input term %d was replaced in place", i)
		}
		if s.text[i] != now.text[i] {
			t.Fatalf("input term %d was mutated: %q -> %q", i, s.text[i], now.text[i])
		}
	}
}

func requireSameTerm(t *testing.T, got, want LogTerm, label string) {
	t.Helper()
	if got.Coeff != want.Coeff || got.Argument != want.Argument || got.CoeffPoly != want.CoeffPoly ||
		got.AlgArgument != want.AlgArgument || got.RootCoeffPoly != want.RootCoeffPoly ||
		got.ResidueScale != want.ResidueScale || len(got.VerifyAs) != len(want.VerifyAs) ||
		got.IsArcsin != want.IsArcsin || got.IsArctan != want.IsArctan {
		t.Fatalf("%s: the term was not passed through untouched", label)
	}
}

func requireCoefficient(t *testing.T, got *polynomial.PolyOverField, want *polynomial.PolyOverField, label string) {
	t.Helper()
	if got == nil || !polyOverFieldExactlyEqual(got, want) {
		gs := "<nil>"
		if got != nil {
			gs = got.String()
		}
		t.Fatalf("%s: coefficient = %s, want %s", label, gs, want.String())
	}
}

func TestMergeEqualRootSumBlocks(t *testing.T) {
	P := mergeUnity("z")

	t.Run("equal keys add their coefficients", func(t *testing.T) {
		in := []LogTerm{
			mergeBlock(P, mergeArg("z", 1), mergeMono("z", 1, 6, 2)),
			mergeBlock(mergeUnity("z"), mergeArg("z", 1), mergeMono("z", -1, 3, 2)),
		}
		snap := takeMergeSnapshot(in)
		out := mergeEqualRootSumBlocks(in)
		snap.unchanged(t, in)
		if len(out) != 1 {
			t.Fatalf("want one merged block, got %d", len(out))
		}
		requireCoefficient(t, out[0].RootCoeffPoly, mergeMono("z", -1, 6, 2), "(1/6)z^2 + (-1/3)z^2")
		if out[0].CoeffPoly != in[0].CoeffPoly || out[0].AlgArgument != in[0].AlgArgument {
			t.Fatalf("the merged block must keep the first block's polynomial and argument")
		}
		if out[0].Coeff != nil || out[0].Argument != nil || len(out[0].VerifyAs) != 0 {
			t.Fatalf("the merged block carries stray fields: %+v", out[0])
		}
	})

	t.Run("coefficients c and -c cancel and the others keep their order", func(t *testing.T) {
		rational := LogTerm{Coeff: mergeRat(1, 6), Argument: nil, ResidueScale: 2}
		otherKey := mergeBlock(P, mergeArg("z", 7), mergeMono("z", 5, 1, 1))
		in := []LogTerm{
			rational,
			mergeBlock(P, mergeArg("z", 1), mergeMono("z", 2, 3, 2)),
			otherKey,
			mergeBlock(P, mergeArg("z", 1), mergeMono("z", -2, 3, 2)),
		}
		snap := takeMergeSnapshot(in)
		out := mergeEqualRootSumBlocks(in)
		snap.unchanged(t, in)
		if len(out) != 2 {
			t.Fatalf("want the cancelled block to disappear, got %d terms", len(out))
		}
		requireSameTerm(t, out[0], in[0], "the rational term")
		requireSameTerm(t, out[1], in[2], "the block with the other argument")
	})

	t.Run("a list that cancels completely is empty", func(t *testing.T) {
		in := []LogTerm{
			mergeBlock(P, mergeArg("z", 1), mergeMono("z", 1, 2, 2)),
			mergeBlock(P, mergeArg("z", 1), mergeMono("z", -1, 2, 2)),
		}
		if out := mergeEqualRootSumBlocks(in); len(out) != 0 {
			t.Fatalf("want an empty list, got %d terms", len(out))
		}
	})

	t.Run("the sum is reduced modulo P", func(t *testing.T) {
		// z^3 = 1 on the roots, so z^3 + z^2 is z^2 + 1 there.
		in := []LogTerm{
			mergeBlock(P, mergeArg("z", 1), mergeMono("z", 1, 1, 3)),
			mergeBlock(P, mergeArg("z", 1), mergeMono("z", 1, 1, 2)),
		}
		out := mergeEqualRootSumBlocks(in)
		if len(out) != 1 {
			t.Fatalf("want one block, got %d", len(out))
		}
		want := mergeMono("z", 1, 1, 2).Add(polynomial.NewPolyOverFieldConst(mergeRat(1, 1)))
		requireCoefficient(t, out[0].RootCoeffPoly, want, "z^3 + z^2 mod z^3 - 1")
		if out[0].RootCoeffPoly.Degree() >= P.Degree() {
			t.Fatalf("the merged coefficient was not reduced: degree %d", out[0].RootCoeffPoly.Degree())
		}
	})

	t.Run("different arguments are untouched", func(t *testing.T) {
		in := []LogTerm{
			mergeBlock(P, mergeArg("z", 1), mergeMono("z", 1, 6, 2)),
			mergeBlock(P, mergeArg("z", 2), mergeMono("z", 1, 6, 2)),
		}
		snap := takeMergeSnapshot(in)
		out := mergeEqualRootSumBlocks(in)
		snap.unchanged(t, in)
		if len(out) != 2 {
			t.Fatalf("blocks over different logarithms were merged: %d terms", len(out))
		}
		requireSameTerm(t, out[0], in[0], "first block")
		requireSameTerm(t, out[1], in[1], "second block")
	})

	t.Run("different polynomials are untouched", func(t *testing.T) {
		Q := mergeMono("z", 1, 1, 3).Sub(polynomial.NewPolyOverFieldConst(mergeRat(8, 1))) // z^3 - 8
		in := []LogTerm{
			mergeBlock(P, mergeArg("z", 1), mergeMono("z", 1, 6, 2)),
			mergeBlock(Q, mergeArg("z", 1), mergeMono("z", 1, 6, 2)),
		}
		out := mergeEqualRootSumBlocks(in)
		if len(out) != 2 {
			t.Fatalf("blocks over different residue polynomials were merged: %d terms", len(out))
		}
	})

	t.Run("the same shape in another root variable is not equal", func(t *testing.T) {
		// z^3 - 1 and w^3 - 1 have the same coefficients by exponent; they are different variables.
		// The log arguments are identical, so only the variable of the residue polynomial differs.
		in := []LogTerm{
			mergeBlock(mergeUnity("z"), mergeArg("z", 1), mergeMono("z", 1, 6, 2)),
			mergeBlock(mergeUnity("w"), mergeArg("z", 1), mergeMono("w", 1, 6, 2)),
		}
		if out := mergeEqualRootSumBlocks(in); len(out) != 2 {
			t.Fatalf("blocks in different root variables were merged: %d terms", len(out))
		}
	})

	t.Run("a coefficient in another variable is not merged", func(t *testing.T) {
		// Add would silently resolve the clash; the merge must decline instead.
		in := []LogTerm{
			mergeBlock(P, mergeArg("z", 1), mergeMono("z", 1, 6, 2)),
			mergeBlock(P, mergeArg("z", 1), mergeMono("w", 1, 6, 2)),
		}
		snap := takeMergeSnapshot(in)
		out := mergeEqualRootSumBlocks(in)
		snap.unchanged(t, in)
		if len(out) != 2 {
			t.Fatalf("a coefficient in a foreign variable was merged: %d terms", len(out))
		}
	})

	t.Run("rational, VerifyAs, scaled and inverse-trig terms pass through", func(t *testing.T) {
		arg := mergeArg("z", 1)
		plain := mergeBlock(P, arg, mergeMono("z", 1, 6, 2))
		rational := LogTerm{Coeff: mergeRat(1, 2), Argument: nil}
		withVerify := LogTerm{CoeffPoly: P, AlgArgument: arg, RootCoeffPoly: mergeMono("z", 1, 6, 2),
			VerifyAs: []LogTerm{plain}}
		scaled := LogTerm{CoeffPoly: P, AlgArgument: arg, RootCoeffPoly: mergeMono("z", 1, 6, 2), ResidueScale: 2}
		arctan := LogTerm{CoeffPoly: P, AlgArgument: arg, RootCoeffPoly: mergeMono("z", 1, 6, 2), IsArctan: true}
		arcsin := LogTerm{CoeffPoly: P, AlgArgument: arg, RootCoeffPoly: mergeMono("z", 1, 6, 2), IsArcsin: true}
		in := []LogTerm{rational, withVerify, scaled, arctan, arcsin, plain}
		snap := takeMergeSnapshot(in)
		out := mergeEqualRootSumBlocks(in)
		snap.unchanged(t, in)
		if len(out) != len(in) {
			t.Fatalf("a term that is not a plain RootSum block was merged or dropped: %d -> %d", len(in), len(out))
		}
		for i := range in {
			requireSameTerm(t, out[i], in[i], "term "+string(rune('0'+i)))
		}
	})

	t.Run("bare z (nil RootCoeffPoly) merges as the monomial z", func(t *testing.T) {
		in := []LogTerm{
			mergeBlock(P, mergeArg("z", 1), nil),
			mergeBlock(P, mergeArg("z", 1), mergeMono("z", 2, 1, 1)),
		}
		snap := takeMergeSnapshot(in)
		out := mergeEqualRootSumBlocks(in)
		snap.unchanged(t, in)
		if len(out) != 1 {
			t.Fatalf("want one block, got %d", len(out))
		}
		requireCoefficient(t, out[0].RootCoeffPoly, mergeMono("z", 3, 1, 1), "z + 2z")
	})

	t.Run("a sum that is exactly z is stored as the normalized nil", func(t *testing.T) {
		// (1/2)z + (1/2)z = z, and z + (z^3 - 1) = z modulo P.
		halves := mergeEqualRootSumBlocks([]LogTerm{
			mergeBlock(P, mergeArg("z", 1), mergeMono("z", 1, 2, 1)),
			mergeBlock(P, mergeArg("z", 1), mergeMono("z", 1, 2, 1)),
		})
		if len(halves) != 1 || halves[0].RootCoeffPoly != nil {
			t.Fatalf("(1/2)z + (1/2)z should be the bare-z block, got %+v", halves)
		}
		viaReduction := mergeEqualRootSumBlocks([]LogTerm{
			mergeBlock(P, mergeArg("z", 1), nil),
			mergeBlock(P, mergeArg("z", 1), mergeUnity("z")),
		})
		if len(viaReduction) != 1 || viaReduction[0].RootCoeffPoly != nil {
			t.Fatalf("z + (z^3 - 1) should reduce to the bare-z block, got %+v", viaReduction)
		}
	})

	t.Run("three equal blocks merge into the first", func(t *testing.T) {
		in := []LogTerm{
			mergeBlock(P, mergeArg("z", 1), mergeMono("z", 1, 6, 2)),
			LogTerm{Coeff: mergeRat(1, 2)},
			mergeBlock(P, mergeArg("z", 1), mergeMono("z", 1, 6, 2)),
			mergeBlock(P, mergeArg("z", 1), mergeMono("z", 1, 6, 2)),
		}
		out := mergeEqualRootSumBlocks(in)
		if len(out) != 2 {
			t.Fatalf("want two terms (the merged block and the rational one), got %d", len(out))
		}
		if out[0].CoeffPoly == nil || out[1].Coeff == nil {
			t.Fatalf("the merged block must keep the first block's position")
		}
		requireCoefficient(t, out[0].RootCoeffPoly, mergeMono("z", 1, 2, 2), "three times (1/6)z^2")
	})

	t.Run("an empty and a single-term list", func(t *testing.T) {
		if out := mergeEqualRootSumBlocks(nil); len(out) != 0 {
			t.Fatalf("nil input produced %d terms", len(out))
		}
		one := []LogTerm{mergeBlock(P, mergeArg("z", 1), nil)}
		out := mergeEqualRootSumBlocks(one)
		if len(out) != 1 {
			t.Fatalf("a single block must come back unchanged")
		}
		requireSameTerm(t, out[0], one[0], "the single block")
	})
}

// TestMergeEqualRootSumBlocks_ExactEquality pins the equality test the merge keys on, including the
// variable clash that exponent-keyed subtraction alone would get wrong.
func TestMergeEqualRootSumBlocks_ExactEquality(t *testing.T) {
	if !polyOverFieldExactlyEqual(mergeUnity("z"), mergeUnity("z")) {
		t.Fatalf("z^3 - 1 is not equal to itself")
	}
	if polyOverFieldExactlyEqual(mergeUnity("z"), mergeUnity("w")) {
		t.Fatalf("z^3 - 1 and w^3 - 1 compared equal")
	}
	if polyOverFieldExactlyEqual(mergeUnity("z"), mergeMono("z", 1, 1, 3)) {
		t.Fatalf("z^3 - 1 and z^3 compared equal")
	}
	if !polyOverFieldExactlyEqual(nil, polynomial.NewPolyOverFieldZero()) {
		t.Fatalf("nil and zero must be equal")
	}
	if polyOverFieldExactlyEqual(nil, mergeMono("z", 1, 1, 1)) {
		t.Fatalf("nil and z compared equal")
	}
	if !polyOverFieldExactlyEqual(mergeArg("z", 3), mergeArg("z", 3)) {
		t.Fatalf("two equal log arguments compared unequal")
	}
	if polyOverFieldExactlyEqual(mergeArg("z", 3), mergeArg("z", 4)) {
		t.Fatalf("log arguments differing in a coefficient compared equal")
	}
}
