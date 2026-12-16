package algebraic

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Unit tests for the split-normal-fibre log part (split_fibre_log_part.go,
// Ferratica-qoixu). The towers are built by hand: k = Q(x) (or Q(x)(t1)), t a logarithm
// over k, y² = M(t) with M ∈ k[t].

func sfVar(name string) *polynomial.RationalFunc {
	return polynomial.NewRationalFunc(polynomial.NewPolyVar(name), polynomial.NewPolyConst(big.NewRat(1, 1)))
}

func sfConst(n, d int64) *polynomial.RationalFunc {
	return polynomial.NewRationalConst(big.NewRat(n, d))
}

// sfQuadraticExtension returns y² − M over base t.
func sfQuadraticExtension(M *polynomial.RationalFunc, t, y string) *AlgebraicExtension {
	F := polynomial.NewPolyOverFieldMonomial(y, polynomial.NewRationalOne(), 2).
		Sub(polynomial.NewPolyOverFieldConst(M))
	return NewAlgebraicExtension(F, t, y)
}

// sfCoeffTimesY returns c·y in the extension.
func sfCoeffTimesY(c *polynomial.RationalFunc, ext *AlgebraicExtension) *AlgebraicFunction {
	return NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, c, 1), ext)
}

func sfBasis(t *testing.T, ext *AlgebraicExtension) *IntegralBasis {
	t.Helper()
	one := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()), ext)
	y := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), 1), ext)
	return &IntegralBasis{Elements: []*AlgebraicFunction{one, y}, Extension: ext, Degree: 2}
}

// logOverQx is the tower t1 = log(x) over Q(x): Dx = 1, Dt1 = 1/x.
func logOverQx() *polynomial.DiffOperator {
	return &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		"x":  polynomial.NewRationalOne(),
		"t1": sfConst(1, 1).Div(sfVar("x")),
	}}
}

// sfMainExample is y² = t1 + x², h = (1 − 2t1)/(t1·y) = (1 − 2t1)·y/(t1(t1 + x²)).
func sfMainExample(num *polynomial.RationalFunc) (*AlgebraicFunction, *AlgebraicExtension) {
	x, t1 := sfVar("x"), sfVar("t1")
	ext := sfQuadraticExtension(t1.Add(x.Mul(x)), "t1", "y2")
	return sfCoeffTimesY(num.Div(t1.Mul(t1.Add(x.Mul(x)))), ext), ext
}

func TestSplitFibreRouteMainExample(t *testing.T) {
	x, t1 := sfVar("x"), sfVar("t1")
	h, ext := sfMainExample(sfConst(1, 1).Sub(sfConst(2, 1).Mul(t1)))
	basis, D := sfBasis(t, ext), logOverQx()

	prob, applicable, why := newSplitFibreProblem(h, basis, D, nil)
	if prob == nil || !applicable {
		t.Fatalf("preconditions declined: applicable=%v why=%q", applicable, why)
	}
	// Pole fibres: t1 = 0 (normal, split by y = ±x) and t1 = −x² (ramified, y = 0).
	roots, why := prob.poleFibres()
	if why != "" || len(roots) != 2 {
		t.Fatalf("pole fibres: %v (why %q), want t1 = 0 and t1 = -x^2", roots, why)
	}
	branches, why := prob.branches()
	if why != "" {
		t.Fatalf("branches declined: %s", why)
	}
	if len(branches) != 2 {
		t.Fatalf("got %d branches, want the two over t1 = 0 (the ramified fibre is skipped)", len(branches))
	}
	for _, br := range branches {
		if !br.a.IsZero() {
			t.Fatalf("branch over t1 = %s, want 0", br.a)
		}
		// ρ = x/β: +1 on y = x, −1 on y = −x.
		want := sfConst(1, 1)
		if br.beta.Add(x).IsZero() {
			want = sfConst(-1, 1)
		} else if !br.beta.Sub(x).IsZero() {
			t.Fatalf("branch y = %s, want ±x", br.beta)
		}
		if !br.rho.Sub(want).IsZero() {
			t.Fatalf("residue on y = %s is %s, want %s", br.beta, br.rho, want)
		}
	}

	terms, proof, applicable, why := trySplitFibreLogPart(h, basis, D, nil)
	if proof == nil || !applicable || why != "" || len(terms) != 2 {
		t.Fatalf("route declined: applicable=%v why=%q terms=%d", applicable, why, len(terms))
	}
	if !proof.covers(h, terms) {
		t.Fatalf("the proof capability does not cover the returned terms")
	}
	// Independent re-check: Σ ρ_i·D(y − β_i)/(y − β_i) − h = 0.
	verified, mismatch, err := verifyLogPartDerivative(h, terms, basis, D)
	if err != nil || !verified || mismatch {
		t.Fatalf("exact re-verification: verified=%v mismatch=%v err=%v", verified, mismatch, err)
	}
	_ = t1
}

// TestSplitFibreRouteTwoLogarithmTower is the variant y² = x² + 1 + log(log x): k = Q(x)(t1),
// t2 = log(t1) with Dt2 = 1/(x·t1), and the normal pole is p = 1 + t2.
func TestSplitFibreRouteTwoLogarithmTower(t *testing.T) {
	x, t1, t2 := sfVar("x"), sfVar("t1"), sfVar("t2")
	one, two := sfConst(1, 1), sfConst(2, 1)
	M := t2.Add(x.Mul(x)).Add(one)
	ext := sfQuadraticExtension(M, "t2", "y3")
	// h = (1/t1 − 2 − 2t2)/((1 + t2)·y) = (1/t1 − 2 − 2t2)·y/((1 + t2)·M).
	num := one.Div(t1).Sub(two).Sub(two.Mul(t2))
	h := sfCoeffTimesY(num.Div(one.Add(t2).Mul(M)), ext)
	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		"x":  polynomial.NewRationalOne(),
		"t1": one.Div(x),
		"t2": one.Div(x.Mul(t1)),
	}}
	basis := sfBasis(t, ext)
	terms, proof, applicable, why := trySplitFibreLogPart(h, basis, D, nil)
	if proof == nil || !applicable || why != "" {
		t.Fatalf("route declined: applicable=%v why=%q", applicable, why)
	}
	if len(terms) != 2 {
		t.Fatalf("got %d terms, want log(y - x) - log(y + x)", len(terms))
	}
}

// TestSplitFibreRouteRationalMultiple scales the main example by 3/2: the residues ±3/2 are
// constants and the scaled candidate verifies.
func TestSplitFibreRouteRationalMultiple(t *testing.T) {
	t1 := sfVar("t1")
	h, ext := sfMainExample(sfConst(3, 2).Sub(sfConst(3, 1).Mul(t1)))
	terms, proof, _, why := trySplitFibreLogPart(h, sfBasis(t, ext), logOverQx(), nil)
	if proof == nil || why != "" || len(terms) != 2 {
		t.Fatalf("route declined: %q", why)
	}
	for _, lt := range terms {
		if lt.Coeff.Sub(sfConst(3, 2)).IsZero() || lt.Coeff.Add(sfConst(3, 2)).IsZero() {
			continue
		}
		t.Fatalf("coefficient %s, want ±3/2", lt.Coeff)
	}
}

func TestSplitFibreRouteDeclines(t *testing.T) {
	x, t1 := sfVar("x"), sfVar("t1")
	one := sfConst(1, 1)
	cases := []struct {
		name string
		h    func() (*AlgebraicFunction, *AlgebraicExtension)
		D    *polynomial.DiffOperator
		want string
	}{
		{
			// The negative control: residues ±1 at t1 = 0 are constants, but
			// log(y − x) − log(y + x) differentiates to (1 − 2t1)/(t1·y), not (1 − 3t1)/(t1·y).
			name: "candidate fails the exact identity",
			h: func() (*AlgebraicFunction, *AlgebraicExtension) {
				return sfMainExample(one.Sub(sfConst(3, 1).Mul(t1)))
			},
			D:    logOverQx(),
			want: "does not differentiate",
		},
		{
			// h = 1/(x·t1·y): residue at the branch y = ±x is ±1/x, not a constant.
			name: "nonconstant residue",
			h: func() (*AlgebraicFunction, *AlgebraicExtension) {
				return sfMainExample(one.Div(x))
			},
			D:    logOverQx(),
			want: "nonconstant residue",
		},
		{
			// y² = t1 + x: the fibre over t1 = 0 is y² − x, irreducible over Q(x).
			name: "non-split fibre",
			h: func() (*AlgebraicFunction, *AlgebraicExtension) {
				ext := sfQuadraticExtension(t1.Add(x), "t1", "y2")
				return sfCoeffTimesY(one.Div(t1.Mul(t1.Add(x))), ext), ext
			},
			D:    logOverQx(),
			want: "non-split",
		},
		{
			// h = 1/y on y² = t1 + x²: its only finite pole is the ramified fibre t1 = −x².
			name: "ramified fibre only",
			h: func() (*AlgebraicFunction, *AlgebraicExtension) {
				ext := sfQuadraticExtension(t1.Add(x.Mul(x)), "t1", "y2")
				return sfCoeffTimesY(one.Div(t1.Add(x.Mul(x))), ext), ext
			},
			D:    logOverQx(),
			want: "no split normal fibre",
		},
		{
			// h = y/(t1²·(t1 + x²)) has a double pole along t1 = 0: not a Hermite remainder.
			name: "double pole",
			h: func() (*AlgebraicFunction, *AlgebraicExtension) {
				ext := sfQuadraticExtension(t1.Add(x.Mul(x)), "t1", "y2")
				return sfCoeffTimesY(one.Div(t1.Mul(t1).Mul(t1.Add(x.Mul(x)))), ext), ext
			},
			D:    logOverQx(),
			want: "pole of order 2",
		},
		{
			// t1 = exp(x) (Dt1 = t1): p = t1 is SPECIAL, so the fibre over 0 is not a log place.
			name: "special fibre",
			h: func() (*AlgebraicFunction, *AlgebraicExtension) {
				return sfMainExample(one)
			},
			D: &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
				"x": polynomial.NewRationalOne(), "t1": t1,
			}},
			want: "no split normal fibre",
		},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			h, ext := c.h()
			terms, proof, applicable, why := trySplitFibreLogPart(h, sfBasis(t, ext), c.D, nil)
			if proof != nil || len(terms) != 0 {
				t.Fatalf("expected a decline, got %d verified terms", len(terms))
			}
			if !applicable {
				t.Fatalf("expected the route to apply and decline, got not-applicable (%s)", why)
			}
			if !strings.Contains(why, c.want) {
				t.Fatalf("decline reason %q, want it to mention %q", why, c.want)
			}
		})
	}
}

// TestSplitFibreRouteNotApplicableOverConstants: over a field of constants (D = d/dt) the core's
// own residue polynomial is the right tool, and the route stays out of the way.
func TestSplitFibreRouteNotApplicableOverConstants(t *testing.T) {
	t1 := sfVar("t1")
	one := sfConst(1, 1)
	ext := sfQuadraticExtension(t1.Mul(t1).Add(one), "t1", "y2")
	h := sfCoeffTimesY(one.Div(t1.Mul(t1.Mul(t1).Add(one))), ext)
	D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{"t1": one}}
	_, proof, applicable, why := trySplitFibreLogPart(h, sfBasis(t, ext), D, nil)
	if proof != nil || applicable {
		t.Fatalf("expected not-applicable, got applicable=%v proof=%v (%s)", applicable, proof != nil, why)
	}
}

func TestSplitFibreQuadraticRootsInK(t *testing.T) {
	x := sfVar("x")
	one := sfConst(1, 1)
	// t² + (x² + 2)t + x² + 1 = (t + 1)(t + x² + 1).
	roots, ok := quadraticRootsInK(one, x.Mul(x).Add(sfConst(2, 1)), x.Mul(x).Add(one))
	if !ok || len(roots) != 2 {
		t.Fatalf("roots %v ok=%v, want -1 and -x^2-1", roots, ok)
	}
	want := []*polynomial.RationalFunc{sfConst(-1, 1), x.Mul(x).Add(one).Neg()}
	for _, w := range want {
		found := false
		for _, r := range roots {
			if r.Sub(w).IsZero() {
				found = true
			}
		}
		if !found {
			t.Fatalf("root %s missing from %v", w, roots)
		}
	}
	// t² − x has no root in Q(x).
	if _, ok := quadraticRootsInK(one, polynomial.NewRationalZero(), x.Neg()); ok {
		t.Fatalf("t^2 - x reported split over Q(x)")
	}
	// t² − 2 has no root in Q(x) either (sqrt(2) is not in Q).
	if _, ok := quadraticRootsInK(one, polynomial.NewRationalZero(), sfConst(-2, 1)); ok {
		t.Fatalf("t^2 - 2 reported split over Q(x)")
	}
}

func TestSplitFibreDivideOutLinearFactor(t *testing.T) {
	x := sfVar("x")
	zero := polynomial.NewRationalZero()
	one := sfConst(1, 1)
	// t²·(t + x) = t³ + x·t²: multiplicity 2 at t = 0, cofactor t + x worth x there.
	ord, val := divideOutLinearFactor([]*polynomial.RationalFunc{zero, zero, x, one}, zero)
	if ord != 2 || val == nil || !val.Sub(x).IsZero() {
		t.Fatalf("ord=%d val=%v, want 2 and x", ord, val)
	}
	// At t = −x: multiplicity 1, cofactor t² worth x².
	ord, val = divideOutLinearFactor([]*polynomial.RationalFunc{zero, zero, x, one}, x.Neg())
	if ord != 1 || val == nil || !val.Sub(x.Mul(x)).IsZero() {
		t.Fatalf("ord=%d val=%v, want 1 and x^2", ord, val)
	}
}

// certifySplitFibreResult reads a log term in either encoding: the plain c·log(y − β) and the
// root sum over a linear polynomial Σ_{z − c = 0} z·log(y − β), which is how Trager's rational-root
// log part emits the same term once R(z) is computed correctly over a non-trivial lower field.
// Anything else (a root sum of degree 2, a root that mentions z, a non-constant root, an argument
// that is not monic linear in y) is not of the route's shape.
func TestSplitFibreBranchLogTermReadsLinearRootSums(t *testing.T) {
	x := sfVar("x")
	h, ext := sfMainExample(sfConst(1, 1).Sub(sfConst(2, 1).Mul(sfVar("t1"))))
	prob, applicable, why := newSplitFibreProblem(h, sfBasis(t, ext), logOverQx(), nil)
	if prob == nil || !applicable {
		t.Fatalf("preconditions declined: %s", why)
	}
	z := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalOne(), 1)
	yMinus := func(beta *polynomial.RationalFunc) *polynomial.PolyOverField {
		return polynomial.NewPolyOverFieldMonomial("y2", polynomial.NewRationalOne(), 1).Sub(polynomial.NewPolyOverFieldConst(beta))
	}
	cases := []struct {
		name string
		lt   LogTerm
		want bool
	}{
		{"plain term", LogTerm{Coeff: sfConst(1, 1), Argument: NewAlgebraicFunction(yMinus(x), ext)}, true},
		{"linear root sum z - 1", LogTerm{CoeffPoly: z.Sub(polynomial.NewPolyOverFieldConst(sfConst(1, 1))), AlgArgument: yMinus(x)}, true},
		{"linear root sum 2z + 3", LogTerm{CoeffPoly: z.Mul(polynomial.NewPolyOverFieldConst(sfConst(2, 1))).Add(polynomial.NewPolyOverFieldConst(sfConst(3, 1))), AlgArgument: yMinus(x.Neg())}, true},
		{"quadratic root sum", LogTerm{CoeffPoly: z.Mul(z).Sub(polynomial.NewPolyOverFieldConst(sfConst(1, 1))), AlgArgument: yMinus(x)}, false},
		{"non-constant root z - x", LogTerm{CoeffPoly: z.Sub(polynomial.NewPolyOverFieldConst(x)), AlgArgument: yMinus(x)}, false},
		{"argument quadratic in y", LogTerm{CoeffPoly: z.Sub(polynomial.NewPolyOverFieldConst(sfConst(1, 1))),
			AlgArgument: polynomial.NewPolyOverFieldMonomial("y2", polynomial.NewRationalOne(), 2).Sub(polynomial.NewPolyOverFieldConst(x))}, false},
		{"argument mentions t1", LogTerm{CoeffPoly: z.Sub(polynomial.NewPolyOverFieldConst(sfConst(1, 1))), AlgArgument: yMinus(sfVar("t1"))}, false},
		{"root coefficient polynomial", LogTerm{CoeffPoly: z.Sub(polynomial.NewPolyOverFieldConst(sfConst(1, 1))), AlgArgument: yMinus(x), RootCoeffPoly: z}, false},
	}
	for _, c := range cases {
		if got := prob.isBranchLogTerm(c.lt); got != c.want {
			t.Errorf("%s: isBranchLogTerm = %v, want %v", c.name, got, c.want)
		}
	}
}
