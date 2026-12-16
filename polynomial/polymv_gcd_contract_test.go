package polynomial

// The defining contract of a GCD, tested directly.
//
//	g = gcd(F, G)  =>  g | F  and  g | G
//
// A candidate that does not divide both operands is invalid no matter what unit normalisation,
// variable ordering, or "conservative undershoot" policy the implementation intends. Undershooting
// (returning a proper divisor of the true gcd, in the limit 1) costs simplification and is what
// Ferratica-y1od documents; returning a NON-DIVISOR is a different and worse thing, and
// these tests exist to separate the two.
//
// The failing pair is not synthetic. It is the numerator and denominator of the Hermite-reduction
// residual coefficient for (b1+c1*x)/(a+2*b*x+c*x^2)^2, extracted from a live run:
//
//	F = c^87 * (c*b1 - c1*b) * (c*a - b^2)^3
//	G = 2 * c^88 * (c*a - b^2)^4
//
// so gcd(F,G) ~ c^87*(c*a-b^2)^3, since gcd(c*b1-c1*b, 2*c*(c*a-b^2)) = 1. Both operands have main
// variable "a". PolyMVGCD returns F itself, which divides F and does not divide G.

import (
	"math/big"
	"testing"
)

func mvPow(p *PolyMV, n int) *PolyMV {
	r := NewPolyConst(big.NewRat(1, 1))
	for i := 0; i < n; i++ {
		r = r.Mul(p)
	}
	return r
}

// gcdContractCase names two operands and whether they are expected to be coprime.
type gcdContractCase struct {
	name    string
	F, G    *PolyMV
	coprime bool
}

// checkGCDContract asserts the divisibility contract and the cofactor reconstruction.
func checkGCDContract(t *testing.T, name string, F, G *PolyMV) {
	t.Helper()
	g := PolyMVGCD(F, G)
	if g == nil || g.IsZero() {
		t.Fatalf("%s: gcd returned nil/zero for nonzero operands", name)
	}
	qF, errF := PolyMVExactDiv(F, g)
	if errF != nil {
		t.Errorf("%s: CONTRACT VIOLATED, g does not divide F\n  g = %s\n  F = %s\n  err = %v",
			name, g.String(), F.String(), errF)
	}
	qG, errG := PolyMVExactDiv(G, g)
	if errG != nil {
		t.Errorf("%s: CONTRACT VIOLATED, g does not divide G\n  g = %s\n  G = %s\n  err = %v",
			name, g.String(), G.String(), errG)
	}
	// Cofactors must reconstruct the inputs exactly: F = g*F1 and G = g*G1.
	if errF == nil && qF != nil {
		if back := g.Mul(qF); back.Sub(F).IsZero() != true {
			t.Errorf("%s: cofactor does not reconstruct F: g*F1 = %s, want %s", name, back.String(), F.String())
		}
	}
	if errG == nil && qG != nil {
		if back := g.Mul(qG); back.Sub(G).IsZero() != true {
			t.Errorf("%s: cofactor does not reconstruct G: g*G1 = %s, want %s", name, back.String(), G.String())
		}
	}
}

// gcdContractCases builds the case list over a supplied naming of the five variables, so the same
// algebra can be replayed under renaming and reordering.
func gcdContractCases(aName, bName, cName, b1Name, c1Name string) []gcdContractCase {
	a := NewPolyVar(aName)
	b := NewPolyVar(bName)
	c := NewPolyVar(cName)
	b1 := NewPolyVar(b1Name)
	c1 := NewPolyVar(c1Name)
	two := NewPolyConst(big.NewRat(2, 1))

	w := c.Mul(a).Sub(b.Mul(b)) // c*a - b^2, the non-monomial common factor
	u := c.Mul(b1).Sub(c1.Mul(b))

	// The measured pair, and a shrunk version with the incidental c^87 monomial removed.
	measuredF := mvPow(c, 87).Mul(u).Mul(mvPow(w, 3))
	measuredG := two.Mul(mvPow(c, 88)).Mul(mvPow(w, 4))
	smallF := u.Mul(mvPow(w, 3))
	smallG := two.Mul(c).Mul(mvPow(w, 4))

	return []gcdContractCase{
		{"hermite-residual-measured", measuredF, measuredG, false},
		{"hermite-residual-measured-swapped", measuredG, measuredF, false},
		{"hermite-residual-small", smallF, smallG, false},
		{"hermite-residual-small-swapped", smallG, smallF, false},
		{"non-monomial-w2-vs-w3", mvPow(w, 2), mvPow(w, 3), false},
		{"non-monomial-u-times-w-vs-w", u.Mul(w), w, false},
		{"monomial-c13a-vs-c12", mvPow(c, 13).Mul(a), mvPow(c, 12), false},
		{"monomial-c33a-vs-c30", mvPow(c, 33).Mul(a), mvPow(c, 30), false},
		{"monomial-ab3-vs-b2", a.Mul(mvPow(b, 3)), mvPow(b, 2), false},
		{"coprime-control-u-vs-c", u, c, true},
		{"coprime-control-a-vs-b", a, b, true},
	}
}

func TestPolyMVGCDDividesBothOperands(t *testing.T) {
	for _, tc := range gcdContractCases("a", "b", "c", "b1", "c1") {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			checkGCDContract(t, tc.name, tc.F, tc.G)
		})
	}
}

// A correct coefficient GCD cannot depend on which names the parameters happen to carry. These
// replay the identical algebra under a renaming that also changes the LEXICOGRAPHIC ORDER, and so
// the selected main variable: with these names the smallest is "m", not the image of "a".
func TestPolyMVGCDContractUnderRenaming(t *testing.T) {
	for _, tc := range gcdContractCases("p", "q", "r", "s", "t") {
		tc := tc
		t.Run("renamed/"+tc.name, func(t *testing.T) {
			checkGCDContract(t, tc.name, tc.F, tc.G)
		})
	}
	for _, tc := range gcdContractCases("z", "m", "n", "n1", "m1") {
		tc := tc
		t.Run("reordered/"+tc.name, func(t *testing.T) {
			checkGCDContract(t, tc.name, tc.F, tc.G)
		})
	}
}

// The coprime controls pin the other direction: a gcd of coprime operands must be a unit, so that
// a "fix" cannot trivially satisfy the divisibility contract by always returning 1 for everything
// while quietly destroying real cancellation.
func TestPolyMVGCDCoprimeControlsAreUnits(t *testing.T) {
	for _, tc := range gcdContractCases("a", "b", "c", "b1", "c1") {
		if !tc.coprime {
			continue
		}
		g := PolyMVGCD(tc.F, tc.G)
		if g == nil || !g.IsConstant() {
			got := "<nil>"
			if g != nil {
				got = g.String()
			}
			t.Errorf("%s: expected a unit gcd for coprime operands, got %s", tc.name, got)
		}
	}
}
