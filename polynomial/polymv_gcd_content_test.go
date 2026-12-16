package polynomial

// Focused contracts for multivariate coefficient content and the unequal-main-variable recursion.
//
// THE RULE. PolyMV canonicalises the main variable to the LEXICOGRAPHICALLY SMALLEST variable
// present, so when A.Var > B.Var every variable of A is >= A.Var > B.Var and therefore
//
//	B.Var does not occur in A.
//
// Any common divisor of A and B divides A, so it cannot involve B.Var either, and hence it divides
// the content of B taken with respect to B.Var:
//
//	gcd(A, B) = gcd(A, cont_{B.Var}(B))        when A.Var > B.Var
//	gcd(A, B) = gcd(cont_{A.Var}(A), B)        when B.Var > A.Var
//
// i.e. reduce the operand whose main variable is ABSENT from the other. This is Brown (JACM 18(4),
// 1971) sec 2.4's content/primitive-part decomposition applied to the recursive representation of
// Kredel (2008) sec 3.4, and Monagan & Paluck (ISSAC 2025) Def 2.2 is the same statement of
// cont/pp with respect to a selected main variable.
//
// A CONSTANT has no main variable at all, so the premise above is vacuous for it and it needs its
// own branch: a common divisor of a constant is a constant, so it divides the content of the other
// operand, giving gcd(k, B) = gcd(k, cont(B)). Getting this wrong is what sank the 2026-07-19
// attempt -- Var "" sorts below every real variable, so a naive swap recurses on the constant's own
// content, makes no progress to the depth cap, and returns 1, collapsing the content of parametric
// polynomials.
//
// TERMINATION. Each unequal-variable step removes the reduced operand's main variable from the
// union of the two variable sets, so the recursion is strictly decreasing in that set.

import (
	"math/big"
	"sort"
	"testing"
)

// gcdUpToUnits reports whether g and want are associates: each divides the other.
func gcdUpToUnits(t *testing.T, label string, g, want *PolyMV) {
	t.Helper()
	if g == nil || want == nil {
		t.Fatalf("%s: nil operand", label)
	}
	if _, err := PolyMVExactDiv(g, want); err != nil {
		t.Errorf("%s: got %s, want an associate of %s (want does not divide got)", label, g, want)
		return
	}
	if _, err := PolyMVExactDiv(want, g); err != nil {
		t.Errorf("%s: got %s, want an associate of %s (got does not divide want)", label, g, want)
	}
}

func polyVarSet(p *PolyMV) []string {
	seen := map[string]bool{}
	var walk func(*PolyMV)
	walk = func(q *PolyMV) {
		if q == nil || q.IsZero() || q.Var == "" {
			return
		}
		seen[q.Var] = true
		for t := q.Head; t != nil; t = t.Next {
			walk(t.Coeff)
		}
	}
	walk(p)
	out := make([]string, 0, len(seen))
	for v := range seen {
		out = append(out, v)
	}
	sort.Strings(out)
	return out
}

// TestPolyMVGCDKnownContentValues pins the exact values required by the measured failures. Each is
// checked up to units in both operand orders, and the cofactors must reconstruct the inputs.
func TestPolyMVGCDKnownContentValues(t *testing.T) {
	a := NewPolyVar("a")
	b := NewPolyVar("b")
	c := NewPolyVar("c")
	b1 := NewPolyVar("b1")
	c1 := NewPolyVar("c1")
	two := NewPolyConst(big.NewRat(2, 1))
	three := NewPolyConst(big.NewRat(3, 1))

	u := c.Mul(b1).Sub(c1.Mul(b))        // c*b1 - c1*b
	w := c.Mul(a).Sub(b.Mul(b))          // c*a - b^2
	negC1C3 := c1.Mul(mvPow(c, 3)).Neg() // -c1*c^3

	cases := []struct {
		name string
		F, G *PolyMV
		want *PolyMV
	}{
		{"c^13*a vs c^12", mvPow(c, 13).Mul(a), mvPow(c, 12), mvPow(c, 12)},
		{"c^33*a vs c^30", mvPow(c, 33).Mul(a), mvPow(c, 30), mvPow(c, 30)},
		{"-c1*c^3 vs c^4*b1", negC1C3, mvPow(c, 4).Mul(b1), mvPow(c, 3)},
		{"c^3*u vs -3*c^2*b^2*u", mvPow(c, 3).Mul(u),
			three.Neg().Mul(mvPow(c, 2)).Mul(mvPow(b, 2)).Mul(u), mvPow(c, 2).Mul(u)},
		{"hermite reproducer F vs G",
			mvPow(c, 87).Mul(u).Mul(mvPow(w, 3)),
			two.Mul(mvPow(c, 88)).Mul(mvPow(w, 4)),
			mvPow(c, 87).Mul(mvPow(w, 3))},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			g := PolyMVGCD(tc.F, tc.G)
			gcdUpToUnits(t, "gcd(F,G)", g, tc.want)
			gs := PolyMVGCD(tc.G, tc.F)
			gcdUpToUnits(t, "gcd(G,F) (swapped)", gs, tc.want)

			// Exact cofactor reconstruction: F = g*F1, G = g*G1.
			f1, err := PolyMVExactDiv(tc.F, g)
			if err != nil {
				t.Fatalf("g does not divide F: %v", err)
			}
			g1, err := PolyMVExactDiv(tc.G, g)
			if err != nil {
				t.Fatalf("g does not divide G: %v", err)
			}
			if !g.Mul(f1).Sub(tc.F).IsZero() {
				t.Errorf("cofactor does not reconstruct F")
			}
			if !g.Mul(g1).Sub(tc.G).IsZero() {
				t.Errorf("cofactor does not reconstruct G")
			}
		})
	}
}

// TestPolyMVGCDZeroAndConstantOperands covers the degenerate positions in both orders. gcd(0,P)=P
// and gcd(P,0)=P; a nonzero rational constant against a polynomial yields the rational gcd of that
// constant with the polynomial's rational content, which is the convention the constant/constant
// branch already uses.
func TestPolyMVGCDZeroAndConstantOperands(t *testing.T) {
	x := NewPolyVar("x")
	y := NewPolyVar("y")
	zero := NewPolyZero()
	six := NewPolyConst(big.NewRat(6, 1))
	four := NewPolyConst(big.NewRat(4, 1))
	p := six.Mul(x).Add(four.Mul(y)) // 6*x + 4*y, rational content 2

	t.Run("gcd(0,P)=P", func(t *testing.T) { gcdUpToUnits(t, "gcd(0,P)", PolyMVGCD(zero, p), p) })
	t.Run("gcd(P,0)=P", func(t *testing.T) { gcdUpToUnits(t, "gcd(P,0)", PolyMVGCD(p, zero), p) })
	t.Run("gcd(0,0)", func(t *testing.T) {
		if g := PolyMVGCD(zero, zero); g == nil {
			t.Fatal("gcd(0,0) returned nil")
		}
	})

	// A constant divides a polynomial only through the polynomial's rational content.
	for _, tc := range []struct {
		name string
		k, q *PolyMV
		want *big.Rat
	}{
		{"gcd(6, 6x+4y)", six, p, big.NewRat(2, 1)},
		{"gcd(6x+4y, 6)", p, six, big.NewRat(2, 1)},
		{"gcd(4, 6x+4y)", four, p, big.NewRat(2, 1)},
		{"gcd(6x+4y, 4)", p, four, big.NewRat(2, 1)},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			g := PolyMVGCD(tc.k, tc.q)
			if g == nil || !g.IsConstant() || g.Const == nil {
				got := "<nil>"
				if g != nil {
					got = g.String()
				}
				t.Fatalf("expected a rational constant, got %s", got)
			}
			if g.Const.Cmp(tc.want) != 0 && new(big.Rat).Neg(g.Const).Cmp(tc.want) != 0 {
				t.Errorf("got %s, want %s up to sign", g.Const.RatString(), tc.want.RatString())
			}
		})
	}
}

// TestPolyMVGCDUnequalVariableStepReducesVariableSet is the termination contract: at an
// unequal-main-variable step the recursion must strictly shrink the union of the operands'
// variable sets, which is what taking the content of the operand whose main variable is absent
// from the other achieves. A rule that reduces the WRONG operand can leave the union unchanged and
// spin to the depth cap, which is the failure mode that returns 1 for constant-vs-polynomial pairs.
func TestPolyMVGCDUnequalVariableStepReducesVariableSet(t *testing.T) {
	b1 := NewPolyVar("b1")
	c := NewPolyVar("c")
	c1 := NewPolyVar("c1")

	A := c1.Mul(mvPow(c, 3)).Neg() // vars {c, c1}, main "c"
	B := mvPow(c, 4).Mul(b1)       // vars {b1, c}, main "b1"
	if A.Var == B.Var {
		t.Fatalf("test setup: expected different main variables, got %q", A.Var)
	}
	// A.Var > B.Var, so B.Var must be absent from A and B is the operand to reduce.
	if A.Var <= B.Var {
		t.Fatalf("test setup: expected A.Var > B.Var, got %q vs %q", A.Var, B.Var)
	}
	for _, v := range polyVarSet(A) {
		if v == B.Var {
			t.Fatalf("premise violated: B.Var %q occurs in A (%s)", B.Var, A)
		}
	}
	reduced := B.Content()
	before := len(polyVarSet(A))
	unionBefore := map[string]bool{}
	for _, v := range append(polyVarSet(A), polyVarSet(B)...) {
		unionBefore[v] = true
	}
	unionAfter := map[string]bool{}
	for _, v := range append(polyVarSet(A), polyVarSet(reduced)...) {
		unionAfter[v] = true
	}
	if len(unionAfter) >= len(unionBefore) {
		t.Errorf("variable set did not shrink: before %v, after %v", unionBefore, unionAfter)
	}
	if unionAfter[B.Var] {
		t.Errorf("reduced operand still carries %q: %s", B.Var, reduced)
	}
	_ = before
}
